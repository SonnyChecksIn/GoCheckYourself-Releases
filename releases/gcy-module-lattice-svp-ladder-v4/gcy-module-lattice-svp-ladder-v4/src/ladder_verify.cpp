#include <gmpxx.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr int MAX_DIM = 128;
constexpr int SHIFT = 32;
constexpr unsigned __int128 SCALE_U = (unsigned __int128)1 << SHIFT;
constexpr __int128 SCALE_I = (__int128)SCALE_U;

constexpr uint8_t TAG_T1_WITNESS = 1;
constexpr uint8_t TAG_T2_EXCLUSION = 2;
constexpr uint8_t TAG_T3_EXACT = 3;
constexpr uint8_t TAG_T4_COMPLETE = 4;
constexpr uint8_t TAG_T5_GAP = 5;

// FIPS 180-4 SHA-256 returning 32 raw bytes
std::array<uint8_t, 32> sha256_raw(const uint8_t* data, size_t len) {
    static const uint32_t K[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
    };
    uint32_t h[8] = {
        0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
        0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
    };
    std::vector<uint8_t> m(data, data + len);
    uint64_t bitlen = (uint64_t)len * 8ULL;
    m.push_back(0x80);
    while (m.size() % 64 != 56) m.push_back(0);
    for (int i = 7; i >= 0; i--) m.push_back((uint8_t)((bitlen >> (8 * i)) & 0xff));
    auto rotr = [](uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
    for (size_t off = 0; off < m.size(); off += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++) {
            w[i] = ((uint32_t)m[off + 4 * i] << 24) | ((uint32_t)m[off + 4 * i + 1] << 16) |
                   ((uint32_t)m[off + 4 * i + 2] << 8) | (uint32_t)m[off + 4 * i + 3];
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ (~e & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + mj;
            hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    std::array<uint8_t, 32> out{};
    for (int i = 0; i < 8; i++) {
        out[4 * i + 0] = (uint8_t)((h[i] >> 24) & 0xff);
        out[4 * i + 1] = (uint8_t)((h[i] >> 16) & 0xff);
        out[4 * i + 2] = (uint8_t)((h[i] >> 8) & 0xff);
        out[4 * i + 3] = (uint8_t)(h[i] & 0xff);
    }
    return out;
}

std::string to_hex(const std::array<uint8_t, 32>& h) {
    std::ostringstream os;
    for (uint8_t b : h) os << std::hex << std::setw(2) << std::setfill('0') << (int)b;
    return os.str();
}

struct ShaCtrDrbg {
    std::string seed;
    uint64_t ctr = 0;
    std::array<uint8_t, 32> buf{};
    size_t pos = 32;

    explicit ShaCtrDrbg(std::string s) : seed(std::move(s)) {}

    uint32_t next_u32() {
        if (pos >= 32) {
            std::string msg = seed + ":" + std::to_string(ctr++);
            buf = sha256_raw(reinterpret_cast<const uint8_t*>(msg.data()), msg.size());
            pos = 0;
        }
        uint32_t v = ((uint32_t)buf[pos] << 24) | ((uint32_t)buf[pos + 1] << 16) |
                     ((uint32_t)buf[pos + 2] << 8) | (uint32_t)buf[pos + 3];
        pos += 4;
        return v;
    }

    int64_t next_mod_q(int64_t q) {
        uint64_t lim = (0x100000000ULL / (uint64_t)q) * (uint64_t)q;
        while (true) {
            uint32_t w = next_u32();
            if ((uint64_t)w < lim) return (int64_t)(w % (uint64_t)q);
        }
    }
};

int64_t modpow(int64_t a, int64_t e, int64_t q) {
    int64_t r = 1;
    a = ((a % q) + q) % q;
    while (e > 0) {
        if (e & 1) r = (int64_t)((__int128)r * a % q);
        a = (int64_t)((__int128)a * a % q);
        e >>= 1;
    }
    return r;
}

int64_t modinv(int64_t a, int64_t q) {
    return modpow(a, q - 2, q);
}

struct SpecInst {
    uint32_t inst_id = 0;
    std::string name;
    int rung = 0;
    std::string family;
    int dim = 0;
    int rank = 0;
    int64_t q = 0;
    int64_t zeta = 0;
    std::string param;
    double gh = 0.0;
};

// Build normalized generator matrix S (rank x dim) over F_q: S[:, 0..rank-1] == I_rank
std::vector<std::vector<int64_t>> make_S(const SpecInst& sp) {
    int r = sp.rank;
    int d = sp.dim;
    int64_t q = sp.q;
    std::vector<std::vector<int64_t>> S(r, std::vector<int64_t>(d, 0));

    if (sp.family == "CRT_VAND") {
        std::vector<int> slots;
        std::stringstream ss(sp.param);
        std::string tok;
        while (std::getline(ss, tok, ',')) {
            if (!tok.empty()) slots.push_back(std::stoi(tok));
        }
        if ((int)slots.size() != r) throw std::runtime_error("CRT_VAND slot count mismatch");

        std::vector<int64_t> al(r);
        for (int i = 0; i < r; i++) al[i] = modpow(sp.zeta, 2 * slots[i] + 1, q);

        std::vector<std::vector<int64_t>> G(r, std::vector<int64_t>(d, 0));
        for (int i = 0; i < r; i++) {
            int64_t p = 1;
            for (int j = 0; j < d; j++) {
                G[i][j] = p;
                p = (int64_t)((__int128)p * al[i] % q);
            }
        }

        // Gauss-Jordan invert leading r x r Vandermonde block
        std::vector<std::vector<int64_t>> M(r, std::vector<int64_t>(2 * r, 0));
        for (int i = 0; i < r; i++) {
            for (int j = 0; j < r; j++) M[i][j] = G[i][j];
            M[i][i + r] = 1;
        }
        for (int c = 0; c < r; c++) {
            int p = c;
            while (p < r && M[p][c] % q == 0) p++;
            if (p == r) throw std::runtime_error("singular Vandermonde");
            if (p != c) std::swap(M[c], M[p]);
            int64_t iv = modinv(M[c][c], q);
            for (int j = 0; j < 2 * r; j++) M[c][j] = (int64_t)((__int128)M[c][j] * iv % q);
            for (int i = 0; i < r; i++) {
                if (i != c) {
                    int64_t t = M[i][c];
                    for (int j = 0; j < 2 * r; j++) {
                        M[i][j] = (M[i][j] - (int64_t)((__int128)t * M[c][j] % q) + q) % q;
                    }
                }
            }
        }
        for (int i = 0; i < r; i++) {
            for (int j = 0; j < d; j++) {
                int64_t x = 0;
                for (int k = 0; k < r; k++) {
                    x = (x + (int64_t)((__int128)M[i][k + r] * G[k][j] % q)) % q;
                }
                S[i][j] = x;
            }
        }
    } else if (sp.family == "MOD_NEGA") {
        if (r * 2 != d) throw std::runtime_error("MOD_NEGA requires rank == dim / 2");
        ShaCtrDrbg rng(sp.param);
        std::vector<int64_t> a(r);
        for (int i = 0; i < r; i++) a[i] = rng.next_mod_q(q);
        for (int i = 0; i < r; i++) {
            S[i][i] = 1;
            for (int j = 0; j < r; j++) {
                int64_t val = (j >= i) ? a[j - i] : ((q - a[r + j - i]) % q);
                S[i][r + j] = val;
            }
        }
    } else if (sp.family == "RAND_QARY") {
        ShaCtrDrbg rng(sp.param);
        for (int i = 0; i < r; i++) {
            S[i][i] = 1;
            for (int j = r; j < d; j++) {
                S[i][j] = rng.next_mod_q(q);
            }
        }
    } else {
        throw std::runtime_error("unknown family: " + sp.family);
    }

    for (int i = 0; i < r; i++) {
        for (int j = 0; j < r; j++) {
            if (S[i][j] != (i == j ? 1 : 0)) throw std::runtime_error("S leading block not identity");
        }
    }
    return S;
}

bool vec_in_L(const std::vector<std::vector<int64_t>>& S, int dim, int rank, int64_t q, const int64_t* v) {
    int64_t c[MAX_DIM];
    for (int k = 0; k < rank; k++) {
        c[k] = ((v[k] % q) + q) % q;
    }
    for (int j = 0; j < dim; j++) {
        int64_t vj = ((v[j] % q) + q) % q;
        __int128 acc = 0;
        for (int k = 0; k < rank; k++) {
            acc += (__int128)c[k] * S[k][j];
        }
        if ((int64_t)(acc % q) != vj) return false;
    }
    return true;
}

mpz_class exact_vec_norm2(const int64_t* v, int dim) {
    mpz_class nn = 0;
    for (int c = 0; c < dim; c++) {
        mpz_class vc((long)v[c]);
        nn += vc * vc;
    }
    return nn;
}

struct ExactBareissGSO {
    int dim = 0;
    std::vector<mpq_class> norm_q;
    std::vector<std::vector<mpq_class>> mu_q;
    std::vector<uint64_t> norm_lo;
    std::vector<std::vector<int64_t>> mu_lo;
    std::vector<std::vector<int64_t>> mu_hi;
    mpz_class det2;
    bool fp_ok = true;
};

ExactBareissGSO exact_bareiss_gso(const std::vector<std::vector<int64_t>>& B, int dim) {
    std::vector<std::vector<mpz_class>> A(dim, std::vector<mpz_class>(dim));
    for (int i = 0; i < dim; i++) {
        for (int j = i; j < dim; j++) {
            mpz_class d = 0;
            for (int c = 0; c < dim; c++) {
                d += mpz_class((long)B[i][c]) * mpz_class((long)B[j][c]);
            }
            A[i][j] = d;
            A[j][i] = d;
        }
    }

    ExactBareissGSO out;
    out.dim = dim;
    out.norm_q.resize(dim);
    out.mu_q.assign(dim, std::vector<mpq_class>(dim, mpq_class(0)));
    out.norm_lo.assign(dim, 0);
    out.mu_lo.assign(dim, std::vector<int64_t>(dim, 0));
    out.mu_hi.assign(dim, std::vector<int64_t>(dim, 0));

    mpz_class prev = 1;
    mpz_class num_s, q_lo, q_hi;

    for (int k = 0; k < dim; k++) {
        mpz_class piv = A[k][k];
        if (piv <= 0) throw std::runtime_error("non-positive pivot in Bareiss (dependent basis)");
        out.norm_q[k] = mpq_class(piv, prev);
        out.norm_q[k].canonicalize();

        mpz_mul_2exp(num_s.get_mpz_t(), piv.get_mpz_t(), SHIFT);
        mpz_fdiv_q(q_lo.get_mpz_t(), num_s.get_mpz_t(), prev.get_mpz_t());
        if (q_lo <= 0 || !q_lo.fits_ulong_p() || q_lo.get_ui() > (1ULL << 62)) {
            out.fp_ok = false;
        } else {
            out.norm_lo[k] = (uint64_t)q_lo.get_ui();
        }

        for (int j = k + 1; j < dim; j++) {
            out.mu_q[j][k] = mpq_class(A[j][k], piv);
            out.mu_q[j][k].canonicalize();
            mpz_mul_2exp(num_s.get_mpz_t(), A[j][k].get_mpz_t(), SHIFT);
            mpz_fdiv_q(q_lo.get_mpz_t(), num_s.get_mpz_t(), piv.get_mpz_t());
            mpz_cdiv_q(q_hi.get_mpz_t(), num_s.get_mpz_t(), piv.get_mpz_t());
            if (!q_lo.fits_slong_p() || !q_hi.fits_slong_p()) {
                out.fp_ok = false;
            } else {
                long long lo = q_lo.get_si();
                long long hi = q_hi.get_si();
                if (std::llabs(lo) > (1LL << 52) || std::llabs(hi) > (1LL << 52)) {
                    out.fp_ok = false;
                } else {
                    out.mu_lo[j][k] = (int64_t)lo;
                    out.mu_hi[j][k] = (int64_t)hi;
                }
            }
        }
        for (int i = k + 1; i < dim; i++) {
            for (int j = i; j < dim; j++) {
                mpz_class t = piv * A[i][j] - A[i][k] * A[j][k];
                mpz_divexact(A[i][j].get_mpz_t(), t.get_mpz_t(), prev.get_mpz_t());
                A[j][i] = A[i][j];
            }
        }
        prev = piv;
    }
    out.det2 = prev;
    return out;
}

void classic_exact_gso_check(const std::vector<std::vector<int64_t>>& B, int dim, const ExactBareissGSO& G) {
    std::vector<std::vector<mpq_class>> bs(dim, std::vector<mpq_class>(dim));
    std::vector<mpq_class> norm(dim);
    std::vector<std::vector<mpq_class>> mu(dim, std::vector<mpq_class>(dim, 0));
    for (int i = 0; i < dim; i++) {
        for (int c = 0; c < dim; c++) bs[i][c] = mpq_class((long)B[i][c]);
        for (int j = 0; j < i; j++) {
            mpq_class d = 0;
            for (int c = 0; c < dim; c++) d += mpq_class((long)B[i][c]) * bs[j][c];
            mu[i][j] = d / norm[j];
            for (int c = 0; c < dim; c++) bs[i][c] -= mu[i][j] * bs[j][c];
        }
        mpq_class s = 0;
        for (int c = 0; c < dim; c++) s += bs[i][c] * bs[i][c];
        norm[i] = s;
    }
    for (int i = 0; i < dim; i++) {
        if (norm[i] != G.norm_q[i]) throw std::runtime_error("Bareiss vs classic exact GSO norm mismatch");
        for (int j = 0; j < i; j++) {
            if (mu[i][j] != G.mu_q[i][j]) throw std::runtime_error("Bareiss vs classic exact GSO mu mismatch");
        }
    }
}

struct EnumTask {
    std::array<int64_t, MAX_DIM> z{};
    int i = 0;
    unsigned __int128 partial_lo = 0;
    mpq_class partial_q = 0;
    bool all_zero = true;
};

struct VerifierEnum {
    const std::vector<std::vector<int64_t>>& B;
    const ExactBareissGSO& G;
    int dim;
    uint64_t r2;
    mpz_class r2_mpz;
    bool collect_all;
    std::atomic<bool>* stop_flag = nullptr;

    std::array<int64_t, MAX_DIM> z{};
    uint64_t nodes = 0;
    uint64_t exact_fallbacks = 0;
    bool found_any = false;
    std::vector<std::vector<int64_t>> found_vecs;

    VerifierEnum(const std::vector<std::vector<int64_t>>& B_, const ExactBareissGSO& G_,
                 int dim_, uint64_t r2_, bool collect_all_, std::atomic<bool>* sf)
        : B(B_), G(G_), dim(dim_), r2(r2_), r2_mpz(mpz_class((unsigned long)r2_)),
          collect_all(collect_all_), stop_flag(sf) {
        if (sizeof(unsigned long) < 8) {
            r2_mpz = (mpz_class((unsigned long)(r2_ >> 32)) << 32) | mpz_class((unsigned long)(r2_ & 0xffffffffULL));
        }
    }

    bool leaf_check() {
        bool nz = false;
        for (int t = 0; t < dim; t++) {
            if (z[t] != 0) { nz = true; break; }
        }
        if (!nz) return false;

        std::array<__int128, MAX_DIM> vec{};
        for (int r = 0; r < dim; r++) {
            int64_t zr = z[r];
            if (zr != 0) {
                for (int c = 0; c < dim; c++) {
                    vec[c] += (__int128)zr * B[r][c];
                }
            }
        }
        bool ok = false;
        if (r2 < (1ULL << 60)) {
            unsigned __int128 nn = 0;
            bool overflow = false;
            for (int c = 0; c < dim; c++) {
                __int128 xc = vec[c];
                __int128 ax = xc < 0 ? -xc : xc;
                if (ax > ((__int128)1 << 60)) { overflow = true; break; }
                unsigned __int128 sq = (unsigned __int128)ax * (unsigned __int128)ax;
                if (sq > (unsigned __int128)r2 || nn > (unsigned __int128)r2 - sq) {
                    overflow = true;
                    break;
                }
                nn += sq;
            }
            if (!overflow && nn <= (unsigned __int128)r2) ok = true;
        } else {
            mpz_class nn = 0;
            for (int c = 0; c < dim; c++) {
                __int128 xc = vec[c];
                bool neg = xc < 0;
                unsigned __int128 ux = neg ? (unsigned __int128)(-xc) : (unsigned __int128)xc;
                uint64_t limbs[2] = {(uint64_t)ux, (uint64_t)(ux >> 64)};
                mpz_class vz;
                mpz_import(vz.get_mpz_t(), 2, -1, sizeof(uint64_t), 0, 0, limbs);
                if (neg) vz = -vz;
                nn += vz * vz;
            }
            ok = (nn <= r2_mpz);
        }

        if (!ok) return false;
        found_any = true;
        if (collect_all) {
            std::vector<int64_t> v(dim);
            // Canonicalize +/- pair: first nonzero coordinate strictly positive
            int sign = 1;
            for (int c = 0; c < dim; c++) {
                if (vec[c] != 0) {
                    sign = (vec[c] < 0) ? -1 : 1;
                    break;
                }
            }
            for (int c = 0; c < dim; c++) {
                v[c] = (int64_t)(sign * vec[c]);
            }
            found_vecs.push_back(std::move(v));
            return false; // keep enumerating
        }
        if (stop_flag) stop_flag->store(true, std::memory_order_relaxed);
        return true;
    }

    mpq_class exact_prefix_norm(int i) const {
        mpq_class partial = 0;
        for (int t = dim - 1; t > i; t--) {
            mpq_class st = 0;
            for (int j = t + 1; j < dim; j++) {
                if (z[j] != 0) st += mpq_class((long)z[j]) * G.mu_q[j][t];
            }
            mpq_class term = mpq_class((long)z[t]) + st;
            partial += term * term * G.norm_q[t];
        }
        return partial;
    }

    bool rec_exact(int i, const mpq_class& partial, bool all_zero) {
        if (stop_flag && stop_flag->load(std::memory_order_relaxed)) return false;
        if (i < 0) return leaf_check();
        mpq_class rem = mpq_class(r2_mpz) - partial;
        if (rem < 0) return false;

        mpq_class s = 0;
        for (int j = i + 1; j < dim; j++) {
            if (z[j] != 0) s += mpq_class((long)z[j]) * G.mu_q[j][i];
        }
        mpz_class qm;
        mpq_class negs = -s;
        mpz_fdiv_q(qm.get_mpz_t(), negs.get_num_mpz_t(), negs.get_den_mpz_t());
        int64_t m = qm.fits_slong_p() ? (int64_t)qm.get_si() : 0;
        if (!qm.fits_slong_p()) throw std::runtime_error("enum centre overflow");

        if (all_zero) {
            // z[i] >= 0 only (symmetry breaking)
            for (int64_t zi = 0;; zi++) {
                mpq_class term = mpq_class((long)zi) + s;
                mpq_class add = term * term * G.norm_q[i];
                if (add > rem) break;
                z[i] = zi;
                nodes++;
                if (rec_exact(i - 1, partial + add, zi == 0)) {
                    if (!collect_all) return true;
                }
            }
            z[i] = 0;
            return false;
        }

        for (int64_t k = 0;; k++) {
            bool leftout = false, rightout = false;
            int64_t vals[2] = {m + k, m - k};
            int nv = (k == 0 ? 1 : 2);
            for (int h = 0; h < nv; h++) {
                int64_t zi = vals[h];
                mpq_class term = mpq_class((long)zi) + s;
                mpq_class add = term * term * G.norm_q[i];
                bool ok = (add <= rem);
                if (h == 0) rightout = !ok;
                else leftout = !ok;
                if (ok) {
                    z[i] = zi;
                    nodes++;
                    if (rec_exact(i - 1, partial + add, false)) {
                        if (!collect_all) return true;
                    }
                }
            }
            if (k > 0 && leftout && rightout) break;
        }
        z[i] = 0;
        return false;
    }

    bool rec_fp(int i, unsigned __int128 partial_lo, bool all_zero) {
        if (stop_flag && stop_flag->load(std::memory_order_relaxed)) return false;
        if (i < 0) return leaf_check();
        const unsigned __int128 R2_SCALED = (unsigned __int128)r2 << SHIFT;
        if (partial_lo > R2_SCALED) return false;
        const unsigned __int128 rem_lo = R2_SCALED - partial_lo;

        __int128 s_lo = 0, s_hi = 0;
        for (int j = i + 1; j < dim; j++) {
            int64_t zj = z[j];
            if (zj > 0) {
                s_lo += (__int128)zj * G.mu_lo[j][i];
                s_hi += (__int128)zj * G.mu_hi[j][i];
            } else if (zj < 0) {
                s_lo += (__int128)zj * G.mu_hi[j][i];
                s_hi += (__int128)zj * G.mu_lo[j][i];
            }
        }
        unsigned __int128 nlo = G.norm_lo[i];

        if (all_zero) {
            // s_lo = s_hi = 0 since all z[j] == 0
            for (int64_t zi = 0;; zi++) {
                if (zi >= (1LL << 28)) {
                    exact_fallbacks++;
                    return rec_exact(i, exact_prefix_norm(i), true);
                }
                unsigned __int128 d_min = (unsigned __int128)zi << SHIFT;
                unsigned __int128 add_lo = 0;
                if (d_min >= (1ULL << 48)) {
                    exact_fallbacks++;
                    return rec_exact(i, exact_prefix_norm(i), true);
                } else if (d_min > 0) {
                    unsigned __int128 sq = (d_min * d_min) >> SHIFT;
                    if (nlo > 0 && sq > (~(unsigned __int128)0) / nlo) {
                        exact_fallbacks++;
                        return rec_exact(i, exact_prefix_norm(i), true);
                    }
                    add_lo = (sq * nlo) >> SHIFT;
                }
                if (add_lo > rem_lo) break;
                z[i] = zi;
                nodes++;
                if (rec_fp(i - 1, partial_lo + add_lo, zi == 0)) {
                    if (!collect_all) return true;
                }
            }
            z[i] = 0;
            return false;
        }

        long double mid = -((long double)s_lo + (long double)s_hi) / (2.0L * (long double)SCALE_U);
        int64_t m = std::llround(mid);

        for (int64_t k = 0;; k++) {
            bool leftout = false, rightout = false;
            int64_t vals[2] = {m + k, m - k};
            int nv = (k == 0 ? 1 : 2);
            for (int h = 0; h < nv; h++) {
                int64_t zi = vals[h];
                if (std::llabs(zi) >= (1LL << 28)) {
                    exact_fallbacks++;
                    return rec_exact(i, exact_prefix_norm(i), false);
                }
                __int128 z_s = (__int128)zi * SCALE_I;
                __int128 t_lo = z_s + s_lo;
                __int128 t_hi = z_s + s_hi;
                unsigned __int128 d_min = 0;
                if (t_lo > 0) d_min = (unsigned __int128)t_lo;
                else if (t_hi < 0) d_min = (unsigned __int128)(-t_hi);

                unsigned __int128 add_lo = 0;
                if (d_min >= (1ULL << 48)) {
                    exact_fallbacks++;
                    return rec_exact(i, exact_prefix_norm(i), false);
                } else if (d_min > 0) {
                    unsigned __int128 sq = (d_min * d_min) >> SHIFT;
                    if (nlo > 0 && sq > (~(unsigned __int128)0) / nlo) {
                        exact_fallbacks++;
                        return rec_exact(i, exact_prefix_norm(i), false);
                    }
                    add_lo = (sq * nlo) >> SHIFT;
                }

                bool ok = (add_lo <= rem_lo);
                if (h == 0) rightout = !ok;
                else leftout = !ok;
                if (ok) {
                    z[i] = zi;
                    nodes++;
                    if (rec_fp(i - 1, partial_lo + add_lo, false)) {
                        if (!collect_all) return true;
                    }
                }
            }
            if (k > 0 && leftout && rightout) {
                if (std::llabs(m + k) >= (1LL << 28) || std::llabs(m - k) >= (1LL << 28)) {
                    exact_fallbacks++;
                    return rec_exact(i, exact_prefix_norm(i), false);
                }
                __int128 rp = (__int128)(m + k) * SCALE_I + s_lo;
                __int128 lp = (__int128)(m - k) * SCALE_I + s_hi;
                if (rp >= 0 && lp <= 0) break;
            }
        }
        z[i] = 0;
        return false;
    }
};

// Expand top levels into independent tasks for OpenMP parallel verification
std::vector<EnumTask> build_frontier(
    const std::vector<std::vector<int64_t>>& B, const ExactBareissGSO& G,
    int dim, uint64_t r2, int target_tasks, uint64_t& frontier_nodes,
    uint64_t& frontier_fallbacks, bool& found_early,
    std::vector<std::vector<int64_t>>& early_vecs, bool collect_all)
{
    std::vector<EnumTask> cur;
    EnumTask root;
    root.i = dim - 1;
    root.partial_lo = 0;
    root.partial_q = 0;
    root.all_zero = true;
    cur.push_back(root);

    bool use_fp = G.fp_ok && (r2 < (1ULL << 60));
    const unsigned __int128 R2_SCALED = (unsigned __int128)r2 << SHIFT;
    mpz_class r2_mpz((unsigned long)(r2 >> 32));
    r2_mpz = (r2_mpz << 32) | mpz_class((unsigned long)(r2 & 0xffffffffULL));

    for (int depth = 0; depth < std::min(dim - 1, 10) && (int)cur.size() < target_tasks; depth++) {
        std::vector<EnumTask> nxt;
        bool aborted_to_serial = false;
        for (size_t ti = 0; ti < cur.size(); ti++) {
            if ((int)nxt.size() >= target_tasks * 4) {
                // Stop expanding once task budget is met, preserving every remaining
                // unexpanded subtree intact so tasks form a disjoint exhaustive partition.
                for (size_t rem_i = ti; rem_i < cur.size(); rem_i++) {
                    nxt.push_back(cur[rem_i]);
                }
                break;
            }
            const auto& t = cur[ti];
            if (t.i < 0) {
                nxt.push_back(t);
                continue;
            }
            int i = t.i;
            if (!use_fp) {
                mpq_class rem = mpq_class(r2_mpz) - t.partial_q;
                if (rem < 0) continue;
                mpq_class s = 0;
                for (int j = i + 1; j < dim; j++) {
                    if (t.z[j] != 0) s += mpq_class((long)t.z[j]) * G.mu_q[j][i];
                }
                if (t.all_zero) {
                    for (int64_t zi = 0;; zi++) {
                        mpq_class term = mpq_class((long)zi) + s;
                        mpq_class add = term * term * G.norm_q[i];
                        if (add > rem) break;
                        EnumTask ch = t;
                        ch.z[i] = zi;
                        ch.i = i - 1;
                        ch.partial_q = t.partial_q + add;
                        ch.all_zero = (zi == 0);
                        frontier_nodes++;
                        nxt.push_back(std::move(ch));
                    }
                } else {
                    mpz_class qm;
                    mpq_class negs = -s;
                    mpz_fdiv_q(qm.get_mpz_t(), negs.get_num_mpz_t(), negs.get_den_mpz_t());
                    if (!qm.fits_slong_p()) { aborted_to_serial = true; break; }
                    int64_t m = qm.get_si();
                    for (int64_t k = 0;; k++) {
                        bool leftout = false, rightout = false;
                        int64_t vals[2] = {m + k, m - k};
                        int nv = (k == 0 ? 1 : 2);
                        for (int h = 0; h < nv; h++) {
                            int64_t zi = vals[h];
                            mpq_class term = mpq_class((long)zi) + s;
                            mpq_class add = term * term * G.norm_q[i];
                            bool ok = (add <= rem);
                            if (h == 0) rightout = !ok; else leftout = !ok;
                            if (ok) {
                                EnumTask ch = t;
                                ch.z[i] = zi;
                                ch.i = i - 1;
                                ch.partial_q = t.partial_q + add;
                                ch.all_zero = false;
                                frontier_nodes++;
                                nxt.push_back(std::move(ch));
                            }
                        }
                        if (k > 0 && leftout && rightout) break;
                    }
                }
            } else {
                if (t.partial_lo > R2_SCALED) continue;
                unsigned __int128 rem_lo = R2_SCALED - t.partial_lo;
                __int128 s_lo = 0, s_hi = 0;
                for (int j = i + 1; j < dim; j++) {
                    int64_t zj = t.z[j];
                    if (zj > 0) {
                        s_lo += (__int128)zj * G.mu_lo[j][i];
                        s_hi += (__int128)zj * G.mu_hi[j][i];
                    } else if (zj < 0) {
                        s_lo += (__int128)zj * G.mu_hi[j][i];
                        s_hi += (__int128)zj * G.mu_lo[j][i];
                    }
                }
                unsigned __int128 nlo = G.norm_lo[i];
                if (t.all_zero) {
                    for (int64_t zi = 0;; zi++) {
                        if (zi >= (1LL << 28)) { aborted_to_serial = true; break; }
                        unsigned __int128 d_min = (unsigned __int128)zi << SHIFT;
                        if (d_min >= (1ULL << 48)) { aborted_to_serial = true; break; }
                        unsigned __int128 add_lo = 0;
                        if (d_min > 0) {
                            unsigned __int128 sq = (d_min * d_min) >> SHIFT;
                            if (nlo > 0 && sq > (~(unsigned __int128)0) / nlo) { aborted_to_serial = true; break; }
                            add_lo = (sq * nlo) >> SHIFT;
                        }
                        if (add_lo > rem_lo) break;
                        EnumTask ch = t;
                        ch.z[i] = zi;
                        ch.i = i - 1;
                        ch.partial_lo = t.partial_lo + add_lo;
                        ch.all_zero = (zi == 0);
                        frontier_nodes++;
                        nxt.push_back(std::move(ch));
                    }
                } else {
                    long double mid = -((long double)s_lo + (long double)s_hi) / (2.0L * (long double)SCALE_U);
                    int64_t m = std::llround(mid);
                    for (int64_t k = 0;; k++) {
                        bool leftout = false, rightout = false;
                        int64_t vals[2] = {m + k, m - k};
                        int nv = (k == 0 ? 1 : 2);
                        for (int h = 0; h < nv; h++) {
                            int64_t zi = vals[h];
                            if (std::llabs(zi) >= (1LL << 28)) { aborted_to_serial = true; break; }
                            __int128 z_s = (__int128)zi * SCALE_I;
                            __int128 t_lo = z_s + s_lo;
                            __int128 t_hi = z_s + s_hi;
                            unsigned __int128 d_min = 0;
                            if (t_lo > 0) d_min = (unsigned __int128)t_lo;
                            else if (t_hi < 0) d_min = (unsigned __int128)(-t_hi);
                            unsigned __int128 add_lo = 0;
                            if (d_min >= (1ULL << 48)) { aborted_to_serial = true; break; }
                            if (d_min > 0) {
                                unsigned __int128 sq = (d_min * d_min) >> SHIFT;
                                if (nlo > 0 && sq > (~(unsigned __int128)0) / nlo) { aborted_to_serial = true; break; }
                                add_lo = (sq * nlo) >> SHIFT;
                            }
                            bool ok = (add_lo <= rem_lo);
                            if (h == 0) rightout = !ok; else leftout = !ok;
                            if (ok) {
                                EnumTask ch = t;
                                ch.z[i] = zi;
                                ch.i = i - 1;
                                ch.partial_lo = t.partial_lo + add_lo;
                                ch.all_zero = false;
                                frontier_nodes++;
                                nxt.push_back(std::move(ch));
                            }
                        }
                        if (aborted_to_serial) break;
                        if (k > 0 && leftout && rightout) {
                            if (std::llabs(m + k) >= (1LL << 28) || std::llabs(m - k) >= (1LL << 28)) {
                                aborted_to_serial = true;
                                break;
                            }
                            __int128 rp = (__int128)(m + k) * SCALE_I + s_lo;
                            __int128 lp = (__int128)(m - k) * SCALE_I + s_hi;
                            if (rp >= 0 && lp <= 0) break;
                        }
                    }
                }
            }
            if (aborted_to_serial) break;
        }
        if (aborted_to_serial) {
            // Fall back cleanly to single root task on exact GMP
            frontier_fallbacks++;
            cur.clear();
            root.partial_q = 0;
            root.partial_lo = 0;
            cur.push_back(root);
            return cur;
        }
        cur = std::move(nxt);
        if (cur.empty()) break;
    }

    // Check any depth-0 leaves if dim was tiny (not expected, but sound)
    (void)B;
    (void)found_early;
    (void)early_vecs;
    (void)collect_all;
    return cur;
}

struct CertRecord {
    uint32_t inst_id = 0;
    uint16_t dim = 0;
    uint16_t rank = 0;
    uint32_t q = 0;
    uint32_t zeta = 0;
    uint8_t tag = 0;
    uint64_t r_low = 0;
    uint64_t r_upper = 0;
    std::vector<int64_t> witness;
    std::vector<std::vector<int64_t>> t4_vecs;
    std::vector<std::vector<int64_t>> B;
};

template <typename T>
bool read_pod(std::istream& is, T& val) {
    return static_cast<bool>(is.read(reinterpret_cast<char*>(&val), sizeof(T)));
}

}  // namespace

int main(int argc, char** argv) {
    std::string cert_path, spec_path, pin_spec_sha;
    int threads = 12;
    bool self_check_classic = true;
    bool subset_mode = false;

    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--cert" && i + 1 < argc) cert_path = argv[++i];
        else if (a == "--spec" && i + 1 < argc) spec_path = argv[++i];
        else if (a == "--pin-spec-sha256" && i + 1 < argc) pin_spec_sha = argv[++i];
        else if (a == "--threads" && i + 1 < argc) {
            try { threads = std::stoi(argv[++i]); } catch (...) { threads = 0; }
        }
        else if (a == "--no-classic-check") self_check_classic = false;
        else if (a == "--subset") subset_mode = true;
    }
    if (threads < 1 || threads > 12) {
        std::cerr << "FAIL_BAD_THREADS threads must be between 1 and 12 (got " << threads << ")\n";
        return 2;
    }
    if (cert_path.empty() || spec_path.empty()) {
        std::cerr << "usage: ladder_verify --cert ladder_cert.bin --spec ladder_spec.tsv [--threads 12] [--pin-spec-sha256 hex]\n";
        return 2;
    }
    omp_set_num_threads(threads);

    // 1. Load and hash ladder_spec.tsv
    std::ifstream sf_bin(spec_path, std::ios::binary);
    if (!sf_bin) { std::cerr << "FAIL_OPEN_SPEC\n"; return 2; }
    std::string spec_bytes((std::istreambuf_iterator<char>(sf_bin)), std::istreambuf_iterator<char>());
    auto spec_sha_raw = sha256_raw(reinterpret_cast<const uint8_t*>(spec_bytes.data()), spec_bytes.size());
    std::string spec_sha_hex = to_hex(spec_sha_raw);
    if (!pin_spec_sha.empty() && spec_sha_hex != pin_spec_sha) {
        std::cerr << "FAIL_SPEC_NOT_PINNED got=" << spec_sha_hex << " expected=" << pin_spec_sha << "\n";
        return 1;
    }

    std::istringstream sf_txt(spec_bytes);
    std::string line;
    std::getline(sf_txt, line); // header
    std::vector<SpecInst> specs;
    while (std::getline(sf_txt, line)) {
        if (line.empty()) continue;
        std::stringstream ls(line);
        SpecInst sp;
        std::string id_s, rung_s, dim_s, rank_s, q_s, zeta_s, gh_s;
        if (!std::getline(ls, id_s, '\t') ||
            !std::getline(ls, sp.name, '\t') ||
            !std::getline(ls, rung_s, '\t') ||
            !std::getline(ls, sp.family, '\t') ||
            !std::getline(ls, dim_s, '\t') ||
            !std::getline(ls, rank_s, '\t') ||
            !std::getline(ls, q_s, '\t') ||
            !std::getline(ls, zeta_s, '\t') ||
            !std::getline(ls, sp.param, '\t') ||
            !std::getline(ls, gh_s, '\t')) {
            std::cerr << "FAIL_SPEC_MALFORMED\n";
            return 1;
        }
        sp.inst_id = (uint32_t)std::stoul(id_s);
        sp.rung = std::stoi(rung_s);
        sp.dim = std::stoi(dim_s);
        sp.rank = std::stoi(rank_s);
        sp.q = std::stoll(q_s);
        sp.zeta = std::stoll(zeta_s);
        sp.gh = std::stod(gh_s);
        if (sp.dim <= 0 || sp.dim > MAX_DIM || sp.rank <= 0 || sp.rank >= sp.dim) {
            std::cerr << "FAIL_SPEC_BOUNDS inst=" << sp.inst_id << "\n";
            return 1;
        }
        specs.push_back(std::move(sp));
    }

    // 2. Load certificate
    std::ifstream bf(cert_path, std::ios::binary);
    if (!bf) { std::cerr << "FAIL_OPEN_CERT\n"; return 2; }

    char magic[8]{};
    uint32_t version = 0, cnt = 0;
    std::array<uint8_t, 32> cert_spec_sha{};
    bf.read(magic, 8);
    read_pod(bf, version);
    read_pod(bf, cnt);
    bf.read(reinterpret_cast<char*>(cert_spec_sha.data()), 32);
    if (!bf || std::string(magic, 8) != "GCYSVPL1" || version != 1) {
        std::cerr << "FAIL_CERT_HEADER\n";
        return 1;
    }
    if (cert_spec_sha != spec_sha_raw) {
        std::cerr << "FAIL_SPEC_NOT_PINNED cert=" << to_hex(cert_spec_sha) << " spec=" << spec_sha_hex << "\n";
        return 1;
    }
    if (!subset_mode && cnt != specs.size()) {
        std::cerr << "FAIL_INSTANCE_COUNT got=" << cnt << " expected=" << specs.size() << "\n";
        return 1;
    }

    std::vector<CertRecord> recs(cnt);
    std::vector<uint32_t> spec_idx_of(cnt);
    for (uint32_t idx = 0; idx < cnt; idx++) {
        CertRecord& r = recs[idx];
        if (!read_pod(bf, r.inst_id) || !read_pod(bf, r.dim) || !read_pod(bf, r.rank) ||
            !read_pod(bf, r.q) || !read_pod(bf, r.zeta) || !read_pod(bf, r.tag) ||
            !read_pod(bf, r.r_low) || !read_pod(bf, r.r_upper)) {
            std::cerr << "FAIL_TRUNCATED_CERT record=" << idx << "\n";
            return 1;
        }
        uint32_t s_idx = subset_mode ? r.inst_id : idx;
        if (s_idx >= specs.size()) {
            std::cerr << "FAIL_INSTANCE_ID_MISMATCH idx=" << idx << " got=" << r.inst_id << "\n";
            return 1;
        }
        spec_idx_of[idx] = s_idx;
        const SpecInst& sp = specs[s_idx];
        if (r.inst_id != sp.inst_id) {
            std::cerr << "FAIL_INSTANCE_ID_MISMATCH idx=" << idx << " got=" << r.inst_id << " expected=" << sp.inst_id << "\n";
            return 1;
        }
        if ((int)r.dim != sp.dim) {
            std::cerr << "FAIL_PARAM_MISMATCH_DIM inst=" << r.inst_id << "\n";
            return 1;
        }
        if ((int)r.rank != sp.rank) {
            std::cerr << "FAIL_PARAM_MISMATCH_RANK inst=" << r.inst_id << "\n";
            return 1;
        }
        if ((int64_t)r.q != sp.q) {
            std::cerr << "FAIL_PARAM_MISMATCH_Q inst=" << r.inst_id << " got=" << r.q << " expected=" << sp.q << "\n";
            return 1;
        }
        if ((int64_t)r.zeta != sp.zeta) {
            std::cerr << "FAIL_PARAM_MISMATCH_ZETA inst=" << r.inst_id << "\n";
            return 1;
        }

        if (r.tag == TAG_T1_WITNESS || r.tag == TAG_T3_EXACT || r.tag == TAG_T5_GAP) {
            std::vector<int32_t> w32(r.dim);
            if (!bf.read(reinterpret_cast<char*>(w32.data()), r.dim * sizeof(int32_t))) {
                std::cerr << "FAIL_TRUNCATED_CERT witness inst=" << r.inst_id << "\n";
                return 1;
            }
            r.witness.resize(r.dim);
            for (int c = 0; c < r.dim; c++) r.witness[c] = w32[c];
        } else if (r.tag == TAG_T4_COMPLETE) {
            uint32_t nv = 0;
            if (!read_pod(bf, nv) || nv > 1000000U) {
                std::cerr << "FAIL_TRUNCATED_CERT t4_count inst=" << r.inst_id << "\n";
                return 1;
            }
            std::vector<int32_t> buf((size_t)nv * r.dim);
            if (nv > 0 && !bf.read(reinterpret_cast<char*>(buf.data()), buf.size() * sizeof(int32_t))) {
                std::cerr << "FAIL_TRUNCATED_CERT t4_vecs inst=" << r.inst_id << "\n";
                return 1;
            }
            r.t4_vecs.assign(nv, std::vector<int64_t>(r.dim));
            for (uint32_t vi = 0; vi < nv; vi++) {
                for (int c = 0; c < r.dim; c++) r.t4_vecs[vi][c] = buf[(size_t)vi * r.dim + c];
            }
        } else if (r.tag != TAG_T2_EXCLUSION) {
            std::cerr << "FAIL_BAD_TAG inst=" << r.inst_id << " tag=" << (int)r.tag << "\n";
            return 1;
        }

        if (r.tag == TAG_T2_EXCLUSION || r.tag == TAG_T3_EXACT || r.tag == TAG_T4_COMPLETE || r.tag == TAG_T5_GAP) {
            uint8_t width = 0;
            if (!read_pod(bf, width)) {
                std::cerr << "FAIL_TRUNCATED_CERT width inst=" << r.inst_id << "\n";
                return 1;
            }
            r.B.assign(r.dim, std::vector<int64_t>(r.dim));
            if (width == 1) {
                std::vector<int16_t> mat((size_t)r.dim * r.dim);
                if (!bf.read(reinterpret_cast<char*>(mat.data()), mat.size() * sizeof(int16_t))) {
                    std::cerr << "FAIL_TRUNCATED_CERT basis16 inst=" << r.inst_id << "\n";
                    return 1;
                }
                for (int row = 0; row < r.dim; row++)
                    for (int col = 0; col < r.dim; col++)
                        r.B[row][col] = mat[(size_t)row * r.dim + col];
            } else if (width == 2) {
                std::vector<int32_t> mat((size_t)r.dim * r.dim);
                if (!bf.read(reinterpret_cast<char*>(mat.data()), mat.size() * sizeof(int32_t))) {
                    std::cerr << "FAIL_TRUNCATED_CERT basis32 inst=" << r.inst_id << "\n";
                    return 1;
                }
                for (int row = 0; row < r.dim; row++)
                    for (int col = 0; col < r.dim; col++)
                        r.B[row][col] = mat[(size_t)row * r.dim + col];
            } else {
                std::cerr << "FAIL_BAD_WIDTH inst=" << r.inst_id << " width=" << (int)width << "\n";
                return 1;
            }
        }
    }
    char extra = 0;
    if (bf.read(&extra, 1)) {
        std::cerr << "FAIL_TRAILING_BYTES\n";
        return 1;
    }

    auto wall0 = std::chrono::steady_clock::now();

    // 3. Phase 1: Validate tags, witnesses, lattice memberships, and exact Bareiss det^2
    std::vector<ExactBareissGSO> gsos(cnt);
    std::vector<bool> need_enum(cnt, false);
    uint64_t zero_node_gso = 0;
    uint64_t t1_cnt = 0, t2_cnt = 0, t3_cnt = 0, t4_cnt = 0, t5_cnt = 0;

    for (uint32_t idx = 0; idx < cnt; idx++) {
        const auto& sp = specs[spec_idx_of[idx]];
        const auto& r = recs[idx];
        auto S = make_S(sp);

        if (r.tag == TAG_T1_WITNESS) t1_cnt++;
        else if (r.tag == TAG_T2_EXCLUSION) t2_cnt++;
        else if (r.tag == TAG_T3_EXACT) t3_cnt++;
        else if (r.tag == TAG_T4_COMPLETE) t4_cnt++;
        else if (r.tag == TAG_T5_GAP) t5_cnt++;

        if (r.tag == TAG_T3_EXACT) {
            if (r.r_low + 1ULL != r.r_upper) {
                std::cerr << "FAIL_T3_GAP_NONZERO inst=" << r.inst_id << " r_low=" << r.r_low << " r_upper=" << r.r_upper << "\n";
                return 1;
            }
        } else if (r.tag == TAG_T5_GAP) {
            if (r.r_low == 0 || r.r_low >= r.r_upper) {
                std::cerr << "FAIL_GAP_BOUNDS inst=" << r.inst_id << " r_low=" << r.r_low << " r_upper=" << r.r_upper << "\n";
                return 1;
            }
        } else if (r.tag == TAG_T2_EXCLUSION) {
            if (r.r_low == 0) {
                std::cerr << "FAIL_T2_ZERO_RADIUS inst=" << r.inst_id << "\n";
                return 1;
            }
        }

        // Check witness if present
        if (r.tag == TAG_T1_WITNESS || r.tag == TAG_T3_EXACT || r.tag == TAG_T5_GAP) {
            bool nz = false;
            for (int c = 0; c < r.dim; c++) if (r.witness[c] != 0) { nz = true; break; }
            if (!nz) {
                std::cerr << "FAIL_WITNESS_ZERO inst=" << r.inst_id << "\n";
                return 1;
            }
            if (!vec_in_L(S, r.dim, r.rank, r.q, r.witness.data())) {
                std::cerr << "FAIL_WITNESS_NOT_IN_L inst=" << r.inst_id << "\n";
                return 1;
            }
            mpz_class nn = exact_vec_norm2(r.witness.data(), r.dim);
            mpz_class ru((unsigned long)(r.r_upper >> 32));
            ru = (ru << 32) | mpz_class((unsigned long)(r.r_upper & 0xffffffffULL));
            if ((r.tag == TAG_T1_WITNESS && nn > ru) ||
                ((r.tag == TAG_T3_EXACT || r.tag == TAG_T5_GAP) && nn != ru)) {
                std::cerr << "FAIL_WITNESS_NORM inst=" << r.inst_id << " norm2=" << nn.get_str() << " r_upper=" << ru.get_str() << "\n";
                return 1;
            }
        }

        // Check basis membership and exact Bareiss det^2 if basis is present
        if (r.tag != TAG_T1_WITNESS) {
            for (int row = 0; row < r.dim; row++) {
                if (!vec_in_L(S, r.dim, r.rank, r.q, r.B[row].data())) {
                    std::cerr << "FAIL_BASIS_ROW_NOT_IN_L inst=" << r.inst_id << " row=" << row << "\n";
                    return 1;
                }
            }
            try {
                gsos[idx] = exact_bareiss_gso(r.B, r.dim);
            } catch (const std::exception& ex) {
                std::cerr << "FAIL_BAREISS_GSO inst=" << r.inst_id << " " << ex.what() << "\n";
                return 1;
            }
            mpz_class expected_det2;
            mpz_ui_pow_ui(expected_det2.get_mpz_t(), (unsigned long)r.q, (unsigned long)(2 * (r.dim - r.rank)));
            if (gsos[idx].det2 != expected_det2) {
                std::cerr << "FAIL_SUBLATTICE_DET_MISMATCH inst=" << r.inst_id << "\n";
                return 1;
            }
            if (self_check_classic && idx < 5) {
                classic_exact_gso_check(r.B, r.dim, gsos[idx]);
            }

            if (r.tag != TAG_T4_COMPLETE) {
                mpz_class rl((unsigned long)(r.r_low >> 32));
                rl = (rl << 32) | mpz_class((unsigned long)(r.r_low & 0xffffffffULL));
                bool min_gso_ok = true;
                for (int k = 0; k < r.dim; k++) {
                    if (gsos[idx].norm_q[k] <= mpq_class(rl)) {
                        min_gso_ok = false;
                        break;
                    }
                }
                if (min_gso_ok) {
                    zero_node_gso++;
                } else {
                    need_enum[idx] = true;
                }
            } else {
                need_enum[idx] = true;
            }
        }
    }

    // 4. Phase 2: Parallel OpenMP exact/interval enumeration per instance
    uint64_t total_nodes = 0;
    uint64_t total_fallbacks = 0;

    for (uint32_t idx = 0; idx < cnt; idx++) {
        if (!need_enum[idx]) continue;
        const auto& r = recs[idx];
        const auto& G = gsos[idx];
        bool is_t4 = (r.tag == TAG_T4_COMPLETE);
        uint64_t target_r2 = is_t4 ? r.r_upper : r.r_low;

        uint64_t f_nodes = 0, f_fb = 0;
        bool early = false;
        std::vector<std::vector<int64_t>> early_vecs;
        auto tasks = build_frontier(r.B, G, r.dim, target_r2, threads * 32, f_nodes, f_fb, early, early_vecs, is_t4);
        total_nodes += f_nodes;
        total_fallbacks += f_fb;

        std::atomic<bool> stop_flag{false};
        std::atomic<bool> found_short{false};
        std::atomic<uint64_t> inst_nodes{0};
        std::atomic<uint64_t> inst_fb{0};
        std::mutex vec_mu;
        std::vector<std::vector<int64_t>> all_t4_vecs;

        bool use_fp = G.fp_ok && (target_r2 < (1ULL << 60)) && (f_fb == 0);
        if (!use_fp) total_fallbacks++;

        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t ti = 0; ti < tasks.size(); ti++) {
            if (!is_t4 && stop_flag.load(std::memory_order_relaxed)) continue;
            const auto& t = tasks[ti];
            VerifierEnum en(r.B, G, r.dim, target_r2, is_t4, is_t4 ? nullptr : &stop_flag);
            en.z = t.z;
            if (t.i < 0) {
                if (en.leaf_check() && !is_t4) {
                    found_short.store(true, std::memory_order_relaxed);
                }
            } else {
                bool res = use_fp
                    ? en.rec_fp(t.i, t.partial_lo, t.all_zero)
                    : en.rec_exact(t.i, t.partial_q, t.all_zero);
                if ((res || en.found_any) && !is_t4) {
                    found_short.store(true, std::memory_order_relaxed);
                }
            }
            inst_nodes.fetch_add(en.nodes, std::memory_order_relaxed);
            inst_fb.fetch_add(en.exact_fallbacks, std::memory_order_relaxed);
            if (is_t4 && !en.found_vecs.empty()) {
                std::lock_guard<std::mutex> lk(vec_mu);
                for (auto& v : en.found_vecs) all_t4_vecs.push_back(std::move(v));
            }
        }

        total_nodes += inst_nodes.load();
        total_fallbacks += inst_fb.load();

        if (!is_t4) {
            if (found_short.load()) {
                std::cerr << "FAIL_FALSE_NEGATIVE_SHORT_VECTOR_FOUND inst=" << r.inst_id
                          << " name=" << specs[spec_idx_of[idx]].name << " r_low=" << target_r2 << "\n";
                return 1;
            }
        } else {
            std::sort(all_t4_vecs.begin(), all_t4_vecs.end());
            all_t4_vecs.erase(std::unique(all_t4_vecs.begin(), all_t4_vecs.end()), all_t4_vecs.end());
            auto exp_sorted = r.t4_vecs;
            std::sort(exp_sorted.begin(), exp_sorted.end());
            if (all_t4_vecs != exp_sorted) {
                std::cerr << "FAIL_T4_INCOMPLETE_SHORT_SET inst=" << r.inst_id
                          << " got=" << all_t4_vecs.size() << " expected=" << exp_sorted.size() << "\n";
                return 1;
            }
        }
    }

    auto wall1 = std::chrono::steady_clock::now();
    double wall_s = std::chrono::duration<double>(wall1 - wall0).count();
    double nps = wall_s > 0.0 ? (double)total_nodes / wall_s : 0.0;

    std::cout << "SPEC_PINNED sha256=" << spec_sha_hex << " instances=" << cnt << "\n";
    std::cout << "PASS_LADDER_VERIFY wall_s=" << std::fixed << std::setprecision(6) << wall_s
              << " threads=" << threads
              << " instances=" << cnt
              << " t1=" << t1_cnt
              << " t2=" << t2_cnt
              << " t3=" << t3_cnt
              << " t4=" << t4_cnt
              << " t5_gap=" << t5_cnt
              << " zero_node_gso=" << zero_node_gso
              << " enum_nodes=" << total_nodes
              << " nodes_per_s=" << std::setprecision(1) << nps
              << " exact_fallbacks=" << total_fallbacks << "\n";
    return 0;
}
