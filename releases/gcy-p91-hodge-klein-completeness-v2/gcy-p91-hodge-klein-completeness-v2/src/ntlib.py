"""Small exact number-theory helpers (stdlib only): Miller-Rabin, Pollard-Brent, factorisation,
cyclotomic values, multiplicative orders.  All arithmetic is exact (Python ints)."""
import math, random

_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)  # deterministic below 3.317e24
_MR_LIMIT = 3_317_044_064_679_887_385_961_981
_EXTRA_BASES = (43, 47, 53, 59, 61)
_PRIME_CACHE = {}
POCKLINGTON_CERTIFICATES = []

def _sieve_small(limit=10000):
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for p in range(2, int(limit ** 0.5) + 1):
        if s[p]:
            s[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return tuple(i for i in range(limit + 1) if s[i])

_SMALL_PRIMES = _sieve_small(10000)


def _passes_mr(n, bases):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        if a >= n:
            break
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pocklington_certify(n):
    """Deterministic Pocklington (n-1) primality proof for n >= _MR_LIMIT."""
    if n in _PRIME_CACHE:
        return _PRIME_CACHE[n]
    if not _passes_mr(n, _MR_BASES + _EXTRA_BASES):
        _PRIME_CACHE[n] = False
        return False

    nm1 = n - 1
    rem = nm1
    F = 1
    q_primes = []

    for p in _SMALL_PRIMES:
        if rem % p == 0:
            q_primes.append(p)
            while rem % p == 0:
                rem //= p
                F *= p
            if F * F > n:
                break

    def _sympy_hints(m):
        if m <= 10 ** 18:
            return None
        try:
            import sympy
            fac = {int(k): int(v) for k, v in sympy.factorint(m).items()}
        except Exception:
            return None
        prod = 1
        for k, v in fac.items():
            if k <= 1 or v < 1:
                return None
            prod *= k ** v
        if prod != m:
            return None
        return sorted(fac)

    def split_until_bound(m):
        nonlocal rem, F
        if m <= 1 or F * F > n:
            return
        if is_prime(m):
            if m not in q_primes:
                q_primes.append(m)
            while rem % m == 0:
                rem //= m
                F *= m
            return
        hints = _sympy_hints(m)
        if hints is not None:
            for d in hints:
                if F * F > n:
                    return
                if rem % d == 0:
                    split_until_bound(d)
            return
        d = _brent(m)
        if d <= 1 or d >= m:
            raise ValueError(f"_pocklington_certify: failed to split cofactor {m}")
        # Factor the smaller branch first so F grows quickly with minimal recursion
        a, b = (d, m // d) if d <= m // d else (m // d, d)
        split_until_bound(a)
        if F * F <= n:
            split_until_bound(b)

    if F * F <= n and rem > 1:
        split_until_bound(rem)

    if F * F <= n:
        raise ValueError(f"_pocklington_certify: insufficient factored part F^2 <= n for n={n}")

    witnesses = {}
    for q in q_primes:
        found = None
        for a in range(2, 2000):
            if pow(a, nm1, n) != 1:
                _PRIME_CACHE[n] = False
                return False
            g = math.gcd(pow(a, nm1 // q, n) - 1, n)
            if 1 < g < n:
                _PRIME_CACHE[n] = False
                return False
            if g == 1:
                found = a
                break
        if found is None:
            raise ValueError(f"_pocklington_certify: no witness found for n={n}, q={q}")
        witnesses[str(q)] = found

    _PRIME_CACHE[n] = True
    POCKLINGTON_CERTIFICATES.append({
        "n": str(n),
        "F": str(F),
        "rem_cofactor": str(rem),
        "q_primes": [str(q) for q in sorted(q_primes)],
        "witnesses": witnesses,
    })
    return True


def is_prime(n):
    if n < 2:
        return False
    for p in _MR_BASES:
        if n % p == 0:
            return n == p
    if n in _PRIME_CACHE:
        return _PRIME_CACHE[n]
    if n >= _MR_LIMIT:
        return _pocklington_certify(n)
    res = _passes_mr(n, _MR_BASES)
    _PRIME_CACHE[n] = res
    return res


def _brent(n):
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 128
        g = r = q = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n); k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if g != n:
            return g


def factor(n):
    """dict prime->exponent; every prime certified by deterministic MR / Pocklington (n-1)."""
    out = {}
    def _add_verified(p, mult=1):
        out[p] = out.get(p, 0) + mult

    def rec(m):
        if m == 1:
            return
        for p in (2, 3, 5, 7, 11, 13):
            if m % p == 0:
                _add_verified(p, 1); rec(m // p); return
        if is_prime(m):
            _add_verified(m, 1); return
        if m > 10 ** 18:
            try:
                import sympy
                fac = {int(k): int(v) for k, v in sympy.factorint(m).items()}
                prod = 1
                for k, v in fac.items():
                    if k <= 1 or v < 1:
                        prod = -1
                        break
                    prod *= k ** v
                if prod == m and all(is_prime(k) for k in sorted(fac)):
                    for k, v in fac.items():
                        _add_verified(k, v)
                    return
            except Exception:
                pass
        d = _brent(m)
        rec(d); rec(m // d)
    rec(n)
    chk = 1
    for p, e in out.items():
        chk *= p ** e
    if chk != n:
        raise ValueError(f"factor verification failed for n={n}")
    return dict(sorted(out.items()))


def divisors_from(fac):
    ds = [1]
    for p, a in fac.items():
        ds = [d * p ** i for d in ds for i in range(a + 1)]
    return sorted(ds)


def phi_pp(p, a):
    return (p - 1) * p ** (a - 1)


def mult_order(x, q, phiq_fac):
    """order of unit x modulo q, given factorisation of a multiple of it (phi(q))."""
    o = 1
    for p, a in phiq_fac.items():
        o *= p ** a
    for p, a in phiq_fac.items():
        for _ in range(a):
            if pow(x, o // p, q) == 1:
                o //= p
            else:
                break
    return o
