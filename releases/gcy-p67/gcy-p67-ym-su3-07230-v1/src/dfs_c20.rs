// Zero-RAM, multi-threaded, 100% sound forbidden-set disjoint-partition 4D rooted minimum-edge-degree-2 plaquette-complex DFS
// Extended to DIM=24 (supporting nP <= 21) with THREE independent exact modes:
//   --mode mrv    : pick d1 edge with minimum non-forbidden candidates (full exact maxS + classes)
//   --mode min    : pick d1 edge with smallest edge id (independent cross-check)
//   --mode sym-b2 : exact order-8 B_2 root-edge orbit symmetry reduction (11 orbits of the 31
//                   non-empty subsets incident to e_0 = ((0,0,0,0), 0), weighted by orbit size!)
// Optional:
//   --dump-rep N  : print one concrete sorted plaquette list per distinct topological class of nP=N!
//
// Author: Sonny

use std::collections::BTreeMap;
use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const DIM: usize = 24;
const OFF: isize = 12;
const MAX_ARR: usize = 24;
const NV: usize = DIM * DIM * DIM * DIM; // 331,776
const NE: usize = NV * 4;                // 1,327,104
const NP: usize = NV * 6;                // 1,990,656

// 6 plaquette planes (mu < nu): 0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3), 5=(2,3)
const PLANES: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

#[inline]
fn plane_id(mu: usize, nu: usize) -> usize {
    let (a, b) = if mu < nu { (mu, nu) } else { (nu, mu) };
    match (a, b) {
        (0, 1) => 0,
        (0, 2) => 1,
        (0, 3) => 2,
        (1, 2) => 3,
        (1, 3) => 4,
        (2, 3) => 5,
        _ => unreachable!(),
    }
}

#[inline]
fn v_idx(c: [isize; 4]) -> usize {
    for &x in &c {
        if x < 0 || x >= DIM as isize {
            panic!("Coordinate out of bounds: {:?}", c);
        }
    }
    (((c[0] as usize * DIM + c[1] as usize) * DIM + c[2] as usize) * DIM) + c[3] as usize
}

#[inline]
fn e_idx(c: [isize; 4], mu: usize) -> u32 {
    (v_idx(c) * 4 + mu) as u32
}

#[inline]
fn p_idx(c: [isize; 4], pl: usize) -> u32 {
    (v_idx(c) * 6 + pl) as u32
}

#[inline]
fn decode_e(eid: u32) -> ([usize; 4], usize) {
    let mu = (eid as usize) % 4;
    let mut v = (eid as usize) / 4;
    let c3 = v % DIM; v /= DIM;
    let c2 = v % DIM; v /= DIM;
    let c1 = v % DIM; v /= DIM;
    let c0 = v;
    ([c0, c1, c2, c3], mu)
}

#[inline]
fn decode_p(pid: u32) -> ([isize; 4], usize) {
    let pl = (pid as usize) % 6;
    let mut v = (pid as usize) / 6;
    let c3 = (v % DIM) as isize - OFF; v /= DIM;
    let c2 = (v % DIM) as isize - OFF; v /= DIM;
    let c1 = (v % DIM) as isize - OFF; v /= DIM;
    let c0 = (v as isize) - OFF;
    ([c0, c1, c2, c3], pl)
}

// TRUE gcy-p66 A_SETS for exact max |E cap S| over all 16 Z_2^4 shifts!
fn in_u_star_p66(p: [usize; 4], mu: usize) -> bool {
    match mu {
        0 => matches!(p, [0,1,1,0] | [1,1,1,0] | [0,0,0,1] | [1,0,0,1]),
        1 => matches!(p, [1,0,0,0] | [1,1,0,0] | [0,0,1,1] | [0,1,1,1]),
        2 => matches!(p, [0,0,0,0] | [0,0,1,0] | [1,1,0,1] | [1,1,1,1]),
        3 => matches!(p, [0,1,0,0] | [1,0,1,0] | [0,1,0,1] | [1,0,1,1]),
        _ => unreachable!(),
    }
}

struct Lattice {
    pe: Vec<[u32; 4]>,
    ep: Vec<[u32; 6]>,
    e_ustar_mask: Vec<u16>,
}

impl Lattice {
    fn build() -> Self {
        let mut pe = vec![[0u32; 4]; NP];
        let mut ep = vec![[0u32; 6]; NE];
        let mut e_ustar_mask = vec![0u16; NE];

        for c0 in 1..(DIM - 1) {
            for c1 in 1..(DIM - 1) {
                for c2 in 1..(DIM - 1) {
                    for c3 in 1..(DIM - 1) {
                        let c = [c0 as isize, c1 as isize, c2 as isize, c3 as isize];
                        for pl in 0..6 {
                            let (mu, nu) = PLANES[pl];
                            let mut c_mu = c; c_mu[mu] += 1;
                            let mut c_nu = c; c_nu[nu] += 1;
                            let pid = p_idx(c, pl) as usize;
                            pe[pid] = [
                                e_idx(c, mu),
                                e_idx(c_mu, nu),
                                e_idx(c_nu, mu),
                                e_idx(c, nu),
                            ];
                        }
                        for mu in 0..4 {
                            let eid = e_idx(c, mu) as usize;
                            let mut out = [0u32; 6];
                            let mut k = 0;
                            for nu in 0..4 {
                                if nu == mu { continue; }
                                let pl = plane_id(mu, nu);
                                out[k] = p_idx(c, pl); k += 1;
                                let mut cm = c; cm[nu] -= 1;
                                out[k] = p_idx(cm, pl); k += 1;
                            }
                            ep[eid] = out;
                            let mut mask = 0u16;
                            for sv in 0..16usize {
                                let p = [
                                    (c0 + ((sv >> 0) & 1)) & 1,
                                    (c1 + ((sv >> 1) & 1)) & 1,
                                    (c2 + ((sv >> 2) & 1)) & 1,
                                    (c3 + ((sv >> 3) & 1)) & 1,
                                ];
                                if in_u_star_p66(p, mu) {
                                    mask |= 1u16 << sv;
                                }
                            }
                            e_ustar_mask[eid] = mask;
                        }
                    }
                }
            }
        }
        Self { pe, ep, e_ustar_mask }
    }
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
struct SurfSig {
    n_e: u8,
    max_deg: u8,
    n_odd: u8,
    d2_comps: Vec<u8>,
    max_s: u8,
    comp_details: Vec<(u8, u8, u8, i8)>,
    seam_vdegs: Vec<u8>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Mode {
    Mrv,
    Min,
    SymB2,
}

struct WorkerState {
    in_pset: Vec<u8>,
    forbidden: Vec<u8>,
    edeg: Vec<u8>,
    pset: [u32; MAX_ARR],
    depth: usize,
    active_edges: Vec<u32>,
    d1_edges: Vec<u32>,
    counts: [u64; MAX_ARR],
    nodes: u64,
    sigs: Vec<BTreeMap<SurfSig, u64>>,
    reps: BTreeMap<SurfSig, Vec<u32>>,
    detailed_n: usize,
    dump_rep_n: usize,
    use_mrv: bool,
    sym_mode: bool,
    weight: u64,
    max_np: usize,
    cands_stack: Vec<Vec<u32>>,
}

impl WorkerState {
    fn new(max_np: usize, detailed_n: usize, dump_rep_n: usize, use_mrv: bool, sym_mode: bool) -> Self {
        let mut sigs = Vec::with_capacity(max_np + 1);
        for _ in 0..=max_np {
            sigs.push(BTreeMap::new());
        }
        let mut cands_stack = Vec::with_capacity(max_np + 2);
        for _ in 0..=(max_np + 1) {
            cands_stack.push(Vec::with_capacity(256));
        }
        Self {
            in_pset: vec![0u8; NP],
            forbidden: vec![0u8; NP],
            edeg: vec![0u8; NE],
            pset: [0u32; MAX_ARR],
            depth: 0,
            active_edges: Vec::with_capacity(128),
            d1_edges: Vec::with_capacity(128),
            counts: [0u64; MAX_ARR],
            nodes: 0,
            sigs,
            reps: BTreeMap::new(),
            detailed_n,
            dump_rep_n,
            use_mrv,
            sym_mode,
            weight: 1,
            max_np,
            cands_stack,
        }
    }

    #[inline]
    fn add_plaq(&mut self, lat: &Lattice, pid: u32) {
        self.in_pset[pid as usize] = 1;
        self.pset[self.depth] = pid;
        self.depth += 1;
        let edges = lat.pe[pid as usize];
        for &e in &edges {
            let eu = e as usize;
            let v = self.edeg[eu] + 1;
            self.edeg[eu] = v;
            if v == 1 {
                self.active_edges.push(e);
                self.d1_edges.push(e);
            } else if v == 2 {
                if let Some(pos) = self.d1_edges.iter().position(|&x| x == e) {
                    self.d1_edges.swap_remove(pos);
                }
            }
        }
    }

    #[inline]
    fn remove_plaq(&mut self, lat: &Lattice, pid: u32) {
        self.depth -= 1;
        self.in_pset[pid as usize] = 0;
        let edges = lat.pe[pid as usize];
        for &e in &edges {
            let eu = e as usize;
            let v = self.edeg[eu] - 1;
            self.edeg[eu] = v;
            if v == 0 {
                if let Some(pos) = self.active_edges.iter().position(|&x| x == e) {
                    self.active_edges.swap_remove(pos);
                }
                if let Some(pos) = self.d1_edges.iter().position(|&x| x == e) {
                    self.d1_edges.swap_remove(pos);
                }
            } else if v == 1 {
                self.d1_edges.push(e);
            }
        }
    }

    fn record_surface(&mut self, lat: &Lattice) {
        let n = self.depth;
        let w = self.weight;
        self.counts[n] += w;

        // Only compute detailed signatures when n >= 16 or n == detailed_n or n == 6 or n == 10..=15
        let n_e = self.active_edges.len() as u8;
        let mut max_deg = 0u8;
        let mut n_odd = 0u8;
        let mut u_counts = [0u8; 16];
        for &e in &self.active_edges {
            let d = self.edeg[e as usize];
            if d > max_deg { max_deg = d; }
            if (d & 1) == 1 { n_odd += 1; }
            if !self.sym_mode {
                let mask = lat.e_ustar_mask[e as usize];
                for sv in 0..16usize {
                    if ((mask >> sv) & 1) != 0 {
                        u_counts[sv] += 1;
                    }
                }
            }
        }
        let max_s = if self.sym_mode {
            0u8
        } else {
            let min_u = *u_counts.iter().min().unwrap();
            n_e - min_u
        };

        let mut visited_p = [false; MAX_ARR];
        let mut d2_comps = Vec::with_capacity(8);
        let mut comp_details = Vec::new();
        let mut stack = [0usize; MAX_ARR];
        let mut comp_buf = [0usize; MAX_ARR];

        for i in 0..n {
            if visited_p[i] { continue; }
            visited_p[i] = true;
            let mut sp = 0usize;
            stack[sp] = i; sp += 1;
            let mut clen = 0usize;
            while sp > 0 {
                sp -= 1;
                let cur = stack[sp];
                comp_buf[clen] = cur; clen += 1;
                let ce = lat.pe[self.pset[cur] as usize];
                for &e in &ce {
                    if self.edeg[e as usize] == 2 {
                        for j in 0..n {
                            if !visited_p[j] {
                                let je = lat.pe[self.pset[j] as usize];
                                if je[0] == e || je[1] == e || je[2] == e || je[3] == e {
                                    visited_p[j] = true;
                                    stack[sp] = j; sp += 1;
                                }
                            }
                        }
                    }
                }
            }
            d2_comps.push(clen as u8);

            if n == self.detailed_n {
                let mut c_edges: Vec<(u32, u8)> = Vec::with_capacity(4 * clen);
                for idx_c in 0..clen {
                    let pid = self.pset[comp_buf[idx_c]];
                    for &e in &lat.pe[pid as usize] {
                        if let Some(item) = c_edges.iter_mut().find(|x| x.0 == e) {
                            item.1 += 1;
                        } else {
                            c_edges.push((e, 1));
                        }
                    }
                }
                let mut int_e = 0u8;
                let mut bnd_e = 0u8;
                let mut verts: Vec<u32> = Vec::with_capacity(2 * c_edges.len());
                for &(e, cnt) in &c_edges {
                    if cnt == 2 { int_e += 1; } else if cnt == 1 { bnd_e += 1; }
                    let (mut cc, mu) = decode_e(e);
                    let v1 = ((((cc[0] * DIM + cc[1]) * DIM + cc[2]) * DIM) + cc[3]) as u32;
                    cc[mu] += 1;
                    let v2 = ((((cc[0] * DIM + cc[1]) * DIM + cc[2]) * DIM) + cc[3]) as u32;
                    if !verts.contains(&v1) { verts.push(v1); }
                    if !verts.contains(&v2) { verts.push(v2); }
                }
                let chi = (verts.len() as i32) - (c_edges.len() as i32) + (clen as i32);
                comp_details.push((clen as u8, int_e, bnd_e, chi as i8));
            }
        }
        d2_comps.sort_unstable();
        comp_details.sort_unstable();

        let mut seam_vdegs = Vec::new();
        if n == self.detailed_n {
            let mut vmap: Vec<(u32, u8)> = Vec::new();
            for &e in &self.active_edges {
                if self.edeg[e as usize] >= 3 {
                    let (mut cc, mu) = decode_e(e);
                    let v1 = ((((cc[0] * DIM + cc[1]) * DIM + cc[2]) * DIM) + cc[3]) as u32;
                    cc[mu] += 1;
                    let v2 = ((((cc[0] * DIM + cc[1]) * DIM + cc[2]) * DIM) + cc[3]) as u32;
                    for v in [v1, v2] {
                        if let Some(it) = vmap.iter_mut().find(|x| x.0 == v) {
                            it.1 += 1;
                        } else {
                            vmap.push((v, 1));
                        }
                    }
                }
            }
            seam_vdegs = vmap.into_iter().map(|x| x.1).collect();
            seam_vdegs.sort_unstable();
        }

        let sig = SurfSig {
            n_e, max_deg, n_odd, d2_comps, max_s, comp_details, seam_vdegs,
        };
        if n == self.dump_rep_n && !self.reps.contains_key(&sig) {
            let mut ps = self.pset[0..n].to_vec();
            ps.sort_unstable();
            self.reps.insert(sig.clone(), ps);
        }
        *self.sigs[n].entry(sig).or_insert(0) += w;
    }

    fn dfs(&mut self, lat: &Lattice) {
        self.nodes += 1;
        let d1_len = self.d1_edges.len();
        let n = self.depth;

        if d1_len == 0 {
            self.record_surface(lat);
            let rem = self.max_np - n;
            if rem == 0 { return; }
            let mut cands = std::mem::take(&mut self.cands_stack[n]);
            cands.clear();
            for &e in &self.active_edges {
                for &q in &lat.ep[e as usize] {
                    let qu = q as usize;
                    if self.in_pset[qu] == 0 && self.forbidden[qu] == 0 {
                        cands.push(q);
                    }
                }
            }
            cands.sort_unstable();
            cands.dedup();
            let m = cands.len();
            for i in 0..m {
                let q = cands[i];
                self.add_plaq(lat, q);
                self.dfs(lat);
                self.remove_plaq(lat, q);
                self.forbidden[q as usize] = 1;
            }
            for i in 0..m {
                self.forbidden[cands[i] as usize] = 0;
            }
            self.cands_stack[n] = cands;
            return;
        }

        let rem = self.max_np - n;
        if rem == 0 || d1_len > 4 * rem {
            return;
        }

        let mut best_e = 0u32;
        if self.use_mrv {
            let mut best_cnt = 100usize;
            for &e in &self.d1_edges {
                let mut cnt = 0usize;
                for &q in &lat.ep[e as usize] {
                    let qu = q as usize;
                    if self.in_pset[qu] == 0 && self.forbidden[qu] == 0 {
                        cnt += 1;
                    }
                }
                if cnt == 0 {
                    return;
                }
                if cnt < best_cnt || (cnt == best_cnt && e < best_e) {
                    best_cnt = cnt;
                    best_e = e;
                }
            }
        } else {
            best_e = u32::MAX;
            for &e in &self.d1_edges {
                if e < best_e { best_e = e; }
            }
        }

        let mut cands = [0u32; 6];
        let mut m = 0usize;
        for &q in &lat.ep[best_e as usize] {
            let qu = q as usize;
            if self.in_pset[qu] == 0 && self.forbidden[qu] == 0 {
                cands[m] = q;
                m += 1;
            }
        }
        cands[0..m].sort_unstable();

        for i in 0..m {
            let q = cands[i];
            self.add_plaq(lat, q);
            self.dfs(lat);
            self.remove_plaq(lat, q);
            self.forbidden[q as usize] = 1;
        }
        for i in 0..m {
            self.forbidden[cands[i] as usize] = 0;
        }
    }
}

struct Task {
    pset: Vec<u32>,
    forb: Vec<u32>,
    weight: u64,
}

fn collect_tasks(
    lat: &Lattice,
    ws: &mut WorkerState,
    split_depth: usize,
    tasks: &mut Vec<Task>,
    forb_list: &mut Vec<u32>,
) {
    if ws.depth >= split_depth {
        tasks.push(Task {
            pset: ws.pset[0..ws.depth].to_vec(),
            forb: forb_list.clone(),
            weight: ws.weight,
        });
        return;
    }
    let d1_len = ws.d1_edges.len();
    let n = ws.depth;
    if d1_len == 0 {
        ws.record_surface(lat);
        if n == ws.max_np { return; }
        let mut cands = Vec::new();
        for &e in &ws.active_edges {
            for &q in &lat.ep[e as usize] {
                let qu = q as usize;
                if ws.in_pset[qu] == 0 && ws.forbidden[qu] == 0 {
                    cands.push(q);
                }
            }
        }
        cands.sort_unstable();
        cands.dedup();
        for &q in &cands {
            ws.add_plaq(lat, q);
            collect_tasks(lat, ws, split_depth, tasks, forb_list);
            ws.remove_plaq(lat, q);
            ws.forbidden[q as usize] = 1;
            forb_list.push(q);
        }
        for &q in &cands {
            ws.forbidden[q as usize] = 0;
            forb_list.pop();
        }
        return;
    }
    let rem = ws.max_np - n;
    if rem == 0 || d1_len > 4 * rem { return; }
    let mut best_e = 0u32;
    if ws.use_mrv {
        let mut best_cnt = 100usize;
        for &e in &ws.d1_edges {
            let mut cnt = 0usize;
            for &q in &lat.ep[e as usize] {
                let qu = q as usize;
                if ws.in_pset[qu] == 0 && ws.forbidden[qu] == 0 { cnt += 1; }
            }
            if cnt == 0 { return; }
            if cnt < best_cnt || (cnt == best_cnt && e < best_e) {
                best_cnt = cnt;
                best_e = e;
            }
        }
    } else {
        best_e = u32::MAX;
        for &e in &ws.d1_edges {
            if e < best_e { best_e = e; }
        }
    }
    let mut cands = Vec::new();
    for &q in &lat.ep[best_e as usize] {
        let qu = q as usize;
        if ws.in_pset[qu] == 0 && ws.forbidden[qu] == 0 { cands.push(q); }
    }
    cands.sort_unstable();
    for &q in &cands {
        ws.add_plaq(lat, q);
        collect_tasks(lat, ws, split_depth, tasks, forb_list);
        ws.remove_plaq(lat, q);
        ws.forbidden[q as usize] = 1;
        forb_list.push(q);
    }
    for &q in &cands {
        ws.forbidden[q as usize] = 0;
        forb_list.pop();
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut max_np: usize = 18;
    let mut mode = Mode::Mrv;
    let mut n_threads: usize = 14;
    let mut detailed_n: usize = 0;
    let mut dump_rep_n: usize = 0;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--max-np" => { i += 1; max_np = args[i].parse().unwrap(); }
            "--mode" => {
                i += 1;
                mode = match args[i].as_str() {
                    "mrv" => Mode::Mrv,
                    "min" => Mode::Min,
                    "sym-b2" => Mode::SymB2,
                    other => panic!("Unknown mode: {}", other),
                };
            }
            "--threads" => { i += 1; n_threads = args[i].parse().unwrap(); }
            "--detail" => { i += 1; detailed_n = args[i].parse().unwrap(); }
            "--dump-rep" => { i += 1; dump_rep_n = args[i].parse().unwrap(); }
            _ => {}
        }
        i += 1;
    }
    if detailed_n == 0 { detailed_n = max_np; }
    assert!(max_np < MAX_ARR, "max_np exceeds MAX_ARR");

    let t0 = Instant::now();
    let lat = Arc::new(Lattice::build());
    let p0 = p_idx([OFF, OFF, OFF, OFF], 0); // ((0,0,0,0), plane (0,1))

    let use_mrv = mode != Mode::Min;
    let sym_mode = mode == Mode::SymB2;
    let split_depth = if max_np >= 19 { 5 } else if max_np >= 15 { 4 } else { 3 };
    let mut root_ws = WorkerState::new(max_np, detailed_n, dump_rep_n, use_mrv, sym_mode);
    let mut tasks = Vec::new();
    let mut forb_list = Vec::new();

    if sym_mode {
        // Exact B_2 root-edge orbit decomposition on edge e_0 = ((0,0,0,0), 0):
        // The 5 non-p0 plaquettes incident to e_0 are:
        let q_cop  = p_idx([OFF, OFF - 1, OFF, OFF], 0); // coplanar (0,1) at x1=-1 (fixed by B_2)
        let q_p2   = p_idx([OFF, OFF, OFF, OFF], 1);     // (0,2) at x2=0
        let q_m2   = p_idx([OFF, OFF, OFF - 1, OFF], 1); // (0,2) at x2=-1
        let q_p3   = p_idx([OFF, OFF, OFF, OFF], 2);     // (0,3) at x3=0
        let q_m3   = p_idx([OFF, OFF, OFF, OFF - 1], 2); // (0,3) at x3=-1
        let all5 = [q_cop, q_p2, q_m2, q_p3, q_m3];
        // 6 B_2 orbits of subsets of {q_p2, q_m2, q_p3, q_m3}: (bitmask in 0..16, orbit_size)
        // bits: 0=p2, 1=m2, 2=p3, 3=m3
        let orth_orbits: [(u8, u64); 6] = [
            (0b0000, 1), // empty
            (0b0001, 4), // 1 orth: {p2}
            (0b0011, 2), // 2 opposite: {p2, m2}
            (0b0101, 4), // 2 adjacent: {p2, p3}
            (0b0111, 4), // 3 orth: {p2, m2, p3}
            (0b1111, 1), // all 4 orth
        ];
        let mut total_w = 0u64;
        for has_cop in [false, true] {
            for &(omask, osize) in &orth_orbits {
                if !has_cop && omask == 0 { continue; } // must cover e_0!
                total_w += osize;
                let full_mask: u8 = (if has_cop { 1 } else { 0 }) | (omask << 1);
                root_ws.weight = osize;
                root_ws.add_plaq(&lat, p0);
                let mut added = Vec::new();
                let mut forbs = Vec::new();
                for bit in 0..5 {
                    let q = all5[bit];
                    if ((full_mask >> bit) & 1) != 0 {
                        root_ws.add_plaq(&lat, q);
                        added.push(q);
                    } else {
                        root_ws.forbidden[q as usize] = 1;
                        forb_list.push(q);
                        forbs.push(q);
                    }
                }
                collect_tasks(&lat, &mut root_ws, split_depth, &mut tasks, &mut forb_list);
                for &q in added.iter().rev() { root_ws.remove_plaq(&lat, q); }
                root_ws.remove_plaq(&lat, p0);
                for &q in &forbs {
                    root_ws.forbidden[q as usize] = 0;
                    forb_list.pop();
                }
            }
        }
        assert_eq!(total_w, 31, "B_2 orbit sizes must sum to 2^5 - 1 = 31!");
    } else {
        root_ws.add_plaq(&lat, p0);
        collect_tasks(&lat, &mut root_ws, split_depth, &mut tasks, &mut forb_list);
    }

    let n_tasks = tasks.len();
    let mode_str = match mode { Mode::Mrv => "mrv", Mode::Min => "min", Mode::SymB2 => "sym-b2" };
    println!(
        "DFS_START max_nP={} mode={} threads={} split_depth={} tasks={} lat_build={:.2}s",
        max_np, mode_str, n_threads, split_depth, n_tasks, t0.elapsed().as_secs_f64()
    );

    let tasks_arc = Arc::new(tasks);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();

    for _ in 0..n_threads {
        let lat_c = Arc::clone(&lat);
        let tasks_c = Arc::clone(&tasks_arc);
        let idx_c = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut ws = WorkerState::new(max_np, detailed_n, dump_rep_n, use_mrv, sym_mode);
            loop {
                let tid = idx_c.fetch_add(1, Ordering::Relaxed);
                if tid >= tasks_c.len() { break; }
                let task = &tasks_c[tid];
                ws.weight = task.weight;
                for &q in &task.forb { ws.forbidden[q as usize] = 1; }
                for &p in &task.pset { ws.add_plaq(&lat_c, p); }
                ws.dfs(&lat_c);
                for &p in task.pset.iter().rev() { ws.remove_plaq(&lat_c, p); }
                for &q in &task.forb { ws.forbidden[q as usize] = 0; }
            }
            (ws.counts, ws.nodes, ws.sigs, ws.reps)
        }));
    }

    let mut total_counts = root_ws.counts;
    let mut total_nodes = root_ws.nodes;
    let mut total_sigs = root_ws.sigs;
    let mut total_reps = root_ws.reps;

    for h in handles {
        let (c, nd, sg, rp) = h.join().unwrap();
        total_nodes += nd;
        for k in 0..=max_np {
            total_counts[k] += c[k];
            for (sig, cnt) in &sg[k] {
                *total_sigs[k].entry(sig.clone()).or_insert(0) += *cnt;
            }
        }
        for (sig, rep) in rp {
            total_reps.entry(sig).or_insert(rep);
        }
    }

    let elapsed = t0.elapsed().as_secs_f64();
    println!("DFS_DONE max_nP={} mode={} elapsed={:.3}s total_nodes={}",
             max_np, mode_str, elapsed, total_nodes);
    for k in 1..=max_np {
        if total_counts[k] > 0 || k >= 6 {
            println!("  c({:2}) = {}", k, total_counts[k]);
        }
    }
    for k in 1..=max_np {
        if !total_sigs[k].is_empty() && (k >= 16 || k == detailed_n) {
            println!("--- Breakdown nP={} (c({})={}, {} classes) ---", k, k, total_counts[k], total_sigs[k].len());
            let mut items: Vec<(&SurfSig, &u64)> = total_sigs[k].iter().collect();
            items.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
            for (sig, cnt) in items {
                println!(
                    "  count={:7} | nE={:2} maxD={} nOdd={:2} maxS={:2} d2={:?} comps={:?} seam_v={:?}",
                    cnt, sig.n_e, sig.max_deg, sig.n_odd, sig.max_s, sig.d2_comps, sig.comp_details, sig.seam_vdegs
                );
            }
        }
    }
    if dump_rep_n > 0 && !total_reps.is_empty() {
        println!("=== REPRESENTATIVES nP={} ({} classes) ===", dump_rep_n, total_reps.len());
        let mut items: Vec<(&SurfSig, &u64)> = total_sigs[dump_rep_n].iter().collect();
        items.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        for (sig, cnt) in items {
            if let Some(rep) = total_reps.get(sig) {
                let decoded: Vec<([isize; 4], usize)> = rep.iter().map(|&pid| decode_p(pid)).collect();
                println!("REP count={} nE={} maxD={} nOdd={} maxS={} d2={:?} comps={:?} | {:?}",
                         cnt, sig.n_e, sig.max_deg, sig.n_odd, sig.max_s, sig.d2_comps, sig.comp_details, decoded);
            }
        }
    }
}
