//! Fixed-budget AND/OR search driven by the one-pass child bounds, with beam `width` (distinct
//! moves tried per position). Success => certificate. A failure at width 255, which tries every
//! comparison, means no strategy exists within the budget; a failure at a smaller width proves nothing.
use crate::{bound::*, poset::*}; use std::collections::HashMap; use std::time::Instant; use std::io::Write;
/// `pair` (EXHAUSTIVE_PAIR=1): at a position with three or more elements that are in no comparison of the position (isolated there), the only
/// move tried is to compare two of them. This assumes the weaker pairing conjecture (see the paper),
/// so a search that fails at full width is then a lower bound only under that conjecture; a strategy found is valid.
pub struct S { pub ok: HashMap<u128, u8>, pub fail: HashMap<(u128, u8), u8>, pub nodes: u64, pub t0: Instant, pub limit: f64, pub out: bool, pub cap: usize, pub pair: bool,
    /// EXHAUSTIVE_MONO (an experiment): 1 counts the positions expanded that had already failed, with every comparison tried, at a
    /// larger budget; 2 also treats them as failed without searching. `hi` holds, per position, the largest such budget.
    pub mono: u8, pub hi: HashMap<u128, u8>, pub again: u64 }
type Mv = (u64, u64, usize, usize);
impl S {
    pub fn new(limit: f64) -> S { S { ok: HashMap::new(), fail: HashMap::new(), nodes: 0, t0: Instant::now(), limit, out: false, cap: std::env::var("EXHAUSTIVE_CAP").map_or(24_000_000, |s| s.parse().unwrap()), pair: match std::env::var("EXHAUSTIVE_PAIR").as_deref() { Err(_) | Ok("0") => false, Ok("1") => true, Ok(s) => panic!("EXHAUSTIVE_PAIR must be 0 or 1, not {:?}", s) },
        mono: std::env::var("EXHAUSTIVE_MONO").map_or(0, |s| s.parse().unwrap()), hi: HashMap::new(), again: 0 } }
    fn moves(&self, p: &P, b: u8) -> (u32, Vec<Mv>) { let r = all_children(p, true); let mut m = vec![];
        let free: Vec<usize> = if self.pair { (0..p.n).filter(|&x| p.below[x] | p.above[x] == 0).collect() } else { vec![] }; let forced = free.len() >= 3;
        if r.par.lb() <= b as u32 && b > 0 { for x in 0..p.n { for y in x + 1..p.n { if !p.cmp(x, y) && (!forced || (x == free[0] && y == free[1])) { let (f, g) = (r.child(x, y), r.child(y, x));
            if f.lb() < b as u32 && g.lb() < b as u32 { if f.phi >= g.phi { m.push((f.phi, g.phi, x, y)) } else { m.push((g.phi, f.phi, y, x)) } } } } } m.sort(); }
        (r.par.lb(), m) }
    /// (q = harder child, s = easier child) for the first `width` non-isomorphic moves
    fn next(p: &P, m: &Mv, seen: &mut Vec<(u128, u128)>) -> Option<(P, P, u128, u128)> { let q = p.with(m.2, m.3).reduce().0; let s = p.with(m.3, m.2).reduce().0; let h = (q.canon(), s.canon()); if seen.contains(&h) || seen.contains(&(h.1, h.0)) { return None } seen.push(h); Some((q, s, h.0, h.1)) }
    pub fn solve(&mut self, p: &P, h: u128, b: u8, width: u8) -> bool {
        if p.n == 1 { return true }
        if let Some(&u) = self.ok.get(&h) { if u <= b { return true } }
        if let Some(&w) = self.fail.get(&(h, b)) { if w >= width { return false } }
        if self.mono > 0 { if let Some(&hb) = self.hi.get(&h) { if hb > b { self.again += 1; if self.mono == 2 { return false } } } }
        self.nodes += 1; if self.nodes & 255 == 0 && (self.t0.elapsed().as_secs_f64() > self.limit || self.fail.len() + self.ok.len() > self.cap) { self.out = true; }
        if self.out { return false }
        let (lb, m) = self.moves(p, b); if lb > b as u32 { self.fail.insert((h, b), 255); self.note(h, b); return false }
        if p.i <= 2 || p.i + 1 >= p.n { self.ok.insert(h, b); return true } // rank 1/2: bound is exact (Floyd/Knuth)
        let mut seen = vec![];
        for mv in &m { if width != 255 && seen.len() >= width as usize { break } // width 255 = every move: for n > 23 a position can have more than 255
            if let Some((q, s, hq, hs)) = S::next(p, mv, &mut seen) { if self.solve(&q, hq, b - 1, width) && self.solve(&s, hs, b - 1, width) { self.ok.insert(h, b); return true } if self.out { return false } } }
        self.fail.insert((h, b), width); if width == 255 { self.note(h, b); } false }
    fn note(&mut self, h: u128, b: u8) { if self.mono > 0 { let e = self.hi.entry(h).or_insert(b); if *e < b { *e = b; } } }
    /// certificate: one line per node  "id n i budget below-masks | u v id_if_u>v id_if_v>u"  (u,v 0-based)
    pub fn cert(&mut self, root: &P, b: u8, width: u8, f: &mut dyn Write) -> usize { let mut id: HashMap<(u128, u8), usize> = HashMap::new(); let mut st = vec![(*root, b)]; id.insert((root.canon(), b), 0); let mut k = 0;
        while k < st.len() { let (p, b) = st[k]; let masks: Vec<String> = (0..p.n).map(|x| format!("{:x}", p.below[x])).collect();
            if p.n == 1 { writeln!(f, "{} 1 1 {} 0 | solved", k, b).unwrap(); k += 1; continue }
            let (_, m) = self.moves(&p, b); let mut seen = vec![]; let mut done = false; let save = (self.limit, self.out); self.limit = 1e18; self.out = false;
            for mv in &m { if let Some((q, s, hq, hs)) = S::next(&p, mv, &mut seen) { if self.solve(&q, hq, b - 1, width) && self.solve(&s, hs, b - 1, width) {
                let mut g = |c: P, h: u128| { let l = st.len(); *id.entry((h, b - 1)).or_insert_with(|| { st.push((c, b - 1)); l }) };
                let a = g(q, hq); let z = g(s, hs); writeln!(f, "{} {} {} {} {} | {} {} {} {}", k, p.n, p.i, b, masks.join(","), mv.2, mv.3, a, z).unwrap(); done = true; break } } }
            self.limit = save.0; self.out = save.1; assert!(done, "no witness move at node {}", k); k += 1; }
        k }
}
