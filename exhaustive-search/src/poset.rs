//! Strict partial orders on <= 32 elements, and "select the i-th largest" problems.
//! below[x] is the set of elements known to be smaller than x, above[x] the set known to be larger.
pub const MX: usize = 32;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct P { pub n: usize, pub i: usize, pub below: [u32; MX], pub above: [u32; MX] }
pub struct Bits(pub u32);
impl Iterator for Bits { type Item = usize;
    #[inline] fn next(&mut self) -> Option<usize> { if self.0 == 0 { None } else { let x = self.0.trailing_zeros() as usize; self.0 &= self.0 - 1; Some(x) } } }
pub fn mix(mut x: u64) -> u64 { x ^= x >> 30; x = x.wrapping_mul(0xbf58476d1ce4e5b9); x ^= x >> 27; x = x.wrapping_mul(0x94d049bb133111eb); x ^ (x >> 31) }
impl P {
    pub fn empty(n: usize, i: usize) -> P { P { n, i, below: [0; MX], above: [0; MX] } }
    pub fn all(&self) -> u32 { ((1u64 << self.n) - 1) as u32 }
    pub fn cmp(&self, a: usize, b: usize) -> bool { a == b || (self.below[a] | self.above[a]) >> b & 1 != 0 }
    pub fn from_below(i: usize, below: &[u32]) -> P { let mut p = P::empty(below.len(), i);
        for a in 0..below.len() { p.below[a] = below[a]; for b in Bits(below[a]) { p.above[b] |= 1 << a; } } p }
    /// add u > v, transitively closed, not reduced
    pub fn with(&self, u: usize, v: usize) -> P { let mut q = *self;
        let hi = self.above[u] | 1 << u; let lo = self.below[v] | 1 << v;
        for x in Bits(hi) { q.below[x] |= lo; } for y in Bits(lo) { q.above[y] |= hi; } q }
    /// delete elements that cannot be the answer; returns kept old labels
    pub fn reduce(&self) -> (P, Vec<u8>) {
        let (mut alive, mut n, mut i) = (self.all(), self.n, self.i);
        loop { let (mut lo, mut hi) = (0u32, 0u32);
            for x in Bits(alive) {
                if (self.above[x] & alive).count_ones() as usize >= i { lo |= 1 << x }
                else if (self.below[x] & alive).count_ones() as usize >= n - i + 1 { hi |= 1 << x } }
            if lo | hi == 0 { break }
            alive &= !(lo | hi); n -= (lo | hi).count_ones() as usize; i -= hi.count_ones() as usize; }
        let keep: Vec<u8> = Bits(alive).map(|x| x as u8).collect();
        let mut q = P::empty(n, i);
        for (a, &x) in keep.iter().enumerate() { for (b, &y) in keep.iter().enumerate() {
            if self.below[x as usize] >> y & 1 != 0 { q.below[a] |= 1 << b; q.above[b] |= 1 << a; } } }
        (q, keep) }
    pub fn dual(&self) -> P { P { n: self.n, i: self.n + 1 - self.i, below: self.above, above: self.below } }
    /// 128-bit isomorphism-invariant hash (color refinement; collisions possible => every
    /// positive result must be re-checked from the emitted certificate).
    pub fn hash(&self) -> u128 {
        let mut c = [0u64; MX];
        for x in 0..self.n { c[x] = mix((self.below[x].count_ones() as u64) << 8 | self.above[x].count_ones() as u64 | 77 << 20); }
        for r in 0..4u64 { let o = c; for x in 0..self.n {
            let (mut s, mut t) = (0u64, 0u64);
            for y in Bits(self.below[x]) { s = s.wrapping_add(mix(o[y] ^ 0x51 ^ r)); }
            for y in Bits(self.above[x]) { t = t.wrapping_add(mix(o[y] ^ 0xa7a7 ^ r << 9)); }
            c[x] = mix(o[x] ^ mix(s).rotate_left(17) ^ mix(t ^ 0x99).rotate_left(41)); } }
        let (mut a, mut b) = (0u64, 0u64);
        for x in 0..self.n { a = a.wrapping_add(mix(c[x])); b = b.wrapping_add(mix(c[x] ^ 0xdeadbeefcafe)); }
        let h = mix((self.n as u64) << 8 | self.i as u64);
        ((mix(a ^ h) as u128) << 64) | mix(b.wrapping_add(h)) as u128 }
    fn refine(&self, m: u32, c: &mut [u64; MX]) { let cells = |c: &[u64; MX]| { let mut v: Vec<u64> = Bits(m).map(|x| c[x]).collect(); v.sort(); v.dedup(); v.len() }; let mut k = cells(c);
        loop { let o = *c; for x in Bits(m) { let (mut s, mut t) = (0u64, 0u64);
                for y in Bits(self.below[x]) { s = s.wrapping_add(mix(o[y] ^ 0x51)); } for y in Bits(self.above[x]) { t = t.wrapping_add(mix(o[y] ^ 0xa7a7)); }
                c[x] = mix(o[x] ^ mix(s).rotate_left(17) ^ mix(t ^ 0x99).rotate_left(41)); }
            let q = cells(c); if q <= k { break } k = q; } }
    fn leaves(&self, m: u32, mut c: [u64; MX], best: &mut Option<Vec<u32>>) { self.refine(m, &mut c);
        let mut o: Vec<usize> = Bits(m).collect(); o.sort_by_key(|&x| c[x]);
        // first color cell that is not a set of twins (same sets below and above) must be split
        let mut a = 0; while a < o.len() { let mut z = a; let mut tw = true; while z < o.len() && c[o[z]] == c[o[a]] { tw &= self.below[o[z]] == self.below[o[a]] && self.above[o[z]] == self.above[o[a]]; z += 1; }
            if !tw { for &x in &o[a..z] { let mut d = c; d[x] = mix(c[x] ^ 0x1234567); self.leaves(m, d, best); } return } a = z; }
        let mut pos = [0u32; MX]; for (k, &x) in o.iter().enumerate() { pos[x] = k as u32; }
        let e: Vec<u32> = o.iter().map(|&x| Bits(self.below[x]).fold(0, |r, y| r | 1 << pos[y])).collect();
        if best.as_ref().map_or(true, |b| e < *b) { *best = Some(e) } }
    /// Exact canonical form (component by component, individualization-refinement, no pruning),
    /// folded to 128 bits. Non-isomorphic problems collide only by a 128-bit accident.
    pub fn canon(&self) -> u128 { let mut left = self.all(); let mut cs: Vec<Vec<u32>> = vec![];
        while left != 0 { let mut m = left & left.wrapping_neg(); loop { let g = Bits(m).fold(m, |r, x| r | self.below[x] | self.above[x]); if g == m { break } m = g; }
            left &= !m; let mut b = None; self.leaves(m, [1; MX], &mut b); cs.push(b.unwrap()); }
        cs.sort(); let (mut a, mut b) = (mix((self.n * 64 + self.i) as u64), mix((self.n * 64 + self.i) as u64 ^ 0xabcdef));
        for c in &cs { for &w in std::iter::once(&(c.len() as u32 | 1 << 31)).chain(c) { a = mix(a ^ w as u64); b = mix(b.rotate_left(23) ^ w as u64 ^ 0x5555_0000_0000); } }
        (a as u128) << 64 | b as u128 }
}
impl P {
    /// elements in canonical order: two problems with equal `canon` match position by position
    pub fn canon_order(&self) -> Vec<usize> { let mut left = self.all(); let mut cs: Vec<(Vec<u32>, Vec<usize>)> = vec![];
        while left != 0 { let mut m = left & left.wrapping_neg(); loop { let g = Bits(m).fold(m, |r, x| r | self.below[x] | self.above[x]); if g == m { break } m = g; }
            left &= !m; let mut b = None; self.leaves_order(m, [1; MX], &mut b); cs.push(b.unwrap()); }
        cs.sort(); cs.into_iter().flat_map(|c| c.1).collect() }
    fn leaves_order(&self, m: u32, mut c: [u64; MX], best: &mut Option<(Vec<u32>, Vec<usize>)>) { self.refine(m, &mut c);
        let mut o: Vec<usize> = Bits(m).collect(); o.sort_by_key(|&x| c[x]);
        let mut a = 0; while a < o.len() { let mut z = a; let mut tw = true; while z < o.len() && c[o[z]] == c[o[a]] { tw &= self.below[o[z]] == self.below[o[a]] && self.above[o[z]] == self.above[o[a]]; z += 1; }
            if !tw { for &x in &o[a..z] { let mut d = c; d[x] = mix(c[x] ^ 0x1234567); self.leaves_order(m, d, best); } return } a = z; }
        let mut pos = [0u32; MX]; for (k, &x) in o.iter().enumerate() { pos[x] = k as u32; }
        let e: Vec<u32> = o.iter().map(|&x| Bits(self.below[x]).fold(0, |r, y| r | 1 << pos[y])).collect();
        if best.as_ref().map_or(true, |b| e < b.0) { *best = Some((e, o)) } }
}
