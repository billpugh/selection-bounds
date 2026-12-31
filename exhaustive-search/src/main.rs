mod poset; mod bound; mod search; mod refute;
use poset::*; use bound::*; use std::io::BufRead; use std::time::Instant; use std::hint::black_box;
struct Rng(u64); impl Rng { fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15); mix(self.0) } fn under(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize } }
fn pairs(p: &P) -> Vec<(usize, usize)> { let mut v = vec![]; for a in 0..p.n { for b in a + 1..p.n { if !p.cmp(a, b) { v.push((a, b)) } } } v }
fn check(p: &P) -> usize { let r = all_children(p, true); assert_eq!(r.par, single(p)); let mut c = 0;
    for (a, b) in pairs(p) { for (u, v) in [(a, b), (b, a)] { let q = p.with(u, v); let s = single(&q); let g = r.child(u, v);
        assert_eq!(g, s, "child bound mismatch {:?} {} {}", p, u, v); assert_eq!(single(&q.reduce().0), s, "reduction changed bound"); c += 1; } } c }
/// positions met by plausible play: random choice among the best few moves by max child Phi*
fn play(n: usize, i: usize, games: usize, seed: u64) -> Vec<P> { let mut r = Rng(seed); let mut out = vec![];
    for _ in 0..games { let mut p = P::empty(n, i); while p.n > 1 {
        let a = all_children(&p, true); let mut m: Vec<_> = pairs(&p).into_iter().map(|(x, y)| (a.child(x, y).phi.max(a.child(y, x).phi), x, y)).collect(); m.sort();
        let (_, x, y) = m[r.under(m.len().min(4))]; let (lo, hi) = (a.child(x, y).phi, a.child(y, x).phi);
        p = if (r.next() % (lo + hi)) < lo { p.with(x, y) } else { p.with(y, x) }.reduce().0; if p.n > 1 { out.push(p); } } } out }
fn main() { let a: Vec<String> = std::env::args().collect(); match a[1].as_str() {
    "table" => { // stdin: Cremer's table. Strength of bounds + correctness of one-pass
        let lk = |p: &P, r: &All| { if p.n <= 1 { return 0 } let mut best = 99; for (x, y) in pairs(p) { best = best.min(r.child(x, y).lb().max(r.child(y, x).lb())); } (1 + best).max(r.par.lb()) };
        let every: usize = a[2].parse().unwrap(); let (sh, ns): (usize, usize) = (a[3].parse().unwrap(), a[4].parse().unwrap()); let mut n = 0u64; let mut ch = 0; let names = ["log|Phi*|", "KEY", "LB=max", "LB+1ply"]; let mut gap = [0u64; 4]; let mut ex = [0u64; 4]; let mut bad = [0u64; 4]; let mut byn = vec![[0u64; 5]; 13];
        for (ln, l) in std::io::stdin().lock().lines().enumerate() { let l = l.unwrap(); let f: Vec<&str> = l.split('\t').collect(); if f[0] == "1" || ln % ns != sh { continue }
            let i: usize = f[1].parse().unwrap(); let v: u32 = f[2].parse().unwrap(); let below: Vec<u32> = f[3].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(i, &below);
            let r = all_children(&p, true); if ln / ns % every == 0 { ch += check(&p); }
            let b = [clog2(r.par.phi), r.par.key, r.par.lb(), lk(&p, &r)]; n += 1;
            for k in 0..4 { if b[k] > v { bad[k] += 1 } else { gap[k] += (v - b[k]) as u64; ex[k] += (b[k] == v) as u64; } }
            let c = &mut byn[p.n]; c[0] += 1; c[1] += (v - b[2].min(v)) as u64; c[2] += (v - b[3].min(v)) as u64; c[3] += (b[2] == v) as u64; c[4] += (b[3] == v) as u64; }
        println!("rows {}  children cross-checked {}", n, ch);
        for k in 0..4 { println!("{:10} violations {}  mean gap {:.4}  exact {:.2}%", names[k], bad[k], gap[k] as f64 / n as f64, 100.0 * ex[k] as f64 / n as f64); }
        for (k, c) in byn.iter().enumerate() { if c[0] > 0 { let t = c[0] as f64; println!("n={:2} rows {:8} gap LB {:.3} -> 1ply {:.3}; exact {:.1}% -> {:.1}%", k, c[0], c[1] as f64 / t, c[2] as f64 / t, 100.0 * c[3] as f64 / t, 100.0 * c[4] as f64 / t) } } }
    "bench" => { let (n, i, g): (usize, usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap());
        let ps = play(n, i, g, 1); let chk: usize = ps.iter().step_by(7).map(check).sum(); let kids: usize = ps.iter().map(|p| 2 * pairs(p).len()).sum();
        let t = Instant::now(); for p in &ps { black_box(single(p)); } let ts = t.elapsed().as_secs_f64();
        let t = Instant::now(); for p in &ps { for (x, y) in pairs(p) { black_box(single(&p.with(x, y))); black_box(single(&p.with(y, x))); } } let tn = t.elapsed().as_secs_f64();
        let t = Instant::now(); for p in &ps { black_box(all_children(p, true)); } let ta = t.elapsed().as_secs_f64();
        let t = Instant::now(); for p in &ps { black_box(all_children(p, false)); } let tp = t.elapsed().as_secs_f64();
        let mut sk = [0.0; 3]; for d in 0..3u32 { let t = Instant::now(); let mut alive = 0; for (p, l) in ps.iter().zip(ps.iter().map(|p| single(p).lb()).collect::<Vec<_>>()) { let cap = (l + d).saturating_sub(1);
            for (x, y) in pairs(p) { // likelier-dead outcome (fewer new relations) first, skip the other if dead
                let ad = |u: usize, v: usize| (p.above[u].count_ones() + 1) * (p.below[v].count_ones() + 1); let (x, y) = if ad(x, y) <= ad(y, x) { (x, y) } else { (y, x) };
                if capped(&p.with(x, y), cap).is_some() && capped(&p.with(y, x), cap).is_some() { alive += 1; } } } black_box(alive); sk[d as usize] = t.elapsed().as_secs_f64(); }
        println!("  capped+skip baseline, budget = LB+0/+1/+2: {:.1} / {:.1} / {:.1} us/position => one pass is {:.1}x / {:.1}x / {:.1}x faster", 1e6 * sk[0] / ps.len() as f64, 1e6 * sk[1] / ps.len() as f64, 1e6 * sk[2] / ps.len() as f64, sk[0] / ta, sk[1] / ta, sk[2] / ta);
        println!("V_{}({}): {} positions, {} children ({} cross-checked). us/position: parent alone {:.1}; children one by one {:.1}; one pass {:.1} ({:.1}x); one pass, Phi* only {:.1} ({:.1}x). us/child one pass {:.3}", i, n, ps.len(), kids, chk, 1e6 * ts / ps.len() as f64, 1e6 * tn / ps.len() as f64, 1e6 * ta / ps.len() as f64, tn / ta, 1e6 * tp / ps.len() as f64, tn / tp, 1e6 * ta / kids as f64); }
    "solve" => { // solve n i budget maxwidth seconds certfile [first width; default EXHAUSTIVE_W0 or 1]
        let g = |k: usize| a[k].parse::<usize>().unwrap(); assert!(g(4) <= 255 && g(5) <= 255, "budget and width are at most 255"); let (n, i, b, mw) = (g(2), g(3), g(4) as u8, g(5) as u8); let p = P::empty(n, i); let mut s = search::S::new(g(6) as f64);
        // the result line says whether the weaker pairing rule was on: with it, "not found" is a lower bound only if that rule is true
        let how = format!("pairing rule {}, cap {}", if s.pair { "ON (a conditional result)" } else { "off" }, s.cap);
        if cfg!(not(feature = "w64")) { assert!((single(&p).phi as f64) < 4.2e9, "needs --features w64"); }
        let w0: u8 = a.get(8).cloned().or_else(|| std::env::var("EXHAUSTIVE_W0").ok()).map_or(1, |x| x.parse().unwrap()); for w in w0..=mw { let ok = s.solve(&p, p.canon(), b, w); println!("V_{}({}) <= {} width {}: {} nodes {} {:.1}s  [{}]", i, n, b, w, if ok { "FOUND" } else if s.out { if s.nodes as usize >= s.cap { "timeout (position cap reached)" } else { "timeout" } } else { "not found" }, s.nodes, s.t0.elapsed().as_secs_f64(), how);
            if s.mono > 0 { println!("  EXHAUSTIVE_MONO={}: positions met again below a budget at which they had failed: {}; table entries won {} failed {} distinct failed positions {}", s.mono, s.again, s.ok.len(), s.fail.len(), s.hi.len()); }
            if ok { let mut f = std::io::BufWriter::new(std::fs::File::create(&a[7]).unwrap()); println!("  certificate nodes {}", s.cert(&p, b, w, &mut f)); std::io::Write::flush(&mut f).expect("the strategy file was not written in full"); break } if s.out { break } } }
    "refute" => { // refute n i budget seconds outfile: exhaustive search, then a file for check_refutation.cpp
        // with EXHAUSTIVE_PAIR=1 the search and the file assume the weaker pairing rule: check the file with `check_refutation ... pairing`
        let g = |k: usize| a[k].parse::<usize>().unwrap(); assert!(1 <= g(3) && g(3) <= g(2) && g(2) <= 30, "refute: need 1 <= i <= n <= 30 (check_refutation.cpp reads at most 30 elements)"); assert!(g(4) <= 62, "refute: the budget must be at most 62");
        let (n, i, b) = (g(2), g(3), g(4) as u8); let p = P::empty(n, i);
        if cfg!(not(feature = "w64")) { assert!((single(&p).phi as f64) < 4.2e9, "needs --features w64"); }
        let mut s = search::S::new(g(5) as f64); let ok = s.solve(&p, p.canon(), b, 255); if ok || s.out { println!("V_{}({}) <= {}: {}", i, n, b, if ok { "FOUND, nothing to refute" } else { "timeout" }); std::process::exit(1) }
        let mut f = std::io::BufWriter::new(std::fs::File::create(&a[6]).unwrap()); let (k, e) = refute::write(&s, &p, b, &mut f); std::io::Write::flush(&mut f).expect("the refutation file was not written in full");
        println!("V_{}({}) > {}{}: searched {} positions; wrote {} nodes, {} entries, {:.1}s", i, n, b, if s.pair { " if the weaker pairing rule is true" } else { "" }, s.nodes, k, e, s.t0.elapsed().as_secs_f64()); }
    "exact" => { // stdin: table rows; check solver says yes at V and (full width) no at V-1
        let (mut k, mut nodes) = (0, 0); let t = Instant::now(); for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split('\t').collect(); if f[0] == "1" { continue }
            let below: Vec<u32> = f[3].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(f[1].parse().unwrap(), &below).reduce().0; let v: u8 = f[2].parse().unwrap();
            if cfg!(not(feature = "w64")) { assert!((single(&p).phi as f64) < 4.2e9, "needs --features w64"); }
            let mut s = search::S::new(1e9); assert!(!s.pair, "exact: unset EXHAUSTIVE_PAIR, the answer would hold only if the pairing rule does");
            let ub = s.solve(&p, p.canon(), v, 255); assert!(!s.out, "stopped at the position cap (EXHAUSTIVE_CAP) before an answer: {}", l); assert!(ub, "UB fails {}", l);
            if v > 0 { let lo = s.solve(&p, p.canon(), v - 1, 255); assert!(!s.out, "stopped at the position cap (EXHAUSTIVE_CAP) before an answer: {}", l); assert!(!lo, "LB fails {}", l) } k += 1; nodes += s.nodes; if t.elapsed().as_secs_f64() > 45.0 { break } }
        println!("exact solver agrees with table on {} rows ({} nodes, {:.0}s)", k, nodes, t.elapsed().as_secs_f64()); }
    "absorb" => { // G = V_j(P + isolated x) - V_i(P), j in {i, i+1}; is G <= 2 blocked only by the lower bound?
        let val = |p: &P| -> u8 { let p = p.reduce().0; if p.n == 1 { return 0 } let mut s = search::S::new(1e9); let mut b = single(&p).lb() as u8; let h = p.canon(); while !s.solve(&p, h, b, 255) { b += 1 } b };
        let mut hist: std::collections::BTreeMap<(i32, bool), u64> = Default::default(); let t = Instant::now(); let mut ex = vec![]; let mut k = 0;
        for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split('\t').collect(); if f[0] == "1" { continue } let i: usize = f[1].parse().unwrap(); let v: i32 = f[2].parse().unwrap();
            let below: Vec<u32> = f[3].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(i, &below); k += 1;
            for j in [i, i + 1] { if (j == i && 2 * i > p.n + 1) || (j > i && 2 * (p.n + 1 - i) > p.n + 1) { continue } let mut q = p; q.n += 1; q.i = j; let g = val(&q) as i32 - v; let lbok = single(&q).lb() as i32 <= v + 2; *hist.entry((g, lbok)).or_insert(0) += 1; if g > 2 && lbok { ex.push((p.n, i, j, f[3].to_string(), v, g)); } }
            if t.elapsed().as_secs_f64() > 50.0 { break } }
        ex.sort(); println!("{} positions; histogram (G, LB(P+x)<=V(P)+2): {:?}\n smallest unexplained: {:?}", k, hist, &ex[..ex.len().min(3)]); }
    "canontest" => { // canon invariant under relabeling and separates what brute-force isomorphism separates (n <= 7)
        let mut r = Rng(5); let mut cl: std::collections::HashMap<u128, (P, Vec<u32>)> = Default::default(); let mut forms: std::collections::HashMap<(usize, usize, Vec<u32>), u128> = Default::default();
        for _ in 0..60000 { let n = 3 + r.under(5); let i = 1 + r.under(n); let mut p = P::empty(n, i); for _ in 0..r.under(2 * n) { let (x, y) = (r.under(n), r.under(n)); if !p.cmp(x, y) { p = p.with(x, y) } }
            let mut pm: Vec<usize> = (0..n).collect(); for k in (1..n).rev() { pm.swap(k, r.under(k + 1)) } let mut q = P::empty(n, i); for x in 0..n { for y in Bits(p.below[x]) { q.below[pm[x]] |= 1 << pm[y]; q.above[pm[y]] |= 1 << pm[x]; } }
            let h = p.canon(); assert_eq!(h, q.canon()); if cl.contains_key(&h) && n > 5 && r.under(8) > 0 { continue }
            // brute force minimum over all n! labelings
            let mut best: Option<Vec<u32>> = None; let mut a: Vec<usize> = (0..n).collect(); fn go(p: &P, a: &mut Vec<usize>, k: usize, b: &mut Option<Vec<u32>>) { if k == a.len() { let mut e = vec![0u32; p.n]; for x in 0..p.n { for y in Bits(p.below[x]) { e[a[x]] |= 1 << a[y]; } } if b.as_ref().map_or(true, |z| e < *z) { *b = Some(e) } return } for j in k..a.len() { a.swap(k, j); go(p, a, k + 1, b); a.swap(k, j); } }
            go(&p, &mut a, 0, &mut best); let e = best.unwrap(); let o = cl.entry(h).or_insert((p, e.clone())); assert_eq!(o.1, e, "canon merged non-isomorphic posets"); let g = forms.entry((n, i, e)).or_insert(h); assert_eq!(*g, h, "canon split an isomorphism class"); }
        println!("canon ok: {} classes", cl.len()); }
    c => { eprintln!("unknown command {:?}", c); std::process::exit(2) } } }
