mod poset; mod bound; mod search; mod par;
use poset::*; use bound::*; use search::*; use std::io::BufRead; use std::time::Instant;
/// A setting from the environment, or `d` when it is not set.  A value that does not parse stops the run: it would otherwise be ignored.
fn env<T: std::str::FromStr>(k: &str, d: T) -> T { match std::env::var(k) { Ok(s) => s.parse().unwrap_or_else(|_| panic!("the setting {}={:?} is not a valid value", k, s)), Err(_) => d } }
fn cfg() -> Cfg {
    let mut c = [0.0; 8]; if let Ok(s) = std::env::var("C") { for (k, x) in s.split(',').enumerate() { c[k] = x.parse().unwrap(); } }
    Cfg { mode: env("MODE", 0), score: env("SCORE", 0), wsmall: env("WSMALL", 0), nsmall: env("NSMALL", 0), prune: env("PRUNE", 1e9), k: env("K", 0), deep: env("DEEP", 0), samp: env("SAMP", 0), we: 2, bonus: env("BONUS", 0.0), c }
}
fn row(l: &str) -> (P, u32) { let f: Vec<&str> = l.split('\t').collect(); let below: Vec<u32> = f[3].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); (P::from_below(f[1].parse().unwrap(), &below).reduce().0, f[2].parse().unwrap()) }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "test" => { // stdin: rows of gt.tsv: one-pass Phi* against the definition; ranks 1 and 2 exact
            let (mut k, mut c, mut e, mut bad) = (0, 0, 0, 0); let t = Instant::now();
            for l in std::io::stdin().lock().lines() { let (p, v) = row(&l.unwrap()); if p.n == 1 { continue }
                for small in [true, false] { let r = all_children(&p, small); assert_eq!(r.par, single(&p));
                    for x in 0..p.n { for y in 0..p.n { if !p.cmp(x, y) { assert_eq!(r.phi[y][x] as f64, single(&p.with(x, y)), "{:?} {} {}", p, x, y); c += 1; } } } }
                assert_eq!(p.hash(), p.dual().hash());
                if easy(&p) { e += 1; if clog2(all_children(&p, true).par as f32) != v { bad += 1; } }
                k += 1; if t.elapsed().as_secs_f64() > 60.0 { break } }
            println!("{} rows, {} children agree; rank 1/2 rows {}, not exact {}", k, c, e, bad);
        }
        "speed" => { // speed n i: cost of one pass along balanced random play
            let (n, i): (usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap()); let mut s = 12345u64; let mut acc = vec![(0u64, 0.0f64, 0u64); 33];
            for _ in 0..env("GAMES", 5) { let mut p = P::empty(n, i); let mut phi = 1e18; let mut sing = true; while p.n > 1 { let t = Instant::now(); let r = all_children(&p, phi < 4e9); let el = t.elapsed().as_secs_f64();
                if !sing { let z = &mut acc[p.n]; z.0 += 1; z.1 += el; z.2 += r.sets; } else { println!("  singletons {}: {} sets {:.5}s", (0..p.n).filter(|&x| p.below[x] | p.above[x] == 0).count(), r.sets, el); }
                let mut m: Vec<(f32, usize, usize)> = vec![]; for x in 0..p.n { for y in x + 1..p.n { if !p.cmp(x, y) { m.push((r.phi[x][y].max(r.phi[y][x]), x, y)); } } } m.sort_by(|a, b| a.partial_cmp(b).unwrap());
                s = mix(s.wrapping_add(0x9e3779b97f4a7c15)); let (_, x, y) = m[(s % 3).min(m.len() as u64 - 1) as usize]; let (lo, hi) = (r.phi[y][x] as f64, r.phi[x][y] as f64);
                let first = (s >> 20) as f64 / (1u64 << 44) as f64 * (lo + hi) < lo; phi = if first { lo } else { hi }; p = if first { p.with(x, y) } else { p.with(y, x) }.reduce().0;
                sing = sing && (0..p.n).filter(|&x| p.below[x] | p.above[x] == 0).count() >= 2; } }
            for (k, z) in acc.iter().enumerate() { if z.0 > 0 { println!("n={:2} {:4} positions {:9.1} us {:9} sets/pos", k, z.0, 1e6 * z.1 / z.0 as f64, z.2 / z.0); } }
        }
        "solve" => { // solve n i budget effort_from effort_to seconds [certfile]
            let g = |k: usize| a[k].parse::<usize>().unwrap(); let (n, i, b) = (g(2), g(3), g(4) as u8); let p = P::empty(n, i);
            let mut s = S::new(g(7) as f64, env("CAP", 40_000_000), cfg()); let t = Instant::now();
            for e in g(5)..=g(6) { s.cfg.we = e as u8; let ok = s.solve(&p, p.hash(), b, e as u8, 1e18);
                println!("V_{}({}) <= {} e={} {}  nodes {} table {} sets/node {:.0} {:.2}s", i, n, b, e, if ok { "FOUND" } else if s.out { "limit" } else { "no" }, s.nodes, s.ok.len() + s.fail.len(), s.sets as f64 / s.nodes as f64, t.elapsed().as_secs_f64());
                if ok { if let Some(fname) = a.get(8) { s.limit = 1e18; let mut f = std::io::BufWriter::new(std::fs::File::create(fname).unwrap()); println!("  certificate {:?}", s.cert(&p, b, s.cfg.we, &mut f)); } break }
                if s.out { break } }
            if env("BYN", 0) == 1 { println!("{:?}", s.byn); }
        }
        "psolve" => { // psolve n i budget w_from w_to seconds threads log2table [certfile]
            use std::sync::atomic::*; let g = |k: usize| a[k].parse::<usize>().unwrap(); assert!(g(4) < par::NONE as usize, "budget must be below {}: the table stores budgets in {} bits", par::NONE, par::OB); let (n, i, b) = (g(2), g(3), g(4) as u8); assert!(1 <= i && i <= n && n <= 32, "psolve: need 1 <= i <= n <= 32"); let p = P::empty(n, i); let t = Instant::now();
            assert!(g(6) <= 14, "width must be at most 14: the table keeps the width a position failed at in 4 bits, and the strategy writer may search one wider"); assert!(g(8) >= 1, "at least one thread"); assert!((3..=40).contains(&g(9)), "log2 of the table size must be 3 to 40");
            let table = par::Table::new(g(9) as u32); let maxload = (table.t.len() as f64 * env("LOAD", 0.9)) as u64; let pr = par::Par { c: env("C", -0.4), nsmall: env("NSMALL", 0), wsmall: env("WSMALL", 0), d: env("D", 0.5), t0: env("T0", -0.7), t1: env("T1", 0.12), m: env("M", 0.0), fit: env("FIT", 0), k: env("KR", 0), ntop: env("NTOP", 99), btop: env("BTOP", 0), wtop: env("WTOP", 0), open: env("OPEN", 2) as u8, openmin: env("OPENMIN", 0) as u8, cnt: env("CNT", 1), sym: env("SYM", 100.0), best1: env("BEST1", 0.0) as u8, keylog: env("KEYLOG", 0.0) as u8, relax: false };
            assert!(pr.wsmall <= 16, "WSMALL must be at most 16"); println!("settings {:?} LOAD={} threads={} table=2^{}", pr, env("LOAD", 0.9), g(8), g(9));
            for w in g(5)..=g(6) { let stop = AtomicBool::new(false); let done = AtomicU64::new(0); let nodes = AtomicU64::new(0);
                std::thread::scope(|sc| { for id in 0..g(8) as u64 { let (table, stop, done, nodes, p) = (&table, &stop, &done, &nodes, &p);
                    std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, move || { let mut k = par::W { t: table, stop, par: pr, id, nodes: 0, t0: t, limit: g(7) as f64, maxload, byn: [0; 33], force: None, wit: (0, 0, 0) };
                        let ok = k.solve(p, p.hash(), b, w as u8, 1e18);
                        // A limit sets stop inside solve. Only a worker completing before
                        // cancellation may report "no", and a win always takes priority.
                        let first = !stop.swap(true, Ordering::SeqCst);
                        if ok || first { done.fetch_max(1 + ok as u64, Ordering::SeqCst); }
                        nodes.fetch_add(k.nodes, Ordering::SeqCst); if env("BYN", 0) == 1 { println!("{:?}", k.byn); } }).unwrap(); } });
                let r = done.load(Ordering::SeqCst); let full = r == 0 && table.used.load(Ordering::SeqCst) > maxload; println!("V_{}({}) <= {} e={} {}  nodes {} table {} lost {} {:.2}s", i, n, b, w, if full { "limit (table full)" } else { ["limit", "no", "FOUND"][r as usize] }, nodes.load(Ordering::SeqCst), table.used.load(Ordering::SeqCst), table.lost.load(Ordering::SeqCst), t.elapsed().as_secs_f64());
                if env("KEYLOG", 0) >= 1 { println!("  positions expanded {} of which KEY > budget {}", par::KEYC[0].swap(0, Ordering::SeqCst), par::KEYC[1].swap(0, Ordering::SeqCst)); }
                if env("BESTLOG", 0) == 1 { let c: Vec<u64> = par::CROWD.iter().map(|x| x.swap(0, Ordering::SeqCst)).collect(); println!("  ranked {} lowest-score is symmetric {} | failed {} width used up {} lowest-score never tried {} | BEST1 tried {} won {}", c[0], c[1], c[2], c[3], c[4], c[5], c[6]); }
                if r == 2 { if let Some(fname) = a.get(10) { let mut k = par::W { t: &table, stop: &stop, par: pr, id: 0, nodes: 0, t0: t, limit: 1e18, maxload: u64::MAX, byn: [0; 33], force: None, wit: (0, 0, 0) };
                    let mut f = std::io::BufWriter::new(std::fs::File::create(fname).unwrap()); let c = par::cert(&mut k, &p, b, w as u8, &mut f); println!("  certificate (nodes, solved again) {:?} {:.1}s", c, t.elapsed().as_secs_f64());
                    if c.is_err() || std::io::Write::flush(&mut f).is_err() { eprintln!("the strategy file {} was not written in full", fname); std::process::exit(1) } } break }
                if r == 0 { break } }
        }
        "phi" => { // stdin: "i below,below,..." (rank, then for each element the hex mask of the elements below it) -> log2 Phi* of the reduced position; 0 if solved
            for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split(' ').collect(); let below: Vec<u32> = f[1].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect();
                let p = P::from_below(f[0].parse().unwrap(), &below).reduce().0; if p.n == 1 || easy(&p) { println!("0"); continue }
                println!("{:.5}", (all_children(&p, true).par as f64).log2()); } }
        "cfeats" => { for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split(' ').collect(); let below: Vec<u32> = f[4].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(f[2].parse().unwrap(), &below).reduce().0; let b: usize = f[3].parse().unwrap();
                if p.n == 1 || easy(&p) || b > 31 { continue } println!("{}", feats(&p).iter().map(|x| format!("{:.4}", x)).collect::<Vec<_>>().join(" ") + &format!(" {}", b)); } }
        "exact" => { let g = |k: usize| a[k].parse::<usize>().unwrap(); assert!(g(2) <= 16, "exact: n must be at most 16 (above that the bound is computed in floating point)"); let mut e = Ex::default(); let t = Instant::now(); let v = e.val(&P::empty(g(2), g(3)), 99); println!("V_{}({}) = {}   ({} positions searched, {} stored, {:.1}s)", g(3), g(2), v, e.nodes, e.m.len(), t.elapsed().as_secs_f64()); }
        "needle" => { // needle maxb step < strategy: per sampled position: n i b value distinct-comparisons working-at-b optimal disjoint own-optimal
            let maxb: u8 = a[2].parse().unwrap(); let step: usize = a[3].parse().unwrap(); let mut e = Ex::default(); let mut c = 0usize;
            for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split(' ').collect(); if f.len() < 10 || f[5] != "|" { continue }
                let b: u8 = f[3].parse().unwrap(); if b > maxb { continue } c += 1; if c % step != 0 { continue }
                let below: Vec<u32> = f[4].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(f[2].parse().unwrap(), &below);
                if !e.can(&p, b) { println!("ERROR position {} not solvable at its budget", f[0]); continue }
                let v = e.val(&p, b); let (_, _, comp) = P::colors(p.n, p.i, &p.below, &p.above);
                let (ou, ov): (usize, usize) = (f[6].parse().unwrap(), f[7].parse().unwrap()); let key = |q: &P, s: &P| { let (x, y) = (q.canon(), s.canon()); (x.min(y), x.max(y)) };
                let own = key(&p.with(ou, ov).reduce().0, &p.with(ov, ou).reduce().0); let mut ownopt = 0;
                let mut seen: Vec<(u128, u128)> = vec![]; let (mut w, mut o) = (0, 0); let mut masks: Vec<u64> = vec![]; let (mut alt, mut com) = (0, 0); let (pa, pb) = (p.with(ou, ov), p.with(ov, ou));
                for u in 0..p.n { for x in u + 1..p.n { if p.cmp(u, x) { continue } let q = p.with(u, x).reduce().0; let s = p.with(x, u).reduce().0; let k = key(&q, &s); if seen.contains(&k) { continue } seen.push(k);
                    if e.can(&q, b - 1) && e.can(&s, b - 1) { w += 1; masks.push(1u64 << comp[u] | 1u64 << comp[x]);
                        if e.can(&q, v - 1) && e.can(&s, v - 1) { o += 1; if k == own { ownopt = 1; } }
                        if v == b && k != own { alt += 1; // does this comparison still work after the strategy's own comparison, whichever way that goes? then the two are one route in two orders
                            if b >= 2 && [pa, pb].iter().all(|z| !z.cmp(u, x) && e.can(&z.with(u, x).reduce().0, b - 2) && e.can(&z.with(x, u).reduce().0, b - 2)) { com += 1; } } } } }
                let dis = (0..masks.len()).all(|i| (i + 1..masks.len()).all(|j| masks[i] & masks[j] == 0)) as u8;
                println!("{} {} {} {} {} {} {} {} {} {} {}", p.n, p.i, b, v, seen.len(), w, o, dis, ownopt, alt, com); }
            eprintln!("oracle: {} positions searched, {} stored", e.nodes, e.m.len()); }
        "ctest" => { // stdin: a strategy; the one-pass counts of every child against the definition
            let (mut k, mut bad) = (0u64, 0u64);
            for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split(' ').collect(); if f.len() < 10 || f[5] != "|" { continue }
                let below: Vec<u32> = f[4].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(f[2].parse().unwrap(), &below); if p.n > 16 { continue }
                let r = all_counts(&p); if r.0 != count1(&p) { bad += 1; }
                for u in 0..p.n { for v in 0..p.n { if p.cmp(u, v) { continue } k += 1; let q = p.with(u, v); if r.1[v][u] != count1(&q) || count1(&q) != count1(&q.reduce().0) { bad += 1; } } } }
            println!("{} children checked, {} wrong", k, bad); }
        "symtest" => { // stdin: a strategy. For every unordered pair of every position: do the two elements have the same color, and are the two outcomes isomorphic (exact canonical form)?
            // prints: positions; same-color pairs, of which isomorphic, of which isomorphic only up to duality; other pairs, of which isomorphic; then the same five counts for the comparisons the strategy names
            let (mut np, mut c) = (0u64, [0u64; 10]);
            for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split(' ').collect(); if f.len() < 10 || f[5] != "|" { continue }
                let below: Vec<u32> = f[4].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(f[2].parse().unwrap(), &below); np += 1;
                let (_, col, _) = P::colors(p.n, p.i, &p.below, &p.above); let (cu, cv): (usize, usize) = (f[6].parse().unwrap(), f[7].parse().unwrap());
                for u in 0..p.n { for v in u + 1..p.n { if p.cmp(u, v) { continue }
                    let q = p.with(u, v).reduce().0; let r = p.with(v, u).reduce().0; let cq = q.canon();
                    let iso = cq == r.canon(); let dual = !iso && cq == r.dual().canon(); let same = col[u] == col[v];
                    for o in if (u, v) == (cu.min(cv), cu.max(cv)) { vec![0, 5] } else { vec![0] } {
                        if same { c[o] += 1; if iso { c[o + 1] += 1; } if dual { c[o + 2] += 1; } } else { c[o + 3] += 1; if iso { c[o + 4] += 1; } } } } } }
            println!("{} positions | all pairs: same color {} (isomorphic {}, dual only {}), other {} (isomorphic {}) | named: same color {} (isomorphic {}, dual only {}), other {} (isomorphic {})", np, c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9]); }
        "slack" => { // stdin: certificate files; quantiles of b - log2 Phi* over their nodes, by b
            let mut q: Vec<Vec<f32>> = vec![vec![]; 64];
            for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let f: Vec<&str> = l.split(' ').collect(); let below: Vec<u32> = f[4].split(',').map(|x| u32::from_str_radix(x, 16).unwrap()).collect(); let p = P::from_below(f[2].parse().unwrap(), &below).reduce().0; let b: usize = f[3].parse().unwrap();
                if p.n == 1 || easy(&p) { continue } q[b].push(b as f32 - all_children(&p, b < 32).par.log2() as f32); }
            for b in 0..64 { let v = &mut q[b]; if v.len() < 20 { continue } v.sort_by(|a, b| a.partial_cmp(b).unwrap()); let g = |x: f64| v[((v.len() - 1) as f64 * x) as usize]; println!("b={:2} {:7} nodes  min {:.2} .1% {:.2} 1% {:.2} 5% {:.2} 50% {:.2}", b, v.len(), v[0], g(0.001), g(0.01), g(0.05), g(0.5)); }
        }
        "mine" => { // mine n i budget width seconds : which of the 16 best moves of sampled positions lead to success?
            let g = |k: usize| a[k].parse::<usize>().unwrap(); let (n, i, b) = (g(2), g(3), g(4) as u8); let p = P::empty(n, i);
            let mut s = S::new(g(6) as f64, 30_000_000, cfg()); s.solve(&p, p.hash(), b, g(5) as u8, 1e18); let log = std::mem::take(&mut s.log); s.cfg.samp = 0;
            eprintln!("{} positions, {} sampled", s.nodes, log.len());
            for (gid, (p, b)) in log.iter().enumerate() { if s.ok.len() + s.fail.len() > 25_000_000 { s.ok.clear(); s.fail.clear(); }
                let ks = s.kids(p, *b, if *b < 32 { 1.0 } else { 1e18 }, 16); if ks.len() < 3 { continue } let mut rows = vec![];
                let sh = |x: usize| { let mut m = 1u32 << x; loop { let mut g = m; for y in Bits(m) { g |= p.below[y] | p.above[y]; } if g == m { return m } m = g; } };
                for (k, (q, r, mv)) in ks.iter().enumerate() { s.t0 = Instant::now(); s.limit = 0.3; s.out = false; let e = g(5) as u8;
                    let ok = |s: &mut S, z: &Kid| z.easy || s.solve(&z.p, z.h, b - 1, e, z.f as f64);
                    let y = if ok(&mut s, q) && ok(&mut s, r) { 1 } else if s.out { -1 } else { 0 };
                    let (u, v) = (mv.u as usize, mv.v as usize); let (cu, cv) = (sh(u), sh(v));
                    let f = |z: &Kid| { let r: u32 = z.p.below[..z.p.n].iter().map(|x| x.count_ones()).sum(); (z.p.n, z.p.i.min(z.p.n + 1 - z.p.i), (z.p.n * (z.p.n - 1) / 2) as u32 - r) }; let (fq, fr) = (f(q), f(r));
                    rows.push((y, format!("{} {} {} {} {} {} {:.4} {:.4} {} {} {} {} {} {} {} {} {} {} {} {} {} {}", gid, p.n, p.i, b, k, y, q.f.log2(), r.f.log2(), fq.0, fq.1, fq.2, fr.0, fr.1, fr.2, (cu == cv) as u8, cu.count_ones(), cv.count_ones(), p.below[u].count_ones(), p.above[u].count_ones(), p.below[v].count_ones(), p.above[v].count_ones(), (q.h == r.h) as u8))); }
                if rows.iter().any(|r| r.0 == 1) && rows.iter().any(|r| r.0 != 1) { for r in rows { println!("{}", r.1); } } }
        }
        "pn" => { // pn n i budget k seconds [certfile]   (K moves; C[0]=balance weight, C[2..6] = init, C[6] = pn sum weight)
            let g = |k: usize| a[k].parse::<usize>().unwrap(); let (n, i, b) = (g(2), g(3), g(4) as u8); let p = P::empty(n, i);
            let mut cf = cfg(); cf.k = g(5); let mut s = S::new(g(6) as f64, env("CAP", 40_000_000), cf); let t = Instant::now();
            s.mid(&p, p.hash(), b, 1e18, f32::INFINITY, f32::INFINITY, 0); let ok = s.ok.get(&p.hash()).map_or(false, |&u| u <= b);
            println!("V_{}({}) <= {} e={} {}  nodes {} table {} sets/node {:.0} {:.2}s", i, n, b, g(5), if ok { "FOUND" } else if s.out { "limit" } else { "no" }, s.nodes, s.ok.len() + s.fail.len() + s.pd.len(), s.sets as f64 / s.nodes as f64, t.elapsed().as_secs_f64());
            if ok { if let Some(fname) = a.get(7) { s.limit = 1e18; let mut f = std::io::BufWriter::new(std::fs::File::create(fname).unwrap()); println!("  certificate {:?}", s.cert(&p, b, s.cfg.we, &mut f)); } }
        }
        "feats" => { // stdin gt rows -> features
            for l in std::io::stdin().lock().lines() { let (p, v) = row(&l.unwrap()); if easy(&p) { continue }
                println!("{}", feats(&p).iter().map(|x| format!("{:.4}", x)).collect::<Vec<_>>().join(" ") + &format!(" {}", v)); }
        }
        _ => {}
    }
}
fn feats(p: &P) -> Vec<f64> {
    let r = all_children(p, true); let n = p.n; let mut inc = 0; let mut bal: Vec<f64> = vec![];
    for x in 0..n { for y in x + 1..n { if !p.cmp(x, y) { inc += 1; bal.push((r.phi[x][y].max(r.phi[y][x]) as f64).log2() + 1.0 - r.par.log2()); } } }
    bal.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let (mut sing, mut comps, mut left, mut pairs, mut big) = (0, 0, p.all(), 0, 0);
    while left != 0 { let mut m = left & left.wrapping_neg(); loop { let mut g = m; for x in Bits(m) { g |= p.below[x] | p.above[x]; } if g == m { break } m = g; }
        left &= !m; comps += 1; let k = m.count_ones(); if k == 1 { sing += 1 } if k == 2 { pairs += 1 } big = big.max(k); }
    let mut rel = 0; let mut cov = 0; let mut mns = 0; let mut mxs = 0; let mut udsq = 0.0;
    for x in 0..n { rel += p.below[x].count_ones(); mns += (p.below[x] == 0) as u32; mxs += (p.above[x] == 0) as u32; for y in Bits(p.below[x]) { cov += (p.below[x] & p.above[y] == 0) as u32; }
        let a = p.below[x].count_ones() as f64 / (n + 1 - p.i) as f64; let b = p.above[x].count_ones() as f64 / p.i as f64; udsq += a * a + b * b; }
    let j = p.i.min(n + 1 - p.i);
    vec![r.par.log2(), n as f64, j as f64, inc as f64, sing as f64, comps as f64, pairs as f64, big as f64, rel as f64, cov as f64, mns as f64, mxs as f64, udsq, bal[0], bal[bal.len().min(4) - 1], (r.sets as f64).log2()]
}

/// Exhaustive solver for small positions: every comparison is tried, the only pruning is Phi* <= 2^b (sound), the table key is the exact canonical form.
#[derive(Default)] struct Ex { m: std::collections::HashMap<u128, (u8, u8)>, nodes: u64 }
impl Ex {
    fn can(&mut self, p: &P, b: u8) -> bool {
        if p.n == 1 { return true }
        let k = p.canon(); let (lo, hi) = *self.m.get(&k).unwrap_or(&(0, 255)); if b >= hi { return true } if b < lo { return false }
        self.nodes += 1; let mut ok = false;
        if b > 0 { let r = all_children(p, p.n <= 16); let lim = 2f64.powi(b as i32) * 1.00001;
            if r.par <= lim { let half = (lim * 0.5) as f32; let mut mv: Vec<(f32, usize, usize)> = vec![];
                for u in 0..p.n { for v in u + 1..p.n { if p.cmp(u, v) { continue } let (f, g) = (r.phi[v][u], r.phi[u][v]); if f <= half && g <= half { mv.push((f.max(g), u, v)); } } }
                mv.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
                for (_, u, v) in mv { let q = p.with(u, v).reduce().0; let s = p.with(v, u).reduce().0; if self.can(&q, b - 1) && self.can(&s, b - 1) { ok = true; break } } } }
        let e = self.m.entry(k).or_insert((0, 255)); if ok { e.1 = e.1.min(b) } else { e.0 = e.0.max(b + 1) } ok
    }
    fn val(&mut self, p: &P, cap: u8) -> u8 { let mut b = 0; while b < cap && !self.can(p, b) { b += 1 } b }
}
