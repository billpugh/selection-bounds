// Verifier for refutation files.  It shares no code with the search that writes them.
//
//     c++ -O2 -std=c++20 -pthread check_refutation.cpp -o check_refutation
//     ./check_refutation FILE n i b [threads [pairing]]
//
// prints VALID if FILE proves V_i(n) > b: that the i-th largest of n elements cannot always be
// found with b comparisons.  Otherwise it prints INVALID and the first fault it met.
//
// The file has one line per node, and line k (from 0) is node k:
//
//     n i b below0,below1,... | u v child perm | u v child perm | ...
//
// A node is a partial order on n elements, a rank i and a budget b.  below[x] is a hexadecimal
// bit mask of the elements known to be smaller than element x.  The node claims that finding
// the i-th largest element of this order needs more than b comparisons.  Node 0 is the problem
// itself, with nothing known.
//
// By induction on b, every claim holds if every node passes these tests:
//
//   1. The masks are a strict partial order, 1 <= i <= n, and b >= 0.
//   2. The node is not already solved: no element has exactly i-1 elements known larger and
//      n-i known smaller.
//   3. If b > 0, every pair {u,v} of unordered elements has an answer after which more than
//      b-1 comparisons are still needed.  The pair is covered in one of two ways:
//      a. Listed.  An entry "u v child perm" says: add u > v, close under transitivity, remove
//         the decided elements, and the result is node `child`, whose budget is exactly b-1.
//         perm gives the relabeling: its k-th letter ('a' = 0) is the element of the child that
//         the k-th remaining element becomes.
//      b. Not listed.  Then for u > v or for v > u the counting bound, max(ceil(lg Phi*), KEY),
//         exceeds b-1.  The bound is computed here from its definition.
//
// With the word `pairing` as the last argument, the program assumes the weaker pairing rule: in
// a position with at least three fresh elements (elements related to nothing), some optimal
// strategy begins by comparing two of them.  Any two fresh elements are alike, so at such a node
// test 3 is applied to one pair only, the two fresh elements with the lowest numbers.  The rule
// is a conjecture, and the program then prints not VALID but VALID IF THE WEAKER PAIRING RULE HOLDS.
//
// What this rests on, besides this program: the counting bound (J. Cremer, proved in Lean, and
// proved again in the paper), the removal of decided elements (a lemma of the paper), and the
// fact that comparing two elements whose order is already known cannot help.
#include <algorithm>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fcntl.h>
#include <mutex>
#include <sstream>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <thread>
#include <vector>
using namespace std;

const int MAX_ELEMENTS = 30;
const int MAX_BUDGET = 62;   // so that 2^budget fits in 64 bits with room to spare

typedef uint32_t Set;        // a set of elements, as a bit mask

struct Poset {
    int n = 0;               // number of elements
    int i = 0;               // the rank asked for
    vector<Set> below;       // below[x]: the elements known to be smaller than x
    vector<Set> above;       // above[x]: the elements known to be larger than x
};

// One entry of a node: after u > v the problem is node `child`, relabeled by `perm`.
struct Entry {
    int u, v;
    long child;
    string perm;
};

struct Node {
    Poset p;
    int b = 0;                        // the budget
    const char* entries = nullptr;    // the node's entries: text in the mapped file,
    const char* end = nullptr;        // from `entries` up to `end`
};

static bool has(Set s, int x) { return s >> x & 1; }

static Set only(int x) { return Set(1) << x; }

// To visit the elements of a set s, lowest-numbered first:
//     for (Set rest = s; rest; rest = without_lowest(rest)) { int x = lowest(rest); ... }
static int lowest(Set s) { return countr_zero(s); }

static Set without_lowest(Set s) { return s & (s - 1); }

// Compute p.above from p.below.
static void fill_above(Poset& p) {
    p.above.assign(p.n, 0);
    for (int x = 0; x < p.n; x++)
        for (int y = 0; y < p.n; y++)
            if (has(p.below[x], y)) p.above[y] |= only(x);
}

// No element is below itself, no mask names an element that does not exist, and whenever y is
// below x, everything below y is below x.
static bool is_strict_order(const Poset& p) {
    for (int x = 0; x < p.n; x++) {
        if (has(p.below[x], x) || p.below[x] >> p.n) return false;
        for (int y = 0; y < p.n; y++)
            if (has(p.below[x], y) && (p.below[y] & ~p.below[x])) return false;
    }
    return true;
}

// Is some element already known to be the i-th largest?
static bool solved(const Poset& p) {
    for (int x = 0; x < p.n; x++)
        if (popcount(p.above[x]) == p.i - 1 && popcount(p.below[x]) == p.n - p.i) return true;
    return false;
}

// The order p with u > v added, closed under transitivity: u and everything above u is now
// above v and above everything below v.
static Poset add(const Poset& p, int u, int v) {
    Poset q = p;
    Set v_and_below = p.below[v] | only(v);
    for (int x = 0; x < p.n; x++)
        if (x == u || has(p.below[x], u)) q.below[x] |= v_and_below;
    fill_above(q);
    return q;
}

// Remove the decided elements, repeatedly, and renumber the rest keeping their order.
// An element with at least i others above it is smaller than the i-th largest.  An element with
// at least n-i+1 below it is larger than it, and removing it lowers the rank asked for by one.
static Poset eliminate(const Poset& p) {
    Set keep = (Set(1) << p.n) - 1;
    int n = p.n, i = p.i;
    for (;;) {
        Set low = 0, high = 0;
        for (int x = 0; x < p.n; x++) {
            if (!has(keep, x)) continue;
            if (popcount(p.above[x] & keep) >= i) low |= only(x);
            if (popcount(p.below[x] & keep) >= n - i + 1) high |= only(x);
        }
        if (!(low | high)) break;
        if (low & high) {
            puts("elimination: an element is both above and below the one asked for");
            exit(2);
        }
        keep &= ~(low | high);
        n -= popcount(low | high);
        i -= popcount(high);
    }
    vector<int> old;   // old[a]: the element of p that becomes element a
    for (int x = 0; x < p.n; x++)
        if (has(keep, x)) old.push_back(x);
    Poset q;
    q.n = n;
    q.i = i;
    q.below.assign(n, 0);
    for (int a = 0; a < n; a++)
        for (int c = 0; c < n; c++)
            if (has(p.below[old[a]], old[c])) q.below[a] |= only(c);
    fill_above(q);
    return q;
}

// Call f(s) for every up-set s of p that extends `s` by `need` of the elements
// order[k], order[k+1], ...  An up-set contains everything above each of its members.  `order`
// lists the elements so that each comes after everything above it, so an element may be added
// exactly when everything above it is already in s.  Each up-set is reached once: by the one
// path that takes its members and skips the rest.
template <class F>
static void up_sets(const Poset& p, const vector<int>& order, size_t k, Set s, int need, F& f) {
    if (need == 0) {
        f(s);
        return;
    }
    if (order.size() - k < size_t(need)) return;
    int x = order[k];
    if (!(p.above[x] & ~s)) up_sets(p, order, k + 1, s | only(x), need - 1, f);
    up_sets(p, order, k + 1, s, need, f);
}

// Is the counting bound of p, max(ceil(lg Phi*), KEY), greater than `limit`?
//
//   For an up-set L of size i-1:  b(L) = (number of maximal elements of the complement of L) - 1.
//   For an up-set A of size i:    a(A) = (number of minimal elements of A) - 1.
//   Phi* = sum over L of (2^b(L) - b(L) - 1)  +  sum over A of 2^a(A).
//   KEY  = the largest a(L + e) + b(L), over L and the maximal elements e of its complement.
//
// ceil(lg Phi*) > limit exactly when Phi* > 2^limit.
static bool bound_exceeds(const Poset& p, int limit) {
    Set all = (Set(1) << p.n) - 1;

    // The elements in order of the number of elements above them: each after all above it.
    vector<int> order;
    for (int d = 0; d < p.n; d++)
        for (int x = 0; x < p.n; x++)
            if (popcount(p.above[x]) == d) order.push_back(x);

    auto count_minimal = [&](Set s) {
        int count = 0;
        for (Set rest = s; rest; rest = without_lowest(rest))
            if (!(p.below[lowest(rest)] & s)) count++;
        return count;
    };

    uint64_t sum_L = 0;        // sum over L of 2^b(L)
    uint64_t subtract_L = 0;   // sum over L of (b(L) + 1)
    uint64_t sum_A = 0;        // sum over A of 2^a(A)
    uint64_t pairs_A = 0;      // sum over A of (a(A) + 1)
    int key = 0;

    auto visit_L = [&](Set L) {
        Set complement = all & ~L, maximal = 0;
        for (Set rest = complement; rest; rest = without_lowest(rest))
            if (!(p.above[lowest(rest)] & complement)) maximal |= only(lowest(rest));
        int b = popcount(maximal) - 1;
        sum_L += uint64_t(1) << b;
        subtract_L += b + 1;
        for (Set rest = maximal; rest; rest = without_lowest(rest))
            key = max(key, count_minimal(L | only(lowest(rest))) - 1 + b);
    };
    auto visit_A = [&](Set A) {
        int a = count_minimal(A) - 1;
        sum_A += uint64_t(1) << a;
        pairs_A += a + 1;
    };

    up_sets(p, order, 0, 0, p.i - 1, visit_L);
    // An early answer.  Phi* is at least sum_L: the amount subtracted from sum_L is subtract_L,
    // which always equals pairs_A (see below), and pairs_A is at most sum_A because a+1 <= 2^a.
    if (key > limit || sum_L > uint64_t(1) << limit) return true;

    up_sets(p, order, 0, 0, p.i, visit_A);
    // Both count the pairs (L, e) with e maximal in the complement of L: each such pair is a
    // up-set A = L + e of size i together with one of its minimal elements.  So they are
    // equal; the test guards against a mistake in this program.
    if (subtract_L != pairs_A) {
        puts("bound: the two counts of the same pairs differ");
        exit(2);
    }
    uint64_t phi = sum_L + sum_A - subtract_L;
    return key > limit || phi > uint64_t(1) << limit;
}

// Read the entries of a node.  Returns false if the text cannot be read.
static bool read_entries(const Node& t, vector<Entry>& entries) {
    istringstream text(string(t.entries, t.end));
    string bar;
    while (text >> bar) {
        Entry e;
        if (bar != "|" || !(text >> e.u >> e.v >> e.child >> e.perm)) return false;
        entries.push_back(std::move(e));
    }
    return true;
}

// Test 3a for one entry of node t: after u > v the problem is the child it names.
// Returns the fault, or "" if there is none.
static string check_entry(const vector<Node>& nodes, const Node& t, const Entry& e) {
    if (e.child < 0 || e.child >= long(nodes.size())) return "missing child";
    const Node& child = nodes[e.child];
    if (child.b != t.b - 1) return "child has the wrong budget";

    Poset q = eliminate(add(t.p, e.u, e.v));
    if (q.n != child.p.n || q.i != child.p.i || e.perm.size() != size_t(q.n))
        return "child has the wrong size or rank";

    // perm must be a one-to-one relabeling of the elements of q ...
    Set used = 0;
    for (char letter : e.perm) {
        int z = letter - 'a';
        if (z < 0 || z >= q.n || has(used, z)) return "not a permutation";
        used |= only(z);
    }
    // ... under which q is exactly the child's order.
    for (int a = 0; a < q.n; a++)
        for (int d = 0; d < q.n; d++)
            if (has(q.below[a], d) != has(child.p.below[e.perm[a] - 'a'], e.perm[d] - 'a'))
                return "child is not the listed position";
    return "";
}

// Tests 1 to 3 for node k.  Returns the fault, or "" if there is none.  Adds to `dead` the pairs
// covered by the bound and to `listed` the pairs covered by an entry.  With `assume_pairing`, a
// node with three or more fresh elements need only cover its first two fresh elements, and
// `by_rule` counts such nodes.
static string check(const vector<Node>& nodes, long k, bool assume_pairing,
                    uint64_t& dead, uint64_t& listed, uint64_t& by_rule) {
    const Node& t = nodes[k];
    const Poset& p = t.p;

    // Tests 1 and 2.
    if (p.i < 1 || p.i > p.n || t.b < 0 || t.b > MAX_BUDGET) return "bad rank or budget";
    if (!is_strict_order(p)) return "not a strict partial order";
    if (solved(p)) return "already solved";

    // The entries, indexed by their pair.  A pair listed twice keeps its last entry.
    vector<Entry> entries;
    if (!read_entries(t, entries)) return "unreadable entry";
    vector<const Entry*> entry_for(p.n * p.n, nullptr);
    for (const Entry& e : entries) {
        bool two_elements = e.u >= 0 && e.v >= 0 && e.u < p.n && e.v < p.n && e.u != e.v;
        if (!two_elements || has(p.below[e.u] | p.above[e.u], e.v)) return "entry for a comparable pair";
        entry_for[min(e.u, e.v) * p.n + max(e.u, e.v)] = &e;
    }

    // Test 3: every unordered pair is covered.
    if (t.b == 0) return "";
    vector<int> fresh;                                        // elements related to nothing
    for (int x = 0; x < p.n; x++) {
        if ((p.below[x] | p.above[x]) == 0) fresh.push_back(x);
    }
    bool one_pair_only = assume_pairing && fresh.size() >= 3;
    if (one_pair_only) by_rule++;
    for (int x = 0; x < p.n; x++) {
        for (int y = x + 1; y < p.n; y++) {
            if (one_pair_only && !(x == fresh[0] && y == fresh[1])) continue;
            if (has(p.below[x] | p.above[x], y)) continue;   // already ordered
            if (const Entry* e = entry_for[x * p.n + y]) {
                string fault = check_entry(nodes, t, *e);
                if (!fault.empty()) return fault;
                listed++;
            } else {
                bool x_larger_fails = bound_exceeds(add(p, x, y), t.b - 1);
                if (!x_larger_fails && !bound_exceeds(add(p, y, x), t.b - 1))
                    return "pair " + to_string(x) + "," + to_string(y) + " is not covered";
                dead++;
            }
        }
    }
    return "";
}

// A command-line number: plain digits, below 1000.  Returns -1 for anything else.
static int number(const char* s) {
    char* rest;
    long value = strtol(s, &rest, 10);
    bool plain = *s >= '0' && *s <= '9' && *rest == '\0';
    return plain && value < 1000 ? int(value) : -1;
}

// A mask: 1 to 8 lower-case hexadecimal digits.  Returns false for anything else.
static bool read_mask(const string& text, Set& mask) {
    bool plain = !text.empty() && text.size() <= 8
                 && text.find_first_not_of("0123456789abcdef") == string::npos;
    if (plain) mask = Set(stoul(text, nullptr, 16));
    return plain;
}

// Read the nodes from the text [text, stop).  Returns the fault, or "" if there is none.
static string read_nodes(const char* text, const char* stop, vector<Node>& nodes) {
    for (const char* line = text; line < stop;) {
        const char* line_end = find(line, stop, '\n');
        const char* bar = find(line, line_end, '|');
        Node t;
        t.entries = bar;
        t.end = line_end;

        istringstream head(string(line, bar));
        string masks;
        if (!(head >> t.p.n >> t.p.i >> t.b >> masks) || t.p.n < 1 || t.p.n > MAX_ELEMENTS)
            return "unreadable node";

        istringstream list(masks);
        string one;
        while (getline(list, one, ',')) {
            Set mask;
            if (!read_mask(one, mask)) return "a mask is not plain hexadecimal";
            if (mask >> t.p.n) return "a mask names an element that does not exist";
            t.p.below.push_back(mask);
        }
        if (t.p.below.size() != size_t(t.p.n)) return "wrong number of masks";

        fill_above(t.p);
        nodes.push_back(std::move(t));
        line = line_end < stop ? line_end + 1 : stop;
    }
    return "";
}

int main(int argc, char** argv) {
    if (argc < 5) {
        puts("usage: check_refutation FILE n i b [threads [pairing]]");
        return 2;
    }
    int n = number(argv[2]), i = number(argv[3]), b = number(argv[4]);
    // Never zero threads: with none, no node would be checked.
    int threads = max(1, argc > 5 ? number(argv[5]) : 4);
    bool assume_pairing = argc > 6 && string(argv[6]) == "pairing";
    if (argc > 7 || (argc > 6 && !assume_pairing)) {
        puts("usage: check_refutation FILE n i b [threads [pairing]]");
        return 2;
    }

    struct stat st;
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0 || fstat(fd, &st) || st.st_size == 0) {
        puts("INVALID: cannot read the file");
        return 1;
    }
    void* mapped = mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (mapped == MAP_FAILED) {
        puts("INVALID: cannot map the file");
        return 1;
    }
    const char* text = static_cast<const char*>(mapped);

    vector<Node> nodes;
    string fault = read_nodes(text, text + st.st_size, nodes);
    if (!fault.empty()) {
        printf("INVALID: %s\n", fault.c_str());
        return 1;
    }
    if (nodes.empty() || nodes[0].p.n != n || nodes[0].p.i != i || nodes[0].b != b) {
        puts("INVALID: node 0 is not the claimed problem");
        return 1;
    }
    for (Set mask : nodes[0].p.below) {
        if (mask) {
            puts("INVALID: node 0 is not the empty order");
            return 1;
        }
    }

    // Check every node.  Each thread takes the next node not yet taken; a check only reads.
    atomic<long> next{0};
    atomic<uint64_t> dead{0}, listed{0}, by_rule{0};
    atomic<bool> bad{false};
    mutex print_lock;
    vector<thread> pool;
    for (int j = 0; j < threads; j++) {
        pool.emplace_back([&] {
            uint64_t my_dead = 0, my_listed = 0, my_by_rule = 0;
            for (;;) {
                long k = next++;
                if (bad || k >= long(nodes.size())) break;
                string why = check(nodes, k, assume_pairing, my_dead, my_listed, my_by_rule);
                if (!why.empty()) {
                    lock_guard<mutex> guard(print_lock);
                    bad = true;
                    printf("INVALID: node %ld: %s\n", k, why.c_str());
                }
            }
            dead += my_dead;
            listed += my_listed;
            by_rule += my_by_rule;
        });
    }
    for (thread& t : pool) t.join();
    if (bad) return 1;

    printf("%s: V_%d(%d) > %d   (%zu nodes; %llu pairs dead by the bound, %llu listed",
           assume_pairing ? "VALID IF THE WEAKER PAIRING RULE HOLDS" : "VALID", i, n, b,
           nodes.size(), (unsigned long long)dead.load(), (unsigned long long)listed.load());
    if (assume_pairing) printf("; the rule was used at %llu nodes", (unsigned long long)by_rule.load());
    puts(")");
    return 0;
}
