"""Finite checks for Ore degree and strongly equitable lists."""
from itertools import combinations, product, permutations
from fractions import Fraction
from collections import Counter, deque
from math import factorial, comb
from typing import NamedTuple

F = Fraction


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


class Rejection(NamedTuple):
    reason: str


class Validator:
    """Expose the first failed condition to controls, and fail fast on ordinary calls."""

    def __init__(self, probe):
        self.probe = probe

    def __call__(self, *args, **kwargs):
        result = self.probe(*args, **kwargs)
        if isinstance(result, Rejection):
            raise RuntimeError(result.reason)
        return result


def make_graph(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        check(0 <= i < n and 0 <= j < n and i != j, 'invalid edge')
        g[i].add(j)
        g[j].add(i)
    return g


def ore(g):
    return max((len(row) + len(g[j]) for row in g for j in row), default=0)


@Validator
def audit(g, k, lists, colors):
    if ore(g) >= 2*k:
        return Rejection('edge degree sum')
    if not (len(g) == len(lists) == len(colors)):
        return Rejection('order')
    for i, row in enumerate(lists):
        if len(set(row)) < k:
            return Rejection('list size')
        if colors[i] not in row:
            return Rejection('list membership')
        if not all(colors[j] != colors[i] for j in g[i]):
            return Rejection('adjacent colors')
    q, h = divmod(len(g)-1, k)
    counts = Counter(colors)
    if max(counts.values()) > q+1:
        return Rejection('load ceiling')
    if sum(x == q+1 for x in counts.values()) > h+1:
        return Rejection('full count')


def find_witness(g, k, lists):
    n = len(g)
    q, h = divmod(n-1, k)
    loads = Counter()
    colors = [None]*n
    def extend(left, full):
        if not left:
            return True
        best = None
        for x in left:
            blocked = {colors[y] for y in g[x]}
            opts = [a for a in lists[x] if a not in blocked and
                    (loads[a] < q or (loads[a] == q and full <= h))]
            key = (len(opts), -len(g[x]), x)
            if best is None or key < best:
                best, choices = key, opts
            if not opts:
                return False
        x = best[2]
        for a in sorted(choices, key=lambda c: (loads[c], c)):
            colors[x] = a
            loads[a] += 1
            if extend(left-{x}, full + (loads[a] == q+1)):
                return True
            loads[a] -= 1
            colors[x] = None
        return False
    return colors if extend(set(range(n)), 0) else None


def examples(ks):
    checked = 0
    for k in ks:
        for deficit in range(2, min(5, k-1)):
            size = k-deficit
            for t in range(1, k+1):
                n = 2*k+t
                for kind in range(3):
                    edges = list(combinations(range(size), 2))
                    edges.extend((0, z) for z in range(size, k+1))
                    if kind == 0:
                        edges.extend((x, k+x) for x in range(1, size))
                    elif kind == 1:
                        edges.extend(combinations(range(1, size+1), 2))
                    else:
                        edges.extend(combinations(range(k+1, k+1+size), 2))
                        edges.extend((x, k+1+x) for x in range(1, size))
                    g = make_graph(n, edges)
                    check(len(g[0]) == k and ore(g) <= 2*k-1, 'fixture degrees')
                    for h in range(7):
                        lists = [tuple(a for a in range(k+1) if
                                       a != (k if not h else (x*h+x*x+h) % (k+1)))
                                 for x in range(n)]
                        sol = find_witness(g, k, lists)
                        check(sol is not None, 'example search')
                        audit(g, k, lists, sol)
                        checked += 1
    return checked


# Baseline graph, rank and two-replacement checks, adapted for this proof.
need = check

# The graph enumeration, witness search and boundary family below follow
# the preliminary all-order Ore verifier. Each output is rechecked from scratch.
def degrees(n, graph):
    deg = [0]*n
    need(n >= 1 and len(set(graph)) == len(graph), "simple edges")
    for v, w in graph:
        need(0 <= v < w < n, "simple endpoints")
        deg[v] += 1
        deg[w] += 1
    return deg


def instance(k, rows, graph):
    n = len(rows)
    need(k >= 1, "positive k")
    deg = degrees(n, graph)
    need(all(deg[v]+deg[w] < 2*k for v, w in graph), "strict Ore hypothesis")
    need(all(len(set(row)) >= k for row in rows), "list width")
    return deg


def witness(k, rows, graph, assignment):
    instance(k, rows, graph)
    n = len(rows)
    need(len(assignment) == n, "complete assignment")
    need(all(c in row for row, c in zip(rows, assignment)), "membership")
    need(all(assignment[v] != assignment[w] for v, w in graph), "properness")
    q, rem = divmod(n-1, k)
    loads = Counter(assignment)
    need(max(loads.values()) <= q+1, "class cap")
    need(sum(v == q+1 for v in loads.values()) <= rem+1, "full class count")


def solve(k, rows, graph):
    """Find an explicit witness with exact load bookkeeping."""
    n = len(rows)
    deg = instance(k, rows, graph)
    order = sorted(range(n), key=lambda v: (-deg[v], v))
    adj = [[] for _ in range(n)]
    for a, b in graph:
        adj[a].append(b)
        adj[b].append(a)
    if n > 7:
        # Interleave the leaves of repeated components. On a dense complete
        # bipartite subgraph, try reusing a color of a nonadjacent twin.
        order.sort(key=lambda v: (-deg[v], v % (2*k-1), v))
    used = {c: 0 for row in rows for c in row}
    chosen = [None]*n
    q, rem = divmod(n-1, k)
    limit = rem+1

    def descend(i, full):
        if i == n:
            return True
        v = order[i]
        blocked = {chosen[w] for w in adj[v]}
        options = sorted(rows[v], key=used.get)
        if n > 7 and deg[v] >= 2:
            twins = {chosen[w] for w in order[:i] if adj[w] == adj[v]}
            options.sort(key=lambda c: c not in twins)
        for c in options:
            extra = int(used[c] == q)
            if c in blocked or used[c] > q or full+extra > limit:
                continue
            chosen[v] = c
            used[c] += 1
            if descend(i+1, full+extra):
                return True
            used[c] -= 1
            chosen[v] = None
        return False

    need(descend(0, 0), ("no witness", k, rows, graph))
    witness(k, rows, graph, chosen)
    return chosen


def maximal_graphs(n, k):
    """Keep every Ore-maximal graph in nonincreasing degree order.

    Every eligible instance extends to a maximal graph, and a simultaneous
    permutation of vertices and lists puts that graph into the given order.
    There can be repetitions up to permutation of equal-degree vertices.
    """
    pairs = tuple(combinations(range(n), 2))
    deg = [0]*n
    edges = []
    incident = [set() for _ in range(n)]

    def can_add(v, w):
        if deg[v]+deg[w]+2 >= 2*k:
            return False
        for endpoint in (v, w):
            for y in incident[endpoint]:
                if deg[endpoint]+deg[y]+1 >= 2*k:
                    return False
        return True

    def visit(start):
        sorted_deg = all(deg[i] >= deg[i+1] for i in range(n-1))
        maximal = sorted_deg and all(
            w in incident[v] or not can_add(v, w) for v, w in pairs[:start])
        for j in range(start, len(pairs)):
            v, w = pairs[j]
            if not can_add(v, w):
                continue
            maximal = False
            edges.append((v, w))
            deg[v] += 1
            deg[w] += 1
            incident[v].add(w)
            incident[w].add(v)
            yield from visit(j+1)
            incident[w].remove(v)
            incident[v].remove(w)
            deg[w] -= 1
            deg[v] -= 1
            edges.pop()
        if maximal:
            yield tuple(edges)

    yield from visit(0)


def graph_orbits(n, k):
    remaining = set(maximal_graphs(n, k))
    while remaining:
        graph = min(remaining)
        deg = degrees(n, graph)
        # Every removed edge set is explicitly an isomorphic copy.
        blocks = [[v for v in range(n) if deg[v] == d]
                  for d in sorted(set(deg), reverse=True)]
        for groups in product(*(permutations(b) for b in blocks)):
            pi = tuple(w for part in groups for w in part)
            copy = tuple(sorted((min(pi[v], pi[w]), max(pi[v], pi[w])) for v, w in graph))
            remaining.discard(copy)
        yield graph


def list_patterns(n, k, m):
    """Enumerate columns sorted by their membership vectors, allowing zeros."""
    options = tuple(combinations(range(m), k))
    rows = []

    def visit(columns):
        if len(rows) == n:
            yield tuple(rows)
            return
        for row in options:
            new = tuple(2*col+int(i in row) for i, col in enumerate(columns))
            if any(new[i] < new[i+1] for i in range(m-1)):
                continue
            rows.append(row)
            yield from visit(new)
            rows.pop()

    yield from visit((0,)*m)


def orbit_size(rows, m):
    columns = Counter(tuple(i in row for row in rows) for i in range(m))
    result = factorial(m)
    for size in columns.values():
        result //= factorial(size)
    return result


def graph_checks():
    graph_count = total = nonuniform = high = tight = 0
    for n in range(1, 8):
        ks = range(1, max(2, n)) if n < 7 else (2, 3)
        for k in ks:
            gs = tuple(graph_orbits(n, k))
            need(bool(gs), "maximal extensions exist")
            graph_count += len(gs)
            m = k+(2 if n <= 5 or (n == 6 and k <= 3) else 1)
            covered = 0
            for rows in list_patterns(n, k, m):
                covered += orbit_size(rows, m)
                mixed = len(set(rows)) > 1
                for graph in gs:
                    solve(k, rows, graph)
                    deg = degrees(n, graph)
                    total += 1
                    nonuniform += mixed
                    high += int(max(deg) >= k and mixed)
                    tight += int(any(deg[v]+deg[w] == 2*k-1 for v, w in graph))
            need(covered == len(tuple(combinations(range(m), k)))**n, "palette orbits")
    need(high > 0 and tight > 0 and nonuniform > 0, "strict boundary exercised")
    return graph_count, total, nonuniform, high, tight


def stress():
    # Disconnected unions include two stars, a complete bipartite graph, a
    # tight component with a high center, and isolated vertices.
    count = 0
    for k in range(2, 10):
        parts = ((1, 2*k-2), (1, 2*k-2), (k-1, k))
        graph = []
        base = 0
        for a, b in parts:
            graph.extend((base+i, base+a+j) for i in range(a) for j in range(b))
            base += a+b
        for extra in (0, 1, 3, 4):
            n = base+extra
            for pat in range(8):
                def row(v):
                    if pat == 0:
                        return tuple(range(k))
                    if pat == 1:
                        return tuple(range(v*k, (v+1)*k))
                    if pat == 2:
                        return tuple(range(k-1))+(k+v,)
                    shift = ((v*v+pat*v+v//(2*k-1)) % pat)
                    return tuple(range(shift, shift+k))

                rows = tuple(row(i) for i in range(n))
                solve(k, rows, tuple(graph))
                count += 1
    for n in range(1, 11):
        rows = tuple((i % 2,) for i in range(n))
        solve(1, rows, ())
        solve(n+1, (tuple(range(n+1)),)*n, tuple(combinations(range(n), 2)))
        count += 2
    return count



def law_atoms(m, M, D, g, wide, lose_first=False, lose_special=False):
    """Mass and guaranteed rank ceilings for each kind of trial in Lemma A."""
    a = g / 8
    b = a / (20*M)
    mu = F(2*M, D)
    l = int(m)
    lam = m-l
    adjusted = not wide and 2-mu < m <= 2+g/32
    if adjusted:
        sizes = {1: mu, 2: 1-2*mu-m+2, 3: m-2+mu}
        corr = 1
        specials = [(2, min(b, sizes[3])), (1, b)]
    else:
        sizes = {l: 1-lam, l+1: lam}
        corr = l if 1-lam >= mu else l+1
        specials = [(l, min(b, lam - (mu if corr == l+1 else 0)))]
        specials.extend((j, b) for j in range(1, l))
    atoms = []
    def regular(j):
        return [(i-1)*(D+1)+M for i in range(1, j+1)]
    def cut(j):
        return int((j-a)*D)
    if not lose_first:
        sizes[corr] -= mu
        end = 2*D+2 if corr == 2 else int((corr-g/2)*D)
        for v in range(1, M+1):
            atoms.append((mu/M, [v]+[end]*(corr-1)))
    if not lose_special:
        for slot, mass in specials:
            # The adjusted first double uses pairs even when triple mass remains.
            eligible = (2,) if adjusted and slot == 1 else sorted(sizes, reverse=True)
            for j in eligible:
                if j < slot+1 or mass == 0:
                    continue
                use = min(mass, sizes[j])
                if use:
                    ceiling = regular(j)
                    ceiling[slot-1:slot+1] = [cut(slot)]*2
                    atoms.append((use, ceiling))
                    sizes[j] -= use
                    mass -= use
            need(mass == 0, "special allocation")
    atoms.extend((prob, regular(j)) for j, prob in sizes.items() if prob)
    return atoms


@Validator
def prefix_test(m, M, D, g, wide, lose_first=False, lose_special=False):
    gamma = F(1, 40)
    eta = g/(2000*M*M)
    atoms = law_atoms(m, M, D, g, wide, lose_first, lose_special)
    if not all(p >= 0 for p, vec in atoms):
        return Rejection("atom sign")
    if sum(p for p, _ in atoms) != 1:
        return Rejection("atom mass")
    if sum(p*len(vec) for p, vec in atoms) != m:
        return Rejection("atom mean")
    # Aggregate ranks alone cannot detect a first double placed on a triple.
    if not wide and 2-F(2*M, D) < m <= 2+g/32 and not lose_special:
        cut = int((1-g/8)*D)
        first = [(p, vec) for p, vec in atoms if vec[:2] == [cut, cut]]
        if not all(len(vec) == 2 for p, vec in first):
            return Rejection("adjusted first double on nonpair")
        if sum(p for p, vec in first) != g/(160*M):
            return Rejection("adjusted first double mass")
    u = m*D/(1+eta)
    min_n = (u.numerator+u.denominator-1)//u.denominator
    if wide:
        min_n = max(min_n, int((2+gamma)*D))
    ranks = Counter()
    for p, vec in atoms:
        if max(vec) > min_n:
            return Rejection("rank existence")
        for rank in vec:
            ranks[rank] += p
    # On a constant prefix-count interval the upper bound on demand
    # is increasing, so use the very last prefix in each such interval.
    total = F(0)
    for rank in sorted(ranks):
        R = rank-1
        demand = min(m, (1+eta)*R/D)
        if wide:
            demand = min(demand, m-F(max(0, min_n-R), 2*D))
        if total < demand:
            return Rejection("prefix domination")
        total += ranks[rank]
    if total != m:
        return Rejection("final prefix mass")
    return len(ranks)


def prefixes():
    count = 0
    for M, g, D in product((5, 8, 12), (F(1, 5), F(1, 100)), (10**11, 10**16)):
        mu = F(2*M, D)
        b = g/(160*M)
        fractions = (0, mu/2, mu, b/2, b, b+mu, g/32, g/32+mu,
                     F(1, 3), F(7, 8), 1-mu, 1-mu/2)
        for l, fraction, wide in product(range(1, M-1), fractions, (False, True)):
            m = F(l)+fraction
            if m > 1:
                count += prefix_test(m, M, D, g, wide)
    return count


@Validator
def check_bridge(parts, requests, bridges, displacements, adj):
    final = []
    for row, x, y, z in zip(parts, requests, bridges, displacements):
        first, second = row
        if not (y in first and z in second):
            return Rejection("distinguished slots")
        final.extend(((first-{y}) | {x}, (second-{z}) | {y}))
    final.append(set(displacements))
    old = list(requests)+[v for row in parts for block in row for v in block]
    if Counter(old) != Counter(v for block in final for v in block):
        return Rejection("bridge coverage")
    for block in final:
        if not all(not (adj[v] & block) for v in block):
            return Rejection("bridge conflict")


def bridge_checks():
    count = 0
    for size in range(2, 7):
        for length in range(2, 7):
            n = length*(1+2*size)
            req = list(range(length))
            parts = []
            for x in req:
                base = length+2*x*size
                parts.append((set(range(base, base+size)),
                              set(range(base+size, base+2*size))))
            for slot in range(size):
                first = [min(one)+slot for one, two in parts]
                second = [min(two)+slot for one, two in parts]
                adj = [set(range(n))-{v} for v in range(n)]
                for x, y, z, (one, two) in zip(req, first, second, parts):
                    for group in (one, two, (one-{y}) | {x}, (two-{z}) | {y}, set(second)):
                        for v in group:
                            adj[v].difference_update(group)
                check_bridge(parts, req, first, second, adj)
                count += 1
    return count




def powers(s):
    a = sorted(s)
    for size in range(len(a)+1):
        yield from combinations(a, size)


def load_ok(k, loads):
    n = sum(loads)
    if n:
        q, t0 = divmod(n-1, k)
        check(max(loads) <= q+1, "load ceiling")
        check(sum(x == q+1 for x in loads) <= t0+1, "full count")


def quota_tests():
    count = 0
    # Symmetry among full classes and among their complements suffices
    # for testing an arbitrary overlap with a new rainbow block.
    for k in range(1, 36):
        for t in range(1, k+1):
            for full in range(t+1):
                for p in range(1, k+1):
                    excluded = min(full, k-p)
                    overlap = min(full-excluded, p)
                    if t+p <= k:
                        check(overlap == 0 and full+p <= t+p, "old cap")
                    else:
                        check(overlap <= t+p-k, "new cap")
                    count += 1
    for k in (2, 3, 4):
        for loads in product(range(4), repeat=k+1):
            n = sum(loads)
            q, t0 = divmod(n-1, k)
            hot = {i for i, x in enumerate(loads) if x == q+1}
            if n and (max(loads) > q+1 or len(hot) > t0+1):
                continue
            for p in range(1, k+1):
                block = sorted(hot)[:k-p] if n else []
                for choices in combinations(sorted(set(range(k+1))-set(block)), p):
                    load_ok(k, [x+(i in choices) for i, x in enumerate(loads)])
                    count += 1
    return count


@Validator
def profile(g, k, C):
    if ore(g) > 2*k-1:
        return Rejection("edge degree sum")
    if not all(C-{x} <= g[x] for x in C):
        return Rejection("clique edges")
    s = k-len(C)
    if not (s >= 0 and len(C) >= 2):
        return Rejection("clique size")
    ports = [x for x in C if len(g[x]) >= k]
    if len(ports) > 1:
        return Rejection("port multiplicity")
    for x in C:
        if len(g[x]-C) > (2*s+1 if x in ports else s):
            return Rejection("cut degree")
    return len(ports)


def max_pairs(g, S, cache=None):
    if cache is not None:
        mask = frozenset(S)
        if mask not in cache:
            cache[mask] = best_pairs(g, S, cache)
        return cache[mask]
    return best_pairs(g, S, None)


def best_pairs(g, S, cache):
    if not S:
        return ()
    x = min(S)
    best = ()
    for y in sorted(S-{x}-g[x]):
        alt = ((x, y),)+max_pairs(g, S-{x, y}, cache)
        if len(alt) > len(best):
            best = alt
            if len(best)*2 >= len(S)-1:
                return best
    rest = max_pairs(g, S-{x}, cache)
    return rest if len(rest) > len(best) else best


def extract(g, k, minimum):
    R = set(range(len(g)))
    cores = []
    while len(R) >= minimum:
        found = None
        for b in range(min(k, len(R)), minimum-1, -1):
            for tup in combinations(sorted(R), b):
                C = set(tup)
                if all(C-{x} <= g[x] for x in C):
                    found = C
                    break
            if found:
                break
        if not found:
            break
        profile(g, k, found)
        cores.append(found)
        R -= found
    check(not any(all(set(t)-{x} <= g[x] for x in t)
                  for t in combinations(R, minimum)), "residual clique")
    check(sum(map(len, cores))+len(R) == len(g), "disjoint extraction")
    return cores, R


def clique_tests():
    count = ports = match = overlap = extraction = 0
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
            g = make_graph(n, edges)
            k = max(2, ore(g)//2+1)
            S = set(range(n))
            cliques = []
            for size in range(2, k+1):
                for t in combinations(range(n), size):
                    C = set(t)
                    if all(C-{x} <= g[x] for x in t):
                        ports += profile(g, k, C)
                        count += 1
                        if not any(C <= g[x] for x in S-C):
                            cliques.append(C)
            for C, E in combinations(cliques, 2):
                if len(C & E) >= 2:
                    check(len(C | E) <= k, "clique union")
                    overlap += 1
            if n <= 2*k:
                b = max_pairs(g, S)
                check(len(b) >= n-k, "complement pairs")
                check(len(set(x for pair in b for x in pair)) == 2*len(b), "disjoint pairs")
                match += 1
            if n <= 5 or mask % 29 == 0:
                extract(g, k, max(2, k-2))
                extraction += 1
    for k in range(5, 21):
        g = make_graph(k, [e for e in combinations(range(k), 2)
                           if e not in ((0, 1), (2, 3))])
        C = set(range(k))-{0, 2}
        D = set(range(k))-{1, 2}
        check(len(C & D) == k-3, "large overlap")
        profile(g, k, C)
        profile(g, k, D)
        check(len(extract(g, k, k-2)[0]) == 1, "overlap extraction")
        extraction += 1
    check(ports and overlap, "structural coverage")
    return count, ports, match, overlap, extraction


def map_pair(left, right, palette):
    check(len(palette) <= len(right), "output space")
    image = dict(zip(sorted(palette-right), sorted(right-palette)))
    result = {}
    for c in left:
        if c not in palette:
            result[c] = None
        elif c in right:
            result[c] = c
        else:
            result[c] = image[c]
    return result


@Validator
def check_map(left, right, palette, result):
    if set(result) != left:
        return Rejection("primary domain")
    used = set()
    for c, d in result.items():
        if (d is not None) != (c in palette):
            return Rejection("second position")
        if d is not None:
            if d not in right:
                return Rejection("second list")
            if d in used:
                return Rejection("output injection")
            if not (d == c or d not in palette):
                return Rejection("singleton expenditure")
            used.add(d)


def pair_tests():
    classes = [0]*3
    cases = 0
    for k in range(2, 8):
        P = set(range(k))
        rows = list(map(set, combinations(range(k+3), k)))
        for X, Y in product(rows, repeat=2):
            mapping = map_pair(X, Y, P)
            check_map(X, Y, P, mapping)
            for c, d in mapping.items():
                classes[0 if d is None else (1 if c == d else 2)] += 1
            cases += 1
    # Overfull groups with h-s extra positions. Each nonport misses u
    # members of H even if its full external allowance is used.
    for k in range(5, 72):
        for s in range(1, k//3+1):
            for u in range(1, min(s, k-s-1)+1):
                H = set(range(s+u))
                taken = set()
                for i in range(u):
                    contacts = {(i+j) % len(H) for j in range(s)}
                    choices = H-contacts-taken
                    check(choices, "oriented pair choice")
                    taken.add(min(choices))
                cases += 1
    check(min(classes) > 0, "three output cases")
    return cases, tuple(classes)


def marked_groups(rows, width, threshold):
    m = len(rows)
    incidence = {}
    for i, row in enumerate(rows):
        for c in row:
            incidence.setdefault(c, set()).add(i)
    popular = sorted(c for c in incidence if len(incidence[c]) >= threshold)[:width]
    r = width-len(popular)
    groups = [{i: c for i in incidence[c]} for c in popular]
    marks = {}
    for i, row in enumerate(rows):
        for c in sorted(set(row)-set(popular))[:r]:
            marks.setdefault(c, set()).add(i)
    for _ in range(r):
        reps = {}
        volume = 0
        while len(reps)*8 < m:
            c = next((c for c, S in marks.items() if 2*len(S-reps.keys()) >= len(S)), None)
            check(c is not None, "rare group choice")
            S = marks.pop(c)
            volume += len(S)
            reps.update((i, c) for i in S)
        check(volume*8 <= 3*m, "rare group volume")
        groups.append(reps)
    check(len(groups) == width, "group count")
    names = set()
    for group in groups:
        used = set(group.values())
        check(names.isdisjoint(used), "disjoint name groups")
        check(len(group) >= threshold, "support lower bound")
        check(all(c in rows[v] for v, c in group.items()), "group incidence")
        names.update(used)
    return r


def group_tests():
    count = rare = 0
    for n in (32, 47, 64, 95):
        for k in (4, 8, 16, 24, 32):
            for r in range(0, k+1):
                for q in (1, max(1, (n-1)//16)):
                    rows = [tuple(range(k-r))+tuple(k+i//q*r+j for j in range(r))
                            for i in range(n)]
                    found = marked_groups(rows, k, F(n, 16))
                    check(found == r, "amount of list divergence")
                    count += 1
                    rare += found
    return count, rare


@Validator
def check_quadratic_constants(alpha, zeta):
    if 144*alpha**2/zeta**4 > F(1, 2**12):
        return Rejection("column tail ratio")
    if 16*(alpha/zeta)**4 > F(1, 2**44):
        return Rejection("column initial term")
    if 16*(alpha/zeta)**4/(2**12-1) >= F(1, 2**40):
        return Rejection("column geometric sum")


def constants():
    delta = F(1, 2**320)
    beta = F(1, 2**60)
    zeta = F(1, 2**62)
    alpha = F(1, 2**200)
    a0 = F(1, 2**24)
    sig = F(1, 2**30)
    L = 2**38
    check((1+sig)*(1-sig/2) >= 1, "local lemma inflation")
    check(5*F(1, 2**40) < sig/2, "incident charge sum")
    for a, z in ((a0, F(1, 16)), (alpha, zeta), (alpha, F(1, (2**16)*100))):
        check_quadratic_constants(a, z)
    check((1-a0)*(1+sig) <= 1-a0/2, "row contraction")
    check(2**25*a0/2 >= 1, "row binomial bound")
    check((L-2)//(2**25) >= 2**12, "row powers")
    check(9*L*(1+sig)**2 < 2**44, "row prefactor")
    check(F(1, 2**(4096-44)-1) < F(1, 2**40), "row geometric sum")
    check(64*F(1, 2**8)+4*F(1, 2**20) < F(1, 2), "test load")
    check(F(1, 2) < F(3, 4)**2, "scale ratio")
    check(F(2*3*2, 32) < F(1, 2), "factorial tail base")
    check(L+64 < 2**39, "proposal sum")
    check(4*8*delta*(2**39) < F(1, 2**40), "entry conflict charge")
    check(2**39*4*delta < F(1, 2**8), "preliminary load")
    check(2*delta/beta+16*beta < F(1, 2**50), "output weights")
    check(beta/2-2*delta >= zeta, "retained positions")
    check(16*delta/zeta < F(1, 2**40), "cross conflict charge")
    check(4*delta/alpha < F(1, 2**40), "row incidence weight")
    check(16*delta/(alpha*zeta) < F(1, 2**8), "row mean")
    check(4*delta+alpha/8 <= alpha/2, "row margin")
    xi = delta/16
    check(3*xi/(1-delta/2) < delta, "dense attachments")
    check(1+xi < 2*(1-delta/2), "attachment uniqueness")
    gamma = F(1, 2**16)
    check(48*gamma < F(1, 2**8), "dense row mean")
    check(gamma/2-gamma/20 > gamma/4, "retained common positions")
    check(5*gamma/100 < gamma/3, "retained variable positions")
    steps = 0
    for j in range(40, 221):
        check(2**(j//2) >= j+2, "dyadic tail length")
        check(j+1 <= 2**(j//2)-1, "dyadic scale exponent")
        steps += 1
    for Q in range(3, 50):
        for t in range(1, 41):
            k = 40
            n = Q*k+t
            for r in range(0, k//3+1):
                extra = t > k-r
                h = t-r if extra else t
                check(0 <= h <= k-r, "palette remainder")
                check(n-r*(Q+extra) == Q*(k-r)+h, "partition equation")
                check(h+r*extra == t, "large loads")
                steps += 1
    for k in (17, 43, 101):
        for q, t in product(range(1, 10), range(1, k+1)):
            n = q*k+t
            for eps in (F(1, 200), F(1, 20), F(1, 8)):
                m = (1-eps)*n/k
                if m >= q:
                    check(1-q/m == F(t, n)-F(q*k, n)*eps/(1-eps),
                          "full probability saving")
                check(F(2*n, max(1, q//2)) <= 9*k, "tail saturated count")
                steps += 1
    return steps


def network(rows, H):
    names = sorted(set().union(*rows))
    n = len(rows)
    index = {c: i+n for i, c in enumerate(names)}
    s = n+len(names)
    t = s+1
    adj = [dict() for i in range(t+1)]
    def edge(v, w, cap):
        adj[v][w] = cap
        adj[w][v] = 0
    for v, row in enumerate(rows):
        edge(s, v, H)
        for c in row:
            edge(v, index[c], 1)
    for c in names:
        edge(index[c], t, H)
    total = 0
    while True:
        queue = deque([s])
        path = {s: None}
        while queue and t not in path:
            x = queue.popleft()
            for y, cap in adj[x].items():
                if cap and y not in path:
                    path[y] = x
                    queue.append(y)
        if t not in path:
            break
        w = t
        while w != s:
            v = path[w]
            adj[v][w] -= 1
            adj[w][v] += 1
            w = v
        total += 1
    board = [{c for c in row if adj[index[c]][v]} for v, row in enumerate(rows)]
    return total, board


@Validator
def matching(rows):
    owner = {}
    def use(i, seen):
        for c in sorted(rows[i]):
            if c in seen:
                continue
            seen.add(c)
            if c not in owner or use(owner[c], seen):
                owner[c] = i
                return True
        return False
    for i in range(len(rows)):
        if not use(i, set()):
            return Rejection("Hall obstruction")
    result = [None]*len(rows)
    for c, v in owner.items():
        result[v] = c
    if not (len(set(result)) == len(rows) and
            all(x in row for row, x in zip(rows, result))):
        return Rejection("matching legality")
    return result


@Validator
def factor(rows, H):
    value, board = network(rows, H)
    if value != len(rows)*H:
        return Rejection("flow demand")
    cols = sorted(set().union(*board))
    counts = Counter(c for row in board for c in row)
    if not all(len(row) == H for row in board):
        return Rejection("left regular")
    deficits = [c for c in cols for _ in range(H-counts[c])]
    if len(deficits) != H*(len(cols)-len(rows)):
        return Rejection("column padding")
    expanded = [Counter(x) for x in board]+[Counter(deficits[j:j+H])
                                            for j in range(0, len(deficits), H)]
    visits = Counter()
    for _ in range(H):
        perm = matching(expanded)
        for v, c in enumerate(perm):
            expanded[v][c] -= 1
            if expanded[v][c] == 0:
                del expanded[v][c]
            if v < len(rows):
                visits[v, c] += 1
    if not (max(visits.values()) == 1 and len(visits) == len(rows)*H):
        return Rejection("spread flow")
    if not all(not row for row in expanded):
        return Rejection("exhausted factors")


def flow_checks():
    count = feasible = 0
    for n, m in ((2, 3), (3, 3), (3, 4)):
        names = tuple(range(m))
        subsets = tuple(map(set, powers(names)))
        for rows in product(subsets, repeat=n):
            # Minimize the cut over column choices by paying independently
            # for each column either its incoming incidences or H.
            cuts = [Counter(c for i in Y for c in rows[i]) for Y in powers(range(n))]
            y_sizes = list(map(len, powers(range(n))))
            for H in range(1, m+1):
                best = min((n-size)*H+sum(min(H, d) for d in col.values())
                           for size, col in zip(y_sizes, cuts))
                value, _ = network(rows, H)
                check(best == value, "cut equality")
                if value == n*H:
                    factor(rows, H)
                    feasible += 1
                count += 1
    for k in range(4, 15):
        for h in range(1, k+1):
            rows = [set(range(k)) for _ in range(h)]
            for _ in range(k-h):
                rows.extend((set(range(k)), set(range(k, 2*k))))
            factor(rows, h)
            feasible += 1
    return count, feasible


@Validator
def hall_margin(groups, p, jmax):
    for j in range(jmax+1):
        for deleted in combinations(range(p), j):
            if sum(S <= set(deleted) for S in groups) > j:
                return Rejection("lost groups")


def menu_checks():
    tests = 0
    for p in range(3, 10):
        for k in range(p, p+3):
            for shift in range(1, p):
                S = [{i % p, (i+shift) % p, (i+shift+1) % p}
                     for i in range(k)]
                if min(map(len, S)) < 3:
                    continue
                hall_margin(S, p, 2)
                # Add options to ensure row minimum at least p-2 after bans.
                rows = [set(range(k-2)) | {c for c in range(k) if v in S[c]}
                        for v in range(p)]
                for forbidden in combinations(range(k), k-p):
                    matching([row-set(forbidden) for row in rows])
                    tests += 1
    return tests


@Validator
def check_output_plan(items, selected, forbidden_at, remainder):
    primary = set(selected)
    if len(primary) != len(selected):
        return Rejection("primary clique")
    occupied = set()
    for j, e in enumerate(selected):
        a = items[j].get(e)
        if a is None:
            continue
        if not (a not in primary and a not in occupied):
            return Rejection("output collision")
        if not all(remainder[v] != a for v in forbidden_at[j]):
            return Rejection("output edge")
        occupied.add(a)


def transition_checks():
    count = 0
    for k in range(3, 10):
        # A complement made of two cliques with a perfect matching of
        # cross edges. Keep the endpoints of one cross edge for connectivity.
        n = 2*k
        S = set(range(n))
        edges = {(i, j) for i in range(k) for j in range(k, n) if j-k != i}
        g = make_graph(n, edges)
        check(ore(g) <= 2*k-1, "transition degree")
        cache = {}
        for size in (0, 2, 4):
            for erase in combinations(sorted(S-{0, k}), size):
                keep = S-set(erase)
                if len(keep) < 4:
                    continue
                parts = max_pairs(g, keep, cache)
                check(2*len(parts) == len(keep), "protected matching")
                for i in (0, k):
                    allowed = keep-g[i]-{i}
                    if len(allowed) < 3:
                        continue
                    check(any(y not in g[x] and
                              2*len(max_pairs(g, keep-{x, y}, cache)) == len(keep)-2
                              for x, y in combinations(sorted(allowed), 2)),
                          "prescribed pair")
                    count += 1
    return count


def stress_cores():
    count = oversized = port = sharp = mixed = 0
    for k in range(5, 13):
        for s in range(2, min(k-1, 6)):
            m = k-s
            for off in (1, k//2, k):
                # Two cliques with independent cut edges, plus a separate
                # equality star. A cyclic order of the two matching choices
                # realizes all required quotas through Lemma 2.
                n = 2*m+2*k-1+off
                origin = 2*m
                edges = list(combinations(range(m), 2))
                edges += list(combinations(range(m, 2*m), 2))
                edges += [(j, m+j) for j in range(m)]
                edges += [(origin, origin+j) for j in range(1, 2*k-1)]
                g = make_graph(n, edges)
                check(ore(g) == 2*k-1 and len(g[origin]) == 2*k-2, "sharp star")
                for a in range(4):
                    rows = [tuple(c for c in range(k+1)
                                  if c != (k if a == 0 else (a*i+a) % (k+1)))
                            for i in range(n)]
                    # On the star and the isolated vertices obtain an SEL
                    # witness, then extend by two bipartite matchings.
                    sub = make_graph(n-origin, [(0, i) for i in range(1, 2*k-1)])
                    colors = [None]*origin+find_witness(sub, k, rows[origin:])
                    for b in (0, m):
                        loads = Counter(x for x in colors if x is not None)
                        q = (sum(loads.values())-1)//k
                        hot = sorted(x for x in loads if loads[x] == q+1)
                        bans = set(hot[:s])
                        board = [set(rows[x])-bans-{colors[y] for y in g[x]}
                                 for x in range(b, b+m)]
                        colors[b:b+m] = matching(board)
                        load_ok(k, list(Counter(x for x in colors if x is not None).values()))
                    audit(g, k, rows, colors)
                    mixed += len(set(rows)) > 1
                    count += 1
                    sharp += 1
            # K_(k+1) minus a matching and a short path when the order is
            # odd. Nonuniform lists alternate a shared and a private name.
            n = k+1
            missing = {(i, i+1) for i in range(0, n-1, 2)}
            if n % 2:
                missing.add((n-2, n-1))
            g = make_graph(n, set(combinations(range(n), 2))-missing)
            for offset in range(k):
                rows = [tuple(c for c in range(k+1) if c != (i+offset) % (k+1))
                        for i in range(n)]
                x, y = 0, 1
                e = min(set(rows[x]) & set(rows[y]))
                colors = [e, e]+matching([set(row)-{e} for row in rows[2:]])
                audit(g, k, rows, colors)
                oversized += 1
            # Large common subclique joined to independent added vertices,
            # with one missing cross incidence at every nonport.
            if m >= 3:
                C = set(range(m))
                H = set(range(m, k+1))
                edges = list(combinations(C, 2))
                edges += [(x, y) for x in C for y in H
                          if x == 0 or y != m+(x % (s+1))]
                g = make_graph(k+1, edges)
                check(profile(g, k, C) == 1 and ore(g) == 2*k-1, "port equality")
                x, y = m+1, 1
                check(y not in g[x], "oriented nonedge")
                for mode in range(3):
                    P = set(range(k))
                    rows = [tuple(range(k)) for _ in g]
                    if mode == 1:
                        rows[y] = tuple(range(1, k+1))
                    elif mode == 2:
                        rows[x] = tuple(range(1, k+1))
                    e = 0 if mode != 2 else k
                    out = map_pair(set(rows[x]), set(rows[y]), P)[e]
                    colors = [None]*len(g)
                    colors[x] = e
                    colors[y] = out
                    free = [i for i, c in enumerate(colors) if c is None]
                    fill = matching([set(rows[i])-{e, out} for i in free])
                    for i, c in zip(free, fill):
                        colors[i] = c
                    audit(g, k, rows, colors)
                    port += 1
    return count, oversized, port, sharp, mixed


def probability_tests():
    tests = 0
    for M in range(9, 22):
        theta = F(1, 200*M)
        tau = F(1, 400*M)
        check(M*theta < F(1, 10) and M*tau < F(1, 10), "board slack")
        for r in range(1, 16):
            k = 10**8
            for l in range(2, M-2):
                for N in (l*k, l*k-r, l*k+k//2):
                    p = (1+tau/3)*l/N
                    check((1-tau)*N*p < l, "outside sample ceiling")
                    check((N-50)*(r*p-comb(r, 2)*p*p) > (1+tau/4)*l*r,
                          "outside covering slack")
                    tests += 1
    for k, n in ((10, 17), (20, 35), (100, 220)):
        for r in range(1, k//2+1):
            alpha = F(2*r, k)
            b = F(1, 500)
            sig = alpha*b/8
            e = F(1, 10)
            nu, eps = e*sig/4, e*sig/1000
            phi = (e*sig-nu*(1-e)+eps)/(1-nu)
            wp = (1+sig)/(1+b*F(r, k))
            wo = wp*(1+b)
            check(wp < 1 and wo <= 1+b, "popularity weights")
            check((k-r)*wp+r*wo == k*(1+sig), "mean rate")
            check(phi > 100*eps and 1-e*(1+sig)-(1-e-phi)*(1-nu) == eps,
                  "final height")
            check(n*eps < 3*k*eps, "tail regime")
            tests += 1
    for K in range(2, 45):
        for i in range(1, K):
            a = F(i, K)
            b = F(K-i, K)
            check(1-a-b <= (1-a)*(1-b), "pair probability")
            tests += 1
    return tests


@Validator
def clock_bound(D, x, y):
    # x is a sender's degree, y is an upper bound for neighbor degrees.
    if x*(D+y) + (x-D)**2 > D*(D+x):
        return Rejection("clock deficit")


@Validator
def independent_rule(adj, order, length, weakened=False):
    marked = set(order[:length])
    kept = set()
    minima = set()
    seen = set()
    for v in order[:length]:
        earlier = adj[v] & seen
        if not earlier:
            minima.add(v)
        if weakened or all(adj[w] & minima for w in earlier):
            kept.add(v)
        seen.add(v)
    if not kept <= marked:
        return Rejection("unmarked selection")
    if not all(not (adj[v] & kept) for v in kept):
        return Rejection("sample independence")
    return len(kept-minima)


def clocks():
    inequalities = 0
    for D in range(1, 51):
        for x in range(2*D+1):
            for y in range(2*D-x+1):
                clock_bound(D, x, y)
                inequalities += 1
    # Any priority ordering is equivalent to a labelling of the graph.
    # Shared clocks only tie nonneighbors and thus can be linearized.
    trials = extra = 0
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = [set() for _ in range(n)]
            for i, (v, w) in enumerate(edges):
                if mask & (1 << i):
                    adj[v].add(w)
                    adj[w].add(v)
            for length in range(n+1):
                extra += independent_rule(adj, tuple(range(n)), length)
                trials += 1
    check(extra > 0, "second-round inclusion exercised")
    return inequalities, trials, extra


def hole_fill(k, nbrs, color, lists):
    """Fill one hole, tracking every color load, including displaced colors."""
    before = Counter(c for c in color if c is not None)
    a = list(color)
    h = a.index(None)
    used = Counter(a[z] for z in nbrs[h])
    direct = [c for c in lists[h] if c not in used]
    if direct:
        a[h] = direct[0]
    else:
        c = next(c for c in lists[h] if used[c] == 1)
        u = next(z for z in nbrs[h] if a[z] == c)
        check(len(nbrs[u]) < k, "low neighbor")
        a[h], a[u] = c, None
        taken = {a[z] for z in nbrs[u]}
        a[u] = next(c for c in lists[u] if c not in taken)
    check(all(c in lists[i] for i, c in enumerate(a)), "fill membership")
    check(all(a[i] != a[z] for i in range(len(a)) for z in nbrs[i]), "fill properness")
    after = Counter(a)
    check(not (before-after) and sum((after-before).values()) == 1, "fill change")
    return int(not direct)


def small_holes():
    total = two = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask & (1 << j)]
            nbrs = [set() for _ in range(n)]
            for v, w in edges:
                nbrs[v].add(w)
                nbrs[w].add(v)
            k = max((len(nbrs[v])+len(nbrs[w]) for v, w in edges), default=0)//2+1
            if k > 3:
                continue
            lists = [tuple(range(k))]*n
            for tag in product(range(k), repeat=n-1):
                color = (None,)+tag
                if any(color[v] == color[w] for v, w in edges):
                    continue
                two += hole_fill(k, nbrs, color, lists)
                total += 1
    check(two > 0, "real displacements")
    return total, two


@Validator
def quota(n, k, P, outside):
    q, rem = divmod(n-1, k)
    if n-outside > q*P+min(P, rem+1):
        return Rejection("popular capacity")


def pressure():
    count = 0
    for k in range(2, 30):
        for n in range(2*k+1, 6*k+1):
            for P in range(1, k+3):
                selected = (max(0, k-P)*n+k-1)//k
                quota(n, k, P, selected)
                count += 1
    # Here exp(-4z) >= (1-z/2)^8 by 1-t <= exp(-t).
    # For r <= 1/512 the latter endpoint estimate already suffices.
    for r in (F(1, 512), F(1, 1000), F(1, 10**6)):
        for i in range(501):
            x = r+(1-r)*F(i, 500)
            check(x*(1-(x-r)/2)**8 >= r, "outside pressure")
            count += 1
    return count


def survival():
    total = 0
    for P in range(4, 62):
        s1 = s2 = F(1)
        for j in range(P, 1, -1):
            s1 *= F(j-1, j)
            s2 *= F(j-2, j)
            check(s1 == F(j-1, P), "single survival")
            check(s2 == F((j-1)*(j-2), P*(P-1)), "paired survival")
            for h in {0, 1, j//2, j-1, j}:
                expected = F(h, j)*F(h-1, j-1) + (1-F(h, j))*F(h, j-1)
                check(expected == F(h, j), "quota martingale")
                total += 1
    # Arbitrary dependent two-end selection with the indicated marginals.
    for a, b in product(range(8), repeat=2):
        for overlap in range(max(0, a+b-10), min(a, b)+1):
            both_live = F(10-a-b+overlap, 10)
            check(both_live >= 1-F(a+b, 10), "pair union bound")
            total += 1
    return total


@Validator
def margins(p, a, late, weaken=False):
    gamma, u, v, w = a/100, a*p/20, a*p/100, p/8
    B = int(1000/(v*w))+1
    if weaken:
        B = 1
    sig = min(w/B, v*w, u, gamma*u)/10**6
    delta = min(sig*u, gamma**2*p, gamma*u)/10**6
    m0 = late*a/(30*B)
    lam = min(a*delta, sig*m0, m0)/10**5
    tau = min(lam/100, m0/10, gamma*p/1000)/10
    if F(8, B) >= v*w/12:
        return Rejection("helper interference")
    if 100*a*delta/gamma + 5*a*delta >= gamma*u:
        return Rejection("exceptional rows")
    if 10*a*delta/sig + 5*a*delta >= u:
        return Rejection("ordinary rows")
    if 24*lam/sig + 6*lam + 12*lam >= m0/2:
        return Rejection("later donations")
    if not (40*a*sig/w < v/4 and 96*sig/w < v/4):
        return Rejection("helper count")
    if 6*sig >= w/(6*B):
        return Rejection("first choices")
    if late*(a/(7*B)-tau) <= m0:
        return Rejection("listed donors")
    if (1-9*tau)*(1-lam) <= 1-2*lam:
        return Rejection("late margin")
    if (1-9*tau)*(1-delta) <= 1-2*delta:
        return Rejection("first margin")
    if (1-tau)*(1+tau/4) >= 1-tau/2:
        return Rejection("outside margin")
    for r in (F(0), gamma/8):
        left = (1-r)*a*delta-r*a*tau/4
        end = left+(1-r)*(1-a)*lam-r*(1-a)*tau/4
        if not a*delta/2 < end < 2*a*delta:
            return Rejection("positive height")
        if 2*a*(delta+tau/4)+(1-a)*(lam+tau/4)/end >= 4:
            return Rejection("survival integral")
    return 14


@Validator
def transfer(source, helper, destination, x, z, graph, lists):
    before = [set(source), set(helper), set(destination)]
    if not (x in source and z in helper):
        return Rejection("original holder")
    after = [source-{x}, (helper-{z}) | {x}, destination | {z}]
    if set.union(*after) != set.union(*before):
        return Rejection("vertex conservation")
    if [len(a)-len(b) for a, b in zip(after, before)] != [-1, 0, 1]:
        return Rejection("unit transfer")
    for name, part in enumerate(after):
        if not all(name in lists[v] for v in part):
            return Rejection("transfer list")
        if not all(not (i in part and j in part) for i, j in graph):
            return Rejection("transfer edge")
    return after


def transfer_checks():
    a, h, d = {0, 1, 2}, {3, 4}, {5}
    lists = ((0, 1), (0, 1), (0, 1), (1, 2), (1, 2), (0, 2))
    pairs = [(i, j) for i, j in combinations(range(6), 2)
             if not any(i in part and j in part for part in (a, h, d))]
    count = 0
    for mask in range(1 << len(pairs)):
        graph = {e for i, e in enumerate(pairs) if mask & (1 << i)}
        for x, z in product(a, h):
            if any((x, v) in graph for v in h) or (z, 5) in graph:
                continue
            transfer(a, h, d, x, z, graph, lists)
            count += 1
    for p, scale, late_scale in product((F(1, 12), F(1, 10000), F(1, 10**20)),
                                         (101, 200, 10**5), (1, 7, 10**50)):
        count += margins(p, p/scale, p/late_scale)
    return count



@Validator
def class_weight(total, limit):
    if total > limit:
        return Rejection("class weight")


def conditioned_assignments():
    # A rational lower bound exp(-4z) >= (1-z/16)^64, 0 <= z <= 1.
    trials = 0
    for k in (512, 1000, 4096, 1000003):
        for deficit in sorted({1, 2, k//201}):
            r = F(deficit, k)
            for i in range(513):
                x = r+(1-r)*F(i, 512)
                check(min(x, 100*r)*(1-(x-r)/16)**64 >= r,
                      "truncated outside coverage")
                trials += 1
    # Second moment with adaptive correlations, bounded conditional means.
    for q, steps in product((2, 3, 5), (2, 3, 4, 5, 6)):
        for v, w in product(range(1, 6), repeat=2):
            dist = {0: F(1)}
            D = F(max(v, w)*q, 6)
            for _ in range(steps):
                successor = Counter()
                for a, prob in dist.items():
                    hit = F(v if a == 0 else w, 6)
                    successor[a+q] += prob*hit
                    successor[a] += prob*(1-hit)
                dist = successor
            total = sum(a*x for a, x in dist.items())
            second = sum(a*a*x for a, x in dist.items())
            check(sum(dist.values()) == 1 and second <= q*D*steps+(D*steps)**2,
                  "adapted second moment")
            if total > q:
                check((total-q)**2 <= second*sum(x for a, x in dist.items() if a >= q),
                      "conditioning probability")
            trials += 1
    # Several groups of positive weight with sum <= k*b^2, max <= b.
    for k, q, j in product((19, 65, 511), (3, 11, 17), (3, 4, 7)):
        b = F(1, j)
        weights = [F((i*17+i//2) % 11, 10)*b*b/q for i in range(q*k)]
        weights[:k//j] = [b/4]*(k//j)
        check(max(weights) <= b and sum(weights) <= k*b*b, "weight hypotheses")
        check(sum(x > b/q for x in weights) <= b*k*q, "heavy donor count")
        sums = [F(0)]*k
        index = 0
        for x in weights:
            while index < k and sums[index] >= b:
                index += 1
            check(index < k, "weight insertion room")
            sums[index] += x
        check(sum(x >= b for x in sums) <= b*k, "blocked weight classes")
        class_weight(max(sums), 2*b)
        trials += 1
    for j in range(10, 400):
        # Parameter sequence S/k = j^-3 and lambda = j^-1.
        a = F(1, j**3)
        lam = F(1, j)
        gamma = F(1, 2**16)
        old = 1+a-lam
        cost = 3*a/lam + 3*a/(1-gamma)
        check(old+cost < 1, "augmented degree")
        check(1+gamma+a+gamma+4*a+cost < 2, "item edge sum")
        trials += 1
    return trials



@Validator
def sparse_cut(rows, H, X, Y):
    m = len(rows)
    cols = set().union(*rows)
    if not all(len(row) == H for row in rows):
        return Rejection("board row degree")
    if not all(sum(c in row for row in rows) <= H for c in cols):
        return Rejection("board column cap")
    if len(X) <= len(Y):
        return Rejection("board cut direction")
    f = sum(len(rows[i]-Y) for i in X)
    reverse = sum(len(rows[i] & Y) for i in range(m) if i not in X)
    if not (f >= H and reverse <= f-H):
        return Rejection("small backward cut")
    d = Counter(c for i in X for c in rows[i])
    if sum(H-d[c] for c in Y) != f-H*(len(X)-len(Y)):
        return Rejection("cut encoding")
    mistakes = sum((4*d[c] < 3*H if c in Y else 4*d[c] > H) for c in cols)
    if mistakes*H > 8*f:
        return Rejection("column decoding")
    approx = {i for i in range(m) if 2*len(rows[i] & Y) >= H}
    if len(approx ^ X)*H > 4*f:
        return Rejection("row decoding")
    return f


def sparse_board_tests():
    count = retained = 0
    for m, width in ((2, 3), (3, 3), (3, 4)):
        for H in range(1, width+1):
            options = tuple(map(set, combinations(range(width), H)))
            for rows in product(options, repeat=m):
                if any(sum(c in row for row in rows) > H for c in range(width)):
                    continue
                for sub in powers(range(m)):
                    X = set(sub)
                    for ys in powers(set().union(*rows)):
                        if len(ys) < len(X):
                            sparse_cut(rows, H, X, set(ys))
                            count += 1
    for rows in ([{0, 1}, {1, 2}, {0, 2}], [set(range(3))]*3,
                 [{0, 2}, {0, 1}, {2, 3}, {3, 1}]):
        m = len(rows)
        H = len(rows[0])
        edges = [(i, c) for i, row in enumerate(rows) for c in sorted(row)]
        bad = 0
        joint = Counter()
        for sub in powers(edges):
            board = [set() for _ in rows]
            for i, c in sub:
                board[i].add(c)
            val, chosen = network(board, 1)
            deficient = any(len(set().union(*(board[i] for i in X))) < len(X)
                            for X in powers(range(m)))
            check((val < m) == deficient, "sparse board matching")
            if val < m:
                bad += 1
            else:
                for i, j in combinations(range(m), 2):
                    c, e = next(iter(chosen[i])), next(iter(chosen[j]))
                    check(c != e, "matching distinct")
                    joint[(i, c, j, e)] += 1
            retained += 1
        check(0 < bad < 2**len(edges), "thinning exercise")
        for hits in joint.values():
            check(hits*4 <= 2**len(edges), "two retained entries")
        ub = F(0)
        for xs in powers(range(m)):
            for ys in powers(set().union(*rows)):
                if len(xs) > len(ys):
                    hits = sparse_cut(rows, H, set(xs), set(ys))
                    ub += F(1, 2**hits)
        check(F(bad, 2**len(edges)) <= ub, "thinning union bound")
    return count, retained


@Validator
def trimmed_boundary(graph, cores, R, set_aside, budget):
    total = 0
    for C, discard in zip(cores, set_aside):
        if not discard <= C:
            return Rejection("set-aside membership")
        total += sum(len(graph[i] & R) for i in C-discard)
    if total > budget:
        return Rejection("trimmed cut")
    return total


@Validator
def medium_rule(hits, names, heavy, mate, k, threshold):
    if not all(a < threshold for a in hits):
        return Rejection("missed enlargement")
    for x, y in combinations(range(len(hits)), 2):
        if names[x] == names[y]:
            if not (x not in heavy and y not in heavy):
                return Rejection("heavy collision")
            if (x, y) not in mate:
                return Rejection("unprotected collision")
    for name in set(names):
        indices = [x for x, c in enumerate(names) if c == name]
        if len(indices) > 2:
            return Rejection("matched multiplicity")
        if len(indices) == 2:
            if 2*sum(hits[x] for x in indices) > k:
                return Rejection("light pair hits")
        if sum(hits[x] for x in indices) > threshold:
            return Rejection("singleton survival")


def interface_tests():
    trim = patterns = bounds = 0
    for k, count in product(range(5, 14), range(1, 6)):
        size = k-2
        cores = [set(range(i*size, (i+1)*size)) for i in range(count)]
        R = set(range(size*count, (size+2)*count))
        edges = [edge for C in cores for edge in combinations(sorted(C), 2)]
        for i, C in enumerate(cores):
            edges.extend([(min(C), size*count+2*i+z) for z in range(2)])
            if i:
                edges.append((min(C)-1, min(C)+1))
        g = make_graph((size+2)*count, edges)
        check(ore(g) <= 2*k-1, "interface degree")
        check(trimmed_boundary(g, cores, R, [set()]*count, 2*count) == 2*count,
              "initial cut")
        check(trimmed_boundary(g, cores, R, [{min(C)} for C in cores], 0) == 0,
              "hidden rows")
        trim += 1
    k = 32
    mate = {(0, 1), (2, 3)}
    for hits in product((2, 8, 9, 24), repeat=4):
        heavy = {i for i, a in enumerate(hits) if a > k//4}
        for names in product(range(4), repeat=4):
            if any(names[i] == names[j] and
                   ((i, j) not in mate or i in heavy or j in heavy)
                   for i, j in combinations(range(4), 2)):
                continue
            medium_rule(hits, names, heavy, mate, k, 28)
            patterns += 1
    for j in range(64, 181, 4):
        b = 2**j
        k = b**100
        gamma = F(1, b**2)
        alpha = F(1, b**5)
        zeta = gamma/100
        check_quadratic_constants(alpha, zeta)
        for s in (1, 2, b//2, b):
            check(s*(k-s)+s+1 < (s+1)*(1-gamma)*k, "enlargement size")
            check(3*s*k <= 3*b**5*b**96, "medium count")
            check(k+s-b**96+6*b**9 < k, "medium degree")
            check(3*k//4+s+6*b**9 < 9*k//10, "heavy degree")
        check(150+2*(5+17) < 200, "two distinct hits exponent")
        check(F(3*b**96, 1) <= gamma*k/200, "insubstantial marks")
        check(3*b**5*k <= gamma*b**8*k/200, "many marks")
        check(F(3*b**90*k, b**96) == 3*b**94, "sparse test mass")
        check(F(b**96*b**2, 200) == gamma*k/200, "sparse threshold")
        check(F(48*b**90, 1)/(zeta*k) < F(1, 2**40), "varying conflicts")
        check(F(12*b**90, 1)/(alpha*k) < F(1, 2**40), "varying scope weights")
        check(F(3*4*13*b**90, 1)/(alpha*k) < F(1, 2**8), "varying row tests")
        check(52*(gamma+F(b, k)) < F(1, 2**8), "varying added rows")
        check(6*b**90*k < gamma**2*k**2/300, "rich cut slack")
        for r in (1, 2, b**8-1, b**8, int(zeta*k)):
            slack = r*(k-b**90)-(1-gamma)*k-gamma*r*k/50-(r-1)*(1-gamma/2)*k
            check(slack >= gamma*r*k/3, "last rare group")
            bounds += 1
    return trim, patterns, bounds



def log_gap_checks():
    tests = 0
    # b = ceil(log k).  The inequalities below use only the lower endpoint
    # k > exp(b-1) >= 2^(b-1).  No logarithm is evaluated.
    for b in (2**64, 2**96, 2**160, 2**256):
        # k >= b^500 follows already from the bound on its binary exponent.
        check(500*b.bit_length() < b-1, "log growth")
        k = b**500
        gamma, zeta, alpha = F(1, b**2), F(1, 100*b**2), F(1, b**5)
        y = F(1, b**4)
        s = k//b**100
        k1 = k//b**40
        check_quadratic_constants(alpha, zeta)
        check(3*s/(1-gamma) < 4*s and 3*s/y+4*s <= 7*k//b**96,
              "attachment and incidence sizes")
        check(32*3*k < (k1-1)*b**100//2, "second endpoint tail")
        check(2*k1+21*k//b**92+s < y*k/2, "lifted degree slack")
        check(8*k1+6*b**10 < y*k/4, "eligible collision changes")
        check(3*b**4*7*k//b**96 <= 21*k//b**92, "added edges")
        check(3*s < y*k and b**6 < k, "light item contributions")
        check(2*k//b**6+3*s+y*k < 4*y*k, "per entry normalized weight")
        check((3*s+8*s)/(4*y) < 3*k//b**96, "normalized incidence sum")
        check(4*y*k*b**2/200 == gamma*k/50, "light conversion")
        check(k-s-4*s-(1-gamma/2)*k-gamma*k/50 >= gamma*k/3,
              "variable group remainder")
        check(4*2*26*(gamma+F(s, k)) < F(1, 2**8), "two-state row tests")
        check(F(4*8*2*3*s, 1)/(k*zeta) < F(1, 2**40), "two-state clashes")
        check(2*4*3*s/(k*alpha) < F(1, 2**40), "two-state test sums")
        check(2*4*26*3*s/(k*alpha) < F(1, 2**8), "two-state clique row")
        check(32*s*k < gamma**2*k**2/300, "two-state rich rows")
        check(3*b**4*(7*k//b**96)*(2*b**6)**2*b**2*b**78 <= 84*k,
              "distinct primary pair sum")
        check(3*b**4*2*b**6 < b**20 and 7*b**20*b**75 < b**96,
              "activation count and union")
        # Controlling all targets by steps of size O(n/b^2).
        check(b**3 > (50*b)**2, "target tail exponent")
        # Per-trial conflict charge after independent Bernoulli thinning.
        # Here 64 is an example fixed multiple in p <= 64*b/k.
        check((8*64**2)**2 < b, "thinning scope")
        check(4*20 < b and b**2 > 100*b, "test union decay")
        tests += 24
    return tests


def permutation_checks():
    count = occurrences = 0
    for n in range(3, 7):
        assignments = list(permutations(range(n)))
        for length in range(1, min(n, 3)+1):
            rows = tuple(range(length))
            for desired in permutations(range(n), length):
                out = Counter()
                for perm in assignments:
                    fixed = list(perm)
                    for i, color in zip(rows, desired):
                        j = fixed.index(color)
                        fixed[i], fixed[j] = fixed[j], fixed[i]
                    check(all(fixed[i] == c for i, c in zip(rows, desired)),
                          "forced permutation")
                    for i in range(length, n):
                        if perm[i] not in desired:
                            check(fixed[i] == perm[i], "disjoint event survival")
                            occurrences += 1
                    out[tuple(fixed)] += 1
                    count += 1
                check(len(out) == factorial(n-length) and len(set(out.values())) == 1,
                      "conditional uniformity")
                check(factorial(n)*3**length >= n**length*factorial(n-length),
                      "permutation moment bound")
    return count, occurrences


def end_rules(k, left, right, P):
    out = map_pair(left, right, P)
    check_map(left, right, P, out)
    extra = Counter()
    for e, y in out.items():
        assignments = {z for z in (e, y) if z is not None}
        check(len(assignments-P) <= 1, "one outside name")
        for z in assignments-P:
            extra[z] += 1
    check(max(extra.values(), default=0) <= 2, "outside preimages")
    check(len(left) == k == len(right), "oriented lists")
    return out


def endpoint_conflicts():
    count = 0
    for k in (3, 4, 5):
        menus = list(map(set, combinations(range(k+2), k)))
        P = set(range(k))
        boards = []
        for a, b in product(menus, repeat=2):
            A = end_rules(k, a, b, P)
            boards.append([{u for u in (x, y) if u is not None} for x, y in A.items()])
        for A, B in product(boards, repeat=2):
            check(max(sum(bool(x & y) for y in B) for x in A) <= 4,
                  "entry conflict degree")
            count += 1
    return count


@Validator
def validate_options(edges, base, changes, lists, blocks):
    donors = set()
    used_blocks = set()
    for move in changes:
        for v, c in move:
            if v in donors:
                return Rejection("disjoint donors")
            donors.add(v)
            if v in blocks:
                if blocks[v] in used_blocks:
                    return Rejection("two reserved block switches")
                used_blocks.add(blocks[v])
            if c not in lists[v]:
                return Rejection("offer membership")
    choices = [{c} for c in base]
    for move in changes:
        for v, c in move:
            choices[v].add(c)
    for x, y in edges:
        if choices[x] & choices[y]:
            return Rejection("offer conflict")


def reserve_tests():
    assignments = 0
    for k in range(5, 15):
        for q in (k**12+1, k**14+31, k**22+k**7-1):
            L = q//k**7
            for m in (0, 1, q//k**11):
                check(2*m*(2*k+1)+m < L, "damaged reservations")
                check(k+2*k*L+m < 10*k*(L+1)-L, "transfer reserves")
                check(6*k*L+20*k**3*(L+1) <= 50*q//k**4, "donor count")
                for t in (1, k//2, k):
                    a, t0 = divmod(q*k+t+m-1, k)
                    check(q <= a <= q+m and a*k+t0+1 == q*k+t+m, "repaired order")
                    for inc in (0, m//2, m):
                        for extra in (0, 1):
                            deficit = a+extra-(q-L+inc)
                            check(0 <= deficit <= 2*L, "later deficit")
                            assignments += 1
    # First donor 0 can switch a whole block. Test both states,
    # paired helper moves, independent single donations, and all subsets.
    edges = {(0, 2), (1, 3), (2, 5), (3, 6), (4, 7)}
    base = [0, 3, 2, 1, 0, 4, 3, 2]
    changes = [[(0, 3), (1, 2)], [(2, 1)], [(3, 4)], [(4, 3)]]
    lists = [set(range(5)) for _ in base]
    validate_options(edges, base, changes, lists, {0: 0, 2: 1})
    for active in powers(range(len(changes))):
        state = list(base)
        net = Counter(base)
        for j in active:
            for v, c in changes[j]:
                net[state[v]] -= 1
                net[c] += 1
                state[v] = c
        check(all(Counter(state)[c] == net[c] for c in set(state) | set(net)) and all(state[x] != state[y] for x, y in edges),
              "subcollection of transfers")
        assignments += 1
    return assignments


def two_state_tests():
    total = 0
    for k in range(4, 12):
        P = set(range(k))
        left = set(range(1, k+1))
        right = P-{1} | {k+2}
        outputs = end_rules(k, left, right, P)
        # x is the one primary in a set of k+1 vertices. Its only
        # nonneighbor in the set is y. Additional missing edges keep
        # the Ore sums valid. Rows other than x,y have abundant names.
        edges = [e for e in combinations(range(k+1), 2)
                 if e != (0, 1) and 1 not in e and not (e[0] >= 2 and e[1] == e[0]+1)]
        g = make_graph(k+1, edges)
        check(ore(g) < 2*k, "switch Ore")
        for old, new in permutations(range(1, k+1), 2):
            states = []
            for e in (old, new):
                y = outputs[e]
                if y is None:
                    y = 0
                use = sorted((P | {k+3})-{e, y})[:k-1]
                x = [e, y]+use
                check(len(set(x[1:])) == k, "rainbow increment")
                check(y in right and e in left, "switched row list")
                check(all(x[i] != x[j] for i, j in edges), "state independence")
                states.append(x)
            start, end = states
            for repaired in (0, old, new, k+4):
                # The repairs are disjoint from a block that is switched.
                old_outside = [k+5, k+6]
                after = old_outside+[repaired]
                actual = Counter(after+end)
                expression = Counter(old_outside+[old, repaired]+end[1:])
                expression[old] -= 1
                expression[new] += 1
                check(all(actual[c] == expression[c] for c in set(actual) | set(expression)),
                      "switched load identity")
                check(all(actual[c] <= Counter(after+[new])[c]+1 for c in actual),
                      "uniform block budget")
                total += 1
    return total



@Validator
def peel(g, k, C, I, rows, partial):
    s = k-len(C)
    j = len(I)
    if not (1 <= s and k >= 3*s+2 and j <= s):
        return Rejection("peel size")
    profile(g, k, C)
    R = set(range(len(g)))-C-I
    if not all(len(g[v] & R) <= k-s for v in I):
        return Rejection("peel outside row")
    last = sorted(v for v in C if not (g[v] & R))[:s]
    if len(last) != s:
        return Rejection("peel clean rows")
    first = sorted(C-set(last), key=lambda v: (-len(g[v]), v))
    used = Counter(partial[v] for v in R)
    load_ok(k, list(used.values()))
    target = (len(R)+k-1)//k
    bans = sorted(c for c, m in used.items() if m == target)[:s-j]
    avoid = set(bans)
    answer = list(partial)
    for v in sorted(I)+first+last:
        free = set(rows[v])-avoid-{partial[w] for w in g[v] & R}
        if not free:
            return Rejection("rainbow peeling")
        answer[v] = min(free)
        avoid.add(answer[v])
    audit(g, k, rows, answer)


def peeling_cases():
    cases = 0
    for k in range(5, 27):
        for s in range(1, (k-2)//3+1):
            C = set(range(k-s))
            for j in range(s+1):
                I = set(range(k-s, k-s+j))
                for t in (1, k//2, k):
                    start = k-s+j
                    n = start+2*k+t
                    R = list(range(start, n))
                    edges = list(combinations(C, 2))
                    edges.extend((x, y) for x in range(s) for y in I)
                    for v in I:
                        edges.extend((v, r) for r in R[:k-s])
                    # A zero-slack port on row s. Its nonport neighbors
                    # have at most j external edges, including those into I.
                    edges.extend((s, r) for r in R[-s-1:])
                    for v in sorted(C):
                        if v > s:
                            edges.extend((v, r) for r in R[k-s:k])
                    g = make_graph(n, edges)
                    check(ore(g) <= 2*k-1 and len(g[s]) == k, "peel port")
                    rows = [tuple(c for c in range(k+1) if c != v % (k+1))
                            for v in range(start)]+[tuple(range(k)) for _ in R]
                    partial = [None]*start+[i % k for i in range(len(R))]
                    peel(g, k, C, I, rows, partial)
                    cases += 1
            # Two maximal cliques, union exactly k.
            X = set(range(s, k))
            g = make_graph(k, list(combinations(C, 2))+list(combinations(X, 2)))
            peel(g, k, C, X-C, [tuple(range(k))]*k, [None]*k)
            cases += 1
    return cases


@Validator
def monochrome_gap(g, rows, R, limit):
    for c in set().union(*(set(rows[x]) for x in R)):
        support = [x for x in R if c in rows[x]]
        for U in combinations(support, limit+1):
            if all(set(U)-{x} <= g[x] for x in U):
                return Rejection("support clique gap")


def support_tests():
    cases = 0
    for k in range(3, 12):
        g = make_graph(2*k, list(combinations(range(k), 2))+
                       list(combinations(range(k, 2*k), 2)))
        for split in range(1, k):
            rows = [tuple(range(k))]*k
            rows += [tuple(range(k)) if i < split else tuple(range(k, 2*k))
                     for i in range(k)]
            R = set(range(k, 2*k))
            profile(g, k, R)
            monochrome_gap(g, rows, R, max(split, k-split))
            colors = list(range(k))+list(range(split))+list(range(k, 2*k-split))
            audit(g, k, rows, colors)
            cases += 1
    # Test the local use of a fixed maximal matching. On each support
    # any two unmatched vertices eligible to be paired must be adjacent
    # or fail the common-neighborhood threshold.
    for n in range(3, 6):
        edges = list(combinations(range(n), 2))
        for selected in powers(edges):
            g = make_graph(n, selected)
            cutoff = n//3
            free = set(range(n))
            for x, y in edges:
                if x in free and y in free and y not in g[x] and len(g[x] & g[y]) >= cutoff:
                    free -= {x, y}
            for S in powers(range(n)):
                for x, y in combinations(free & set(S), 2):
                    check(y in g[x] or len(g[x] & g[y]) < cutoff, "support matching")
                cases += 1
    return cases


def negative_controls():
    rejected = Counter()
    failed_searches = 0

    def reject(reason, validator, *args):
        result = validator.probe(*args)
        check(isinstance(result, Rejection), ("missing rejection", reason))
        check(result.reason == reason, ("wrong rejection", reason, result.reason))
        rejected[result.reason] += 1

    g = make_graph(7, [])
    rows = [(0, 1, 2)]*7
    reject("full count", audit, g, 3, rows, [0, 0, 0, 1, 1, 1, 2])
    reject("load ceiling", audit, g, 3, rows, [0, 0, 0, 0, 1, 2, 2])
    reject("list membership", audit, g, 3, rows, [0, 0, 0, 1, 1, 2, 3])
    reject("list size", audit, g, 3, [(0, 1)] + rows[1:], [0, 0, 0, 1, 1, 2, 2])
    reject("adjacent colors", audit, make_graph(7, [(0, 1)]), 3,
           rows, [0, 0, 0, 1, 1, 2, 2])
    for k in range(1, 6):
        star = make_graph(2*k, [(0, x) for x in range(1, 2*k)])
        lists = [tuple(range(k))]*(2*k)
        reject("edge degree sum", audit, star, k, lists, list(range(k))*2)
        check(find_witness(star, k, lists) is None, "outside threshold star")
        failed_searches += 1
    reject("clique edges", profile, make_graph(3, [(0, 1)]), 3, {0, 1, 2})
    reject("output injection", check_map, {0, 1}, {2, 3}, {0, 1}, {0: 2, 1: 2})
    reject("singleton expenditure", check_map, {0, 1}, {1, 2},
           {0, 1}, {0: 1, 1: 2})
    reject("output edge", check_output_plan, [{1: 5}], [1], [{0}], [5])
    reject("output collision", check_output_plan, [{1: 2}, {}],
           [1, 2], [set(), set()], [])
    reject("lost groups", hall_margin, [{0}, {0}, {1, 2}], 3, 1)
    reject("flow demand", factor, [{0, 1}, {0, 1}, {1, 2}], 2)
    reject("column tail ratio", check_quadratic_constants, F(1, 4), F(1, 16))
    for skip_first, skip_double in ((True, False), (False, True)):
        reject("prefix domination", prefix_test, F(3), 6, 10**12, F(1, 5),
               False, skip_first, skip_double)
    reject("bridge conflict", check_bridge,
           [({2, 3}, {4, 5}), ({6, 7}, {8, 9})], [0, 1], [2, 6], [4, 8],
           [set(), set(), set(), set(), {8}, set(), set(), set(), {4}, set()])
    reject("popular capacity", quota, 21, 5, 4, 3)
    reject("sample independence", independent_rule, [{1}, {0}], (0, 1), 2, True)
    reject("clock deficit", clock_bound, 5, 6, 5)
    reject("helper interference", margins, F(1, 12), F(1, 2500), F(1, 20), True)
    reject("transfer edge", transfer, {0}, {1, 2}, {3}, 0, 1, {(0, 2)},
           [(0, 1), (1, 2), (1,), (2,)])
    reject("transfer list", transfer, {0}, {1, 2}, {3}, 0, 1, set(),
           [(0,), (1, 2), (1,), (2,)])
    reject("class weight", class_weight, F(5, 32), F(1, 8))
    reject("trimmed cut", trimmed_boundary, make_graph(3, [(0, 2), (1, 2)]),
           [{0, 1}], {2}, [{0}], 0)
    reject("heavy collision", medium_rule, [19, 8], [3, 3], {0}, {(0, 1)}, 32, 28)
    reject("unprotected collision", medium_rule, [4, 6], [3, 3], set(), set(), 32, 28)
    reject("missed enlargement", medium_rule, [31, 2], [1, 2], {0}, set(), 32, 28)
    reject("board column cap", sparse_cut, [{0}, {0}], 1, {0, 1}, {0})
    reject("offer conflict", validate_options, {(0, 1)}, [1, 2],
           [[(0, 3)], [(1, 3)]], [{1, 3}, {2, 3}], {})
    reject("two reserved block switches", validate_options, set(), [1, 2],
           [[(0, 3)], [(1, 4)]], [{1, 3}, {2, 4}], {0: 0, 1: 0})
    reject("disjoint donors", validate_options, set(), [1],
           [[(0, 3)], [(0, 4)]], [{1, 3, 4}], {})
    reject("support clique gap", monochrome_gap,
           make_graph(5, list(combinations(range(5), 2))),
           [tuple(range(5))]*5, set(range(5)), 4)
    reject("peel clean rows", peel,
           make_graph(8, list(combinations(range(4), 2))+[(i, i+4) for i in range(4)]),
           5, set(range(4)), set(), [tuple(range(5))]*8, [None]*4+list(range(4)))
    # Even a legal equitable partial coloring can destroy the last Hall cut.
    for k in (5, 6):
        size = k-2
        m = 2*k+2
        g = make_graph(m+size, list(combinations(range(size), 2))+
                       [(i, size+i) for i in range(size)])
        # Different private names on the clique, all blocked externally.
        lists = [tuple(range(k-1))+(k+i,) for i in range(size)]
        rem = list(range(k, k+size))+[0]*3+[1]*3+list(range(3*k, 3*k+m-size-6))
        load_ok(k, list(Counter(rem).values()))
        bans = {0, 1}
        reject("Hall obstruction", matching,
               [set(row)-bans-{rem[i]} for i, row in enumerate(lists)])
        full_lists = lists+[tuple(sorted(({x} | set(range(10*k, 11*k-1))))) for x in rem]
        audit(g, k, full_lists, find_witness(g, k, full_lists))
    counts = sum(rejected.values()), len(rejected), failed_searches
    check(counts == (40, 34, 5), ("negative control coverage", counts))
    return counts


def main():
    tests = [
        ("parameters and partition quotas", constants()),
        ("rainbow block increments", quota_tests()),
        ("cliques ports complement-matchings overlaps extractions", clique_tests()),
        ("nonedge maps and oriented choices", pair_tests()),
        ("boards and rare groups", group_tests()),
        ("flow cuts and matching factorizations", flow_checks()),
        ("protected menus", menu_checks()),
        ("transition matching tests", transition_checks()),
        ("sampling weights and coverage", probability_tests()),
        ("prefix endpoints", prefixes()),
        ("two-stage exchanges", bridge_checks()),
        ("maximal graphs witnesses mixed mixed-high tight", graph_checks()),
        ("boundary stress", stress()),
        ("small k=5,6 cases", examples((5, 6))),
        ("cross-core oversized port sharp mixed", stress_cores()),
        ("clocks inequalities orders extra", clocks()),
        ("single vacancy fills and displacements", small_holes()),
        ("popular quotas and coverage", pressure()),
        ("pair survival", survival()),
        ("helper moves and margins", transfer_checks()),
        ("conditioning weights and residual degree", conditioned_assignments()),
        ("sparse cuts and retained boards", sparse_board_tests()),
        ("trimmed cuts medium patterns and margins", interface_tests()),
        ("inverse logarithm margins", log_gap_checks()),
        ("permutation forcing and preserved entries", permutation_checks()),
        ("item entry conflict tables", endpoint_conflicts()),
        ("donor reserves and compatible subsets", reserve_tests()),
        ("two state quota identities", two_state_tests()),
        ("deterministic peeling", peeling_cases()),
        ("support gaps and shared matching", support_tests()),
    ]
    rejections, reasons, searches = negative_controls()
    tests.append(("negative controls", rejections + searches))
    tests.append(("exact rejections distinct reasons failed searches",
                  (rejections, reasons, searches)))
    print("PASS")
    for label, result in tests:
        print(label, result)


if __name__ == "__main__":
    main()
