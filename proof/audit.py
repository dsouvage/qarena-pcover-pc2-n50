"""Independent exact numerical audit of the pc2-n50 certificate.

No imports from the proof checker. The pair terms use a signed matching
polynomial on nine cell types, the local terms use binary contrasts and a
3 by 3 determinant, and labelled totals use inclusion-exclusion.
"""

import hashlib
import itertools as it
import json
import math
import re
import sys
import time
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache

HERE = Path(__file__).resolve().parent
ROOT = HERE
if not __debug__:
    raise SystemExit("Enable assertions")
start = time.perf_counter()


def log(*args):
    print(f"{time.perf_counter()-start:.3f}s", *args, flush=True)


def no_dups(pairs):
    assert len(dict(pairs)) == len(pairs)
    return dict(pairs)


doc = json.loads((ROOT / "weights.json").read_bytes(), object_pairs_hook=no_dups)
abc = (0, 1, 2)
NEAR = ((5, 5, 7), (5, 6, 6))
TYPES = [u for u in it.combinations_with_replacement(range(3, 12), 3) if sum(u) == 17]
D = 14_112_000


def parity(q):
    return (-1) ** sum(x > y for x, y in it.combinations(q, 2))


def stabilizer(t):
    return tuple(p for p in it.permutations(abc) if tuple(t[j] for j in p) == t)


def tr(M):
    return tuple(z for j in abc for z in M[j::3])


def shape(M):
    return tuple(map(sum, (M[:3], M[3:6], M[6:])))


def perm(M, p):
    return tuple(M[3 * i + j] for i in p for j in abc)


def dig(key):
    return tuple(map(int, key))


def word(v):
    return "".join(map(str, v))


def check_upper():
    data = (ROOT / "qarena_auto_research-16.json").read_bytes()
    rows = json.loads(data)["settings"]
    lean = (ROOT / "Upper.lean").read_text(encoding="utf-8")
    names = re.findall(r"setting \[([XYZ,\s]+)\]", lean)
    leanrows = ["".join(re.findall("[XYZ]", q)) for q in names]
    assert rows == leanrows and len(rows) == 18 and len(set(rows)) == 18
    assert all(len(s) == 50 and set(s) <= set("XYZ") for s in rows)
    patterns = set(it.product("XYZ", repeat=2))
    for a, b in it.permutations(zip(*rows), 2):
        assert set(zip(a, b)) == patterns
    assert len(set(zip(*rows))) == 50
    log(
        "upper witness matches 18 literal Lean rows and every ordered pair;",
        hashlib.sha256(data).hexdigest(),
    )


def pairweights():
    bank = {}
    for d in range(2, 5):
        tables = doc["pairs"][str(d)]
        assert len(tables) == len(TYPES)
        for t in TYPES:
            W = {dig(p): v for p, v in tables[" ".join(map(str, t))].items()}
            assert all(sum(r) == d and min(r) >= 0 and type(v) is int for r, v in W.items())
            # Include zero rows omitted from the sparse table.
            for c in it.product(range(d + 1), repeat=3):
                if sum(c) != d:
                    continue
                for p in stabilizer(t):
                    assert W.get(c, 0) == parity(p) ** d * W.get(tuple(c[j] for j in p), 0)
            bank[t, d] = W
    return bank


PW = pairweights()


def matching_polynomials():
    # E is the sum of signed products X_ab X_cd for unordered cell
    # pairs with both labels different. Raise E to powers 2,3,4.
    terms = []
    for u, v in it.combinations(range(9), 2):
        a, b = divmod(u, 3)
        c, d = divmod(v, 3)
        if a == c or b == d:
            continue
        e = parity([a, c, 3 - a - c]) * parity([b, d, 3 - b - d])
        terms.append((u, v, e))
    assert len(terms) == 18
    polys = {}
    power = {(0,) * 9: 1}
    for d in range(1, 5):
        new = Counter()
        for v, y in power.items():
            for a, b, e in terms:
                k = list(v)
                k[a] += 1
                k[b] += 1
                new[tuple(k)] += e * y
        power = {k: v for k, v in new.items() if v}
        if d >= 2:
            polys[d] = [
                (
                    tuple((i, m) for i, m in enumerate(c) if m),
                    z,
                    tuple(d - r for r in shape(c)),
                    tuple(d - r for r in shape(tr(c))),
                )
                for c, z in power.items()
            ]
    return polys


POLYS = matching_polynomials()
FALL = [[math.perm(x, k) for k in range(5)] for x in range(18)]


@lru_cache(None)
def pair(M):
    a, b = shape(M), shape(tr(M))
    total = 0
    for d, U in POLYS.items():
        # Distinct row labels at each cell are assigned to endpoints
        # by a falling factorial. The edge order accounts for d! copies.
        W, V = PW[a, d], PW[b, d]
        subtotal = 0
        for S, z, x, y in U:
            q = z * W.get(x, 0) * V.get(y, 0)
            if not q:
                continue
            for i, k in S:
                q *= FALL[M[i]][k]
                if not q:
                    break
            subtotal += q
        u, r = divmod(subtotal, math.factorial(d))
        assert not r
        total += u
    return total


def diag(a):
    return tuple(a[i] if i == j else 0 for i in abc for j in abc)


@lru_cache(None)
def margins(a, b, positive=False):
    # Pick the four NW entries, then every other entry is forced.
    out = []
    low = int(positive)
    for x in range(low, min(a[0], b[0]) + 1):
        for y in range(low, min(a[0] - x, b[1]) + 1):
            z = a[0] - x - y
            if z < low or b[2] < z:
                continue
            for u in range(low, min(a[1], b[0] - x) + 1):
                for v in range(low, min(a[1] - u, b[1] - y) + 1):
                    w = a[1] - u - v
                    V = (x, y, z, u, v, w, b[0] - x - u, b[1] - y - v, b[2] - z - w)
                    if min(V) >= low:
                        out.append(V)
    return tuple(out)


@lru_cache(None)
def kernels(M):
    # Closed forms for datasets of n rows. The second contrast groups
    # all row positions into 11, 10, 01, 00 cells for the chosen labels.
    a, b = shape(M), shape(tr(M))
    n = sum(a)
    K1 = []
    K2 = []
    for i, j in it.product(abc, repeat=2):
        u = M[3 * i + j]
        v = a[i] - u
        w = b[j] - u
        z = n - u - v - w
        K1.append(u * z - v * w)
        K2.append(n * (u * (u - 1) * z * (z - 1) + v * (v - 1) * w * (w - 1) - 2 * u * v * w * z))
    det = sum(parity(q) * M[q[0]] * M[3 + q[1]] * M[6 + q[2]] for q in it.permutations(abc))
    return (1,), tuple(K1), tuple(K2), (n * det,)


def dirs(kind):
    return tuple(it.product(*(abc if u in (1, 2) else (0,) for u in kind)))


@lru_cache(None)
def neighbor_matrix(M):
    # Canonical profile for the pivot, obtained by sorting neighbors.
    a, b = shape(M), shape(tr(M))
    assert a in NEAR and b in NEAR
    norm = tuple(sorted(abc, key=lambda j: (b[j], -M[j + 6], -M[j + 3], -M[j])))
    C = tuple(M[3 * i + j] for i in abc for j in norm)
    ties = tuple(q for q in stabilizer(b) if tuple(M[3 * i + j] for i in abc for j in q) == C)
    assert norm in ties
    return word(C), ties


def pull(c, kind, order):
    # Pull the canonical row vector back through the label permutation.
    W = {}
    for direction, row in zip(dirs(kind), c, strict=True):
        key = tuple(order[v] if d in (1, 2) else 0 for d, v in zip(kind, direction))
        W[key] = tuple((parity(order) ** kind.count(3)) * x for x in row)
    return W


def profiles():
    all_rows = {}
    flat = 0
    ambiguous = 0
    missing = 0
    for a in NEAR:
        rules = [e for e in doc["anchors"] if dig(e["shape"]) == a]
        for r in rules:
            assert type(r["copies"]) is int and r["copies"] > 0
            kind = dig(r["kind"])
            assert all(k in range(4) for k in kind) and len(kind) == 3
            assert len({len(z) for rows in r["rows"].values() for z in rows}) == 1
            for name, amplitudes in r["rows"].items():
                assert len(amplitudes) == len(dirs(kind))
                assert all(type(v) is int for row in amplitudes for v in row)
                P = dig(name)
                assert len(P) == 9 and min(P) > 0 and shape(P) == a and shape(tr(P)) in NEAR
                assert neighbor_matrix(P)[0] == name
        for b in NEAR:
            for M in margins(a, b, True):
                name, orders = neighbor_matrix(M)
                A = []
                for r in rules:
                    k = dig(r["kind"])
                    f = r["rows"].get(name)
                    if f is None:
                        A.append(None)
                        missing += 1
                        continue
                    eligible = [pull(f, k, p) for p in orders]
                    if len(eligible) > 1:
                        ambiguous += 1
                    assert all(e == eligible[0] for e in eligible)
                    A.append((k, r["copies"], eligible[0]))
                    flat += 1
                all_rows[M] = A
    log(
        "profiles",
        len(all_rows),
        "nonempty",
        flat,
        "ties checked",
        ambiguous,
        "zero missing",
        missing,
    )
    return all_rows


@lru_cache(None)
def terms(M, N):
    lines = []
    for r, s in zip(PROFILES[M], PROFILES[N], strict=True):
        if not r or not s:
            continue
        k, d, A = r
        j, e, B = s
        assert (k, d) == (j, e)
        for u, f in A.items():
            for v, g in B.items():
                z = d * sum(a * b for a, b in zip(f, g, strict=True))
                if not z:
                    continue
                labels = tuple(
                    (i, rk, 3 * x + y) for i, (rk, x, y) in enumerate(zip(k, u, v)) if rk
                )
                lines.append((labels, z))
    return lines


@lru_cache(65536)
def local_single(M, N, X):
    V = tuple(map(kernels, X))
    total = 0
    for selectors, z in terms(M, N):
        for i, k, r in selectors:
            z *= V[i][k][r]
        total += z
    return total


def H(M, N, X):
    if M not in PROFILES or N not in PROFILES:
        return 0
    total = 0
    for p in stabilizer(shape(M)):
        total += local_single(perm(M, p), perm(N, p), tuple(X[j] for j in p))
    return total


def blocks(M):
    return tuple(diag(M[j : j + 3]) for j in (0, 3, 6))


@lru_cache(None)
def edge(M):
    T = tr(M)
    a = shape(M)
    b = shape(T)
    # 2D for each norm and 4D*(50-1) for a cross term.
    return (
        2 * D * (pair(diag(a)) + pair(diag(b)) + 98 * pair(M))
        + H(M, M, blocks(M))
        + H(T, T, blocks(T))
    )


def mixed():
    maxima = {}
    n = 0
    for a in TYPES:
        for b in TYPES:
            A = margins(a, b, True)
            n += len(A)
            maxima[a, b] = max(map(edge, A))
            for M in A:
                assert edge(M) == edge(tr(M))
                for p in stabilizer(a):
                    for q in stabilizer(b):
                        assert edge(perm(tr(perm(tr(M), q)), p)) == edge(M)
    vals = [
        maxima[a, b] + maxima[a, c] + maxima[b, c]
        for a, b, c in it.combinations_with_replacement(TYPES, 3)
        if any(x not in NEAR for x in (a, b, c))
    ]
    log("pair tables", n, "mixed type multisets", len(vals), "maximum", max(vals))
    assert n == 690 and len(vals) == 216 and max(vals) < 0


def main():
    global PROFILES
    check_upper()
    PROFILES = profiles()
    mixed()
    near()


def mask(P):
    return sum((v > 0) << i for i, v in enumerate(P))


@lru_cache(None)
def layer_counts(row, col):
    # subset-zeta transform on the footprint gives the exact number
    # of contingency tables supported on each subset of nine cells.
    c = [0] * 512
    for B in margins(row, col):
        c[mask(B)] += 1
    for j in range(9):
        for k in range(512):
            if k >> j & 1:
                c[k] += c[k ^ (1 << j)]
    return c


def coordinates(M, N):
    return [(M[i : i + 3], N[i : i + 3]) for i in (0, 3, 6)]


def labelled_count(a, b, c):
    result = 0
    for M, N in it.product(margins(a, b, True), margins(a, c, True)):
        A, B, C = [layer_counts(r, s) for r, s in coordinates(M, N)]
        # Inclusion-exclusion for full support between neighbors.
        result += sum(
            x * y * z * (1 if k.bit_count() & 1 else -1) for k, (x, y, z) in enumerate(zip(A, B, C))
        )
    return result


def restricted(T):
    tables = []
    for axis in abc:
        rows = []
        for i in abc:
            # The lower-numbered of the two remaining axes is always
            # the first neighbor, including pivot axis 1.
            if axis == 0:
                X = T[9 * i : 9 * i + 9]
            if axis == 1:
                X = tuple(T[9 * j + 3 * i + k] for j in abc for k in abc)
            if axis == 2:
                X = T[i::3]
            rows.append(tuple(X))
        M = tuple(x for r in rows for x in shape(r))
        N = tuple(x for r in rows for x in shape(tr(r)))
        tables.append((M, N, tuple(rows)))
    return tables


def score(T):
    xyz = restricted(T)
    (M, N, _), (m, L, _), (n, l, _) = xyz
    assert tr(m) == M and tr(n) == N and tr(l) == L
    return edge(M) + edge(N) + edge(L) + 96 * sum(H(*t) for t in xyz)


def variants(a, b, c):
    sh = (a, b, c)
    coords = list(it.product(abc, repeat=3))
    for p in it.permutations(abc):
        if tuple(sh[i] for i in p) != sh:
            continue
        for orders in it.product(*(stabilizer(t) for t in sh)):
            loc = []
            for coord in coords:
                u, v, w = [orders[i][coord[p[i]]] for i in abc]
                loc.append(9 * u + 3 * v + w)
            yield tuple(loc)


def candidates(a, b, c):
    pairs = [
        (M, N)
        for M, N in it.product(margins(a, b, True), margins(a, c, True))
        if neighbor_matrix(M)[0] == word(M) and neighbor_matrix(N)[0] == word(N)
    ]
    for M, N in pairs:
        if b == c and M > N:
            continue
        # Reverse the tied anchor labels. Recanonicalize each neighbor.
        P = stabilizer(a)[-1]
        alt = [dig(neighbor_matrix(perm(R, P))[0]) for R in (M, N)]
        if b == c:
            alt.sort()
        if tuple(alt) < (M, N):
            continue
        X, Y, Z = [[(P, mask(P)) for P in margins(r, s)] for r, s in coordinates(M, N)]
        for x, p in X:
            for y, q in Y:
                miss = 511 ^ (p | q)
                for z, r in Z:
                    if miss & r == miss:
                        yield bytes(x + y + z)


def near():
    from operator import itemgetter

    for types in it.combinations_with_replacement(NEAR, 3):
        total = labelled_count(*types)
        perms = list(map(lambda p: itemgetter(*p), variants(*types)))
        seen = set()
        n = 0
        worst = None
        witness = None
        for T in candidates(*types):
            if T in seen:
                continue
            orbit = {bytes(p(T)) for p in perms}
            seen.update(orbit)
            n += 1
            s = score(T)
            if n <= 5 or n % 1024 == 0:
                assert all(score(t) == s for t in orbit)
            assert s < 0
            if worst is None or s > worst:
                worst, witness = s, T
        log(
            "types",
            *[word(t) for t in types],
            "labels via IE",
            total,
            "union",
            len(seen),
            "representatives",
            n,
            "maximum",
            worst,
            "witness",
            word(witness),
        )
        assert len(seen) == total
        assert all(score(t) == worst for t in {bytes(p(witness)) for p in perms})
        seen.clear()


def smolen():
    S = [
        "".join("XYZ"[int(c)] for c in r.split())
        for r in Path(sys.argv[1]).read_text(encoding="ascii").splitlines()
        if r.strip()
    ]
    assert len(S) == 18 and all(len(r) == 52 for r in S)
    assert [r[:50] for r in S] == json.loads((ROOT / "qarena_auto_research-16.json").read_bytes())[
        "settings"
    ]
    assert all(len(set(zip(x, y))) == 9 for x, y in it.combinations(zip(*S), 2))
    log("52-column local source covers all pairs, prefix exact")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python -I -B audit.py [CA_18_2_52_3.txt]")
    if len(sys.argv) == 2:
        smolen()
    main()
    print("PASS. Independent exact calculation completed.")
