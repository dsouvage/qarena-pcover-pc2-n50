"""Exact checker for CA(17; 2, 50, 3) nonexistence and the 18-row upper bound.

Use Python 3.11+ with assertions enabled. Only the standard library is used.
All scores are integers computed from explicit vectors on row positions.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from operator import itemgetter
from pathlib import Path
import hashlib
import itertools
import json
import sys

ROOT = Path(__file__).resolve().parent
D = 14_112_000
K = 50


def inner(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def margins(M):
    return tuple(sum(M[i : i + 3]) for i in (0, 3, 6)), tuple(sum(M[j::3]) for j in range(3))


def sign(p):
    return 1 if (p[1] - p[0]) % 3 == 1 else -1


def permrows(ids, kinds):
    p = [0]
    for d in kinds:
        if d in (1, 2):
            p = [3 * i + a for i in p for a in ids]
    return p


NEAR = [(5, 6, 6), (5, 5, 7)]
IDENTITY = (0, 1, 2)


def flip(t):
    return (1, 0, 2) if t[0] == t[1] else (0, 2, 1)


@lru_cache(None)
def reorder(M):
    b = flip(margins(M)[1])
    R = tuple(M[3 * i + j] for i in IDENTITY for j in b)
    return (R, b) if R[::-1] < M[::-1] else (M, IDENTITY)


def reorder_rows(M, p):
    return tuple(M[3 * i + j] for i in p for j in IDENTITY)


def transpose(M):
    return tuple(M[3 * j + i] for i in IDENTITY for j in IDENTITY)


def diag(t):
    return (t[0], 0, 0, 0, t[1], 0, 0, 0, t[2])


def compositions(n, k=9):
    if k == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for b in compositions(n - a, k - 1):
                yield (a,) + b


def make_bank(data):
    """Pair coordinates indexed by missing-symbol counts in base 5."""
    assert set(data) == {"2", "3", "4"}
    bank = {}
    for degree, rows in data.items():
        d = int(degree)
        for name, tab in rows.items():
            t = tuple(map(int, name.split()))
            assert len(t) == 3 and sum(t) == 17
            w = [0] * 125
            for p, s in tab.items():
                counts = tuple(map(int, p))
                assert len(counts) == 3 and sum(counts) == d and type(s) is int
                # A relabelling preserves the signed column vector.
                for q in permutations(range(3)):
                    if tuple(t[i] for i in q) == t:
                        assert tab["".join(p[i] for i in q)] == s * sign(q) ** d
                w[sum(5**i * j for i, j in enumerate(counts))] = s
            bank[t, d] = w
    return bank


def matching(M, bank):
    """All disjoint unordered pairs of row positions, with nonzero signs."""
    row = [divmod(i, 3) for i, z in enumerate(M) for _ in range(z)]
    ab = margins(M)
    # An edge i<j contributes zero if either column repeats a symbol.
    # Record both omitted symbols and the product of the two signs.
    mat = [[] for i in range(17)]
    for i, j in combinations(range(17), 2):
        (a, b), (c, d) = row[i], row[j]
        if a == c or b == d:
            continue
        sign = 1 if (c - a) % 3 == (d - b) % 3 else -1
        mat[i].append((1 << j, 5 ** (3 - a - c), 5 ** (3 - b - d), sign))
    W = {(r, j): bank[ab[r], j] for r in (0, 1) for j in (2, 3, 4)}

    def choose(lo, mask, x, y, d):
        q = W[0, d][x] * W[1, d][y] if d >= 2 else 0
        if d == 4:
            return q
        # Choose disjoint pairs in increasing order of smaller endpoint.
        # Only the larger endpoints need to be marked unavailable.
        for i in range(lo, 16):
            if mask >> i & 1:
                continue
            for hi, p, r, s in mat[i]:
                if mask & hi:
                    continue
                q += s * choose(i + 1, mask | hi, x + p, y + r, d + 1)
        return q

    return choose(0, 0, 0, 0, 0)


def pair_kernel(data):
    bank = make_bank(data)

    @lru_cache(None)
    def canonical(M):
        return matching(M, bank)

    @lru_cache(None)
    def pair(M):
        a, b = margins(M)

        def ids(t):
            return [p for p in permutations(range(3)) if tuple(t[i] for i in p) == t]

        # Pair symmetry and equal-sized symbol classes give the same product.
        matrices = [tuple(M[3 * i + j] for i in p for j in q) for p in ids(a) for q in ids(b)]
        return canonical(min(matrices + [transpose(A) for A in matrices]))

    return pair


@lru_cache(None)
def vectors(B):
    """Products of the four row-feature families in one block of the pivot."""
    n = sum(B)
    X = [i // 3 for i, z in enumerate(B) for _ in range(z)]
    Y = [i % 3 for i, z in enumerate(B) for _ in range(z)]
    T = list(combinations(range(n), 2))

    def diff(X, p):
        i, j = p
        return [(X[i] == u) - (X[j] == u) for u in range(3)]

    D = [(diff(X, p), diff(Y, p)) for p in T]
    c1 = tuple(sum(a[i] * b[j] for a, b in D) for i, j in product(range(3), repeat=2))
    # Two disjoint unordered pairs, with 2n copies of each coordinate.
    c2 = [0] * 9
    for p, q in combinations(range(len(T)), 2):
        if set(T[p]) & set(T[q]):
            continue
        a, b = D[p]
        c, d = D[q]
        for i in range(3):
            for j in range(3):
                c2[3 * i + j] += 2 * n * a[i] * c[i] * b[j] * d[j]

    # A triple contributes the parity of the three different labels or zero.
    def parity(X, p):
        i, j, k = (X[s] for s in p)
        return ((j - i) * (k - i) * (k - j)) // 2

    c3 = n * sum(parity(X, p) * parity(Y, p) for p in combinations(range(n), 3))
    return (1,), c1, tuple(c2), (c3,)


def local(B, d):
    return vectors(B)[d]


def read_local(rows):
    goals = [[], []]
    for r in rows:
        shape = tuple(map(int, r["shape"]))
        t = NEAR.index(shape)
        kind = tuple(map(int, r["kind"]))
        assert len(kind) == 3 and all(d in (0, 1, 2, 3) for d in kind)
        copies = r["copies"]
        assert type(copies) is int and copies > 0
        H = {tuple(map(int, k)): v for k, v in r["rows"].items()}
        for M, w in H.items():
            a, b = margins(M)
            assert len(M) == 9 and min(M) >= 1 and a == shape and b in NEAR
            assert reorder(M)[0] == M
            perm = permrows(flip(b), kind)
            assert len(w) == len(perm) and all(type(x) is int for line in w for x in line)
            # Tied profiles can be labelled either way. Each type-3 component
            # contributes one sign under a transposition.
            if reorder_rows(transpose(M), flip(b)) == transpose(M):
                assert all(
                    w[j] == [(-1) ** kind.count(3) * v for v in w[p]] for j, p in enumerate(perm)
                )
        goals[t].append((kind, copies, H))
    return goals


def proof(doc):
    k = K
    gram = pair_kernel(doc["pairs"])
    goals = read_local(doc["anchors"])

    @lru_cache(None)
    def weights(M, N):
        # Cache the contraction over feature directions for this pair of profiles.
        t = NEAR.index(margins(M)[0])
        terms = []
        for kind, copies, H in goals[t]:
            if M not in H or N not in H:
                continue
            A, B = H[M], H[N]
            dims = [range(3) if d in (1, 2) else range(1) for d in kind]
            names = list(product(*dims))
            nz = [i for i, d in enumerate(kind) if d]
            entries = []
            for left, u in zip(names, A, strict=True):
                for right, v in zip(names, B, strict=True):
                    w = copies * inner(u, v)
                    if w:
                        # vectors() orders the two symbol labels in row-major order.
                        indices = tuple(3 * left[i] + right[i] for i in nz)
                        entries.append((indices, w))
            if entries:
                terms.append(([(i, kind[i]) for i in nz], entries))
        return terms

    @lru_cache(maxsize=32000)
    def dot(M, N, L):
        """Inner product for one labelled pivot. L holds its three 3 x 3 layers."""
        s = 0
        for kinds, W in weights(M, N):
            A = [local(L[i], d) for i, d in kinds]
            if len(A) == 2:
                x, y = A
                s += sum(w * x[i] * y[j] for (i, j), w in W)
            elif len(A) == 1:
                s += sum(w * A[0][i] for (i,), w in W)
            elif not A:
                s += W[0][1]
            else:
                x, y, z = A
                s += sum(w * x[i] * y[j] * z[h] for (i, j, h), w in W)
        return s

    @lru_cache(None)
    def selfdot(M):
        return dot(
            M,
            M,
            tuple(
                tuple(M[3 * i + j] if j == h else 0 for j in range(3) for h in range(3))
                for i in range(3)
            ),
        )

    @lru_cache(None)
    def edge(M):
        a, b = margins(M)
        score = 2 * D * (gram(diag(a)) + gram(diag(b))) + 4 * D * (k - 1) * gram(M)
        if a in NEAR and b in NEAR:
            for V in M, transpose(M):
                for ids in IDENTITY, flip(margins(V)[0]):
                    score += selfdot(reorder(reorder_rows(V, ids))[0])
        return score

    def mixed_check():
        # When a type other than 557/566 is present all cross terms vanish.
        # Each edge can then be maximized separately, even if the three
        # maximizing tables could not occur at the same time.
        best = {}
        count = 0
        for u in compositions(8):
            M = tuple(z + 1 for z in u)
            a, b = margins(M)
            if a != tuple(sorted(a)) or b != tuple(sorted(b)):
                continue
            count += 1
            s = edge(M)
            if (a, b) not in best or s > best[a, b]:
                best[a, b] = s
        types = sorted(set(a for a, b in best))
        assert count == 690 and len(types) == 10 and len(best) == 100
        assert all(best[a, b] == best[b, a] for a, b in best)
        vals = [
            best[a, b] + best[b, c] + best[c, a]
            for a, b, c in itertools.combinations_with_replacement(types, 3)
            if not all(t in NEAR for t in (a, b, c))
        ]
        assert len(vals) == 216 and max(vals) < 0
        print("Mixed triples:", len(vals), "type multisets. Maximum bound", max(vals), flush=True)

    mixed_check()

    def score(T):
        w = 0
        for x, y, z in [(9, 3, 1), (3, 1, 9), (1, 9, 3)]:
            A = tuple(
                sum(T[i * x + j * y + h * z] for h in IDENTITY) for i in IDENTITY for j in IDENTITY
            )
            B = tuple(
                sum(T[i * x + j * y + h * z] for j in IDENTITY) for i in IDENTITY for h in IDENTITY
            )
            w += edge(A)
            a = margins(A)[0]
            for P in (IDENTITY, flip(a)):
                M, Q = reorder(reorder_rows(A, P))
                N, R = reorder(reorder_rows(B, P))
                L = tuple(tuple(T[i * x + j * y + h * z] for j in Q for h in R) for i in P)
                w += 2 * (k - 2) * dot(M, N, L)
        return w

    return score


@lru_cache(None)
def layer(n):
    return [(bytes(B), u + v) for B in compositions(n) for u, v in (margins(B),) if all(u + v)]


def labelled(a, b, c):
    # A 3 x 3 matrix for each symbol of the first column.
    final = defaultdict(list)
    for Z, v in layer(a[2]):
        final[v].append(Z)
    for X, u in layer(a[0]):
        left = tuple(x - y for x, y in zip(b + c, u))
        for Y, v in layer(a[1]):
            need = tuple(x - y for x, y in zip(left, v))
            for Z in final.get(need, ()):
                if all(x or y or z for x, y, z in zip(X, Y, Z)):
                    yield X + Y + Z


def symmetries(shapes):
    ix = list(product(IDENTITY, repeat=3))
    for p in itertools.permutations(IDENTITY):
        if [shapes[i] for i in p] != list(shapes):
            continue
        strides = [(9, 3, 1)[i] for i in p]
        for labels in product(*[(IDENTITY, flip(a)) for a in shapes]):
            yield itemgetter(
                *(sum(s * q[j] for s, q, j in zip(strides, labels, coord)) for coord in ix)
            )


def near_check(score, full=False):
    for abc in itertools.combinations_with_replacement(sorted(NEAR), 3):
        ops = list(symmetries(abc))
        seen = set()
        n = count = 0
        upper = None
        for T in labelled(*abc):
            n += 1
            if not full:
                if T in seen:
                    continue
                seen.update(bytes(p(T)) for p in ops)
            count += 1
            s = score(T)
            if type(s) != int or s >= 0:
                raise ValueError((T, s))
            if upper is None or s > upper:
                upper = s
        assert count > 0 and (full or n == len(seen))
        print(
            "Types",
            " ".join("".join(map(str, a)) for a in abc),
            n,
            "labelled,",
            count,
            "checked. Maximum",
            upper,
            flush=True,
        )
        seen.clear()


def upper_check():
    data = (ROOT / "qarena_auto_research-16.json").read_bytes()
    assert (
        hashlib.sha256(data).hexdigest()
        == "f621d7bfa36cc71d9cf02e646683e53ca9b3d681d91f03149551c5384373b6e3"
    )
    r = json.loads(data)["settings"]
    assert len(r) == 18 and all(len(a) == K and set(a) <= set("XYZ") for a in r)
    for i, j in combinations(range(K), 2):
        assert len({(a[i], a[j]) for a in r}) == 9
    print("QArena pcover #16 covers all 11,025 required pairs in 18 settings.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    if sys.argv[1:] not in ([], ["--full"]):
        raise SystemExit("Usage: python -I -B check.py [--full]")
    upper_check()
    doc = json.loads((ROOT / "weights.json").read_text(encoding="ascii"))
    near_check(proof(doc), "--full" in sys.argv)
    print("PASS. All triple scores are negative. See proof.md for the averaging argument.")
