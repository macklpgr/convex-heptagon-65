"""One side of an upper vertex: K six-cups before H.

usage: python3 one_side.py OUTPUT.cnf K R      (K paths, the first R of them with all six points)

What a satisfying assignment would describe: points in order, no six-cap, no convex heptagon, a cap H,u,v
with H<u<v, and K six-cups strictly before H with different first and different last points, where
[x,H,u] is negative for every named point x before H. The formula for K=7, R=6 is unsatisfiable.
The formula for K=7, R=7 contains more clauses. It is a second run, not a separate step of the proof.

The points of path h are s,b,c,d,p,e. The paths are numbered by p, which also sorts the e. For h>=R the
points s and b are not named. Names may stand for the same point unless a clause says otherwise.

Order, signs, ranks, chains and equal names are treated as in ../special3.py. The rest are the facts about
this configuration. The seven-cup, a cup and a cap with common ends and
9 points together, and the six-cap are excluded through the limits on the ranks and through `span`.
Literals: 1 is true, -1 is false, and the first clause is the unit clause 1.
"""
from functools import lru_cache
from itertools import combinations
import sys


def formula(K, R, stream):
    assert 1 <= R <= K <= 12
    paths = range(K)
    path_of = []                                    # bit of the path for s,b,c,d; 0 for all other names

    def name(t=-1):
        path_of.append(1 << t if t >= 0 else 0)
        return len(path_of) - 1
    S, B, C, D = [], [], [], []
    for h in paths:
        for row, named in ((S, h < R), (B, h < R), (C, True), (D, True)):
            row.append(name(h) if named else None)
    P = [name() for _ in paths]
    E = [name() for _ in paths]
    H = name()
    u, v = right = [name(), name()]
    N = range(len(path_of))
    cups = [[q for q in c if q is not None] for c in zip(S, B, C, D, P, E)]
    top = 1
    stream([1])

    def var():
        nonlocal top
        top += 1
        return top

    def add(*w):
        if 1 not in w:
            stream([x for x in w if x != -1])

    # Order. lt[i][k] is 1, -1 or a variable.
    lt = [[0] * len(N) for _ in N]
    for x in N:
        if x < H: lt[x][H] = 1
        if x > H: lt[H][x] = 1
    for row in [P, E, *cups, right]:
        for i, k in combinations(row, 2): lt[i][k] = 1
    for k in N:
        for i in N:
            if lt[i][k]:
                for t in N:
                    if lt[k][t]: lt[i][t] = 1
    for i in N:
        assert not lt[i][i]
        lt[i][i] = -1
        for k in N:
            if lt[i][k] == 0: lt[i][k] = -1 if lt[k][i] == 1 else var()
    for i, k in combinations(N, 2): add(-lt[i][k], -lt[k][i])
    for i in N:
        for k in N:
            if lt[i][k] != -1:
                for t in N: add(-lt[i][k], lt[i][t], lt[t][k])

    def differ(x, y): add(lt[x][y], lt[y][x])
    for x in P:                                     # a p never ends a six-cup
        for y in E: differ(x, y)
    starts = [x for x in S if x is not None]
    for x, y in combinations(starts, 2): differ(x, y)

    # Signs, true for a cup, and ranks: longest cup or cap with the edge i,j as last (I, X) or first (O, Y) edge.
    turn = {q: var() for q in combinations(N, 3)}

    def sig(i, j, k): return turn[tuple(sorted((i, j, k)))]

    @lru_cache(None)
    def rank(i, j, s, k, first):
        if k > (5 if s == 1 else 4) or lt[i][j] == -1: return -1
        if k == 1: return lt[i][j]
        t = var()
        add(-t, rank(i, j, s, k - 1, first))
        return t

    def I(i, j, k, s=1): return rank(i, j, s, k, 0)     # cup of at least k edges ends with i,j
    def O(i, j, k, s=1): return rank(i, j, s, k, 1)     # cup of at least k edges begins with i,j
    def X(i, j, k): return I(i, j, k, -1)               # the same for caps
    def Y(i, j, k): return O(i, j, k, -1)

    @lru_cache(None)
    def path(i, j, k, s, points): return var()          # chain from i that ends with j,k

    @lru_cache(None)
    def span(i, j, s, points): return var()             # chain from i to j

    for i in N:
        for j in N:
            e = lt[i][j]
            if e == -1: continue
            for s, h in ((1, 5), (-1, 4)):
                for k in range(2, h + 1): add(-I(i, j, k, s), -O(i, j, h + 2 - k, s))
            if i < H and j > H: add(-sig(i, H, j))
            if i == H and j > H:                        # p,e,H,j is a cap
                add(X(i, j, 3))
                add(-Y(i, j, 3))
            if i < H and j == H: add(-e, Y(i, j, 3))    # i,H,u,v is a cap
            elif i < H and j < H: add(-e, sig(i, j, H), Y(i, j, 4))
            for k in N:
                d = lt[j][k]
                if d == -1 or lt[i][k] == -1: continue
                t = sig(i, j, k)
                for s, h in ((1, 5), (-1, 4)):
                    b = t * s
                    for z in range(1, h + 1):
                        add(-b, -I(i, j, z, s), -d, I(j, k, z + 1, s))
                        add(-b, -O(j, k, z, s), -e, O(i, j, z + 1, s))
                        if z > 1:
                            add(-b, -I(i, j, z, s), -d, I(i, k, z, s))
                            add(b, -I(i, k, z, s), -e, -d, I(i, j, z, s))
                            add(-b, -O(j, k, z, s), -e, O(i, k, z, s))
                            add(b, -O(i, k, z, s), -e, -d, O(j, k, z, s))
                add(-e, -d, -span(i, k, 1, 6), t)
                for s in (1, -1):
                    add(-path(i, j, k, s, 4), span(i, k, s, 4))
                    add(-path(i, j, k, s, 4), I(j, k, 3, s))
                    add(-path(i, j, k, s, 5), -span(i, k, -s, 4))
                add(-path(i, j, k, 1, 5), I(j, k, 4))
                # Four-point rule. Left out if the names s,b,c,d of three or more paths occur.
                for l in N:
                    f = lt[k][l]
                    if f == -1 or lt[i][l] == -1 or lt[j][l] == -1: continue
                    if bin(path_of[i] | path_of[j] | path_of[k] | path_of[l]).count("1") > 2: continue
                    q = sig(j, k, l)
                    for s in (1, -1):
                        y = sig(i, j, l)
                        w = sig(i, k, l)
                        add(-e, -d, -f, -s * t, s * y, -s * w)
                        add(-e, -d, -f, -s * t, s * w, -s * q)
                        add(-e, -d, -f, -s * t, -s * q, path(i, k, l, s, 4))
                        add(-path(i, j, k, s, 4), -f, -s * q, path(i, k, l, s, 5))
                    add(-path(i, j, k, 1, 5), -f, -q, span(i, l, 1, 6))

    # Names of the same point have the same signs and ranks.
    for i, j in combinations(N, 2):
        if 1 in (lt[i][j], lt[j][i]): continue

        def same(a, b):
            add(lt[i][j], lt[j][i], -a, b)
            add(lt[i][j], lt[j][i], a, -b)
        for k in N:
            for s in (1, -1):
                for z in range(2, 6):
                    for r in (I, O):
                        same(r(i, k, z, s), r(j, k, z, s))
                        same(r(k, i, z, s), r(k, j, z, s))
            if k in (i, j): continue
            for l in range(k + 1, len(N)):
                if l not in (i, j): same(sig(i, k, l), sig(j, k, l))

    # The cap H,u,v and the hypothesis on the points before H.
    add(-sig(H, u, v))
    for i in range(H):
        add(-I(i, H, 5), X(H, u, 3))
        add(-sig(i, H, u))
        add(-sig(i, H, v))

    # A point p: p,e,H,u,v is a cap of five points.
    for p in P:
        for x in N:
            add(-I(x, p, 5))
            add(-lt[x][p], O(x, p, 2))
            add(-lt[p][x], X(p, x, 2), I(p, x, 5))
            if x in P: add(-Y(p, x, 4))
            if x < H and lt[p][x] != -1:
                t = sig(p, x, H)
                add(-lt[p][x], t, I(p, x, 5))
                add(-lt[p][x], -t, X(p, x, 2))

    # A point e ends a six-cup, a point s starts one; neither chain can be made longer.
    for x in N:
        for e in E:
            if x < H and lt[e][x] != -1:
                add(-lt[e][x], sig(e, x, H))
                add(-I(e, x, 5))
            add(-lt[e][x], X(e, x, 2))
            add(-Y(e, x, 4))
            add(-lt[x][e], O(x, e, 2), Y(x, e, 4))
        for s in starts:
            add(-X(x, s, 4))
            add(-lt[x][s], Y(x, s, 2))

    # The paths.
    for h in paths:
        s, b, c, d, p, e = S[h], B[h], C[h], D[h], P[h], E[h]
        for q in combinations(cups[h], 3): add(sig(*q))
        for g in range(h):                              # p and e are sorted together
            add(sig(P[g], p, H))
            add(-lt[p][E[g]], -sig(p, E[g], H))
        add(I(p, e, 5))
        add(Y(p, e, 4))
        add(-sig(p, e, H))
        add(I(d, p, 4))
        for x in N:
            add(X(d, p, 2), -I(x, d, 4))
            if x > H: add(-sig(d, p, x))
            if x < H and lt[p][x] != -1: add(-lt[p][x], -sig(p, x, H), -sig(d, p, x))
        for g in range(h):                              # two such paths do not share d
            add(X(d, p, 2), X(D[g], P[g], 2), lt[D[g]][d], lt[d][D[g]])
        add(I(c, d, 3))
        for x in N: add(X(c, d, 2), -I(x, c, 3))
        for g in range(h):                              # nor c; at a shared d one cross turn is negative
            a, w = C[g], D[g]
            add(X(c, d, 2), X(a, w, 2), lt[c][a], lt[a][c])
            add(lt[d][w], lt[w][d], -sig(c, d, P[g]), -sig(a, w, p))
        if s is None: continue
        add(I(b, c, 2))
        add(O(b, c, 4))
        add(O(s, b, 5))
        for g in paths:                                 # at a shared b one cross turn is negative
            if g != h and B[g] is not None:
                add(lt[b][B[g]], lt[B[g]][b], -sig(s, b, C[g]), -sig(S[g], B[g], c))
        for y in range(H):                              # if [p,y,H] is negative, y ends a six-cup from s
            if lt[p][y] == -1: continue
            for x in range(H):
                if s != y and lt[s][x] != -1 and lt[x][y] != -1:
                    add(-lt[p][y], sig(p, y, H), -lt[s][x], -lt[x][y], sig(s, x, y))
    return top


def write(out, K, R):
    count = 0

    def stream(c):
        nonlocal count
        count += 1
        f.write(" ".join(map(str, c)) + " 0\n")
    with open(out, "w") as f:
        f.write(f"p cnf {0:16} {0:16}\n")
        top = formula(K, R, stream)
        f.seek(0)
        f.write(f"p cnf {top:16} {count:16}\n")


if __name__ == "__main__":
    write(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
