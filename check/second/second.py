"""A second encoding of the new formulas, on top of enc.py. It shares no code with ../new.

usage: python3 second.py NAME OUTPUT.cnf

  one-side-7      seven six-cups strictly before H, a cap H,u,v, [x,H,u] negative       unsatisfiable
  positive-3-3    3 left and 3 right paths, second digits of the end labels positive     unsatisfiable
  positive-4-2    4 left and 2 right paths, the same                                     unsatisfiable
  any-5-2         5 left and 2 right paths, any end labels                               unsatisfiable
  one-side-6      control: six six-cups before H instead of seven                        satisfiable
  any-4-2         control: positive-4-2 without the condition on the labels              satisfiable

A model of a control is not a set of points. It only shows that the clauses do not contradict each other
as soon as one path or one condition is missing.
"""
import itertools
import sys
from enc import Enc


class Configuration:
    """Names, facts about their order, and clauses to be added once the encoder has made its variables."""

    def __init__(self, positive):
        self.positive, self.size = positive, 0
        self.before, self.different, self.cups = [], [], []
        self.starts, self.ends, self.later = [], [], []

    def name(self):
        self.size += 1
        return self.size - 1

    def six(self, v):
        """v is a six-cup, in this order."""
        self.before += list(zip(v, v[1:]))
        self.cups += itertools.combinations(v, 3)
        self.starts.append(v[0])
        self.ends.append(v[5])
        self.later.append(lambda E: E.add(E.u5[v[0]][v[5]]))

    def build(self):
        E = Enc(self.size, self.before, [], self.different)
        for t in self.cups: E.add(E.P(*t))
        for a in set(self.starts):
            E.add(E.Out[a][5][1])
            if self.positive: E.add(E.In[a][2][1])
        for a in set(self.ends):
            E.add(E.In[a][5][1])
            if self.positive: E.add(E.Out[a][2][1])
        for g in self.later: g(E)
        return E


def one_side(k):
    c = Configuration(positive=False)
    paths = [[c.name() for _ in range(6)] for _ in range(k)]
    H, u, v = c.name(), c.name(), c.name()
    for p in paths: c.six(p)
    left = sum(paths, [])
    c.before += [(i, H) for i in left] + [(H, u), (u, v)]
    for a, b in itertools.combinations(paths, 2):
        c.before += [(a[4], b[4]), (a[5], b[5])]           # numbered by the fifth points, which also sorts the ends
        c.different.append((a[0], b[0]))

        def cross(E, a=a, b=b):                            # at a shared point one cross turn is negative
            for m in range(1, 5):
                E.add(E.lt[a[m]][b[m]], E.lt[b[m]][a[m]], E.N(a[m-1], a[m], b[m+1]), E.N(b[m-1], b[m], a[m+1]))
        c.later.append(cross)

    def pivot(E):
        E.add(E.N(H, u, v))
        for a in left: E.add(E.N(a, H, u))
    c.later.append(pivot)
    return c


def two_sides(k, l, positive):
    c = Configuration(positive)
    H = c.name()
    left = [[c.name() for _ in range(6)] for _ in range(k)]
    right = [[c.name() for _ in range(6)] for _ in range(l)]
    for p in left + right: c.six(p)
    for side, X in ((left, "In"), ([p[::-1] for p in right], "Out")):      # six points from the outside towards H
        is_left = X == "In"
        for i in range(len(side)):
            for j in range(i):
                u, v = side[j], side[i]                    # numbered by the outer end, u is the outer one
                c.before.append((u[0], v[0]) if is_left else (v[0], u[0]))
                c.different += [(u[5], v[5]), (u[4], v[4])]

                def pair(E, u=u, v=v, is_left=is_left, X=X):
                    before = (lambda s, t: E.lt[s][t]) if is_left else (lambda s, t: E.lt[t][s])
                    N = E.N if is_left else (lambda s, t, w: E.N(w, t, s))
                    X = getattr(E, X)
                    E.add(-before(u[4], v[4]), before(u[5], v[5]))         # last pairs are sorted together
                    E.add(before(u[4], v[4]), -before(u[5], v[5]))
                    E.add(-X[u[0]][1][3], -X[v[0]][1][3], before(u[1], v[1]))      # so are high first pairs
                    for m in range(1, 5):                  # at a shared point one cross turn is negative
                        E.add(E.lt[u[m]][v[m]], E.lt[v[m]][u[m]], N(u[m-1], u[m], v[m+1]), N(v[m-1], v[m], u[m+1]))
                c.later.append(pair)
    c.before += [(i, H) for p in left for i in p] + [(H, i) for p in right for i in p]

    def corner(E):
        points = [i for p in left + right for i in p]
        for i in points:                                   # H is an upper vertex
            for j in points:
                if i != j and E.lt[i][H] != -1 and E.lt[H][j] != -1:
                    E.add(-E.lt[i][H], -E.lt[H][j], E.N(i, H, j))
        # Names for the positive labels at the ends. They are definitions, and they carry one fact:
        # between two starts (or two ends) with equal positive labels the cup rank is at least 3.
        for X, rank, role in ((E.In, E.I, [p[0] for p in left + right]), (E.Out, E.O, [p[5] for p in left + right])):
            rows = []
            for x in role:
                row = []
                for label in E.LABS:
                    t, conditions = E.new(), E.is_lab(X, x, label)
                    row.append(t)
                    for z in conditions: E.add(-t, z)
                    E.add(t, *[-z for z in conditions])
                rows.append(row)
            for t in range(6):
                m = E.new()
                for r in rows: E.add(-r[t], m)
                E.add(-m, *[r[t] for r in rows])
            for i in range(len(role)):
                for j in range(i):
                    for t in range(6):
                        for a, b in ((role[i], role[j]), (role[j], role[i])):
                            E.add(-rows[i][t], -rows[j][t], -E.lt[a][b], rank[a][b][3])
    c.later.append(corner)
    return c


FORMULAS = {
    "one-side-7": lambda: one_side(7),
    "positive-3-3": lambda: two_sides(3, 3, True),
    "positive-4-2": lambda: two_sides(4, 2, True),
    "any-5-2": lambda: two_sides(5, 2, False),
    "one-side-6": lambda: one_side(6),
    "any-4-2": lambda: two_sides(4, 2, False),
}

if __name__ == "__main__":
    FORMULAS[sys.argv[1]]().build().write(sys.argv[2])
