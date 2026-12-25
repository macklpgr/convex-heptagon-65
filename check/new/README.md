# The four new formulas

Each formula describes a configuration. It is unsatisfiable, so the configuration does not exist. The notation (ranks, end labels, strict paths, the vertex H) is that of [the proof](../proof.md) and [the clauses](../assignment.md) for the 168 formulas.

| name | configuration | what follows |
|---|---|---|
| M1 | H < u < v is a cap, and [x,H,u] is negative for every point x of a set before H. Seven six-cups in this set with different starts and different ends. | Six points meet all six-cups in the set. |
| M2a | An upper vertex H, three strict paths on the left and three on the right, second digits of all end labels positive. | With M2b and row `D 0510F+` of the 168: the two sides together need at most five points. |
| M2b | The same with four paths on the left and two on the right. | |
| M3 | An upper vertex H, five strict paths on the left and two on the right, any end labels. | If one side needs five points, one point is enough for the other. |

`M1x` in the ledger names all six points on all seven paths. It contains M1 and is only a second run.

## M1: [one_side.py](one_side.py)

If six points were not enough, the network in [the proof](../proof.md) would give seven paths s,b,c,d,p,e with different s, different e, and a negative cross turn wherever two paths share a point in the same position. The clauses use these facts:

- [p,e,H] is negative, otherwise there is a seven-cup. So p,e,H,u,v is a cap of five points. Then [x,p,e] is positive for all x < p, no p ends a six-cup, and two paths never share p.
- If x < y < H and [x,y,H] is negative, then x,y,H,u,v is a cap of five points, and every earlier point turns positively into x,y.
- [x,y,H] is positive exactly when the slope to H increases from x to y. So the points p and the points e can be sorted together, by exchanging last pairs.
- [d,p,u] and [d,p,v] are negative. Otherwise s,b,c,d,p,u is a six-cup with H above its chord, which gives a convex heptagon.
- If the longest cap ending with d,p is d,p itself, two such paths cannot share d. The same holds for c,d at c.
- Limits on the ranks because no chain at an s or e can be made longer.

Not in the formula: that H starts a six-cup, the edge fact, and the sorting of high first pairs. Clauses about four points from three or more different beginnings s,b,c,d are left out. That only makes the formula weaker.

## M2a, M2b, M3: [two_sides.cpp](two_sides.cpp)

This is [cover22.cpp](../cover22.cpp), which writes 26 of the 168 formulas, with a switch as first argument.

| switch | clauses left out | used for |
|---|---|---|
| `as-cover22` | none, the output is the file that `cover22.cpp` writes | test |
| `no-budget` | the limit on the number of different end labels | M2a, M2b |
| `any-labels` | that limit, and the clause that every end label has a positive second digit | M3 |

`diff ../cover22.cpp two_sides.cpp` shows every change. The ledger row `as-cover22` writes `D 0510F+` with the changed program and must give the hash that [ledger.tsv](../ledger.tsv) has for it.

For M2a and M2b the reasons for the clauses are those in [strict.md](../details/strict.md) without the label budget. For M3 two things are different. An end label can have second digit 0, and the program calls two labels equal only if they are equal and have a positive second digit.

## What is not written down yet

There is no single text that goes through every clause of these four formulas and proves it. In particular, `strict.md` was written for labels with positive second digit. AI readers found no other clause that needs this, but that is a reading, not a printed proof.
