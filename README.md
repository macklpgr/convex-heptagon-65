# 65 points force a convex heptagon

**No person has checked the proof, and it has not been peer reviewed.** AI systems found it and checked it. If you find a mistake, please open an issue.

> **Theorem.** Every set of 65 points in the plane, no three on a line, contains the vertices of a convex heptagon.

The conjectured answer is 33. This improves the bound of [66](https://github.com/macklpgr/convex-heptagon-66).

- [The paper](paper/main.pdf) ([source](paper/main.tex)) has the written proof. It is also on [Hexagon](https://hexagonmath.org/2612.07931).
- [check](check) has the programs that write the formulas and check them.
- [lean44](lean44) has a Lean proof of one step, the bound 44 for orders that need not come from points. Wilhelm Klopp's [Lean proofs](https://github.com/macklpgr/convex-heptagon-lean) have the same step in a port of its own, `Heptagon.kept44_abstract`, and the theorem behind the 168 formulas.

## What is here

The proof needs 168 + 4 + 62 formulas to be unsatisfiable.

| formulas | what they are for | where |
|---|---|---|
| 168 | 21 points meet all six-cups, from the paper for 66 | the files directly in [check](check), unchanged, with [ledger.tsv](check/ledger.tsv) |
| 4, new: M1, M2a, M2b, M3 | how many points the two sides of an upper vertex need | [check/new](check/new), [what they say](check/new/README.md) |
| 62 | a set without six-cups, six-caps and convex heptagons has at most 44 points (61 are by [Carlos Rey González](https://github.com/3A-MES/convex-heptagon-69), one by [Ali Uyar](https://github.com/aliuyar1234/verified-math-bounds)) | [check/bound44](check/bound44) |

[ledger65.tsv](check/ledger65.tsv) has the hash of every formula in the last two lines of this table. It also has:

- a second encoding of the four new formulas, in [check/second](check/second), which shares no code with the first
- six controls. There one path or one condition is missing, and the formula must be satisfiable.

The three formulas of the paper for 67 are not needed for 65. Their two programs, `two.cpp` and `weak.cpp`, are here because `replay.py` is the unchanged file of the 66 repository.

## Check it yourself

You need Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1. For the 62 formulas you also need [Lean](https://github.com/leanprover/elan) 4.37.1, without Mathlib.

```sh
cd check
python3 replay65.py                  # the new formulas, the second encoding and the controls
python3 replay65.py --hash bound44   # writes the 62 formulas and compares the hashes, no solving
python3 replay65.py S23_3 S20_0      # solves single formulas by name
python3 damage.py                    # damages a certificate in many ways, each must be rejected
python3 replay.py chord three        # 13 formulas from the papers for 66 and 67
python3 replay.py                    # all 168, takes hours
```

For each formula the script writes the file, compares its SHA-256 with the ledger, solves it, and replays the certificate with [es7.py](check/es7.py). That program does not trust the solver. For a satisfiable control the script tests the model against every clause. All large files are temporary and are deleted. One run can need a few gigabytes.

## What was run for this folder

On 25 December 2026, on one computer, from a clean copy of this folder:

| what | result |
|---|---|
| M1, M2a, M2b, M3, and the second run M1x | equal hashes, unsatisfiable, certificates accepted |
| `cover22.cpp` against the changed program, row `D 0510F+` | equal hash, unsatisfiable, certificate accepted |
| second encoding of the four | equal hashes, unsatisfiable, certificates accepted |
| six controls | satisfiable, each model satisfies every clause |
| the 62 formulas for 44: written | all 62 hashes equal those in the ledger |
| the 62 formulas for 44: solved | **only four small ones**: Y0_12, S20_0, S23_3, M23_3. Certificates accepted. The other 58 were not solved here. |
| the 168 formulas | **only eight**, one from each group, chosen at random. Equal hashes, unsatisfiable, certificates accepted. The other 160 were not run here. |
| damaged certificates | every one rejected: 80 cases for M2a and 400 for S20_0 (a step left out, a literal flipped, a reason left out, an input clause replaced by "1 or not 1"), and a certificate without its last step |

The eight are `chord 1463`, `split21 I 21415b+df`, `special3 4 0 199495`, `stage b2361`, `isolated 2 0 1 3 447`, `lower 54614672353`, `isolated 1 3 5 5 67310632383` and `ends21 W D45612545`.

The new formulas, the second encoding and the controls together took about six minutes with three workers. The 62 formulas range from less than a second to many hours each, and M23_8 to M23_11 are the longest. The paper for 66 reports full runs of the 168 and the 62 by AI agents of its authors. They were not repeated here.

The hashes of the 61 formulas of Rey González are recorded in our ledger as the published ones. We did not look them up again for this folder. What was tested here is that the Lean definitions give files with these hashes. For T24, Ali Uyar's own Python generator also gave the same file. The hashes of the controls were recorded today, so there an equal hash says nothing about an earlier run.

## What this does not show

- **That the clauses are true.** The programs show that the files are unsatisfiable. That a counterexample would satisfy every clause is an argument on paper. For the 168 it is in [assignment.md](check/assignment.md). For the four new formulas it is in the [paper](paper/main.pdf), with [short reasons](check/new/README.md) here.
- **The rest of the proof.** The step from the formulas to 65 is a long written argument in the [paper](paper/main.pdf). No program checks it as a whole.
- **That the 62 formulas are unsatisfiable, in Lean.** The proof uses the bound 44 also for orders that need not come from points in the plane. [lean44](lean44) proves this version in Lean 4, but it assumes that the 62 formulas are unsatisfiable. That part rests on the solver and the replayed certificates.
- **Independence.** All runs use the same solver and the same replay program. The second encoding was written by an AI system from the same description of the paths, so it can share a mistake in that description.

## Licence

The code is under the [MIT licence](LICENSE). See [NOTICE](check/bound44/NOTICE) for the origin of the files in `check/bound44`.
