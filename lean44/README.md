# At most 44 elements, for signed orders

A Lean 4 proof of the bound 44 without a plane. The proof for 65 points needs it for orders that were changed by hand and
need not come from points.

**Theorem** (`ES7.SignedOrder.card_le_44`). Let K be a finite set of reals with a sign on every triple, such that

- **S1**: for i < j < k < l the signs of ijk, ijl, ikl, jkl change at most once;
- **S2**: no six elements have only triples of one sign (no 6-cup, no 6-cap);
- **S3**: no cup and cap have the same first element, the same last element and nine elements in total. The two common ends
  count twice, so these are seven different elements.

If 62 propositional formulas are unsatisfiable, K has at most 44 elements.

Only the order of the reals matters. `ES7.Published.abstract44` is the same theorem with S1 written out as three
conditions and the formulas in three groups.

## Build it

Install [elan](https://github.com/leanprover/elan). Then, in this folder:

```sh
lake exe cache get              # Mathlib v4.37.1, prebuilt
lake build
lake env lean CheckAxioms.lean  # prints both statements and their axioms
```

Both theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no
`native_decide`.

## What Lean does not check

- **That the 62 formulas are unsatisfiable.** This is a hypothesis. A SAT solver found it; the README of the repository
  says what was run. `formulas` in [SignedOrder.lean](SignedOrder.lean) lists the 62, and `formulas_iff` proves that the
  list says the same as the three groups.
- **That the solver's files are these formulas.** The seven files that define them (`Sym`, `GenM`, `GenA`, `GenD`, `GenF`,
  `GenR`, `GenT`) are byte-identical to those in [check/bound44](../check/bound44), which write the files for the solver.

## Is there a hidden plane?

No. The theorem mentions only K and the signs. Inside the proof the names `Frame S`, `GeneralPosition S` and
`HasHeptagon S` remain from the version for points, but `S` is used nowhere, `GeneralPosition` is `True` and `HasHeptagon`
is `False` (see [ES7/Plane.lean](ES7/Plane.lean)).

The conditions do not contradict each other. SignedOrder.lean ends with an example of five elements.

## Origin

The proof is by Ali Uyar and Carlos Rey González, for points of the plane. [NOTICE](NOTICE) lists every file, where it is
from and what was changed. The changes were written by AI systems. **No person has checked them in detail.**
