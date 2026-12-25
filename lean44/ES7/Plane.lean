module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
/-!
Finite sets of reals with a sign on every triple. There is no plane here: the reals only give the order of the names.

The other files of this folder were written for a set `S` of points of the plane and speak of `Point`, `Frame S`,
`GeneralPosition S` and `HasHeptagon S`. The names stay, so that those files need no change, but they carry no content:
`S` is not used in any field of `Frame`, `GeneralPosition S` is `True` and `HasHeptagon S` is `False`.
What the plane gave before is now the four fields `packet`, `cup`, `cap` and `poly` of `Frame`.
-/
noncomputable section
namespace ES7
open Finset

/-- Only a name, see the head of this file. -/
abbrev Point := ℝ × ℝ

/-- Empty condition, see the head of this file. -/
def GeneralPosition (_ : Finset Point) : Prop := True
/-- Never true, see the head of this file. `¬ HasHeptagon S` is therefore no assumption. -/
def HasHeptagon (_ : Finset Point) : Prop := False

/-- All triples of `T`, in increasing order, have sign `c`: a cup for `true`, a cap for `false`. -/
def Mono (signOf : ℝ → ℝ → ℝ → Bool) (c : Bool) (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → signOf x y z = c

/-- `a` is the first and `b` the last element of `T`. -/
def Span (T : Finset ℝ) (a b : ℝ) : Prop := a ∈ T ∧ b ∈ T ∧ ∀ x ∈ T, a ≤ x ∧ x ≤ b

/-- A finite set `Q` of reals with a sign on every triple: the four-point rule and the bans, nothing else.
`packet` says that `abd, abe, ade, bde` have at most one change of sign. -/
structure Frame (S : Finset Point) where
  Q : Finset ℝ
  signOf : ℝ → ℝ → ℝ → Bool
  packet : ∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ e ∈ Q, a < b → b < d → d < e →
    ¬ (signOf a b d ≠ signOf a b e ∧ signOf a b e ≠ signOf a d e) ∧
    ¬ (signOf a b d ≠ signOf a b e ∧ signOf a d e ≠ signOf b d e) ∧
    ¬ (signOf a b e ≠ signOf a d e ∧ signOf a d e ≠ signOf b d e)
  cup : ∀ T ⊆ Q, Mono signOf true T → T.card ≤ 6
  cap : ∀ T ⊆ Q, Mono signOf false T → T.card ≤ 5
  poly : ∀ T ⊆ Q, ∀ U ⊆ Q, ∀ a b c, a < b → Span T a b → Span U a b →
    Mono signOf c T → Mono signOf (!c) U → T.card + U.card ≤ 8

end ES7
