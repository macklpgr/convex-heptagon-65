module

public import ES7.Chains

/-! The three bounds that came from convex polygons. Here they are fields of `Frame`. -/

@[expose] public section
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b : ℝ}

theorem single_bound (_ : ¬ HasHeptagon S) (sub : T ⊆ F.Q)
    (hc : F.chain c T) : T.card ≤ 6 := by
  cases c
  · exact (F.cap T sub hc).trans (by omega)
  exact F.cup T sub hc

theorem cap_bound (_ : ¬ HasHeptagon S) (sub : T ⊆ F.Q)
    (hc : F.chain false T) : T.card ≤ 5 := F.cap T sub hc

theorem polygon_bound (_ : ¬ HasHeptagon S) (sub : T ⊆ F.Q) (sub' : U ⊆ F.Q)
    (tt : Between T a b) (uu : Between U a b) (hc : F.chain c T) (hd : F.chain (!c) U)
    (ab : a < b) : T.card + U.card ≤ 8 := F.poly T sub U sub' a b c ab tt uu hc hd

end ES7.Frame
