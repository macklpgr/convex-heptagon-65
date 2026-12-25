import Published

/-!
# The bound 44 in the words of a signed order

The theorem `ES7.Published.abstract44` again, with
* one list of the 62 formulas instead of three hypotheses, and a proof that it has 62 entries;
* the four-point rule as "at most one change of sign";
* the two bans for exactly six and exactly nine points.

At the end there is an example that satisfies all conditions.
-/

namespace ES7.SignedOrder
open Finset

/-- The eight formulas that do not belong to a longer family: T24, Y12, S20, AB and the four of `GenD`. -/
def single : List Prop :=
  [Sym.Unsat GenT.blocks,
   Sym.Unsat (GenA.blocks ⟨false, 12⟩),
   Sym.Unsat (GenM.blocks ⟨.S, 20, 0⟩),
   Sym.Unsat (GenF.blocks ⟨0, 0, 0, 0, 0, false, false, false, 19, 10, true, 0⟩),
   Sym.Unsat (GenD.blocks ⟨11, 12, true⟩), Sym.Unsat (GenD.blocks ⟨11, 12, false⟩),
   Sym.Unsat (GenD.blocks ⟨12, 11, true⟩), Sym.Unsat (GenD.blocks ⟨12, 11, false⟩)]

/-- The pairs (high points, marks) of the 12 formulas for marks. -/
abbrev marksRows : List (ℕ × ℕ) :=
  [(3, 4), (4, 4), (5, 4), (3, 5), (4, 5), (5, 5), (6, 5), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6)]

/-- The pairs (high points, marks) of the 22 formulas of Case F. -/
abbrev caseRows : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (5, 3), (6, 3), (6, 4), (7, 3), (7, 4), (7, 5), (8, 4), (8, 5),
    (8, 6), (9, 4), (9, 5), (9, 6), (10, 5), (10, 6), (11, 5), (11, 6)]

theorem mem_marksRows : ∀ (h : Fin 12) (m : Fin 7), 4 ≤ m.val → 3 ≤ h.val → h.val ≤ m.val + 1 →
    (h.val, m.val) ∈ marksRows := by decide

theorem of_mem_marksRows : ∀ x ∈ marksRows, 4 ≤ x.2 ∧ x.2 ≤ 6 ∧ 3 ≤ x.1 ∧ x.1 ≤ x.2 + 1 := by decide

theorem mem_caseRows : ∀ (h : Fin 12) (a : Fin 7), 1 ≤ a.val → 3 ≤ h.val → h.val ≤ 2 * a.val + 1 →
    (a.val ≤ 3 ∨ a.val + 2 ≤ h.val) → (h.val, a.val) ∈ caseRows := by decide

theorem of_mem_caseRows : ∀ x ∈ caseRows, 1 ≤ x.2 ∧ x.2 ≤ 6 ∧ 3 ≤ x.1 ∧ x.1 ≤ 11 ∧ x.1 ≤ 2 * x.2 + 1 ∧
    (x.2 ≤ 3 ∨ x.2 + 2 ≤ x.1) := by decide

/-- For each of the 62 formulas the statement that it is unsatisfiable. -/
def formulas : List Prop :=
  single ++
  [3, 4].map (fun h => Sym.Unsat (GenF.blocks ⟨h, 0, 4, 0, 0, false, false, false, 23, 4, false, 0⟩)) ++
  [3, 4, 5, 6, 7, 8, 9, 10, 11].map (fun h => Sym.Unsat (GenM.blocks ⟨.S, 23, h⟩)) ++
  [3, 4, 5, 6, 7, 8, 9, 10, 11].map (fun h => Sym.Unsat (GenM.blocks ⟨.M, 23, h⟩)) ++
  marksRows.map
    (fun (h, m) => Sym.Unsat (GenR.blocks ⟨h, m, 0, 0, 0, false, false, false, 23, 4, false, 0⟩)) ++
  caseRows.map
    (fun (h, a) => Sym.Unsat
      (GenR.blocks ⟨h, a, 0, max (h - 1 - a) 1, 4, true, true, false, 23, 4, false, antesF h a⟩))

theorem formulas_length : formulas.length = 62 := rfl

/-- The list says neither more nor less than the three hypotheses of `abstract44`. -/
theorem formulas_iff : (∀ p ∈ formulas, p) ↔ T24Unsat ∧ Same23Unsat ∧ Formulas69 := by
  constructor
  · intro H
    simp only [formulas, List.forall_mem_append, List.forall_mem_map] at H
    obtain ⟨⟨⟨⟨⟨e, v⟩, s⟩, m⟩, k⟩, r⟩ := H
    simp only [single, List.forall_mem_cons] at e
    obtain ⟨t, y, s20, ab, d1, d2, d3, d4, -⟩ := e
    refine ⟨t, ⟨?_, y⟩, ⟨?_, ?_, ?_, ?_, s20, ab, ?_, ?_⟩⟩
    · intro h h3 h11
      exact s h (by simp; omega)
    · intro h m m4 m6 h3 hm
      exact k (h, m) (mem_marksRows ⟨h, by omega⟩ ⟨m, by omega⟩ m4 h3 hm)
    · intro h h3 h4
      exact v h (by simp; omega)
    · intro h a a1 a6 h3 h11 h2 ha
      exact r (h, a) (mem_caseRows ⟨h, by omega⟩ ⟨a, by omega⟩ a1 h3 h2 ha)
    · intro h h3 h11
      exact m h (by simp; omega)
    · rintro (_ | _)
      exacts [d2, d1]
    · rintro (_ | _)
      exacts [d4, d3]
  · rintro ⟨t, s, f⟩
    simp only [formulas, List.forall_mem_append, List.forall_mem_map]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [single, List.forall_mem_cons]
      exact ⟨t, s.y, f.s20, f.ab, f.d11 _, f.d11 _, f.d12 _, f.d12 _, by simp⟩
    · intro h hh
      exact f.vm h (by simp at hh; omega) (by simp at hh; omega)
    · intro h hh
      exact s.s h (by simp at hh; omega) (by simp at hh; omega)
    · intro h hh
      exact f.m23 h (by simp at hh; omega) (by simp at hh; omega)
    · rintro ⟨h, m⟩ hh
      obtain ⟨h1, h2, h3, h4⟩ := of_mem_marksRows _ hh
      exact f.marks h m h1 h2 h3 h4
    · rintro ⟨h, a⟩ hh
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_mem_caseRows _ hh
      exact f.f h a h1 h2 h3 h4 h5 h6

/-- The number of changes of sign in the sequence `p, q, r, t`. -/
def signChanges (p q r t : Bool) : ℕ := (p ^^ q).toNat + (q ^^ r).toNat + (r ^^ t).toNat

/-- **The bound 44 for signed orders.** Let `K` be a finite set of reals with a sign on every triple.
* `S1`: for `i < j < k < l` the signs of `ijk, ijl, ikl, jkl` change at most once.
* `S2`: no six elements have only triples of one sign.
* `S3`: no `T` with only positive triples and `U` with only negative triples have the same first and the same last
  element and nine elements in total, where the common ends count twice.

If the 62 formulas are unsatisfiable, `K` has at most 44 elements. -/
theorem card_le_44 (unsat : ∀ p ∈ formulas, p) (K : Finset ℝ) (s : ℝ → ℝ → ℝ → Bool)
    (S1 : ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, ∀ l ∈ K, i < j → j < k → k < l →
      signChanges (s i j k) (s i j l) (s i k l) (s j k l) ≤ 1)
    (S2 : ∀ c, ∀ T ⊆ K, T.card = 6 → ¬ Mono s c T)
    (S3 : ∀ T ⊆ K, ∀ U ⊆ K, ∀ a b, a < b → Span T a b → Span U a b →
      Mono s true T → Mono s false U → T.card + U.card ≠ 9) :
    K.card ≤ 44 := by
  obtain ⟨t24, s23, f69⟩ := formulas_iff.mp unsat
  have sub : ∀ {c : Bool} {T V : Finset ℝ}, Mono s c T → V ⊆ T → Mono s c V :=
    fun h v x hx y hy z hz => h x (v hx) y (v hy) z (v hz)
  have five : ∀ c, ∀ T ⊆ K, Mono s c T → T.card ≤ 5 := by
    intro c T hT hc
    by_contra! h
    obtain ⟨V, hV, h6⟩ := exists_subset_card_eq (show 6 ≤ T.card from h)
    exact S2 c V (hV.trans hT) h6 (sub hc hV)
  -- nine or more points in total can be thinned to exactly nine
  have key : ∀ T ⊆ K, ∀ U ⊆ K, ∀ a b, a < b → Span T a b → Span U a b →
      Mono s true T → Mono s false U → T.card + U.card ≤ 8 := by
    intro T hT U hU a b ab st su ht hu
    by_contra! h
    have t5 := five _ T hT ht
    have u5 := five _ U hU hu
    have two : ({a, b} : Finset ℝ) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact st.1
      · exact mem_singleton.mp hx ▸ st.2.1
    obtain ⟨V, hV, VT, hc⟩ := exists_subsuperset_card_eq two
      (show ({a, b} : Finset ℝ).card ≤ 9 - U.card by rw [card_pair ab.ne]; omega) (by omega)
    refine S3 V (VT.trans hT) U hU a b ab ⟨hV (by simp), hV (by simp), fun x hx => st.2.2 x (VT hx)⟩ su
      (sub ht VT) hu (by omega)
  refine Published.abstract44 t24 s23 f69 K s ?_ five ?_
  · intro a ha b hb d hd e he ab bd de
    have h := S1 a ha b hb d hd e he ab bd de
    revert h
    cases s a b d <;> cases s a b e <;> cases s a d e <;> cases s b d e <;> simp [signChanges]
  · rintro T hT U hU a b (_ | _) ab st su ht hu
    · rw [add_comm]
      exact key U hU T hT a b ab su st hu ht
    · exact key T hT U hU a b ab st su ht hu

/-- The conditions of `card_le_44` do not contradict each other: five elements with positive signs only. -/
example : ∃ (K : Finset ℝ) (s : ℝ → ℝ → ℝ → Bool), K.card = 5 ∧
    (∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, ∀ l ∈ K, i < j → j < k → k < l →
      signChanges (s i j k) (s i j l) (s i k l) (s j k l) ≤ 1) ∧
    (∀ c, ∀ T ⊆ K, T.card = 6 → ¬ Mono s c T) ∧
    (∀ T ⊆ K, ∀ U ⊆ K, ∀ a b, a < b → Span T a b → Span U a b →
      Mono s true T → Mono s false U → T.card + U.card ≠ 9) := by
  have c5 : ((range 5).image (Nat.cast : ℕ → ℝ)).card = 5 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  refine ⟨(range 5).image (Nat.cast : ℕ → ℝ), fun _ _ _ => true, c5, ?_, ?_, ?_⟩
  · intros
    simp [signChanges]
  · intro c T hT h6 _
    have := card_le_card hT
    omega
  · intro T hT U hU a b ab _ su _ hu h9
    have t5 := card_le_card hT
    -- a third element of `U` would give a negative triple
    have : U ⊆ {a, b} := by
      intro x hx
      by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      have hax := (su.2.2 x hx).1.lt_of_ne' hn.1
      have hxb := (su.2.2 x hx).2.lt_of_ne hn.2
      exact absurd (hu a su.1 x hx b su.2.1 hax hxb) (by simp)
    have := card_le_card this
    rw [card_pair ab.ne] at this
    omega

end ES7.SignedOrder
