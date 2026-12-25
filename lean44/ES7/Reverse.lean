module

public import ES7.Reduction
public import ES7.Ranks

/-! Reversing the order transports a terminal condition at the left endpoint to
one at the right. The sign of a triple is the sign of the reversed triple. -/

@[expose] public section
noncomputable section
namespace ES7
open Finset
def mirror : Point → Point := id

variable {S : Finset Point}

theorem GeneralPosition.mirror (_ : GeneralPosition S) : GeneralPosition (S.image ES7.mirror) := trivial

theorem mirror_avoid (_ : ¬ HasHeptagon S) : ¬ HasHeptagon (S.image mirror) := id

namespace Frame

theorem mono_neg {signOf : ℝ → ℝ → ℝ → Bool} {c : Bool} {T : Finset ℝ}
    (h : Mono (fun x y z => signOf (-z) (-y) (-x)) c T) : Mono signOf c (T.image Neg.neg) := by
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  exact h z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab)

theorem neg_sub {T Q : Finset ℝ} (h : T ⊆ Q.image Neg.neg) : T.image Neg.neg ⊆ Q := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (h hy)
  simpa using hz

theorem span_neg {T : Finset ℝ} {a b : ℝ} (h : Span T a b) : Span (T.image Neg.neg) (-b) (-a) := by
  refine ⟨mem_image_of_mem _ h.2.1,mem_image_of_mem _ h.1,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨neg_le_neg (h.2.2 y hy).2,neg_le_neg (h.2.2 y hy).1⟩

def reverse (F : Frame S) : Frame (S.image mirror) where
  Q := F.Q.image Neg.neg
  signOf := fun x y z => F.signOf (-z) (-y) (-x)
  packet := by
    intro a ha b hb d hd e he ab bd de
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
    obtain ⟨e',he',rfl⟩ := mem_image.mp he
    have h := F.packet e' he' d' hd' b' hb' a' ha' (neg_lt_neg_iff.mp de) (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab)
    simp only [neg_neg]
    revert h
    cases F.signOf e' d' b' <;> cases F.signOf e' d' a' <;> cases F.signOf e' b' a' <;> cases F.signOf d' b' a' <;> simp
  cup := by
    intro T sub h
    have := F.cup _ (neg_sub sub) (mono_neg h)
    rwa [card_image_of_injective _ neg_injective] at this
  cap := by
    intro T sub h
    have := F.cap _ (neg_sub sub) (mono_neg h)
    rwa [card_image_of_injective _ neg_injective] at this
  poly := by
    intro T sub U sub' a b c ab st su ht hu
    have := F.poly _ (neg_sub sub) _ (neg_sub sub') (-b) (-a) c (neg_lt_neg ab) (span_neg st) (span_neg su)
      (mono_neg ht) (mono_neg hu)
    rwa [card_image_of_injective _ neg_injective,card_image_of_injective _ neg_injective] at this

variable {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b d : ℝ} {n : ℕ}

theorem reverse_turn : F.reverse.turn c a b d ↔ F.turn c (-d) (-b) (-a) := Iff.rfl

theorem reverse_chain (h : F.chain c T) : F.reverse.chain c (T.image Neg.neg) := by
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  rw [reverse_turn,neg_neg,neg_neg,neg_neg]
  exact h z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab)

theorem reverse_has (h : F.reverse.Has c (T.image Neg.neg) n) : F.Has c T n := by
  obtain ⟨W,hw,sz,ch⟩ := h
  refine ⟨W.image Neg.neg,?_,by rw [card_image_of_injective _ neg_injective,sz],?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hw hy)
    simpa using hz
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  exact reverse_turn.mp (ch z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab))

end Frame

structure Window where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  c : Bool
  K : Finset ℝ
  W : Finset ℝ
  x : ℝ
  bal : F.Balanced K
  sub : W ⊆ K
  size : W.card = 24
  no : ¬ F.Has (!c) W 5
  last : x ∈ W
  mx : ∀ i ∈ W, i ≤ x
  cup : F.Starts c K 5 x

theorem to_window {F : Frame S} {K W : Finset ℝ} {c : Bool} {x : ℝ}
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (pat : F.T24Pattern K W c x) :
    Nonempty Window := by
  obtain ⟨bal,sub,sz,no,hx,(⟨mx,cup⟩ | ⟨mn,cup⟩)⟩ := pat
  · exact ⟨⟨S,gp,avoid,F,c,K,W,x,bal,sub,sz,no,hx,mx,cup⟩⟩
  refine ⟨⟨S.image mirror,gp.mirror,mirror_avoid avoid,F.reverse,c,K.image Neg.neg,W.image Neg.neg,
    -x,⟨image_mono Neg.neg bal.1,fun d h => bal.2 d (Frame.reverse_has h)⟩,image_mono Neg.neg sub,
    by rw [card_image_of_injective _ neg_injective,sz],fun h => no (Frame.reverse_has h),
    mem_image_of_mem _ hx,?_,?_⟩⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg (mn j hj)
  obtain ⟨U,hu,ul,ch,xu,mx⟩ := cup
  refine ⟨U.image Neg.neg,image_mono Neg.neg hu,by rw [card_image_of_injective _ neg_injective,ul],
    Frame.reverse_chain ch,mem_image_of_mem _ xu,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le_neg (mx _ hj)

end ES7
