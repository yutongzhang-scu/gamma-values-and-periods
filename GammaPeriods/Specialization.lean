import GammaPeriods.Trdeg

noncomputable section
open Real
namespace GammaPeriods

/-!
A specialization lemma for fractions. The homomorphism can kill some
denominators, so we keep track of precisely the fractions on which it
is defined. No implicit extension to the whole field is used.
-/
namespace Specialization
variable {B L : Type} [Field B] [Field L] [Algebra B L]
variable {A : Subalgebra B L} {f : A →ₐ[B] L} {x y z w : L}

/-- A fraction x has a presentation regular under f with value y. -/
def At (f : A →ₐ[B] L) (x y : L) : Prop :=
  ∃ u v : A, f v ≠ 0 ∧ x * (v : L) = u ∧ y * f v = f u

theorem At.of_mem (f : A →ₐ[B] L) (a : A) : At f a (f a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

theorem At.add (a : At f x y) (b : At f z w) : At f (x+z) (y+w) := by
  obtain ⟨u,v,hv,h₁,h₂⟩ := a
  obtain ⟨r,s,hs,h₃,h₄⟩ := b
  refine ⟨u*s+r*v,v*s,by rw [map_mul]; exact mul_ne_zero hv hs, ?_, ?_⟩
  · push_cast
    rw [← h₁, ← h₃]
    ring
  · simp only [map_mul, map_add]
    rw [← h₂, ← h₄]
    ring

theorem At.mul (a : At f x y) (b : At f z w) : At f (x*z) (y*w) := by
  obtain ⟨u,v,hv,h₁,h₂⟩ := a
  obtain ⟨r,s,hs,h₃,h₄⟩ := b
  refine ⟨u*r,v*s,by rw [map_mul]; exact mul_ne_zero hv hs, ?_, ?_⟩
  · push_cast
    rw [← h₁, ← h₃]
    ring
  · simp only [map_mul]
    rw [← h₂, ← h₄]
    ring

theorem At.inv (a : At f x y) (hy : y ≠ 0) : At f x⁻¹ y⁻¹ := by
  obtain ⟨u,v,hv,h₁,h₂⟩ := a
  have hu : f u ≠ 0 := h₂ ▸ mul_ne_zero hy hv
  have hx : x ≠ 0 := by
    rintro rfl
    have : u = 0 := Subtype.ext (by simpa using h₁.symm)
    simp [this] at hu
  exact ⟨v,u,hu,by rw [← h₁, inv_mul_cancel_left₀ hx], by rw [← h₂, inv_mul_cancel_left₀ hy]⟩

theorem At.one_ne_zero (f : A →ₐ[B] L) : ¬ At f 1 0 := by
  rintro ⟨u,v,hv,h₁,h₂⟩
  have : v = u := Subtype.ext (by simpa using h₁)
  exact hv (by rw [this, ← h₂, zero_mul])

open IntermediateField

theorem At.fixed {S : Set L} (fix : ∀ z ∈ S, At f z z) (hx : x ∈ adjoin B S) : At f x x := by
  have const (b : B) : At f (algebraMap B L b) (algebraMap B L b) := by
    simpa using At.of_mem f (algebraMap B A b)
  induction hx using adjoin_induction with
  | mem x hx => exact fix x hx
  | algebraMap b => exact const b
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx =>
    by_cases h : x = 0
    · simpa [h] using const 0
    · exact hx.inv h

/-- If a specialization fixes the parameters and sends an algebraic element
to the field of those parameters, the element already equals its image. -/
theorem At.eq_of_algebraic {S : Set L} (fix : ∀ z ∈ S, At f z z)
    (hx : IsAlgebraic (adjoin B S) x) (hy : y ∈ adjoin B S) (a : At f x y) : x = y := by
  let K := adjoin B S
  have const (b : K) : At f (algebraMap K L b) (algebraMap K L b) := At.fixed fix b.property
  have negy : At f (-y) (-y) := At.fixed fix (K.neg_mem hy)
  have diff : At f (x-y) 0 := by simpa [sub_eq_add_neg] using a.add negy
  have h : IsAlgebraic K (x-y) := hx.sub (algebraic_of_mem hy)
  have ex : ∀ z ∈ Algebra.adjoin K ({x-y} : Set L), ∃ w, At f z w := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl : z = x-y := hz
      exact ⟨_, diff⟩
    | algebraMap b => exact ⟨_, const b⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,b⟩ := jh
      exact ⟨_, a.add b⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,b⟩ := jh
      exact ⟨_, a.mul b⟩
  obtain ⟨w,hw⟩ := ex _ h.isIntegral.inv_mem_adjoin
  by_contra ne
  apply At.one_ne_zero f
  simpa [sub_ne_zero.mpr ne] using diff.mul hw

end Specialization

end GammaPeriods
