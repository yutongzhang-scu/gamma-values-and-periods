import GammaPeriods.Matrices

noncomputable section
namespace GammaPeriods.SNC
open MvPolynomial Matrix
variable {A : Absolute} {J : Type} [Fintype J] [DecidableEq J]

/-- In compatible absolute bases, each relative row has a Tate twist.
The exponent may differ between summands, including untwisted ones. -/
structure Blocks (A : Absolute) (J : Type) [Fintype J] [DecidableEq J] where
  ι : J ↪ A.J
  t : A.J
  b : J → ℕ
  chi : A.G →* ℂˣ
  tau : A.M t t ≠ 0
  tate : ∀ g : A.G, (g.val * A.M) t t = chi g * A.M t t
  /-- The action on the selected rows in compatible Betti bases. -/
  R : A.G →* Matrix J J ℂ
  row : ∀ g : A.G, ∀ i j : J, (g.val * A.M) (ι i) (ι j) =
    (chi g : ℂ) ^ b i * ∑ a : J, R g i a * A.M (ι a) (ι j)
  compatible : ∀ g : A.G, ∀ i a, R g i a ≠ 0 → b i = b a

namespace Blocks
variable (B : Blocks A J)

def M : Matrix J J ℂ := Matrix.of fun i j ↦ (A.M B.t B.t)⁻¹ ^ B.b i * A.M (B.ι i) (B.ι j)

theorem relation (g : A.G) (i j : J) :
    (B.R g * B.M) i j * ((g.val * A.M) B.t B.t) ^ B.b i = (g.val * A.M) (B.ι i) (B.ι j) := by
  rw [B.tate,B.row,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : B.R g i a = 0
  · simp [h]
  · simp only [M,Matrix.of_apply,← B.compatible g i a h,mul_pow,inv_pow]
    have hn := pow_ne_zero (B.b i) B.tau
    field_simp

def projection : Projection A J B.M (MonoidHom.mrange B.R) where
  act := B.R.mrangeRestrict
  onto := MonoidHom.mrangeRestrict_surjective B.R
  numerator i := X (B.ι i.1,B.ι i.2)
  denominator i := X (B.t,B.t) ^ B.b i.1
  nz g i := by
    rw [map_pow,aeval_X,entries,B.tate]
    exact pow_ne_zero _ (mul_ne_zero (B.chi g).ne_zero B.tau)
  project g i := by
    rw [map_pow,aeval_X,aeval_X]
    exact B.relation g _ _

theorem relative (O : A.O) (g : A.G) :
    Preserves k (entries B.M) (entries (B.R g * B.M)) :=
  B.projection.relative O _ ⟨g,rfl⟩

end Blocks
end GammaPeriods.SNC

noncomputable section
namespace GammaPeriods.SNC
open MvPolynomial Matrix
variable {A : Absolute} {J : Type} [Fintype J] [DecidableEq J]

/-- An absolute decomposition in adapted bases. Off-block entries of the
group action vanish. The relative action is constructed below. -/
structure Adapted (A : Absolute) (J : Type) [Fintype J] [DecidableEq J] where
  ι : J ↪ A.J
  t : A.J
  b : J → ℕ
  tau : A.M t t ≠ 0
  nonzero : ∀ g : A.G, g.val t t ≠ 0
  single : ∀ g : A.G, ∀ j, j ≠ t → g.val t j = 0
  stable : ∀ g : A.G, ∀ i j, j ∉ Set.range ι → g.val (ι i) j = 0
  degree : ∀ g : A.G, ∀ i j, g.val (ι i) (ι j) ≠ 0 → b i = b j

namespace Adapted
variable (B : Adapted A J)

theorem tate (g : A.G) (M : Matrix A.J A.J ℂ) :
    (g.val * M) B.t B.t = g.val B.t B.t * M B.t B.t := by
  rw [Matrix.mul_apply,Finset.sum_eq_single B.t]
  · intro j _ hj; rw [B.single g j hj,zero_mul]
  · simp

def chi : A.G →* ℂˣ where
  toFun g := Units.mk0 _ (B.nonzero g)
  map_one' := Units.ext (by change (1 : Matrix A.J A.J ℂ) B.t B.t = 1; simp)
  map_mul' g h := Units.ext (B.tate g h.val)

theorem row (g : A.G) (M : Matrix A.J A.J ℂ) (i j : J) :
    (g.val * M) (B.ι i) (B.ι j) = ∑ a : J, g.val (B.ι i) (B.ι a) * M (B.ι a) (B.ι j) := by
  rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ (Finset.univ.map B.ι)),
    Finset.sum_map]
  intro a _ ha
  rw [B.stable g i a (by simpa [Set.mem_range] using ha),zero_mul]

def action : A.G →* Matrix J J ℂ where
  toFun g := Matrix.of fun i j ↦ (g.val B.t B.t)⁻¹ ^ B.b i * g.val (B.ι i) (B.ι j)
  map_one' := by
    ext i j
    simp [Matrix.one_apply,B.ι.injective.eq_iff]
  map_mul' g h := by
    ext i j
    simp only [Matrix.of_apply,Submonoid.coe_mul,B.tate,B.row,mul_inv,mul_pow,
      Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : g.val (B.ι i) (B.ι a) = 0
    · simp [ha]
    · rw [← B.degree g i a ha]
      ring

def blocks : Blocks A J where
  ι := B.ι
  t := B.t
  b := B.b
  chi := B.chi
  tau := B.tau
  tate g := B.tate g _
  R := B.action
  row g i j := by
    rw [B.row,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change _ = (g.val B.t B.t)^B.b i * (((g.val B.t B.t)⁻¹ ^ B.b i * _) * _)
    rw [← mul_assoc,← mul_assoc,← mul_pow,mul_inv_cancel₀ (B.nonzero g),one_pow,one_mul]
  compatible g i j h := B.degree g i j fun he ↦ h (by simp [action,he])

end Adapted
end GammaPeriods.SNC
