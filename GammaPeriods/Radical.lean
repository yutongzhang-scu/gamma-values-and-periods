import GammaPeriods.Basic
import GammaPeriods.Trdeg

noncomputable section
open Real
namespace GammaPeriods

open IntermediateField Polynomial

theorem mem_k_of_alg {x : ℂ} (h : IsAlgebraic k x) : ∃ a : k, algebraMap k ℂ a = x := by
  have hx : x ∈ algebraicClosure k ℂ := mem_algebraicClosure_iff.mpr h
  rw [algebraicClosure.algebraicClosure_eq_bot ℚ ℂ, IntermediateField.mem_bot] at hx
  exact hx

theorem mem_field_of_alg (F : IntermediateField k ℂ) {x : ℂ} (h : IsAlgebraic k x) : x ∈ F := by
  obtain ⟨a,rfl⟩ := mem_k_of_alg h
  exact F.algebraMap_mem a

theorem root_unity_mem (F : IntermediateField k ℂ) {x : ℂ} {n : ℕ}
    (hn : 0 < n) (h : x^n = 1) : x ∈ F := by
  apply mem_field_of_alg F
  apply IsAlgebraic.of_pow hn
  rw [h, ← map_one (algebraMap k ℂ)]
  exact isAlgebraic_algebraMap _

namespace Radical
variable {F : IntermediateField k ℂ} {x : ℂ} {n : ℕ}

theorem integral (hn : 0 < n) (hp : x^n ∈ F) : IsIntegral F x :=
  (IsAlgebraic.of_pow hn (algebraic_of_mem hp)).isIntegral

theorem degree_le (hn : 0 < n) (hp : x^n ∈ F) : Module.finrank F F⟮x⟯ ≤ n := by
  let a : F := ⟨x ^ n,hp⟩
  have he : aeval x (X^n - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    rfl
  rw [IntermediateField.adjoin.finrank (integral hn hp)]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ he)
    (X_pow_sub_C_ne_zero hn a)).trans (le_of_eq natDegree_X_pow_sub_C)

/-- The norm of a radical differs from its degree-th power by a root of unity. -/
theorem pow_degree_mem (hx : x ≠ 0) (hn : 0 < n) (hp : x^n ∈ F) :
    x ^ Module.finrank F F⟮x⟯ ∈ F := by
  let a : F := ⟨x ^ n,hp⟩
  let y := AdjoinSimple.gen F x
  let d := Module.finrank F F⟮x⟯
  let b := Algebra.norm F y
  have hy : y ^ n = algebraMap F F⟮x⟯ a := Subtype.ext rfl
  have hb : b ^ n = a ^ d := by
    rw [show b = Algebra.norm F y from rfl, ← map_pow, hy, Algebra.norm_algebraMap]
  have he : (b : ℂ) ^ n = (x ^ d) ^ n := by
    rw [← F.coe_pow, hb, F.coe_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have hb0 : (b : ℂ) ≠ 0 := by
    intro h
    exact pow_ne_zero n (pow_ne_zero d hx) (by rw [← he, h,zero_pow hn.ne'])
  have hz := root_unity_mem F hn (x := x ^ d / (b : ℂ)) (by
    rw [div_pow, he,div_self (pow_ne_zero n (pow_ne_zero d hx))])
  have hm := F.mul_mem hz b.property
  rw [div_mul_cancel₀ _ hb0] at hm
  exact hm

/-- If every positive return exponent is divisible by n, the degree is n. -/
theorem degree (hx : x ≠ 0) (hn : 0 < n) (hp : x^n ∈ F)
    (hd : ∀ d : ℕ, x^d ∈ F → n ∣ d) : Module.finrank F F⟮x⟯ = n := by
  let _ := IntermediateField.adjoin.finiteDimensional (integral hn hp)
  exact le_antisymm (degree_le hn hp)
    (Nat.le_of_dvd Module.finrank_pos (hd _ (pow_degree_mem hx hn hp)))

end Radical

end GammaPeriods
