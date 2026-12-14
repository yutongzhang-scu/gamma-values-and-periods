import GammaPeriods.FermatCycle
import GammaPeriods.FermatProjector
import GammaPeriods.Grading
import GammaPeriods.Periods

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Fermat KZ
variable {N j : ℕ} {ζ : ℂ}

def factor (N j : ℕ) (ζ : ℂ) := (1-ζ)*(1-ζ^j)/N

theorem factor_alg (hj : 0 < j) (hl : j < N) (hz : IsPrimitiveRoot ζ N) :
    ∃ a : k, a ≠ 0 ∧ algebraMap k ℂ a = factor N j ζ := by
  have hn := hj.trans hl
  have za : IsAlgebraic k ζ :=
    ((hz.isIntegral hn).isAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)).tower_top k
  obtain ⟨a,ha⟩ := mem_k_of_alg za
  refine ⟨(1-a)*(1-a^j)/N,?_,by rw [map_div₀,map_mul,map_sub,map_one,map_sub,map_one,map_pow,ha,map_natCast,factor]⟩
  apply (map_ne_zero (algebraMap k ℂ)).mp
  rw [map_div₀,map_mul,map_sub,map_one,map_sub,map_one,map_pow,ha,map_natCast]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz.ne_one (by omega)).symm)
    (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hj.ne' hl).symm)) (by exact_mod_cast hn.ne')

theorem normalized (hj : 0 < j) (hl : j < N) (hz : IsPrimitiveRoot ζ N) :
    ∃ c : k, c ≠ 0 ∧ beta N j = algebraMap k ℂ c *
      evaluate N j (cycle (hj.trans hl) hz.pow_eq_one) := by
  obtain ⟨a,ha,he⟩ := factor_alg hj hl hz
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  symm
  rw [map_inv₀,mul_comm,← div_eq_mul_inv,div_eq_iff ((map_ne_zero _).mpr ha),he,(cycle_period hj hl hz).1,factor]
  ring

theorem tate_factor :
    ∃ c : k, c ≠ 0 ∧ (↑Real.pi : ℂ) = algebraMap k ℂ c * (2 * Real.pi * Complex.I) := by
  obtain ⟨a,h⟩ := mem_k_of_alg (x := Complex.I)
    (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  have ha : a ≠ 0 := (map_ne_zero (algebraMap k ℂ)).mp (h.symm ▸ Complex.I_ne_zero)
  have hn : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  refine ⟨_,inv_ne_zero hn,?_⟩
  symm
  rw [map_inv₀,mul_comm,← div_eq_mul_inv,div_eq_iff ((map_ne_zero _).mpr hn),map_mul,map_ofNat,h]
  ring

end GammaPeriods.Cyclotomic

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Fermat KZ
variable {N j : ℕ} {ζ : ℂ}

variable [NeZero N] [Fact (2 < N)]

/-- Rank-one data supplied by geometric comparison. No Gamma values,
Beta functions or algebraicity conclusion are part of these data. -/
structure Comparison (N : ℕ) [NeZero N] [Fact (2 < N)] where
  Obj : Type
  P : Obj → ℂ
  nz : ∀ u, P u ≠ 0
  p : Obj → U N → ℤ
  unit : Obj
  unit_P : P unit = 1
  unit_p : p unit = 0
  mul : Obj → Obj → Obj
  tensor : ∀ u v, P (mul u v) = P u * P v
  tensor_p : ∀ u v, p (mul u v) = p u + p v
  dual : Obj → Obj
  dual_P : ∀ u, P (dual u) = (P u)⁻¹
  dual_p : ∀ u, p (dual u) = -p u
  tate : Obj
  tau : P tate = 2 * Real.pi * Complex.I
  twist : p tate = 1
  root : ℂ
  primitive : IsPrimitiveRoot root N
  /-- The de Rham class evaluated on a closed chain of rotated arcs. -/
  curve : ∀ j : ℕ, ∀ (hj : 0 < j) (hl : j+1 < N),
    ∀ z : Chain N, boundary N z = 0 → evaluate N j z ≠ 0 →
    (∀ σ ∈ z.support, ∃ a b : ℂ, ∃ (ha : a ^ N = 1) (hb : b ^ N = 1),
      σ = simplex (NeZero.pos N) ha hb) →
    ∃ u : Obj, P u = evaluate N j z ∧ ∀ h, p u h = (atEmbedding hj hl h).first
  /-- A rational isomorphism of Hodge lines has a k-rational de Rham map. -/
  absolute : ∀ u v, p u = p v → ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
    algebraMap k ℂ a * P u = P v * algebraMap k ℂ b
  cm : Types N → Obj
  type : ∀ i, p (cm i) = i.val.val
  effective : ∀ i, P (cm i) ∈ periods

namespace Comparison
variable (C : Comparison N)

theorem same {u v : C.Obj} (h : C.p u = C.p v) :
    ∃ a : k, a ≠ 0 ∧ C.P u = algebraMap k ℂ a * C.P v := by
  obtain ⟨a,b,ha,hb,he⟩ := C.absolute u v h
  refine ⟨b/a,div_ne_zero hb ha,?_⟩
  rw [map_div₀,div_mul_eq_mul_div,eq_div_iff ((map_ne_zero _).mpr ha),mul_comm,he,mul_comm]

def line (x : ℂ) (w : U N → ℚ) : Prop :=
  ∃ u : C.Obj, ∃ a : k, a ≠ 0 ∧ x = algebraMap k ℂ a * C.P u ∧ ∀ h, (C.p u h : ℚ) = w h

end Comparison
end GammaPeriods.Cyclotomic

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Fermat KZ
variable {N j : ℕ} {ζ : ℂ}

variable [NeZero N] [Fact (2 < N)]

omit [Fact (2 < N)] in
theorem cycle_support (hn : 0 < N) (hz : ζ^N = 1) :
    ∀ σ ∈ (cycle hn hz).support, ∃ a b : ℂ, ∃ (ha : a ^ N = 1) (hb : b ^ N = 1),
      σ = simplex (NeZero.pos N) ha hb := by
  classical
  intro σ h
  have aux {a b : ℂ} {ha : a^N = 1} {hb : b^N = 1}
      (h : σ ∈ (edge hn ha hb).support) : σ = simplex hn ha hb :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  rcases Finset.mem_union.mp (Finsupp.support_add h) with e|e
  · rcases Finset.mem_union.mp (Finsupp.support_sub e) with f|f
    · rcases Finset.mem_union.mp (Finsupp.support_sub f) with g|g
      · exact ⟨_,_,_,_,aux g⟩
      · exact ⟨_,_,_,_,aux g⟩
    · exact ⟨_,_,_,_,aux f⟩
  · exact ⟨_,_,_,_,aux e⟩

namespace Comparison
variable (C : Comparison N)

def lines : Lines N where
  line := C.line
  scalar a ha := ⟨C.unit,a,ha,by rw [C.unit_P,mul_one],by simp [C.unit_p]⟩
  tensor := by
    rintro x y v w ⟨u,a,ha,rfl,hu⟩ ⟨z,b,hb,rfl,hz⟩
    exact ⟨C.mul u z,a*b,mul_ne_zero ha hb,by rw [map_mul,C.tensor,mul_mul_mul_comm],
      fun i ↦ by simp [C.tensor_p,hu,hz]⟩
  dual := by
    rintro x v ⟨u,a,ha,rfl,hu⟩
    exact ⟨C.dual u,a⁻¹,inv_ne_zero ha,by rw [map_inv₀,C.dual_P,mul_inv],
      fun i ↦ by simp [C.dual_p,hu]⟩
  tate := by
    obtain ⟨a,ha,h⟩ := tate_factor
    exact ⟨C.tate,a,ha,by rw [C.tau]; exact h,by simp [C.twist]⟩
  fermat j hj hl := by
    have hn : j < N := by omega
    obtain ⟨u,he,hw⟩ := C.curve j hj hl _ (cycle_closed (hj.trans hn) C.primitive.pow_eq_one)
      (cycle_period hj hn C.primitive).2 (cycle_support _ _)
    obtain ⟨a,ha,h⟩ := normalized hj hn C.primitive
    exact ⟨u,a,ha,by rw [he,h],fun i ↦ by rw [hw]; rfl⟩
  hodge := by
    rintro x ⟨u,a,ha,rfl,hu⟩
    have hp : C.p u = C.p C.unit := by
      rw [C.unit_p]
      ext i
      exact_mod_cast (show (C.p u i : ℚ) = 0 from hu i)
    obtain ⟨b,_,hb⟩ := C.same hp
    rw [hb,C.unit_P,mul_one,← map_mul]
    exact isAlgebraic_algebraMap _

def family : Family periods C.lines where
  period i := C.P (C.cm i)
  mem i := C.effective i
  nz i := C.nz _
  line i := ⟨_,1,one_ne_zero,by rw [map_one,one_mul],fun h ↦ by rw [C.type]; rfl⟩

end Comparison
end GammaPeriods.Cyclotomic
