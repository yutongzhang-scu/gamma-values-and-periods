import GammaPeriods.CM
import GammaPeriods.Radical

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

variable {P : Subalgebra k ℂ} {c : Char N} {w : U N → ℚ} {y : ℂ}

/-- Comparison after clearing denominators. -/
def compares (c : Char N) (y : ℂ) (w : U N → ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : D N, (∀ h, (v.val h : ℚ) = n * w h) ∧
    ∃ b : k, b ≠ 0 ∧ y^n = algebraMap k ℂ b * value c v

theorem compares.ne (C : compares c y w) : y ≠ 0 := by
  obtain ⟨n,hn,v,_,b,hb,he⟩ := C
  intro e
  rw [e,zero_pow hn.ne'] at he
  exact mul_ne_zero ((map_ne_zero _).mpr hb) (value_ne c v) he.symm

theorem compares.rep (C : compares c y w) {z : U N → ℤ} (hz : ∀ h, w h = z h) :
    ∃ v : D N, v.val = z ∧ ∃ a : k, y = algebraMap k ℂ a * value c v := by
  obtain ⟨n,hn,u,hu,b,_,he⟩ := C
  have e (h) : u.val h = (n:ℤ) * z h := by
    have := hu h
    rw [hz] at this
    exact_mod_cast this
  have h0 : (n:ℤ) ≠ 0 := by positivity
  have hmem : z ∈ D N := by
    intro h
    apply mul_left_cancel₀ h0
    rw [mul_add,mul_add,← e,← e,← e,← e]
    exact u.property h
  let v : D N := ⟨z,hmem⟩
  have ev : u = n • v := by
    apply Subtype.ext
    change u.val = n • z
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,e]
  have ep : value c u = value c v ^ n := by
    rw [ev]
    exact map_pow c (Multiplicative.ofAdd v) n
  have ha : IsAlgebraic k (y / value c v) := by
    apply IsAlgebraic.of_pow hn
    rw [div_pow,he,ep,mul_div_cancel_right₀ _ (pow_ne_zero _ (value_ne _ _))]
    exact isAlgebraic_algebraMap _
  obtain ⟨a,ha'⟩ := mem_k_of_alg ha
  exact ⟨v,rfl,a,(div_eq_iff (value_ne _ _)).mp ha'.symm⟩

variable [Fact (2 < N)] (R : typesRealized P c) (O : EffectiveOrbit P c (positive N))
include R O

theorem field_test (C : compares c y w) : y ∈ Fr P ↔ integral w := by
  constructor
  · intro hy h
    have h0 := C.ne
    obtain ⟨n,hn,v,hv,b,hb,he⟩ := C
    obtain ⟨z,hz⟩ := orbit_dvd O (Pi.evalAddMonoidHom _ h) hy h0 hb v n he
    change v.val h = n * z at hz
    refine ⟨z,mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity) ?_⟩
    rw [← hv,hz]
    push_cast
    rfl
  · intro H
    choose z hz using H
    obtain ⟨v,_,a,e⟩ := C.rep hz
    rw [e]
    exact (Fr P).mul_mem ((Fr P).algebraMap_mem a) (in_field R v)

theorem ring_test (C : compares c y w) : y ∈ P ↔ effective w := by
  constructor
  · intro hy h
    have h0 := C.ne
    obtain ⟨n,hn,v,hv,b,hb,he⟩ := C
    obtain ⟨z,hz,hz'⟩ := orbit_nonneg O (Pi.evalAddMonoidHom _ h)
      (fun _ hx ↦ hx h) hy h0 hb v n he
    change v.val h = n * z at hz'
    refine ⟨z,hz,mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity) ?_⟩
    rw [← hv,hz']
    push_cast
    rfl
  · intro H
    choose z hz hz' using H
    obtain ⟨v,hv,a,e⟩ := C.rep hz'
    rw [e]
    exact P.mul_mem (P.algebraMap_mem a) (in_ring R v (by rw [hv]; exact hz))

end GammaPeriods.Weights
