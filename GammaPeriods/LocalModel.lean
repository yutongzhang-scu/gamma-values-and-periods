import Mathlib

noncomputable section
namespace GammaPeriods.SNC
open Set

abbrev Cross := {x : ℂ × ℂ // x.1*x.2 = 0}
def origin : Cross := ⟨(0,0),by simp⟩
def base : Cross := ⟨(1,0),by simp⟩

def toOrigin : (ContinuousMap.id Cross).Homotopy (ContinuousMap.const Cross origin) where
  toFun z := ⟨((1 - (z.1:ℝ)) * z.2.val.1, (1 - (z.1:ℝ)) * z.2.val.2),by
    dsimp
    rw [mul_mul_mul_comm,z.2.property,mul_zero]⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp [origin]

def fromOrigin : (ContinuousMap.const Cross origin).Homotopy (ContinuousMap.const Cross base) where
  toFun z := ⟨(↑(z.1 : ℝ),0),by simp⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp [origin]
  map_one_left x := by apply Subtype.ext; simp [base]

/-- The boundary retraction is homotopic to the identity, even at the node. -/
def retract : (ContinuousMap.id Cross).Homotopy (ContinuousMap.const Cross base) :=
  toOrigin.trans fromOrigin

end GammaPeriods.SNC

noncomputable section
namespace GammaPeriods.SNC
open Set

variable {I : Type*}

/-- The normal-coordinate part of the inverse image of the polydisc.
For the open chart only the first coordinate must stay invertible. -/
abbrev Model (ρ : I → ℝ) (o : Bool) :=
  {x : I → ℂ × ℂ // ∀ i, ‖(x i).1 * (x i).2‖ < ρ i ∧ (o = true → (x i).1 ≠ 0)}

def boundary {ρ : I → ℝ} {o : Bool} (x : Model ρ o) := ∃ i, (x.val i).1 * (x.val i).2 = 0

def left (o : Bool) (t : unitInterval) : ℂ := if o then 1 else ↑(t : ℝ)

theorem left_norm (o : Bool) (t : unitInterval) : ‖left o t‖ ≤ 1 := by
  cases o <;> simp [left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1,t.property.2]

variable {ρ : I → ℝ} {o : Bool}

def shrink (t : unitInterval) (x : Model ρ o) : Model ρ o :=
  ⟨fun i ↦ (left o t * (x.val i).1, (t : ℝ) * (x.val i).2), fun i ↦ by
    dsimp
    constructor
    · rw [mul_mul_mul_comm,norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (x.property i).1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (left_norm o t)).trans (by
        simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1,t.property.2])
    · intro h
      simp [left,h,(x.property i).2 h]⟩

theorem scale_base (t : unitInterval) (x : Model ρ o) (i : I) :
    ((shrink t x).val i).1 * ((shrink t x).val i).2 =
      (left o t * (t:ℝ)) * ((x.val i).1 * (x.val i).2) := mul_mul_mul_comm _ _ _ _

theorem continuous_shrink : Continuous (fun z : unitInterval × Model ρ o ↦ shrink z.1 z.2) := by
  have hc : Continuous (left o) := by cases o <;> unfold left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have he : Continuous (fun z : unitInterval × Model ρ o ↦ z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact ((hc.comp continuous_fst).mul he.fst).prodMk
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul he.snd)

theorem preserves (t : unitInterval) {x : Model ρ o} (h : boundary x) :
    boundary (shrink t x) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by rw [scale_base,hi,mul_zero]⟩

theorem lands [Nonempty I] (x : Model ρ o) : boundary (shrink 0 x) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨i,by simp [scale_base]⟩

theorem full (x : Model ρ o) : shrink 1 x = x := by
  apply Subtype.ext
  funext i
  simp [shrink,left]

end GammaPeriods.SNC
