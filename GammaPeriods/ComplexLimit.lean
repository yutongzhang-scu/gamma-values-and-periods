import GammaPeriods.Krull

noncomputable section
namespace GammaPeriods.Tower
open Descent IntermediateField

abbrev ComplexRoot (n : Level) := ↥(rootsOfUnity n.val ℂ)

/-- The inverse limit written solely in terms of complex roots of unity. -/
def complexLimit : Subgroup (∀ n, ComplexRoot n) where
  carrier := {z | ∀ n m : Level, n.val ∣ m.val →
    (z n).val.val = (z m).val.val ^ (m.val / n.val)}
  one_mem' := fun _ _ _ ↦ (one_pow _).symm
  mul_mem' := by
    intro z w hz hw n m h
    change (z n).val.val * (w n).val.val = ((z m).val.val * (w m).val.val) ^ _
    rw [hz n m h,hw n m h,mul_pow]
  inv_mem' := by
    intro z hz n m h
    change ((z n).val⁻¹).val = ((z m).val⁻¹).val ^ _
    simp only [Units.val_inv_eq_inv_val]
    rw [hz n m h,inv_pow]

variable (P : Subalgebra k ℂ)

def toComplex (n : Level) (z : μ P n) : ComplexRoot n :=
  rootsOfUnity.mkOfPowEq (z.val.val : ℂ) (n := n.val)
    (congrArg (fun a : Fr P ↦ (a : ℂ)) ((mem_rootsOfUnity' _ _).mp z.property))

def fromComplex (n : Level) (z : ComplexRoot n) : μ P n :=
  let h := (mem_rootsOfUnity' _ _).mp z.property
  rootsOfUnity.mkOfPowEq (⟨_, root_unity_mem (Fr P) (pos n) h⟩ : Fr P)
    (n := n.val) (Subtype.ext h)

def complexEquiv : limit P ≃* complexLimit where
  toFun z := ⟨fun n ↦ toComplex P n (z.val n),fun n m h ↦
    congrArg (fun a : Fr P ↦ (a : ℂ)) (z.property n m h)⟩
  invFun z := ⟨fun n ↦ fromComplex P n (z.val n),fun n m h ↦
    Subtype.ext (z.property n m h)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ Subtype.ext (Units.ext (Subtype.ext rfl)))
  right_inv _ := Subtype.ext (funext fun _ ↦ Subtype.ext (Units.ext rfl))
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ Subtype.ext (Units.ext rfl))

def complexHomeomorph : limit P ≃ₜ* complexLimit where
  toMulEquiv := complexEquiv P
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro n
    have h : Continuous (toComplex P n) := continuous_of_discreteTopology
    exact h.comp ((continuous_apply n).comp continuous_subtype_val)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro n
    have h : Continuous (fromComplex P n) := continuous_of_discreteTopology
    exact h.comp ((continuous_apply n).comp continuous_subtype_val)

def complexGalois {P : Subalgebra k ℂ} (H : GammaTowerInput P) :
    Gal(allGamma P / Fr P) ≃ₜ* complexLimit :=
  (allGammaHomeomorph H).trans (complexHomeomorph P)

/-- Formula on the directed union, before rewriting the field by allGamma_eq. -/
theorem complex_action {P : Subalgebra k ℂ} (H : GammaTowerInput P)
    (σ : Gal(E P / Fr P)) (n : Level) :
    (σ (inc P n (g P n)) : ℂ) =
      ((complexHomeomorph P (galoisHomeomorph H σ)).val n).val.val * x n := by
  rw [← res_eq H, action H]
  rfl

end GammaPeriods.Tower
