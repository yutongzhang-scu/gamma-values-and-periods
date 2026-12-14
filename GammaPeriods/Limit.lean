import GammaPeriods.Kummer

noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Descent
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

/-- The inverse limit, with power transition maps, as a subgroup of the product. -/
def limit (P : Subalgebra k ℂ) : Subgroup (∀ n, μ P n) where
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

theorem leE (P : Subalgebra k ℂ) (n : Level) : L P n ≤ E P := le_iSup (L P) n
abbrev inc (P : Subalgebra k ℂ) (n : Level) := inclusion (leE P n)

def res (n : Level) : Gal(E P / Fr P) →* Gal(L P n / Fr P) :=
  letI : Normal (Fr P) (L P n) := (galois H n).to_normal
  letI : Algebra (L P n) (E P) := (inc P n).toRingHom.toAlgebra
  letI : IsScalarTower (Fr P) (L P n) (E P) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inc P n).commutes r).symm
  AlgEquiv.restrictNormalHom (L P n)

theorem res_eq (n : Level) (σ : Gal(E P / Fr P)) (y : L P n) :
    inc P n (res H n σ y) = σ (inc P n y) := by
  let : Normal (Fr P) (L P n) := (galois H n).to_normal
  let : Algebra (L P n) (E P) := (inc P n).toRingHom.toAlgebra
  let : IsScalarTower (Fr P) (L P n) (E P) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inc P n).commutes r).symm
  exact σ.restrictNormal_commutes (L P n) y

theorem compat {n m : Level} (h : n.val ∣ m.val)
    (σ : Gal(L P n / Fr P)) (τ : Gal(L P m / Fr P)) :
    (inc P n).comp σ.toAlgHom =
      ((inc P m).comp τ.toAlgHom).comp (inclusion (mono H n m h)) ↔
    (chi H n σ).val.val = (chi H m τ).val.val ^ (m.val / n.val) := by
  let d := m.val / n.val
  let r : Fr P := ⟨_,ratio H n m h⟩
  let i := inclusion (mono H n m h)
  have he : i (g P n) = algebraMap (Fr P) (L P m) r * g P m ^ d := by
    apply Subtype.ext
    exact (div_mul_cancel₀ (x n) (pow_ne_zero d (nz m))).symm
  have e : inc P m (τ (i (g P n))) =
      algebraMap (Fr P) (E P) ((chi H m τ).val.val ^ d) * inc P n (g P n) := by
    change _ = _ * inc P m (i (g P n))
    rw [he,map_mul,AlgEquiv.commutes,map_pow,action H,mul_pow,← map_pow,
      mul_left_comm, map_mul,AlgHom.commutes]
  have h0 : inc P n (g P n) ≠ 0 := by
    intro q
    exact nz n (congrArg Subtype.val q)
  constructor
  · intro q
    have u : inc P n (σ (g P n)) = inc P m (τ (i (g P n))) :=
      DFunLike.congr_fun q (g P n)
    rw [e,action H,map_mul,AlgHom.commutes] at u
    exact (algebraMap (Fr P) (E P)).injective (mul_right_cancel₀ h0 u)
  · intro q
    apply adjoin_algHom_ext (Fr P)
    rintro y (rfl : y = x n)
    change inc P n (σ (g P n)) = inc P m (τ (i (g P n)))
    rw [e,action H,map_mul,AlgHom.commutes,q]

def evals : Gal(E P / Fr P) →* (∀ n, μ P n) :=
  MonoidHom.pi fun n ↦ (chi H n).toMonoidHom.comp (res H n)


theorem evals_apply (σ : Gal(E P / Fr P)) (n : Level) : evals H σ n = chi H n (res H n σ) := rfl

theorem res_comp (σ : Gal(E P / Fr P)) (n : Level) :
    (inc P n).comp (res H n σ).toAlgHom = σ.toAlgHom.comp (inc P n) :=
  AlgHom.ext (res_eq H n σ)

theorem inc_comp {K F : Type*} [Field K] [Field F] [Algebra K F]
    {A B C : IntermediateField K F} (h : A ≤ B) (j : B ≤ C) :
    (inclusion j).comp (inclusion h) = inclusion (h.trans j) :=
  AlgHom.ext (inclusion_inclusion h j)

theorem coherent (σ : Gal(E P / Fr P)) : evals H σ ∈ limit P := by
  intro n m h
  rw [evals_apply,evals_apply]
  apply (compat H h _ _).mp
  rw [res_comp,res_comp,AlgHom.comp_assoc,inc,inc,inc_comp]

end GammaPeriods.Tower

end
noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Descent
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

def toLimit : Gal(E P / Fr P) →* limit P :=
  (evals H).codRestrict (limit P) (coherent H)

theorem toLimit_apply (σ : Gal(E P / Fr P)) (n : Level) :
    (toLimit H σ).val n = chi H n (res H n σ) := evals_apply H σ n

include H in
theorem mem_union (y : E P) : ∃ n, (y : ℂ) ∈ L P n := by
  have h : (y : ℂ) ∈ (↑(⨆ n, L P n) : Set ℂ) := y.property
  rwa [coe_iSup_of_directed (dir H), Set.mem_iUnion] at h

theorem inj : Function.Injective (toLimit H) := by
  intro σ τ he
  apply AlgEquiv.ext
  intro y
  obtain ⟨n,hy⟩ := mem_union H y
  let z : L P n := ⟨y,hy⟩
  have e : res H n σ = res H n τ := by
    apply (chi H n).injective
    rw [← toLimit_apply, ← toLimit_apply, he]
  exact (res_eq H n σ z).symm.trans ((congrArg (fun s : Gal(L P n / Fr P) ↦ inc P n (s z)) e).trans
    (res_eq H n τ z))

end GammaPeriods.Tower
