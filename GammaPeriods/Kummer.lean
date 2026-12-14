import GammaPeriods.Tower

noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Polynomial Descent
variable {P : Subalgebra k ℂ}

theorem pos (n : Level) : 0 < n.val := lt_of_lt_of_le (by decide) n.property
instance (n : Level) : NeZero n.val := ⟨(pos n).ne'⟩

theorem primitive (P : Subalgebra k ℂ) (n : Level) :
    (primitiveRoots n.val (Fr P)).Nonempty := by
  have hz := Complex.isPrimitiveRoot_exp n.val (pos n).ne'
  refine ⟨⟨_, root_unity_mem (Fr P) (pos n) hz.pow_eq_one⟩, (mem_primitiveRoots (pos n)).mpr ?_⟩
  apply IsPrimitiveRoot.of_map_of_injective _ (algebraMap (Fr P) ℂ).injective
  exact hz

abbrev g (P : Subalgebra k ℂ) (n : Level) : L P n := AdjoinSimple.gen (Fr P) (x n)

theorem gen_top (P : Subalgebra k ℂ) (n : Level) : (Fr P)⟮g P n⟯ = ⊤ := by
  apply lift_injective (L P n)
  rw [lift_adjoin_simple, lift_top]
  rfl

variable (H : GammaTowerInput P)
abbrev a (n : Level) : Fr P := ⟨_, power H n⟩

theorem gp (n : Level) : g P n ^ n.val = algebraMap (Fr P) (L P n) (a H n) :=
  Subtype.ext rfl

theorem kummer (n : Level) :
    Irreducible (X ^ n.val - C (a H n)) ∧
    IsSplittingField (Fr P) (L P n) (X ^ n.val - C (a H n)) := by
  let := IntermediateField.adjoin.finiteDimensional (Radical.integral (pos n) (power H n))
  have e := degree H n
  have h := gp H n
  have z := primitive P n
  generalize a H n = b at h ⊢
  rw [← e] at h z ⊢
  exact ⟨irreducible_X_pow_sub_C_of_root_adjoin_eq_top h (gen_top P n),
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top z h (gen_top P n)⟩

include H in
theorem galois (n : Level) : IsGalois (Fr P) (L P n) := by
  let := (kummer H n).2
  exact isGalois_of_isSplittingField_X_pow_sub_C (primitive P n) (kummer H n).1 _

include H in
theorem galois_union : IsGalois (Fr P) (E P) := by
  let : ∀ n, Normal (Fr P) (L P n) := fun n ↦ (galois H n).to_normal
  let : Normal (Fr P) (E P) := IntermediateField.normal_iSup _ _ (L P)
  exact isGalois_iff.mpr ⟨inferInstance,inferInstance⟩

abbrev μ (P : Subalgebra k ℂ) (n : Level) := ↥(rootsOfUnity n.val (Fr P))

def chi (n : Level) : Gal(L P n / Fr P) ≃* μ P n :=
  letI := (kummer H n).2
  autEquivRootsOfUnity (primitive P n) (kummer H n).1 _

theorem action (n : Level) (σ : Gal(L P n / Fr P)) :
    σ (g P n) = algebraMap (Fr P) (L P n) (chi H n σ).val.val * g P n := by
  let := (kummer H n).2
  have he := autEquivRootsOfUnity_smul (primitive P n) (kummer H n).1 _ (gp H n) σ
  rw [← he]
  exact Algebra.smul_def (chi H n σ).val.val (g P n)

end GammaPeriods.Tower
