import GammaPeriods.RationalModel

noncomputable section
namespace GammaPeriods.Transport.Two
open Monodromy Matrix

/-- The continuous local absolute Galois action, in the completed-field model. -/
def localGroup : Subgroup Aut where
  carrier := {g | ∀ x : C, ‖g x‖ = ‖x‖}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g.symm x)).symm

def TateSen : Prop :=
  ∀ (n m : ℕ), n ≠ m → ∀ a : C,
    (∀ g : localGroup, g.val a * (character g.val : C)^n =
      a * (character g.val : C)^m) → a = 0

def twists (h : TateSen) : Twists localGroup C where
  σ := action.comp localGroup.subtype
  χ := character.comp localGroup.subtype
  fixed g a := fixed g a
  separate := h


section
variable {F E : Type} [Field F] [Field E] [Algebra ℚ F] [Algebra ℚ E] [Algebra F E]

def restrictOver (j : k →+* E) : (E ≃ₐ[F] E) →* (k ≃ₐ[ℚ] k) :=
  let : Algebra k E := j.toAlgebra
  let : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  (AlgEquiv.restrictNormalHom k).comp (AlgEquiv.restrictScalarsHom ℚ)

theorem restrictOver_commutes (j : k →+* E) (g : E ≃ₐ[F] E) (x : k) :
    j (restrictOver j g x) = g (j x) := by
  let : Algebra k E := j.toAlgebra
  let : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) k x
end

def restriction (j : k →+* C) : localGroup →* (k ≃ₐ[ℚ] k) :=
  (restrictOver (F := Q) j).comp localGroup.subtype

theorem compatible (j : k →+* C) (g : localGroup) (x : k) :
    j (restriction j g x) = g.val (j x) :=
  restrictOver_commutes _ _ _

abbrev decomposition (L : IntermediateField ℚ k) (j : k →+* C) :=
  L.fixingSubgroup.comap (restriction j)

instance finite (L : IntermediateField ℚ k) [FiniteDimensional ℚ L] (j : k →+* C) :
    (decomposition L j).FiniteIndex := by
  have : L.fixingSubgroup.FiniteIndex := ⟨by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index k]
    exact Module.finrank_pos.ne'⟩
  unfold decomposition
  infer_instance

def global (L : IntermediateField ℚ k) (j : k →+* C) :
    decomposition L j →* L.fixingSubgroup :=
  ((restriction j).comp (decomposition L j).subtype).codRestrict _ fun g ↦ g.property

theorem place {N : ℕ} [NeZero N] {ζ : k} (hz : IsPrimitiveRoot ζ N)
    (h : (ZMod N)ˣ) : ∃ j : k →+* C, j (ζ ^ h.val.val) = embedding ζ := by
  have ir := Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)
  have he := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime h)
  have e : IsConjRoot ℚ ζ (ζ ^ h.val.val) :=
    (hz.minpoly_eq_cyclotomic_of_irreducible ir).symm.trans
      (he.minpoly_eq_cyclotomic_of_irreducible ir)
  obtain ⟨σ,hs⟩ := e.exists_algEquiv
  exact ⟨embedding.comp σ.toAlgHom.toRingHom,congrArg embedding hs⟩

variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J]

theorem component_of_local {Δ : Type} [Group Δ]
    (ρ : Γ →* Matrix J J Q) (r : Δ →* Γ) (T : Twists Δ C)
    (D : Split J C) (h : T.Diagonalizes D ((padic ρ).comp r))
    (e : C ≃+* ℂ) (t : ℂˣ) :
    (D.complex e).act t ∈ component (scalar e ρ) := by
  refine ⟨Frobenius.conj_unit _ _ (fun _ ↦ pow_ne_zero _ t.ne_zero),?_⟩
  intro U hU
  let H := U.comap r
  apply (T.restrict H).hull D (((padic ρ).comp r).comp H.subtype)
    (fun x ↦ h x) e _ t
  intro x
  exact InHull.of_mem ⟨⟨r x.val,x.property⟩,rfl⟩

end GammaPeriods.Transport.Two
