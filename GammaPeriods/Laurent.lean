import GammaPeriods.Specialization

noncomputable section
open Real
namespace GammaPeriods

namespace Descent
open AddMonoidAlgebra Multiplicative GammaPeriods.Specialization

variable {B L H : Type} [Field B] [Field L] [Algebra B L] [AddCommGroup H]

/-- Weak Nullstellensatz in the form needed for coefficient specialization. -/
theorem kPoint (B A : Type) [Field B] [IsAlgClosed B] [CommRing A] [Nontrivial A]
    [Algebra B A] [Algebra.FiniteType B A] : Nonempty (A →ₐ[B] B) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing B (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[B] B).comp (Ideal.Quotient.mkₐ _ _)⟩

theorem kPoint_away (B : Type) [Field B] [IsAlgClosed B] {A : Type} [CommRing A] [IsDomain A]
    [Algebra B A] [Algebra.FiniteType B A] {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₐ[B] B, f a ≠ 0 := by
  let := Localization.Away.isDomain ha
  have : Algebra.FiniteType B (Localization.Away a) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨f⟩ := kPoint B (Localization.Away a)
  exact ⟨f.comp (IsScalarTower.toAlgHom B A _),
    ((IsLocalization.Away.algebraMap_isUnit a).map f).ne_zero⟩

abbrev Laurent (L H : Type) [Field L] [AddCommGroup H] := AddMonoidAlgebra L H

/-- Augmentation, i.e. evaluation at the identity of the torus. -/
def atOne (B : Type) [Field B] [Algebra B L] : Laurent L H →ₐ[B] L :=
  (lift L L H 1).restrictScalars B

@[simp] theorem atOne_single (B : Type) [Field B] [Algebra B L] (v : H) (a : L) :
    atOne B (single v a) = a := by simp [atOne]

/-- Arbitrary lattice endomorphism together with a change of monomial scale. -/
def change (B : Type) [Field B] [Algebra B L] (p : H →+ H) (c : Multiplicative H →* L) :
    Laurent L H →ₐ[B] Laurent L H :=
  (lift L (Laurent L H) H
    { toFun := fun g ↦ single (p g.toAdd) (c g)
      map_one' := by simp; rfl
      map_mul' := by intro x y; simp [single_mul_single] }).restrictScalars B

@[simp] theorem change_single (B : Type) [Field B] [Algebra B L] (p : H →+ H)
    (c : Multiplicative H →* L) (v : H) (a : L) :
    change B p c (single v a) = single (p v) (a * c (ofAdd v)) := by
  simp [change, Algebra.smul_def, single_mul_single]

/-- A finitely generated subalgebra contains the coefficients of the
whole image of a finite type algebra in a Laurent polynomial algebra. -/
theorem finite_coeff {A : Type} [CommRing A] [Algebra B A] [Algebra.FiniteType B A]
    (f : A →ₐ[B] Laurent L H) :
    ∃ R : Subalgebra B L, Algebra.FiniteType B R ∧
      ∃ g : A →ₐ[B] AddMonoidAlgebra R H, ∀ a, mapAlgHom H R.val (g a) = f a := by
  classical
  obtain ⟨s,hs⟩ := (show (⊤ : Subalgebra B A).FG from Algebra.FiniteType.out)
  let t : Set L := ⋃ a : (s : Set A), (f a).coeff '' (f a).coeff.support
  have ht : t.Finite := Set.finite_iUnion fun a ↦ (Finset.finite_toSet _).image _
  let R := Algebra.adjoin B t
  let j := mapAlgHom H R.val
  have inj : Function.Injective j := by
    intro x y eq
    apply AddMonoidAlgebra.ext
    ext v
    exact (coeff_mapAlgHom _ _ _).symm.trans
      ((congrArg (fun z ↦ z.coeff v) eq).trans (coeff_mapAlgHom _ _ _))
  have mem : ∀ a, f a ∈ j.range := by
    suffices ⊤ ≤ j.range.comap f from fun a ↦ this (Algebra.mem_top)
    rw [← hs]
    apply Algebra.adjoin_le
    intro a ha
    change f a ∈ j.range
    rw [← sum_coeff_single (f a), Finsupp.sum]
    apply Subalgebra.sum_mem
    intro v hv
    have hr : (f a).coeff v ∈ R := Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,v,hv,rfl⟩)
    exact ⟨single v ⟨_, hr⟩, mapAlgHom_single _ _ _⟩
  let g := (AlgEquiv.ofInjective j inj).symm.toAlgHom.comp (f.codRestrict j.range mem)
  refine ⟨R, Algebra.FiniteType.adjoin_of_finite ht, g, fun a ↦ ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective j inj).apply_symm_apply ⟨f a,mem a⟩)

end Descent

end GammaPeriods
