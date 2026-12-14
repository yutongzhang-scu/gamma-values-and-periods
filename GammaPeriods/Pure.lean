import GammaPeriods.Basis
import GammaPeriods.CM
import GammaPeriods.Trdeg

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open IntermediateField AddMonoidAlgebra
variable [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}
variable (O : EffectiveOrbit P c (positive N))

def expMap : (I N →₀ ℕ) →+ D N :=
  basis.repr.symm.toAddEquiv.toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom)

theorem exp_inj : Function.Injective (expMap (N := N)) := by
  apply basis.repr.symm.injective.comp
  exact Finsupp.mapRange_injective (fun n : ℕ ↦ (n:ℤ)) rfl Nat.cast_injective

theorem exp_X (i : I N) : expMap (Finsupp.single i 1) = basis i := by
  change basis.repr.symm (Finsupp.mapRange (fun n : ℕ ↦ (n:ℤ)) rfl (Finsupp.single i 1)) = _
  rw [Finsupp.mapRange_single,Nat.cast_one,Module.Basis.repr_symm_single,one_smul]

abbrev generators (c : Char N) := fun i : I N ↦ value c (basis i)

include O in
theorem independent : AlgebraicIndependent k (generators c) := by
  let f := mapDomainAlgHom k k (expMap (N := N))
  have he : MvPolynomial.aeval (R := k) (generators c) = (lift k ℂ (D N) c).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply]
    change _ = lift k ℂ (D N) c (mapDomain expMap (single (Finsupp.single i 1) 1))
    rw [mapDomain_single,exp_X,lift_single,one_smul]
    rfl
  rw [AlgebraicIndependent,he]
  exact (orbit_independent O retract retract_id).comp (mapDomain_injective exp_inj)

variable [NeZero N]
theorem generated (c : Char N) :
    genField k c = adjoin k (Set.range (generators c)) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    let A := adjoin k (Set.range (generators c))
    have h (s : Finset (I N)) : value c (∑ i ∈ s, (basis.repr v) i • basis i) ∈ A := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [value]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,value_add]
        apply A.mul_mem _ ih
        have e : value c ((basis.repr v) i • basis i) = generators c i ^ (basis.repr v) i :=
          c.map_zpow _ _
        rw [e]
        exact A.pow_mem (subset_adjoin _ _ ⟨i,rfl⟩) _
    have hh := h Finset.univ
    rw [Module.Basis.sum_repr] at hh
    exact hh
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin k _ ⟨basis i,rfl⟩

include O in
theorem transcendence_degree :
    Algebra.trdeg k (genField k c) = ↑(1 + N.totient / 2 : ℕ) := by
  rw [generated,← card_I,← Cardinal.mk_fintype]
  apply le_antisymm (trdeg_generated_le k _)
  let A := adjoin k (Set.range (generators c))
  let x : I N → A := fun i ↦ ⟨generators c i,subset_adjoin k _ ⟨i,rfl⟩⟩
  have h : AlgebraicIndependent k x := AlgebraicIndependent.of_comp A.val (independent O)
  exact h.cardinalMk_le_trdeg

end GammaPeriods.Weights
