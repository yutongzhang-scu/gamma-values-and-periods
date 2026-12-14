import GammaPeriods.References

noncomputable section
namespace GammaPeriods
open MvPolynomial IntermediateField

/-- If the entries of a family of matrices satisfy the same relations as
a point, their transcendence degree over ℂ bounds that of the point over k
from below in the sense dim(orbit) ≤ trdeg(point). -/
theorem orbit_lower {ι G : Type} [Finite ι] {α : ι → ℂ} {β : ι → G → ℂ}
    (O : Preserves k α β) [IsDomain (Algebra.adjoin ℂ (Set.range β))] :
    Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range β)) ≤
      Algebra.trdeg k (adjoin k (Set.range α)) := by
  obtain ⟨d,hd,s,hs⟩ := coords_exist β
  let A := (aeval (R := k) α).range
  let F := (aeval (R := k) α).rangeRestrict
  obtain ⟨f,hf⟩ := O.exists_map
  let y : Fin d → A := fun i ↦ F (X (s i))
  have hy : AlgebraicIndependent k y := by
    apply independent_pullback f.toRingHom (algebraMap k ℂ) (algebraMap k ℂ).injective
    · ext z g
      exact congrFun (f.commutes z) g
    · have e : ⇑f.toRingHom ∘ y = β ∘ s := by
        funext i
        change f ((aeval α).rangeRestrict (X (s i))) = _
        rw [hf,aeval_X]
        rfl
      rwa [e]
  have le : A ≤ (adjoin k (Set.range α)).toSubalgebra := by
    rw [show A = _ from (Algebra.adjoin_range_eq_range_aeval k α).symm]
    exact Algebra.adjoin_le (subset_adjoin k _)
  rw [hd,← Fintype.card_fin d,← Cardinal.mk_fintype]
  exact hy.cardinalMk_le_trdeg.trans
    (trdeg_le_of_injective (Subalgebra.inclusion le) (Subalgebra.inclusion_injective le))

namespace Monodromy
open Transport
variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J]
  {ρ : Γ →* Matrix J J Two.Q} {P : Matrix J J ℂ}

theorem O.lower (o : O ρ P) (h : IsUnit P.det) :
    Zariski.dimension (scalar bridge ρ) ≤
      Algebra.trdeg k (adjoin k (Set.range (entries P))) := by
  let A := absolute (scalar bridge ρ) P
  have eq : Zariski.dimension (scalar bridge ρ) = Algebra.trdeg ℂ (A.ringOf A.M) := by
    rw [A.ring_eq h,Zariski.dimension,Zariski.matrices_eq]
    have e : A.coordRing = functions (component (scalar bridge ρ)) := by
      unfold Absolute.coordRing Absolute.ringOf Absolute.orbit
      simp only [Matrix.mul_one]
      rfl
    rw [e]
    rfl
  have : IsDomain (Algebra.adjoin ℂ (Set.range (A.orbit A.M))) := by
    change IsDomain (A.ringOf A.M)
    rw [A.ring_eq h]
    exact domain _ _
  rw [eq]
  apply orbit_lower (β := A.orbit A.M)
  exact Preserves.pi (fun g ↦ ((O_equiv _ _).mp o).relations _ g.property)

theorem O.equality (o : O ρ P) (h : IsUnit P.det)
    (u : Zariski.bound (scalar bridge ρ) P) :
    Algebra.trdeg k (adjoin k (Set.range (entries P))) =
      Zariski.dimension (scalar bridge ρ) :=
  le_antisymm u (o.lower h)

end Monodromy
end GammaPeriods
