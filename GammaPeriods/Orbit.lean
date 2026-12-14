import GammaPeriods.Descent

noncomputable section
open Real
namespace GammaPeriods

namespace Descent
open AddMonoidAlgebra Multiplicative GammaPeriods.Specialization
variable {B L H : Type} [Field B] [Field L] [Algebra B L] [AddCommGroup H]
variable {D : AddSubgroup H} {c : Multiplicative D →* L}
namespace Chart
variable (T : Chart B c) (r : H →+ D) (hr : ∀ v : D, r v = v)

theorem move_realize_coeff (p : Laurent B D) (v : D) :
    (T.move (T.realize p)).coeff (v : H) = algebraMap B L (p.coeff v) * value c v := by
  classical
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add u a p _ _ ih =>
    rw [map_add, map_add, move_realize_single, coeff_add, Finsupp.add_apply, ih,
      coeff_add, Finsupp.add_apply, map_add, add_mul]
    by_cases h : u = v
    · subst u; simp
    · have hh : (u : H) ≠ (v : H) := mt Subtype.ext h
      simp [coeff_single, h, hh]

theorem lift_mem (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L)
    (p : Laurent B D) : lift B L D c p ∈ genField B c := by
  rw [lift_apply', Finsupp.sum]
  apply IntermediateField.sum_mem
  intro v _
  exact (genField B c).mul_mem ((genField B c).algebraMap_mem _)
    (IntermediateField.subset_adjoin B _ ⟨v, rfl⟩)

end Chart

/-- Exponents allowed for polynomial presentations, as a submonoid of D. -/
def cone (D : AddSubgroup H) (E : AddSubmonoid H) : AddSubmonoid D :=
  E.comap D.subtype

def coneEval (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L)
    (E : AddSubmonoid H) : AddMonoidAlgebra B (cone D E) →ₐ[B] L :=
  (lift B L D c).comp (mapDomainAlgHom B B (cone D E).subtype)

@[simp] theorem coneEval_single (B : Type) [Field B] [Algebra B L]
    (c : Multiplicative D →* L) (E : AddSubmonoid H) (v : cone D E) (a : B) :
    coneEval B c E (single v a) = (algebraMap B L a) * value c v := by
  simp [coneEval, value, Algebra.smul_def]

theorem coneEval_inj {E : AddSubmonoid H} (h : Function.Injective (lift B L D c)) :
    Function.Injective (coneEval B c E) :=
  h.comp (mapDomain_injective (Subtype.val_injective (p := (· ∈ cone D E))))

variable {P : Subalgebra B L} {E : AddSubmonoid H}

/-- One finite system can accommodate any two selected periods and the
fixed CM periods. Its entries preserve relations via the algebra homomorphism
`move`. The algebra A may also contain inverses of CM periods. -/
def EffectiveOrbit (P : Subalgebra B L) (c : Multiplicative D →* L)
    (E : AddSubmonoid H) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∃ T : Chart B c, ∃ u v : T.A, (u : L) = a ∧ (v : L) = b ∧
    ∀ z ∈ (T.move u).coeff.support, z ∈ E

abbrev Fr (P : Subalgebra B L) : IntermediateField B L := IntermediateField.adjoin B (P : Set L)

theorem mem_Fr {x : L} : x ∈ Fr P ↔ ∃ a ∈ P, ∃ b ∈ P, b ≠ 0 ∧ x = a/b := by
  rw [Fr, IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    by_cases h : b = 0
    · exact ⟨0,P.zero_mem,1,P.one_mem,one_ne_zero,by simp [h]⟩
    · exact ⟨a,ha,b,hb,h,rfl⟩
  · rintro ⟨a,ha,b,hb,_,hx⟩
    exact ⟨a,ha,b,hb,hx⟩

theorem subset_Fr : (P : Set L) ⊆ (Fr P : Set L) := IntermediateField.subset_adjoin _ _

theorem orbit_independent (h : EffectiveOrbit P c E) (r : H →+ D) (hr : ∀ v : D, r v = v) :
    Function.Injective (lift B L D c) := by
  obtain ⟨T,_⟩ := h 0 P.zero_mem 1 P.one_mem
  exact T.independent r hr

theorem orbit_field [IsAlgClosed B] (h : EffectiveOrbit P c E) (r : H →+ D)
    (hr : ∀ v : D, r v = v) (hc : ∀ v, value c v ∈ Fr P) {x : L} :
    x ∈ Fr P ∧ IsAlgebraic (genField B c) x ↔ x ∈ genField B c := by
  constructor
  · rintro ⟨hx,ha⟩
    obtain ⟨a,ha',b,hb,hb',rfl⟩ := mem_Fr.mp hx
    obtain ⟨T,u,v,rfl,rfl,_⟩ := h a ha' b hb
    obtain ⟨p,q,_,eq⟩ := T.descend r hr hb' ha
    rw [eq]
    exact (genField B c).div_mem (Chart.lift_mem B c _) (Chart.lift_mem B c _)
  · intro hx
    refine ⟨?_, algebraic_of_mem hx⟩
    have le : genField B c ≤ Fr P := IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hc)
    exact le hx

theorem orbit_ring [IsAlgClosed B] (h : EffectiveOrbit P c E) (r : H →+ D)
    (hr : ∀ v : D, r v = v) (hc : ∀ v : D, (v : H) ∈ E → value c v ∈ P) {x : L} :
    x ∈ P ∧ IsAlgebraic (genField B c) x ↔ x ∈ (coneEval B c E).range := by
  constructor
  · rintro ⟨hx,ha⟩
    obtain ⟨T,u,v,rfl,_,hs⟩ := h x hx 1 P.one_mem
    obtain ⟨p,rfl⟩ := T.descend_regular r hr ha
    rw [Chart.coe_realize, lift_apply', Finsupp.sum]
    apply Subalgebra.sum_mem
    intro w hw
    have hw' : (w : H) ∈ (T.move (T.realize p)).coeff.support := by
      rw [Finsupp.mem_support_iff, T.move_realize_coeff]
      exact mul_ne_zero ((map_ne_zero (algebraMap B L)).mpr (Finsupp.mem_support_iff.mp hw)) (value_ne c w)
    exact ⟨single ⟨w,hs _ hw'⟩ (p.coeff w), coneEval_single B c E _ _⟩
  · rintro ⟨p,rfl⟩
    refine ⟨?_, algebraic_of_mem (Chart.lift_mem B c (mapDomainAlgHom B B (cone D E).subtype p))⟩
    change coneEval B c E p ∈ P
    induction p using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add v a p _ _ ih =>
      rw [map_add, coneEval_single]
      exact P.add_mem (P.mul_mem (P.algebraMap_mem _) (hc _ v.property)) ih

end Descent

end GammaPeriods
