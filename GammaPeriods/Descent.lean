import GammaPeriods.Chart

noncomputable section
open Real
namespace GammaPeriods

namespace Descent
open AddMonoidAlgebra Multiplicative GammaPeriods.Specialization
variable {B L H : Type} [Field B] [Field L] [Algebra B L] [AddCommGroup H]
variable {D : AddSubgroup H} {c : Multiplicative D →* L}
namespace Chart
variable (T : Chart B c) (r : H →+ D) (hr : ∀ v : D, r v = v)

/- Specialize the coefficients of the normalized substitution. One nonzero
coefficient of the denominator is kept nonzero by the weak Nullstellensatz. -/
include hr in
theorem retract [IsAlgClosed B] {b : T.A} (hb : (b : L) ≠ 0) :
    ∃ σ : T.A →ₐ[B] L, σ b ≠ 0 ∧ (∀ v, σ (T.point (ofAdd v)) = value c v) ∧
      ∀ a, ∃ p : Laurent B D, σ a = lift B L D c p := by
  classical
  let f := (normalize B c r).comp T.move
  have hfb : f b ≠ 0 := by
    intro eq
    apply hb
    rw [← T.one b, ← undo B c r]
    exact (congrArg (lift L L D c) eq).trans (map_zero _)
  have := T.ft
  obtain ⟨R, ft, g, hg⟩ := finite_coeff f
  have hgb : g b ≠ 0 := by
    intro eq
    apply hfb
    rw [← hg, eq, map_zero]
  obtain ⟨v,hv⟩ : ∃ v, (g b).coeff v ≠ 0 := by
    by_contra! h
    exact hgb (AddMonoidAlgebra.ext (Finsupp.ext h))
  obtain ⟨φ, hφ⟩ := kPoint_away B hv
  let q := (mapAlgHom D φ).comp g
  let σ := (lift B L D c).comp q
  refine ⟨σ, ?_, ?_, fun a ↦ ⟨q a, rfl⟩⟩
  · intro h
    have he : q b = 0 := T.independent r hr (h.trans (map_zero (lift B L D c)).symm)
    apply hφ
    rw [← coeff_mapAlgHom φ (g b) v]
    change (q b).coeff v = 0
    rw [he]
    rfl
  · intro w
    have hw : g (T.point (ofAdd w)) = single w 1 := by
      have h : mapAlgHom D R.val (g (T.point (ofAdd w))) = mapAlgHom D R.val (single w 1) := by
        rw [hg, mapAlgHom_single, map_one]
        exact T.norm_gen r hr w
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro d
      apply Subtype.ext
      exact (coeff_mapAlgHom _ _ _).symm.trans
        ((congrArg (fun z ↦ z.coeff d) h).trans (coeff_mapAlgHom _ _ _))
    simp [σ, q, hw, value]

include hr in
theorem descend [IsAlgClosed B] {a b : T.A} (hb : (b : L) ≠ 0)
    (hx : IsAlgebraic (genField B c) ((a : L) / b)) :
    ∃ p q : Laurent B D, q ≠ 0 ∧
      (a : L) / b = lift B L D c p / lift B L D c q := by
  obtain ⟨σ, hn, hs, h⟩ := T.retract r hr hb
  obtain ⟨p, hp⟩ := h a
  obtain ⟨q, hq⟩ := h b
  have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hn
  refine ⟨p,q,hq0,?_⟩
  rw [← hp, ← hq]
  have fix : ∀ x ∈ Set.range (value c), At σ x x := by
    rintro _ ⟨v,rfl⟩
    have hfix := At.of_mem σ (T.point (ofAdd v))
    rw [hs] at hfix
    exact hfix
  apply At.eq_of_algebraic fix hx
  · have mem (x : T.A) : σ x ∈ genField B c := by
      obtain ⟨m,hm⟩ := h x
      rw [hm, lift_apply', Finsupp.sum]
      apply IntermediateField.sum_mem
      intro v _
      exact (genField B c).mul_mem ((genField B c).algebraMap_mem _)
        (IntermediateField.subset_adjoin B _ ⟨v, rfl⟩)
    exact (genField B c).div_mem (mem a) (mem b)
  · exact ⟨a,b,hn,div_mul_cancel₀ _ hb,div_mul_cancel₀ _ hn⟩

include hr in
theorem descend_regular [IsAlgClosed B] {a : T.A}
    (hx : IsAlgebraic (genField B c) (a : L)) :
    ∃ p : Laurent B D, T.realize p = a := by
  obtain ⟨σ, _, hs, h⟩ := T.retract r hr (b := 1) (by simp)
  obtain ⟨p, hp⟩ := h a
  refine ⟨p,Subtype.ext ?_⟩
  rw [coe_realize, ← hp]
  symm
  apply At.eq_of_algebraic (f := σ) _ hx _ (At.of_mem σ a)
  swap
  · rw [hp, lift_apply', Finsupp.sum]
    apply IntermediateField.sum_mem
    intro v _
    exact (genField B c).mul_mem ((genField B c).algebraMap_mem _)
      (IntermediateField.subset_adjoin B _ ⟨v, rfl⟩)
  · rintro _ ⟨v,rfl⟩
    have hfix := At.of_mem σ (T.point (ofAdd v))
    rw [hs] at hfix
    exact hfix

end Chart
end Descent

end GammaPeriods
