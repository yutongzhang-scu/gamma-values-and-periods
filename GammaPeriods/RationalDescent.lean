import GammaPeriods.Inversion
import GammaPeriods.Transport

noncomputable section
namespace GammaPeriods.Monodromy
open Transport Matrix Cardinal MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J]


theorem change_countable (R : Type) [Field R] (hr : #R ≤ ℵ₀)
    (a b : R →+* ℂ) : ∃ e : ℂ ≃+* ℂ, ∀ r, e (a r) = b r := by
  obtain ⟨e⟩ := @over_base R ℂ ℂ _ _ _ a.toAlgebra b.toAlgebra _ _ hr mk_complex mk_complex
  exact ⟨@AlgEquiv.toRingEquiv R ℂ ℂ _ _ _ a.toAlgebra b.toAlgebra e,
    @AlgEquiv.commutes R ℂ ℂ _ _ _ a.toAlgebra b.toAlgebra e⟩

theorem move_tr {x : ℂ} (h : Transcendental ℚ x) :
    ∃ a : RatFunc ℚ →+* ℂ, a RatFunc.X = x := by
  let f := (Polynomial.aeval (R := ℚ) x).toRingHom
  have he : nonZeroDivisors (Polynomial ℚ) ≤ Submonoid.comap f (nonZeroDivisors ℂ) := by
    intro p hp
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun e ↦ h ⟨p,nonZeroDivisors.ne_zero hp,e⟩)
  refine ⟨RatFunc.liftRingHom f he,?_⟩
  rw [RatFunc.liftRingHom_X]
  exact Polynomial.aeval_X _

theorem fixed_rat (x : ℂ) (h : ∀ e : ℂ ≃+* ℂ, e x = x) :
    ∃ r : ℚ, algebraMap ℚ ℂ r = x := by
  by_cases hx : IsAlgebraic ℚ x
  · let a : k := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
    have ha : a ∈ (⊥ : IntermediateField ℚ k) := by
      apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
      intro f
      obtain ⟨e,he⟩ := change_countable k countable_base (algebraMap k ℂ)
        ((algebraMap k ℂ).comp f.toRingEquiv.toRingHom)
      exact Subtype.ext ((he a).symm.trans (h e))
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp ha
    exact ⟨r,congrArg Subtype.val hr⟩
  have h' : Transcendental ℚ (x+1) := by
    intro e
    exact hx (by simpa using e.sub isAlgebraic_one)
  obtain ⟨a,ha⟩ := move_tr hx
  obtain ⟨b,hb⟩ := move_tr h'
  have hc : #(RatFunc ℚ) ≤ ℵ₀ := by
    have : Countable (Polynomial ℚ) := Cardinal.mk_le_aleph0_iff.mp (by
      rw [Polynomial.cardinalMk_eq_max]
      exact max_le mk_le_aleph0 le_rfl)
    refine (mk_le_of_injective (f := fun u : RatFunc ℚ ↦ (u.num,u.denom)) ?_).trans mk_le_aleph0
    intro u v e
    rw [← u.num_div_denom,← v.num_div_denom,(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  obtain ⟨e,he⟩ := change_countable _ hc a b
  have H := he RatFunc.X
  rw [ha,hb,h] at H
  exact (one_ne_zero (add_left_cancel (show x+1 = x+0 by rw [add_zero]; exact H.symm))).elim

/-- Descent of equations for an invariant, relatively closed subgroup.
A separating polynomial with minimal support, normalized at one
coefficient, is fixed by every field automorphism. -/
theorem rational_of_stable (G : Submonoid (Matrix J J ℂ)) (hc : Frobenius.Closed G)
    (unit : ∀ g ∈ G, IsUnit g)
    (hs : ∀ g ∈ G, ∀ e : ℂ ≃+* ℂ, g.map e ∈ G) : RationalModel G := by
  classical
  let S := {q : MvPolynomial (J × J) ℚ | ∀ g ∈ G, aeval (entries g) q = 0}
  refine ⟨S,fun g ↦ ⟨fun h ↦ ⟨?_,fun _ hq ↦ hq g h⟩,fun ⟨hu,hg⟩ ↦ hc g hu ?_⟩⟩
  · exact unit _ h
  intro p hp
  by_contra hne
  let T := {f : MvPolynomial (J × J) ℂ |
    (∀ x ∈ G, aeval (entries x) f = 0) ∧ aeval (entries g) f ≠ 0}
  obtain ⟨q,⟨hq,hn⟩,min⟩ := (measure fun f : MvPolynomial (J × J) ℂ ↦
    f.support.card).wf.has_min T ⟨p,hp,hne⟩
  have hq0 : q ≠ 0 := by intro e; simp [e] at hn
  obtain ⟨m,hm⟩ := support_nonempty.mpr hq0
  let r := C (q.coeff m)⁻¹ * q
  have nr : r.coeff m = 1 := by rw [coeff_C_mul,inv_mul_cancel₀ (mem_support_iff.mp hm)]
  have hr : r ∈ T := by
    refine ⟨fun x hx ↦ ?_,?_⟩
    · rw [show r = _ from rfl,map_mul,hq _ hx,mul_zero]
    · rw [show r = _ from rfl,map_mul,aeval_C]
      exact mul_ne_zero (inv_ne_zero (mem_support_iff.mp hm)) hn
  have small (f : MvPolynomial (J × J) ℂ) (hf : ∀ x ∈ G, aeval (entries x) f = 0)
      (hl : f.support ⊆ q.support) (a) (ha : a ∈ q.support) (he : f.coeff a = 0) :
      aeval (entries g) f = 0 := by
    by_contra h
    exact min _ ⟨hf,h⟩ (Finset.card_lt_card ⟨hl,fun e ↦ mem_support_iff.mp (e ha) he⟩)
  have le (a) (ha : a ∉ q.support) : r.coeff a = 0 := by
    rw [show r = _ from rfl,coeff_C_mul,not_not.mp (mt mem_support_iff.mpr ha),mul_zero]
  have fixed (e : ℂ ≃+* ℂ) : MvPolynomial.map e.toRingHom r = r := by
    let f := MvPolynomial.map e.toRingHom r - r
    have hf (x) (hx : x ∈ G) : aeval (entries x) f = 0 := by
      rw [show f = _ from rfl,map_sub,hr.1 _ hx,sub_zero]
      exact (Transport.pull e.symm r x).trans (by rw [hr.1 _ (hs _ hx _),map_zero])
    have hl (a) (ha : a ∉ q.support) : f.coeff a = 0 := by
      rw [show f = _ from rfl,coeff_sub,coeff_map,le _ ha,map_zero,sub_zero]
    have hfg := small f hf (fun a h ↦ Classical.byContradiction fun h' ↦ mem_support_iff.mp h (hl a h')) m hm
      (by rw [show f = _ from rfl,coeff_sub,coeff_map,nr,map_one,sub_self])
    apply sub_eq_zero.mp
    change f = 0
    by_contra hne'
    obtain ⟨a,ha⟩ := support_nonempty.mpr hne'
    let c := r.coeff a / f.coeff a
    have hz (x) (hx : x ∈ G) : aeval (entries x) (r - C c * f) = 0 := by
      rw [map_sub,map_mul _ (C c),hf _ hx,hr.1 _ hx,mul_zero,sub_zero]
    have hsmall := small _ hz (by
      intro b hb
      by_contra hn'
      apply mem_support_iff.mp hb
      rw [coeff_sub,coeff_C_mul _ c,le _ hn',hl _ hn',mul_zero,sub_zero]) a
      (Classical.byContradiction fun h ↦ mem_support_iff.mp ha (hl a h))
      (by rw [coeff_sub,coeff_C_mul _ c,show c = _ from rfl,div_mul_cancel₀ _ (mem_support_iff.mp ha),sub_self])
    rw [map_sub,map_mul _ (C c),hfg,mul_zero,sub_zero] at hsmall
    exact hr.2 hsmall
  choose b hb using fun a ↦ fixed_rat (r.coeff a) fun e ↦ by
    exact (coeff_map e.toRingHom r a).symm.trans (congrArg (fun u : MvPolynomial (J × J) ℂ ↦ u.coeff a) (fixed e))
  let t := ∑ a ∈ r.support, monomial a (b a)
  have ht : MvPolynomial.map (algebraMap ℚ ℂ) t = r := by
    simp only [t,map_sum,map_monomial,hb]
    exact r.as_sum.symm
  apply hr.2
  rw [← ht,aeval_map_algebraMap]
  exact hg _ fun x hx ↦ by rw [← aeval_map_algebraMap ℂ,ht,hr.1 _ hx]

namespace Projected
open SNC
variable {Γ K : Type} [Group Γ] [Fintype K] [DecidableEq K]
  {ρ : Γ →* Matrix J J Two.Q} {M : Matrix J J ℂ} (S : Resolution K ρ M)

theorem base_change (o : OrbitHyp S.π S.P) (g : S.A.G) (e : ℂ ≃+* ℂ) :
    ∃ x : S.A.G, (S.adapted.blocks.R g).map e = S.adapted.blocks.R x := by
  refine ⟨⟨g.val.map e,stable o.rational g.property e⟩,?_⟩
  ext i j
  change e ((g.val S.B.t S.B.t)⁻¹ ^ S.B.b i * g.val (S.B.ι i) (S.B.ι j)) =
    (e (g.val S.B.t S.B.t))⁻¹ ^ S.B.b i * e (g.val (S.B.ι i) (S.B.ι j))
  rw [map_mul,map_pow,map_inv₀]

theorem rational (o : OrbitHyp S.π S.P) :
    RationalModel (component (scalar bridge ρ)) := by
  refine rational_of_stable _ (closed _) (fun _ h ↦ h.1) ?_
  intro g hg e
  refine (hull S _).mpr ⟨hg.1.map e.toRingHom.mapMatrix,?_⟩
  intro p hp
  apply (map_eq_zero_iff _ e.symm.injective).mp
  rw [← Transport.pull]
  apply S.density hg
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,hx⟩ := base_change S o u e
  rw [Transport.pull,hx,hp _ ⟨x,rfl⟩,map_zero]

/-- The rational model and the polynomial implication of (O) both
descend to the relative system. -/
theorem lemma_3_1 (o : OrbitHyp S.π S.P) : OrbitHyp ρ M :=
  ⟨rational S o,S.lemma_3_1 o⟩

end Projected

end GammaPeriods.Monodromy
