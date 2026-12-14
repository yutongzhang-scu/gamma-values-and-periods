import GammaPeriods.Basic

noncomputable section
namespace GammaPeriods
open MvPolynomial

/-- Polynomial relations over the coefficient field survive the substitution. -/
def Preserves {ι : Type} (B : Type) [Field B] {R S : Type} [CommRing R] [CommRing S]
    [Algebra B R] [Algebra B S] (a : ι → R) (b : ι → S) : Prop :=
  ∀ p : MvPolynomial ι B, aeval a p = 0 → aeval b p = 0

namespace Preserves
variable {ι : Type} {B : Type} [Field B] {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra B R] [Algebra B S] [Algebra B T] {a : ι → R} {b : ι → S}

theorem eq (h : Preserves B a b) {p q : MvPolynomial ι B} (e : aeval a p = aeval a q) :
    aeval b p = aeval b q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h _ (by rw [map_sub,e,sub_self])

theorem exists_map (h : Preserves B a b) :
    ∃ f : (aeval (R := B) a).range →ₐ[B] S, ∀ p, f ((aeval a).rangeRestrict p) = aeval b p := by
  let g := (aeval (R := B) a).rangeRestrict
  have hker : RingHom.ker g.toRingHom ≤ RingHom.ker (aeval (R := B) b).toRingHom := by
    intro p hp
    exact h p (congrArg Subtype.val (show g p = 0 from hp))
  exact ⟨AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) _ hker,
    fun p ↦ AlgHom.liftOfSurjective_apply _ _ _ _ _⟩

theorem pi {G : Type} {β : ι → G → S} (h : ∀ g, Preserves B a (fun i ↦ β i g)) :
    Preserves B a β := by
  intro p hp
  funext g
  change ((Pi.evalAlgHom B (fun _ : G ↦ S) g).comp (aeval β)) p = 0
  rw [comp_aeval]
  exact h g p hp

end Preserves
end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial
variable {ι R S : Type} [CommRing R] [CommRing S]

/-- Independence pulls back provided coefficients inject into the new constants. -/
theorem independent_pullback {B L : Type} [CommRing B] [CommRing L]
    [Algebra B R] [Algebra L S]
    (f : R →+* S) (j : B →+* L) (hj : Function.Injective j)
    (hc : f.comp (algebraMap B R) = (algebraMap L S).comp j)
    {y : ι → R} (hy : AlgebraicIndependent L (f ∘ y)) :
    AlgebraicIndependent B y := by
  intro p q hp
  apply map_injective j hj
  apply hy
  change aeval y p = aeval y q at hp
  have e := congrArg f hp
  simp only [aeval_def,eval₂_comp_left,hc] at e
  simpa only [aeval_def,eval₂_map] using e

end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial
variable {ι G : Type} {α : ι → ℂ} {β : ι → G → ℂ}

/-- An orbit invariant is algebraic if the orbit supplies as many independent
coordinates as the upper bound permits. No base change of varieties is needed. -/
theorem invariant_alg {d : ℕ} (O : Preserves k α β)
    (U : Algebra.trdeg k (aeval (R := k) α).range ≤ d)
    (s : Fin d → ι) (h : AlgebraicIndependent ℂ (β ∘ s))
    (p : MvPolynomial ι k) (hp : aeval β p = fun _ ↦ aeval α p) :
    IsAlgebraic k (aeval α p) := by
  let A := (aeval (R := k) α).range
  let F := (aeval (R := k) α).rangeRestrict
  obtain ⟨f,hf⟩ := O.exists_map
  let x : Unit → A := fun _ ↦ F p
  let y : Fin d → A := fun i ↦ F (X (s i))
  let B := Algebra.adjoin k (Set.range x)
  let j : B →+* ℂ := A.val.toRingHom.comp B.val.toRingHom
  have hj : Function.Injective j := fun _ _ e ↦ Subtype.ext (Subtype.ext e)
  have hc : f.toRingHom.comp (algebraMap B A) = (algebraMap ℂ (G → ℂ)).comp j := by
    ext z g
    change f (z : A) g = ((z : A) : ℂ)
    obtain ⟨z,hz⟩ := z
    change f z g = (z : ℂ)
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨_,rfl⟩ := ha
      change f ((aeval α).rangeRestrict p) g = aeval α p
      rw [hf,hp]
    | algebraMap r => rw [AlgHom.commutes]; rfl
    | add a b _ _ ha hb => simp [ha,hb]
    | mul a b _ _ ha hb => simp [ha,hb]
  have hy : AlgebraicIndependent B y := by
    apply independent_pullback f.toRingHom j hj hc
    have e : (⇑f.toRingHom ∘ y) = β ∘ s := by
      funext i
      change f ((aeval α).rangeRestrict (X (s i))) = _
      rw [hf,aeval_X]; rfl
    rw [e]
    exact h
  by_contra hx
  have hxi : AlgebraicIndependent k x := by
    apply AlgebraicIndependent.of_comp A.val
    exact (algebraicIndependent_singleton_iff ()).mpr hx
  have le := (hxi.sumElim hy).cardinalMk_le_trdeg.trans U
  simp at le

end GammaPeriods
