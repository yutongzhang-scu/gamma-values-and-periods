import GammaPeriods.Basic

noncomputable section
namespace GammaPeriods.Transport
open Cardinal Filter

theorem dense_card {X Y : Type} [TopologicalSpace Y] [FrechetUrysohnSpace Y] [T2Space Y]
    {f : X → Y} (h : DenseRange f) (hx : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  have exists_seq (y : Y) : ∃ u : ℕ → X, Tendsto (f ∘ u) atTop (nhds y) := by
    obtain ⟨v,hv,he⟩ := mem_closure_iff_seq_limit.mp (h y)
    choose u hu using hv
    exact ⟨u,by rwa [show f ∘ u = v from funext hu]⟩
  choose u hu using exists_seq
  have hi : Function.Injective u := by
    intro x y hxy
    exact tendsto_nhds_unique (hu x) (by rw [hxy]; exact hu y)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right hx).trans_eq continuum_power_aleph0

theorem padic_card (p : ℕ) [Fact p.Prime] : #(ℂ_[p]) = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField _)
  have h : #(ℚ_[p]) ≤ 𝔠 := dense_card (Padic.denseRange_ratCast p)
    (mk_le_aleph0.trans aleph0_lt_continuum.le)
  have h' : #(PadicAlgCl p) ≤ 𝔠 := by
    rw [← Algebraic.cardinalMk_of_infinite ℚ_[p] (PadicAlgCl p)] at h
    exact (mk_le_of_injective (f := fun x : PadicAlgCl p ↦
      (⟨x,Algebra.IsAlgebraic.isAlgebraic x⟩ : {x : PadicAlgCl p // IsAlgebraic ℚ_[p] x}))
      (fun _ _ e ↦ congrArg Subtype.val e)).trans h
  exact dense_card UniformSpace.Completion.denseRange_coe h'

end GammaPeriods.Transport

noncomputable section
namespace GammaPeriods.Transport
open Cardinal Filter

/-- Equicardinal algebraically closed extensions of a countable field. -/
theorem over_base (R K L : Type) [Field R] [Field K] [Field L] [Algebra R K] [Algebra R L]
    [IsAlgClosed K] [IsAlgClosed L] (hr : #R ≤ ℵ₀) (hk : #K = 𝔠) (hl : #L = 𝔠) :
    Nonempty (K ≃ₐ[R] L) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R L
  have es := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hs hr (hk.symm ▸ aleph0_lt_continuum)
  have et := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    ht hr (hl.symm ▸ aleph0_lt_continuum)
  obtain ⟨e⟩ := Cardinal.eq.mp (show #s = #t by rw [← es,← et,hk,hl])
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let r : MvPolynomial s R ≃ₐ[R] MvPolynomial t R :=
    AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
      (by ext; simp) (by ext; simp)
  let u := hs.1.aevalEquiv.symm.trans (r.trans ht.1.aevalEquiv)
  let a := IsAlgClosure.equivOfEquiv K L u.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := a) ?_⟩
  intro x
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L u.toRingEquiv
    (algebraMap R (Algebra.adjoin R (Set.range ((↑) : s → K))) x)
  change a (algebraMap R K x) = (algebraMap (Algebra.adjoin R (Set.range ((↑) : t → L))) L)
    (u (algebraMap R (Algebra.adjoin R (Set.range ((↑) : s → K))) x)) at h
  rw [u.commutes] at h
  exact h

end GammaPeriods.Transport

noncomputable section
namespace GammaPeriods.Transport
open Cardinal Filter

theorem countable_base : #k ≤ ℵ₀ := by
  refine le_trans ?_ (Cardinal.mk_le_aleph0 (α := ℚ))
  rw [← Algebraic.cardinalMk_of_infinite ℚ ℂ]
  exact mk_le_of_injective (f := fun x : k ↦
    (⟨x.val,mem_algebraicClosure_iff.mp x.property⟩ : {x : ℂ // IsAlgebraic ℚ x}))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun y : {x : ℂ // IsAlgebraic ℚ x} ↦ y.val) e))

/-- This is an abstract field isomorphism, with no continuity requirement. -/
theorem extend {p : ℕ} [Fact p.Prime] (ι : k →+* ℂ_[p]) :
    ∃ e : ℂ_[p] ≃+* ℂ, ∀ x : k, e (ι x) = algebraMap k ℂ x := by
  let : Algebra k ℂ_[p] := ι.toAlgebra
  obtain ⟨e⟩ := over_base k ℂ_[p] ℂ countable_base (padic_card p) mk_complex
  exact ⟨e.toRingEquiv,e.commutes⟩

theorem two (ι : k →+* ℂ_[2]) :
    ∃ e : ℂ_[2] ≃+* ℂ, ∀ x : k, e (ι x) = algebraMap k ℂ x := extend ι

end GammaPeriods.Transport
