import GammaPeriods.Squares
import GammaPeriods.RationalDescent
import GammaPeriods.Zariski

noncomputable section
namespace GammaPeriods.Monodromy
open Transport Matrix MvPolynomial
variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 600000
variable (π : Γ →* Matrix J J Two.Q)

section
variable {K L I : Type} [Field K] [Field L] [Algebra K L]

/-- Defining equations over the ground field suffice after extension.
Expand each coefficient in a common basis and separate the coordinates. -/
theorem hull_extension (s : Set (I → K)) (x : I → L) :
    (∀ p : MvPolynomial I L,
      (∀ a ∈ s, eval ((algebraMap K L) ∘ a) p = 0) → eval x p = 0) ↔
    (∀ p : MvPolynomial I K,
      (∀ a ∈ s, eval a p = 0) → aeval x p = 0) := by
  classical
  constructor
  · intro h p hp
    rw [aeval_def,← eval_map]
    apply h
    intro a ha
    rw [← map_eval,hp _ ha,map_zero]
  intro h p hp
  let B := Module.Basis.ofVectorSpace K L
  have lift (i : Module.Basis.ofVectorSpaceIndex K L) (a : I → K) :
      eval a (∑ d ∈ p.support, monomial d (B.repr (p.coeff d) i)) =
        B.repr (eval ((algebraMap K L) ∘ a) p) i := by
    conv_rhs => rw [as_sum p]
    simp only [map_sum,eval_monomial,Finsupp.finsetSum_apply,Function.comp_apply,
      Finsupp.prod,← map_pow,← map_prod]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_comm (p.coeff d),← Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  let u := p.support.biUnion fun d ↦ (B.repr (p.coeff d)).support
  have rep (d) (hd : d ∈ p.support) :
      ∑ i ∈ u, B.repr (p.coeff d) i • B i = p.coeff d := by
    have e := B.linearCombination_repr (p.coeff d)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at e
    refine Eq.trans ?_ e
    exact (Finset.sum_subset
      (show (B.repr (p.coeff d)).support ⊆ u from fun i hi ↦ Finset.mem_biUnion.mpr ⟨d,hd,hi⟩)
      (f := fun i ↦ B.repr (p.coeff d) i • B i)
      (by intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi,zero_smul])).symm
  have zero (i : Module.Basis.ofVectorSpaceIndex K L) :
      aeval x (∑ d ∈ p.support, monomial d (B.repr (p.coeff d) i)) = 0 := by
    apply h
    intro a ha
    rw [lift i a,hp _ ha,map_zero,Finsupp.zero_apply]
  have z := Finset.sum_eq_zero (s := u)
    (f := fun i ↦ B i * aeval x (∑ d ∈ p.support, monomial d (B.repr (p.coeff d) i)))
    (fun i _ ↦ mul_eq_zero_of_right _ (zero i))
  simp only [map_sum,aeval_monomial,Finset.mul_sum,← mul_assoc] at z
  rw [Finset.sum_comm] at z
  conv_lhs => rw [as_sum p]
  rw [map_sum,← z]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial,← Finset.sum_mul]
  congr 1
  exact (rep d hd).symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def,mul_comm])
end

abbrev coords {F : Type} (A : Matrix J J F) (i : J × J) := A i.1 i.2

/-- The equations of the connected 2-adic algebraic monodromy group
evaluated at completed algebraic closure points. -/
def G₂ (x : Matrix J J Two.C) : Prop :=
  IsUnit x ∧ ∀ H : Subgroup Γ, H.FiniteIndex → ∀ f : MvPolynomial (J × J) Two.Q,
    (∀ g ∈ H, eval (coords (π g)) f = 0) → aeval (coords x) f = 0

theorem scalar_hull (e : Two.C ≃+* ℂ) (H : Subgroup Γ) (x : Matrix J J Two.C) :
    InHull (MonoidHom.mrange ((scalar e π).comp H.subtype)) (x.map e) ↔
      ∀ f : MvPolynomial (J × J) Two.Q,
        (∀ g ∈ H, eval (coords (π g)) f = 0) → aeval (coords x) f = 0 := by
  let s := (coords ∘ π) '' (H : Set Γ)
  have t : (∀ f : MvPolynomial (J × J) Two.Q, (∀ g ∈ H, eval (coords (π g)) f = 0) →
        aeval (coords x) f = 0) ↔
      ∀ f : MvPolynomial (J × J) Two.Q, (∀ a ∈ s, eval a f = 0) → aeval (coords x) f = 0 := by
    simp only [s,Set.forall_mem_image,Function.comp_apply,SetLike.mem_coe]
  rw [t,← hull_extension]
  have val (A : Matrix J J Two.C) (p : MvPolynomial (J × J) Two.C) :
      aeval (entries (A.map e)) (MvPolynomial.map e.toRingHom p) = 0 ↔ eval (coords A) p = 0 := by
    rw [aeval_eq_eval,show entries (A.map e) = e.toRingHom ∘ coords A from rfl,
      ← map_eval,map_eq_zero_iff e.toRingHom e.injective]
  constructor
  · intro h f hf
    apply (val _ _).mp
    apply h
    rintro _ ⟨g,rfl⟩
    exact (val (padic π g.val) f).mpr (hf _ ⟨g.val,g.property,rfl⟩)
  · intro h f hf
    obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective e.toRingHom e.surjective f
    apply (val _ _).mpr
    apply h
    rintro _ ⟨g,hg,rfl⟩
    exact (val (padic π g) _).mp (hf (scalar e π g) ⟨⟨g,hg⟩,rfl⟩)

theorem base_extension (e : Two.C ≃+* ℂ) (x : Matrix J J Two.C) :
    x.map e ∈ Zariski.matrices (scalar e π) ↔ G₂ π x := by
  rw [Zariski.matrices_eq]
  constructor
  · intro h
    have u : IsUnit ((x.map e).map e.symm) := h.1.map e.symm.toRingHom.mapMatrix
    simp only [Matrix.map_map,Function.comp_def,RingEquiv.symm_apply_apply] at u
    exact ⟨u,fun H hu ↦ (scalar_hull π e H x).mp (h.2 H hu)⟩
  · rintro ⟨u,h⟩
    exact ⟨u.map e.toRingHom.mapMatrix,fun H hu ↦ (scalar_hull π e H x).mpr (h H hu)⟩

def equations {F : Type} [Field F] [CharZero F] (s : Set (MvPolynomial (J × J) ℚ))
    (x : Matrix J J F) : Prop :=
  IsUnit x ∧ ∀ f ∈ s, aeval (coords x) f = 0

theorem equations_map (e : Two.C ≃+* ℂ) (s : Set (MvPolynomial (J × J) ℚ))
    (x : Matrix J J Two.C) : equations s (x.map e) ↔ equations s x := by
  have he (p : MvPolynomial (J × J) ℚ) :
      aeval (coords (x.map e)) p = e.toRingHom (aeval (coords x) p) := by
    rw [aeval_def,aeval_def,eval₂_comp_left,RingHom.ext_rat (e.toRingHom.comp
      (algebraMap ℚ Two.C)) (algebraMap ℚ ℂ)]
    rfl
  unfold equations
  simp_rw [he,map_eq_zero_iff e.toRingHom e.injective]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    have u : IsUnit ((x.map e).map e.symm) := h.map e.symm.toRingHom.mapMatrix
    simpa [Matrix.map_map,Function.comp_def] using u
  exact fun h ↦ h.map e.toRingHom.mapMatrix

/-- (O) in equations, with no choice of isomorphism between the two
algebraically closed fields in its statement. -/
def O (P : Matrix J J ℂ) : Prop :=
  ∃ s : Set (MvPolynomial (J × J) ℚ),
    (∀ x, G₂ π x ↔ equations s x) ∧
    ∀ f : MvPolynomial (J × J) k, aeval (entries P) f = 0 →
      ∀ g : Matrix J J ℂ, equations s g → aeval (entries (g * P)) f = 0

theorem descends (e : Two.C ≃+* ℂ) (s : Set (MvPolynomial (J × J) ℚ)) :
    (∀ x, G₂ π x ↔ equations s x) ↔
      ∀ g, g ∈ Zariski.matrices (scalar e π) ↔ equations s g := by
  constructor
  · intro h g
    let x := g.map e.symm
    have he : x.map e = g := by simp [x,Matrix.map_map,Function.comp_def]
    rw [← he,base_extension,equations_map,h]
  · intro h x
    rw [← base_extension π e, h, equations_map]

theorem O_iff (e : Two.C ≃+* ℂ) (P : Matrix J J ℂ) :
    O π P ↔ Zariski.orbit (scalar e π) P := by
  unfold O Zariski.orbit
  constructor
  · rintro ⟨s,hs,h⟩
    have hm := (descends π e s).mp hs
    exact ⟨⟨s,hm⟩,fun f hf g hg ↦ h _ hf g.mat ((hm _).mp ⟨g.unit,hg⟩)⟩
  · rintro ⟨⟨s,hs⟩,h⟩
    refine ⟨s,(descends π e s).mpr hs,fun f hf g hg ↦ ?_⟩
    obtain ⟨hu,hm⟩ := (hs g).mpr hg
    exact h f hf ⟨g,hu⟩ hm

theorem O_equiv (P : Matrix J J ℂ) : O π P ↔ OrbitHyp π P :=
  (O_iff π bridge P).trans (Zariski.orbit_iff π P)

/-- Lemma 3.1, with the 2-adic equations and the complex relations
both quantified, for a comparison diagram over a common field. -/
theorem relative {K : Type} [Fintype K] [DecidableEq K]
    {M : Matrix J J ℂ} (D : SNC.ComparisonDiagram K π M) (o : O D.π D.P) : O π M :=
  (O_equiv _ _).mpr (Projected.lemma_3_1 D.resolution ((O_equiv _ _).mp o))

end GammaPeriods.Monodromy
