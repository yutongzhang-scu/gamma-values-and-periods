import GammaPeriods.Simultaneous
import GammaPeriods.Pullback

noncomputable section
namespace GammaPeriods.Article
open Matrix MvPolynomial Monodromy Transport Descent Weights KZ Realization Fermat
open AddMonoidAlgebra
variable {I : Type} {C : Catalogue}

/-- The normalized cycle periods and finitely many arbitrary periods share
a single substitution. The chosen order of the factors is fixed. -/
theorem ComparisonFacts.finite_motion (R : ComparisonFacts C) (o : C.O)
    (N : ℕ) [NeZero N] [Fact (2 < N)] [Fintype I] (x : I → ℂ)
    (hx : ∀ i, x i ∈ periods) :
    ∃ b : I → Lor N, (∀ i, atOne k (b i) = x i) ∧
      (∀ i v, v ∈ (b i).coeff.support → 0 ≤ v) ∧
      ∀ t, Preserves k (Sum.elim x (scalar N)) (Sum.elim (fun i ↦ evalT t (b i))
        (fun j ↦ scalar N j * monomial (weight N j) t)) := by
  classical
  obtain ⟨S,_,B,_,G,_,hg,hpres,he,hf⟩ := R.substitution o N x hx
  let F := B.forms
  let g := ordered (fun h ↦ ⇑(G h).act) Finset.univ.toList
  have line (a : Idx N) :
      ∃ p : MvPolynomial (S.J × S.J) k, aeval (entries S.M) p = scalar N a ∧
        ∀ t, aeval (entries (g t * S.M)) p = scalar N a * monomial (weight N a) t := by
    obtain ⟨r,hr⟩ := F.read a
    obtain ⟨c,_,hc⟩ := scale_cycle F.root a
    let f : Pairing S.J := ⟨r,F.deRham a⟩
    have h (t) : g t *ᵥ f.vector S.M = monomial (weight N a) t • f.vector S.M := by
      obtain ⟨z,hz⟩ := F.compare a
      have ei : (fun h ↦ F.p h a) = weight N a := by
        funext h
        rw [F.indices,cycleIndex_eq]
      have u := he a t
      change g t *ᵥ (fun l ↦ algebraMap k ℂ (F.V.v a l)) =
        monomial (fun h ↦ F.p h a) t • (fun l ↦ algebraMap k ℂ (F.V.v a l)) at u
      rw [ei] at u
      change f.vector S.M = _ at hz
      rw [hz]
      change g t *ᵥ (z • (fun i : S.J ↦ algebraMap k ℂ (F.V.v a i))) = _
      rw [mulVec_smul,u]
      exact smul_comm z (monomial (weight N a) t) (fun i : S.J ↦ algebraMap k ℂ (F.V.v a i))
    change f.read (f.vector S.M) = _ at hr
    refine ⟨MvPolynomial.C c * f.poly,?_,fun t ↦ ?_⟩
    · rw [map_mul,aeval_C,Pairing.eval,hr,hc]
    · have u : f.vector (g t * S.M) = g t *ᵥ f.vector S.M := (mulVec_mulVec _ _ _).symm
      rw [map_mul,aeval_C,Pairing.eval,u,h,Pairing.read_smul,hr,hc,mul_assoc]
  choose p hp hpt using line
  choose f hX hf' using hf
  choose b hb e using hf'
  refine ⟨b,fun i ↦ ?_,fun i ↦ poly_support (hb i),fun t ↦ ?_⟩
  · rw [← eval_one,e]
    simp only [hg,one_mul,hX]
  · apply (hpres t).fractions (Sum.elim f p) (fun _ ↦ 1)
    · rintro (i|a) <;> simp [hX,hp]
    · rintro (i|a)
      · simp [e]
      · simp only [Sum.elim_inr,map_one,mul_one]
        exact (hpt a t).symm
    · simp

variable {N : ℕ} [NeZero N] [Fact (2 < N)] {c : Weights.Char N}

/-- Simultaneous version of the scaling formula in §4. A single finite type
algebra and one homomorphism to the Laurent ring work for the whole family
and every lattice representative. No hypothesis on a CM realization is needed. -/
theorem ComparisonFacts.scaling (R : ComparisonFacts C) (o : C.O)
    (r : realizes c) [Fintype I] (x : I → ℂ) (hx : ∀ i, x i ∈ periods) :
    ∃ T : Chart k c,
      (∀ i, ∃ u : T.A, (u : ℂ) = x i ∧ ∀ w ∈ (T.move u).coeff.support, 0 ≤ w) ∧
      ∀ v : D N, ∃ a : T.A, (a : ℂ) = value c v ∧
        T.move a = single v.val (value c v) := by
  classical
  obtain ⟨b,ho,hs,h⟩ := R.finite_motion o N x hx
  let z := Sum.elim b (fun j ↦ single (weight N j) (scalar N j))
  let B := (MvPolynomial.aeval (R := k) z).range
  have hz (i) : z i ∈ B := ⟨MvPolynomial.X i,MvPolynomial.aeval_X _ i⟩
  have he (i) : atOne k (z i) = Sum.elim x (scalar N) i := by
    cases i <;> simp [z,ho]
  have hp : Preserves k (Sum.elim x (scalar N)) z := by
    apply torus_relation
    intro t
    have e : (fun i ↦ evalT t (z i)) =
        Sum.elim (fun i ↦ evalT t (b i)) (fun j ↦ scalar N j * monomial (weight N j) t) := by
      funext i
      cases i <;> simp [z,evalT_single]
    rw [e]
    exact h t
  let Z := Sum.elim b (fun v : D N ↦ single v.val (value c v))
  have ha (i) : IsAlgebraic B (Z i) := by
    cases i with
    | inl i => exact member_alg B _ (hz (Sum.inl i))
    | inr v => exact algebraic_rep B (fun j ↦ hz (Sum.inr j)) (Fact.out (p := 2 < N)).le r v
  have eZ (i) : atOne k (Z i) = Sum.elim x (value c) i := by
    cases i <;> simp [Z,ho]
  have ht (t) : Preserves k (Sum.elim x (value c))
      (Sum.elim (fun i ↦ evalT t (b i)) (fun v ↦ value c v * monomial v.val t)) := by
    have e : (fun i ↦ evalT t (Z i)) =
        Sum.elim (fun i ↦ evalT t (b i)) (fun v ↦ value c v * monomial v.val t) := by
      funext i
      cases i <;> simp [Z,evalT_single]
    rw [← e]
    exact algebraic_preserves (joint_inj hp he) ha eZ t
  have fg := AddGroup.fg_iff_addMonoid_fg.mp
    (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_basis (basis (N := N))))
  obtain ⟨T,H⟩ := tuple_chart x b fg ho ht
  refine ⟨T,fun i ↦ ?_,fun v ↦ ?_⟩
  · obtain ⟨u,hu,eu⟩ := H i
    exact ⟨u,hu,by rw [eu]; exact hs i⟩
  · obtain ⟨a,e⟩ := T.gen v
    exact ⟨a,T.coe_of_gen e,e⟩

end GammaPeriods.Article

noncomputable section
namespace GammaPeriods.Article
open Descent Weights KZ Fermat AddMonoidAlgebra MvPolynomial Pullback
variable {N : ℕ} {c : Weights.Char N} {J : Type}

/-- In one chart, all relations are preserved by passing to fractions. -/
theorem chart_fractions (T : Chart k c) (x : J → ℂ) (u v : J → T.A)
    (h : ∀ i, x i = (u i : ℂ) / (v i : ℂ)) :
    Preserves k x (fun i ↦ j (T.move (u i)) / j (T.move (v i))) := by
  let K := FractionRing T.A
  let a := IsScalarTower.toAlgHom k T.A K
  let f : K →ₐ[k] ℂ := IsFractionRing.liftAlgHom (g := T.A.val) Subtype.val_injective
  have inj : Function.Injective T.move := by
    intro z w e
    exact Subtype.ext (by rw [← T.one z,← T.one w,e])
  let g : K →ₐ[k] L (U N) :=
    IsFractionRing.liftAlgHom (g := j.comp T.move) (Pullback.inj.comp inj)
  have fa (w : T.A) : f (a w) = (w : ℂ) := by
    exact IsFractionRing.lift_algebraMap (K := K) (g := T.A.val.toRingHom) Subtype.val_injective w
  have ga (w : T.A) : g (a w) = j (T.move w) := by
    exact IsFractionRing.lift_algebraMap (K := K) (g := (j.comp T.move).toRingHom)
      (Pullback.inj.comp inj) w
  let z := fun i ↦ a (u i) / a (v i)
  have ef : (fun i ↦ f (z i)) = x := by
    funext i
    rw [h]
    simp only [z,map_div₀,fa]
  have eg : (fun i ↦ g (z i)) = fun i ↦ j (T.move (u i)) / j (T.move (v i)) := by
    funext i
    simp only [z,map_div₀,ga]
  intro p hp
  have e : aeval z p = 0 := by
    apply f.injective
    change f (aeval z p) = f 0
    rw [map_zero,← AlgHom.comp_apply,comp_aeval,ef]
    exact hp
  rw [← eg,← comp_aeval,AlgHom.comp_apply,e,map_zero]

variable [NeZero N] [Fact (2 < N)] {C : Catalogue}

/-- Rational substitution at the identity, §3 and §5. Every denominator
is nonzero there. All k-polynomial relations with the chosen representatives
hold as identities in the field of rational functions. -/
theorem ComparisonFacts.rational_scaling (R : ComparisonFacts C) (o : C.O)
    (r : realizes c) [Fintype J] (x : J → ℂ) (hx : ∀ i, x i ∈ F) :
    ∃ p q : J → Lor N,
      (∀ i, (∀ w ∈ (p i).coeff.support, 0 ≤ w) ∧
        (∀ w ∈ (q i).coeff.support, 0 ≤ w) ∧ atOne k (q i) ≠ 0 ∧
        x i = atOne k (p i) / atOne k (q i)) ∧
      Preserves k (Sum.elim x (value c)) (Sum.elim (fun i ↦ j (p i) / j (q i))
        (fun v : D N ↦ j (single v.val (value c v)))) := by
  choose a ha b hb hn he using fun i ↦ mem_Fr.mp (hx i)
  obtain ⟨T,H,H'⟩ := R.scaling o r (Sum.elim a b) (by
    rintro (i|i)
    · exact ha i
    · exact hb i)
  choose u hu su using fun i ↦ H (.inl i)
  choose v hv sv using fun i ↦ H (.inr i)
  choose d hd sd using H'
  refine ⟨fun i ↦ T.move (u i),fun i ↦ T.move (v i),fun i ↦ ?_,?_⟩
  · exact ⟨su i,sv i,by rw [T.one,hv]; exact hn i,by rw [T.one,T.one,hu,hv]; exact he i⟩
  · have h := chart_fractions T (Sum.elim x (value c)) (Sum.elim u d)
        (Sum.elim v (fun _ ↦ 1)) (by
      rintro (i|w)
      · simp only [Sum.elim_inl,hu,hv]
        exact he i
      · simp [hd])
    have e : (fun i ↦ j (T.move (Sum.elim u d i)) / j (T.move (Sum.elim v (fun _ ↦ 1) i))) =
        Sum.elim (fun i ↦ j (T.move (u i)) / j (T.move (v i)))
          (fun w : D N ↦ j (single w.val (value c w))) := by
      funext i
      cases i <;> simp [sd]
    rw [e] at h
    exact h

end GammaPeriods.Article
