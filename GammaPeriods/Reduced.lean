import GammaPeriods.Rank
import GammaPeriods.Main

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open AddMonoidAlgebra IntermediateField
variable {ι : Type} {P : Subalgebra k ℂ} {c : Char N}

theorem monomial_independent [Fact (2 < N)] (O : EffectiveOrbit P c (positive N))
    {u : ι → D N} (hu : LinearIndependent ℤ u) :
    AlgebraicIndependent k (fun i ↦ value c (u i)) := by
  let g := (Finsupp.linearCombination ℤ u).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (ι := ι) Int.ofNatHom.toAddMonoidHom)
  have hg : Function.Injective g := by
    apply (show Function.Injective (Finsupp.linearCombination ℤ u) from hu).comp
    exact Finsupp.mapRange_injective (fun n : ℕ ↦ (n:ℤ)) rfl Nat.cast_injective
  have hX (i) : g (Finsupp.single i 1) = u i := by
    change Finsupp.linearCombination ℤ u
      (Finsupp.mapRange (fun n : ℕ ↦ (n:ℤ)) rfl (Finsupp.single i 1)) = _
    rw [Finsupp.mapRange_single,Nat.cast_one,Finsupp.linearCombination_single,one_smul]
  have he : MvPolynomial.aeval (R := k) (fun i ↦ value c (u i)) =
      (lift k ℂ (D N) c).comp (mapDomainAlgHom k k g) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply]
    change _ = lift k ℂ (D N) c (mapDomain g (single (Finsupp.single i 1) 1))
    rw [mapDomain_single,hX,lift_single,one_smul]
    rfl
  rw [AlgebraicIndependent,he]
  exact (orbit_independent O retract retract_id).comp (mapDomain_injective hg)

theorem independent_of_radicals {x y : ι → ℂ} (hy : AlgebraicIndependent k y)
    (h : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ b : k, b ≠ 0 ∧
      x i ^ n = algebraMap k ℂ b * y i) : AlgebraicIndependent k x := by
  apply algebraicIndependent_of_finite_type' (algebraMap k ℂ).injective
  intro t _ _ i hi hx
  apply hy.transcendental_adjoin hi
  apply isAlgebraic_adjoin_iff.mp
  have hs : adjoin k (x '' t) ≤ (algebraicClosure (adjoin k (y '' t)) ℂ).restrictScalars k := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨n,hn,b,_,he⟩ := h j
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow hn
    rw [he]
    exact algebraic_of_mem ((adjoin k (y '' t)).mul_mem ((adjoin k _).algebraMap_mem b)
      (subset_adjoin _ _ ⟨j,hj,rfl⟩))
  have hx' := acl_up hs (isAlgebraic_adjoin_iff.mpr hx)
  obtain ⟨n,hn,b,hb,he⟩ := h i
  rw [← mem_algebraicClosure_iff]
  have e := (algebraicClosure (adjoin k (y '' t)) ℂ).div_mem (mem_algebraicClosure_iff.mpr (hx'.pow n))
    (mem_algebraicClosure_iff.mpr (algebraic_of_mem ((adjoin k (y '' t)).algebraMap_mem b)))
  rwa [he,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr hb)] at e

theorem independent_weights [Fact (2 < N)] (O : EffectiveOrbit P c (positive N))
    {x : ι → ℂ} {w : ι → U N → ℚ} (H : ∀ i, compares c (x i) (w i))
    (hw : LinearIndependent ℚ w) : AlgebraicIndependent k x := by
  choose n hn u hu h using H
  have hl : LinearIndependent ℤ u := by
    apply LinearIndependent.of_comp (embed N).toIntLinearMap
    let z : ι → ℚˣ := fun i ↦ Units.mk0 (n i) (by exact_mod_cast (hn i).ne')
    have e : (embed N).toIntLinearMap ∘ u = z • w := by
      funext i a
      exact hu i a
    rw [e]
    exact (hw.units_smul z).restrict_scalars' ℤ
  exact independent_of_radicals (monomial_independent O hl) (fun i ↦ ⟨n i,hn i,h i⟩)

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open IntermediateField
variable (L : Lines N)

theorem span_radical (F : IntermediateField k ℂ) {s : Set (U N → ℚ)}
    (H : ∀ v ∈ s, ∃ r : ℝ, 0 < r ∧ L.radical (↑r) v ∧ (↑r : ℂ) ∈ F)
    {w} (hw : w ∈ Submodule.span ℚ s) :
    ∃ r : ℝ, 0 < r ∧ L.radical (↑r) w ∧ IsAlgebraic F (↑r : ℂ) := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r,hr,h,hf⟩ := H v hv
    exact ⟨r,hr,h,algebraic_of_mem hf⟩
  | zero =>
    exact ⟨1,one_pos,by rw [Complex.ofReal_one]; exact L.base L.one,
      by rw [Complex.ofReal_one]; exact isAlgebraic_one⟩
  | add x y _ _ ih jh =>
    obtain ⟨r,hr,h,hf⟩ := ih
    obtain ⟨u,hu,t,ht⟩ := jh
    refine ⟨r*u,mul_pos hr hu,?_⟩
    rw [Complex.ofReal_mul]
    exact ⟨L.mul h t,hf.mul ht⟩
  | smul a x _ ih =>
    obtain ⟨r,hr,h,hf⟩ := ih
    refine ⟨r^(a:ℝ),Real.rpow_pos_of_pos hr _,L.rat_pow hr h a,?_⟩
    apply IsAlgebraic.of_pow a.den_pos
    have he : (a : ℝ) * a.den = a.num := by exact_mod_cast a.mul_den_eq_num
    rw [← Complex.ofReal_pow,← Real.rpow_mul_natCast hr.le,he,Real.rpow_intCast,
      Complex.ofReal_zpow,← mem_algebraicClosure_iff]
    exact IntermediateField.pow_mem _ (mem_algebraicClosure_iff.mpr hf) _

theorem span_alg (F : IntermediateField k ℂ) {s : Set (U N → ℚ)}
    (H : ∀ v ∈ s, ∃ r : ℝ, 0 < r ∧ L.radical (↑r) v ∧ (↑r : ℂ) ∈ F)
    {x : ℂ} {w} (hw : w ∈ Submodule.span ℚ s) (hx : L.radical x w) :
    IsAlgebraic F x := by
  obtain ⟨r,hr,h,hf⟩ := span_radical L F H hw
  obtain ⟨b,hb⟩ := L.proportional hx h (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [hb]
  exact (algebraic_of_mem (F.algebraMap_mem _)).mul hf

variable [NeZero N]

theorem generator_radical (hn : 1 < N) (w : U N → ℚ) (hw : w ∈ unitCols N) :
    ∃ r : ℝ, 0 < r ∧ L.radical (↑r) w ∧ (↑r : ℂ) ∈ reducedGenerators N := by
  rcases hw with rfl|⟨a,rfl⟩
  · exact ⟨Real.pi,Real.pi_pos,L.base L.tate,Set.mem_insert _ _⟩
  have hp := unit_pos hn a
  have hl := ZMod.val_lt a.val
  refine ⟨Real.Gamma ((a.val.val:ℝ) / N),Real.Gamma_pos_of_pos (by positivity),?_,
    Set.mem_insert_of_mem _ ⟨_,hp,hl,ZMod.val_coe_unit_coprime a,by simp only [G,Rat.cast_div,Rat.cast_natCast]⟩⟩
  simpa only [gamma,G,Rat.cast_div,Rat.cast_natCast] using L.gamma_rad hp hl

include L in
theorem reduced_upper (hn : 1 < N) : Algebra.trdeg k (reducedField N) ≤ ↑(r N) := by
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℚ (unitCols N)
  let := hi.finite
  let := Fintype.ofFinite b
  have eq := finrank_span_eq_card hi
  rw [show Set.range (Subtype.val : b → _) = b from Subtype.range_coe,he,unit_rank hn] at eq
  choose y hy hl hm using fun w : b ↦ generator_radical L hn _ (hb w.property)
  rw [eq,← Cardinal.mk_fintype]
  let g : b → ℂ := fun i ↦ ↑(y i)
  apply trdeg_subclosure_le g
  apply adjoin_le_iff.mpr
  intro x hx
  have H (w) (hw : w ∈ b) : ∃ t : ℝ, 0 < t ∧ L.radical (↑t) w ∧
      (↑t : ℂ) ∈ adjoin k (Set.range g) :=
    ⟨_,hy ⟨w,hw⟩,hl ⟨w,hw⟩,subset_adjoin _ _ ⟨⟨w,hw⟩,rfl⟩⟩
  apply mem_algebraicClosure_iff.mpr
  rcases hx with rfl|⟨a,ha,hl,hc,rfl⟩
  · apply span_alg L _ H _ (L.base L.tate)
    rw [he]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · apply span_alg L _ H _ (L.gamma_rad ha hl)
    rw [he]
    apply Submodule.subset_span
    exact Set.mem_insert_of_mem _ ⟨ZMod.unitOfCoprime a hc,
      by simp only [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hl]⟩

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open IntermediateField
variable [NeZero N] [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}

theorem line_compares (L : Lines N) (r : realizes c) {x : ℂ} (hx : x ≠ 0)
    {w : U N → ℚ} (h : L.radical x w) (p : Exps) (hp : wt N p = w) :
    compares c x w := by
  have hn := Fact.out (p := 2 < N)
  obtain ⟨n,hpos,v,hv⟩ := scale_D (N := N) p
  rw [hp] at hv
  obtain ⟨m,hm,hl⟩ := h
  have hw : embed N v = n • w := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact hv i
  have hh : L.radical (x^n) (embed N v) := by
    rw [hw]
    refine ⟨m,hm,?_⟩
    rw [← pow_mul,Nat.mul_comm,pow_mul,smul_comm]
    exact L.pow hl n
  obtain ⟨b,hb⟩ := L.proportional hh (L.rep_rad hn.le r _) (value_ne c v)
  exact ⟨n,hpos,v,hv,b,fun e ↦ pow_ne_zero n hx (by rw [hb,e,map_zero,zero_mul]),hb⟩

omit [Fact (2 < N)] in
theorem unit_profile (hn : 1 < N) {w : U N → ℚ} (hw : w ∈ unitCols N) :
    ∃ p : Exps, wt N p = w := by
  rcases hw with rfl|⟨a,rfl⟩
  · exact ⟨(1,0),by ext; simp [wt,profile]⟩
  · have hp := unit_pos hn a
    have hlt := ZMod.val_lt a.val
    refine ⟨(0,fun i ↦ if i = a.val.val then 1 else 0),?_⟩
    ext i
    simp [wt,profile,ite_mul,Finset.mem_Ico,show 1 ≤ a.val.val from hp,hlt]

theorem reduced_degree (L : Lines N) (R : realizes c)
    (O : EffectiveOrbit P c (positive N)) :
    Algebra.trdeg k (reducedField N) = ↑(r N) := by
  have hn : 1 < N := lt_trans (by decide) (Fact.out (p := 2 < N))
  apply le_antisymm (reduced_upper L hn)
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℚ (unitCols N)
  let := hi.finite
  let := Fintype.ofFinite b
  have eq := finrank_span_eq_card hi
  rw [show Set.range (Subtype.val : b → _) = b from Subtype.range_coe,he,unit_rank hn] at eq
  choose y hy hl hm using fun w : b ↦ generator_radical L hn _ (hb w.property)
  let g : b → reducedField N := fun i ↦ ⟨_,subset_adjoin _ _ (hm i)⟩
  have ind : AlgebraicIndependent k g := by
    apply AlgebraicIndependent.of_comp (reducedField N).val
    apply independent_weights O _ hi
    intro i
    obtain ⟨p,hp⟩ := unit_profile hn (hb i.property)
    exact line_compares L R (Complex.ofReal_ne_zero.mpr (hy i).ne') (hl i) p hp
  rw [eq,← Cardinal.mk_fintype]
  exact ind.cardinalMk_le_trdeg

end GammaPeriods.Weights
