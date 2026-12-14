import Mathlib

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

/-- Finite Boolean combinations of strict polynomial inequalities over ℚ. -/
inductive Semi {I : Type} : Set (I → ℝ) → Prop where
  | lt (p q : MvPolynomial I ℚ) : Semi {x | aeval x p < (aeval x q : ℝ)}
  | inter {s t} : Semi s → Semi t → Semi (s ∩ t)
  | compl {s} : Semi s → Semi sᶜ

namespace Semi
variable {s t : Set (I → ℝ)}

theorem union (h : Semi s) (g : Semi t) : Semi (s ∪ t) := by
  simpa [← Set.compl_union] using (h.compl.inter g.compl).compl

theorem measurable [Fintype I] (h : Semi s) : MeasurableSet s := by
  induction h with
  | lt p q =>
    have c (r : MvPolynomial I ℚ) : Continuous (fun x : I → ℝ ↦ aeval x r) := by
      simp only [aeval_def,← eval_map]; exact continuous_eval _
    exact measurableSet_lt (c p).measurable (c q).measurable
  | inter _ _ a b => exact a.inter b
  | compl _ a => exact a.compl

theorem pull (h : Semi s) (f : I → J) :
    Semi ((fun x : J → ℝ ↦ x ∘ f) ⁻¹' s) := by
  induction h with
  | lt p q =>
    simpa only [aeval_rename,preimage_ofPred_eq] using lt (rename f p) (rename f q)
  | inter _ _ a b => exact a.inter b
  | compl _ a => exact a.compl

theorem box (i : I) (a b : ℚ) : Semi {x : I → ℝ | x i ∈ Ioo (a : ℝ) b} := by
  simpa [Set.inter_def,mem_Ioo] using
    (lt (C a) (X i)).inter (lt (X i) (C b))

theorem prod {u : Set (J → ℝ)} (h : Semi s) (g : Semi u) :
    Semi ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ ℝ)) ⁻¹' (s ×ˢ u)) :=
  (h.pull Sum.inl).inter (g.pull Sum.inr)

end Semi

/-- One absolutely convergent rational integral. We remove all poles from
the domain, even in the case of a null set. -/
def RealPeriod (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : Set (I → ℝ)) (p q : MvPolynomial I ℚ),
    Semi s ∧ (∀ t ∈ s, aeval t q ≠ (0 : ℝ)) ∧
    IntegrableOn (fun t ↦ aeval t p / aeval t q) s volume ∧
    x = ∫ t in s, aeval t p / aeval t q

/-- Nonnegative finite volumes used as an intermediate normal form. -/
def Vol (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : Set (I → ℝ)), Semi s ∧ volume s ≠ ⊤ ∧ x = volume.real s

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

def subgraph (s : Set (I → ℝ)) (f : (I → ℝ) → ℝ) : Set (I ⊕ Unit → ℝ) :=
  {x | x ∘ Sum.inl ∈ s ∧ 0 < x (.inr ()) ∧ x (.inr ()) < f (x ∘ Sum.inl)}

def extra (I : Type) : (I ⊕ Unit → ℝ) ≃ᵐ (I → ℝ) × ℝ :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ Unit ↦ ℝ)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))

theorem extra_preserving (I : Type) [Fintype I] : MeasurePreserving (extra I) volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))).comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ Unit ↦ ℝ))

theorem vol_under [Fintype I] {s : Set (I → ℝ)} {f : (I → ℝ) → ℝ} (hs : Semi s)
    (hf : IntegrableOn f s volume) (hg : Semi (subgraph s f)) :
    Vol (∫ x in s, max (f x) 0) := by
  let g := fun x ↦ max (f x) 0
  have he : subgraph s f = extra I ⁻¹' regionBetween 0 g s := by
    ext x
    change (_ ∧ 0 < x (.inr ()) ∧ x (.inr ()) < f (x ∘ Sum.inl)) ↔
      (x ∘ Sum.inl ∈ s ∧ 0 < x (.inr ()) ∧ x (.inr ()) < max (f (x ∘ Sum.inl)) 0)
    rw [lt_max_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun h ↦ (or_iff_left h.not_gt).symm
  have hp := extra_preserving I
  have hm : MeasurableSet (regionBetween 0 g s) := by
    rw [← (extra I).measurableSet_preimage,← he]
    exact hg.measurable
  have pos : 0 ≤ ∫ x in s, g x := integral_nonneg (fun _ ↦ le_max_right _ _)
  have hvol : volume (subgraph s f) = ENNReal.ofReal (∫ x in s, g x) := by
    rw [he,hp.measure_preimage hm.nullMeasurableSet,Measure.volume_eq_prod]
    simpa only [sub_zero] using volume_regionBetween_eq_integral
      (f := (0 : (I → ℝ) → ℝ)) (μ := volume) (g := g) (integrable_zero _ _ _)
      (Integrable.pos_part hf) hs.measurable (fun _ _ ↦ le_max_right _ _)
  exact ⟨_,inferInstance,_,hg,hvol ▸ by finiteness,
    by rw [Measure.real_def,hvol,ENNReal.toReal_ofReal pos]⟩

theorem subgraph_rat {s : Set (I → ℝ)} (hs : Semi s) (p q : MvPolynomial I ℚ)
    (hn : ∀ t ∈ s, aeval t q ≠ (0:ℝ)) :
    Semi (subgraph s (fun t ↦ aeval t p / aeval t q)) := by
  let v : MvPolynomial (I ⊕ Unit) ℚ := X (.inr ())
  let a := rename (@Sum.inl I Unit) p
  let b := rename (@Sum.inl I Unit) q
  have e := (hs.pull (@Sum.inl I Unit)).inter
    ((Semi.lt 0 v).inter (Semi.lt (v*b*b) (a*b)))
  convert e using 1
  ext x
  simp only [subgraph,mem_ofPred,mem_inter_iff,mem_preimage,a,b,v,aeval_X,map_zero,
    map_mul,aeval_rename]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
  have h := hn _ hx
  rw [← mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero h),pow_two,
    ← mul_assoc,← mul_assoc,div_mul_cancel₀ _ h]

theorem RealPeriod.diff {x : ℝ} (h : RealPeriod x) :
    ∃ a b, Vol a ∧ Vol b ∧ x = a - b := by
  obtain ⟨I,fi,s,p,q,hs,hq,hf,rfl⟩ := h
  have a := vol_under hs hf (subgraph_rat hs p q hq)
  have b := vol_under hs hf.neg (by simpa [neg_div,Pi.neg_def] using subgraph_rat hs (-p) q hq)
  refine ⟨_,_,a,b,?_⟩
  rw [← integral_sub (Integrable.pos_part hf) (Integrable.pos_part hf.neg)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.neg_apply]
  simp only [max_def]
  split_ifs <;> linarith

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

def cube (I : Type) := univ.pi (fun _ : I ↦ Ioo (0:ℝ) 1)

theorem semi_cube (I : Type) [Fintype I] : Semi (cube I) := by
  classical
  have h (s : Finset I) : Semi {x : I → ℝ | ∀ i ∈ s, x i ∈ Ioo (0:ℝ) 1} := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (Semi.lt (0 : MvPolynomial I ℚ) 1)
    | @insert i t hi ih =>
      simpa [Set.inter_def] using (Semi.box i 0 1).inter ih
  simpa [cube,Set.pi] using h Finset.univ

theorem volume_cube (I : Type) [Fintype I] : volume (cube I) = 1 := by
  simp [cube,Real.volume_pi_Ioo]

theorem volume_pair [Fintype I] [Fintype J] {s : Set (I → ℝ)} {t : Set (J → ℝ)}
    (hs : Semi s) (ht : Semi t) :
    volume ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ ℝ)) ⁻¹' (s ×ˢ t)) =
    volume s * volume t := by
  rw [(volume_measurePreserving_sumPiEquivProdPi _).measure_preimage
    (hs.measurable.prod ht.measurable).nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod]

variable {x y : ℝ}

theorem Vol.mul (hx : Vol x) (hy : Vol y) : Vol (x*y) := by
  obtain ⟨I,fi,s,hs,hf,rfl⟩ := hx
  obtain ⟨J,fj,t,ht,hg,rfl⟩ := hy
  exact ⟨_,inferInstance,_,hs.prod ht,by rw [volume_pair hs ht]; exact ENNReal.mul_ne_top hf hg,
    by simp only [Measure.real_def,volume_pair hs ht,ENNReal.toReal_mul]⟩

theorem Vol.common (hx : Vol x) (hy : Vol y) :
    ∃ (I : Type) (_ : Fintype I) (s t : Set (I → ℝ)), Semi s ∧ Semi t ∧
      volume s ≠ ⊤ ∧ volume t ≠ ⊤ ∧ x = volume.real s ∧ y = volume.real t := by
  obtain ⟨I,fi,s,hs,hf,rfl⟩ := hx
  obtain ⟨J,fj,t,ht,hg,rfl⟩ := hy
  refine ⟨I ⊕ J,inferInstance,_,_,hs.prod (semi_cube J),(semi_cube I).prod ht,?_⟩
  simp only [Measure.real_def,volume_pair hs (semi_cube J),volume_pair (semi_cube I) ht,
    volume_cube,mul_one,one_mul,hf,hg,ne_eq,not_false_eq_true,and_self]

def tag (s : Set (I → ℝ)) (a b : ℚ) := extra I ⁻¹' (s ×ˢ Ioo (a : ℝ) b)

theorem Semi.tagged {s : Set (I → ℝ)} (hs : Semi s) (a b : ℚ) : Semi (tag s a b) :=
  (hs.pull Sum.inl).inter (Semi.box (Sum.inr ()) a b)

theorem volume_tag [Fintype I] {s : Set (I → ℝ)} (hs : Semi s) (a b : ℚ) :
    volume (tag s a b) = volume s * ENNReal.ofReal ((b : ℝ) - a) := by
  rw [tag,(extra_preserving I).measure_preimage (hs.measurable.prod
    measurableSet_Ioo).nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]

theorem tags_disjoint (s t : Set (I → ℝ)) : Disjoint (tag s 0 1) (tag t (-1) 0) := by
  apply Set.disjoint_left.mpr
  intro z a b
  exact a.2.1.not_gt b.2.2

theorem Vol.add (hx : Vol x) (hy : Vol y) : Vol (x+y) := by
  obtain ⟨I,fi,s,t,hs,ht,hf,hg,rfl,rfl⟩ := hx.common hy
  have e : volume (tag s 0 1 ∪ tag t (-1) 0) = volume s + volume t := by
    rw [measure_union (tags_disjoint s t) (ht.tagged _ _).measurable,
      volume_tag hs,volume_tag ht]
    norm_num
  refine ⟨_,inferInstance,_,(hs.tagged 0 1).union (ht.tagged (-1) 0),?_,?_⟩
  · rw [e]; exact ENNReal.add_ne_top.mpr ⟨hf,hg⟩
  · rw [Measure.real_def,Measure.real_def,Measure.real_def,e,ENNReal.toReal_add hf hg]

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

theorem tag_integral [Fintype I] {s : Set (I → ℝ)} (hs : volume s ≠ ⊤)
    {a b : ℚ} (hab : a < b) :
    IntegrableOn (fun x ↦ x (Sum.inr ())) (tag s a b) volume ∧
    (∫ x in tag s a b, x (Sum.inr ())) = volume.real s * (((b:ℝ)^2 - (a:ℝ)^2) / 2) := by
  let f : (I → ℝ) × ℝ → ℝ := fun z ↦ (1:ℝ)*z.2
  have e : (fun x : I ⊕ Unit → ℝ ↦ x (Sum.inr ())) = f ∘ extra I := by
    funext x
    exact (one_mul _).symm
  rw [e,tag,(extra_preserving I).integrableOn_comp_preimage (extra I).measurableEmbedding]
  constructor
  · rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact (integrableOn_const (C := (1:ℝ)) hs : IntegrableOn _ s volume).mul_prod
      ((continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  · rw [show (∫ x in extra I ⁻¹' (s ×ˢ Ioo (a:ℝ) b), (f ∘ extra I) x) = _ from
      (extra_preserving I).setIntegral_preimage_emb (extra I).measurableEmbedding f _,
      Measure.volume_eq_prod]
    unfold f
    rw [setIntegral_prod_mul (fun _ ↦ (1:ℝ)) (fun t ↦ t) s (Ioo (a:ℝ) b),
      setIntegral_const,smul_eq_mul,mul_one,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by exact_mod_cast hab.le : (a:ℝ) ≤ b),integral_id]

variable {x y : ℝ}

/-- One extra coordinate takes the difference of volumes using a single
polynomial integrand, positive on one strip and negative on the other. -/
theorem Vol.sub (hx : Vol x) (hy : Vol y) : RealPeriod (x-y) := by
  obtain ⟨I,fi,s,t,hs,ht,hf,hg,rfl,rfl⟩ := hx.common hy
  obtain ⟨a,ha⟩ := tag_integral hf (by norm_num : (0:ℚ) < 1)
  obtain ⟨b,hb⟩ := tag_integral hg (by norm_num : (-1:ℚ) < 0)
  refine ⟨I ⊕ Unit,inferInstance,_,C 2 * X (Sum.inr ()),1,
    (hs.tagged 0 1).union (ht.tagged (-1) 0),fun _ _ ↦ by simp,?_,?_⟩
  · simp only [map_mul,aeval_C,map_one,div_one,aeval_X]
    exact (a.union b).const_mul _
  · simp only [map_mul,aeval_C,map_one,div_one,aeval_X]
    rw [integral_const_mul,setIntegral_union (tags_disjoint s t) (ht.tagged _ _).measurable a b,ha,hb]
    norm_num
    ring

theorem RealPeriod.rat (q : ℚ) : RealPeriod (q : ℝ) := by
  refine ⟨Unit,inferInstance,_,C q,1,semi_cube _,fun _ _ ↦ by simp,?_,?_⟩
  · simp only [aeval_C,map_one,div_one]
    exact integrableOn_const (by rw [volume_cube]; simp)
  · simp [Measure.real_def,volume_cube]

theorem RealPeriod.add (hx : RealPeriod x) (hy : RealPeriod y) : RealPeriod (x+y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx.diff
  obtain ⟨c,d,hc,hd,rfl⟩ := hy.diff
  convert (ha.add hc).sub (hb.add hd) using 1
  ring

theorem RealPeriod.neg (hx : RealPeriod x) : RealPeriod (-x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx.diff
  simpa using hb.sub ha

theorem RealPeriod.sub (hx : RealPeriod x) (hy : RealPeriod y) : RealPeriod (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem RealPeriod.mul (hx : RealPeriod x) (hy : RealPeriod y) : RealPeriod (x*y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx.diff
  obtain ⟨c,d,hc,hd,rfl⟩ := hy.diff
  convert ((ha.mul hc).add (hb.mul hd)).sub ((ha.mul hd).add (hb.mul hc)) using 1
  ring

end GammaPeriods.KZ
