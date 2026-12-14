import GammaPeriods.BetaTypes

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

theorem A_integer (b : ℤ) (m : ℕ → ℤ) :
    A N b (fun a ↦ m a) = (↑Real.pi : ℂ)^b *
      gammaMonomial N (Finset.Ico 1 N) id m := by
  simp [A,gammaMonomial,gamma,G,Real.rpow_intCast]

/-- No orbit or CM realization is needed for the integer-exponent return. -/
theorem congr_sufficient (hn : 2 ≤ N) (b : ℤ) (m : ℕ → ℤ)
    (h : (N : ℤ) ∣ S N m) : A N b (fun a ↦ m a) ∈ Fr periods := by
  have ha : ∀ a ∈ Finset.Ico 1 N, 0 < id a ∧ id a < N := fun _ ha ↦ Finset.mem_Ico.mp ha
  rw [A_integer,gammaMonomial_factor hn ha]
  refine (Fr periods).mul_mem ((Fr periods).pow_mem (subset_Fr pi_mem) _) ?_
  refine (Fr periods).mul_mem ?_ (gammaCorrection_mem (beta_periods N) ha)
  obtain ⟨d,hd⟩ := h
  change gamma N 1 ^ S N m ∈ Fr periods
  rw [hd,zpow_mul,zpow_natCast]
  exact (Fr periods).pow_mem (subset_Fr (power_period hn)) d

theorem JointMotion.congr [NeZero N] [Fact (2 < N)] (H : JointMotion periods N)
    (b : ℤ) (m : ℕ → ℤ) :
    A N b (fun a ↦ m a) ∈ Fr periods ↔ (N : ℤ) ∣ S N m := by
  have hn := Fact.out (p := 2 < N)
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  exact ⟨fun h ↦ (integral_iff (by omega : 1 < N) b m).mp
    ((H.necessary r).field_test _ _ h),congr_sufficient hn.le b m⟩

variable [NeZero N] [Fact (2 < N)] {c : Weights.Char N}

/-- Weights admitting a nonzero scalar in the field of periods. -/
def available (N : ℕ) [NeZero N] : AddSubgroup (U N → ℤ) where
  carrier := { w | ∃ y ∈ Fr periods, y ≠ 0 ∧
    (Distribution.analytic N).radical y (fun i ↦ (w i : ℚ)) }
  zero_mem' := by
    let L := Distribution.analytic N
    refine ⟨1,one_mem _,one_ne_zero,?_⟩
    simp only [Pi.zero_apply,Int.cast_zero]
    change L.radical 1 0
    simpa using L.base (L.scalar 1 one_ne_zero)
  add_mem' := by
    rintro x y ⟨a,ha,ha',e⟩ ⟨b,hb,hb',f⟩
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
    simpa [Pi.add_def] using (Distribution.analytic N).mul e f
  neg_mem' := by
    rintro x ⟨a,ha,ha',e⟩
    let L := Distribution.analytic N
    refine ⟨1/a,(Fr periods).div_mem (one_mem _) ha,div_ne_zero one_ne_zero ha',?_⟩
    simpa [Pi.neg_def] using L.quotient (L.base (L.scalar 1 one_ne_zero)) e

omit [Fact (2 < N)] in
theorem pair_available {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : a < N) (hv : b < N)
    (h : a+b ≠ N) : pairWeight N a b ∈ available N := by
  obtain ⟨y,hy,hne,e⟩ := pair_witness ha hb hu hv h
  exact ⟨y,subset_Fr hy,hne,e⟩

def spike (i h : U N) : ℤ := (if h = i then 1 else 0) - (if h = -i then 1 else 0)

theorem spike_sum (w : U N → ℤ) (hw : ∀ h, w h + w (-h) = 0)
    :
    w = ∑ i : {h : U N // front h}, w i.val • spike i.val := by
  classical
  funext h
  rw [Finset.sum_apply]
  by_cases e : front h
  · rw [Finset.sum_eq_single (⟨h,e⟩ : {i : U N // front i})]
    · have he : h ≠ -h := fun a ↦ (opposite h).mp (a ▸ e) e
      simp [spike,he]
    · intro i _ hi
      have a : h ≠ i.val := fun a ↦ hi (Subtype.ext a.symm)
      have b : h ≠ -i.val := fun b ↦ (opposite i.val).mp (b ▸ e) i.property
      simp [spike,a,b]
    · simp
  · rw [Finset.sum_eq_single (⟨-h,(opposite _).mpr e⟩ : {i : U N // front i})]
    · have he : h ≠ -h := fun a ↦ e (a.symm ▸ (opposite h).mpr e)
      simp [spike,he,eq_neg_of_add_eq_zero_left (hw h)]
    · intro i _ hi
      have a : h ≠ i.val := fun a ↦ e (a.symm ▸ i.property)
      have b : h ≠ -i.val := fun b ↦ hi (Subtype.ext (by simp [b]))
      simp [spike,a,b]
    · simp

def FieldWeights (N : ℕ) [NeZero N] : Prop := D N ≤ available N

theorem spikes_suffice (H : ∀ i : U N, spike i ∈ available N) : FieldWeights N := by
  have hn := Fact.out (p := 2 < N)
  let u := pairWeight N 1 1
  have hu : u ∈ available N := pair_available (by decide) (by decide) (by omega) (by omega) (by omega)
  have ht : isType u := pair_type (by decide) (by decide) (by omega) (by omega) (by omega)
  intro v hv
  let d := v 1 + v (-1)
  have hd := (available N).zsmul_mem hu d
  suffices v - d • u ∈ available N by
    simpa using (available N).add_mem this hd
  have hw (h) : (v - d • u) h + (v - d • u) (-h) = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_sub_comm,← mul_add,
      ht.2 h,mul_one,hv h,d,sub_self]
  rw [spike_sum _ hw]
  exact (available N).sum_mem fun i _ ↦ (available N).zsmul_mem (H _) _

omit [Fact (2 < N)] in
theorem translate_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : a < N) (hv : b < N)
    (h : a+b ≠ N) (u : U N) :
    (fun i ↦ pairWeight N a b (i*u)) ∈ available N := by
  let f (n : ℕ) := (u.val * (n : ZMod N)).val
  have pos {n : ℕ} (hp : 0 < n) (hl : n < N) : 0 < f n := by
    apply ZMod.val_pos.mpr
    rw [Ne,u.isUnit.mul_right_eq_zero,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hp hl
  have e : f a + f b ≠ N := by
    intro he
    have hx := congrArg (fun z : ℕ ↦ (z:ZMod N)) he
    simp only [f,Nat.cast_add,ZMod.natCast_zmod_val,← mul_add,ZMod.natCast_self] at hx
    rw [u.isUnit.mul_right_eq_zero,← Nat.cast_add,ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨d,hd⟩ := hx
    have : d < 2 := by
      by_contra! h'
      have := Nat.mul_le_mul_left N h'
      omega
    interval_cases d <;> simp at hd <;> omega
  have eq (i : U N) {n : ℕ} (hl : n < N) :
      (i*u).val.val * n % N = i.val.val * f n % N := by
    rw [← ZMod.val_natCast_of_lt hl,← ZMod.val_mul,ZMod.val_natCast_of_lt hl]
    change (i.val * u.val * (n : ZMod N)).val = _
    rw [mul_assoc,ZMod.val_mul]
  have he : (fun i ↦ pairWeight N a b (i*u)) = pairWeight N (f a) (f b) := by
    funext i
    simp only [pairWeight,eq i hu,eq i hv]
  rw [he]
  exact pair_available (pos ha hu) (pos hb hv) (ZMod.val_lt _) (ZMod.val_lt _) e

abbrev Pairs := List (ℕ × ℕ)

def score (N i : ℕ) (p : Pairs) : ℤ :=
  (p.map fun ab ↦ if i * ab.1 % N + i * ab.2 % N < N then (1:ℤ) else 0).sum

def testSpike (N : ℕ) (p q : Pairs) : Bool :=
  pairs_ok N p && pairs_ok N q && (List.range N).all fun i ↦
    !decide (i.Coprime N) || decide (score N i p - score N i q =
      (if i = 1 then 1 else 0) - (if i = N-1 then 1 else 0))

omit [Fact (2 < N)] in
theorem score_available (u : U N) (p : Pairs) (hp : pairs_ok N p) :
    (fun i : U N ↦ score N (i*u).val.val p) ∈ available N := by
  induction p with
  | nil =>
    exact (available N).zero_mem
  | cons a s ih =>
    rw [pairs_ok,List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨ha,hb,hu,hv,h⟩ := of_decide_eq_true hp.1
    exact (available N).add_mem (translate_pair ha hb hu hv h u) (ih hp.2)

theorem field_of_spike {p q : Pairs} (H : testSpike N p q) : FieldWeights N := by
  have hn := Fact.out (p := 2 < N)
  have : Fact (1 < N) := ⟨by omega⟩
  simp only [testSpike,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at H
  apply spikes_suffice
  intro i
  convert (available N).sub_mem (score_available i⁻¹ p H.1.1) (score_available i⁻¹ q H.1.2) using 1
  funext h
  have a := (H.2 _ (List.mem_range.mpr (ZMod.val_lt (h*i⁻¹).val))).resolve_left
    (not_not.mpr (ZMod.val_coe_unit_coprime _))
  have e (g u : U N) : g.val.val = u.val.val ↔ g = u :=
    ⟨fun e ↦ Units.ext (ZMod.val_injective N e),by rintro rfl; rfl⟩
  have h1 := e (h*i⁻¹) 1
  have h2 := e (h*i⁻¹) (-1)
  rw [Units.val_one,ZMod.val_one,← div_eq_mul_inv,div_eq_iff_eq_mul,one_mul] at h1
  rw [Units.val_neg,Units.val_one,ZMod.val_neg_of_ne_zero,ZMod.val_one,
    ← div_eq_mul_inv,div_eq_iff_eq_mul,neg_one_mul] at h2
  rw [div_eq_mul_inv] at h1 h2
  simp only [Pi.sub_apply,a,h1,h2,spike]

theorem FieldWeights.values (H : FieldWeights N) (r : realizes c) (v : D N) :
    value c v ∈ Fr periods := by
  obtain ⟨y,hy,hz,e⟩ := H v.property
  let L := Distribution.analytic N
  obtain ⟨a,he⟩ := L.proportional (L.rep_rad (Fact.out (p := 2 < N)).le r v) e hz
  rw [he]
  exact (Fr periods).mul_mem ((Fr periods).algebraMap_mem a) hy

theorem FieldWeights.sufficient (H : FieldWeights N) (b : ℚ) (m : ℕ → ℚ)
    (w : integral (profile (N := N) b m)) : A N b m ∈ Fr periods := by
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  let C := (Distribution.analytic N).comparison (Fact.out (p := 2 < N)).le r
  choose z hz using w
  obtain ⟨v,_,a,e⟩ := (C.compare b m).rep hz
  rw [e]
  exact (Fr periods).mul_mem ((Fr periods).algebraMap_mem a) (H.values r v)

/-- The complete field conclusion, with the necessary ring conclusions retained. -/
structure FieldConclusion (c : Weights.Char N) : Prop extends Necessary periods c where
  reps : realizes c
  field_eq : ∀ x : ℂ, x ∈ Fr periods ∧ IsAlgebraic (K N) x ↔ x ∈ genField k c
  pure : genField k c = IntermediateField.adjoin k (Set.range (generators c))
  field_iff : ∀ b m, A N b m ∈ Fr periods ↔ integral (profile (N := N) b m)
  congr : ∀ (b : ℤ) (m : ℕ → ℤ), A N b (fun a ↦ m a) ∈ Fr periods ↔ (N : ℤ) ∣ S N m

theorem JointMotion.field (H : JointMotion periods N) (h : FieldWeights N) (r : realizes c) :
    FieldConclusion c where
  toNecessary := H.necessary r
  reps := r
  field_eq x := by
    have C := (Distribution.analytic N).comparison (Fact.out (p := 2 < N)).le r
    rw [same_acl C]
    exact orbit_field (H.effective r) retract retract_id (h.values r)
  pure := generated _
  field_iff b m := ⟨(H.necessary r).field_test _ _,h.sufficient _ _⟩
  congr := H.congr

end GammaPeriods.Fermat
