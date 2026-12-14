import GammaPeriods.Glue

noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Descent
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

theorem rat_fraction (q : ℚ) (hp : 0 < q) (hl : q < 1) :
    0 < q.num.toNat ∧ q.num.toNat < q.den ∧ (q.num.toNat : ℚ) / q.den = q := by
  have h := Rat.num_pos.mpr hp
  have e : (q.num.toNat : ℚ) / q.den = q := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h.le,Rat.num_div_den]
  have l := (div_lt_one (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)).mp (e.trans_lt hl)
  exact ⟨by omega,by exact_mod_cast l,e⟩

theorem rats (K : IntermediateField (Fr P) ℂ) (q : ℚ) : (q : ℂ) ∈ K := by
  have e := K.algebraMap_mem (q : Fr P)
  rwa [map_ratCast] at e

theorem recurrence {q : ℚ} (h : q ≠ 0) : G (q+1) = (q : ℂ) * G q := by
  rw [G_eq,G_eq,Rat.cast_add,Rat.cast_one,Complex.Gamma_add_one _ (Rat.cast_ne_zero.mpr h)]

theorem valid_shift {q : ℚ} (hq : 0 < q) (hu : q < 1) (i : ℤ) :
    G (q + i) ∈ E P ↔ G q ∈ E P := by
  have step (j : ℤ) : G (q + (j:ℚ) + 1) ∈ E P ↔ G (q + (j:ℚ)) ∈ E P := by
    have h : q + (j:ℚ) ≠ 0 := by
      by_cases hj : 0 ≤ j
      · exact (add_pos_of_pos_of_nonneg hq (by exact_mod_cast hj)).ne'
      have hl : (j:ℚ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith
    rw [recurrence h]
    exact ⟨fun he ↦ by
        have hv := (E P).div_mem he (rats _ (q+j))
        rwa [mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr h)] at hv,
      (E P).mul_mem (rats _ _)⟩
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,step]
    exact ih
  | pred i ih =>
    rw [← step (-(i:ℤ)-1),Int.cast_sub,Int.cast_one,← add_sub_assoc,sub_add_cancel]
    exact ih

def allGamma (P : Subalgebra k ℂ) :=
  adjoin (Fr P) {z : ℂ | ∃ q : ℚ, (∀ n : ℕ, q ≠ -(n : ℚ)) ∧ z = G q}

include H
theorem arg_mem {q : ℚ} (hq : ∀ n : ℕ, q ≠ -(n : ℚ)) : G q ∈ E P := by
  by_cases h : Int.fract q = 0
  · obtain ⟨i,rfl⟩ := Int.fract_eq_zero_iff.mp h
    have hi : 0 < i := by
      by_contra! h
      apply hq (-i).toNat
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg]
    obtain ⟨n,hn⟩ : ∃ n : ℕ, i = (n:ℤ)+1 := ⟨(i-1).toNat,by omega⟩
    rw [G_eq,hn]
    push_cast
    rw [Complex.Gamma_nat_eq_factorial]
    exact IntermediateField.natCast_mem _ _
  · have hp := (Int.fract_nonneg q).lt_of_ne (Ne.symm h)
    obtain ⟨ha,hl,he⟩ := rat_fraction _ hp (Int.fract_lt_one q)
    let n : Level := ⟨(Int.fract q).den,by omega⟩
    have hg := leE P n (mem_level H n ha hl)
    change G _ ∈ E P at hg
    rw [he] at hg
    have hm := (valid_shift (P := P) hp (Int.fract_lt_one q) ⌊q⌋).mpr hg
    rwa [Int.fract_add_floor] at hm

theorem allGamma_eq : allGamma P = E P := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨q,hq,rfl⟩
    exact arg_mem H hq
  · apply iSup_le
    intro n
    apply adjoin_simple_le_iff.mpr
    apply subset_adjoin
    refine ⟨1 / (n.val : ℚ), fun i ↦ ?_,gamma_one _⟩
    have hn := pos n
    exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))

theorem allGamma_galois : IsGalois (Fr P) (allGamma P) := by
  rw [allGamma_eq H]
  exact galois_union H

def allGammaEquiv : Gal(allGamma P / Fr P) ≃* limit P := by
  rw [allGamma_eq H]
  exact galoisEquiv H

end GammaPeriods.Tower
