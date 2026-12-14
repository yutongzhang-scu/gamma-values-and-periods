import GammaPeriods.Characters
import GammaPeriods.Clearing

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open DirichletCharacter
variable [NeZero N] {χ : DirichletCharacter ℂ N}


def wave (χ : DirichletCharacter ℂ N) (a : U N) := χ (a.val⁻¹)

def cx (f : U N → ℚ) (a : U N) : ℂ := f a

def full (N : ℕ) := {f : U N → ℚ | ∃ a : ℕ, 0 < a ∧ a < N ∧ f = column a}

def cspan (s : Set (U N → ℚ)) := Submodule.span ℂ (cx '' s)

theorem wave_mem (h : χ.Odd) : wave χ ∈ cspan (full N) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := χ.conductor_dvd_level
  have hp := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) (NeZero.pos _)
  have ho := primitive_odd h
  have hn : freq χ.primitiveCharacter (column 1) ≠ 0 := by
    rw [L0_formula ho]
    exact L0_primitive ho χ.primitiveCharacter_isPrimitive
  apply ((cspan (full N)).smul_mem_iff hn).mp
  have e : freq χ.primitiveCharacter (column 1) • wave χ =
      ∑ a : U χ.conductor, χ.primitiveCharacter a.val •
        cx (N := N) (column (a.val.val * (N/χ.conductor))) := by
    funext i
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,wave,← eval_inv,← slide]
    simp only [Pi.smul_apply,smul_eq_mul,cx,lift_column hd]
  rw [e]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_,⟨_,Nat.mul_pos (unit_pos (odd_level ho) a) hp,
    (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hp).trans_eq (Nat.mul_div_cancel' hd),rfl⟩,rfl⟩

theorem fourier (f : U N → ℚ) :
    ∑ ψ : DirichletCharacter ℂ N, freq ψ f • wave ψ = (N.totient : ℂ) • cx f := by
  funext a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,freq,wave,cx,Finset.sum_mul]
  rw [Finset.sum_comm]
  have e (b : U N) : ∑ ψ : DirichletCharacter ℂ N, ψ b.val * (f b : ℂ) * ψ a.val⁻¹ =
      (if a = b then (N.totient : ℂ) else 0) * f b := by
    have h := sum_char_inv_mul_char_eq ℂ a.isUnit b.val
    simp only [Units.val_inj] at h
    rw [← h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ψ _
    ring
  simp_rw [e]
  simp

theorem even_freq {f : U N → ℚ} (hf : ∀ i, f (-i) = -f i) (he : χ.Even) :
    freq χ f = 0 := by
  apply neg_eq_self.mp
  unfold freq
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro a
  change _ = χ (-a : U N).val * (f (-a) : ℂ)
  rw [hf,Rat.cast_neg,Units.val_neg,he.eval_neg,mul_neg]

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open DirichletCharacter
variable [NeZero N] {χ : DirichletCharacter ℂ N}


theorem odd_span {f : U N → ℚ} (hf : ∀ i, f (-i) = -f i) :
    cx f ∈ cspan (full N) := by
  have ht := Nat.totient_pos.mpr (NeZero.pos N)
  apply ((cspan (full N)).smul_mem_iff (Nat.cast_ne_zero (R := ℂ) |>.mpr ht.ne')).mp
  rw [← fourier]
  apply Submodule.sum_mem
  intro ψ _
  rcases ψ.even_or_odd with he|ho
  · rw [even_freq hf he,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (wave_mem ho)

omit [NeZero N] in
theorem descend_span {f : U N → ℚ} {s : Set (U N → ℚ)} (h : cx f ∈ cspan s) :
    f ∈ Submodule.span ℚ s := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have el (q : ℚ) : l q = q := LinearMap.congr_fun hl q
  have aux (v : U N → ℂ) (hv : v ∈ cspan s) (z : ℂ) :
      (fun a ↦ l (z * v a)) ∈ Submodule.span ℚ s := by
    induction hv using Submodule.span_induction generalizing z with
    | mem u hu =>
      obtain ⟨w,hw,rfl⟩ := hu
      have e : (fun a ↦ l (z * cx w a)) = l z • w := by
        funext a
        rw [cx,mul_comm,← Rat.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm,smul_eq_mul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
    | zero => simp only [Pi.zero_apply,mul_zero,map_zero]; exact Submodule.zero_mem _
    | add x y _ _ ih jh =>
      simpa only [Pi.add_apply,mul_add,map_add,Pi.add_def] using
        (Submodule.add_mem (Submodule.span ℚ s) (ih z) (jh z))
    | smul a x _ ih =>
      simpa only [mul_assoc,Pi.smul_apply,smul_eq_mul] using ih (z*a)
  simpa [cx,el] using aux _ h 1

omit [NeZero N] in
theorem span_profile {f : U N → ℚ} (hf : f ∈ Submodule.span ℚ (full N)) :
    ∃ m : ℕ → ℚ, ∀ h, f h = ∑ a ∈ Finset.Ico 1 N, m a * column a h := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,ha,hl,rfl⟩ := hu
    refine ⟨fun b ↦ if b = a then 1 else 0, fun h ↦ ?_⟩
    simp [ite_mul,Finset.mem_Ico,hl,show 1 ≤ a from ha]
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨m+n,fun i ↦ by simp only [Pi.add_apply,hm,hn,add_mul,Finset.sum_add_distrib]⟩
  | smul a x _ ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨a • m,fun i ↦ by simp only [Pi.smul_apply,smul_eq_mul,hm,Finset.mul_sum,mul_assoc]⟩

theorem all_spanned : spans N := by
  intro v
  let b := ((v.val 1 : ℚ) + v.val (-1))/2
  let f := fun i ↦ (v.val i : ℚ) - b
  have e (i) : f (-i) = -f i := by
    have h := congrArg (Int.cast (R := ℚ)) (v.property i)
    rw [Int.cast_add,Int.cast_add] at h
    unfold f b
    linarith
  obtain ⟨m,hm⟩ := span_profile (descend_span (odd_span e))
  refine ⟨(b,m),fun i ↦ ?_⟩
  change b + ∑ a ∈ Finset.Ico 1 N, m a * column a i = _
  rw [← hm]
  exact add_sub_cancel _ _

end GammaPeriods.Weights
