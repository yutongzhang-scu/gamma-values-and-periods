import GammaPeriods.Orbit

noncomputable section
namespace GammaPeriods.Weights
open Descent
abbrev U (N : ℕ) := (ZMod N)ˣ
variable {N : ℕ}

def D (N : ℕ) : AddSubgroup (U N → ℤ) where
  carrier := {w | ∀ h, w h + w (-h) = w 1 + w (-1)}
  zero_mem' := fun _ ↦ rfl
  add_mem' := by
    intro f g hf hg h
    simp only [Pi.add_apply]
    linarith [hf h,hg h]
  neg_mem' := by
    intro f hf h
    simp only [Pi.neg_apply]
    linarith [hf h]

abbrev positive (N : ℕ) := AddSubmonoid.nonneg (U N → ℤ)
abbrev Dplus (N : ℕ) := cone (D N) (positive N)

def column (a : ℕ) (h : U N) : ℚ :=
  1 - Int.fract ((h.val.val : ℚ) * a / N)

def profile (b : ℚ) (m : ℕ → ℚ) (h : U N) : ℚ :=
  b + ∑ a ∈ Finset.Ico 1 N, m a * column a h

def integral (w : U N → ℚ) := ∀ h, ∃ z : ℤ, w h = z
def effective (w : U N → ℚ) := ∀ h, ∃ z : ℤ, 0 ≤ z ∧ w h = z

theorem column_val [NeZero N] {a : ℕ} (ha : a < N) (h : U N) :
    column a h = 1 - ((h.val * (a : ZMod N)).val : ℚ) / N := by
  rw [column,← Nat.cast_mul,Int.fract_div_natCast_eq_div_natCast_mod,
    ZMod.val_mul,ZMod.val_natCast_of_lt ha]

theorem paired_column [NeZero N] {a : ℕ} (ha : 0 < a) (ha' : a < N) (h : U N) :
    column a h + column a (-h) = 1 := by
  have h0 : (a : ZMod N) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun H ↦ ha'.not_ge (Nat.le_of_dvd ha H)
  have : NeZero (h.val * (a : ZMod N)) := ⟨fun e ↦ h0 (h.isUnit.mul_right_eq_zero.mp e)⟩
  rw [column_val ha',column_val ha',Units.val_neg,neg_mul,ZMod.val_neg_of_ne_zero,
    Nat.cast_sub (ZMod.val_lt _).le]
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  ring

theorem paired [NeZero N] (b : ℚ) (m : ℕ → ℚ) (h : U N) :
    profile b m h + profile b m (-h) = 2*b + ∑ a ∈ Finset.Ico 1 N, m a := by
  unfold profile
  rw [add_add_add_comm,← two_mul,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hp,hl⟩ := Finset.mem_Ico.mp ha
  rw [← mul_add,paired_column hp hl,mul_one]

abbrev S (N : ℕ) (m : ℕ → ℤ) := ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * m a

theorem congruence (b : ℤ) (m : ℕ → ℤ) (h : U N) :
    ∃ z : ℤ, profile b (fun a ↦ m a) h =
      z - h.val.val * ((S N m : ℚ) / N) := by
  refine ⟨b + ∑ a ∈ Finset.Ico 1 N, m a * (1+⌊(h.val.val : ℚ)*a/N⌋),?_⟩
  simp only [profile, column, Int.fract, S, Int.cast_add, Int.cast_sum, Int.cast_mul,
    Int.cast_one, Int.cast_natCast,Finset.sum_div,Finset.mul_sum,add_sub_assoc,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem integral_iff (hn : 1 < N) (b : ℤ) (m : ℕ → ℤ) :
    integral (N := N) (profile b (fun a ↦ m a)) ↔ (N : ℤ) ∣ S N m := by
  have : Fact (1 < N) := ⟨hn⟩
  have h0 : (N:ℚ) ≠ 0 := by positivity
  constructor
  · intro H
    obtain ⟨u,hu⟩ := H 1
    obtain ⟨z,hz⟩ := congruence b m (1 : U N)
    rw [hu,Units.val_one,ZMod.val_one,Nat.cast_one,one_mul] at hz
    have e := (div_eq_iff h0).mp (show (S N m : ℚ) / N = z - u by linarith)
    refine ⟨z-u,?_⟩
    rw [mul_comm]
    exact_mod_cast e
  · rintro ⟨k,hk⟩ h
    obtain ⟨z,hz⟩ := congruence b m h
    refine ⟨z - (h.val.val : ℤ) * k,?_⟩
    rw [hz,hk]
    push_cast
    rw [mul_div_cancel_left₀ _ h0]

end GammaPeriods.Weights
