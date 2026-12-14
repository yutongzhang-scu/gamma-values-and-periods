import GammaPeriods.Lattice

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

def carry (N j : ℕ) (h : U N) : ℤ :=
  if h.val.val + (h.val * (j : ZMod N)).val < N then 1 else 0

def betaWeight (N j : ℕ) (h : U N) : ℚ := carry N j h

theorem carry_eq [NeZero N] {j : ℕ} (hj : j+1 < N) (h : U N) :
    betaWeight N j h = column 1 h + column j h - column (j+1) h := by
  have hn : (N:ℚ) ≠ 0 := by have := NeZero.pos N; positivity
  rw [betaWeight,carry,column_val (by omega : 1 < N),column_val (by omega : j < N),
    column_val hj,Nat.cast_one,mul_one,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
    add_comm (h.val * (j:ZMod N))]
  split
  · rename_i hlt
    rw [ZMod.val_add_of_lt hlt,Nat.cast_add,Int.cast_one]
    ring
  · rename_i hge
    rw [ZMod.val_add_of_le (le_of_not_gt hge),Nat.cast_sub (le_of_not_gt hge),Nat.cast_add,
        Int.cast_zero]
    field_simp
    ring

theorem carry_type [NeZero N] {j : ℕ} (hp : 0 < j) (hj : j+1 < N) :
    isType (carry N j) := by
  constructor
  · intro h; unfold carry; split <;> simp
  · intro h
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add,Int.cast_one]
    change betaWeight N j h + betaWeight N j (-h) = _
    rw [carry_eq hj,carry_eq hj]
    linarith [paired_column Nat.one_pos (by omega) h, paired_column hp (by omega) h,
      paired_column (Nat.succ_pos _) hj h]

theorem opposite_last [NeZero N] (hn : 2 ≤ N) :
    column (N-1) (N := N) = 1 - column 1 := by
  funext h
  have e : ((↑(N-1 : ℕ)) : ZMod N) = -1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,ZMod.natCast_self,zero_sub]
  rw [Pi.sub_apply,Pi.one_apply,sub_eq_iff_eq_add'.mpr
    (paired_column Nat.one_pos (by omega) h).symm]
  rw [column_val (by omega : N-1 < N),column_val (by omega : 1 < N),e,Units.val_neg,Nat.cast_one,
    mul_neg_one,mul_one]

end GammaPeriods.Weights
