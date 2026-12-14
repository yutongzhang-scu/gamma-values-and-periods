import GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

variable [Fact (2 < N)]
def front (h : U N) : Prop := h.val.val < (-h).val.val
instance (h : U N) : Decidable (front h) := Nat.decLt _ _

theorem opposite (h : U N) : front (-h) ↔ ¬front h := by
  have hn : h.val.val ≠ (-h).val.val := by
    intro q
    have : NeZero N := ⟨by have := Fact.out (p := 2 < N); omega⟩
    have e : h = -h := Units.ext (ZMod.val_injective N q)
    have f : (-1 : U N) = 1 := mul_right_cancel (b := h) (by simp [← e])
    exact ZMod.neg_one_ne_one (congrArg Units.val f)
  unfold front
  rw [neg_neg]
  omega

def proj (w : U N → ℤ) (h : U N) : ℤ :=
  if front h then w h else w 1 + w (-1) - w (-h)

theorem proj_pair (w : U N → ℤ) (h : U N) :
    proj w h + proj w (-h) = w 1 + w (-1) := by
  by_cases e : front h <;> simp [proj,opposite,e]

def retract : (U N → ℤ) →+ D N where
  toFun w := ⟨proj w,fun h ↦ (proj_pair w h).trans (proj_pair w 1).symm⟩
  map_zero' := by
    apply Subtype.ext
    funext h
    simp [proj]
  map_add' f g := by
    apply Subtype.ext
    funext h
    change proj (f+g) h = proj f h + proj g h
    unfold proj
    split <;> simp
    ring

theorem retract_id (w : D N) : retract w.val = w := by
  apply Subtype.ext
  funext h
  change proj _ _ = _
  unfold proj
  split
  · rfl
  · rw [← w.property h,add_sub_cancel_right]

def isType (f : U N → ℤ) : Prop :=
  (∀ h, f h = 0 ∨ f h = 1) ∧ (∀ h, f h + f (-h) = 1)

def chooseType (w : D N) (i : ℕ) (h : U N) : ℤ :=
  if front h then (if (i:ℤ) < w.val h then 1 else 0)
  else 1 - (if (i:ℤ) < w.val (-h) then 1 else 0)

theorem isType_chooseType (w : D N) (i : ℕ) : isType (chooseType w i) := by
  constructor
  · intro h
    unfold chooseType
    split_ifs <;> omega
  · intro h
    by_cases e : front h <;> simp [chooseType,opposite,e]

theorem split_positive (w : D N) (hw : w.val ∈ positive N) :
    ∃ s : ℕ, ∃ f : ℕ → U N → ℤ, (∀ i, isType (f i)) ∧
      w.val = ∑ i ∈ Finset.range s, f i := by
  let s := (w.val 1 + w.val (-1)).toNat
  have hp (h) : 0 ≤ w.val h := hw h
  have s_cast : (s : ℤ) = w.val 1 + w.val (-1) :=
    Int.toNat_of_nonneg (add_nonneg (hp _) (hp _))
  have count (h) :
      (∑ i ∈ Finset.range s, if (i:ℤ) < w.val h then (1:ℤ) else 0) = w.val h := by
    have e : (Finset.range s).filter (fun i : ℕ ↦ (i:ℤ) < w.val h) = Finset.range (w.val h).toNat := by
      ext i
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      have := w.property h
      have := hp (-h)
      omega
    rw [Finset.sum_boole,e,Finset.card_range,Int.toNat_of_nonneg (hp h)]
  refine ⟨s,chooseType w,isType_chooseType w,?_⟩
  funext h
  rw [Finset.sum_apply]
  by_cases e : front h
  · simpa only [chooseType,ite_eq_left e] using (count h).symm
  · simp only [chooseType,ite_eq_right e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,count,s_cast,← w.property h,add_sub_cancel_right]

end GammaPeriods.Weights
