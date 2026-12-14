import GammaPeriods.Lattice

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

variable [Fact (2 < N)]
abbrev I (N : ℕ) := Option {h : U N // front h}

def coords (w : D N) : I N → ℤ
  | none => w.val 1 + w.val (-1)
  | some h => w.val h.val

def readCoord (x : I N → ℤ) (h : U N) : ℤ :=
  if e : front h then x (some ⟨h,e⟩)
  else x none - x (some ⟨-h,(opposite h).mpr e⟩)

theorem pair_coord (x : I N → ℤ) (h : U N) :
    readCoord x h + readCoord x (-h) = x none := by
  by_cases e : front h <;> simp [readCoord,e,opposite]

def coordEquiv : D N ≃+ (I N → ℤ) where
  toFun := coords
  invFun x := ⟨readCoord x,fun h ↦ (pair_coord x h).trans (pair_coord x 1).symm⟩
  left_inv w := by
    apply Subtype.ext
    funext h
    change readCoord (coords w) h = _
    unfold readCoord
    split
    · rfl
    · simp only [coords,← w.property h,add_sub_cancel_right]
  right_inv x := by
    funext i
    cases i with
    | none => exact pair_coord x 1
    | some h =>
      change readCoord x h.val = _
      rw [readCoord,dite_eq_left h.property]
  map_add' v w := by
    funext i
    cases i with
    | none =>
      change (v.val 1 + w.val 1) + (v.val (-1) + w.val (-1)) = _ + _
      exact add_add_add_comm _ _ _ _
    | some h => rfl

variable [NeZero N]
def basis : Module.Basis (I N) ℤ (D N) :=
  Module.Basis.ofEquivFun coordEquiv.toIntLinearEquiv

theorem card_I : Fintype.card (I N) = 1 + N.totient / 2 := by
  let e : {h : U N // front h} ≃ {h : U N // ¬front h} :=
    { toFun := fun h ↦ ⟨-h.val,fun h' ↦ (opposite _).mp h' h.property⟩
      invFun := fun h ↦ ⟨-h.val,(opposite _).mpr h.property⟩
      left_inv := fun h ↦ Subtype.ext (neg_neg _)
      right_inv := fun h ↦ Subtype.ext (neg_neg _) }
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype_compl,ZMod.card_units_eq_totient] at he
  have hl := Fintype.card_subtype_le (@front N)
  rw [ZMod.card_units_eq_totient] at hl
  rw [Fintype.card_option]
  omega

theorem rank : Module.finrank ℤ (D N) = 1 + N.totient / 2 := by
  rw [Module.finrank_eq_card_basis basis,card_I]

end GammaPeriods.Weights
