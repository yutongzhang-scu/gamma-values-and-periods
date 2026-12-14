import GammaPeriods.Article
import GammaPeriods.Branches

noncomputable section
namespace GammaPeriods.Article
open Weights Descent KZ

open DirichletCharacter
local instance prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

def thirdExponent (a : ℕ) : ℚ := if a = 1 then 3 else 0

def twoModThree : U 3 := ZMod.unitOfCoprime 2 (by decide)

theorem third_weights (b : ℚ) :
    profile (N := 3) b thirdExponent 1 = b + 2 ∧
    profile (N := 3) b thirdExponent twoModThree = b + 1 := by
  have h : (1 : ZMod 3).val = 1 := rfl
  have e : twoModThree.val.val = 2 := rfl
  norm_num [profile,thirdExponent,ite_mul,Finset.mem_Ico,concrete_column,h,e]

theorem third_expression (d : ℕ) :
    A 3 (-d) thirdExponent = G (1/3)^3 / (↑Real.pi : ℂ)^d := by
  rw [A,Finset.prod_eq_single_of_mem 1 (by decide)]
  · norm_num [thirdExponent,G,Real.rpow_neg Real.pi_pos.le,div_eq_mul_inv,mul_comm]
  · intro i _ hi
    simp [thirdExponent,hi]

theorem third_over_pi : G (1/3)^3 / (↑Real.pi : ℂ) ∈ periods := by
  have e : G (1/3)^3 / (↑Real.pi : ℂ) =
      algebraMap k ℂ ((sinK 3)⁻¹) * beta 3 1 := by
    rw [← show gamma 3 1 = G (1/3) by rw [gamma_one]; norm_num,
      gamma_pow (by decide),map_inv₀]
    simp only [betaProd]
    norm_num
    field_simp
  rw [e]
  exact periods.mul_mem (periods.algebraMap_mem _) (beta_mem (by decide) (by decide))

def quadraticSeven : DirichletCharacter ℂ 7 :=
  (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)

theorem two_order : orderOf (2 : ZMod 7) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

theorem seven_odd : quadraticSeven.Odd := by
  change (Int.castRingHom ℂ) (quadraticChar (ZMod 7) (-1)) = -1
  rw [quadraticChar_neg_one (by rw [ringChar.eq (ZMod 7) 7]; decide),ZMod.card,show ZMod.χ₄ (↑(7 : ℕ)) = -1 from by decide]
  simp

theorem seven_at_two : quadraticSeven 2 = 1 := by
  change (Int.castRingHom ℂ) (quadraticChar (ZMod 7) 2) = 1
  rw [show (2: ZMod 7) = 3^2 from by decide,map_pow,
    quadraticChar_sq_one (by decide),map_one]

theorem conductor_seven {χ : DirichletCharacter ℂ 7} (h : χ.Odd) :
    χ.conductor = 7 := by
  let : NeZero χ.conductor := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (by decide))⟩
  have hl := odd_level (primitive_odd h)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp χ.conductor_dvd_level).resolve_left (by omega)

theorem unique_loss {χ : DirichletCharacter ℂ 7} (h : χ.Odd) :
    χ 2 = 1 ↔ χ = quadraticSeven := by
  refine ⟨fun e ↦ ?_,fun e ↦ e.symm ▸ seven_at_two⟩
  apply MulChar.ext
  intro a
  have H : a.val = 1 ∨ a.val = 2 ∨ a.val = 2^2 ∨ a.val = -1 ∨
      a.val = -1*2 ∨ a.val = -1*2^2 := by
    have : ∀ t : ZMod 7, t ≠ 0 → t = 1 ∨ t = 2 ∨ t = 2^2 ∨ t = -1 ∨
        t = -1*2 ∨ t = -1*2^2 := by decide
    exact this _ (fun e ↦ a.ne_zero e)
  have g := seven_odd
  unfold DirichletCharacter.Odd at h g
  rcases H with r|r|r|r|r|r <;> rw [r] <;> simp only [map_one,map_mul,map_pow,h,g,e,seven_at_two]

def raiseSeven := changeLevel (R := ℂ) (by decide : 7 ∣ 14)

theorem raise_bijective : Function.Bijective raiseSeven := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨changeLevel_injective _,?_⟩
  rw [card_eq_totient_of_hasEnoughRootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity]
  decide

theorem raise_odd (χ : DirichletCharacter ℂ 7) : (raiseSeven χ).Odd ↔ χ.Odd := by
  have e := changeLevel_eq_cast_of_dvd' χ (by decide : 7 ∣ 14)
    (show IsCoprime (-1:ℤ) (↑(14:ℕ)) from ⟨-1,0,by norm_num⟩)
  push_cast at e
  unfold DirichletCharacter.Odd raiseSeven
  rw [e]

theorem raise_survives (χ : DirichletCharacter ℂ 7) :
    survives (raiseSeven χ) ↔ χ.Odd ∧ χ ≠ quadraticSeven := by
  unfold survives
  rw [raise_odd]
  refine and_congr_right fun h ↦ ?_
  have h2 : (raiseSeven χ).primitiveCharacter 2 = χ 2 := by
    have e := primitiveCharacter_changeLevel_apply (by decide : 7 ∣ 14) χ (2:ℤ)
    rw [primitiveCharacter_apply_of_isCoprime χ (show IsCoprime (2:ℤ) (↑(7:ℕ)) from
      ⟨-3,1,by norm_num⟩)] at e
    push_cast at e
    exact e
  have hc : (raiseSeven χ).conductor = 7 :=
    (conductor_changeLevel χ _).trans (conductor_seven h)
  refine Iff.trans ?_ (not_congr (unique_loss h))
  rw [← h2]
  constructor
  · intro H
    simpa using H 2 (by decide) (by decide) (by rw [hc]; decide)
  · intro H p hp hd he
    rw [hc] at he
    have e : p = 2 := by
      rcases hp.dvd_mul.mp (show p ∣ 2 * 7 from hd) with h|h
      · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h
      · contradiction
    simpa [e] using H

theorem other_two :
    Nat.card {χ : DirichletCharacter ℂ 7 // χ.Odd ∧ χ 2 ≠ 1} = 2 := by
  let e := Equiv.ofBijective _ raise_bijective
  have E : {χ : DirichletCharacter ℂ 7 // χ.Odd ∧ χ 2 ≠ 1} ≃
      {χ : DirichletCharacter ℂ 14 // survives χ} := by
    apply Equiv.subtypeEquiv e
    intro χ
    rw [show e χ = raiseSeven χ from rfl,raise_survives]
    exact and_congr_right fun h ↦ not_congr (unique_loss h)
  rw [Nat.card_congr E]
  have t := rank14
  unfold r at t
  omega

end GammaPeriods.Article
