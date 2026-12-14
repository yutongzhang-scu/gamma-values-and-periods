import GammaPeriods.Multiplication
import GammaPeriods.Rank

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

theorem sum_blocks {M : Type} [AddCommMonoid M] (hn : 0 < n) (m : ℕ) (f : ℕ → M) :
    ∑ a ∈ range (n*m), f a = ∑ a ∈ range n, ∑ i ∈ range m, f (a + i*n) := by
  rw [← sum_product' (range n) (range m) (fun a i ↦ f (a + i*n))]
  symm
  apply sum_bij' (fun a _ ↦ a.1 + a.2*n) (fun a _ ↦ (a%n,a/n))
  · rintro ⟨a,i⟩ ha
    simp only [mem_product,mem_range] at ha
    rw [mem_range,mul_comm n]
    exact lt_of_lt_of_le (Nat.add_lt_add_right ha.1 _) (by
      rw [add_comm,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ha.2)
  · intro a ha
    simp only [mem_product,mem_range,Nat.mod_lt a hn,true_and,Nat.div_lt_iff_lt_mul hn]
    rwa [mul_comm,← mem_range]
  · rintro ⟨a,i⟩ ha
    simp only [mem_product,mem_range] at ha
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha.1,Nat.add_mul_div_right a i hn,
      Nat.div_eq_of_lt ha.1,zero_add]
  · exact fun a _ ↦ Nat.mod_add_div' _ _
  · exact fun _ _ ↦ rfl

theorem remove_multiples {M : Type} [AddCommMonoid M] (hp : 0 < p) (n : ℕ) (f : ℕ → M) :
    ∑ a ∈ range (n*p), (if p ∣ a then f a else 0) = ∑ b ∈ range n, f (b*p) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun a _ ↦ a*p)
  · exact fun a ha ↦ mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp ha) hp),
      dvd_mul_left _ _⟩
  · exact fun a _ b _ e ↦ Nat.eq_of_mul_eq_mul_right hp e
  · intro b hb
    obtain ⟨hl,hd⟩ := mem_filter.mp hb
    exact ⟨b/p,mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (mem_range.mp hl)),Nat.div_mul_cancel hd⟩
  · exact fun _ _ ↦ rfl

namespace OddDistribution
variable (D : OddDistribution)

def values (n : ℕ) (u : U n) := D.g ((u.val.val : ℚ)/n)

def coeff [NeZero n] (χ : DirichletCharacter ℂ n) := freq χ (D.values n)

theorem coeff_range [NeZero n] (χ : DirichletCharacter ℂ n) :
    D.coeff χ = ∑ a ∈ range n, χ a * D.g ((a:ℚ)/n) := by
  unfold coeff freq values
  rw [sum_units χ (fun a ↦ ↑(D.g ((a.val:ℚ)/n)))]
  apply Finset.sum_bij (fun a _ ↦ a.val)
  · exact fun a _ ↦ mem_range.mpr (ZMod.val_lt _)
  · exact fun a _ b _ e ↦ ZMod.val_injective n e
  · exact fun a ha ↦ ⟨↑a,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
  · intro a _
    rw [ZMod.natCast_zmod_val]

end OddDistribution
end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

theorem raise_char (hp : Nat.Prime p) (χ : DirichletCharacter ℂ n) (a : ℕ) :
    changeLevel (dvd_mul_right n p) χ a = χ a - (if p ∣ a then χ a else 0) := by
  by_cases hd : p ∣ a
  · simp only [hd,↓reduceIte,sub_self]
    exact MulChar.map_nonunit _ (by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right]
      exact fun h ↦ hp.coprime_iff_not_dvd.mp h.2.symm hd)
  simp only [hd,↓reduceIte,sub_zero]
  by_cases h : a.Coprime n
  · have e : a.Coprime (n*p) := Nat.coprime_mul_iff_right.mpr ⟨h,(hp.coprime_iff_not_dvd.mpr hd).symm⟩
    have eq := changeLevel_eq_cast_of_dvd' χ (dvd_mul_right n p) (Nat.isCoprime_iff_coprime.mpr e)
    simpa using eq
  · rw [MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right]; tauto),
      MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]

namespace OddDistribution
variable (D : OddDistribution) [NeZero n]

theorem sum_raise (hn : 1 < n) (hp : 0 < p) (χ : DirichletCharacter ℂ n) :
    ∑ a ∈ range (n*p), χ a * D.g ((a:ℚ) / ↑(n*p:ℕ)) = D.coeff χ := by
  rw [sum_blocks (NeZero.pos n),coeff_range]
  apply sum_congr rfl
  intro a ha
  have hl := mem_range.mp ha
  by_cases ha0 : a = 0
  · subst a
    have : Fact (1 < n) := ⟨hn⟩
    have e : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
    simp [e]
  have hpos : 0 < a := Nat.pos_of_ne_zero ha0
  have hn' := NeZero.pos n
  have hs := D.distribution hp (show 0 < (a:ℚ)/n by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast hl))
  rw [← hs,Rat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  rw [show ((a:ℚ) + i * n) / (n*p) = (a / (n:ℚ) + i) / p by field_simp]

theorem euler (hn : 1 < n) [NeZero p] (hp : Nat.Prime p) (χ : DirichletCharacter ℂ n) :
    D.coeff (changeLevel (dvd_mul_right n p) χ) = (1 - χ p) * D.coeff χ := by
  rw [coeff_range]
  simp only [raise_char hp,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
  rw [sum_raise D hn hp.pos,remove_multiples hp.pos,one_mul]
  congr 1
  rw [coeff_range,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [Nat.cast_mul,map_mul,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr hp.ne_zero),mul_comm (χ b),mul_assoc]

end OddDistribution
end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

namespace OddDistribution
variable (D : OddDistribution)

theorem propagate {d : ℕ} [NeZero d] (hd : 1 < d) (ψ : DirichletCharacter ℂ d)
    (c : ℂ) (hc : D.coeff ψ = bernoulli.coeff ψ * c)
    : ∀ [NeZero n] (h : d ∣ n),
    D.coeff (changeLevel h ψ) = bernoulli.coeff (changeLevel h ψ) * c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro inst h
    by_cases e : n = d
    · subst n
      simpa using hc
    obtain ⟨a,ha⟩ := (show d ∣ n from h)
    have ha1 : a ≠ 1 := by rintro rfl; simp_all
    obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd ha1
    have hh : n = d*b*p := by rw [ha,hb,mul_comm p b,mul_assoc]
    subst hh
    have hp' : 0 < d*b*p := NeZero.pos _
    have he : 0 < d*b := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hp'; omega)
    have hlt : d*b < d*b*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt he
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero (d*b) := ⟨he.ne'⟩
    have hl : 1 < d*b := hd.trans_le (Nat.le_of_dvd he (dvd_mul_right d b))
    rw [changeLevel_trans _ (dvd_mul_right d b) (dvd_mul_right (d*b) p),
      D.euler hl hp,bernoulli.euler hl hp,@ih (d*b) hlt _ (dvd_mul_right d b),mul_assoc]

theorem neg_value [NeZero n] (hn : 1 < n) (a : U n) :
    D.values n (-a) = -D.values n a := by
  have h := unit_pos hn a
  have e : a.val ≠ 0 := fun he ↦ h.ne' (by simp [he])
  let : NeZero a.val := ⟨e⟩
  rw [values,values,Units.val_neg,ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le,
    sub_div,div_self (Nat.cast_ne_zero.mpr (NeZero.ne n)), D.neg]

theorem bernoulli_eq [NeZero n] (a : U n) :
    bernoulli.values n a = 2 * column 1 a - 1 := by
  change 1 - 2 * ((a.val.val:ℚ)/n) = _
  rw [column,Nat.cast_one,mul_one,Int.fract_div_natCast_eq_div_natCast_mod,
    Nat.mod_eq_of_lt (ZMod.val_lt _)]
  ring

theorem primitive_bernoulli [NeZero n] {χ : DirichletCharacter ℂ n} (ho : χ.Odd)
    (hp : χ.IsPrimitive) : bernoulli.coeff χ ≠ 0 := by
  simp only [coeff,freq,bernoulli_eq,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,
    mul_sub,mul_one,mul_left_comm _ (2:ℂ),sum_sub_distrib,← mul_sum,sum_units_zero (odd_ne ho),sub_zero]
  apply mul_ne_zero two_ne_zero
  change freq χ (column 1) ≠ 0
  rw [L0_formula ho]
  exact L0_primitive ho hp

end OddDistribution
end GammaPeriods.Distribution
