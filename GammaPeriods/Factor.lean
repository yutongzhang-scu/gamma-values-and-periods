import GammaPeriods.Euler

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

namespace OddDistribution
variable (D : OddDistribution) [NeZero n]

def factor (χ : DirichletCharacter ℂ n) : ℂ :=
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  D.coeff χ.primitiveCharacter / bernoulli.coeff χ.primitiveCharacter

theorem factor_spec (hn : 1 < n) (χ : DirichletCharacter ℂ n) [NeZero m] (hd : n ∣ m) :
    D.coeff χ = bernoulli.coeff χ * D.factor (changeLevel hd χ) := by
  rcases χ.even_or_odd with he|ho
  · rw [coeff,coeff,even_freq (D.neg_value hn) he,even_freq (bernoulli.neg_value hn) he,zero_mul]
  let ψ := changeLevel hd χ
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hf : ψ.conductor ∣ n := by rw [show ψ.conductor = χ.conductor from conductor_changeLevel _ _]; exact χ.conductor_dvd_level
  have e : changeLevel hf ψ.primitiveCharacter = χ := by
    apply changeLevel_injective hd
    rw [← changeLevel_trans,changeLevel_primitiveCharacter]
  have hodd : ψ.Odd := by
    change ψ (-1) = -1
    have e' := changeLevel_eq_cast_of_dvd' χ hd (isCoprime_one_left.neg_left)
    simp only [Int.cast_neg,Int.cast_one] at e'
    exact e'.trans ho
  have hh := primitive_odd hodd
  have h := D.propagate (odd_level hh) ψ.primitiveCharacter (D.factor ψ)
    (mul_div_cancel₀ _ (primitive_bernoulli hh ψ.primitiveCharacter_isPrimitive)).symm hf
  rw [e] at h
  exact h

theorem dual :
    ∃ l : (U n → ℂ) →ₗ[ℂ] ℂ, ∀ χ : DirichletCharacter ℂ n, l (wave χ) = D.factor χ := by
  let f : DirichletCharacter ℂ n → U n →* ℂ := fun ψ ↦
    { toFun := wave ψ
      map_one' := by simp [wave]
      map_mul' := by
        intro a b
        rw [wave,wave,wave,ZMod.inv_coe_unit,ZMod.inv_coe_unit,ZMod.inv_coe_unit,
          mul_inv_rev,Units.val_mul,map_mul,mul_comm] }
  have hi : Function.Injective f := by
    intro x y he
    apply MulChar.ext
    intro a
    have h : wave x a⁻¹ = wave y a⁻¹ := DFunLike.congr_fun he a⁻¹
    simpa [wave,ZMod.inv_coe_unit] using h
  have h : LinearIndependent ℂ (wave (N := n)) := (linearIndependent_monoidHom (U n) ℂ).comp f hi
  obtain ⟨l,hl⟩ := ((Finsupp.linearCombination ℂ (D.factor (n := n))).comp h.repr).exists_extend
  refine ⟨l,fun χ ↦ ?_⟩
  let u : Submodule.span ℂ (Set.range (wave (N := n))) := ⟨_,Submodule.subset_span ⟨χ,rfl⟩⟩
  have hu := LinearMap.congr_fun hl u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h.repr_eq_single χ u rfl,
    Finsupp.linearCombination_single,one_smul] at hu
  exact hu

end OddDistribution
end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

namespace OddDistribution
variable (D : OddDistribution) [NeZero n] [NeZero m]

theorem transform (χ : DirichletCharacter ℂ n) (a : U n) :
    freq χ (fun i ↦ D.values n (a*i)) = wave χ a * D.coeff χ := by
  rw [wave,ZMod.inv_coe_unit,coeff,freq,freq,mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro i
  change _ = χ a⁻¹.val * (χ (a*i).val * (D.values n (a*i) : ℂ))
  rw [← mul_assoc,← map_mul,← Units.val_mul,inv_mul_cancel_left]

def liftFun (hd : n ∣ m) : (U n → ℂ) →ₗ[ℂ] (U m → ℂ) where
  toFun f := f ∘ ZMod.unitsMap hd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero n] [NeZero m] in
theorem liftWave (hd : n ∣ m) (χ : DirichletCharacter ℂ n) :
    liftFun hd (wave χ) = wave (changeLevel hd χ) := by
  funext i
  change wave χ (ZMod.unitsMap hd i) = _
  rw [wave,wave,ZMod.inv_coe_unit,ZMod.inv_coe_unit,← map_inv,
    ZMod.unitsMap_val,changeLevel_eq_cast_of_dvd]

theorem transform_eq (hn : 1 < n) (hd : n ∣ m) (a : U n) (l : (U m → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ χ, l (wave χ) = D.factor χ) :
    l (fun h ↦ (bernoulli.values n (a * ZMod.unitsMap hd h) : ℂ)) = D.values n a := by
  let f := fun i ↦ bernoulli.values n (a*i)
  let g := fun i ↦ D.values n (a*i)
  have he := congrArg (l.comp (liftFun hd)) (fourier f)
  have hg := congrFun (fourier g) 1
  simp only [map_sum,map_smul,LinearMap.comp_apply,liftWave,hl,smul_eq_mul,f,
    bernoulli.transform] at he
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,D.transform,cx,mul_one] at hg
  have h1 (χ : DirichletCharacter ℂ n) : wave χ 1 = 1 := by simp [wave]
  have ht := Nat.totient_pos.mpr (NeZero.pos n)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr ht.ne' : (n.totient:ℂ) ≠ 0)
  apply he.symm.trans
  rw [← hg]
  apply sum_congr rfl
  intro χ _
  rw [h1,mul_one,D.factor_spec hn χ hd,mul_assoc]

end OddDistribution
end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

namespace OddDistribution
variable (D : OddDistribution) [NeZero n]

/-- The odd part of every rational distribution factors through the
Bernoulli columns at a single common level, including imprimitive columns. -/
theorem factor_columns :
    ∃ l : (U n → ℂ) →ₗ[ℂ] ℂ, ∀ a : ℕ, 0 < a → a < n →
    l (fun h ↦ 2 * (column a h : ℂ) - 1) = D.g ((a:ℚ)/n) := by
  obtain ⟨l,hl⟩ := D.dual (n := n)
  refine ⟨l,fun a ha hn ↦ ?_⟩
  let d := a.gcd n
  let m := n/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have hd₁ : d ∣ a := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ n := Nat.gcd_dvd_right _ _
  have ha' : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha hd₁) hd
  have hl' : a/d < m := Nat.div_lt_div_of_lt_of_dvd hd₂ hn
  have hm : 1 < m := by omega
  let : NeZero m := ⟨by omega⟩
  have hmn : m ∣ n := Nat.div_dvd_of_dvd hd₂
  let u : U m := ZMod.unitOfCoprime (a/d) (Nat.coprime_div_gcd_div_gcd hd)
  have hv : u.val.val = a/d := ZMod.val_natCast_of_lt hl'
  have e : u.val.val * (n/m) = a := by
    rw [hv,Nat.div_div_self hd₂ (NeZero.ne n),Nat.div_mul_cancel hd₁]
  have f (h : U n) : 2 * (column a h : ℂ) - 1 =
      ↑(bernoulli.values m (u * ZMod.unitsMap hmn h)) := by
    rw [bernoulli_eq,← lift_column hmn,e]
    push_cast
    rfl
  simp_rw [f]
  rw [D.transform_eq hm hmn u l hl,values,hv]
  have h1 : ((a/d:ℕ) : ℚ) * d = a := by exact_mod_cast Nat.div_mul_cancel hd₁
  have h2 : (m:ℚ) * d = n := by exact_mod_cast Nat.div_mul_cancel hd₂
  rw [← h1,← h2,mul_div_mul_right _ _ (by positivity : (d:ℚ) ≠ 0)]

end OddDistribution
end GammaPeriods.Distribution
