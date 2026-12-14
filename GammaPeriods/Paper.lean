import GammaPeriods.ExactRank
import GammaPeriods.Matrices
import GammaPeriods.Periods
import GammaPeriods.Units

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

abbrev F := Fr periods

/-- Removing the Tate factor in the Beta product gives a second
unconditional period, for every denominator at least two. -/
theorem power_div_pi {N : ℕ} (hn : 2 ≤ N) :
    gamma N 1 ^ N / (↑Real.pi : ℂ) ∈ periods := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [gamma_pow hn,div_eq_mul_inv _ (algebraMap _ _ _),mul_assoc,
    mul_div_cancel_left₀ _ hp,← map_inv₀]
  exact periods.mul_mem (periods.algebraMap_mem _) ((beta_periods _).prod_mem (by omega))

theorem third_period : G (1/3) ^ 3 / ↑Real.pi ∈ periods := by
  simpa only [gamma_one,Nat.cast_ofNat] using power_div_pi (by decide : 2 ≤ 3)

theorem third_fraction : G (1/3) ^ 3 / (↑Real.pi : ℂ)^2 ∈ F :=
  mem_Fr.mpr ⟨_,power_period (by decide : 2 ≤ 3),_,periods.pow_mem pi_mem 2,
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),by rw [gamma_one]; norm_num⟩

variable (C : Geometry periods) (O : C.Orbit)
include O

theorem theorem_1_1 : First periods := C.first O

theorem theorem_1_2 (N : ℕ) [Fact (2 < N)] : ∃ c : Weights.Char N, Main periods c := by
  have hn := Fact.out (p := 2 < N)
  let : NeZero N := ⟨by omega⟩
  exact (C.second O N).1

theorem proposition_2_2 (N : ℕ) (hn : 2 < N) :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  let : NeZero N := ⟨by omega⟩
  let : Fact (2 < N) := ⟨hn⟩
  exact (C.second O N).2

theorem exact_fourteen :
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) = 3 := by
  rw [trdeg_base_change]
  have h := (proposition_2_2 C O 14 (by decide)).1
  rw [rank14,Nat.cast_ofNat] at h
  exact h

theorem tower : GammaTowerInput periods :=
  ⟨fun N _ ↦ beta_periods N,(C.systems O).tower.1.orbit⟩

variable {ι κ : Type} (s : Finset ι) (q : ι → ℚ)
    (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1)

include hq in
theorem corollary_degree (m : ι → ℤ) :
    Module.finrank F F⟮ratProduct s q m⟯ = (ratSum s q m).den :=
  product_degree (tower C O) s q hq m

include hq in
theorem corollary_independence (m : κ → ι → ℤ)
    (hm : Function.Injective (fun j ↦ Int.fract (ratSum s q (m j)))) :
    LinearIndependent F (fun j ↦ ratProduct s q (m j)) :=
  product_independence (tower C O) s q hq m hm

end GammaPeriods.Paper

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

theorem third_example (C : Geometry periods) (O : C.Orbit) :
    G (1/3)^3 / (↑Real.pi : ℂ)^2 ∈ F ∧
    G (1/3)^3 / (↑Real.pi : ℂ)^2 ∉ periods := by
  let : Fact (2 < 3) := ⟨by decide⟩
  obtain ⟨c,H⟩ := theorem_1_2 C O 3
  let m : ℕ → ℚ := fun a ↦ if a = 1 then 3 else 0
  have e : A 3 (-2) m = G (1/3)^3 / (↑Real.pi : ℂ)^2 := by
    rw [A,Finset.prod_eq_single_of_mem 1 (by decide)]
    · norm_num [m,G,Real.rpow_neg Real.pi_pos.le,div_eq_mul_inv,mul_comm]
    · intro i _ hi
      simp [m,hi]
  refine ⟨third_fraction,fun h ↦ ?_⟩
  rw [← e,H.ring_iff] at h
  let u : U 3 := ZMod.unitOfCoprime 2 (by decide)
  obtain ⟨z,hz,he⟩ := h u
  have hv : u.val.val = 2 := rfl
  norm_num [profile,m,ite_mul,Finset.mem_Ico,concrete_column,hv] at he
  linarith [show (0:ℚ) ≤ z by exact_mod_cast hz]

end GammaPeriods.Paper
