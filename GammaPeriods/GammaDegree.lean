import GammaPeriods.Beta
import GammaPeriods.Pi
import GammaPeriods.Axis
import GammaPeriods.Radical

noncomputable section
open Real
namespace GammaPeriods

open Descent AddMonoidAlgebra IntermediateField Multiplicative

/-- The analytic inputs are actual beta values. The following is the geometric
period input for the Fermat curve at level N. -/
structure BetaPeriods (P : Subalgebra k ℂ) (N : ℕ) : Prop where
  pi_mem : ↑Real.pi ∈ P
  beta_mem : ∀ j : ℕ, 0 < j → j+1 < N → beta N j ∈ P

/-- The identity-embedding orbit. There is no condition on signs of exponents
in the two moved periods here. This version suffices for degrees. -/
def FermatOrbit (P : Subalgebra k ℂ) (N : ℕ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∃ T : Chart k piChar, ∃ u v : T.A, (u : ℂ) = a ∧ (v : ℂ) = b ∧
    ∀ j : ℕ, 0 < j → j+1 < N → ∃ z : T.A, T.move z = single (1 : ℤ) (beta N j)

variable {P : Subalgebra k ℂ} {N a : ℕ}

theorem tate_fermat_two (O : TateOrbit P) : FermatOrbit P 2 := by
  intro a ha b hb
  obtain ⟨T,u,v,hu,hv,_⟩ := O a ha b hb
  exact ⟨T,u,v,hu,hv,fun _ _ _ ↦ by omega⟩

theorem BetaPeriods.prod_mem (h : BetaPeriods P N) (ha : a < N) : betaProd N a ∈ P := by
  apply Subalgebra.prod_mem
  intro i hi
  rw [Finset.mem_range] at hi
  exact h.beta_mem _ (by omega) (by omega)

theorem BetaPeriods.gamma_pow_mem (h : BetaPeriods P N) (hN : 2 ≤ N) :
    gamma N 1 ^ N ∈ P := by
  rw [gamma_pow hN, div_eq_mul_inv, ← map_inv₀]
  exact P.mul_mem (P.mul_mem h.pi_mem (P.algebraMap_mem _)) (h.prod_mem (by omega))

theorem BetaPeriods.gamma_ratio (h : BetaPeriods P N) (ha : 0 < a) (ha' : a < N) :
    gamma N a / gamma N 1 ^ a ∈ Fr P := by
  have hp : 0 < N := by omega
  rw [gamma_eq_pow_div hp ha, div_right_comm, div_self (pow_ne_zero a (gamma_ne hp Nat.one_pos)),
    one_div]
  exact (Fr P).inv_mem (subset_Fr (h.prod_mem ha'))

theorem BetaPeriods.gamma_pow_mem_Fr (h : BetaPeriods P N) (ha : 0 < a) (ha' : a < N) :
    gamma N a ^ N ∈ Fr P := by
  rw [gamma_eq_pow_div (by omega) ha, div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  exact (Fr P).div_mem (pow_mem (subset_Fr (h.gamma_pow_mem (by omega))) _)
    (pow_mem (subset_Fr (h.prod_mem ha')) _)

namespace Descent.Chart
variable {T : Chart k piChar}

theorem betaProd_move (hs : ∀ j : ℕ, 0 < j → j+1 < N →
    ∃ z : T.A, T.move z = single (1 : ℤ) (beta N j)) (ha : 0 < a) (ha' : a < N) :
    ∃ z : T.A, (z : ℂ) = betaProd N a ∧
      T.move z = single ((a : ℤ)-1) (betaProd N a) := by
  induction a,ha using Nat.le_induction with
  | base =>
    refine ⟨1,by simp [betaProd],?_⟩
    rw [map_one,one_def]
    simp only [Nat.cast_one,sub_self,betaProd,Nat.sub_self,Finset.range_zero,Finset.prod_empty]
  | succ a ha ih =>
    obtain ⟨b,hb,hb'⟩ := ih (by omega)
    obtain ⟨z,hz⟩ := hs a ha ha'
    have he : (z : ℂ) = beta N a := by rw [← T.one z, hz, atOne_single]
    refine ⟨b*z, ?_,?_⟩
    · rw [Subalgebra.coe_mul,hb,he,betaProd_succ _ ha]
    · rw [map_mul,hb',hz,single_mul_single,betaProd_succ _ ha]
      congr 1
      omega

theorem gamma_pow_move (hN : 2 ≤ N) (hs : ∀ j : ℕ, 0 < j → j+1 < N →
    ∃ z : T.A, T.move z = single (1 : ℤ) (beta N j)) :
    ∃ z : T.A, (z : ℂ) = gamma N 1 ^ N ∧
      T.move z = single ((N : ℤ)-1) (gamma N 1 ^ N) := by
  obtain ⟨b,hb,hb'⟩ := betaProd_move hs (by omega : 0 < N-1) (by omega)
  obtain ⟨u,hu⟩ := T.gen (piLift 1)
  change T.move u = single (1 : ℤ) ((↑Real.pi : ℂ) ^ (1 : ℤ)) at hu
  rw [zpow_one] at hu
  let c := (sinK N)⁻¹
  have he : T.move (algebraMap k T.A c) = single 0 (algebraMap k ℂ c) := by
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,one_def]
    simp [Algebra.smul_def]
  let z := u * algebraMap k T.A c * b
  have hz : T.move z = single ((N : ℤ)-1) (gamma N 1 ^ N) := by
    rw [show z = _ from rfl, map_mul, map_mul, hu, he, hb', single_mul_single,
      single_mul_single, gamma_pow hN, div_eq_mul_inv, ← map_inv₀]
    congr 1
    omega
  exact ⟨z,by rw [← T.one, hz, atOne_single],hz⟩

end Descent.Chart

theorem gamma_one_return (O : FermatOrbit P N) (hN : 2 ≤ N)
    (d : ℕ) (hd : gamma N 1 ^ d ∈ Fr P) : N ∣ d := by
  have h0 := gamma_ne (by omega : 0 < N) Nat.one_pos
  obtain ⟨a,ha,b,hb,hb',eq⟩ := mem_Fr.mp hd
  obtain ⟨T,u,t,rfl,rfl,hs⟩ := O a ha b hb
  obtain ⟨z,hz,hz'⟩ := Chart.gamma_pow_move hN hs
  have hu : (u : ℂ) ≠ 0 := by
    intro h
    exact pow_ne_zero d h0 (by rw [eq,h,zero_div])
  have hm : u ^ N = z ^ d * t ^ N := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow,Subalgebra.coe_mul,Subalgebra.coe_pow,
      Subalgebra.coe_pow,hz,← pow_mul,Nat.mul_comm,pow_mul,eq,div_pow,
      div_mul_cancel₀ _ (pow_ne_zero N hb')]
  have hn (w : T.A) (hw : (w : ℂ) ≠ 0) : T.move w ≠ 0 := by
    intro he
    exact hw (by rw [← T.one,he,map_zero])
  have he := congrArg (fun a ↦ ord (T.move a)) hm
  have hz0 := pow_ne_zero N h0
  simp only [map_pow,map_mul,hz',ord_mul
    (pow_ne_zero _ (single_ne_zero.mpr hz0)) (pow_ne_zero _ (hn t hb')),
    ord_pow (hn u hu),ord_pow (single_ne_zero.mpr hz0),ord_pow (hn t hb'),
    ord_single _ hz0] at he
  apply (Nat.coprime_self_sub_right (by omega : 1 ≤ N)).mpr (Nat.coprime_one_right N)
    |>.dvd_of_dvd_mul_right
  rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  exact ⟨ord (T.move u) - ord (T.move t),by rw [mul_sub (N : ℤ), he,add_sub_cancel_right]⟩

theorem gamma_pow_iff (B : BetaPeriods P N) (O : FermatOrbit P N)
    (ha : 0 < a) (ha' : a < N) (d : ℕ) :
    gamma N a ^ d ∈ Fr P ↔ N ∣ a*d := by
  have hn : 0 < N := by omega
  have hb := pow_mem (subset_Fr (B.prod_mem ha')) d
  rw [gamma_eq_pow_div hn ha, div_pow, ← pow_mul]
  constructor
  · intro hx
    apply gamma_one_return O (by omega)
    have he := (Fr P).mul_mem hx hb
    rw [div_mul_cancel₀ _ (pow_ne_zero d (betaProd_ne hn a))] at he
    exact he
  · rintro ⟨m,hm⟩
    rw [hm,pow_mul]
    exact (Fr P).div_mem (pow_mem (subset_Fr (B.gamma_pow_mem (by omega))) _) hb

/-- The degree assertion of Theorem 1.1, for every reduced numerator. -/
theorem gamma_degree (B : BetaPeriods P N) (O : FermatOrbit P N)
    (ha : 0 < a) (ha' : a < N) (hc : a.Coprime N) :
    Module.finrank (Fr P) (Fr P)⟮gamma N a⟯ = N :=
  Radical.degree (gamma_ne (by omega) ha) (by omega) (B.gamma_pow_mem_Fr ha ha')
    (fun d hd ↦ hc.symm.dvd_of_dvd_mul_left ((gamma_pow_iff B O ha ha' d).mp hd))

theorem gamma_not_quotient (B : BetaPeriods P N) (O : FermatOrbit P N)
    (ha : 0 < a) (ha' : a < N) : gamma N a ∉ Fr P := by
  intro h
  have hd := (gamma_pow_iff B O ha ha' 1).mp (by simpa)
  rw [mul_one] at hd
  exact ha'.not_ge (Nat.le_of_dvd ha hd)

end GammaPeriods
