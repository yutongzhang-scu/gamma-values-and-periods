import GammaPeriods.Representatives

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open Multiplicative

theorem common_den {ι : Type} (s : Finset ι) (f : ι → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, ∃ z : ℤ, (z : ℚ) = n * f i := by
  refine ⟨∏ i ∈ s, (f i).den, Finset.prod_pos fun i _ ↦ (f i).den_pos, ?_⟩
  intro i hi
  obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem (fun j ↦ (f j).den) hi
  refine ⟨d * (f i).num,?_⟩
  rw [hd,mul_comm (f i).den]
  push_cast
  rw [mul_assoc,Rat.den_mul_eq_num]

theorem scale_D [NeZero N] (p : Exps) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : D N, ∀ h, (v.val h : ℚ) = n * wt N p h := by
  obtain ⟨n,hn,h⟩ := common_den Finset.univ (wt N p)
  choose z hz using fun i ↦ h i (Finset.mem_univ _)
  have hm : z ∈ D N := by
    intro i
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add,hz,← mul_add]
    change (n:ℚ) * (profile p.1 p.2 i + profile p.1 p.2 (-i)) =
      n * (profile p.1 p.2 (1 : U N) + profile p.1 p.2 (-1 : U N))
    rw [paired,paired]
  exact ⟨n,hn,⟨z,hm⟩,hz⟩

def ZeroWeight (N : ℕ) : Prop :=
  ∀ p : Exps, wt N p = 0 → IsAlgebraic k (expr N (ofAdd p))

theorem expr_ne (N : ℕ) (p : Exps) : expr N (ofAdd p) ≠ 0 :=
  (Group.isUnit (ofAdd p)).map (expr N) |>.ne_zero

theorem realization_compare [NeZero N] {c : Char N} (C : realizes c)
    (Z : ZeroWeight N) : Comparison c := by
  constructor
  · intro v
    obtain ⟨p,e,h⟩ := C v
    exact ⟨p.1,p.2,e,h⟩
  · intro b m
    let p : Exps := (b,m)
    obtain ⟨n,hn,v,hv⟩ := scale_D (N := N) p
    obtain ⟨q,hq,eq⟩ := C v
    have hw : wt N (n • p - q) = 0 := by
      rw [map_sub,map_nsmul,sub_eq_zero]
      funext i
      rw [Pi.smul_apply,nsmul_eq_mul,eq,hv]
    obtain ⟨a,ha⟩ := mem_k_of_alg (Z _ hw)
    have h0 : a ≠ 0 := by
      intro e
      exact expr_ne N _ (ha.symm.trans (by rw [e,map_zero]))
    refine ⟨n,hn,v,hv,a,h0,?_⟩
    change algebraMap k ℂ a = expr N ((ofAdd p)^n / ofAdd q) at ha
    rw [MonoidHom.map_div,map_pow] at ha
    rw [← hq]
    exact (div_eq_iff (expr_ne N q)).mp ha.symm

end GammaPeriods.Weights
