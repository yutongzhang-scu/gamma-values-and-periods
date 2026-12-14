import GammaPeriods.Algebraicity

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

open MvPolynomial

variable {ι σ : Type} [Fintype σ] {z : σ → ℂ}

theorem laurent_independent (h : AlgebraicIndependent k z)
    (e : ι → σ → ℤ) (he : Function.Injective e) :
    LinearIndependent k (fun i ↦ ∏ j, z j ^ e i j) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let u (j : σ) : ℤ := (∑ i ∈ s, (e i j).natAbs : ℕ)
  have hu (i : s) (j : σ) : 0 ≤ u j + e i j := by
    have hh : (e i j).natAbs ≤ ∑ x ∈ s, (e x j).natAbs :=
      Finset.single_le_sum (f := fun x ↦ (e x j).natAbs) (fun _ _ ↦ Nat.zero_le _) i.property
    dsimp only [u]
    omega
  let d (i : s) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ (u j + e i j).toNat)
  have hd (i : s) (j : σ) : (d i j : ℤ) = u j + e i j := Int.toNat_of_nonneg (hu i j)
  have inj : Function.Injective d := by
    intro a b heq
    apply Subtype.ext
    apply he
    funext j
    exact add_left_cancel ((hd a j).symm.trans (by rw [heq,hd]))
  have hl := ((basisMonomials σ k).linearIndependent.map' (aeval z).toLinearMap
    (LinearMap.ker_eq_bot_of_injective h)).comp d inj
  apply LinearIndependent.of_comp (LinearMap.mulLeft k (∏ j, z j ^ u j))
  convert hl using 1
  funext i
  simp only [Function.comp_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,
    coe_basisMonomials,aeval_monomial,map_one,one_mul]
  rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [← zpow_add₀ (h.ne_zero _),← hd,zpow_natCast]

end GammaPeriods.Paper

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

open Multiplicative
variable {ι : Type} {N : ℕ} [NeZero N] [Fact (2 < N)]

theorem distinct_finite_of_indep [Fintype ι] {c : Weights.Char N} (r : realizes c)
    (H : AlgebraicIndependent k (generators c))
    (p : ι → Exps) (hp : Function.Injective (fun i ↦ wt N (p i))) :
    LinearIndependent k (fun i ↦ expr N (ofAdd (p i))) := by
  classical
  obtain ⟨n,hn,h⟩ := common_den Finset.univ (fun x : ι × U N ↦ wt N (p x.1) x.2)
  choose z hz using fun i j ↦ h (i,j) (Finset.mem_univ _)
  have hm (i) : z i ∈ D N := by
    intro a
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add,hz,← mul_add]
    change (n:ℚ) * (profile (p i).1 (p i).2 a + profile (p i).1 (p i).2 (-a)) =
      n * (profile (p i).1 (p i).2 (1 : U N) + profile (p i).1 (p i).2 (-1 : U N))
    rw [paired,paired]
  let v : ι → D N := fun i ↦ ⟨_,hm i⟩
  have hv : Function.Injective v := by
    intro i j hij
    apply hp
    funext a
    apply mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity)
    rw [← hz,← hz]
    exact congrArg (fun x : D N ↦ (x.val a : ℚ)) hij
  let e : ι → I N → ℤ := fun i ↦ basis.repr (v i)
  have he : Function.Injective e := fun _ _ h ↦ hv (basis.repr.injective (DFunLike.ext' h))
  let y (j : I N) := (generators c j) ^ ((n:ℂ)⁻¹ : ℂ)
  have hy (j) : y j ^ n = generators c j := by
    unfold y
    rw [← Complex.cpow_mul_nat,inv_mul_cancel₀ (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne'),Complex.cpow_one]
  have ha : AlgebraicIndependent k y := independent_of_radicals H
    (fun j ↦ ⟨n,hn,1,one_ne_zero,by rw [hy,map_one,one_mul]⟩)
  let u (i : ι) := ∏ j, y j ^ e i j
  have hu (i) : u i ^ n = value c (v i) := by
    unfold u
    rw [← Finset.prod_pow]
    conv_rhs => rw [← basis.sum_repr (v i),value,ofAdd_sum,map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hy]
    exact (c.map_zpow _ _).symm
  have hl : LinearIndependent k u := laurent_independent ha e he
  have aux (i) : ∃ a : kˣ, expr N (ofAdd (p i)) = a • u i := by
    obtain ⟨q,hq,hv⟩ := r (v i)
    have hw : wt N (n • p i - q) = 0 := by
      rw [map_sub,map_nsmul,sub_eq_zero]
      funext j
      rw [Pi.smul_apply,nsmul_eq_mul,hv]
      exact (hz i j).symm
    have heq : IsAlgebraic k (expr N (ofAdd (p i)) / u i) := by
      apply IsAlgebraic.of_pow hn
      change expr N (ofAdd q) = _ at hq
      rw [div_pow,hu,← hq,← map_pow,← MonoidHom.map_div]
      exact Distribution.zeroWeight _ hw
    obtain ⟨a,ha'⟩ := mem_k_of_alg heq
    have hu' := hl.ne_zero i
    have hn' : a ≠ 0 := fun e ↦ div_ne_zero (expr_ne N _) hu' (by rw [← ha',e,map_zero])
    exact ⟨Units.mk0 a hn',by rw [Units.smul_def,Algebra.smul_def]; exact (div_eq_iff hu').mp ha'.symm⟩
  choose a h using aux
  exact (show (fun i ↦ expr N (ofAdd (p i))) = a • u from funext h).symm ▸ hl.units_smul a

theorem distinct_finite [Fintype ι] {c : Weights.Char N} (H : Main periods c)
    (p : ι → Exps) (hp : Function.Injective (fun i ↦ wt N (p i))) :
    LinearIndependent k (fun i ↦ expr N (ofAdd (p i))) :=
  distinct_finite_of_indep H.reps H.indep p hp

end GammaPeriods.Paper

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

open Multiplicative

/-- Linear independence for all pairwise distinct weights, including rational
exponents. No common denominator is needed across an infinite family. -/
theorem distinct_weights (C : Geometry periods) (O : C.Orbit)
    {N : ℕ} [NeZero N] [Fact (2 < N)] {ι : Type} (p : ι → Exps)
    (hp : Function.Injective (fun i ↦ wt N (p i))) :
    LinearIndependent k (fun i ↦ expr N (ofAdd (p i))) := by
  obtain ⟨c,H⟩ := theorem_1_2 C O N
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact distinct_finite H (fun i : s ↦ p i) (hp.comp Subtype.val_injective)

end GammaPeriods.Paper
