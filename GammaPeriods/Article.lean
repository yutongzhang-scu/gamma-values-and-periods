import GammaPeriods.UnitsProof
import GammaPeriods.CMProducts
import GammaPeriods.Pullback
import GammaPeriods.DistinctWeights

noncomputable section
namespace GammaPeriods.Article
open Descent Tower Weights KZ IntermediateField Fermat Multiplicative

abbrev F := Fr periods

theorem proposition_2_1 :
    Real.Gamma (1/14) * Real.Gamma (9/14) * Real.Gamma (11/14) =
      4 * Real.pi ^ (3/2 : ℝ) ∧
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) ≤ 3 ∧
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) < ↑(1 + Nat.totient 14 / 2 : ℕ) :=
  ⟨gamma_fourteen,gmr_counterexample_rat⟩

theorem upper (N : ℕ) [NeZero N] (h : 2 < N) :
    Algebra.trdeg k (reducedField N) ≤ ↑(r N) :=
  Distribution.upper (by omega)

section
variable (C : Library) (o : C.O)
include o

theorem theorem_1_1 : First periods := C.columns.first (C.orbit o)

def profinite (C : Library) (o : C.O) : Gal(allGamma periods / Fr periods) ≃ₜ* limit periods :=
  C.columns.profinite (C.orbit o)

theorem proposition_2_2 (N : ℕ) (hn : 2 < N) :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  let : NeZero N := ⟨by omega⟩
  let : Fact (2 < N) := ⟨hn⟩
  exact C.columns.trdeg (C.orbit o) N

theorem exact_fourteen :
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) = 3 := by
  rw [trdeg_base_change]
  have h := (proposition_2_2 C o 14 (by decide)).1
  rw [rank14,Nat.cast_ofNat] at h
  exact h

section
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

theorem motion : JointMotion periods N := C.columns.motion (C.orbit o)

theorem theorem_1_2 (D : Cyclotomic.Data N) :
    ∃ c : Weights.Char N, Main periods c :=
  C.columns.second (C.orbit o) D.typePeriods

theorem any_representatives (D : Cyclotomic.Data N) {c : Weights.Char N}
    (r : realizes c) : Main periods c :=
  (motion C o).main D.typePeriods r

theorem lemma_5_1 {ι : Type} (p : ι → Exps)
    (h : LinearIndependent ℚ (fun i ↦ wt N (p i))) :
    AlgebraicIndependent k (fun i ↦ expr N (ofAdd (p i))) := by
  obtain ⟨a⟩ := action_of_orbit (motion (N := N) C o).orbit
  exact a.expressions p h

theorem algebraic_iff (p : Exps) :
    IsAlgebraic ℚ (expr N (ofAdd p)) ↔ wt N p = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ Distribution.algebraic_of_zero h⟩
  by_contra hn
  have hi := lemma_5_1 C o (N := N) (fun _ : Unit ↦ p) (linearIndependent_unique_iff.mpr hn)
  exact (algebraicIndependent_singleton_iff ()).mp hi (h.tower_top k)

theorem ratio_iff (p q : Exps) :
    IsAlgebraic ℚ (expr N (ofAdd p) / expr N (ofAdd q)) ↔ wt N p = wt N q := by
  simpa only [ofAdd_sub,MonoidHom.map_div,map_sub,sub_eq_zero] using
    algebraic_iff C o (N := N) (p-q)

end

end

section
variable (C : Library) (o : C.O)
include o

theorem tower : GammaTowerInput periods := C.columns.tower (C.orbit o)

variable {ι κ : Type} (s : Finset ι) (q : ι → ℚ)
    (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1)

include hq in
theorem corollary_6_1_degree (m : ι → ℤ) :
    Module.finrank F F⟮ratProduct s q m⟯ = (ratSum s q m).den :=
  product_degree (tower C o) s q hq m

include hq in
theorem corollary_6_1_independence (m : κ → ι → ℤ)
    (hm : Function.Injective (fun j ↦ Int.fract (ratSum s q (m j)))) :
    LinearIndependent F (fun j ↦ ratProduct s q (m j)) :=
  product_independence (tower C o) s q hq m hm


end

theorem third_example (C : Library) (o : C.O) :
    G (1/3)^3 / (↑Real.pi : ℂ)^2 ∈ F ∧
    G (1/3)^3 / (↑Real.pi : ℂ)^2 ∉ periods := by
  let : Fact (2 < 3) := ⟨by decide⟩
  obtain ⟨c,r⟩ := Weights.choice (N := 3)
  have H := C.columns.necessary (C.orbit o) r
  let m : ℕ → ℚ := fun a ↦ if a = 1 then 3 else 0
  have e : A 3 (-2) m = G (1/3)^3 / (↑Real.pi : ℂ)^2 := by
    rw [A,Finset.prod_eq_single_of_mem 1 (by decide)]
    · norm_num [m,G,Real.rpow_neg Real.pi_pos.le,div_eq_mul_inv,mul_comm]
    · intro i _ hi
      simp [m,hi]
  refine ⟨Paper.third_fraction,fun h ↦ ?_⟩
  rw [← e] at h
  let u : U 3 := ZMod.unitOfCoprime 2 (by decide)
  obtain ⟨z,hz,he⟩ := H.ring_test _ _ h u
  have hv : u.val.val = 2 := rfl
  norm_num [profile,m,ite_mul,Finset.mem_Ico,concrete_column,hv] at he
  linarith [show (0:ℚ) ≤ z by exact_mod_cast hz]



theorem third_cube :
    G (1/3)^3 = (2 * Real.pi / (↑(Real.sqrt 3) : ℂ)) * beta 3 1 ∧
    G (1/3)^3 ∈ periods := by
  have a : gamma 3 1 = G (1/3) := by rw [gamma_one]; norm_num
  rw [← a]
  refine ⟨?_,power_period (by decide)⟩
  have b : algebraMap k ℂ (sinK 3) = ↑(Real.sin (Real.pi / 3)) := by
    change Complex.sin _ = _
    norm_num [Complex.ofReal_sin,div_eq_mul_inv]
  rw [gamma_pow (by decide),b,Real.sin_pi_div_three,Complex.ofReal_div,
    Complex.ofReal_ofNat,div_div_eq_mul_div,mul_comm (↑Real.pi : ℂ)]
  simp [betaProd]

theorem third_exclusion (C : Library) (o : C.O) :
    Module.finrank F F⟮G (1/3)⟯ = 3 ∧ G (1/3) ∉ F := by
  have e : Module.finrank F F⟮G (1/3)⟯ = 3 := by
    rw [← show gamma 3 1 = G (1/3) by rw [gamma_one]; norm_num]
    exact (theorem_1_1 C o).degree (N := 3) (a := 1) (by decide) (by decide) (by decide)
  refine ⟨e,fun h ↦ ?_⟩
  have t : G (1/3) ∈ (⊥ : IntermediateField F ℂ) := mem_bot.mpr ⟨⟨_,h⟩,rfl⟩
  have a := finrank_adjoin_simple_eq_one_iff.mpr t
  rw [e] at a
  contradiction

section
variable {ι : Type} {N : ℕ} [NeZero N] [Fact (2 < N)]


theorem distinct_finite' [Fintype ι] {c : Weights.Char N} (r : realizes c) (H : AlgebraicIndependent k (generators c))
    (p : ι → Exps) (hp : Function.Injective (fun i ↦ wt N (p i))) :
    LinearIndependent k (fun i ↦ expr N (ofAdd (p i))) :=
  Paper.distinct_finite_of_indep r H p hp

end
/-- The independent-generator argument also gives linear independence when
the weights are merely distinct. -/
theorem distinct_weights (C : Library) (o : C.O) {N : ℕ} [NeZero N] [Fact (2 < N)]
    {ι : Type} (p : ι → Exps) (hp : Function.Injective (fun i ↦ wt N (p i))) :
    LinearIndependent k (fun i ↦ expr N (ofAdd (p i))) := by
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  obtain ⟨a⟩ := action_of_orbit (motion (N := N) C o).orbit
  have H := a.generators_independent r
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact distinct_finite' r H (fun i : s ↦ p i) (hp.comp Subtype.val_injective)

end GammaPeriods.Article
