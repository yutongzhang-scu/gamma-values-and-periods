import GammaPeriods.Criterion
import GammaPeriods.Beta

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open IntermediateField

def K (N : ℕ) : IntermediateField k ℂ :=
  adjoin k (insert (↑Real.pi) {x | ∃ a : ℕ, 0 < a ∧ a < N ∧ x = gamma N a})

def A (N : ℕ) (b : ℚ) (m : ℕ → ℚ) : ℂ :=
  ↑(Real.pi ^ (b : ℝ)) * ∏ a ∈ Finset.Ico 1 N,
    (↑(Real.Gamma ((a : ℝ) / N) ^ (m a : ℝ)) : ℂ)

theorem radical_mem {F : IntermediateField k ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : (r : ℂ) ∈ F) (q : ℚ) : (↑(r ^ (q : ℝ)) : ℂ) ∈ algebraicClosure F ℂ := by
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow q.den_pos
  have he : (q : ℝ) * q.den = q.num := by
    exact_mod_cast (div_eq_iff (by positivity : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q) |>.symm
  rw [← Complex.ofReal_pow,← Real.rpow_mul_natCast hr,he,Real.rpow_intCast,Complex.ofReal_zpow]
  exact algebraic_of_mem (F.pow_mem h q.num)

theorem A_alg (N : ℕ) (b : ℚ) (m : ℕ → ℚ) : IsAlgebraic (K N) (A N b m) := by
  rw [← mem_algebraicClosure_iff,A]
  apply IntermediateField.mul_mem
  · exact radical_mem Real.pi_pos.le (subset_adjoin _ _ (Set.mem_insert _ _)) _
  · apply IntermediateField.prod_mem
    intro a ha
    obtain ⟨ha,hl⟩ := Finset.mem_Ico.mp ha
    have hp : 0 < a := ha
    have hn : 0 < N := by omega
    apply radical_mem (Real.Gamma_pos_of_pos (by positivity)).le
    apply subset_adjoin
    exact Set.mem_insert_of_mem _ ⟨a,ha,hl,by simp [gamma,G]⟩

theorem acl_up {F J : IntermediateField k ℂ}
    (h : F ≤ (algebraicClosure J ℂ).restrictScalars k) {x : ℂ} (hx : IsAlgebraic F x) :
    IsAlgebraic J x := by
  let : Algebra F (algebraicClosure J ℂ) := (inclusion h).toRingHom.toAlgebra
  let : IsScalarTower F (algebraicClosure J ℂ) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (hx.tower_top (algebraicClosure J ℂ)).restrictScalars J

theorem compares.alg {c : Char N} {y : ℂ} {w : U N → ℚ} (C : compares c y w) :
    IsAlgebraic (genField k c) y := by
  obtain ⟨n,hn,v,_,b,_,he⟩ := C
  apply IsAlgebraic.of_pow hn
  rw [he]
  exact algebraic_of_mem ((genField k c).mul_mem ((genField k c).algebraMap_mem _)
    (subset_adjoin _ _ ⟨v,rfl⟩))

structure Comparison (c : Char N) : Prop where
  reps : ∀ v : D N, ∃ b m, A N b m = value c v ∧
    ∀ h, profile b m h = (v.val h : ℚ)
  compare : ∀ b m, compares c (A N b m) (profile b m)

variable {c : Char N} (C : Comparison c)

theorem pi_expr (N : ℕ) : A N 1 (fun _ ↦ 0) = Real.pi := by simp [A]

theorem gamma_expr {a : ℕ} (ha : 0 < a) (hl : a < N) :
    A N 0 (fun i ↦ if i = a then 1 else 0) = gamma N a := by
  rw [A,Finset.prod_eq_single_of_mem a (Finset.mem_Ico.mpr ⟨ha,hl⟩)]
  · simp [gamma,G]
  · intro i _ h
    simp [h]

include C
theorem same_acl (x : ℂ) : IsAlgebraic (K N) x ↔ IsAlgebraic (genField k c) x := by
  constructor
  · apply acl_up
    apply adjoin_le_iff.mpr
    rintro y (rfl | ⟨a,ha,hl,rfl⟩)
    · apply mem_algebraicClosure_iff.mpr
      rw [← pi_expr N]
      exact (C.compare _ _).alg
    · apply mem_algebraicClosure_iff.mpr
      rw [← gamma_expr ha hl]
      exact (C.compare _ _).alg
  · apply acl_up
    apply adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    obtain ⟨b,m,he,_⟩ := C.reps v
    rw [← he]
    exact mem_algebraicClosure_iff.mpr (A_alg _ _ _)

end GammaPeriods.Weights
