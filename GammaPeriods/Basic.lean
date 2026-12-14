import Mathlib

noncomputable section
open Real
namespace GammaPeriods

/-- The field of algebraic numbers, with its given embedding in ℂ. -/
abbrev k := ↥(algebraicClosure ℚ ℂ)

/-- Real positive branch of the Gamma value, embedded in ℂ. -/
def G (q : ℚ) : ℂ := ↑(Real.Gamma q)

theorem G_eq (q : ℚ) : G q = Complex.Gamma q := by
  rw [G, ← Complex.Gamma_ofReal]
  norm_cast

theorem G_ne {q : ℚ} (h : 0 < q) : G q ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by exact_mod_cast h)).ne'

theorem sin_mem (q : ℚ) : Complex.sin (↑Real.pi * (q : ℂ)) ∈ algebraicClosure ℚ ℂ := by
  rw [mul_comm, mem_algebraicClosure_iff]
  exact (Complex.isAlgebraic_sin_rat_mul_pi q).extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)

theorem reflection (q : ℚ) :
    G q * G (1-q) = ↑Real.pi / Complex.sin (↑Real.pi * (q : ℂ)) := by
  rw [G_eq, G_eq]
  push_cast
  exact Complex.Gamma_mul_Gamma_one_sub _

theorem complementary_mem (K : IntermediateField k ℂ) (hπ : ↑Real.pi ∈ K)
    {q : ℚ} (hq : 0 < q) (h : G q ∈ K) : G (1-q) ∈ K := by
  have hs : Complex.sin (↑Real.pi * (q : ℂ)) ∈ K :=
    K.algebraMap_mem ⟨_, sin_mem q⟩
  rw [← mul_div_cancel_left₀ (G (1-q)) (G_ne hq), reflection]
  exact K.div_mem (K.div_mem hπ hs) h

/-- All Gamma arguments with reduced denominator exactly N in (0,1). -/
def reducedGenerators (N : ℕ) : Set ℂ :=
  insert (↑Real.pi) {z | ∃ a : ℕ, 0 < a ∧ a < N ∧ Nat.Coprime a N ∧ z = G (a / (N : ℚ))}

def reducedField (N : ℕ) : IntermediateField k ℂ :=
  IntermediateField.adjoin k (reducedGenerators N)

end GammaPeriods
