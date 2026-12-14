import GammaPeriods.Spanning
import GammaPeriods.Lines
import GammaPeriods.Pure
import GammaPeriods.Corollary

noncomputable section
namespace GammaPeriods
open Descent IntermediateField Tower

/-- The conclusions of Theorem 1.1 for an embedded k-algebra of periods. -/
structure First (P : Subalgebra k ℂ) : Prop where
  ring_eq : ∀ x : ℂ, x ∈ P ∧ IsAlgebraic k⟮(↑Real.pi : ℂ)⟯ x ↔ x ∈ Algebra.adjoin k {(↑Real.pi : ℂ)}
  field_eq : ∀ x : ℂ, x ∈ Fr P ∧ IsAlgebraic k⟮(↑Real.pi : ℂ)⟯ x ↔ x ∈ k⟮(↑Real.pi : ℂ)⟯
  inv : (↑Real.pi : ℂ)⁻¹ ∉ P
  sqrt : (↑(Real.sqrt Real.pi) : ℂ) ∉ Fr P
  degree : ∀ {N a : ℕ}, 0 < a → a < N → a.Coprime N →
    Module.finrank (Fr P) (Fr P)⟮gamma N a⟯ = N
  galois : IsGalois (Fr P) (allGamma P)
  group : Nonempty (Gal(allGamma P / Fr P) ≃* limit P)

theorem first {P : Subalgebra k ℂ} (H : GammaTowerInput P) (T : TateOrbit P) : First P where
  ring_eq := pi_ring_intersection T (H.beta 2 le_rfl).pi_mem
  field_eq := pi_field_intersection T (H.beta 2 le_rfl).pi_mem
  inv := inv_pi_not_period T
  sqrt := sqrt_pi_not_quotient T
  degree := fun {N a} ha hl ↦ gamma_degree (H.beta N (by omega)) (H.orbit N (by omega)) ha hl
  galois := allGamma_galois H
  group := ⟨allGammaEquiv H⟩

namespace Weights
variable {N : ℕ} [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}

/-- The complete list of conclusions in Theorem 1.2. -/
structure Main (P : Subalgebra k ℂ) (c : Char N) : Prop where
  reps : realizes c
  field_eq : ∀ x : ℂ, x ∈ Fr P ∧ IsAlgebraic (K N) x ↔ x ∈ genField k c
  ring_eq : ∀ x : ℂ, x ∈ P ∧ IsAlgebraic (K N) x ↔ x ∈ (coneEval k c (positive N)).range
  pure : genField k c = adjoin k (Set.range (generators c))
  indep : AlgebraicIndependent k (generators c)
  degree : Algebra.trdeg k (genField k c) = ↑(1 + N.totient / 2 : ℕ)
  direct : Function.Injective (coneEval k c (positive N))
  equiv : Nonempty (AddMonoidAlgebra k (Dplus N) ≃ₐ[k] (coneEval k c (positive N)).range)
  field_iff : ∀ b m, A N b m ∈ Fr P ↔ integral (profile (N := N) b m)
  ring_iff : ∀ b m, A N b m ∈ P ↔ effective (profile (N := N) b m)
  congr : ∀ (b : ℤ) (m : ℕ → ℤ), A N b (fun a ↦ m a) ∈ Fr P ↔ (N : ℤ) ∣ S N m

theorem choice : ∃ c : Char N, realizes c := by
  let : NeZero N := ⟨by have := Fact.out (p := 2 < N); omega⟩
  exact multiplicative_choice all_spanned

theorem main_of_reps (L : Lines N) (M : L.CMTypes P) (r : realizes c)
    (O : EffectiveOrbit P c (positive N)) : Main P c := by
  have hn := Fact.out (p := 2 < N)
  let : NeZero N := ⟨by omega⟩
  have C := L.comparison hn.le r
  have R := L.types hn.le M r
  exact {
    reps := r
    field_eq := fun x ↦ by rw [same_acl C]; exact field_part R O x
    ring_eq := fun x ↦ by rw [same_acl C]; exact ring_part R O x
    pure := generated _
    indep := independent O
    degree := transcendence_degree O
    direct := coneEval_inj (orbit_independent O retract retract_id)
    equiv := ⟨ringEquiv O⟩
    field_iff := fun b m ↦ field_test R O (C.compare b m)
    ring_iff := fun b m ↦ ring_test R O (C.compare b m)
    congr := fun b m ↦ (field_test R O (C.compare b (fun i ↦ m i))).trans
      (integral_iff (by omega) b m) }

theorem main (L : Lines N) (M : L.CMTypes P)
    (O : ∀ c : Char N, realizes c → EffectiveOrbit P c (positive N)) :
    ∃ c : Char N, Main P c := by
  obtain ⟨c,r⟩ := choice (N := N)
  exact ⟨c,main_of_reps L M r (O c r)⟩

theorem trdeg_K (L : Lines N) (r : realizes c)
    (O : EffectiveOrbit P c (positive N)) :
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  have hn := Fact.out (p := 2 < N)
  let : NeZero N := ⟨by omega⟩
  have C := L.comparison hn.le r
  have eq : (algebraicClosure (K N) ℂ).restrictScalars k =
      (algebraicClosure (genField k c) ℂ).restrictScalars k := by
    ext x
    exact mem_algebraicClosure_iff.trans ((same_acl C x).trans mem_algebraicClosure_iff.symm)
  rw [← transcendence_degree O,← trdeg_acl (L := ℂ) k (E := K N),
    ← trdeg_acl (L := ℂ) k (E := genField k c)]
  exact congrArg (fun E : IntermediateField k ℂ ↦ Algebra.trdeg k E) eq

end Weights
end GammaPeriods
