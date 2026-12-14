import GammaPeriods.GammaDegree

noncomputable section
namespace GammaPeriods
open IntermediateField Descent
variable {P : Subalgebra k ℂ} {N M : ℕ}

structure GammaTowerInput (P : Subalgebra k ℂ) : Prop where
  beta : ∀ N : ℕ, 2 ≤ N → BetaPeriods P N
  orbit : ∀ N : ℕ, 2 ≤ N → FermatOrbit P N

abbrev Level := {n : ℕ // 2 ≤ n}
instance : Nonempty Level := ⟨⟨2,le_rfl⟩⟩

namespace Tower
variable (P)
abbrev x (n : Level) := gamma n 1
abbrev L (n : Level) := (Fr P)⟮x n⟯
def E := ⨆ n : Level, L P n
variable {P} (H : GammaTowerInput P)

theorem nz (n : Level) : x n ≠ 0 :=
  gamma_ne (lt_of_lt_of_le (by decide) n.property) Nat.one_pos

theorem base {F : IntermediateField k ℂ} (A : IntermediateField F ℂ)
    {y : ℂ} (h : y ∈ F) : y ∈ A := A.algebraMap_mem ⟨y,h⟩

include H
theorem power (n : Level) : x n ^ (n : ℕ) ∈ Fr P :=
  subset_Fr ((H.beta n n.property).gamma_pow_mem n.property)

theorem degree (n : Level) : Module.finrank (Fr P) (L P n) = (n : ℕ) :=
  gamma_degree (H.beta n n.property) (H.orbit n n.property) Nat.one_pos
    n.property (Nat.coprime_one_left _)

theorem mem_level (n : Level) {a : ℕ} (ha : 0 < a) (ha' : a < n.val) :
    gamma n a ∈ L P n := by
  rw [gamma_eq_pow_div (by omega) ha]
  exact (L P n).div_mem (pow_mem (mem_adjoin_simple_self _ _) _)
    (base _ (subset_Fr ((H.beta n n.property).prod_mem ha')))

theorem ratio (n m : Level) (h : n.val ∣ m.val) :
    x n / x m ^ (m.val / n.val) ∈ Fr P := by
  have hn := n.property
  have hm := m.property
  have hp := Nat.div_pos (Nat.le_of_dvd (by omega) h) (by omega)
  have hl := Nat.div_lt_self (by omega : 0 < m.val) (show 1 < n.val from hn)
  have eq : gamma m (m.val / n.val) = x n := by
    change G ((↑(m.val / n.val) : ℚ) / (m.val : ℚ)) = G (1 / (n.val : ℚ))
    congr 1
    field_simp
    exact_mod_cast Nat.div_mul_cancel h
  exact eq ▸ (H.beta m m.property).gamma_ratio hp hl

theorem mono (n m : Level) (h : n.val ∣ m.val) : L P n ≤ L P m := by
  apply adjoin_simple_le_iff.mpr
  have e := (L P m).mul_mem (base _ (ratio H n m h))
    ((L P m).pow_mem (mem_adjoin_simple_self _ _) (m.val / n.val))
  have he : (x n / x m ^ (m.val / n.val)) * x m ^ (m.val / n.val) = x n :=
    div_mul_cancel₀ _ (pow_ne_zero _ (nz m))
  rw [← he]
  exact e

omit H in
theorem common (n m : Level) : ∃ r : Level, n.val ∣ r.val ∧ m.val ∣ r.val :=
  ⟨⟨n.val*m.val,n.property.trans (Nat.le_mul_of_pos_right _ (by have := m.property; omega))⟩,
    dvd_mul_right _ _, dvd_mul_left _ _⟩

theorem dir : Directed (· ≤ ·) (L P) := by
  intro n m
  obtain ⟨r,a,b⟩ := common n m
  exact ⟨r,mono H n r a,mono H m r b⟩

end Tower
end GammaPeriods
