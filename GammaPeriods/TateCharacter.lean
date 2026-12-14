import GammaPeriods.Semilinear

noncomputable section
namespace GammaPeriods.Transport
variable {Γ L : Type} [Group Γ] [Field L]

namespace Twists
variable (T : Twists Γ L)

/-- Different twists remain separated after restriction to any finite-index
subgroup. The product over cosets transforms by the degree times the index. -/
theorem finite_separate (H : Subgroup Γ) [H.FiniteIndex]
    (n m : ℕ) (hne : n ≠ m) (a : L)
    (ha : ∀ g : H, T.σ g.val a * (T.χ g.val : L)^n = a * (T.χ g.val : L)^m) : a = 0 := by
  classical
  by_contra az
  let f (g : Γ) := (T.χ g : L)^n * T.σ g a / (T.χ g : L)^m
  have step (g h : Γ) :
      f (g*h) = (T.χ g : L)^n * T.σ g (f h) / (T.χ g : L)^m := by
    simp only [f,map_mul,map_div₀,map_pow,T.fixed,Units.val_mul,mul_pow]
    change _ * T.σ g (T.σ h a) / _ = _
    field_simp
  have same (g h : Γ) (e : (g : Γ ⧸ H) = h) : f g = f h := by
    have hh := ha ⟨g⁻¹*h,QuotientGroup.eq.mp e⟩
    have he : f (g⁻¹*h) = a :=
      (div_eq_iff (pow_ne_zero _ (T.χ _).ne_zero)).mpr ((mul_comm _ _).trans hh)
    simpa only [mul_inv_cancel_left,he] using (step g (g⁻¹*h)).symm
  let := Fintype.ofFinite (Γ ⧸ H)
  let b (i : Γ ⧸ H) := f i.out
  let d := Fintype.card (Γ ⧸ H)
  have hd : 0 < d := Fintype.card_pos
  have nz : ∏ i, b i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (T.χ _).ne_zero)
      ((map_ne_zero _).mpr az)) (pow_ne_zero _ (T.χ _).ne_zero)
  apply nz
  apply T.separate (n*d) (m*d) (fun e ↦ hne (Nat.eq_of_mul_eq_mul_right hd e))
  intro g
  have e := Equiv.prod_comp (MulAction.toPerm g : Equiv.Perm (Γ ⧸ H)) b
  have eq (i : Γ ⧸ H) : b (MulAction.toPerm g i) =
      (T.χ g : L)^n * T.σ g (b i) / (T.χ g : L)^m := by
    refine Eq.trans (same _ (g * i.out) ?_) (step _ _)
    have r (x : Γ ⧸ H) : (x.out : Γ ⧸ H) = x := Quotient.out_eq x
    rw [r]
    change g • i = g • (i.out : Γ ⧸ H)
    rw [r]
  simp only [eq,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,← map_prod] at e
  rw [pow_mul,pow_mul,mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ (T.χ g).ne_zero))).mp e

end Twists

def Twists.restrict (T : Twists Γ L) (H : Subgroup Γ) [H.FiniteIndex] : Twists H L where
  σ := T.σ.comp H.subtype
  χ := T.χ.comp H.subtype
  fixed g h := T.fixed g h
  separate := T.finite_separate H

namespace Two
abbrev C := ℂ_[2]
abbrev Q := ℚ_[2]
abbrev Z := ℤ_[2]
abbrev Aut := C ≃ₐ[Q] C

def action : Aut →* (C ≃+* C) where
  toFun g := g.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

def embed : Z →+* C := (algebraMap Q C).comp (algebraMap Z Q)

/-- The character of the cohomological Tate line ℚ₂(-1). -/
def character : Aut →* Cˣ :=
  ((invMonoidHom (α := Cˣ)).comp (Units.map embed.toMonoidHom)).comp
    ((cyclotomicCharacter C 2).comp action)

theorem fixed (g h : Aut) : action g (character h : C) = character h := by
  change g (↑((Units.map embed.toMonoidHom
    (cyclotomicCharacter C 2 (action h)))⁻¹) : C) = _
  rw [Units.val_inv_eq_inv_val,map_inv₀]
  change (g (algebraMap Q C _))⁻¹ = _
  rw [g.commutes]
  simp [character,embed]

theorem cyclotomic_spec {n : ℕ} (g : Aut) {t : C} (ht : t ^ 2 ^ n = 1) :
    g t = t ^ ((PadicInt.toZModPow n) (↑(cyclotomicCharacter C 2 (action g)) : Z)).val :=
  cyclotomicCharacter.spec 2 (action g) t ht

end Two

end GammaPeriods.Transport
