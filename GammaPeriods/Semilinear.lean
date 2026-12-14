import GammaPeriods.HodgeTate

noncomputable section
namespace GammaPeriods.Transport
open Matrix MvPolynomial
variable {Γ L : Type} [Monoid Γ] [Field L]

/-- The scalar input needed to separate distinct Tate twists. -/
structure Twists (Γ L : Type) [Monoid Γ] [Field L] where
  σ : Γ →* (L ≃+* L)
  χ : Γ →* Lˣ
  fixed : ∀ g h, σ g (χ h : L) = χ h
  separate : ∀ (n m : ℕ), n ≠ m → ∀ a : L,
    (∀ g, σ g a * (χ g : L)^n = a * (χ g : L)^m) → a = 0

namespace Twists
variable (T : Twists Γ L)
def twist (n : ℕ) (b : L) (g : Γ) : L := (T.χ g : L)^n * T.σ g b

theorem compose (n : ℕ) (b : L) (g h : Γ) :
    T.twist n b (g*h) = (T.χ g : L)^n * T.σ g (T.twist n b h) := by
  simp only [twist,map_mul,Units.val_mul,mul_pow,map_pow,T.fixed]
  rw [mul_assoc]
  rfl

def coeff (n : ℕ) (a : L) (g : Γ) : L := (T.σ g).symm (a * (T.χ g : L)^n)

theorem coeff_sep {n m : ℕ} {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (hd : n ≠ m) :
    ∃ g, T.coeff n a g / a ≠ T.coeff m b g / b := by
  by_contra! h
  apply div_ne_zero ha hb
  apply T.separate m n hd.symm
  intro g
  have e := congrArg (T.σ g) ((div_eq_div_iff ha hb).mp (h g))
  simp only [coeff,map_mul,RingEquiv.apply_symm_apply] at e
  rw [map_div₀,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff
    ((map_ne_zero _).mpr hb) hb]
  linear_combination -e

@[simp] theorem twist_one (n : ℕ) (b : L) : T.twist n b 1 = b := by
  simp [twist]

theorem translate {ι : Type} (d : ι → ℕ) (b : ι → L) (s : Finset ι) (a : ι → L)
    (h : ∀ g, ∑ i ∈ s, a i * T.twist (d i) (b i) g = 0) (g u : Γ) :
    ∑ i ∈ s, T.coeff (d i) (a i) g * T.twist (d i) (b i) u = 0 := by
  have e := congrArg (T.σ g).symm (h (g*u))
  simp only [map_sum,T.compose,← mul_assoc,map_zero] at e
  convert e using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,RingEquiv.symm_apply_apply]
  rfl

/-- A linear relation on the semilinear orbit specializes to every grading scalar. -/
theorem specialize {ι : Type} (d : ι → ℕ) (b : ι → L) (s : Finset ι) (a : ι → L)
    (h : ∀ g, ∑ i ∈ s, a i * T.twist (d i) (b i) g = 0) (t : L) :
    ∑ i ∈ s, a i * (t ^ d i * b i) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases same : ∀ i ∈ s, a i ≠ 0 → ∀ j ∈ s, a j ≠ 0 → d i = d j
    · by_cases exists_ne : ∃ i ∈ s, a i ≠ 0
      · obtain ⟨i,hi,hai⟩ := exists_ne
        have h1 := h 1
        simp only [twist_one] at h1
        rw [← mul_zero (t ^ d i),← h1,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hj' : a j = 0
        · simp [hj']
        rw [same i hi hai j hj hj',mul_left_comm]
      push Not at exists_ne
      exact Finset.sum_eq_zero fun i hi ↦ by rw [exists_ne i hi,zero_mul]
    push Not at same
    obtain ⟨i,hi,hai,j,hj,haj,hd⟩ := same
    obtain ⟨g,hg⟩ := T.coeff_sep hai haj hd
    let c (l : ι) := T.coeff (d l) (a l) g
    have hc := T.translate d b s a h g
    have elim (k : ι) (hk : k ∈ s) (hak : a k ≠ 0) :
        ∑ l ∈ s, c l * (t ^ d l * b l) =
          c k / a k * ∑ l ∈ s, a l * (t ^ d l * b l) := by
      let r := c k / a k
      have er : c k - r * a k = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hak).symm
      have ee := ih (s.erase k) (Finset.erase_ssubset hk) (fun l ↦ c l - r * a l) (by
        intro u
        rw [Finset.sum_erase_eq_sub hk,er,zero_mul,sub_zero]
        simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,h,
          mul_zero,sub_zero]
        exact hc u)
      rw [Finset.sum_erase_eq_sub hk,er,zero_mul,sub_zero] at ee
      simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at ee
      exact sub_eq_zero.mp ee
    exact (mul_eq_mul_right_iff.mp ((elim i hi hai).symm.trans (elim j hj haj))).resolve_left hg

/-- Common finite expansion on the orbit and on the split torus. -/
def Expansion (f : Γ → L) (u : L → L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (a b : ι → L),
    (∀ g, f g = ∑ i, a i * T.twist (d i) (b i) g) ∧
    (∀ t, u t = ∑ i, a i * (t ^ d i * b i))

namespace Expansion
variable {T : Twists Γ L} {f f' : Γ → L} {u u' : L → L}
theorem const (a : L) : T.Expansion (fun _ ↦ a) (fun _ ↦ a) := by
  refine ⟨Unit,inferInstance,fun _ ↦ 0,fun _ ↦ a,fun _ ↦ 1,?_⟩
  simp [twist]

theorem add (h : T.Expansion f u) (h' : T.Expansion f' u') :
    T.Expansion (fun g ↦ f g + f' g) (fun t ↦ u t + u' t) := by
  obtain ⟨I,_,d,a,b,hf,hu⟩ := h
  obtain ⟨J,_,e,c,z,hf',hu'⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim d e,Sum.elim a c,Sum.elim b z,?_⟩
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hf,hu,hf',hu',and_self,forall_const]

theorem mul (h : T.Expansion f u) (h' : T.Expansion f' u') :
    T.Expansion (fun g ↦ f g * f' g) (fun t ↦ u t * u' t) := by
  obtain ⟨I,_,d,a,b,hf,hu⟩ := h
  obtain ⟨J,_,e,c,z,hf',hu'⟩ := h'
  refine ⟨I × J,inferInstance,fun i ↦ d i.1 + e i.2,
    fun i ↦ a i.1 * c i.2,fun i ↦ b i.1 * z i.2,?_⟩
  constructor <;> intro t <;>
    simp only [hf,hu,hf',hu',Fintype.sum_prod_type,Finset.sum_mul_sum,twist,map_mul,pow_add] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem vanish (h : T.Expansion f u) (hf : ∀ g, f g = 0) (t : L) : u t = 0 := by
  obtain ⟨I,_,d,a,b,he,hu⟩ := h
  rw [hu]
  exact T.specialize d b _ a (fun g ↦ (he g).symm.trans (hf g)) t
end Expansion

variable {J : Type} [Fintype J] [DecidableEq J] (D : Split J L) (ρ : Γ → Matrix J J L)

/-- Matrix form of a basis of vectors of given Tate twists. -/
def Diagonalizes : Prop :=
  ∀ g, ρ g * D.B.val.map (T.σ g) =
    D.B.val * diagonal (fun i ↦ (T.χ g : L) ^ D.degree i)

theorem factor (h : T.Diagonalizes D ρ) (g : Γ) :
    ρ g = D.B.val * diagonal (fun i ↦ (T.χ g : L) ^ D.degree i) *
      (↑D.B⁻¹ : Matrix J J L).map (T.σ g) := by
  rw [← h g,mul_assoc,← Matrix.map_mul,Units.mul_inv,Matrix.map_one _ (map_zero _) (map_one _),
    mul_one]

theorem coordinate (h : T.Diagonalizes D ρ) (i j : J) :
    T.Expansion (fun g ↦ ρ g i j) (fun t ↦ D.act t i j) := by
  refine ⟨J,inferInstance,D.degree,fun l ↦ D.B.val i l,
    fun l ↦ (↑D.B⁻¹ : Matrix J J L) l j,?_⟩
  constructor
  · intro g
    dsimp only
    rw [T.factor D ρ h g,Matrix.mul_apply]
    simp only [mul_diagonal,map_apply,twist,mul_assoc]
  · intro t
    dsimp only
    rw [Split.act,Matrix.mul_apply]
    simp only [mul_diagonal,mul_assoc]

theorem polynomial (h : T.Diagonalizes D ρ) (p : MvPolynomial (J × J) L) :
    T.Expansion (fun g ↦ aeval (fun i ↦ ρ g i.1 i.2) p)
      (fun t ↦ aeval (fun i ↦ D.act t i.1 i.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (Expansion.const (T := T) a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,aeval_X] using hp.mul (T.coordinate D ρ h i.1 i.2)

/-- Direct closure argument. No stability assumption on tensor subspaces is needed. -/
theorem target (h : T.Diagonalizes D ρ) (e : L ≃+* ℂ)
    {G : Submonoid (Matrix J J ℂ)} (hg : Frobenius.Closed G)
    (hm : ∀ g, (ρ g).map e ∈ G) (t : ℂˣ) : (D.complex e).act t ∈ G := by
  apply hg _ (Frobenius.conj_unit _ _ (fun _ ↦ pow_ne_zero _ t.ne_zero))
  intro p hp
  have a := (T.polynomial D ρ h (MvPolynomial.map e.symm.toRingHom p)).vanish
    (fun g ↦ by rw [pull,hp _ (hm g),map_zero]) (e.symm t)
  rwa [pull,D.transport,map_eq_zero_iff _ e.symm.injective] at a

end Twists
end GammaPeriods.Transport
