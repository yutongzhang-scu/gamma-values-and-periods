import GammaPeriods.Dimension

noncomputable section
namespace GammaPeriods.Frobenius
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

def geometric (a : ℂ) : Multiplicative ℕ →* ℂ where
  toFun n := a ^ n.toAdd
  map_one' := pow_zero _
  map_mul' _ _ := pow_add _ _ _

theorem interpolate (b : ℂ → ℂ) :
    ∃ L : (Multiplicative ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ z : ℂ, L (geometric z) = b z := by
  have hi : Function.Injective geometric := by
    intro x y h
    have he : x ^ (1:ℕ) = y ^ (1:ℕ) := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simpa using he
  have h : LinearIndependent ℂ (fun a ↦ ⇑(geometric a)) :=
    (linearIndependent_monoidHom _ ℂ).comp _ hi
  obtain ⟨L,hL⟩ := ((Finsupp.linearCombination ℂ b).comp h.repr).exists_extend
  refine ⟨L,fun z ↦ ?_⟩
  let u : Submodule.span ℂ (Set.range (fun a ↦ ⇑(geometric a))) :=
    ⟨_,Submodule.subset_span ⟨z,rfl⟩⟩
  have hu := LinearMap.congr_fun hL u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h.repr_eq_single z u rfl,
    Finsupp.linearCombination_single,one_smul] at hu
  exact hu

omit [DecidableEq J] in
theorem cyclic (a : J → ℂ) (w : J → ℕ) (q : ℝ) (hq : 1 < q)
    (ha : ∀ i, ‖a i‖ = q ^ w i) (p : MvPolynomial J ℂ)
    (h : ∀ n : ℕ, aeval (fun i ↦ a i ^ n) p = 0) (t : ℂ) :
    aeval (fun i ↦ t ^ w i) p = 0 := by
  classical
  let b : ℂ → ℂ := fun z ↦ t ^ Function.invFun (fun n : ℕ ↦ q^n) ‖z‖
  obtain ⟨L,hL⟩ := interpolate b
  have mono (d : J →₀ ℕ) (c : ℂ) :
      L (fun n ↦ aeval (fun i ↦ a i ^ n.toAdd) (monomial d c)) =
        aeval (fun i ↦ t ^ w i) (monomial d c) := by
    let z := ∏ i, a i ^ d i
    have e : (fun n : Multiplicative ℕ ↦ aeval (fun i ↦ a i ^ n.toAdd) (monomial d c)) =
        c • ⇑(geometric z) := by
      funext n
      rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),Pi.smul_apply,smul_eq_mul]
      change c * _ = c * (∏ i, a i ^ d i) ^ n.toAdd
      rw [← Finset.prod_pow]
      simp only [← pow_mul,mul_comm n.toAdd]
    have hz : ‖z‖ = q ^ (∑ i, w i * d i) := by
      simp only [z,norm_prod,norm_pow,ha,← pow_mul,Finset.prod_pow_eq_pow_sum]
    rw [e,map_smul,hL,aeval_monomial,Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
    simp only [b,hz,Function.leftInverse_invFun (pow_right_strictMono₀ hq).injective _,
      ← pow_mul,Finset.prod_pow_eq_pow_sum,smul_eq_mul]
    rfl
  have e : L (fun n ↦ aeval (fun i ↦ a i ^ n.toAdd) p) = aeval (fun i ↦ t ^ w i) p := by
    clear h
    induction p using MvPolynomial.induction_on' with
    | monomial d c => exact mono d c
    | add x y hx hy =>
      simp only [map_add,← Pi.add_def,hx,hy]
  rw [← e]
  simp only [h]
  exact map_zero L

end GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods.Frobenius
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Relative closedness inside GL, expressed in affine coordinates. -/
def Closed (G : Submonoid (Matrix J J ℂ)) : Prop :=
  ∀ M : Matrix J J ℂ, IsUnit M →
  (∀ p : MvPolynomial (J × J) ℂ, (∀ g ∈ G, aeval (entries g) p = 0) →
    aeval (entries M) p = 0) → M ∈ G

def conjugate (B : (Matrix J J ℂ)ˣ) (v : J → ℂ) :=
  B.val * diagonal v * (↑B⁻¹ : Matrix J J ℂ)

theorem conj_entry (B : (Matrix J J ℂ)ˣ) (v : J → ℂ) (i j : J) :
    conjugate B v i j = ∑ a, B.val i a * v a * (↑B⁻¹ : Matrix J J ℂ) a j := by
  rw [conjugate,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem conj_pow (B : (Matrix J J ℂ)ˣ) (v : J → ℂ) (n : ℕ) :
    conjugate B v ^ n = conjugate B (fun i ↦ v i ^ n) := by
  unfold conjugate
  induction n with
  | zero => simp [diagonal_one]
  | succ n ih =>
    rw [pow_succ,ih,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (↑B⁻¹ : Matrix J J ℂ),
      ← Matrix.mul_assoc (↑B⁻¹ : Matrix J J ℂ),Units.inv_mul,one_mul,← Matrix.mul_assoc (diagonal _),Matrix.diagonal_mul_diagonal,
      Matrix.mul_assoc]
    simp only [pow_succ]

theorem conj_unit (B : (Matrix J J ℂ)ˣ) (v : J → ℂ) (h : ∀ i, v i ≠ 0) :
    IsUnit (conjugate B v) := by
  apply IsUnit.mul _ (Units.isUnit B⁻¹)
  apply IsUnit.mul B.isUnit
  exact ⟨⟨diagonal v,diagonal (fun i ↦ (v i)⁻¹),by simp [diagonal_mul_diagonal,h],
    by simp [diagonal_mul_diagonal,h]⟩,rfl⟩

def substitution (B : (Matrix J J ℂ)ˣ) (i : J × J) : MvPolynomial J ℂ :=
  ∑ a, C (B.val i.1 a) * X a * C ((↑B⁻¹ : Matrix J J ℂ) a i.2)

theorem subst_eval (B : (Matrix J J ℂ)ˣ) (v : J → ℂ) (p : MvPolynomial (J × J) ℂ) :
    aeval v (bind₁ (substitution B) p) = aeval (entries (conjugate B v)) p := by
  rw [aeval_bind₁]
  congr 2
  funext i
  simp [substitution,entries,conj_entry]

end GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods.Frobenius
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Diagonalization of a semisimple Frobenius with known weights.
The real base is the square root of the residue cardinality. -/
structure Data (G : Submonoid (Matrix J J ℂ)) where
  closed : Closed G
  B : (Matrix J J ℂ)ˣ
  a : J → ℂ
  member : conjugate B a ∈ G
  w : J → ℕ
  q : ℝ
  large : 1 < q
  weight : ∀ i, ‖a i‖ = q ^ w i
  fixed : ∀ g ∈ G, ∀ i, w i = 0 → ∀ j, (g * B.val) j i = B.val j i

namespace Data
variable {G : Submonoid (Matrix J J ℂ)} (F : Data G)

def lam (t : ℂ) := conjugate F.B (fun i ↦ t ^ F.w i)

theorem target (t : ℂ) (ht : t ≠ 0) : F.lam t ∈ G := by
  apply F.closed _ (conj_unit _ _ (fun _ ↦ pow_ne_zero _ ht))
  intro p hp
  rw [← subst_eval]
  apply cyclic F.a F.w F.q F.large F.weight
  intro n
  rw [subst_eval,← conj_pow]
  exact hp _ (G.pow_mem F.member _)

theorem one : F.lam 1 = 1 := by
  simp [lam,conjugate,diagonal_one]

theorem stop (g : G) : g.val * F.lam 0 = F.lam 0 := by
  unfold lam conjugate
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal,Matrix.mul_diagonal]
  by_cases h : F.w j = 0
  · rw [F.fixed g.val g.property j h i]
  · rw [zero_pow h,mul_zero,mul_zero]

def path (M : Matrix J J ℂ) (g : G) (i : J × J) : Polynomial ℂ :=
  ∑ j, Polynomial.C ((g.val * F.B.val) i.1 j) * Polynomial.X ^ F.w j *
    Polynomial.C (((↑F.B⁻¹ : Matrix J J ℂ) * M) j i.2)

theorem eval (M : Matrix J J ℂ) (g : G) (i : J × J) (t : ℂ) :
    (F.path M g i).eval t = entries (g.val * F.lam t * M) i := by
  unfold lam conjugate entries
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (↑F.B⁻¹ : Matrix J J ℂ) M,
    Matrix.mul_apply]
  simp [path,Matrix.mul_diagonal,Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Data
end GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods.Frobenius
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

namespace Data
variable {G : Submonoid (Matrix J J ℂ)} (F : Data G)

def contract (M : Matrix J J ℂ) {H : Type} [Monoid H] (u : H →* G)
    (hu : Function.Surjective u) :
    Contraction (fun i g ↦ entries ((u g).val * M) i) where
  origin := entries (F.lam 0 * M)
  path g := F.path M (u g)
  start g i := by rw [F.eval,F.one,mul_one]
  stop g i := by rw [F.eval,F.stop]
  orbit := by
    intro g t ht
    obtain ⟨z,hz⟩ := hu (u g * ⟨F.lam t,F.target t ht⟩)
    exact ⟨z,fun i ↦ by rw [F.eval,hz]; rfl⟩

end Data
end GammaPeriods.Frobenius
