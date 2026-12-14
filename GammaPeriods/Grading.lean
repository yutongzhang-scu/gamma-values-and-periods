import GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods
open Matrix MvPolynomial Frobenius
variable {J : Type} [Fintype J] [DecidableEq J]

/-- An effective grading, in a basis whose columns are homogeneous.
The original basis need not respect the grading. -/
structure Grading (J : Type) [Fintype J] [DecidableEq J] where
  B : (Matrix J J ℂ)ˣ
  degree : J → ℕ

namespace Grading
variable (D : Grading J)

def act : ℂˣ →* Matrix J J ℂ where
  toFun t := conjugate D.B (fun i ↦ (t : ℂ) ^ D.degree i)
  map_one' := by simp [conjugate,diagonal_one]
  map_mul' t s := by
    unfold conjugate
    rw [Matrix.mul_assoc (D.B.val * _) _ (D.B.val * _ * _),
      ← Matrix.mul_assoc (↑D.B⁻¹ : Matrix J J ℂ),← Matrix.mul_assoc (↑D.B⁻¹ : Matrix J J ℂ),
      Units.inv_mul,one_mul,← Matrix.mul_assoc,Matrix.mul_assoc D.B.val (diagonal _) (diagonal _),
      diagonal_mul_diagonal]
    simp [mul_pow]

theorem polynomial (i j : J) :
    ∃ p : Polynomial ℂ, ∀ t : ℂˣ, p.eval (t : ℂ) = D.act t i j := by
  refine ⟨∑ a, Polynomial.C (D.B.val i a) * Polynomial.X ^ D.degree a *
    Polynomial.C ((↑D.B⁻¹ : Matrix J J ℂ) a j),fun t ↦ ?_⟩
  simp [act,Polynomial.eval_finsetSum,conj_entry]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The component of multiplicative degree d. -/
def homogeneous (v : J → ℂ) (d : ℤ) : Prop :=
  ∀ i, (D.degree i : ℤ) ≠ d → ((↑D.B⁻¹ : Matrix J J ℂ) *ᵥ v) i = 0

theorem scale {v : J → ℂ} {d : ℤ} (h : D.homogeneous v d) (t : ℂˣ) :
    D.act t *ᵥ v = (t : ℂ) ^ d • v := by
  change conjugate _ _ *ᵥ v = _
  apply_fun (fun x ↦ (↑D.B⁻¹ : Matrix J J ℂ) *ᵥ x)
  · dsimp only
    rw [conjugate,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,one_mul,
      ← mulVec_mulVec, mulVec_smul]
    funext i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases he : (D.degree i : ℤ) = d
    · rw [← he,zpow_natCast]
    · rw [h i he,mul_zero,mul_zero]
  · exact Function.LeftInverse.injective
      (g := fun x ↦ D.B.val *ᵥ x) (fun x ↦ by simp [mulVec_mulVec])

end Grading
end GammaPeriods

noncomputable section
namespace GammaPeriods
open Matrix MvPolynomial Frobenius
variable {J : Type} [Fintype J] [DecidableEq J]

/-- A Betti functional and a de Rham vector, both with algebraic coordinates. -/
structure Pairing (J : Type) where
  row : J → k
  col : J → k

namespace Pairing
variable (a : Pairing J)

def read (v : J → ℂ) := ∑ i, algebraMap k ℂ (a.row i) * v i

def vector (M : Matrix J J ℂ) := M *ᵥ (fun i ↦ algebraMap k ℂ (a.col i))

def poly : MvPolynomial (J × J) k :=
  ∑ i, C (a.row i) * ∑ j, X (i,j) * C (a.col j)

omit [DecidableEq J] in
theorem eval (M : Matrix J J ℂ) :
    aeval (entries M) a.poly = a.read (a.vector M) := by
  simp [poly,read,vector,mulVec,dotProduct,entries]

omit [DecidableEq J] in
theorem read_smul (v : J → ℂ) (c : ℂ) : a.read (c • v) = a.read v * c := by
  simp only [read,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Pairing

/-- On a rank-one summand, the comparison of algebraic bases is scalar.
The Betti line is preserved by the whole group. -/
structure Eigenline {I : Type} (G : Submonoid (Matrix J J ℂ))
    (M : Matrix J J ℂ) (D : I → Grading J) (w : I → ℤ) (x : ℂ) where
  a : Pairing J
  v : J → k
  normalized : a.read (fun j ↦ algebraMap k ℂ (v j)) = 1
  compare : a.vector M = x • (fun j ↦ algebraMap k ℂ (v j))
  stable : ∀ g ∈ G, ∃ c : ℂ, g *ᵥ (fun j ↦ algebraMap k ℂ (v j)) =
    c • (fun j ↦ algebraMap k ℂ (v j))
  graded : ∀ i, (D i).homogeneous (fun j ↦ algebraMap k ℂ (v j)) (w i)

namespace Eigenline
variable {I : Type} {G : Submonoid (Matrix J J ℂ)}
    {M : Matrix J J ℂ} {D : I → Grading J} {w : I → ℤ} {x : ℂ}
    (L : Eigenline G M D w x)

theorem eval : aeval (entries M) L.a.poly = x := by
  rw [Pairing.eval,L.compare,Pairing.read_smul,L.normalized,one_mul]

theorem eigen (i : I) (t : ℂˣ) (g : Matrix J J ℂ) (hg : g ∈ G) :
    aeval (entries ((D i).act t * g * M)) L.a.poly =
    aeval (entries (g * M)) L.a.poly * (t : ℂ) ^ w i := by
  obtain ⟨c,hc⟩ := L.stable g hg
  have e (b : Matrix J J ℂ) : L.a.vector (b*M) = b *ᵥ L.a.vector M :=
    (mulVec_mulVec _ _ _).symm
  rw [Pairing.eval,Pairing.eval,e,e,← mulVec_mulVec,L.compare,mulVec_smul,hc,
    mulVec_smul,mulVec_smul,(D i).scale (L.graded i)]
  simp only [Pairing.read_smul]
  ring

end Eigenline
end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial Descent

/-- Finitely many selected eigenlines and two periods in one system. -/
structure GradedSystem {I R : Type} (x : Bool → ℂ) (y : R → ℂ) (w : R → I → ℤ) where
  A : Absolute
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  M : Matrix J J ℂ
  G : Submonoid (Matrix J J ℂ)
  proj : Projection A J M G
  X : Bool → MvPolynomial (J × J) k
  periods : ∀ i, aeval (entries M) (X i) = x i
  grading : I → Grading J
  target : ∀ i t, (grading i).act t ∈ G
  lines : ∀ r, Eigenline G M grading (w r) (y r)

attribute [instance] GradedSystem.fin GradedSystem.dec

namespace GradedSystem
variable {I R : Type} [Fintype I] [DecidableEq I] {x : Bool → ℂ} {y : R → ℂ} {w : R → I → ℤ}

theorem motion (S : GradedSystem x y w) (O : S.A.O) :
    ∃ b : Bool → Laurent ℂ (I → ℤ),
    (∀ i, atOne k (b i) = x i) ∧ (∀ i v, v ∈ (b i).coeff.support → 0 ≤ v) ∧
    ∀ t, Preserves k (Sum.elim x y) (Sum.elim (fun i ↦ evalT t (b i))
      (fun r ↦ y r * monomial (w r) t)) := by
  let l := fun h ↦ ⇑(S.grading h).act
  let s := (Finset.univ : Finset I).toList
  let g := ordered l s
  let z := fun t ↦ entries (g t * S.M)
  have hg : g 1 = 1 := ordered_one l (fun h ↦ map_one (S.grading h).act) s
  have h (i) : Descent.Regular (fun t ↦ aeval (z t) (S.X i)) :=
    Regular.aeval _ (fun j t ↦ z t j) (fun j ↦ ordered_regular l
      (fun i ↦ (S.grading i).polynomial) s S.M j.1 j.2)
  choose b hb he using h
  refine ⟨b,fun i ↦ ?_,fun i ↦ poly_support (hb i),fun t ↦ ?_⟩
  · rw [← eval_one,he]
    simp only [z,hg,one_mul,S.periods]
  · have ht := S.proj.relative O (g t) (ordered_mem l S.G S.target s t)
    let p := Sum.elim S.X (fun r ↦ (S.lines r).a.poly)
    apply ht.fractions p (fun _ ↦ 1)
    · rintro (i|v) <;> simp [p,S.periods,Eigenline.eval]
    · rintro (i|v)
      · simp [p,he,z]
      · have hv := ordered_scale l S.G S.target (w v)
          (fun a ↦ aeval (entries (a * S.M)) (S.lines v).a.poly) (S.lines v).eigen t
        simp only [one_mul,Eigenline.eval] at hv
        simp only [p,Sum.elim_inr,map_one,mul_one]
        exact hv.symm
    · simp

open Weights
variable {N : ℕ} [Fact (2 < N)] {P : Subalgebra k ℂ} {L : Lines N} {F : Family P L}

def toPresentation (S : GradedSystem x F.period (fun i ↦ i.val.val)) : Presentation F x where
  A := S.A
  J := S.J
  M := S.M
  G := S.G
  proj := S.proj
  X := S.X
  Y i := (S.lines i).a.poly
  periods := S.periods
  lines i := (S.lines i).eval
  lam h := (S.grading h).act
  target := S.target
  polynomial i := (S.grading i).polynomial
  eigen i := (S.lines i).eigen

end GradedSystem
end GammaPeriods
