import GammaPeriods.RationalModel
import GammaPeriods.SNCComparison
import GammaPeriods.Twists

noncomputable section
namespace GammaPeriods.SNC
open Monodromy Transport Matrix MvPolynomial
variable {Γ J K : Type} [Group Γ] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]

theorem coordinate_zero {ρ : Γ →* Matrix K K Two.Q} {i j : K}
    (h : ∀ γ, ρ γ i j = 0) (g : component (scalar bridge ρ)) : g.val i j = 0 := by
  have e := g.property.2 ⊤ inferInstance (X (i,j))
  rw [aeval_X] at e
  apply e
  rintro _ ⟨a,rfl⟩
  rw [aeval_X]
  change bridge (algebraMap Two.Q Two.C (ρ a.val i j)) = 0
  rw [h,map_zero,map_zero]

theorem single_nonzero {g : Matrix K K ℂ} (hu : IsUnit g) (t : K)
    (h : ∀ j, j ≠ t → g t j = 0) : g t t ≠ 0 := by
  intro hz
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have ht : (g*b) t t = 1 := by rw [hb]; simp
  rw [Matrix.mul_apply,Finset.sum_eq_zero] at ht
  · exact zero_ne_one ht
  intro j _
  by_cases e : j = t
  · rw [e,hz,zero_mul]
  · rw [h j e,zero_mul]

/-- A finite sum of Betti diagrams. Non-relative groups have b = 0. -/
structure SumDiagram (J K : Type) where
  I : Type
  n : I → ℕ
  equiv : J ≃ Σ i, Fin (n i)
  D : ∀ i, Diagram ℚ (Fin (n i) → ℚ)
  ι : J ↪ K
  t : K

namespace SumDiagram
variable (S : SumDiagram J K)

def b (i : J) := (S.D (S.equiv i).1).b

def Adaptation (f : ∀ i, (Fin (S.n i) → ℚ) ≃ₗ[ℚ]
    LinearMap.range (eps (S.D i).abs (S.D i).l)) : Prop :=
  ∀ i w, ∃ v : LinearMap.range (eps (S.D i).pair (S.D i).l),
    (S.D i).g v = (S.D i).kunneth.selected w ∧ (S.D i).f v = f i w

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem adapted : S.Adaptation (fun i ↦ (S.D i).reduction) :=
  fun i ↦ (S.D i).commutes

end SumDiagram

/-- Functoriality along the two maps of pairs, in any common bases.
Each column of the chart is compared in the original untwisted basis.
The scalar c is the comparison, or Galois action, on the Tate factor. -/
def Natural {F : Type} [Field F] [Algebra ℚ F] (S : SumDiagram J K)
    (A : Matrix K K F) (M : Matrix J J F) (c : F) : Prop :=
  ∀ i j : J, ∃ read : (S.D (S.equiv i).1).R →ₗ[ℚ] F,
    (∀ v : LinearMap.range (eps (S.D (S.equiv i).1).pair (S.D (S.equiv i).1).l),
      ∀ w : Fin (S.n (S.equiv i).1) → ℚ,
      (S.D (S.equiv i).1).g v = (S.D (S.equiv i).1).kunneth.selected w →
      read ((S.D (S.equiv i).1).f v) =
        c ^ S.b i * ∑ a, algebraMap ℚ F (w a) * M (S.equiv.symm ⟨(S.equiv i).1,a⟩) j) ∧
    read ((S.D (S.equiv i).1).reduction (Pi.single (S.equiv i).2 1)) = A (S.ι i) (S.ι j)

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem Natural.entry {F : Type} [Field F] [Algebra ℚ F] {S : SumDiagram J K}
    {A : Matrix K K F} {M : Matrix J J F} {c : F} (h : Natural S A M c) (i j : J) :
    A (S.ι i) (S.ι j) = c ^ S.b i * M i j := by
  obtain ⟨read,hf,hr⟩ := h i j
  obtain ⟨v,hg,he⟩ := S.adapted (S.equiv i).1 (Pi.single (S.equiv i).2 1)
  have e := hf v _ hg
  rw [he,hr] at e
  simpa [Pi.single_apply,apply_ite,ite_mul] using e

/-- Absolute realization of the auxiliary spaces in compatible bases,
including its Galois action before taking any Zariski closures. -/
structure Resolution (K : Type) [Fintype K] [DecidableEq K]
    (ρ : Γ →* Matrix J J Two.Q) (M : Matrix J J ℂ) where
  B : SumDiagram J K
  P : Matrix K K ℂ
  π : Γ →* Matrix K K Two.Q
  invertible : IsUnit P.det
  tate : P B.t B.t = 2 * Real.pi * Complex.I
  single : ∀ γ j, j ≠ B.t → π γ B.t j = 0
  stable : ∀ γ i j, j ∉ Set.range B.ι → π γ (B.ι i) j = 0
  summands : ∀ γ i j, (B.equiv i).1 ≠ (B.equiv j).1 → π γ (B.ι i) (B.ι j) = 0
  comparison : Natural B P M (P B.t B.t)
  action : ∀ γ, Natural B (π γ) (ρ γ) (π γ B.t B.t)

namespace Resolution

variable {ρ : Γ →* Matrix J J Two.Q} {M : Matrix J J ℂ} (S : Resolution K ρ M)

abbrev A := absolute (scalar bridge S.π) S.P


theorem tau : S.P S.B.t S.B.t ≠ 0 := by
  rw [S.tate]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def adapted : Adapted S.A J where
  ι := S.B.ι
  t := S.B.t
  b := S.B.b
  tau := S.tau
  nonzero g := single_nonzero g.property.1 _ fun j h ↦ coordinate_zero (fun γ ↦ S.single γ j h) g
  single g j h := coordinate_zero (fun γ ↦ S.single γ j h) g
  stable g i j h := coordinate_zero (fun γ ↦ S.stable γ i j h) g
  degree g i j h := by
    have e : (S.B.equiv i).1 = (S.B.equiv j).1 :=
      Classical.byContradiction fun hn ↦ h (coordinate_zero (fun γ ↦ S.summands γ i j hn) g)
    unfold SumDiagram.b
    rw [e]

theorem comparison_eq : S.adapted.blocks.M = M := by
  ext i j
  change (S.P S.B.t S.B.t)⁻¹ ^ S.B.b i * S.P (S.B.ι i) (S.B.ι j) = M i j
  rw [S.comparison.entry,← mul_assoc,← mul_pow,inv_mul_cancel₀ S.tau,one_pow,one_mul]

end Resolution

namespace Resolution

variable {ρ : Γ →* Matrix J J Two.Q} {M : Matrix J J ℂ} (S : Resolution K ρ M)

theorem selected (γ : Γ) (h : scalar bridge S.π γ ∈ S.A.G) :
    S.adapted.blocks.R ⟨_,h⟩ = scalar bridge ρ γ := by
  ext i j
  let f := bridge.toRingHom.comp (algebraMap Two.Q Two.C)
  change (f (S.π γ S.B.t S.B.t))⁻¹ ^ S.B.b i * f (S.π γ (S.B.ι i) (S.B.ι j)) = f (ρ γ i j)
  have hn : f (S.π γ S.B.t S.B.t) ≠ 0 := S.adapted.nonzero ⟨_,h⟩
  rw [(S.action γ).entry,map_mul,map_pow,← mul_assoc,← mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul]

include S in
theorem density {g} (hg : g ∈ component (scalar bridge ρ)) :
    InHull (MonoidHom.mrange S.adapted.blocks.R) g := by
  obtain ⟨U,hU,h⟩ := finite_stage (scalar bridge S.π)
  intro p hp
  apply hg.2 U hU p
  rintro _ ⟨x,rfl⟩
  exact hp _ ⟨_,S.selected _ (h x x.property)⟩

theorem lemma_3_1 (o : OrbitHyp S.π S.P) : (absolute (scalar bridge ρ) M).O := by
  intro g hg
  apply (S.density hg).relative
  have h := S.adapted.blocks.projection.relative o.relations
  rw [S.comparison_eq] at h
  exact h

end Resolution

/-- Simultaneous denominator clearing on a family of points. -/
theorem rational_substitution {I R : Type}
    (x : I → MvPolynomial R ℂ) (b : I → ℕ) (z : MvPolynomial R ℂ)
    (p : MvPolynomial I ℂ) : ∃ n : ℕ, ∃ q : MvPolynomial R ℂ,
      ∀ (a : R → ℂ) (v : I → ℂ), (∀ i, v i * (aeval a z)^b i = aeval a (x i)) →
        aeval v p * (aeval a z)^n = aeval a q := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp⟩
  | add p q hp hq =>
    obtain ⟨n,f,hf⟩ := hp
    obtain ⟨m,g,hg⟩ := hq
    refine ⟨n+m,f*z^m+g*z^n,fun a v h ↦ ?_⟩
    rw [map_add,pow_add,map_add,map_mul,map_mul,map_pow,map_pow,← hf a v h,← hg a v h]
    ring
  | mul_X p i hp =>
    obtain ⟨n,f,hf⟩ := hp
    refine ⟨n+b i,f*x i,fun a v h ↦ ?_⟩
    rw [map_mul,aeval_X,pow_add,map_mul,← hf a v h,← h i]
    ring

namespace Resolution

variable {ρ : Γ →* Matrix J J Two.Q} {M : Matrix J J ℂ} (S : Resolution K ρ M)

theorem reverse (g : S.A.G) (U : Subgroup Γ) [U.FiniteIndex] :
    InHull (MonoidHom.mrange ((scalar bridge ρ).comp U.subtype)) (S.adapted.blocks.R g) := by
  intro p hp
  obtain ⟨n,q,hq⟩ := rational_substitution (fun i ↦ X (S.B.ι i.1,S.B.ι i.2))
    (fun i ↦ S.B.b i.1) (X (S.B.t,S.B.t)) p
  have e (a : component (scalar bridge S.π)) :
      aeval (entries (S.adapted.blocks.R a)) p * (a.val S.B.t S.B.t)^n =
        aeval (entries a.val) q := by
    have hn : a.val S.B.t S.B.t ≠ 0 := S.adapted.nonzero a
    rw [← hq _ (entries (S.adapted.blocks.R a)),aeval_X]
    intro i
    rw [aeval_X,aeval_X]
    change ((a.val S.B.t S.B.t)⁻¹ ^ S.B.b i.1 * a.val (S.B.ι i.1) (S.B.ι i.2)) *
      (a.val S.B.t S.B.t) ^ S.B.b i.1 = _
    rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul]
  obtain ⟨V,hV,h⟩ := finite_stage (scalar bridge S.π)
  apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero n (show g.val S.B.t S.B.t ≠ 0 from S.adapted.nonzero g))
  rw [e g]
  apply g.property.2 (U ⊓ V) inferInstance q
  rintro _ ⟨x,rfl⟩
  let a : component (scalar bridge S.π) := ⟨_,h x x.property.2⟩
  change aeval (entries a.val) q = 0
  rw [← e,show S.adapted.blocks.R a = scalar bridge ρ x.val from S.selected _ _,
    hp (scalar bridge ρ x.val) ⟨⟨x,x.property.1⟩,rfl⟩,zero_mul]

end Resolution

end GammaPeriods.SNC
