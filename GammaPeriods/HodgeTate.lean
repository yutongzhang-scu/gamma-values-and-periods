import GammaPeriods.Transport
import GammaPeriods.TensorClosure
import GammaPeriods.Grading

noncomputable section
namespace GammaPeriods.Transport
open Matrix MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J] {L : Type} [Field L]

/-- A grading in the chosen p-adic comparison field. -/
structure Split (J L : Type) [Fintype J] [DecidableEq J] [Field L] where
  B : (Matrix J J L)ˣ
  degree : J → ℕ

namespace Split
variable (D : Split J L) (e : L ≃+* ℂ)

def complex : Grading J where
  B := Units.map e.toRingHom.mapMatrix.toMonoidHom D.B
  degree := D.degree

def act (s : L) : Matrix J J L :=
  D.B.val * diagonal (fun i ↦ s ^ D.degree i) * (↑D.B⁻¹ : Matrix J J L)

theorem transport (t : ℂˣ) :
    (D.act (e.symm (t:ℂ))).map e = (D.complex e).act t := by
  have h : (diagonal (fun i ↦ (e.symm (t:ℂ)) ^ D.degree i)).map e =
      diagonal (fun i ↦ (t:ℂ) ^ D.degree i) := by
    ext i j
    simp [diagonal_apply,apply_ite e]
  rw [act,Matrix.map_mul,Matrix.map_mul,h]
  rfl

def pure (ι : k →+* L) (v : J → k) (d : ℤ) : Prop :=
  ∀ i, (D.degree i : ℤ) ≠ d → ((↑D.B⁻¹ : Matrix J J L) *ᵥ (fun a ↦ ι (v a))) i = 0

theorem homogeneous {ι : k →+* L} (he : ∀ x, e (ι x) = algebraMap k ℂ x)
    {v : J → k} {d : ℤ} (hv : D.pure ι v d) :
    (D.complex e).homogeneous (fun i ↦ algebraMap k ℂ (v i)) d := by
  intro i h
  have a := congrArg e (hv i h)
  simp only [mulVec,dotProduct,map_sum,map_mul,he,map_zero] at a
  exact a

end Split
end GammaPeriods.Transport

noncomputable section
namespace GammaPeriods.Transport
open Matrix MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J] {L : Type} [Field L]

omit [Fintype J] [DecidableEq J] in
theorem pull (e : L ≃+* ℂ) (p : MvPolynomial (J × J) ℂ) (g : Matrix J J L) :
    aeval (fun i ↦ g i.1 i.2) (MvPolynomial.map e.symm.toRingHom p) =
    e.symm (aeval (entries (g.map e)) p) := by
  rw [aeval_def,eval₂_map,aeval_def]
  change _ = e.symm.toRingHom _
  rw [eval₂_comp_left]
  congr 1
  funext i; simp [entries]

theorem target (D : Split J L) (e : L ≃+* ℂ) (H : Submonoid (Matrix J J L))
    {G : Submonoid (Matrix J J ℂ)} (hg : Frobenius.Closed G)
    (hm : ∀ g ∈ H, g.map e ∈ G) (hs : ∀ t : L, t ≠ 0 → Respects H (D.act t))
    (t : ℂˣ) : (D.complex e).act t ∈ G := by
  apply hg _ (Frobenius.conj_unit _ _ (fun _ ↦ pow_ne_zero _ t.ne_zero))
  intro p hp
  have h := closure (hs (e.symm t) (by simp)) (MvPolynomial.map e.symm.toRingHom p)
    (fun g h ↦ by rw [pull,hp _ (hm _ h),map_zero])
  rwa [pull,D.transport,map_eq_zero_iff _ e.symm.injective] at h

end GammaPeriods.Transport
