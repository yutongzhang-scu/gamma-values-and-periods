import Mathlib

noncomputable section
namespace GammaPeriods.Transport
open Matrix MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J] {L : Type} [Field L]
open scoped TensorProduct

/-- Polynomial tensor representations built from the standard representation
and the trivial line. -/
inductive Word where
  | trivial
  | standard
  | sum (r s : Word)
  | tensor (r s : Word)

structure Space (J L : Type) [Fintype J] [DecidableEq J] [Field L] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module L V]
  act : Matrix J J L →* Module.End L V

attribute [instance] Space.add Space.mod

namespace Space
variable (R S : Space J L)

def trivial (J L : Type) [Fintype J] [DecidableEq J] [Field L] : Space J L where
  V := L
  act := 1

def standard (J L : Type) [Fintype J] [DecidableEq J] [Field L] : Space J L where
  V := J → L
  act := {
    toFun := Matrix.toLin'
    map_one' := Matrix.toLin'_one
    map_mul' := Matrix.toLin'_mul }

def sum : Space J L where
  V := R.V × S.V
  act := {
    toFun g := (R.act g).prodMap (S.act g)
    map_one' := by rw [map_one,map_one,LinearMap.prodMap_one]
    map_mul' := by intros; rw [map_mul,map_mul,LinearMap.prodMap_mul] }

def tensor : Space J L where
  V := R.V ⊗[L] S.V
  act := {
    toFun g := TensorProduct.map (R.act g) (S.act g)
    map_one' := by rw [map_one,map_one,TensorProduct.map_one]
    map_mul' := by intros; rw [map_mul,map_mul,TensorProduct.map_mul] }

end Space

def Word.space (J L : Type) [Fintype J] [DecidableEq J] [Field L] : Word → Space J L
  | .trivial => Space.trivial J L
  | .standard => Space.standard J L
  | .sum r s => (r.space J L).sum (s.space J L)
  | .tensor r s => (r.space J L).tensor (s.space J L)

end GammaPeriods.Transport

noncomputable section
namespace GammaPeriods.Transport
open Matrix MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J] {L : Type} [Field L]
open scoped TensorProduct

/-- Every polynomial in the matrix entries is a matrix coefficient of a
finite sum of tensor products. -/
theorem coefficient (p : MvPolynomial (J × J) L) :
    ∃ w : Word, ∃ v : (w.space J L).V, ∃ f : (w.space J L).V →ₗ[L] L,
      ∀ g : Matrix J J L, aeval (fun i ↦ g i.1 i.2) p = f ((w.space J L).act g v) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨.trivial,a,LinearMap.id,fun g ↦ ?_⟩
    rw [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨r,v,f,hf⟩ := hp
    obtain ⟨s,u,b,hb⟩ := hq
    refine ⟨.sum r s,(v,u),f.coprod b,fun g ↦ ?_⟩
    rw [map_add,hf,hb]
    rfl
  | mul_X p i hp =>
    obtain ⟨r,v,f,hf⟩ := hp
    let b : (J → L) →ₗ[L] L := LinearMap.proj i.1
    refine ⟨.tensor r .standard,v ⊗ₜ[L] (Pi.single i.2 (1:L)),
      (LinearMap.mul' L L).comp (TensorProduct.map f b),fun g ↦ ?_⟩
    rw [map_mul,hf,aeval_X]
    change _ = (LinearMap.mul' L L) (TensorProduct.map f b
      (TensorProduct.map ((r.space J L).act g) (Matrix.toLin' g) (v ⊗ₜ[L] (Pi.single i.2 (1:L)))))
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.mul'_apply,
      Matrix.toLin'_apply,mulVec_single_one]
    rfl

end GammaPeriods.Transport

noncomputable section
namespace GammaPeriods.Transport
open Matrix MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J] {L : Type} [Field L]
open scoped TensorProduct

/-- Stability of subspaces of tensor constructions under the splitting. -/
def Respects (H : Submonoid (Matrix J J L)) (a : Matrix J J L) : Prop :=
  ∀ w : Word, ∀ W : Submodule L (w.space J L).V,
  (∀ g ∈ H, ∀ v ∈ W, (w.space J L).act g v ∈ W) →
  ∀ v ∈ W, (w.space J L).act a v ∈ W

theorem closure {H : Submonoid (Matrix J J L)} {a : Matrix J J L} (ha : Respects H a)
    (p : MvPolynomial (J × J) L)
    (h : ∀ g ∈ H, aeval (fun i ↦ g i.1 i.2) p = 0) :
    aeval (fun i ↦ a i.1 i.2) p = 0 := by
  obtain ⟨w,v,f,hf⟩ := coefficient p
  let R := w.space J L
  let S : Set R.V := (fun g ↦ R.act g v) '' (H : Set (Matrix J J L))
  let W := Submodule.span L S
  have hs (g) (hg : g ∈ H) (u) (hu : u ∈ W) : R.act g u ∈ W := by
    suffices W ≤ W.comap (R.act g) from this hu
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact Submodule.subset_span ⟨g*b,H.mul_mem hg hb,by dsimp only; rw [map_mul]; rfl⟩
  have hv : v ∈ W := Submodule.subset_span ⟨1,H.one_mem,by dsimp only; rw [map_one]; rfl⟩
  have hk : W ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact (hf g).symm.trans (h _ hg)
  rw [hf]
  exact hk (ha w W hs v hv)

end GammaPeriods.Transport
