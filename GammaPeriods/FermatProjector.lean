import GammaPeriods.Carry

noncomputable section
namespace GammaPeriods.Fermat
open Weights
variable {N : ℕ} {ζ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem orthogonal (hz : IsPrimitiveRoot ζ N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    (∑ r ∈ Finset.range N, (ζ^a)⁻¹ ^ r * (ζ^b)^r) =
      if a = b then (N:ℂ) else 0 := by
  have hn := hz.ne_zero (by omega)
  simp_rw [← mul_pow]
  split
  · subst b
    simp [inv_mul_cancel₀ (pow_ne_zero a hn)]
  · rename_i h
    have he : (ζ ^ a)⁻¹ * ζ ^ b ≠ 1 := fun e ↦
      h (hz.pow_inj ha hb ((inv_mul_eq_one₀ (pow_ne_zero a hn)).mp e))
    rw [geom_sum_eq he,mul_pow,inv_pow,pow_right_comm ζ a,pow_right_comm ζ b,hz.pow_eq_one]
    simp

/-- Double Fourier projector for a diagonal action of the two rotations. -/
def projector (N : ℕ) (ζ : ℂ) (a b : ℕ) (X Y : Module.End ℂ V) : Module.End ℂ V :=
  ((N:ℂ)^2)⁻¹ • ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
    ((ζ^a)⁻¹ ^ r * (ζ^b)⁻¹ ^ s) • (X^r * Y^s)

theorem eigen_pow {X : Module.End ℂ V} {v : V} {c : ℂ} (h : X v = c • v) (n : ℕ) :
    (X ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,h,smul_smul,pow_succ]

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Weights
variable {N : ℕ} {ζ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem projector_apply (hz : IsPrimitiveRoot ζ N) {a b c d : ℕ}
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    {X Y : Module.End ℂ V} {v : V} (hx : X v = ζ^c • v) (hy : Y v = ζ^d • v) :
    projector N ζ a b X Y v = if a = c ∧ b = d then v else 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [projector,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply,
    eigen_pow hy,map_smul,eigen_pow hx,smul_smul]
  simp_rw [show ∀ r s : ℕ, ((ζ^a)⁻¹ ^ r * (ζ^b)⁻¹ ^ s) * ((ζ^d)^s * (ζ^c)^r) =
    (ζ^a)⁻¹ ^ r * (ζ^c)^r * ((ζ^b)⁻¹ ^ s * (ζ^d)^s) by intros; ring,
    ← Finset.sum_smul,← Finset.mul_sum,← Finset.sum_mul]
  rw [orthogonal hz ha hc,orthogonal hz hb hd]
  by_cases h : a = c <;> by_cases g : b = d <;>
    simp [h,g,smul_smul,← sq,hn]

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Weights
variable {N : ℕ} {ζ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Character labels of the holomorphic forms and their conjugates. -/
structure Label (N : ℕ) where
  a : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b
  la : a < N
  lb : b < N
  eligible : a + b ≠ N

@[ext] theorem Label.ext {u v : Label N} (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; congr

def Label.first (z : Label N) : ℤ := if z.a + z.b < N then 1 else 0

/-- A basis carrying the two rotation characters. -/
structure Diagonal (N : ℕ) (ζ : ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  X : Module.End ℂ V
  Y : Module.End ℂ V
  B : Module.Basis (Label N) ℂ V
  hx : ∀ i, X (B i) = ζ^i.a • B i
  hy : ∀ i, Y (B i) = ζ^i.b • B i

namespace Diagonal
variable (D : Diagonal N ζ V)

def project (u : Label N) := projector N ζ u.a u.b D.X D.Y

theorem formula (hz : IsPrimitiveRoot ζ N) (u : Label N) :
    D.project u = (D.B.coord u).smulRight (D.B u) := by
  classical
  apply D.B.ext
  intro v
  rw [project,projector_apply hz u.la u.lb v.la v.lb (D.hx v) (D.hy v),
    LinearMap.smulRight_apply,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  split
  · rename_i h
    rw [Label.ext h.1 h.2,ite_eq_left rfl,one_smul]
  · rename_i h
    have hn : v ≠ u := by rintro rfl; simp at h
    rw [ite_eq_right hn,zero_smul]

theorem idempotent (hz : IsPrimitiveRoot ζ N) (u : Label N) :
    D.project u * D.project u = D.project u := by
  ext x
  simp [D.formula hz]

theorem line (hz : IsPrimitiveRoot ζ N) (u : Label N) :
    LinearMap.range (D.project u) = Submodule.span ℂ {D.B u} := by
  rw [D.formula hz,LinearMap.range_smulRight_apply]
  intro e
  have h := D.B.coord_apply u (D.B u)
  simp [e] at h

end Diagonal
end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Weights
variable {N : ℕ} {ζ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

variable [NeZero N] {j : ℕ}

def atEmbedding (hj : 0 < j) (hl : j+1 < N) (h : U N) : Label N where
  a := h.val.val
  b := (h.val * (j:ZMod N)).val
  ha := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact ZMod.val_pos.mpr h.ne_zero
  hb := ZMod.val_pos.mpr (by
    rw [Ne, h.isUnit.mul_right_eq_zero,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hj (by omega))
  la := ZMod.val_lt _
  lb := ZMod.val_lt _
  eligible := by
    intro e
    have he := congrArg (fun n : ℕ ↦ (n : ZMod N)) e
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self] at he
    have hne : (↑(j+1:ℕ) : ZMod N) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hl)
    apply hne
    apply h.isUnit.mul_right_eq_zero.mp
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,he]

theorem projected_weight (hj : 0 < j) (hl : j+1 < N) (h : U N) :
    ((atEmbedding hj hl h).first : ℚ) =
      column 1 h + column j h - column (j+1) h := carry_eq hl h

end GammaPeriods.Fermat
