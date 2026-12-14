import GammaPeriods.CurveIntegrals
import GammaPeriods.Rotations

noncomputable section
namespace GammaPeriods.Article
open Matrix Fermat Fermat.Regular Weights Transport
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {J : Type} [Fintype J] [DecidableEq J]
  {ζ : ℂ} {S : System}

variable {B : CurveH1 N ζ}

/-- Select an algebraic Betti basis by taking a nonzero column of a
rank-one projector. The vector in its complex image need not be algebraic. -/
theorem basis_of_image (E : Matrix J J k) (v : J → ℂ) (hn : v ≠ 0)
    (h : ∀ w, (E.map (algebraMap k ℂ)) *ᵥ w ∈ Submodule.span ℂ {v})
    (hf : (E.map (algebraMap k ℂ)) *ᵥ v = v) :
    ∃ b : J → k, b ≠ 0 ∧ E *ᵥ b = b ∧
      ∃ z : ℂ, v = z • fun i ↦ algebraMap k ℂ (b i) := by
  obtain ⟨j,he⟩ : ∃ j, E.col j ≠ 0 := by
    by_contra! he
    have e : E = 0 := by apply Matrix.ext; intro i j; exact congrFun (he j) i
    rw [e,Matrix.map_zero _ (map_zero _),zero_mulVec] at hf
    exact hn hf.symm
  have m := h (Pi.single j 1)
  rw [mulVec_single_one] at m
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp m
  have hn' : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact he (funext fun i ↦ (map_eq_zero_iff _ (algebraMap k ℂ).injective).mp
      (congrFun ha.symm i))
  refine ⟨E.col j,he,?_,a⁻¹,?_⟩
  · have hv : (E.map (algebraMap k ℂ)) *ᵥ (E.map (algebraMap k ℂ)).col j =
        (E.map (algebraMap k ℂ)).col j := by rw [← ha,mulVec_smul,hf]
    funext i
    apply (algebraMap k ℂ).injective
    simpa only [mulVec,dotProduct,map_sum,map_mul,col,transpose_apply,Matrix.map_apply] using congrFun hv i
  · change _ = _ • (E.map (algebraMap k ℂ)).col j
    rw [← ha,inv_smul_smul₀ hn']

/-- Restriction and inclusion in Betti coordinates. Only the
individual rotations have to commute with restriction. -/
structure Block (J : Type) [Fintype J] (B : CurveH1 N ζ) where
  ι : (Fin B.n → ℂ) →ₗ[ℂ] (J → ℂ)
  π : Matrix (Fin B.n) J k
  left : ∀ v, π.map (algebraMap k ℂ) *ᵥ ι v = v
  T : Matrix J J k
  X : Matrix J J k
  Y : Matrix J J k
  pr : ∀ w, T.map (algebraMap k ℂ) *ᵥ w = ι (π.map (algebraMap k ℂ) *ᵥ w)
  hx : ∀ w, π.map (algebraMap k ℂ) *ᵥ (X.map (algebraMap k ℂ) *ᵥ w) =
    B.D.X (π.map (algebraMap k ℂ) *ᵥ w)
  hy : ∀ w, π.map (algebraMap k ℂ) *ᵥ (Y.map (algebraMap k ℂ) *ᵥ w) =
    B.D.Y (π.map (algebraMap k ℂ) *ᵥ w)

theorem intertwine_power {W : Type} [AddCommGroup W] [Module ℂ W]
    (P : (J → ℂ) → W) (X : Matrix J J ℂ) (Y : Module.End ℂ W)
    (h : ∀ w, P (X *ᵥ w) = Y (P w)) (n : ℕ) (w : J → ℂ) :
    P (X ^ n *ᵥ w) = (Y ^ n) (P w) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← mulVec_mulVec,h,ih,pow_succ',Module.End.mul_apply]


theorem Block.fourier_eq (R : Block J B) (a : ℕ) (w : J → ℂ) :
    fourier N ζ a (R.T.map (algebraMap k ℂ)) (R.X.map (algebraMap k ℂ))
      (R.Y.map (algebraMap k ℂ)) *ᵥ w =
    R.ι (projector N ζ 1 a B.D.X B.D.Y (R.π.map (algebraMap k ℂ) *ᵥ w)) := by
  simp only [fourier,smul_mulVec,sum_mulVec,← mulVec_mulVec,R.pr,
    intertwine_power _ _ _ R.hx,intertwine_power _ _ _ R.hy,projector,pow_one,
    LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply,map_smul,map_sum]

theorem Block.vector {z : k} (B : CurveH1 N (algebraMap k ℂ z))
    (R : Block J B) {a : ℕ} (ha : 0 < a) (hl : a+1 < N) :
    ∃ b : J → k, b ≠ 0 ∧ fourier N z a R.T R.X R.Y *ᵥ b = b ∧
      ∃ q : ℂ, R.ι (B.D.form (firstForm ha hl)) =
        q • fun i ↦ algebraMap k ℂ (b i) := by
  classical
  let u := firstForm ha hl
  have hu : B.D.diagonal.B u.val = B.D.form u := by
    simp only [HodgeMap.diagonal,Holomorphic.diagonal,Diagonal.fromGenus,Module.Basis.mk_apply]
    rw [Fermat.extend,dite_eq_left u.property]
    rfl
  have eq (w : J → ℂ) :
      (fourier N z a R.T R.X R.Y).map (algebraMap k ℂ) *ᵥ w =
      R.ι (B.D.diagonal.B.coord u.val (R.π.map (algebraMap k ℂ) *ᵥ w) • B.D.form u) := by
    rw [base_change,R.fourier_eq]
    change R.ι (B.D.diagonal.project u.val _) = _
    rw [Diagonal.formula _ B.D.root,LinearMap.smulRight_apply,hu]
  apply basis_of_image
  · intro h
    have hh := R.left (B.D.form u)
    rw [h,mulVec_zero] at hh
    exact B.D.hol.nonzero u hh.symm
  · intro w
    rw [eq,map_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  · rw [eq,R.left,← hu,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl,one_smul]

omit [DecidableEq J] in
theorem Block.pair (R : Block J B) (z : Chain N) (hz : boundary N z = 0) (hs : Admissible z) :
    ∃ r : J → k, ∀ j, ∀ (hj : 0 < j) (hl : j+1 < N),
      ∑ l, algebraMap k ℂ (r l) * R.ι (B.D.form (firstForm hj hl)) l = evaluate N j z := by
  obtain ⟨s,h⟩ := B.integrals _ hz hs
  refine ⟨fun l ↦ ∑ n, (s n : k) * R.π n l,fun j hj hl ↦ ?_⟩
  rw [← h _ hj hl]
  simp only [map_sum,map_mul,map_ratCast,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact congrArg ((s i : ℂ) * ·) (congrFun (R.left _) i)

abbrev Numbers (N : ℕ) := ↥(Finset.Ico 1 (N-1))

def number (a : Numbers N) : Hol N :=
  firstForm (Finset.mem_Ico.mp a.property).1 (by have := (Finset.mem_Ico.mp a.property).2; omega)

/-- One Tate summand and a curve summand in the common system. -/
structure Betti (S : System) (N : ℕ) [NeZero N] [Fact (2 < N)] where
  z : k
  primitive : IsPrimitiveRoot z N
  B : CurveH1 N (algebraMap k ℂ z)
  R : Block S.J B
  t : S.J
  d : Hol N → S.J → k
  comparison : ∀ i, S.M *ᵥ (fun j ↦ algebraMap k ℂ (d i j)) = R.ι (B.D.form i)
  tate : S.M.col t = (2 * Real.pi * Complex.I) • Pi.single t 1

namespace Betti
variable (P : Betti S N)

def project : Idx N → Matrix S.J S.J k
  | none => diagonal (Pi.single P.t 1)
  | some a => fourier N P.z a.val P.R.T P.R.X P.R.Y

def column : Idx N → S.J → k
  | none => Pi.single P.t 1
  | some a => P.d (number a)

theorem tate_column : S.M *ᵥ (fun i ↦ algebraMap k ℂ (P.column none i)) =
    (2 * Real.pi * Complex.I) • Pi.single P.t 1 := by
  rw [← P.tate,← mulVec_single_one]
  congr 1
  funext i
  by_cases h : i = P.t <;> simp [column,h]

theorem vector (a : Idx N) :
    ∃ b : S.J → k, b ≠ 0 ∧ P.project a *ᵥ b = b ∧
      ∃ q : ℂ, S.M *ᵥ (fun i ↦ algebraMap k ℂ (P.column a i)) =
        q • (fun i ↦ algebraMap k ℂ (b i)) := by
  cases a with
  | none =>
    refine ⟨Pi.single P.t 1,fun h ↦ ?_,?_,2 * Real.pi * Complex.I,?_⟩
    · simpa using congrFun h P.t
    · funext i
      by_cases h : i = P.t <;> simp [project,mulVec_diagonal,h]
    · rw [P.tate_column]
      congr 1
      funext i
      by_cases h : i = P.t <;> simp [h]
  | some a =>
    obtain ⟨h,h'⟩ := Finset.mem_Ico.mp a.property
    rw [column,P.comparison]
    exact Block.vector P.B P.R h (by omega)

def lines : Two.Lines S.J (Idx N) where
  E := P.project
  v a := (P.vector a).choose
  fixes a := (P.vector a).choose_spec.2.1
  nz a := (P.vector a).choose_spec.1

def forms : Forms S N where
  ζ := P.z
  primitive := P.primitive
  V := P.lines
  p h a := match a with
    | none => 1
    | some j => P.B.D.firstIndex (LinearMap.range (P.B.D.diagonal.project
        (atEmbedding (Finset.mem_Ico.mp j.property).1
          (by have := (Finset.mem_Ico.mp j.property).2; omega) h)))
  tate _ := rfl
  n := P.B.n
  diag := P.B.D.diagonal
  H := P.B.D.firstIndex
  forms := P.B.D.indices
  characters _ _ := rfl
  deRham := P.column
  compare a := (P.vector a).choose_spec.2.2
  loop := by
    refine ⟨Pi.single P.t 1,?_⟩
    rw [Pairing.read,Pairing.vector,P.tate_column,Finset.sum_eq_single P.t]
    · simp
    · intro i _ h
      simp [h]
    · simp
  integral a z hz hs := by
    obtain ⟨r,h⟩ := P.R.pair z hz hs
    refine ⟨r,?_⟩
    rw [Pairing.read,Pairing.vector,column,P.comparison]
    exact h _ (Finset.mem_Ico.mp a.property).1 (by have := (Finset.mem_Ico.mp a.property).2; omega)
end Betti

end GammaPeriods.Article
