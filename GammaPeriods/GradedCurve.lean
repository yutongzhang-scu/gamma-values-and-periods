import GammaPeriods.Betti

noncomputable section
namespace GammaPeriods.Article
open Fermat Matrix Monodromy Transport Weights
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {ζ : ℂ} {V : Type} [AddCommGroup V]
  [Module ℂ V] {S : System} {j : k →+* Two.C}


omit [NeZero N] [Fact (2 < N)] in
theorem diagonal_entry {I : Type} (b : Module.Basis I ℂ V) (X : Module.End ℂ V)
    (z : I → ℂ) (h : ∀ i, X (b i) = z i • b i) (i : I) (v : V) :
    b.coord i (X v) = z i * b.coord i v := by
  classical
  suffices (b.coord i).comp X = z i • b.coord i from DFunLike.congr_fun this v
  apply b.ext
  intro a
  simp only [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  split
  · subst a; rfl
  · simp

omit [NeZero N] [Fact (2 < N)] in
theorem eigen_coefficients (D : Diagonal N ζ V) {v : V} {x y : ℂ}
    (hx : D.X v = x • v) (hy : D.Y v = y • v) (a : Label N) (ha : D.B.repr v a ≠ 0) :
    x = ζ^a.a ∧ y = ζ^a.b := by
  have e := diagonal_entry D.B D.X _ D.hx a v
  have f := diagonal_entry D.B D.Y _ D.hy a v
  rw [hx,map_smul,smul_eq_mul] at e
  rw [hy,map_smul,smul_eq_mul] at f
  exact ⟨mul_right_cancel₀ ha e,mul_right_cancel₀ ha f⟩

omit [NeZero N] in
theorem hodge_eigen (D : HodgeMap N ζ V) {v : V} (hv : v ≠ 0)
    {x y : ℂ} (hx : D.X v = x • v) (hy : D.Y v = y • v) :
    ∃ a : Label N, x = ζ^a.a ∧ y = ζ^a.b ∧
      D.firstIndex (Submodule.span ℂ {v}) = a.first := by
  classical
  let b := D.diagonal.B
  have hn : b.repr v ≠ 0 := (map_ne_zero_iff _ b.repr.injective).mpr hv
  obtain ⟨a,ha⟩ := Finsupp.ne_iff.mp hn
  obtain ⟨e,f⟩ := eigen_coefficients D.diagonal hx hy a ha
  refine ⟨a,e,f,?_⟩
  have eq : v = b.repr v a • b a := by
    apply b.ext_elem
    intro l
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self_apply]
    by_cases hl : a = l
    · simp [hl]
    rw [ite_eq_right hl,mul_zero]
    by_contra h
    obtain ⟨e',f'⟩ := eigen_coefficients D.diagonal hx hy l h
    exact hl (Label.ext (D.root.pow_inj a.la l.la (e.symm.trans e'))
      (D.root.pow_inj a.lb l.lb (f.symm.trans f')))
  rw [eq,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (show b.repr v a ≠ 0 from ha))]
  exact D.indices a

/-- Associated graded in a simultaneous eigenbasis. Hodge decomposition
identifies the graded vectors on the curve with vectors in H¹. On H¹
the first filtration step is the space of holomorphic forms. -/
structure GradedCurve (P : Betti S N) (D : Two.Filtered S.ρ j) where
  t : S.J → k
  x : S.J → k
  y : S.J → k
  hodge : ∀ i, t i ≠ 0 → ∃ v : Fin P.B.n → ℂ, v ≠ 0 ∧
    P.B.D.X v = algebraMap k ℂ (x i) • v ∧
    P.B.D.Y v = algebraMap k ℂ (y i) • v ∧
    (D.r i = 0 ∨ D.r i = 1) ∧
    (D.r i = 1 ↔ v ∈ Submodule.span ℂ (Set.range P.B.D.form))
  projection : P.R.T.map embedding * D.B.val = D.B.val * (diagonal t).map j
  first : P.R.X.map embedding * D.B.val = D.B.val * (diagonal x).map j
  second : P.R.Y.map embedding * D.B.val = D.B.val * (diagonal y).map j
  e : S.J
  degree : D.r e = 1
  loop : (P.project none).map embedding * D.B.val =
    D.B.val * (diagonal (Pi.single e (1:k))).map j

namespace GradedCurve
variable {P : Betti S N} {D : Two.Filtered S.ρ j} (R : GradedCurve P D)

def eigenbasis : Eigenbasis N P.z D.r where
  t := R.t
  x := R.x
  y := R.y
  basis i hi := by
    obtain ⟨v,h,hx,hy,hd,hv⟩ := R.hodge i hi
    obtain ⟨a,e,f,ha⟩ := hodge_eigen P.B.D h hx hy
    rw [HodgeMap.firstIndex,Submodule.span_singleton_le_iff_mem,← hv] at ha
    rw [← map_pow] at e f
    exact ⟨a,(algebraMap k ℂ).injective e,(algebraMap k ℂ).injective f,
      by rcases hd with hd|hd <;> simp [hd] at ha ⊢ <;> exact ha⟩

def rotations : Rotations P.forms D where
  T := P.R.T
  X := P.R.X
  Y := P.R.Y
  G := R.eigenbasis
  projection := R.projection
  first := R.first
  second := R.second
  betti _ := rfl
  tate := diagonal (Pi.single R.e 1)
  pure i l hi := by
    have ne : i ≠ R.e := by rintro rfl; exact hi R.degree
    simp [diagonal_apply,ne]
  loop := R.loop

end GradedCurve

end GammaPeriods.Article
