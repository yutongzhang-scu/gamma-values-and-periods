import GammaPeriods.HolomorphicBasis
import GammaPeriods.CurveInputs

noncomputable section
namespace GammaPeriods.Cyclotomic
open Fermat Weights
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {ζ : ℂ}

/-- The coefficient of each rotation is a polynomial in the primitive root.
The family is obtained by specializing the *coefficients* at each embedding. -/
abbrev Coeff := ℕ → ℕ → Polynomial ℚ

def operator (B : CurveH1 N ζ) (c : Coeff) (h : U N) :=
  ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
    Polynomial.aeval (ζ ^ h.val.val) (c r s) • (B.D.X^r * B.D.Y^s)

open Polynomial in
def coefficients (N j : ℕ) : Coeff := fun r s ↦
  C (((N:ℚ)^2)⁻¹) * ((X^(N-1))^r * ((X^(N-1))^j)^s)

omit [NeZero N] [Fact (2 < N)] in
theorem pred_power {u : ℂ} (hn : 0 < N) (hu : u ^ N = 1) : u ^ (N-1) = u⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ,Nat.sub_add_cancel hn,hu])

variable (B : CurveH1 N ζ) {j : ℕ}

theorem specialize (hj : 0 < j) (hl : j+1 < N) (h : U N) :
    operator B (coefficients N j) h = B.D.diagonal.project (atEmbedding hj hl h) := by
  have hu := B.D.root.pow_eq_one
  have e : (ζ^h.val.val)^(N-1) = (ζ^h.val.val)⁻¹ :=
    pred_power (NeZero.pos N) (by rw [pow_right_comm,hu,one_pow])
  have f : ζ ^ (h.val * (j : ZMod N)).val = (ζ ^ h.val.val) ^ j := by
    rw [ZMod.val_mul,ZMod.val_natCast_of_lt (show j < N by omega),← pow_mul]
    exact (congrArg (fun n ↦ ζ ^ (h.val.val * j % n)) B.D.root.eq_orderOf).trans
      (pow_mod_orderOf ζ _)
  change _ = projector N ζ h.val.val (h.val * (j : ZMod N)).val B.D.X B.D.Y
  simp only [operator,coefficients,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    map_inv₀,map_natCast,e,inv_pow,projector,f,Finset.smul_sum,smul_smul]

theorem line_projector (hj : 0 < j) (hl : j+1 < N) (h : U N) :
    IsIdempotentElem (operator B (coefficients N j) h) ∧
    Module.finrank ℂ (LinearMap.range (operator B (coefficients N j) h)) = 1 := by
  rw [specialize B hj hl h]
  exact ⟨B.D.diagonal.idempotent B.D.root _,by
    rw [B.D.diagonal.line B.D.root]
    exact finrank_span_singleton (B.D.diagonal.B.ne_zero _)⟩

theorem selects (i : Hol N) (ha : i.val.a = 1) :
    operator B (coefficients N i.val.b) 1 (B.D.form i) = B.D.form i := by
  have hl : i.val.b + 1 < N := by have := i.property; omega
  have : Fact (1 < N) := ⟨by omega⟩
  have hi : atEmbedding i.val.hb hl (1 : U N) = i.val := by
    apply Label.ext
    · exact (show (1 : ZMod N).val = 1 by rw [ZMod.val_one]).trans ha.symm
    · simp [atEmbedding,ZMod.val_natCast_of_lt i.val.lb]
  have e : B.D.diagonal.B i.val = B.D.form i := by
    simp only [HodgeMap.diagonal,Holomorphic.diagonal,Diagonal.fromGenus,Module.Basis.mk_apply]
    rw [Fermat.extend,dite_eq_left i.property]
    rfl
  rw [specialize B i.val.hb hl,hi,B.D.diagonal.formula B.D.root,← e]
  simp

/-- The Jacobian comparison for any rank-one algebraic projector in the
rotation algebra. It makes no reference to the labels or their weights. -/
structure AbelJacobi (T : Tensors N) where
  root : ℂ
  curve : CurveH1 N root
  genus : Module.finrank ℂ curve.D.W = (N-1)*(N-2)/2
  summand : ∀ c : Coeff, (∀ h, IsIdempotentElem (operator curve c h) ∧
      Module.finrank ℂ (LinearMap.range (operator curve c h)) = 1) →
    ∀ i : Hol N, operator curve c 1 (curve.D.form i) = curve.D.form i →
    ∃ u : T.Obj, ∃ b : Fin curve.n → k,
      curve.D.form i = T.P u • (fun a ↦ algebraMap k ℂ (b a)) ∧
      ∀ h, (T.p u h = 0 ∨ T.p u h = 1) ∧
        (T.p u h = 1 ↔ LinearMap.range (operator curve c h) ≤ LinearMap.range curve.D.into)

def AbelJacobi.model {T : Tensors N} (A : AbelJacobi T) : Jacobian T := by
  have obtainLine (i : Hol N) (ha : i.val.a = 1) :=
    A.summand (coefficients N i.val.b) (line_projector A.curve i.val.hb
      (by have := i.property; omega)) i (selects A.curve i ha)
  choose u b hb hp using obtainLine
  refine ⟨A.root,A.curve,u,b,hb,fun i ha h ↦ ?_⟩
  obtain ⟨hr,he⟩ := hp i ha h
  rw [specialize A.curve i.val.hb (by have := i.property; omega) h,
    A.curve.D.holomorphic_range A.genus] at he
  rw [HodgeMap.firstIndex,← he]
  rcases hr with hr | hr <;> simp [hr]

end GammaPeriods.Cyclotomic
