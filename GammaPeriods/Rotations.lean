import GammaPeriods.Library

noncomputable section
namespace GammaPeriods.Article
open Matrix Transport Monodromy Fermat Weights
variable {N : ℕ} [NeZero N] {J : Type} [Fintype J] [DecidableEq J]

variable {S : System} {j : k →+* Two.C}

/-- The two rotations, restricted to the curve summand by the first factor. -/
def fourier {R : Type} [Field R] (N : ℕ) (z : R) (a : ℕ)
    (T X Y : Matrix J J R) : Matrix J J R :=
  ((N:R)^2)⁻¹ • ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
    (z⁻¹ ^ r * (z^a)⁻¹ ^ s) • (T * X^r * Y^s)

omit [NeZero N] in
theorem base_change {R : Type} [Field R] (j : k →+* R)
    (z : k) (a : ℕ) (T X Y : Matrix J J k) :
    (fourier N z a T X Y).map j =
      fourier N (j z) a (T.map j) (X.map j) (Y.map j) := by
  have e (r s : ℕ) (i l : J) : j ((T * X^r * Y^s) i l) = (T.map j * X.map j ^r * Y.map j ^s) i l := by
    change ((T * X^r * Y^s).map j) i l = _
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_pow,Matrix.map_pow]
  ext i l
  simp only [fourier,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,map_sum,map_mul,map_inv₀,map_pow,map_natCast,
    e]

theorem commute_power {R : Type} [Field R] {B X Y : Matrix J J R}
    (h : X * B = B * Y) (a : ℕ) : X^a * B = B * Y^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

omit [NeZero N] in
theorem natural {R : Type} [Field R] {B T X Y T' X' Y' : Matrix J J R}
    (h : T * B = B * T') (hx : X * B = B * X') (hy : Y * B = B * Y')
    (z : R) (a : ℕ) :
    fourier N z a T X Y * B = B * fourier N z a T' X' Y' := by
  simp only [fourier,Matrix.smul_mul,Matrix.mul_smul,Finset.mul_sum,Finset.sum_mul]
  simp_rw [Matrix.mul_assoc _ (Y ^ _) B,commute_power hy,← Matrix.mul_assoc _ B,
    Matrix.mul_assoc T _ B,commute_power hx,← Matrix.mul_assoc T B,h,Matrix.mul_assoc]

omit [NeZero N] in
theorem orthogonal_k {ζ : k} (hz : IsPrimitiveRoot ζ N) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    (∑ r ∈ Finset.range N, (ζ^a)⁻¹ ^ r * (ζ^b)^r) = if a = b then (N:k) else 0 := by
  apply (algebraMap k ℂ).injective
  rw [apply_ite (algebraMap k ℂ)]
  simp only [map_sum,map_mul,map_pow,map_inv₀,map_natCast,map_zero]
  exact orthogonal (hz.map_of_injective (algebraMap k ℂ).injective) ha hb

omit [NeZero N] in
theorem row_fourier {z : k} (a : ℕ) (t x y : J → k) (i l : J) :
    fourier N z a (diagonal t) (diagonal x) (diagonal y) i l =
      ((N:k)^2)⁻¹ * (∑ r ∈ Finset.range N, z⁻¹ ^ r * x i ^ r) *
        (∑ s ∈ Finset.range N, (z ^ a)⁻¹ ^ s * y i ^ s) *
        (if i = l then t i else 0) := by
  simp only [fourier,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,diagonal_pow,
    diagonal_mul_diagonal,diagonal_apply,Pi.pow_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  split <;> ring

omit [NeZero N] in
theorem congruence {ζ : k} (hz : IsPrimitiveRoot ζ N) (a : ℕ) (h : U N) :
    (ζ ^ h.val.val) ^ a = ζ ^ (h.val * (a:ZMod N)).val := by
  rw [← pow_mul,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]
  have e := pow_mod_orderOf ζ (h.val.val*a)
  rwa [← hz.eq_orderOf,eq_comm] at e

/-- Gross's eigenbasis on the graded de Rham summand. The other
summands are annihilated by the curve projector. -/
structure Eigenbasis (N : ℕ) (ζ : k) (r : J → ℤ) where
  t : J → k
  x : J → k
  y : J → k
  basis : ∀ i, t i ≠ 0 → ∃ w : Label N, x i = ζ^w.a ∧ y i = ζ^w.b ∧ r i = w.first

variable {ζ : k} {r : J → ℤ}

theorem Eigenbasis.support (B : Eigenbasis N ζ r) (hz : IsPrimitiveRoot ζ N)
    {a : ℕ} (ha : 0 < a) (hl : a+1 < N) (h : U N) (i l : J)
    (he : r i ≠ (atEmbedding ha hl h).first) :
    fourier N (ζ ^ h.val.val) a (diagonal B.t) (diagonal B.x) (diagonal B.y) i l = 0 := by
  rw [row_fourier]
  by_cases ht : B.t i = 0
  · simp [ht]
  obtain ⟨w,hx,hy,hr⟩ := B.basis i ht
  let u := atEmbedding ha hl h
  rw [hx,hy,congruence hz a h,show h.val.val = u.a from rfl,
    show (h.val * (a:ZMod N)).val = u.b from rfl,orthogonal_k hz u.la w.la,orthogonal_k hz u.lb w.lb]
  by_cases e : u.a = w.a
  · have f : u.b ≠ w.b := fun f ↦ he (hr.trans (congrArg Label.first (Label.ext e f).symm))
    rw [ite_eq_right f,mul_zero,zero_mul]
  · rw [ite_eq_right e,mul_zero,zero_mul,zero_mul]

/-- Comparison on a Tate summand and a Fermat summand. Naturality is
only imposed on the two projections and the two rotations. -/
structure Rotations (F : Forms S N) (D : Two.Filtered S.ρ j) where
  T : Matrix S.J S.J k
  X : Matrix S.J S.J k
  Y : Matrix S.J S.J k
  G : Eigenbasis N F.ζ D.r
  projection : T.map embedding * D.B.val = D.B.val * (diagonal G.t).map j
  first : X.map embedding * D.B.val = D.B.val * (diagonal G.x).map j
  second : Y.map embedding * D.B.val = D.B.val * (diagonal G.y).map j
  betti : ∀ a, F.V.E (some a) = fourier N F.ζ a.val T X Y
  tate : Matrix S.J S.J k
  pure : ∀ i l, D.r i ≠ 1 → tate i l = 0
  loop : (F.V.E none).map embedding * D.B.val = D.B.val * tate.map j

def Rotations.graded {F : Forms S N} {D : Two.Filtered S.ρ j}
    (R : Rotations F D) (h : U N) (hj : j (F.ζ ^ h.val.val) = embedding F.ζ) :
    Two.GradedLines D F.V (F.p h) where
  Y
    | none => R.tate
    | some a => fourier N (F.ζ ^ h.val.val) a.val (diagonal R.G.t)
      (diagonal R.G.x) (diagonal R.G.y)
  degrees a i l he := by
    rw [F.indices] at he
    cases a with
    | none => exact R.pure _ _ he
    | some a =>
      obtain ⟨ha,hl⟩ := Finset.mem_Ico.mp a.property
      exact R.G.support F.primitive ha (by omega) h i l he
  natural a := by
    cases a with
    | none => exact R.loop
    | some a =>
      dsimp
      rw [R.betti,base_change,base_change,hj,natural R.projection R.first R.second]

theorem Forms.comparison (F : Forms S N) (B : ∀ j : k →+* Two.C,
    ∃ D : Two.Filtered S.ρ j, Nonempty (Rotations F D)) :
    Two.Comparison S.ρ F.ζ F.V F.p := by
  intro h j hj
  obtain ⟨D,⟨R⟩⟩ := B j
  exact ⟨D,⟨R.graded h hj⟩⟩

end GammaPeriods.Article
