import GammaPeriods.Motion

noncomputable section
namespace GammaPeriods.Descent
open AddMonoidAlgebra
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The polynomial subalgebra of the Laurent algebra. -/
def poly (I : Type) : Subalgebra k (Laurent ℂ (I → ℤ)) :=
  (mapDomainAlgHom k ℂ (AddSubmonoid.nonneg (I → ℤ)).subtype).range

omit [DecidableEq I] [Fintype I] in
theorem poly_support {p : Laurent ℂ (I → ℤ)} (hp : p ∈ poly I) :
    ∀ w ∈ p.coeff.support, 0 ≤ w := by
  classical
  obtain ⟨x,rfl⟩ := hp
  intro w hw
  change w ∈ (mapDomain (AddSubmonoid.nonneg (I → ℤ)).subtype x).coeff.support at hw
  rw [coeff_mapDomain] at hw
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact a.property

def coord (i : I) : Laurent ℂ (I → ℤ) := single (Pi.single i 1) 1

omit [Fintype I] in
theorem coord_mem (i : I) : coord i ∈ poly I := by
  have h : Pi.single i (1 : ℤ) ∈ AddSubmonoid.nonneg (I → ℤ) := by
    intro j
    by_cases e : j = i
    · subst j; simp
    · simp [e]
  exact ⟨single ⟨_,h⟩ 1,mapDomain_single⟩

theorem eval_coord (t : Torus I) (i : I) : evalT t (coord i) = (t i : ℂ) := by
  rw [coord,evalT_single,one_mul]
  change (∏ j, (t j : ℂ) ^ ((Pi.single i 1 : I → ℤ) j)) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

omit [DecidableEq I] in
theorem eval_one (p : Laurent ℂ (I → ℤ)) : evalT 1 p = atOne k p := by
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v x p _ _ ih => simp [ih]

omit [DecidableEq I] in
theorem eval_const (t : Torus I) (x : ℂ) :
    evalT t (algebraMap ℂ (Laurent ℂ (I → ℤ)) x) = x :=
  (lift ℂ ℂ _ (torusPoint t)).commutes x

omit [DecidableEq I] [Fintype I] in
theorem const_mem (x : ℂ) : algebraMap ℂ (Laurent ℂ (I → ℤ)) x ∈ poly I := by
  refine ⟨single 0 x,?_⟩
  exact mapDomain_single

theorem eval_poly (t : Torus I) (i : I) (p : Polynomial ℂ) :
    evalT t (Polynomial.aeval (coord i) p) = p.eval (t i : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add,a,b,Polynomial.eval_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,eval_coord,eval_const]
    simp

omit [Fintype I] in
theorem poly_mem (i : I) (p : Polynomial ℂ) : Polynomial.aeval (coord i) p ∈ poly I := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add]; exact (poly I).add_mem a b
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    exact (poly I).mul_mem (const_mem _) ((poly I).pow_mem (coord_mem _) _)

end GammaPeriods.Descent

noncomputable section
namespace GammaPeriods.Descent
variable {I J : Type} [Fintype I] [DecidableEq I]

def Regular (f : Torus I → ℂ) : Prop :=
  ∃ p : Laurent ℂ (I → ℤ), p ∈ poly I ∧ ∀ t, evalT t p = f t

namespace Regular
variable {f g : Torus I → ℂ}

omit [DecidableEq I] in
theorem const (z : ℂ) : Regular (fun _ : Torus I ↦ z) :=
  ⟨_,const_mem z,fun t ↦ eval_const t z⟩

theorem variable_poly (i : I) (p : Polynomial ℂ) :
    Regular (fun t : Torus I ↦ p.eval (t i : ℂ)) :=
  ⟨_,poly_mem i p,fun t ↦ eval_poly t i p⟩

omit [DecidableEq I] in
theorem mul (h : Regular f) (e : Regular g) : Regular (fun t ↦ f t * g t) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,e⟩ := e
  exact ⟨_,(poly I).mul_mem hp hq,fun t ↦ by rw [map_mul,h,e]⟩

omit [DecidableEq I] in
theorem add (h : Regular f) (e : Regular g) : Regular (fun t ↦ f t + g t) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,e⟩ := e
  exact ⟨_,(poly I).add_mem hp hq,fun t ↦ by rw [map_add,h,e]⟩

omit [DecidableEq I] in
theorem sum (s : Finset J) (f : J → Torus I → ℂ) (h : ∀ j, Regular (f j)) :
    Regular (fun t ↦ ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

omit [DecidableEq I] in
theorem aeval (p : MvPolynomial J k) (f : J → Torus I → ℂ) (h : ∀ j, Regular (f j)) :
    Regular (fun t ↦ MvPolynomial.aeval (fun j ↦ f j t) p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp only [MvPolynomial.aeval_C]; exact const _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p j a => simp only [map_mul,MvPolynomial.aeval_X]; exact a.mul (h j)

end Regular
end GammaPeriods.Descent

noncomputable section
namespace GammaPeriods
open Descent MvPolynomial

abbrev entries {J : Type} (M : Matrix J J ℂ) (i : J × J) := M i.1 i.2

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Products are ordered. We only use commutativity after restricting to a line. -/
def ordered (lam : I → ℂˣ → Matrix J J ℂ) (s : List I) (t : Torus I) :=
  (s.map fun i ↦ lam i (t i)).prod

omit [Fintype I] [DecidableEq I] in
theorem ordered_one (lam : I → ℂˣ → Matrix J J ℂ) (h : ∀ i, lam i 1 = 1) (s : List I) :
    ordered lam s 1 = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [ordered] at *; simp [h]

omit [Fintype I] [DecidableEq I] in
theorem ordered_mem (lam : I → ℂˣ → Matrix J J ℂ)
    (G : Submonoid (Matrix J J ℂ)) (h : ∀ i t, lam i t ∈ G) (s : List I) (t : Torus I) :
    ordered lam s t ∈ G := by
  induction s with
  | nil => exact G.one_mem
  | cons i s ih => exact G.mul_mem (h i _) ih

theorem ordered_regular (lam : I → ℂˣ → Matrix J J ℂ)
    (h : ∀ i j l, ∃ p : Polynomial ℂ, ∀ z : ℂˣ, p.eval (z : ℂ) = lam i z j l)
    (s : List I) (M : Matrix J J ℂ) (j l : J) :
    Descent.Regular (fun t ↦ (ordered lam s t * M) j l) := by
  induction s generalizing j with
  | nil =>
    simp only [ordered,List.map_nil,List.prod_nil,one_mul]
    exact Regular.const _
  | cons i s ih =>
    have e (t : Torus I) : ordered lam (i::s) t = lam i (t i) * ordered lam s t := rfl
    simp only [e,mul_assoc]
    apply Regular.sum Finset.univ (fun a t ↦ lam i (t i) j a * (ordered lam s t * M) a l)
    intro a
    obtain ⟨p,hp⟩ := h i j a
    apply Regular.mul _ (ih a)
    simpa only [hp] using Regular.variable_poly i p

theorem ordered_scale (lam : I → ℂˣ → Matrix J J ℂ) (G : Submonoid (Matrix J J ℂ))
    (h : ∀ i t, lam i t ∈ G)
    (w : I → ℤ) (f : Matrix J J ℂ → ℂ)
    (scale : ∀ i (t : ℂˣ) g, g ∈ G → f (lam i t * g) = f g * (t : ℂ) ^ w i)
    (t : Torus I) :
    f (ordered lam Finset.univ.toList t) = f 1 * Descent.monomial w t := by
  have e (s : List I) :
      f (ordered lam s t) = f 1 * (s.map (fun i ↦ (t i : ℂ) ^ w i)).prod := by
    induction s with
    | nil => simp [ordered]
    | cons i s ih =>
      change f (lam i (t i) * ordered lam s t) = _
      rw [scale i _ _ (ordered_mem lam G h s t),ih,List.map_cons,List.prod_cons]
      ring
  rw [e,← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial GammaPeriods.Specialization

/-- Pulling (O) through polynomial coordinates and nonvanishing denominators. -/
theorem Preserves.fractions {I J : Type} {a b : I → ℂ} {x y : J → ℂ}
    (h : Preserves k a b) (p q : J → MvPolynomial I k)
    (hx : ∀ j, x j * aeval a (q j) = aeval a (p j))
    (hy : ∀ j, y j * aeval b (q j) = aeval b (p j))
    (hn : ∀ j, aeval b (q j) ≠ 0) : Preserves k x y := by
  obtain ⟨f,hf⟩ := h.exists_map
  apply At.preserves (f := f)
  intro j
  refine ⟨(aeval a).rangeRestrict (p j),(aeval a).rangeRestrict (q j),
    by rw [hf]; exact hn j,hx j,?_⟩
  rw [hf,hf]
  exact hy j

/-- Comparison systems in absolute Betti coordinates. -/
structure Absolute where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  M : Matrix J J ℂ
  G : Submonoid (Matrix J J ℂ)

attribute [instance] Absolute.fin Absolute.dec

def Absolute.O (A : Absolute) : Prop := ∀ g ∈ A.G, Preserves k (entries A.M) (entries (g * A.M))

/-- A regular projection on the absolute orbit, including division by Tate
factors. The relation between absolute and relative actions is equivariance. -/
structure Projection (A : Absolute) (J : Type) [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (G : Submonoid (Matrix J J ℂ)) where
  act : A.G →* G
  onto : Function.Surjective act
  numerator : J × J → MvPolynomial (A.J × A.J) k
  denominator : J × J → MvPolynomial (A.J × A.J) k
  nz : ∀ g : A.G, ∀ i, aeval (entries (g.val * A.M)) (denominator i) ≠ 0
  project : ∀ g : A.G, ∀ i,
    entries ((act g).val * M) i * aeval (entries (g.val * A.M)) (denominator i) =
      aeval (entries (g.val * A.M)) (numerator i)

theorem Projection.relative {A : Absolute} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} {G : Submonoid (Matrix J J ℂ)}
    (p : Projection A J M G) (O : A.O) :
    ∀ g ∈ G, Preserves k (entries M) (entries (g * M)) := by
  intro g hg
  obtain ⟨u,hu⟩ := p.onto ⟨g,hg⟩
  apply (O u.val u.property).fractions p.numerator p.denominator _ _ (p.nz u)
  · simpa using p.project 1
  · simpa [hu] using p.project u

end GammaPeriods

noncomputable section
namespace GammaPeriods.Weights
open MvPolynomial Descent
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {P : Subalgebra k ℂ} {L : Lines N}

/-- Geometric data used for two periods and a family of CM lines. -/
structure Presentation (F : Family P L) (x : Bool → ℂ) where
  A : Absolute
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  M : Matrix J J ℂ
  G : Submonoid (Matrix J J ℂ)
  proj : Projection A J M G
  X : Bool → MvPolynomial (J × J) k
  Y : Types N → MvPolynomial (J × J) k
  periods : ∀ i, aeval (entries M) (X i) = x i
  lines : ∀ i, aeval (entries M) (Y i) = F.period i
  lam : U N → ℂˣ →* Matrix J J ℂ
  target : ∀ h t, lam h t ∈ G
  polynomial : ∀ h i j, ∃ p : Polynomial ℂ, ∀ t : ℂˣ, p.eval (t : ℂ) = lam h t i j
  eigen : ∀ v h (t : ℂˣ) g, g ∈ G →
    aeval (entries (lam h t * g * M)) (Y v) =
    aeval (entries (g * M)) (Y v) * (t : ℂ) ^ v.val.val h

attribute [instance] Presentation.fin Presentation.dec

theorem Presentation.motion {F : Family P L} {x : Bool → ℂ} (S : Presentation F x)
    (O : S.A.O) :
    ∃ b : Bool → Laurent ℂ (U N → ℤ),
    (∀ i, atOne k (b i) = x i) ∧ (∀ i w, w ∈ (b i).coeff.support → w ∈ positive N) ∧
    ∀ t, Preserves k (Sum.elim x F.period) (Sum.elim (fun i ↦ evalT t (b i)) (F.moved t)) := by
  let l := fun h ↦ ⇑(S.lam h)
  let s := (Finset.univ : Finset (U N)).toList
  let g := ordered l s
  let z := fun t ↦ entries (g t * S.M)
  have hg : g 1 = 1 := ordered_one l (fun h ↦ map_one (S.lam h)) s
  have h (i) : Descent.Regular (fun t ↦ aeval (z t) (S.X i)) :=
    Regular.aeval _ (fun j t ↦ z t j) (fun j ↦ ordered_regular l S.polynomial s S.M j.1 j.2)
  choose b hb he using h
  refine ⟨b,fun i ↦ ?_,fun i ↦ poly_support (hb i),fun t ↦ ?_⟩
  · rw [← eval_one,he]
    simp only [z,hg,one_mul,S.periods]
  · have ht := S.proj.relative O (g t) (ordered_mem l S.G S.target s t)
    let p := Sum.elim S.X S.Y
    apply ht.fractions p (fun _ ↦ 1)
    · rintro (i|v) <;> simp [p,S.periods,S.lines]
    · rintro (i|v)
      · simp [p,he,z]
      · have hv := ordered_scale l S.G S.target v.val.val
          (fun a ↦ aeval (entries (a * S.M)) (S.Y v)) (S.eigen v) t
        simp only [one_mul,S.lines] at hv
        simp only [p,Sum.elim_inr,map_one,mul_one]
        exact hv.symm
    · simp

/-- The family of absolute comparison systems under consideration. -/
structure Geometry (P : Subalgebra k ℂ) where
  allowed : Absolute → Prop
  present : ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], ∃ L : Lines N, ∃ F : Family P L,
    ∀ x : Bool → ℂ, (∀ i, x i ∈ P) → ∃ S : Presentation F x, allowed S.A

namespace Geometry
variable (C : Geometry P)

def Orbit : Prop := ∀ A, C.allowed A → A.O

theorem systems (O : C.Orbit) : Systems P := by
  intro n hn hn'
  obtain ⟨L,F,h⟩ := C.present n
  refine ⟨L,F,fun x hx ↦ ?_⟩
  obtain ⟨S,hs⟩ := h x hx
  exact S.motion (O _ hs)

theorem first (O : C.Orbit) : First P := (C.systems O).first

theorem second (O : C.Orbit) (N : ℕ) [NeZero N] [Fact (2 < N)] :
    (∃ c : Char N, Main P c) ∧ Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := (C.systems O).second N

end Geometry
end GammaPeriods.Weights
