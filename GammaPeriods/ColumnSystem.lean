import GammaPeriods.Semilinear

noncomputable section
namespace GammaPeriods
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Affine closure in the space of all matrices, allowing singular specializations. -/
def InHull (G : Submonoid (Matrix J J ℂ)) (M : Matrix J J ℂ) : Prop :=
  ∀ p : MvPolynomial (J × J) ℂ, (∀ g ∈ G, aeval (entries g) p = 0) →
    aeval (entries M) p = 0

namespace InHull
variable {G : Submonoid (Matrix J J ℂ)} {M N : Matrix J J ℂ}

theorem of_mem (h : M ∈ G) : InHull G M := fun _ hp ↦ hp M h

theorem left (h : InHull G M) (p : MvPolynomial (J × J) ℂ)
    (hp : ∀ g ∈ G, aeval (entries (N * g)) p = 0) : aeval (entries (N * M)) p = 0 := by
  let y (i : J × J) : MvPolynomial (J × J) ℂ := ∑ j, C (N i.1 j) * X (j,i.2)
  have e (g : Matrix J J ℂ) : aeval (entries g) (aeval y p) = aeval (entries (N*g)) p := by
    rw [← AlgHom.comp_apply,comp_aeval]
    simp [y,entries]
    rfl
  rw [← e]
  exact h _ fun g hg ↦ (e g).trans (hp g hg)

theorem right (h : InHull G M) (p : MvPolynomial (J × J) ℂ)
    (hp : ∀ g ∈ G, aeval (entries (g * N)) p = 0) : aeval (entries (M * N)) p = 0 := by
  let y (i : J × J) : MvPolynomial (J × J) ℂ := ∑ j, X (i.1,j) * C (N j i.2)
  have e (g : Matrix J J ℂ) : aeval (entries g) (aeval y p) = aeval (entries (g*N)) p := by
    rw [← AlgHom.comp_apply,comp_aeval]
    simp [y,entries]
    rfl
  rw [← e]
  exact h _ fun g hg ↦ (e g).trans (hp g hg)

theorem mul (h : InHull G M) (h' : InHull G N) : InHull G (M*N) := by
  intro p hp
  exact h.right p fun g hg ↦ h'.left p fun a ha ↦ hp _ (G.mul_mem hg ha)

theorem relative (h : InHull G M)
    (H : ∀ g ∈ G, Preserves k (entries N) (entries (g*N))) :
    Preserves k (entries N) (entries (M*N)) := by
  intro p hp
  have e (g : Matrix J J ℂ) :
      aeval (entries g) (MvPolynomial.map (algebraMap k ℂ) p) = aeval (entries g) p := by
    rw [aeval_def,eval₂_map,aeval_def]
    simp
  rw [← e]
  exact h.right _ fun g hg ↦ (e _).trans (H _ hg p hp)

end InHull

open Transport Descent

theorem Transport.Twists.hull {Γ L : Type} [Monoid Γ] [Field L]
    (T : Transport.Twists Γ L) (D : Split J L) (ρ : Γ → Matrix J J L)
    (h : T.Diagonalizes D ρ) (e : L ≃+* ℂ)
    {G : Submonoid (Matrix J J ℂ)}
    (hm : ∀ g, InHull G ((ρ g).map e)) (t : ℂˣ) : InHull G ((D.complex e).act t) := by
  intro p hp
  have a := (T.polynomial D ρ h (MvPolynomial.map e.symm.toRingHom p)).vanish
    (fun g ↦ by rw [pull,hm g p hp,map_zero]) (e.symm t)
  rwa [pull,D.transport,map_eq_zero_iff _ e.symm.injective] at a

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem ordered_hull (D : I → Grading J) {G : Submonoid (Matrix J J ℂ)}
    (h : ∀ i t, InHull G ((D i).act t)) (s : List I) (t : Torus I) :
    InHull G (ordered (fun i ↦ ⇑(D i).act) s t) := by
  induction s with
  | nil => exact InHull.of_mem G.one_mem
  | cons i s ih => exact (h i _).mul ih

theorem ordered_vector (D : I → Grading J) (w : I → ℤ) (v : J → ℂ)
    (h : ∀ i, (D i).homogeneous v (w i)) (t : Torus I) :
    ordered (fun i ↦ ⇑(D i).act) Finset.univ.toList t *ᵥ v = monomial w t • v := by
  have e (s : List I) : ordered (fun i ↦ ⇑(D i).act) s t *ᵥ v =
      (s.map (fun i ↦ (t i : ℂ) ^ w i)).prod • v := by
    induction s with
    | nil => simp [ordered]
    | cons i s ih =>
      change ((D i).act (t i) * ordered (fun i ↦ ⇑(D i).act) s t) *ᵥ v = _
      rw [← mulVec_mulVec,ih,mulVec_smul,(D i).scale (h i),smul_smul,mul_comm,
        List.map_cons,List.prod_cons]
  rw [e,← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]
open Descent

/-- The comparison column may itself have complex coordinates.
Only the vector used to extract a period and the functional must be algebraic. -/
structure PureColumn {I : Type} (M : Matrix J J ℂ) (D : I → Grading J)
    (w : I → ℤ) (x : ℂ) where
  a : Pairing J
  value : a.read (a.vector M) = x
  pure : ∀ i, (D i).homogeneous (a.vector M) (w i)

namespace PureColumn
variable {I : Type} [Fintype I] [DecidableEq I]
variable {M : Matrix J J ℂ} {D : I → Grading J} {w : I → ℤ} {x : ℂ}
    (P : PureColumn M D w x)

omit [Fintype I] [DecidableEq I] in
theorem eval : aeval (entries M) P.a.poly = x := (P.a.eval _).trans P.value

theorem ordered_eval (t : Torus I) :
    aeval (entries (ordered (fun i ↦ ⇑(D i).act) Finset.univ.toList t * M)) P.a.poly =
      x * monomial w t := by
  have e (b : Matrix J J ℂ) : P.a.vector (b*M) = b *ᵥ P.a.vector M :=
    (mulVec_mulVec _ _ _).symm
  rw [Pairing.eval,e,ordered_vector D w _ P.pure,Pairing.read_smul,P.value]

end PureColumn


/-- Finitely many selected eigenlines and two periods in one system. -/
structure ColumnSystem {I R : Type} (x : Bool → ℂ) (y : R → ℂ) (w : R → I → ℤ) where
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
  target : ∀ i t, InHull G ((grading i).act t)
  lines : ∀ r, PureColumn M grading (w r) (y r)

attribute [instance] ColumnSystem.fin ColumnSystem.dec

namespace ColumnSystem
variable {I R : Type} [Fintype I] [DecidableEq I] {x : Bool → ℂ} {y : R → ℂ} {w : R → I → ℤ}

theorem motion (S : ColumnSystem x y w) (O : S.A.O) :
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
  · have ht := (ordered_hull S.grading S.target s t).relative (S.proj.relative O)
    let p := Sum.elim S.X (fun r ↦ (S.lines r).a.poly)
    apply ht.fractions p (fun _ ↦ 1)
    · rintro (i|v) <;> simp [p,S.periods,PureColumn.eval]
    · rintro (i|v)
      · simp [p,he,z,g,l]
      · simp only [p,Sum.elim_inr,map_one,mul_one]
        exact ((S.lines v).ordered_eval t).symm
    · simp

end ColumnSystem

end GammaPeriods
