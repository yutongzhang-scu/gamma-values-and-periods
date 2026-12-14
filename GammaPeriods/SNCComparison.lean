import GammaPeriods.SNC
import GammaPeriods.LocalModel

noncomputable section
namespace GammaPeriods.SNC
open Matrix
variable {I K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Homotopy of pairs to a map into the boundary. We retain the factors
on which the normal-crossing model makes no change. -/
def Negligible {X : Type} [TopologicalSpace X] (b : X → Prop) : Prop :=
  ∃ H : unitInterval × X → X, Continuous H ∧
    (∀ t x, b x → b (H (t,x))) ∧ (∀ x, b (H (0,x))) ∧ ∀ x, H (1,x) = x

theorem contractiblePair [Nonempty I] (ρ : I → ℝ) (o : Bool)
    (Y : Type) [TopologicalSpace Y] :
    Negligible (fun x : Model ρ o × Y ↦ boundary x.1) := by
  refine ⟨fun z ↦ (shrink z.1 z.2.1,z.2.2),?_,fun t x h ↦ preserves t h,
    fun x ↦ lands x.1, fun x ↦ Prod.ext (full x.1) rfl⟩
  exact (continuous_shrink.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    continuous_snd.snd

/-- Local comparison data. The stalk criterion and homotopy invariance
are external cohomology facts, applied here to two concrete pairs. -/
structure Stalks {W : Type} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) where
  P : Type
  normal : P → Type
  [nonempty : ∀ p, Nonempty (normal p)]
  radius : ∀ p, normal p → ℝ
  Y : P → Type
  [top : ∀ p, TopologicalSpace (Y p)]
  localGroup : P → Bool → Type
  homotopy : ∀ p o, Negligible (fun x : Model (radius p) o × Y p ↦ boundary x.1) →
    Subsingleton (localGroup p o)
  criterion : (∀ p o, Subsingleton (localGroup p o)) → Function.Bijective f

attribute [instance] Stalks.nonempty Stalks.top

theorem Stalks.iso {W : Type} [AddCommGroup W] [Module K W] {f : V →ₗ[K] W}
    (S : Stalks f) : Function.Bijective f :=
  S.criterion fun p o ↦ S.homotopy p o (contractiblePair _ _ _)

/-- A subquotient description of each associated graded group in terms
of the first page. Any vector surviving to the last page lifts to Z.
Restricting a boundary retraction to a stratum removes one cross factor. -/
structure Cover (r : I → Module.End K V) (l : List I) where
  hc : ∀ i j, Commute (r i) (r j)
  hi : ∀ i, r i * r i = r i
  d : ℕ
  F : ℕ → Submodule K V
  start : F 0 = ⊤
  stop : F d = ⊥
  stable : ∀ n, ∀ i, ∀ v ∈ F n, r i v ∈ F n
  W : Type
  [add : AddCommGroup W]
  [mod : Module K W]
  e : I → Module.End K W
  commute : ∀ i j, Commute (e i) (e j)
  basis : Set W
  span : Submodule.span K basis = ⊤
  strata : ∀ w ∈ basis, ∃ i ∈ l, (ContinuousMap.id Cross).Homotopic
    (ContinuousMap.const Cross base) → e i w = w
  Z : ℕ → Submodule K W
  invariant : ∀ n i w, w ∈ Z n → e i w ∈ Z n
  proj : ℕ → W →ₗ[K] V
  lift : ∀ n < d, ∀ v ∈ F n, ∃ w ∈ Z n, v - proj n w ∈ F (n+1)
  equivariant : ∀ n < d, ∀ i w, w ∈ Z n → r i (proj n w) - proj n (e i w) ∈ F (n+1)

attribute [instance] Cover.add Cover.mod

namespace Cover
variable {r : I → Module.End K V} {l : List I} (H : Cover r l)

theorem firstPage (w : H.W) : eps H.e l w = 0 := by
  apply LinearMap.mem_ker.mp
  suffices Submodule.span K H.basis ≤ LinearMap.ker (eps H.e l) from
    this (by rw [H.span]; trivial)
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i,hi,h⟩ := H.strata x hx
  exact LinearMap.mem_ker.mpr (kills _ H.commute hi (h ⟨retract⟩))

theorem lower {n} (hn : n < H.d) (s : List I) {v w} (hw : w ∈ H.Z n)
    (hv : v - H.proj n w ∈ H.F (n+1)) :
    eps r s v - H.proj n (eps H.e s w) ∈ H.F (n+1) ∧ eps H.e s w ∈ H.Z n := by
  induction s with
  | nil => exact ⟨hv,hw⟩
  | cons i s ih =>
    rw [cons,cons,Module.End.mul_apply,Module.End.mul_apply,LinearMap.sub_apply,
      LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,map_sub]
    refine ⟨?_, (H.Z n).sub_mem ih.2 (H.invariant n i _ ih.2)⟩
    have h := (H.F (n+1)).sub_mem ih.1 ((H.F (n+1)).add_mem
      (H.stable _ i _ ih.1) (H.equivariant n hn i _ ih.2))
    rw [map_sub,sub_add_sub_cancel] at h
    convert h using 1
    abel

include H in
theorem vanish : eps r l = 0 := by
  have hn : eps r l ^ H.d = 0 := by
    apply nilpotent H.start H.stop
    intro n hn v hv
    obtain ⟨w,hw,h⟩ := H.lift n hn v hv
    simpa only [H.firstPage,map_zero,sub_zero] using (H.lower hn l hw h).1
  have he (n : ℕ) : eps r l ^ n * eps r l = eps r l := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,ih,idem r H.hc H.hi]
  simpa only [hn,zero_mul] using (he H.d).symm

end Cover

/-- Künneth decomposition by the subset of torus factors in degree one.
Components are supplied as subspaces of the open-chart cohomology. -/
structure Kunneth (r : I → Module.End K V) (l : List I)
    (W : Type) [AddCommGroup W] [Module K W] where
  pieces : Set I → Submodule K V
  sum : (⨆ s, pieces s) = ⊤
  action : ∀ s, ∀ x ∈ pieces s, ∀ i, (i ∈ s → r i x = 0) ∧ (i ∉ s → r i x = x)
  commute : ∀ i j, Commute (r i) (r j)
  all : ∀ i, i ∈ l
  top : W ≃ₗ[K] pieces Set.univ

variable {r : I → Module.End K V} {l : List I} {W : Type} [AddCommGroup W] [Module K W]

namespace Kunneth
variable (H : Kunneth r l W)

theorem keep {x} (hx : x ∈ H.pieces Set.univ) (s : List I) : eps r s x = x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cons,Module.End.mul_apply,ih,LinearMap.sub_apply,Module.End.one_apply,
      (H.action _ x hx i).1 (Set.mem_univ i),sub_zero]

theorem image : LinearMap.range (eps r l) = H.pieces Set.univ := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have hx : x ∈ ⨆ s, H.pieces s := by rw [H.sum]; trivial
    refine Submodule.iSup_induction _ (motive := fun x ↦ eps r l x ∈ H.pieces Set.univ)
      hx ?_ (by simp) (fun x y a b ↦ by rw [map_add]; exact Submodule.add_mem _ a b)
    intro s v hv
    by_cases e : s = Set.univ
    · subst s
      rwa [H.keep hv]
    obtain ⟨i,hi⟩ : ∃ i, i ∉ s := not_forall.mp (mt Set.eq_univ_of_forall e)
    rw [kills _ H.commute (H.all i) ((H.action _ _ hv i).2 hi)]
    exact Submodule.zero_mem _
  · exact fun x hx ↦ ⟨x,H.keep hx l⟩

def selected : W ≃ₗ[K] LinearMap.range (eps r l) :=
  H.top.trans (LinearEquiv.ofEq _ _ H.image.symm)

end Kunneth

theorem onRange_iso {e : Module.End K V} {p : Module.End K W}
    {f : V →ₗ[K] W} (hf : Function.Bijective f) (h : ∀ v, f (e v) = p (f v)) :
    Function.Bijective (onRange f h) := by
  constructor
  · exact fun _ _ he ↦ Subtype.ext (hf.1 (congrArg Subtype.val he))
  · rintro ⟨_,y,rfl⟩
    obtain ⟨v,rfl⟩ := hf.2 y
    exact ⟨⟨e v,v,rfl⟩,Subtype.ext (h v)⟩

/-- Betti data of the exact sequence and restriction square of one
normal-crossing pair. W is the twisted relative group. -/
structure Diagram (K W : Type) [Field K] [AddCommGroup W] [Module K W] where
  b : ℕ
  l : List (Fin b)
  A : Type
  B : Type
  R : Type
  V : Type
  O : Type
  [a₁ : AddCommGroup A]
  [a₂ : Module K A]
  [b₁ : AddCommGroup B]
  [b₂ : Module K B]
  [r₁ : AddCommGroup R]
  [r₂ : Module K R]
  [v₁ : AddCommGroup V]
  [v₂ : Module K V]
  [o₁ : AddCommGroup O]
  [o₂ : Module K O]
  left : Fin b → Module.End K A
  right : Fin b → Module.End K B
  prev : Cover left l
  next : Cover right l
  pair : Fin b → Module.End K V
  abs : Fin b → Module.End K R
  chart : Fin b → Module.End K O
  comV : ∀ i j, Commute (pair i) (pair j)
  comR : ∀ i j, Commute (abs i) (abs j)
  idemV : ∀ i, pair i * pair i = pair i
  idemR : ∀ i, abs i * abs i = abs i
  a : A →ₗ[K] V
  f : V →ₗ[K] R
  g : V →ₗ[K] O
  c : R →ₗ[K] B
  exact₁ : Function.Exact a f
  exact₂ : Function.Exact f c
  ha : ∀ x, eps pair l (a x) = a (eps left l x)
  hf : ∀ x, f (eps pair l x) = eps abs l (f x)
  hg : ∀ x, g (eps pair l x) = eps chart l (g x)
  hc : ∀ x, c (eps abs l x) = eps right l (c x)
  stalks : Stalks g
  kunneth : Kunneth chart l W

attribute [instance] Diagram.a₁ Diagram.a₂ Diagram.b₁ Diagram.b₂ Diagram.r₁ Diagram.r₂
  Diagram.v₁ Diagram.v₂ Diagram.o₁ Diagram.o₂

namespace Diagram
variable {W : Type} [AddCommGroup W] [Module K W] (D : Diagram K W)

def first : LinearMap.range (eps D.pair D.l) ≃ₗ[K] LinearMap.range (eps D.abs D.l) :=
  LinearEquiv.ofBijective (onRange D.f D.hf) (onRange_bijective D.f D.hf
    (idem _ D.comV D.idemV _) (idem _ D.comR D.idemR _) D.a D.c D.exact₁ D.exact₂
    (by simp [D.ha,D.prev.vanish]) (by simp [D.hc,D.next.vanish]))

def second : LinearMap.range (eps D.pair D.l) ≃ₗ[K] LinearMap.range (eps D.chart D.l) :=
  LinearEquiv.ofBijective _ (onRange_iso D.stalks.iso D.hg)

/-- H^a(X,D)(-b) ≃ ε H^(a+b)(R). -/
def reduction : W ≃ₗ[K] LinearMap.range (eps D.abs D.l) :=
  D.kunneth.selected.trans (D.second.symm.trans D.first)

theorem commutes (w : W) :
    ∃ v : LinearMap.range (eps D.pair D.l),
      D.g v = D.kunneth.selected w ∧ D.f v = D.reduction w := by
  refine ⟨D.second.symm (D.kunneth.selected w),?_,rfl⟩
  exact congrArg Subtype.val (D.second.apply_symm_apply (D.kunneth.selected w))

end Diagram

end GammaPeriods.SNC
