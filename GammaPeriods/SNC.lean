import Mathlib

noncomputable section
namespace GammaPeriods.SNC
variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The order of the factors can be any enumeration of the components. -/
def eps (r : I → Module.End K V) (l : List I) : Module.End K V :=
  (l.map fun i ↦ 1 - r i).prod

variable (r : I → Module.End K V)

theorem cons (i : I) (s : List I) : eps r (i :: s) = (1-r i) * eps r s := rfl

theorem commute (hc : ∀ i j, Commute (r i) (r j)) (i : I) (s : List I) :
    Commute (1-r i) (eps r s) := by
  induction s with
  | nil => exact Commute.one_right _
  | cons j s ih =>
    rw [cons]
    exact Commute.mul_right ((Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right (hc i j))) ih

theorem idem (hc : ∀ i j, Commute (r i) (r j)) (hi : ∀ i, r i * r i = r i) (l : List I) :
    eps r l * eps r l = eps r l := by
  induction l with
  | nil => simp [eps]
  | cons i l ih =>
    rw [cons,← mul_assoc,mul_assoc (1-r i) (eps r l), (commute r hc i l).symm.eq,
      ← mul_assoc,mul_assoc _ (eps r l),ih]
    have h : (1 - r i) * (1 - r i) = 1 - r i := by
      rw [mul_sub,mul_one,sub_mul,one_mul,hi,sub_self,sub_zero]
    rw [h]

theorem kills (hc : ∀ i j, Commute (r i) (r j)) {i : I} {l : List I} (h : i ∈ l)
    {v : V} (hv : r i v = v) : eps r l v = 0 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [cons]
    rcases List.mem_cons.mp h with rfl|h
    · rw [(commute r hc _ _).eq,Module.End.mul_apply,LinearMap.sub_apply,
        Module.End.one_apply,hv,sub_self,map_zero]
    · rw [Module.End.mul_apply,ih h,map_zero]

end GammaPeriods.SNC

noncomputable section
namespace GammaPeriods.SNC
variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem nilpotent {e : Module.End K V} {F : ℕ → Submodule K V} {d : ℕ}
    (start : F 0 = ⊤) (stop : F d = ⊥)
    (step : ∀ n < d, ∀ v ∈ F n, e v ∈ F (n+1)) : e ^ d = 0 := by
  ext v
  have h (n) (hn : n ≤ d) : (e ^ n) v ∈ F n := by
    induction n with
    | zero => rw [start]; trivial
    | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact step n hn _ (ih (by omega))
  have a := h d le_rfl
  rw [stop,Submodule.mem_bot] at a
  exact a

/-- A finite filtration with each successive quotient spanned by classes
fixed by a boundary retraction. -/
structure Boundary (r : I → Module.End K V) (l : List I) where
  hc : ∀ i j, Commute (r i) (r j)
  hi : ∀ i, r i * r i = r i
  d : ℕ
  F : ℕ → Submodule K V
  start : F 0 = ⊤
  stop : F d = ⊥
  stable : ∀ n, ∀ i, ∀ v ∈ F n, r i v ∈ F n
  cover : ∀ n < d, F n ≤ Submodule.span K
    {v | ∃ i ∈ l, v - r i v ∈ F (n+1)}

theorem Boundary.vanish {r : I → Module.End K V} {l : List I} (H : Boundary r l) :
    eps r l = 0 := by
  have hs (n) (s : List I) (v : V) (hv : v ∈ H.F n) : eps r s v ∈ H.F n := by
    induction s with
    | nil => exact hv
    | cons i s ih =>
      rw [cons,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply]
      exact (H.F n).sub_mem ih (H.stable n i _ ih)
  have hn : eps r l ^ H.d = 0 := by
    apply nilpotent H.start H.stop
    intro n h v hv
    apply show Submodule.span K {v | ∃ i ∈ l, v - r i v ∈ H.F (n+1)} ≤
      (H.F (n+1)).comap (eps r l) from ?_ <;> try exact H.cover n h hv
    apply Submodule.span_le.mpr
    rintro x ⟨i,hi,hx⟩
    have he : r i (r i x) = r i x := DFunLike.congr_fun (H.hi i) x
    have ht := hs _ l _ hx
    rw [map_sub,kills r H.hc hi he,sub_zero] at ht
    exact ht
  have he (n : ℕ) : eps r l ^ n * eps r l = eps r l := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,ih,idem r H.hc H.hi]
  simpa only [hn,zero_mul] using (he H.d).symm

end GammaPeriods.SNC

noncomputable section
namespace GammaPeriods.SNC
variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {A B W : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W]

def onRange {e : Module.End K V} {p : Module.End K W}
    (f : V →ₗ[K] W) (h : ∀ v, f (e v) = p (f v)) :
    LinearMap.range e →ₗ[K] LinearMap.range p :=
  (f.comp e.range.subtype).codRestrict p.range (by
    rintro ⟨x,y,rfl⟩
    exact ⟨f y,(h y).symm⟩)

/-- Exactness A → V → W → B, with the outer projectors zero. -/
theorem onRange_bijective {e : Module.End K V} {p : Module.End K W}
    (f : V →ₗ[K] W) (h : ∀ v, f (e v) = p (f v))
    (he : e * e = e) (hp : p * p = p)
    (a : A →ₗ[K] V) (b : W →ₗ[K] B)
    (ha : Function.Exact a f) (hb : Function.Exact f b)
    (ea : ∀ x, e (a x) = 0) (pb : ∀ y, b (p y) = 0) :
    Function.Bijective (onRange f h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y,rfl⟩ hx
    have hz : f (e y) = 0 := congrArg Subtype.val hx
    obtain ⟨u,hu⟩ := (ha _).mp hz
    apply Subtype.ext
    change e y = 0
    exact (DFunLike.congr_fun he y).symm.trans (by rw [Module.End.mul_apply,← hu]; exact ea u)
  · rintro ⟨x,y,rfl⟩
    obtain ⟨u,hu⟩ := (hb _).mp (pb y)
    refine ⟨⟨e u, u,rfl⟩,Subtype.ext ?_⟩
    change f (e u) = p y
    rw [h,hu]
    exact DFunLike.congr_fun hp y

end GammaPeriods.SNC

noncomputable section
namespace GammaPeriods.SNC
variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {A B W : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W]


/-- The first comparison in Lemma 3.1, on the projected summands. -/
def pairEquiv {l : List I} {ra : I → Module.End K A} {rb : I → Module.End K B}
    (Ha : Boundary ra l) (Hb : Boundary rb l)
    {e : Module.End K V} {p : Module.End K W}
    (f : V →ₗ[K] W) (h : ∀ v, f (e v) = p (f v))
    (he : e * e = e) (hp : p * p = p)
    (a : A →ₗ[K] V) (b : W →ₗ[K] B)
    (ha : Function.Exact a f) (hb : Function.Exact f b)
    (ea : ∀ x, e (a x) = a (eps ra l x)) (pb : ∀ y, b (p y) = eps rb l (b y)) :
    LinearMap.range e ≃ₗ[K] LinearMap.range p :=
  LinearEquiv.ofBijective (onRange f h) (onRange_bijective f h he hp a b ha hb
    (by simp [ea,Ha.vanish]) (by simp [pb,Hb.vanish]))

end GammaPeriods.SNC
