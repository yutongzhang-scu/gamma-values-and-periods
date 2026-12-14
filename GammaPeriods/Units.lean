import GammaPeriods.Relations
import GammaPeriods.Radical

noncomputable section
namespace GammaPeriods
open MvPolynomial

theorem constant_factor {p q : Polynomial ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → p.eval t * q.eval t = 1) : p.eval 1 = p.eval 0 := by
  have e : p*q = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    intro t ht
    simp only [Set.mem_ofPred_eq,Polynomial.eval_mul,Polynomial.eval_one]
    exact h t ht
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨q,e⟩)
  rw [← ha,Polynomial.eval_C,Polynomial.eval_C]

variable {ι G : Type}

theorem eval_at (β : ι → G → ℂ) (p : MvPolynomial ι k) (g : G) :
    aeval β p g = aeval (fun i ↦ β i g) p := by
  change ((Pi.evalAlgHom k (fun _ : G ↦ ℂ) g).comp (aeval β)) p = _
  rw [comp_aeval]; rfl

theorem eval_path (β : ι → Polynomial ℂ) (p : MvPolynomial ι k) (t : ℂ) :
    (aeval β p).eval t = aeval (fun i ↦ (β i).eval t) p := by
  change (((Polynomial.aeval t).restrictScalars k).comp (aeval β)) p = _
  rw [comp_aeval]; rfl

/-- A polynomial extension of the translated cocharacter to the affine line.
The group need not fix the positive-weight summands at zero. -/
structure Contraction (β : ι → G → ℂ) where
  origin : ι → ℂ
  path : G → ι → Polynomial ℂ
  start : ∀ g i, (path g i).eval 1 = β i g
  stop : ∀ g i, (path g i).eval 0 = origin i
  orbit : ∀ g, ∀ t : ℂ, t ≠ 0 → ∃ g', ∀ i, (path g i).eval t = β i g'

theorem Contraction.constant {β : ι → G → ℂ} (C : Contraction β)
    (p q : MvPolynomial ι k) (h : ∀ g, aeval β p g * aeval β q g = 1) (g : G) :
    aeval β p g = aeval C.origin p := by
  have e : (aeval (C.path g) p).eval 1 = (aeval (C.path g) p).eval 0 := by
    apply constant_factor (q := aeval (C.path g) q)
    intro t ht
    obtain ⟨g',h'⟩ := C.orbit g t ht
    simp only [eval_path,h']
    simpa only [eval_at] using h g'
  simpa only [eval_at,eval_path,C.start,C.stop] using e

end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial

/-- Finite comparison data in the units argument. The first family may include
absolute coordinates. The second family consists only of effective coordinates.
The latter are selected by the map `rel`. -/
structure UnitSystem (x y : ℂ) where
  I : Type
  J : Type
  G : Type
  α : I → ℂ
  β : I → G → ℂ
  rel : J → I
  base : G
  id : ∀ i, β i base = α i
  p : MvPolynomial J k
  q : MvPolynomial J k
  first : aeval (α ∘ rel) p = x
  second : aeval (α ∘ rel) q = y
  O : ∀ g, Preserves k α (fun i ↦ β i g)
  d : ℕ
  U : Algebra.trdeg k (IntermediateField.adjoin k (Set.range α)) ≤ d
  coords : Fin d → I
  independent : AlgebraicIndependent ℂ (β ∘ coords)
  contract : Contraction (β ∘ rel)

variable {x y : ℂ}

theorem UnitSystem.alg (S : UnitSystem x y) (h : x*y = 1) : IsAlgebraic k x := by
  let r : S.J → MvPolynomial S.I k := fun j ↦ X (S.rel j)
  let p := bind₁ r S.p
  let q := bind₁ r S.q
  have hx : aeval S.α p = x := by simpa [p,r,aeval_bind₁,Function.comp_def] using S.first
  have hy : aeval S.α q = y := by simpa [q,r,aeval_bind₁,Function.comp_def] using S.second
  have H : Preserves k S.α S.β := Preserves.pi S.O
  have e : aeval S.β (p*q) = aeval S.β (1 : MvPolynomial S.I k) :=
    H.eq (by rw [map_mul,hx,hy,h,map_one])
  have hp : aeval S.β p = aeval (S.β ∘ S.rel) S.p := by simp [p,r,aeval_bind₁,Function.comp_def]
  have hq : aeval S.β q = aeval (S.β ∘ S.rel) S.q := by simp [q,r,aeval_bind₁,Function.comp_def]
  rw [map_mul,hp,hq,map_one] at e
  have c := S.contract.constant S.p S.q (congrFun e)
  have U : Algebra.trdeg k (aeval (R := k) S.α).range ≤ S.d := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    have le : Algebra.adjoin k (Set.range S.α) ≤
        (IntermediateField.adjoin k (Set.range S.α)).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
    exact (trdeg_le_of_injective (Subalgebra.inclusion le)
      (Subalgebra.inclusion_injective le)).trans S.U
  rw [← hx]
  apply invariant_alg H U S.coords S.independent
  funext g
  calc
    _ = aeval S.β p S.base := by rw [hp,c g,c S.base]
    _ = _ := by rw [eval_at]; simp [S.id]

def UnitInput (P : Subalgebra k ℂ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Nonempty (UnitSystem x y)

variable {P : Subalgebra k ℂ}

theorem unit_iff (S : UnitInput P) (x : P) :
    IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k P a = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨T⟩ := S x x.property y y.property
    obtain ⟨a,ha⟩ := mem_k_of_alg (T.alg (congrArg Subtype.val hy))
    have e : algebraMap k P a = x := Subtype.ext ha
    exact ⟨a,fun h0 ↦ h.ne_zero (by rw [← e,h0,map_zero]),e⟩
  · rintro ⟨a,ha,rfl⟩
    exact (isUnit_iff_ne_zero.mpr ha).map _

/-- The canonical inclusion of the algebraic units is a group isomorphism. -/
def unitsEquiv (S : UnitInput P) : kˣ ≃* Pˣ :=
  MulEquiv.ofBijective (Units.map (algebraMap k P).toMonoidHom) <| by
    refine ⟨Units.map_injective (algebraMap k P).injective,fun x ↦ ?_⟩
    obtain ⟨a,ha,e⟩ := (unit_iff S x).mp x.isUnit
    exact ⟨Units.mk0 a ha,Units.ext e⟩

end GammaPeriods
