import GammaPeriods.Resolution

noncomputable section
namespace GammaPeriods.Monodromy
open Matrix MvPolynomial
variable {J Γ : Type} [Fintype J] [DecidableEq J] [Group Γ]


/-- Simultaneous denominator clearing on a family of points. -/
theorem clear_denominators {R' : Type} [Field R'] [Algebra R' ℂ] {I R : Type}
    (x : I → MvPolynomial R R') (b : I → ℕ) (z : MvPolynomial R R')
    (p : MvPolynomial I R') : ∃ n : ℕ, ∃ q : MvPolynomial R R',
      ∀ (a : R → ℂ) (v : I → ℂ), (∀ i, v i * (aeval a z)^b i = aeval a (x i)) →
        aeval v p * (aeval a z)^n = aeval a q := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp⟩
  | add p q hp hq =>
    obtain ⟨n,f,hf⟩ := hp
    obtain ⟨m,g,hg⟩ := hq
    refine ⟨n+m,f*z^m+g*z^n,fun a v h ↦ ?_⟩
    rw [map_add,pow_add,map_add,map_mul,map_mul,map_pow,map_pow,← hf a v h,← hg a v h]
    ring
  | mul_X p i hp =>
    obtain ⟨n,f,hf⟩ := hp
    refine ⟨n+b i,f*x i,fun a v h ↦ ?_⟩
    rw [map_mul,aeval_X,pow_add,map_mul,← hf a v h,← h i]
    ring


variable {R : Type} [Field R] [Algebra R ℂ]

theorem clear_inverse (p : MvPolynomial (J × J) R) :
    ∃ n : ℕ, ∃ q : MvPolynomial (J × J) R, ∀ A : Matrix J J ℂ, IsUnit A →
      aeval (entries A⁻¹) p * A.det ^ n = aeval (entries A) q := by
  let x : Matrix J J (MvPolynomial (J × J) R) := Matrix.of fun i j ↦ X (i,j)
  obtain ⟨n,q,h⟩ := clear_denominators (fun i : J × J ↦ x.adjugate i.1 i.2) (fun _ ↦ 1) x.det p
  refine ⟨n,q,fun A hA ↦ ?_⟩
  let e := (aeval (entries A) : MvPolynomial (J × J) R →ₐ[R] ℂ).toRingHom
  have eq : e.mapMatrix x = A := by ext i j; simp [e,x,entries]
  have hd : aeval (entries A) x.det = A.det :=
    (e.map_det x).trans (congrArg Matrix.det eq)
  rw [← hd]
  apply h _ (entries A⁻¹)
  rintro ⟨i,j⟩
  have ha := e.map_adjugate x
  rw [eq] at ha
  rw [pow_one,hd,show aeval (entries A) (x.adjugate i j) = A.adjugate i j from
    congrArg (fun M : Matrix J J ℂ ↦ M i j) ha]
  have hn := ((isUnit_iff_isUnit_det _).mp hA).ne_zero
  simp [entries,Matrix.inv_def,Ring.inverse_eq_inv,mul_right_comm _ _ A.det,hn]

theorem inverse {ρ : Γ →* Matrix J J ℂ} {g} (h : g ∈ component ρ) :
    g⁻¹ ∈ component ρ := by
  refine ⟨isUnit_nonsing_inv_iff.mpr h.1,fun U hu p hp ↦ ?_⟩
  obtain ⟨n,q,e⟩ := clear_inverse p
  apply (mul_eq_zero.mp _).resolve_right
    (pow_ne_zero n ((isUnit_iff_isUnit_det _).mp h.1).ne_zero)
  rw [e _ h.1]
  apply h.2 U hu q
  rintro _ ⟨x,rfl⟩
  change aeval (entries (ρ x.val)) q = 0
  have he : (ρ x.val)⁻¹ = ρ x.val⁻¹ := Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one])
  rw [← e _ ((Group.isUnit x.val).map ρ),he,hp (ρ x.val⁻¹) ⟨x⁻¹,rfl⟩,zero_mul]

theorem invert {A B : Matrix J J ℂ} (ha : IsUnit A) (hb : IsUnit B)
    (H : Preserves k (entries A) (entries B)) :
    Preserves k (entries A⁻¹) (entries B⁻¹) := by
  intro p hp
  obtain ⟨n,q,e⟩ := clear_inverse p
  apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero n ((isUnit_iff_isUnit_det _).mp hb).ne_zero)
  rw [e _ hb]
  exact H q (by rw [← e _ ha,hp,zero_mul])

theorem convention (ρ : Γ →* Matrix J J ℂ) (P : Matrix J J ℂ) (h : IsUnit P) :
    (absolute ρ P).O ↔ ∀ g ∈ component ρ, Preserves k (entries P⁻¹) (entries (P⁻¹ * g)) := by
  change (∀ g ∈ component ρ, Preserves k (entries P) (entries (g*P))) ↔ _
  constructor
  · intro o g hg
    have e := invert h ((inverse hg).1.mul h) (o _ (inverse hg))
    rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.1)] at e
    exact e
  · intro o g hg
    have e := invert (isUnit_nonsing_inv_iff.mpr h)
      ((isUnit_nonsing_inv_iff.mpr h).mul (inverse hg).1) (o _ (inverse hg))
    rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.1),
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)] at e
    exact e

namespace Projected
open SNC Transport
variable {K : Type} [Fintype K] [DecidableEq K]
  {ρ : Γ →* Matrix J J Two.Q} {M : Matrix J J ℂ} (S : Resolution K ρ M)

theorem member (g : S.A.G) :
    S.adapted.blocks.R g ∈ component (scalar bridge ρ) := by
  have h : g.val⁻¹ ∈ S.A.G := inverse (ρ := scalar bridge S.π) g.property
  let v : S.A.G := ⟨_,h⟩
  have hu := (isUnit_iff_isUnit_det _).mp g.property.1
  have e : g * v = 1 := Subtype.ext (Matrix.mul_nonsing_inv g.val hu)
  have f : v * g = 1 := Subtype.ext (Matrix.nonsing_inv_mul g.val hu)
  let R := S.adapted.blocks.R
  refine ⟨⟨⟨R g,R v,?_,?_⟩,rfl⟩,fun H _ ↦ S.reverse g H⟩
  · rw [← map_mul,e,map_one]
  · rw [← map_mul,f,map_one]

theorem hull (g : Matrix J J ℂ) :
    g ∈ component (scalar bridge ρ) ↔ IsUnit g ∧ InHull (MonoidHom.mrange S.adapted.blocks.R) g := by
  refine ⟨fun h ↦ ⟨h.1,S.density h⟩,fun h ↦ closed _ _ h.1 ?_⟩
  intro p hp
  apply h.2 p
  rintro _ ⟨x,rfl⟩
  exact hp _ (member S x)

end Projected

end GammaPeriods.Monodromy
