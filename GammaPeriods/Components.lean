import GammaPeriods.ColumnSystem

noncomputable section
namespace GammaPeriods
open MvPolynomial Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The polynomial substitution for a fixed power of a matrix. -/
theorem power_subst (n : ℕ) (p : MvPolynomial (J × J) ℂ) :
    ∃ q : MvPolynomial (J × J) ℂ,
      ∀ g : Matrix J J ℂ, aeval (entries g) q = aeval (entries (g^n)) p := by
  let V : Matrix J J (MvPolynomial (J × J) ℂ) := Matrix.of fun i j ↦ X (i,j)
  refine ⟨aeval (fun i ↦ (V ^ n) i.1 i.2) p,fun g ↦ ?_⟩
  let f := (aeval (R := ℂ) (entries g)).toRingHom
  have e : V.map f = g := by
    ext i j
    simp [f,V,entries]
  rw [← AlgHom.comp_apply,comp_aeval]
  have a := Matrix.map_pow V f n
  rw [e] at a
  congr 2
  funext i
  exact congrArg (fun m : Matrix J J ℂ ↦ m i.1 i.2) a

/-- A cocharacter landing in the full closure lands in the hull of its
finite-index part. We only need a common exponent for the component group. -/
theorem Transport.Twists.component {Γ L : Type} [Monoid Γ] [Field L]
    (T : Transport.Twists Γ L) (D : Transport.Split J L) (ρ : Γ → Matrix J J L)
    (h : T.Diagonalizes D ρ) (e : L ≃+* ℂ)
    {G : Submonoid (Matrix J J ℂ)} {n : ℕ} (hn : 0 < n)
    (hm : ∀ g, InHull G (((ρ g).map e) ^ n)) (t : ℂˣ) :
    InHull G ((D.complex e).act t) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (t:ℂ) hn
  have nz : s ≠ 0 := fun a ↦ t.ne_zero (hs.symm.trans (by rw [a,zero_pow hn.ne']))
  have eq : (Units.mk0 s nz)^n = t := Units.ext (by simpa using hs)
  rw [← eq,map_pow]
  intro p hp
  obtain ⟨q,hq⟩ := power_subst n p
  rw [← hq]
  have a := (T.polynomial D ρ h (MvPolynomial.map e.symm.toRingHom q)).vanish
    (fun g ↦ by rw [Transport.pull,hq,hm g p hp,map_zero]) (e.symm s)
  rw [Transport.pull,map_eq_zero_iff _ e.symm.injective] at a
  exact (congrArg (fun m ↦ aeval (entries m) q)
    (D.transport e (Units.mk0 s nz))).symm.trans a

/-- Restricting to the kernel of a finite quotient suffices. -/
theorem Transport.Twists.onKernel {Γ L Q : Type} [Group Γ] [Field L] [Group Q] [Finite Q]
    (T : Transport.Twists Γ L) (D : Transport.Split J L) (ρ : Γ →* Matrix J J L)
    (h : T.Diagonalizes D ρ) (e : L ≃+* ℂ)
    {G : Submonoid (Matrix J J ℂ)} (π : Γ →* Q)
    (hm : ∀ g, π g = 1 → InHull G ((ρ g).map e)) (t : ℂˣ) :
    InHull G ((D.complex e).act t) := by
  apply T.component D ρ h e (Nat.card_pos (α := Q)) _ t
  intro g
  have a := hm (g ^ Nat.card Q) (by rw [map_pow,pow_card_eq_one'])
  rw [map_pow] at a
  change InHull G ((ρ g).map e.toRingHom ^ Nat.card Q)
  rw [← Matrix.map_pow]
  exact a

end GammaPeriods
