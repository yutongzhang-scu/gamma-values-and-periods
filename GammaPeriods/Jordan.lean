import GammaPeriods.Weil

noncomputable section
namespace GammaPeriods.Frobenius.Jordan
open Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℂ}

/-- The left shift on scalar sequences. -/
def shift : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (a : ℂ) : Module.End ℂ (ℕ → ℂ) := shift - a • 1

theorem delta_apply (a : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    delta a f n = f (n+1) - a * f n := rfl

/-- Split the direct sum of generalized eigenspaces of the shift.
This linear functional retains the exponential and discards its
nilpotent polynomial factor. -/
theorem functional :
    ∃ L : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ a : ℂ, ∀ f ∈ shift.maxGenEigenspace a, L f = a * f 0 := by
  classical
  let E := shift.maxGenEigenspace
  let j := DirectSum.coeLinearMap E
  have hi : Function.Injective j := shift.independent_maxGenEigenspace.dfinsupp_lsum_injective
  obtain ⟨r,hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let w (a : ℂ) : E a →ₗ[ℂ] ℂ := a • (LinearMap.proj 0).comp (E a).subtype
  refine ⟨(DirectSum.toModule ℂ ℂ ℂ w).comp r,fun a f hf ↦ ?_⟩
  let x := DirectSum.lof ℂ ℂ (fun i ↦ E i) a ⟨f,hf⟩
  have h : r f = x := by
    have e := LinearMap.congr_fun hr x
    rw [LinearMap.comp_apply,LinearMap.id_apply] at e
    simpa only [j,x,DirectSum.coeLinearMap_lof] using e
  rw [LinearMap.comp_apply,h]
  unfold x
  rw [DirectSum.toModule_lof]
  rfl

theorem product {a b : ℂ} {f g : ℕ → ℂ}
    (hf : f ∈ shift.maxGenEigenspace a) (hg : g ∈ shift.maxGenEigenspace b) :
    f * g ∈ shift.maxGenEigenspace (a*b) := by
  obtain ⟨m,hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hf
  obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hg
  change (delta a ^ m) f = 0 at hm
  change (delta b ^ n) g = 0 at hn
  clear hf hg
  induction m generalizing f g n with
  | zero =>
    simp only [pow_zero,Module.End.one_apply] at hm
    simp [hm]
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply] at hm
    induction n generalizing g with
    | zero =>
      simp only [pow_zero,Module.End.one_apply] at hn
      simp [hn]
    | succ n ih' =>
      have hg := hn
      rw [pow_succ,Module.End.mul_apply] at hn
      let E := shift.maxGenEigenspace (a*b)
      have h : delta (a*b) (f*g) ∈ E := by
        rw [show delta (a*b) (f*g) = delta a f * delta b g + b • (delta a f * g)
            + a • (f * delta b g) from by
          funext k
          simp only [delta_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          ring]
        exact E.add_mem (E.add_mem (ih _ hm hn) (E.smul_mem _ (ih _ hm hg))) (E.smul_mem _ (ih' hn))
      obtain ⟨r,hr⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp h
      exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
        ⟨r+1,by rw [pow_succ,Module.End.mul_apply]; exact hr⟩

def spectral : Submodule ℂ (ℕ → ℂ) := ⨆ a, shift.maxGenEigenspace a

theorem in_spectral {a : ℂ} {f : ℕ → ℂ} (h : f ∈ shift.maxGenEigenspace a) :
    f ∈ spectral := (le_iSup _ a : shift.maxGenEigenspace a ≤ spectral) h

theorem const (c : ℂ) : (fun _ : ℕ ↦ c) ∈ shift.maxGenEigenspace 1 :=
  Module.End.eigenspace_le_maxGenEigenspace <| Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; rfl)

theorem multiply {L : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hl : ∀ a, ∀ f ∈ shift.maxGenEigenspace a, L f = a * f 0)
    {f g : ℕ → ℂ} (hf : f ∈ spectral) (hg : g ∈ spectral) :
    f*g ∈ spectral ∧ L (f*g) = L f * L g := by
  refine Submodule.iSup_induction shift.maxGenEigenspace
    (motive := fun f ↦ f*g ∈ spectral ∧ L (f*g) = L f * L g) hf ?_ (by simp) ?_
  · intro a u hu
    refine Submodule.iSup_induction shift.maxGenEigenspace
      (motive := fun g ↦ u*g ∈ spectral ∧ L (u*g) = L u * L g) hg ?_ (by simp) ?_
    · intro b v hv
      have h := product hu hv
      exact ⟨in_spectral h,by rw [hl _ _ h,hl _ _ hu,hl _ _ hv,Pi.mul_apply]; ring⟩
    · intro x y hx hy
      rw [mul_add,map_add,map_add,hx.2,hy.2,mul_add]
      exact ⟨spectral.add_mem hx.1 hy.1,rfl⟩
  · intro x y hx hy
    rw [add_mul,map_add,map_add,hx.2,hy.2,add_mul]
    exact ⟨spectral.add_mem hx.1 hy.1,rfl⟩

theorem unit (E : Jordan A) (hA : IsUnit A) : IsUnit (conjugate E.B E.a) := by
  let S := conjugate E.B E.a
  have hu : Commute hA.unit.val (A - S) := (Commute.refl A).sub_right E.commute
  have h := hA.mul (hu.units_inv_left.isNilpotent_mul_left E.nil).isUnit_one_sub
  rw [mul_sub,mul_one,← mul_assoc,show A * (↑hA.unit⁻¹ : Matrix J J ℂ) = 1 from
    hA.unit.mul_inv,one_mul,sub_sub_cancel] at h
  exact h

theorem column (E : Jordan A) (i j : J) :
    (fun n : ℕ ↦ (A^n * E.B.val) i j) ∈ shift.maxGenEigenspace (E.a j) := by
  let S := conjugate E.B E.a
  have e : S * E.B.val = E.B.val * diagonal E.a := by
    simp [S,conjugate,Matrix.mul_assoc]
  have h (r : ℕ) :
      (delta (E.a j) ^ r) (fun n ↦ (A^n * E.B.val) i j) =
        fun n ↦ (A^n * (A - S)^r * E.B.val) i j := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',Module.End.mul_apply,ih]
      funext n
      rw [delta_apply,pow_succ,pow_succ (A-S),Matrix.mul_assoc (A^n) A,
        ((Commute.refl A).sub_right (show Commute A S from E.commute)).pow_right r |>.eq,
        mul_sub,mul_sub,sub_mul,Matrix.sub_apply,
        ← Matrix.mul_assoc (A^n) _ S,Matrix.mul_assoc _ S,e,
        ← Matrix.mul_assoc _ E.B.val,Matrix.mul_diagonal,mul_comm (E.a j)]
  obtain ⟨r,hr⟩ := E.nil
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨r,?_⟩
  rw [show shift - E.a j • 1 = delta _ from rfl,h]
  simp [S,hr]
  rfl

theorem entry (E : Jordan A) {L : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hl : ∀ a, ∀ f ∈ shift.maxGenEigenspace a, L f = a * f 0)
    (i j : J) :
    (fun n : ℕ ↦ (A^n) i j) ∈ spectral ∧
      L (fun n ↦ (A^n) i j) = conjugate E.B E.a i j := by
  let v (k : J) := (↑E.B⁻¹ : Matrix J J ℂ) k j
  let f (k : J) := fun n : ℕ ↦ (A^n * E.B.val) i k
  have e : (fun n : ℕ ↦ (A^n) i j) = ∑ k, v k • f k := by
    funext n
    rw [Finset.sum_apply]
    change _ = ∑ k, v k * (A^n * E.B.val) i k
    simp_rw [mul_comm (v _)]
    change _ = (A^n * E.B.val * (↑E.B⁻¹ : Matrix J J ℂ)) i j
    rw [Matrix.mul_assoc,Units.mul_inv,mul_one]
  rw [e,map_sum,conj_entry]
  refine ⟨spectral.sum_mem fun k _ ↦ spectral.smul_mem _ (in_spectral (E.column i k)),
    Finset.sum_congr rfl ?_⟩
  intro k _
  rw [map_smul,hl _ _ (E.column i k)]
  simp only [v,pow_zero,one_mul,smul_eq_mul]
  ring

open MvPolynomial

theorem evaluate (E : Jordan A) {L : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hl : ∀ a, ∀ f ∈ shift.maxGenEigenspace a, L f = a * f 0)
    (p : MvPolynomial (J × J) ℂ) :
    (fun n : ℕ ↦ aeval (entries (A^n)) p) ∈ spectral ∧
    L (fun n ↦ aeval (entries (A^n)) p) = aeval (entries (conjugate E.B E.a)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    change (fun _ : ℕ ↦ c) ∈ spectral ∧ L (fun _ ↦ c) = c
    exact ⟨in_spectral (const c),by rw [hl _ _ (const c),one_mul]⟩
  | add p q hp hq =>
    simp only [map_add,← Pi.add_def]
    exact ⟨spectral.add_mem hp.1 hq.1,by rw [hp.2,hq.2]⟩
  | mul_X p i hp =>
    have H := E.entry hl i.1 i.2
    obtain ⟨hs,he⟩ := multiply hl hp.1 H.1
    simp only [map_mul,aeval_X,entries,← Pi.mul_def]
    rw [hp.2,H.2] at he
    exact ⟨hs,he⟩


open MvPolynomial

theorem vanish (E : Jordan A) (p : MvPolynomial (J × J) ℂ)
    (h : ∀ n : ℕ, aeval (entries (A^n)) p = 0) :
    aeval (entries (conjugate E.B E.a)) p = 0 := by
  obtain ⟨L,hl⟩ := functional
  have hh := (E.evaluate hl p).2
  have h0 : (fun n : ℕ ↦ aeval (entries (A^n)) p) = (0 : ℕ → ℂ) := funext h
  rw [h0,map_zero] at hh
  exact hh.symm

/-- The semisimple part belongs to any relatively Zariski closed
submonoid of GL containing the original matrix. -/
theorem member {G : Submonoid (Matrix J J ℂ)} (hg : Closed G)
    (hA : IsUnit A) (ha : A ∈ G) (E : Jordan A) : conjugate E.B E.a ∈ G := by
  apply hg (conjugate E.B E.a) (E.unit hA)
  intro p hp
  exact E.vanish p fun n ↦ hp (A^n) (G.pow_mem ha n)

theorem closure {Γ : Type} [Group Γ] (ρ : Γ →* Matrix J J ℂ) : JordanClosure ρ :=
  fun _ h E ↦ E.member (Monodromy.closed ρ) h.1 h

end GammaPeriods.Frobenius.Jordan
