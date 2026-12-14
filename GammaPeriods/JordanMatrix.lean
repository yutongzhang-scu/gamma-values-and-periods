import GammaPeriods.Jordan

noncomputable section
namespace GammaPeriods.Frobenius.Jordan
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℂ}


/-- Change of basis for a semisimple complex endomorphism. -/
theorem diagonalize (s : Module.End ℂ (J → ℂ)) (hs : s.IsSemisimple) :
    ∃ (B : (Matrix J J ℂ)ˣ) (a : J → ℂ), toLinAlgEquiv'.symm s = conjugate B a := by
  let t := ⋃ μ, (s.eigenspace μ : Set (J → ℂ))
  have ht : Submodule.span ℂ t = ⊤ := by
    rw [show t = _ from rfl,Submodule.span_iUnion]
    simp_rw [Submodule.span_eq]
    exact hs.iSup_eigenspace_eq_top
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℂ t
  let e := Pi.basisFun ℂ J
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : b → J → ℂ)) := by
    rw [Subtype.range_val,he,ht]
  let u := Module.Basis.mk hi hsp
  let v := u.reindex (u.indexEquiv e)
  have h (j : J) : v j ∈ t := by
    rw [show v = _ from rfl,Module.Basis.reindex_apply]
    change (Module.Basis.mk hi hsp) _ ∈ t
    rw [Module.Basis.mk_apply]
    exact hb (Subtype.property _)
  choose a ha using fun j ↦ Set.mem_iUnion.mp (h j)
  let B : (Matrix J J ℂ)ˣ := ⟨e.toMatrix v,v.toMatrix e,
    by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self],
    by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self]⟩
  have col (j : J) : B.val.col j = v j := by
    funext i
    exact Pi.basisFun_repr ℂ J _ _
  have eq : toLinAlgEquiv'.symm s * B.val = B.val * diagonal a := by
    ext i j
    have ev := Module.End.mem_eigenspace_iff.mp (ha j)
    have e' : toLinAlgEquiv'.symm s *ᵥ B.val.col j = a j • B.val.col j := by
      rw [col,← toLinAlgEquiv'_apply,AlgEquiv.apply_symm_apply,ev]
    rw [mul_diagonal,mul_comm]
    exact congrFun e' i
  refine ⟨B,a,?_⟩
  rw [conjugate,← eq,Matrix.mul_assoc,Units.mul_inv,mul_one]

/-- Jordan–Chevalley in matrix coordinates, with no input on a choice of basis. -/
theorem exists_jordan (A : Matrix J J ℂ) : Nonempty (Jordan A) := by
  let f := toLinAlgEquiv' A
  obtain ⟨n,_,s,hs,hnil,hss,he⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := f)
  obtain ⟨B,a,ha⟩ := diagonalize s hss
  have hh := Algebra.commute_of_mem_adjoin_singleton_of_commute hs (Commute.refl f)
  have hf : toLinAlgEquiv'.symm f = A := AlgEquiv.symm_apply_apply _ _
  refine ⟨⟨B,a,?_,?_⟩⟩
  · rw [← ha,← hf]
    exact hh.map toLinAlgEquiv'.symm
  · rw [← ha,← hf,← map_sub,he,add_sub_cancel_right]
    exact hnil.map toLinAlgEquiv'.symm

def ofMatrix (A : Matrix J J ℂ) : Jordan A := (exists_jordan A).some

theorem eigen (E : Jordan A) (i : J) :
    conjugate E.B E.a *ᵥ E.B.val.col i = E.a i • E.B.val.col i := by
  rw [← mulVec_single_one,mulVec_mulVec,conjugate,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,
    ← mulVec_mulVec,diagonal_mulVec_single,mul_one,← mulVec_smul,← Pi.single_smul',smul_eq_mul,mul_one]

theorem nonzero (E : Jordan A) (i : J) : E.B.val.col i ≠ 0 := by
  have e : (↑E.B⁻¹ : Matrix J J ℂ) *ᵥ E.B.val.col i = Pi.single i 1 := by
    rw [← mulVec_single_one,mulVec_mulVec,Units.inv_mul,one_mulVec]
  intro hz
  have eq := congrFun e i
  simp [hz] at eq

theorem power_conjugate (B : (Matrix J J ℂ)ˣ) (a : J → ℂ) (n : ℕ) :
    conjugate B (a ^ n) = conjugate B a ^ n := by
  unfold conjugate
  rw [← diagonal_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (↑B⁻¹ : Matrix J J ℂ) B.val,
      Units.inv_mul,one_mul]

theorem power_nil (S : Matrix J J ℂ) (hc : Commute A S) (hn : IsNilpotent (A - S)) (n : ℕ) :
    IsNilpotent (A^n - S^n) := by
  suffices ∃ y, Commute y (A - S) ∧ A^n - S^n = y * (A - S) by
    obtain ⟨y,h,e⟩ := this
    rw [e]
    exact h.isNilpotent_mul_left hn
  induction n with
  | zero => exact ⟨0,Commute.zero_left _,by simp⟩
  | succ n ih =>
    obtain ⟨y,h,e⟩ := ih
    refine ⟨A^n + S*y, (((Commute.refl A).sub_right hc).pow_left _).add_left
      ((hc.symm.sub_right (Commute.refl S)).mul_left h),?_⟩
    rw [add_mul,Matrix.mul_assoc S y,← e,mul_sub,mul_sub,pow_succ,pow_succ' S,
      (hc.pow_left n).eq]
    abel

def power (E : Jordan A) (n : ℕ) : Jordan (A^n) where
  B := E.B
  a := E.a ^ n
  commute := by rw [power_conjugate]; exact E.commute.pow_pow _ _
  nil := by rw [power_conjugate]; exact power_nil _ E.commute E.nil _

/-- An ordinary eigenvector of the semisimple part is a generalized
eigenvector for the original operator, with an explicit nilpotence bound. -/
theorem generalized (E : Jordan A) (i : J) :
    ∃ r : ℕ, (A - E.a i • (1 : Matrix J J ℂ)) ^ r *ᵥ E.B.val.col i = 0 := by
  let S := conjugate E.B E.a
  let v := E.B.val.col i
  have h (r : ℕ) :
      (A - E.a i • (1 : Matrix J J ℂ)) ^ r *ᵥ v = (A - S)^r *ᵥ v := by
    induction r with
    | zero => simp
    | succ r ih =>
      have c : Commute (A - S) S := E.commute.sub_left (Commute.refl _)
      rw [pow_succ',pow_succ' (A - S),← mulVec_mulVec,← mulVec_mulVec,ih,
        sub_mulVec,sub_mulVec,smul_mulVec,one_mulVec,mulVec_mulVec _ S _,← (c.pow_left _).eq,
        ← mulVec_mulVec,show S *ᵥ v = E.a i • v from E.eigen i,mulVec_smul]
  obtain ⟨r,hr⟩ := E.nil
  refine ⟨r,?_⟩
  rw [show E.B.val.col i = v from rfl,h,show (A - S)^r = 0 from hr,zero_mulVec]

end GammaPeriods.Frobenius.Jordan
