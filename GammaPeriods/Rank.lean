import GammaPeriods.Spanning

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

theorem lift_li {ι : Type} [Fintype ι] {f : ι → U N → ℚ}
    (h : LinearIndependent ℚ f) : LinearIndependent ℂ (cx ∘ f) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  by_contra he
  have inj : Function.Injective (LinearMap.toSpanSingleton ℚ ℂ (g i)) :=
    fun a b h' ↦ smul_left_injective ℚ he h'
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr inj)
  have el : l (g i) = 1 := by simpa using LinearMap.congr_fun hl 1
  have e : ∑ j, l (g j) • f j = 0 := by
    funext a
    have eq := congrArg l (congrFun hg a)
    rw [Finset.sum_apply,map_sum,Pi.zero_apply,map_zero] at eq
    rw [Finset.sum_apply,Pi.zero_apply,← eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply,Pi.smul_apply,Function.comp_apply,cx,smul_eq_mul,smul_eq_mul,
      mul_comm (g j),← Rat.smul_def,map_smul,smul_eq_mul,mul_comm]
  exact one_ne_zero (el.symm.trans (h (l ∘ g) e i))

theorem extend_span {f : U N → ℚ} {s : Set (U N → ℚ)}
    (h : f ∈ Submodule.span ℚ s) : cx f ∈ cspan s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero => exact (show cx (N := N) 0 = 0 by ext; simp [cx]) ▸
      (show (0 : U N → ℂ) ∈ cspan s from Submodule.zero_mem _)
  | add x y _ _ ih jh =>
    rw [show cx (x+y) = cx x + cx y by ext; simp [cx]]
    exact Submodule.add_mem _ ih jh
  | smul a x _ ih =>
    rw [show cx (a • x) = (a:ℂ) • cx x by ext; simp [cx]]
    exact Submodule.smul_mem _ _ ih

theorem base_change [NeZero N] (s : Set (U N → ℚ)) :
    Module.finrank ℚ (Submodule.span ℚ s) = Module.finrank ℂ (cspan s) := by
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℚ s
  let := hi.finite
  let := Fintype.ofFinite b
  have e : cspan s = Submodule.span ℂ (Set.range (cx ∘ (Subtype.val : b → U N → ℚ))) := by
    rw [Set.range_comp,Subtype.range_coe]
    apply le_antisymm _ (Submodule.span_mono (Set.image_mono hb))
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    apply extend_span
    rw [he]
    exact Submodule.subset_span hv
  rw [e,finrank_span_eq_card (lift_li hi),← he]
  have h := finrank_span_eq_card hi
  rw [show Set.range (Subtype.val : b → _) = b from Subtype.range_coe] at h
  exact h

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open DirichletCharacter
variable [NeZero N] {χ : DirichletCharacter ℂ N}


def survives (χ : DirichletCharacter ℂ N) :=
  χ.Odd ∧ ∀ p : ℕ, Nat.Prime p → p ∣ N → ¬p ∣ χ.conductor → χ.primitiveCharacter p ≠ 1

def r (N : ℕ) := 1 + Nat.card {χ : DirichletCharacter ℂ N // survives χ}

theorem euler_test (h : χ.Odd) : freq χ (column 1) ≠ 0 ↔ survives χ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have e := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := (0 : ℂ)) (.inr zero_ne_one)
  rw [changeLevel_primitiveCharacter] at e
  rw [L0_formula h,e,mul_ne_zero_iff, and_iff_right
    (L0_primitive (primitive_odd h) χ.primitiveCharacter_isPrimitive),Finset.prod_ne_zero_iff]
  simp only [neg_zero,Complex.cpow_zero,mul_one,sub_ne_zero,ne_comm (a := (1:ℂ))]
  constructor
  · exact fun a ↦ ⟨h,fun p hp hd _ ↦ a p (Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩)⟩
  · intro H p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases he : p ∣ χ.conductor
    · have heq : χ.primitiveCharacter p = 0 := by
        have h0 := (apply_eq_zero_iff χ.primitiveCharacter (p:ℤ)).mpr
          (by rw [Nat.isCoprime_iff_coprime,h1.coprime_iff_not_dvd]; exact not_not.mpr he)
        simpa using h0
      rw [heq]
      exact zero_ne_one
    exact H.2 p h1 h2 he

abbrev Active (N : ℕ) := Option {χ : DirichletCharacter ℂ N // survives χ}

def chars : Active N → DirichletCharacter ℂ N
  | none => 1
  | some ψ => ψ.val

omit [NeZero N] in
theorem chars_inj : Function.Injective (chars (N := N)) := by
  rintro (_|a) (_|b) eq
  · rfl
  · exact (odd_ne b.property.1 eq.symm).elim
  · exact (odd_ne a.property.1 eq).elim
  exact congrArg some (Subtype.ext eq)

omit [NeZero N] in
theorem wave_li : LinearIndependent ℂ (wave ∘ (chars (N := N))) := by
  let f : DirichletCharacter ℂ N → U N →* ℂ := fun ψ ↦
    { toFun := wave ψ
      map_one' := by simp [wave]
      map_mul' := fun x y ↦ by
        rw [wave,wave,wave,ZMod.inv_coe_unit,ZMod.inv_coe_unit,ZMod.inv_coe_unit,
          mul_inv_rev,Units.val_mul,map_mul,mul_comm] }
  have hi : Function.Injective f := by
    intro x y he
    apply MulChar.ext
    intro a
    have h : wave x a⁻¹ = wave y a⁻¹ := DFunLike.congr_fun he a⁻¹
    simpa [wave,ZMod.inv_coe_unit] using h
  exact (linearIndependent_monoidHom (U N) ℂ).comp (f ∘ chars) (hi.comp chars_inj)

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open DirichletCharacter
variable [NeZero N] {χ : DirichletCharacter ℂ N}


def unitCols (N : ℕ) : Set (U N → ℚ) :=
  insert 1 (Set.range (fun a : U N ↦ column (N := N) a.val.val))

def activeSpan (N : ℕ) := Submodule.span ℂ (Set.range (wave ∘ (chars (N := N))))

theorem translate (hn : 1 < N) (a h : U N) :
    column a.val.val h = column 1 (a*h) := by
  rw [column_val (ZMod.val_lt _),column_val hn,Nat.cast_one,mul_one,
    ZMod.natCast_zmod_val,Units.val_mul,mul_comm]

omit [NeZero N] in
theorem trivial : wave (1 : DirichletCharacter ℂ N) = 1 := by
  funext a
  rw [wave,ZMod.inv_coe_unit,MulChar.one_apply_coe,Pi.one_apply]

theorem active_lower (hn : 1 < N) : activeSpan N ≤ cspan (unitCols N) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨(_|⟨ψ,hψ⟩),rfl⟩
  · change wave (1 : DirichletCharacter ℂ N) ∈ _
    rw [trivial]
    exact Submodule.subset_span ⟨1,Set.mem_insert _ _,by ext; simp [cx]⟩
  · change wave ψ ∈ cspan (unitCols N)
    apply ((cspan (unitCols N)).smul_mem_iff ((euler_test hψ.1).mpr hψ)).mp
    have e : freq ψ (column 1) • wave ψ =
        ∑ a : U N, ψ a.val • cx (N := N) (column a.val.val) := by
      funext b
      rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,wave,ZMod.inv_coe_unit,← slide]
      simp only [Pi.smul_apply,smul_eq_mul,cx,translate hn]
    rw [e]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_,Set.mem_insert_of_mem _ ⟨a,rfl⟩,rfl⟩)

theorem even_vanish (hn : 1 < N) (he : χ.Even) (h1 : χ ≠ 1) :
    freq χ (column 1) = 0 := by
  let f : U N → ℚ := fun i ↦ column 1 i - 1/2
  have hf (i) : f (-i) = -f i := by
    unfold f
    linarith [paired_column Nat.one_pos hn i]
  have e := even_freq hf he
  simp only [freq,f,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,sum_units_zero h1,zero_mul,sub_zero] at e
  exact e

theorem active_upper (hn : 1 < N) : cspan (unitCols N) ≤ activeSpan N := by
  have hw : (1 : U N → ℂ) ∈ activeSpan N :=
    Submodule.subset_span ⟨none,trivial⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨f,(rfl|⟨a,rfl⟩),rfl⟩
  · rw [show cx (1 : U N → ℚ) = 1 by ext; simp [cx]]; exact hw
  have ht := Nat.totient_pos.mpr (NeZero.pos N)
  apply ((activeSpan N).smul_mem_iff (Nat.cast_ne_zero (R := ℂ) |>.mpr ht.ne')).mp
  rw [← fourier]
  apply Submodule.sum_mem
  intro ψ _
  by_cases h1 : ψ = 1
  · rw [h1,trivial]
    exact Submodule.smul_mem _ _ hw
  by_cases h0 : freq ψ (column 1) = 0
  · have e : freq ψ (column a.val.val) = 0 := by
      unfold freq
      simp_rw [translate hn,mul_comm a]
      rw [slide,h0,mul_zero]
    rw [e,zero_smul]
    exact Submodule.zero_mem _
  have ho := ψ.even_or_odd.resolve_left fun he ↦ h0 (even_vanish hn he h1)
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨some ⟨ψ,(euler_test ho).mp h0⟩,rfl⟩)

theorem unit_rank (hn : 1 < N) : Module.finrank ℚ (Submodule.span ℚ (unitCols N)) = r N := by
  classical
  rw [base_change,le_antisymm (active_upper hn) (active_lower hn),activeSpan,
      finrank_span_eq_card wave_li,Fintype.card_option,r,Nat.card_eq_fintype_card,add_comm]

end GammaPeriods.Weights
