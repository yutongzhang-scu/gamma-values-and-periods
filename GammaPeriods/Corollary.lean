import GammaPeriods.Independence

noncomputable section
namespace GammaPeriods
open IntermediateField Descent Tower
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)
variable {ι κ : Type} (s : Finset ι) (q : ι → ℚ)
variable (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1)

include hq in
theorem common_denominator :
    ∃ n : Level, ∃ a : ι → ℕ, (∀ i ∈ s, 0 < a i ∧ a i < n.val) ∧
      ∀ i ∈ s, q i = (a i : ℚ) / n.val := by
  let D := ∏ i ∈ s, (q i).den
  have hd : 0 < D := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let n : Level := ⟨2*D,by omega⟩
  let a := fun i ↦ (q i).num.toNat * (n.val / (q i).den)
  have he (i) (hi : i ∈ s) : q i = (a i : ℚ) / n.val := by
    obtain ⟨_,_,e⟩ := rat_fraction _ (hq i hi).1 (hq i hi).2
    have h : (q i).den ∣ n.val := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) 2
    have h0 := pos n
    have hp := (q i).den_pos
    have hh : ((n.val / (q i).den : ℕ) : ℚ) * (q i).den = n.val :=
      by exact_mod_cast Nat.div_mul_cancel h
    dsimp only [a]
    rw [Nat.cast_mul]
    apply e.symm.trans
    field_simp
    linear_combination -hh
  refine ⟨n,a,fun i hi ↦ ?_,he⟩
  have h := hq i hi
  have h0 : (0:ℚ) < n.val := by exact_mod_cast pos n
  rw [he i hi,div_lt_one h0,lt_div_iff₀ h0,zero_mul] at h
  exact_mod_cast h

def ratProduct (m : ι → ℤ) := ∏ i ∈ s, G (q i) ^ m i
def ratSum (m : ι → ℤ) := ∑ i ∈ s, (m i : ℚ) * q i

include hq H in
theorem product_degree (m : ι → ℤ) :
    Module.finrank (Fr P) (Fr P)⟮ratProduct s q m⟯ = (ratSum s q m).den := by
  obtain ⟨n,a,ha,he⟩ := common_denominator s q hq
  have he' : ratProduct s q m = gammaMonomial n s a m :=
    Finset.prod_congr rfl fun i hi ↦ by rw [he i hi,gamma]
  rw [he',gammaMonomial_degree (H.beta n n.property) (H.orbit n n.property) n.property ha]
  exact congrArg Rat.den (Finset.sum_congr rfl fun i hi ↦ by rw [he i hi])

include hq H in
theorem product_independence (m : κ → ι → ℤ)
    (hm : Function.Injective (fun j ↦ Int.fract (ratSum s q (m j)))) :
    LinearIndependent (Fr P) (fun j ↦ ratProduct s q (m j)) := by
  obtain ⟨n,a,ha,he⟩ := common_denominator s q hq
  have he' (j) : ratProduct s q (m j) = gammaMonomial n s a (m j) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [he i hi,gamma]
  have hs (j) : ratSum s q (m j) = (gammaProfile s a (m j) : ℚ) / n.val := by
    unfold ratSum gammaProfile
    rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
    push_cast
    ring
  rw [funext he']
  apply products_independent H n ha m
  intro i j hij
  apply hm
  apply Int.fract_eq_fract.mpr
  rw [hs,hs,← sub_div,← Int.cast_sub]
  have e := congrArg (fun r : Fin n.val ↦ (r.val : ℤ)) hij
  dsimp only at e
  rw [residue_cast,residue_cast] at e
  have hd := Int.modEq_iff_dvd.mp (show Int.ModEq n.val (gammaProfile s a (m j))
      (gammaProfile s a (m i)) from e.symm)
  simpa only [Nat.cast_one,mul_one,Int.cast_one] using
    (int_div_iff (pos n) (gammaProfile s a (m i) - gammaProfile s a (m j)) 1).mp
      (by simpa using hd)

end GammaPeriods
