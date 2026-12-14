import GammaPeriods.Torus
import GammaPeriods.Reduced

noncomputable section
namespace GammaPeriods.Weights
open Descent GammaPeriods.Specialization
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}

abbrev Types (N : ℕ) [Fact (2 < N)] := {v : D N // isType v.val}

/-- A common finite system of CM lines of all types. -/
structure Family (P : Subalgebra k ℂ) (L : Lines N) where
  period : Types N → ℂ
  mem : ∀ i, period i ∈ P
  nz : ∀ i, period i ≠ 0
  line : ∀ i, L.line (period i) (embed N i.val)

variable {L : Lines N}

omit [NeZero N] in
theorem types_finite : Finite (Types N) := by
  let f : Types N → U N → Bool := fun i h ↦ decide (i.val.val h = 1)
  apply Finite.of_injective f
  intro i j h
  apply Subtype.ext
  apply Subtype.ext
  funext a
  have eq := congrFun h a
  have hi := i.property.1 a
  have hj := j.property.1 a
  simp [f] at eq
  omega

namespace Family
variable (F : Family P L)

omit [NeZero N] in
include F in
theorem types : L.CMTypes P := fun v h ↦
  ⟨_,F.mem ⟨v,h⟩,F.nz ⟨v,h⟩,F.line ⟨v,h⟩⟩

def moved (t : Torus (U N)) (i : Types N) := F.period i * monomial i.val.val t

variable {R : Subalgebra k ℂ} {σ : R →ₐ[k] ℂ} {t : Torus (U N)}

theorem shift (r : realizes c) (h : ∀ i, At σ (F.period i) (F.moved t i))
    (v : D N) : At σ (value c v) (value c v * monomial v.val t) := by
  have ht (u : D N) (hu : isType u.val) :
      At σ (value c u) (value c u * monomial u.val t) := by
    let i : Types N := ⟨u,hu⟩
    have hn := Fact.out (p := 2 < N)
    obtain ⟨a,ha⟩ := L.proportional (L.rep_rad hn.le r u) (L.base (F.line i)) (F.nz i)
    have e : At σ (algebraMap k ℂ a) (algebraMap k ℂ a) := by
      simpa using At.of_mem σ (algebraMap k R a)
    rw [ha,mul_assoc]
    exact e.mul (h i)
  have add (u w : D N) : monomial (u+w).val t = monomial u.val t * monomial w.val t :=
    map_mul (torusPoint t) (Multiplicative.ofAdd u.val) (Multiplicative.ofAdd w.val)
  have hp (u : D N) (hu : u.val ∈ positive N) :
      At σ (value c u) (value c u * monomial u.val t) := by
    obtain ⟨s,f,hf,he⟩ := split_positive u hu
    let w : ℕ → D N := fun i ↦ ⟨f i,fun h ↦ ((hf i).2 h).trans ((hf i).2 1).symm⟩
    have e : u = ∑ i ∈ Finset.range s, w i := by
      apply Subtype.ext
      exact he.trans (map_sum (D N).subtype w (Finset.range s)).symm
    rw [e]
    generalize Finset.range s = q
    induction q using Finset.induction_on with
    | empty =>
      simpa [value,monomial] using At.of_mem σ 1
    | @insert i q hi ih =>
      rw [Finset.sum_insert hi,value_add,add,mul_mul_mul_comm]
      exact (ht (w i) (hf i)).mul ih
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ v.val Finset.univ_nonempty
  let u : D N := ⟨fun _ ↦ max (-v.val a) 0,fun _ ↦ rfl⟩
  have hu : u.val ∈ positive N := fun i ↦ le_max_right _ _
  have hv : (v+u).val ∈ positive N := by
    intro i
    change 0 ≤ v.val i + max (-v.val a) 0
    have := ha i (Finset.mem_univ _)
    omega
  have e := (hp (v+u) hv).mul ((hp u hu).inv
    (mul_ne_zero (value_ne c u) ((Group.isUnit t).map (monomial u.val)).ne_zero))
  rwa [value_add,add,mul_mul_mul_comm,mul_inv_cancel_right₀ (value_ne c u),
    mul_inv_cancel_right₀ (mul_ne_zero (value_ne c u)
      ((Group.isUnit t).map (monomial u.val)).ne_zero)] at e

end Family
end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent GammaPeriods.Specialization
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}
  {L : Lines N} (F : Family P L)

namespace Family

/-- Only pointwise polynomial relations on two periods and the fixed family
are used. There is no reference to the representatives in this hypothesis. -/
def Motion : Prop :=
  ∀ a : Bool → ℂ, (∀ i, a i ∈ P) → ∃ b : Bool → Laurent ℂ (U N → ℤ),
    (∀ i, atOne k (b i) = a i) ∧ (∀ i w, w ∈ (b i).coeff.support → w ∈ positive N) ∧
    ∀ t, Preserves k (Sum.elim a F.period) (Sum.elim (fun i ↦ evalT t (b i)) (F.moved t))

theorem effective (H : F.Motion) (r : realizes c) : EffectiveOrbit P c (positive N) := by
  intro x hx y hy
  let a : Bool → ℂ := fun i ↦ if i then x else y
  obtain ⟨b,ho,hs,h⟩ := H a (by intro i; cases i <;> simp [a,hx,hy])
  have fg := AddGroup.fg_iff_addMonoid_fg.mp
    (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_basis (basis (N := N))))
  have hp (t) : Preserves k (Sum.elim a (value c))
      (Sum.elim (fun i ↦ evalT t (b i)) (fun v ↦ value c v * monomial v.val t)) := by
    obtain ⟨f,hf⟩ := (h t).specialize
    have hz (i) := hf (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at hz
    apply At.preserves (f := f)
    rintro (i|v)
    · exact hz (Sum.inl i)
    · exact F.shift r (t := t) (fun i ↦ hz (Sum.inr i)) v
  obtain ⟨T,H'⟩ := tuple_chart a b fg ho hp
  obtain ⟨u,hu,eu⟩ := H' true
  obtain ⟨v,hv,_⟩ := H' false
  exact ⟨T,u,v,hu,hv,by rw [eu]; exact hs true⟩

theorem main (H : F.Motion) : ∃ c : Char N, Main P c :=
  Weights.main L F.types (fun _ r ↦ F.effective H r)

theorem reduced (H : F.Motion) : Algebra.trdeg k (reducedField N) = ↑(r N) := by
  obtain ⟨c,h⟩ := choice (N := N)
  exact reduced_degree L h (F.effective H h)

end Family
end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent AddMonoidAlgebra Multiplicative
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}
  {L : Lines N}

def uniform (n : ℤ) : D N := ⟨fun _ ↦ n,fun _ ↦ rfl⟩

omit [Fact (2 < N)] in
theorem beta_v {j : ℕ} (hj : 0 < j) (hl : j+1 < N) :
    ∃ v : D N, v.val 1 = 1 ∧ v.val ∈ positive N ∧ embed N v = betaWeight N j := by
  have h := carry_type hj hl
  let v : D N := ⟨_,fun i ↦ (h.2 i).trans (h.2 1).symm⟩
  refine ⟨v,?_,?_,rfl⟩
  · have : Fact (1 < N) := ⟨by omega⟩
    simp [v,carry,ZMod.val_one,ZMod.val_natCast_of_lt (by omega : j < N),show 1+j < N by omega]
  · intro i
    change 0 ≤ carry N j i
    rcases h.1 i with e|e <;> simp [e]

theorem beta_of_types (M : L.CMTypes P) : BetaPeriods P N := by
  obtain ⟨c,r⟩ := choice (N := N)
  have hn := Fact.out (p := 2 < N)
  have R := L.types hn.le M r
  have mem {x : ℂ} {v : D N} (hv : v.val ∈ positive N) (h : L.line x (embed N v)) :
      x ∈ P := by
    obtain ⟨b,e⟩ := L.proportional (L.base h) (L.rep_rad hn.le r v) (value_ne _ _)
    rw [e]
    exact P.mul_mem (P.algebraMap_mem _) (in_ring R v hv)
  constructor
  · apply mem (v := uniform 1) (fun _ ↦ zero_le_one)
    rw [show embed N (uniform 1) = 1 by ext; simp [embed,uniform]]
    exact L.tate
  · intro j hj hl
    obtain ⟨v,_,hv,he⟩ := beta_v hj hl
    apply mem hv
    rw [he]
    exact L.fermat j hj hl

def axis1 (N : ℕ) : (U N → ℤ) →+ ℤ := Pi.evalAddMonoidHom _ 1

theorem moved_line (r : realizes c) (T : Chart k c)
    {x : ℂ} {v : D N} (h : L.line x (embed N v)) :
    ∃ a : T.A, T.axis (axis1 N) a = single (v.val 1) x := by
  have hn := Fact.out (p := 2 < N)
  obtain ⟨b,e⟩ := L.proportional (L.base h) (L.rep_rad hn.le r v) (value_ne _ _)
  refine ⟨algebraMap k T.A b * T.point (ofAdd v),?_⟩
  rw [map_mul,T.axis_const,T.axis_point,single_mul_single,zero_add,e]
  rfl

def tateChart (L : Lines N) (r : realizes c) (T : Chart k c) : Chart k piChar where
  A := T.A
  ft := T.ft
  move := T.axis (axis1 N)
  one := T.axis_one _
  gen v := by
    have e : embed N (uniform (N := N) v.val) = v.val • (1 : U N → ℚ) := by
      ext
      simp [embed,uniform]
    apply moved_line (L := L) r T (v := uniform v.val)
    rw [e,piChar_apply]
    exact L.zpow L.tate _

theorem axes (L : Lines N) (r : realizes c) (H : EffectiveOrbit P c (positive N)) :
    TateOrbit P ∧ FermatOrbit P N := by
  classical
  constructor
  · intro x hx y hy
    obtain ⟨T,u,v,hu,hv,hs⟩ := H x hx y hy
    refine ⟨tateChart L r T,u,v,hu,hv,?_⟩
    intro w hw
    change w ∈ (T.axis (axis1 N) u).coeff.support at hw
    rw [Chart.axis,AlgHom.comp_apply,mapDomainAlgHom_apply,coeff_mapDomain] at hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact hs _ ha 1
  · intro x hx y hy
    obtain ⟨T,u,v,hu,hv,_⟩ := H x hx y hy
    refine ⟨tateChart L r T,u,v,hu,hv,?_⟩
    intro j hj hl
    obtain ⟨w,hw,_,he⟩ := beta_v hj hl
    have h := moved_line (L := L) r T (v := w) (x := beta N j) (by rw [he]; exact L.fermat j hj hl)
    rw [hw] at h
    exact h

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {P : Subalgebra k ℂ}

/-- A single finite-family input per level suffices for both main theorems. -/
def Systems (P : Subalgebra k ℂ) : Prop :=
  ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], ∃ L : Lines N, ∃ F : Family P L, F.Motion

namespace Systems
variable (S : Systems P)
include S

theorem level (N : ℕ) [NeZero N] [Fact (2 < N)] :
    BetaPeriods P N ∧ TateOrbit P ∧ FermatOrbit P N := by
  obtain ⟨L,F,H⟩ := S N
  obtain ⟨c,h⟩ := choice (N := N)
  exact ⟨beta_of_types F.types,axes L h (F.effective H h)⟩

theorem tower : GammaTowerInput P ∧ TateOrbit P := by
  have : Fact (2 < 3) := ⟨by decide⟩
  obtain ⟨b,t,_⟩ := S.level 3
  have all (N : ℕ) (hn : 2 ≤ N) : BetaPeriods P N ∧ FermatOrbit P N := by
    rcases hn.eq_or_lt with e|h
    · subst N
      exact ⟨⟨b.pi_mem,fun _ _ _ ↦ by omega⟩,tate_fermat_two t⟩
    · let : NeZero N := ⟨by omega⟩
      let : Fact (2 < N) := ⟨h⟩
      obtain ⟨a,_,f⟩ := S.level N
      exact ⟨a,f⟩
  exact ⟨⟨fun n h ↦ (all n h).1,fun n h ↦ (all n h).2⟩,t⟩

theorem first : First P := GammaPeriods.first S.tower.1 S.tower.2

theorem second (N : ℕ) [NeZero N] [Fact (2 < N)] :
    (∃ c : Char N, Main P c) ∧ Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  obtain ⟨L,F,H⟩ := S N
  obtain ⟨c,h⟩ := choice (N := N)
  exact ⟨F.main H,F.reduced H,trdeg_K L h (F.effective H h)⟩

end Systems
end GammaPeriods.Weights
