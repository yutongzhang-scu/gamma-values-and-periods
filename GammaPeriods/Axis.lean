import GammaPeriods.Order
import GammaPeriods.Orbit

noncomputable section
open Real
namespace GammaPeriods

namespace Descent
open AddMonoidAlgebra Multiplicative

variable {B L H : Type} [Field B] [Field L] [Algebra B L] [AddCommGroup H]
variable {D : AddSubgroup H} {c : Multiplicative D →* L}

namespace Chart
variable (T : Chart B c) (e : H →+ ℤ)

def axis := (mapDomainAlgHom B L e).comp T.move

@[simp] theorem axis_one (u : T.A) : atOne B (T.axis e u) = (u : L) := by
  rw [axis, AlgHom.comp_apply, ← T.one u]
  generalize T.move u = p
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a b p _ _ ih =>
    rw [map_add, map_add, map_add, ih]
    rw [mapDomainAlgHom_apply, mapDomain_single, atOne_single, atOne_single]

theorem axis_ne {u : T.A} (hu : (u : L) ≠ 0) : T.axis e u ≠ 0 := by
  intro he
  apply hu
  rw [← T.axis_one e, he, map_zero]

theorem axis_nonneg {u : T.A} (hu : (u : L) ≠ 0)
    (h : ∀ a ∈ (T.move u).coeff.support, 0 ≤ e a) : 0 ≤ ord (T.axis e u) := by
  have hs := ord_mem (T.axis_ne e hu)
  rw [axis, AlgHom.comp_apply, mapDomainAlgHom_apply, coeff_mapDomain] at hs
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  exact he ▸ h a ha

theorem axis_const (b : B) : T.axis e (algebraMap B T.A b) = single 0 (algebraMap B L b) := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, one_def]
  simp [Algebra.smul_def]

theorem axis_point (v : D) :
    T.axis e (T.point (ofAdd v)) = single (e v) (value c v) := by simp [axis]

theorem axis_relation {u t : T.A} (hu : (u : L) ≠ 0) (ht : (t : L) ≠ 0)
    {b : B} (hb : b ≠ 0) (v : D) (n : ℕ)
    (h : ((u : L) / (t : L))^n = algebraMap B L b * value c v) :
    (n : ℤ) * (ord (T.axis e u) - ord (T.axis e t)) = e v := by
  have he : u^n = algebraMap B T.A b * T.point (ofAdd v) * t^n := by
    apply Subtype.ext
    rw [div_pow, div_eq_iff (pow_ne_zero _ ht)] at h
    exact h
  have hh := congrArg (fun a ↦ ord (T.axis e a)) he
  have h1 := (map_ne_zero (algebraMap B L)).mpr hb
  have h2 := mul_ne_zero h1 (value_ne c v)
  simp only [map_pow, map_mul, axis_const, axis_point, single_mul_single, zero_add,
    ord_mul (single_ne_zero.mpr h2) (pow_ne_zero _ (T.axis_ne e ht)),
    ord_single _ h2, ord_pow (T.axis_ne e hu), ord_pow (T.axis_ne e ht)] at hh
  rw [mul_sub,hh,add_sub_cancel_right]
end Chart

variable {P : Subalgebra B L} {E : AddSubmonoid H}
theorem orbit_dvd (O : EffectiveOrbit P c E) (e : H →+ ℤ)
    {x : L} (hx : x ∈ Fr P) (hx0 : x ≠ 0)
    {b : B} (hb : b ≠ 0) (v : D) (n : ℕ)
    (h : x ^ n = algebraMap B L b * value c v) : (n : ℤ) ∣ e v := by
  obtain ⟨a,ha,t,ht,ht',rfl⟩ := mem_Fr.mp hx
  obtain ⟨T,u,t,rfl,rfl,_⟩ := O a ha t ht
  have hu : (u : L) ≠ 0 := fun he ↦ hx0 (by rw [he,zero_div])
  exact ⟨_,(T.axis_relation e hu ht' hb v n h).symm⟩

theorem orbit_nonneg (O : EffectiveOrbit P c E) (e : H →+ ℤ) (he : ∀ z ∈ E, 0 ≤ e z)
    {x : L} (hx : x ∈ P) (hx0 : x ≠ 0)
    {b : B} (hb : b ≠ 0) (v : D) (n : ℕ)
    (h : x ^ n = algebraMap B L b * value c v) :
    ∃ z : ℤ, 0 ≤ z ∧ e v = (n : ℤ) * z := by
  obtain ⟨T,u,_,rfl,_,hs⟩ := O x hx 1 P.one_mem
  refine ⟨_,T.axis_nonneg e hx0 (fun a ha ↦ he a (hs _ ha)),?_⟩
  have hh := T.axis_relation e hx0 (t := 1) (by simp) hb v n (by simpa)
  simpa only [map_one,ord_one,sub_zero] using hh.symm

end Descent

end GammaPeriods
