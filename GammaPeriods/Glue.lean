import GammaPeriods.Limit

noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Descent
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

variable (z : limit P)

abbrev inverseAt (n : Level) : Gal(L P n / Fr P) :=
  (chi H n).symm (z.val n)

abbrev f (n : Level) : L P n →ₐ[Fr P] E P :=
  (inc P n).comp (inverseAt H z n).toAlgHom

theorem agree {n m : Level} (h : n.val ∣ m.val) :
    f H z n = (f H z m).comp (inclusion (mono H n m h)) := by
  apply (compat H h (inverseAt H z n) (inverseAt H z m)).mpr
  simp only [inverseAt,MulEquiv.apply_symm_apply]
  exact z.property n m h

theorem agree' (n m : Level) (h : L P n ≤ L P m) :
    f H z n = (f H z m).comp (inclusion h) := by
  obtain ⟨r,a,b⟩ := common n m
  rw [agree H z a,agree H z b,AlgHom.comp_assoc (f H z r) (inclusion (mono H m r b)),inc_comp]

def glue : E P →ₐ[Fr P] E P :=
  Subalgebra.iSupLift (fun n ↦ (L P n).toSubalgebra) (dir H)
    (f H z) (agree' H z) (E P).toSubalgebra (toSubalgebra_iSup_of_directed (dir H)).le

theorem glue_aux {K F D : Type} [Field K] [Field F] [Field D] [Algebra K F] [Algebra K D]
    {A : Level → IntermediateField K F} (d : Directed (· ≤ ·) A)
    (s : ∀ n, A n →ₐ[K] D) (hs : ∀ n m (h : A n ≤ A m), s n = (s m).comp (inclusion h))
    (n : Level) (y : A n) :
    Subalgebra.iSupLift (fun m ↦ (A m).toSubalgebra) d s hs (iSup A).toSubalgebra
      (toSubalgebra_iSup_of_directed d).le (inclusion (le_iSup A n) y) = s n y :=
  Subalgebra.iSupLift_of_mem (fun m ↦ (A m).toSubalgebra) (dir := d) (f := s)
    (hf := hs) (T := (iSup A).toSubalgebra)
    (hT := (toSubalgebra_iSup_of_directed d).le)
    (i := n) (inclusion (le_iSup A n) y) y.property

theorem glue_eq (n : Level) (y : L P n) : glue H z (inc P n y) = f H z n y :=
  glue_aux (dir H) (f H z) (agree' H z) n y

theorem onto : Function.Surjective (glue H z) := by
  intro y
  obtain ⟨n,hy⟩ := mem_union H y
  let t : L P n := ⟨y,hy⟩
  obtain ⟨u,hu⟩ := (inverseAt H z n).surjective t
  refine ⟨inc P n u, ?_⟩
  rw [glue_eq]
  exact congrArg (inc P n) hu

def auto : Gal(E P / Fr P) := AlgEquiv.ofBijective (glue H z) ⟨(glue H z).injective,onto H z⟩

theorem toLimit_auto : toLimit H (auto H z) = z := by
  apply Subtype.ext
  funext n
  rw [toLimit_apply]
  suffices res H n (auto H z) = inverseAt H z n by
    rw [this, inverseAt, MulEquiv.apply_symm_apply]
  apply AlgEquiv.ext
  intro y
  apply inclusion_injective (leE P n)
  exact (res_eq H n (auto H z) y).trans (glue_eq H z n y)

/-- The Galois group is the inverse limit of the groups of roots of unity. -/
def galoisEquiv : Gal(E P / Fr P) ≃* limit P :=
  MulEquiv.ofBijective (toLimit H) ⟨inj H,fun z ↦ ⟨auto H z,toLimit_auto H z⟩⟩
end GammaPeriods.Tower
