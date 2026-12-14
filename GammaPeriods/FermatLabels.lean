import GammaPeriods.FermatProjector

noncomputable section
namespace GammaPeriods.Fermat
variable {N : ℕ} {ζ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]


def Label.bar (i : Label N) : Label N :=
  ⟨N-i.a,N-i.b,by have := i.la; omega,by have := i.lb; omega,
    by have := i.ha; have := i.la; omega,by have := i.hb; have := i.lb; omega,
    by have := i.eligible; have := i.la; have := i.lb; omega⟩

@[simp] theorem Label.bar_bar (i : Label N) : i.bar.bar = i := by
  have := i.la
  have := i.lb
  ext <;> simp only [bar] <;> omega

theorem Label.bar_lt (i : Label N) : i.bar.a + i.bar.b < N ↔ N < i.a + i.b := by
  have := i.la
  have := i.lb
  simp only [bar]
  omega

theorem Label.bar_first (i : Label N) : i.bar.first = 1 - i.first := by
  have := i.eligible
  simp only [first,bar_lt]
  split_ifs <;> omega

def Hol (N : ℕ) := {i : Label N // i.a + i.b < N}

def triangle (N : ℕ) : Hol N ≃ Σ m : Fin (N-1), Fin m.val where
  toFun i :=
    let z := i.val
    have ha : 0 < z.a := z.ha
    have hb : 0 < z.b := z.hb
    have h : z.a + z.b < N := i.property
    ⟨⟨z.a + z.b - 1,by omega⟩,⟨z.a-1,by dsimp; omega⟩⟩
  invFun i :=
    let a := i.2.val+1
    let b := i.1.val-i.2.val
    ⟨⟨a,b,by omega,by omega,by omega,by omega,by omega⟩,by dsimp; omega⟩
  left_inv i := by
    apply Subtype.ext
    have := i.val.ha
    have := i.val.hb
    apply Label.ext <;> dsimp <;> omega
  right_inv i := by
    obtain ⟨m,a⟩ := i
    apply Sigma.ext
    · apply Fin.ext
      dsimp
      omega
    · apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
      rfl

instance : Fintype (Hol N) := Fintype.ofEquiv _ (triangle N).symm

theorem hol_count (N : ℕ) : Fintype.card (Hol N) = (N-1)*(N-2)/2 := by
  rw [Fintype.card_congr (triangle N),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i),Finset.sum_range_id]
  rfl

def halves (N : ℕ) : Label N ≃ Hol N ⊕ Hol N where
  toFun i := if h : i.a + i.b < N then .inl ⟨i,h⟩
    else .inr ⟨i.bar,i.bar_lt.mpr (by have := i.eligible; omega)⟩
  invFun := Sum.elim Subtype.val (fun x ↦ x.val.bar)
  left_inv i := by dsimp only; split <;> simp [Sum.elim]
  right_inv i := by
    rcases i with i | i
    · simp [Sum.elim,i.property]; rfl
    · have h := i.property
      have hn : ¬i.val.bar.a + i.val.bar.b < N := by rw [Label.bar_lt]; omega
      simp [Sum.elim,hn]; rfl

instance : Fintype (Label N) := Fintype.ofEquiv _ (halves N).symm

theorem label_count (N : ℕ) : Fintype.card (Label N) = 2 * ((N-1)*(N-2)/2) := by
  rw [Fintype.card_congr (halves N),Fintype.card_sum,hol_count,two_mul]

/-- Different pairs of diagonal characters are independent, by the
explicit double Fourier projector. -/
theorem independent {ι : Type} [Fintype ι] (u : ι → Label N) (hu : Function.Injective u)
    (hz : IsPrimitiveRoot ζ N) (X Y : Module.End ℂ V) (v : ι → V)
    (hn : ∀ i, v i ≠ 0)
    (hx : ∀ i, X (v i) = ζ^(u i).a • v i) (hy : ∀ i, Y (v i) = ζ^(u i).b • v i) :
    LinearIndependent ℂ v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have e := congrArg (projector N ζ (u i).a (u i).b X Y) h
  rw [map_zero,map_sum,Finset.sum_eq_single i] at e
  · rw [map_smul,projector_apply hz (u i).la (u i).lb (u i).la (u i).lb (hx i) (hy i),
      ite_eq_left ⟨rfl,rfl⟩] at e
    exact (smul_eq_zero.mp e).resolve_right (hn i)
  · intro j _ hne
    rw [map_smul,projector_apply hz (u i).la (u i).lb (u j).la (u j).lb (hx j) (hy j),
      ite_eq_right (fun e ↦ hne (hu (Label.ext e.1 e.2)).symm),smul_zero]
  · simp

/-- The genus formula suffices to turn the computed characters into
a basis. This also applies to the holomorphic half alone. -/
def holBasis [Fact (2 < N)] (hz : IsPrimitiveRoot ζ N)
    (X Y : Module.End ℂ V) (v : Hol N → V) (hn : ∀ i, v i ≠ 0)
    (hx : ∀ i, X (v i) = ζ^i.val.a • v i) (hy : ∀ i, Y (v i) = ζ^i.val.b • v i)
    (genus : Module.finrank ℂ V = (N-1)*(N-2)/2) :
    Module.Basis (Hol N) ℂ V := by
  have h := Fact.out (p := 2 < N)
  have : Nonempty (Hol N) := ⟨⟨⟨1,1,by decide,by decide,by omega,by omega,by omega⟩,h⟩⟩
  have l := independent (ι := Hol N) (fun i ↦ i.val) (fun _ _ e ↦ Subtype.ext e) hz X Y v hn hx hy
  exact Module.Basis.mk l (l.span_eq_top_of_card_eq_finrank
    ((hol_count N).trans genus.symm)).ge

/-- The H¹ basis follows from eigenvectors and the dimension of H¹. -/
def Diagonal.fromGenus [Fact (2 < N)] (hz : IsPrimitiveRoot ζ N)
    (X Y : Module.End ℂ V) (v : Label N → V) (hn : ∀ i, v i ≠ 0)
    (hx : ∀ i, X (v i) = ζ^i.a • v i) (hy : ∀ i, Y (v i) = ζ^i.b • v i)
    (dim : Module.finrank ℂ V = 2*((N-1)*(N-2)/2)) : Diagonal N ζ V := by
  have h := Fact.out (p := 2 < N)
  have : Nonempty (Label N) := ⟨⟨1,1,by decide,by decide,by omega,by omega,by omega⟩⟩
  have l := independent id Function.injective_id hz X Y v hn hx hy
  exact ⟨X,Y,Module.Basis.mk l (l.span_eq_top_of_card_eq_finrank
    ((label_count N).trans dim.symm)).ge,
    fun i ↦ by simpa only [Module.Basis.mk_apply] using hx i,
    fun i ↦ by simpa only [Module.Basis.mk_apply] using hy i⟩

theorem character_bar {a : ℕ} (hz : IsPrimitiveRoot ζ N) (ha : a < N) :
    starRingEnd ℂ (ζ^a) = ζ^(N-a) := by
  have hn : N ≠ 0 := by omega
  rw [map_pow,← Complex.inv_eq_conj (hz.norm'_eq_one hn),inv_pow]
  apply (inv_eq_of_mul_eq_one_right _)
  rw [← pow_add,Nat.add_sub_of_le ha.le,hz.pow_eq_one]

/-- A vector and its complex conjugate fill the two halves, with the
complementary rotation characters. -/
def extend (v : Hol N → V) (c : V → V) (i : Label N) : V :=
  if h : i.a + i.b < N then v ⟨i,h⟩
  else c (v ⟨i.bar, i.bar_lt.mpr (by have := i.eligible; omega)⟩)

omit [Module ℂ V] in
theorem extend_ne (v : Hol N → V) (c : V → V) (h : ∀ i, v i ≠ 0)
    (hc : ∀ x ≠ 0, c x ≠ 0) (i : Label N) : extend v c i ≠ 0 := by
  unfold extend
  split
  · exact h _
  · exact hc _ (h _)

theorem extend_character (hz : IsPrimitiveRoot ζ N) (v : Hol N → V) (c : V → V)
    (hc : ∀ (z : ℂ) x, c (z • x) = starRingEnd ℂ z • c x)
    (X : Module.End ℂ V) (hx : ∀ x, X (c x) = c (X x))
    (e : Label N → ℕ) (he : ∀ i, e i < N) (hb : ∀ i, e i.bar = N - e i)
    (hv : ∀ i, X (v i) = ζ ^ e i.val • v i) (i : Label N) :
    X (extend v c i) = ζ ^ e i • extend v c i := by
  unfold extend
  split
  · exact hv _
  rename_i hl
  let j : Hol N := ⟨i.bar, i.bar_lt.mpr (by have := i.eligible; omega)⟩
  change X (c (v j)) = ζ ^ e i • c (v j)
  rw [hx,hv,hc,character_bar hz (he _),show j.val = i.bar from rfl,hb,Nat.sub_sub_self (he i).le]

/-- Geometric data on just the holomorphic half of H¹. The dimension
is the usual twice-genus formula for a smooth plane curve. -/
structure Holomorphic (N : ℕ) (ζ : ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  X : Module.End ℂ V
  Y : Module.End ℂ V
  v : Hol N → V
  c : V → V
  nonzero : ∀ i, v i ≠ 0
  conjugate : ∀ x ≠ 0, c x ≠ 0
  anti : ∀ (z : ℂ) x, c (z • x) = starRingEnd ℂ z • c x
  cx : ∀ x, X (c x) = c (X x)
  cy : ∀ x, Y (c x) = c (Y x)
  hx : ∀ i, X (v i) = ζ^i.val.a • v i
  hy : ∀ i, Y (v i) = ζ^i.val.b • v i
  dim : Module.finrank ℂ V = 2*((N-1)*(N-2)/2)

def Holomorphic.diagonal [Fact (2 < N)] (D : Holomorphic N ζ V)
    (hz : IsPrimitiveRoot ζ N) : Diagonal N ζ V :=
  Diagonal.fromGenus hz D.X D.Y (extend D.v D.c)
    (extend_ne _ _ D.nonzero D.conjugate)
    (extend_character hz D.v D.c D.anti _ D.cx Label.a Label.la (fun _ ↦ rfl) D.hx)
    (extend_character hz D.v D.c D.anti _ D.cy Label.b Label.lb (fun _ ↦ rfl) D.hy) D.dim

end GammaPeriods.Fermat
