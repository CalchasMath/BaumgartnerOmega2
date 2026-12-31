module

public import Mathlib.Analysis.Real.Cardinality
public import BAOmega2.Rows

@[expose] public section

/-! # Binary names and the ordinary order on the real line -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2
open Set Cardinal Function

def DenseOrder (κ : Cardinal.{0}) (X : Set ℝ) :=
  Nonempty X ∧ NoMinOrder X ∧ NoMaxOrder X ∧ ∀ a b : X, a < b → #(Ioo a b) = κ

def BA (κ : Cardinal.{0}) : Prop :=
  κ ≤ 2 ^ ℵ₀ ∧ ∀ X Y : Set ℝ, DenseOrder κ X → DenseOrder κ Y → Nonempty (X ≃o Y)

variable {κ : Cardinal.{0}} {X Y : Set ℝ}

/-- The size of the entire order follows from the open-interval condition. -/
theorem DenseOrder.card (h : DenseOrder κ X) (inf : ℵ₀ ≤ κ) : #X = κ := by
  let := h.2.1
  let := h.2.2.1
  let box (p : X × X) := Ioo p.1 p.2
  obtain ⟨T,small,eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    box (fun _ => isOpen_Ioo)
  have cover : ⋃ p, box p = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha⟩ := exists_lt x
    obtain ⟨b,hb⟩ := exists_gt x
    exact mem_iUnion.mpr ⟨(a,b),ha,hb⟩
  have bound := smallCountableUnion inf small box (by
    intro p _
    rcases lt_or_ge p.1 p.2 with l|l
    · exact (h.2.2.2 _ _ l).le
    · simp [box,Ioo_eq_empty_of_le l])
  rw [eq,cover,mk_univ] at bound
  obtain ⟨a⟩ := h.1
  obtain ⟨b, hab⟩ := exists_gt a
  exact le_antisymm bound ((h.2.2.2 _ _ hab).symm.trans_le (mk_set_le _))

end BAOmega2

namespace BAOmega2.Calibration
open Set Cardinal Function Order TreeProperty
open Internal

/-- The bit positions in the Boolean calculation are ordered as ω. -/
def digits : ℕ ≃o Idx (ℵ₀ : Cardinal.{0}) :=
  OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp
    (Ordinal.type_nat_lt.trans (ord_aleph0.symm.trans (Ordinal.type_toType _).symm))))

variable {κ : Cardinal.{0}} {X Y : Set ℝ} {R S : Internal.Rows Prop κ}

theorem prop_iff (P Q : Prop) : bihimp P Q ↔ (P ↔ Q) :=
  ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.mpr,h.mp⟩⟩

theorem lex_prop (R : Internal.Rows Prop κ) (x y : Idx κ) :
    lex R x y ↔ ∃ n, ¬R x n ∧ R y n ∧ ∀ m, m < n → (R x m ↔ R y m) := by
  simp only [lex, iSup_Prop_eq, iInf_Prop_eq, inf_Prop_eq]
  refine exists_congr fun n => and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun m => ?_))
  by_cases lt : m < n
  · rw [ite_eq_left lt, imp_iff_right lt, prop_iff]
  · rw [ite_eq_right lt]
    exact ⟨fun _ l => (lt l).elim, fun _ => trivial⟩

def Writes (R : Internal.Rows Prop κ) (e : Idx κ ≃ X) : Prop :=
  ∀ x y, lex R x y ↔ e x < e y

/-- Rational cuts give the forward coding. The Boolean comparison lemma
already says that two incomparable rows agree at every digit. -/
theorem from_real (e : Idx κ ≃ X) : ∃ R, Writes R e := by
  obtain ⟨q,sur⟩ := exists_surjective_nat ℚ
  let R : Internal.Rows Prop κ := fun x n => (q (digits.symm n) : ℝ) < e x
  have lt (x y) (h : lex R x y) : e x < e y := by
    obtain ⟨n,a,b,_⟩ := (lex_prop R x y).mp h
    exact show (e x : ℝ) < e y from lt_of_le_of_lt (le_of_not_gt a) b
  refine ⟨R,fun x y => ⟨lt x y,fun h => ?_⟩⟩
  by_contra bad
  have none : ⊤ ≤ (lex R x y ⊔ lex R y x)ᶜ := fun _ p =>
    Or.elim p bad (fun r => h.not_gt (lt _ _ r))
  obtain ⟨r,a,b⟩ := exists_rat_btwn (show (e x : ℝ) < e y from h)
  obtain ⟨i,rfl⟩ := sur r
  have same := (prop_iff _ _).mp (Iteration.coincide none (digits i) trivial)
  simp only [R,OrderIso.symm_apply_apply] at same
  exact a.not_gt (same.mpr b)

/-- Ternary Cantor coding in the other direction. -/
theorem to_real (h : Apart ⊤ R) : ∃ (X : Set ℝ) (e : Idx κ ≃ X), Writes R e := by
  let f (x : Idx κ) := cantorFunction (1/3) (fun n => decide (R x (digits n)))
  have lt (x y) (a : lex R x y) : f x < f y := by
    obtain ⟨n,hx,hy,pre⟩ := (lex_prop R x y).mp a
    refine increasing_cantorFunction (by norm_num) (by norm_num) (n := digits.symm n) ?_ ?_ ?_
    · exact fun i hi => decide_eq_decide.mpr (pre _ (digits.lt_symm_apply.mp hi))
    · simp [hx]
    · simp [hy]
  have inj : Injective f := by
    intro x y eq
    by_contra ne
    exact Or.elim (h _ _ ne trivial) (fun a => (lt _ _ a).ne eq) (fun a => (lt _ _ a).ne eq.symm)
  refine ⟨_,Equiv.ofInjective _ inj,fun x y => ⟨lt x y,fun l => ?_⟩⟩
  change f x < f y at l
  exact Or.resolve_right (h x y (ne_of_apply_ne f l.ne) trivial)
    fun a => (lt _ _ a).not_gt l

theorem continuum :
    (∃ R : Internal.Rows Prop κ, Apart ⊤ R) ↔ κ ≤ 2 ^ ℵ₀ := by
  have eq : #(Idx κ) = κ := mk_ord_toType _
  have card : #ℝ = 2 ^ ℵ₀ := mk_real
  conv_rhs => rw [← card,← eq]
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨X,e,_⟩ := to_real h
    exact (mk_congr e).trans_le (mk_set_le _)
  · intro le
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp le
    let e := Equiv.ofInjective f f.injective
    obtain ⟨R,h⟩ := from_real e
    refine ⟨R,fun x y ne _ => Or.imp (h _ _).mpr (h _ _).mpr (lt_or_gt_of_ne (e.injective.ne ne))⟩

variable {e : Idx κ ≃ X} {d : Idx κ ≃ Y}

private theorem size_cofinal (reg : κ.IsRegular) (s : Set (Idx κ)) :
    #s = κ ↔ IsCofinal s := by
  constructor
  · intro eq
    by_contra bad
    obtain ⟨t,ht⟩ := not_isCofinal_iff.mp bad
    exact (mk_predecessors_lt κ t).not_ge (eq.symm.trans_le (mk_le_mk_of_subset (fun x => ht x)))
  · intro h
    have cof : Order.cof (Idx κ) = κ := (Ordinal.cof_toType _).trans reg.cof_ord
    exact le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) (cof.symm.trans_le (cof_le h))

theorem Writes.interval (h : Writes R e) (x y : Idx κ) :
    #{z | lex R x z ∧ lex R z y} = #(Ioo (e x) (e y)) :=
  mk_congr (e.subtypeEquiv fun z => and_congr (h x z) (h z y))

theorem Writes.full (h : Writes R e) (reg : κ.IsRegular) :
    Full ⊤ R ↔ DenseOrder κ X := by
  constructor
  · intro a
    have n : Nonempty (Idx κ) := mk_ne_zero_iff.mp (by rw [Idx, mk_ord_toType]; exact reg.ne_zero)
    refine ⟨n.map e, ⟨?_⟩, ⟨?_⟩, ?_⟩
    · intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      have b := a.left i trivial
      rw [iSup_Prop_eq] at b
      exact b.imp' e (fun j h' => (h j i).mp h')
    · intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      have b := a.right i trivial
      rw [iSup_Prop_eq] at b
      exact b.imp' e (fun j h' => (h i j).mp h')
    intro x y lt
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [← h.interval, size_cofinal reg]
    intro t
    have b := a.large i j t ⟨trivial, (h i j).mpr lt⟩
    simp only [iSup_Prop_eq, inf_Prop_eq] at b
    obtain ⟨z,le,hz⟩ := b
    exact ⟨z,hz,le⟩
  · intro a
    let := a.2.1
    let := a.2.2.1
    constructor
    · intro x y ne _
      exact (lt_or_gt_of_ne (e.injective.ne ne)).imp (h x y).mpr (h y x).mpr
    · intro i _
      obtain ⟨x,hx⟩ := exists_lt (e i)
      obtain ⟨j,rfl⟩ := e.surjective x
      rw [iSup_Prop_eq]
      exact ⟨j,(h j i).mpr hx⟩
    · intro i _
      obtain ⟨x,hx⟩ := exists_gt (e i)
      obtain ⟨j,rfl⟩ := e.surjective x
      rw [iSup_Prop_eq]
      exact ⟨j,(h i j).mpr hx⟩
    · intro i j t ht
      obtain ⟨z,hz,le⟩ := (size_cofinal reg _).mp
        ((h.interval i j).trans (a.2.2.2 _ _ ((h i j).mp ht.2))) t
      simp only [iSup_Prop_eq, inf_Prop_eq]
      exact ⟨z,le,hz⟩

private theorem positive {P : Prop} (p : P) : P ≠ ⊥ :=
  fun eq => (show ¬(⊥ : Prop) from id) (eq ▸ p)

private theorem positive_top {P : Prop} (h : P ≠ ⊥) : P = ⊤ :=
  propext (iff_true_intro (by_contra fun hn => h (propext (iff_false_intro hn))))

theorem Writes.matching (h : Writes R e) (k : Writes S d) :
    Nonempty (Match ⊤ R S) ↔ Nonempty (X ≃o Y) := by
  constructor
  · rintro ⟨m⟩
    have all (x) : ∃ y, m.F x y := by simpa only [iSup_Prop_eq] using m.domain x trivial
    choose f hf using all
    have uniq (x y) (hy : m.F x y) : f x = y :=
      m.single _ _ _ (positive ⟨trivial,hf x,hy⟩)
    have inj : Injective f := fun x y eq =>
      m.injective (f x) x y (positive ⟨trivial,hf x,eq.symm ▸ hf y⟩)
    have sur : Surjective f := by
      intro y
      have a := m.range y trivial
      rw [iSup_Prop_eq] at a
      exact a.imp fun x h' => uniq x y h'
    let g := e.symm.trans ((Equiv.ofBijective f ⟨inj,sur⟩).trans d)
    refine ⟨OrderIso.ofRelIsoLT ⟨g, ?_⟩⟩
    intro x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    have same := (prop_iff _ _).mp (m.aligned i j (f i) (f j) ⟨trivial,hf i,hf j⟩)
    simpa [g,Equiv.ofBijective] using ((k (f i) (f j)).symm.trans (same.symm.trans (h i j)))
  · rintro ⟨g⟩
    let f := e.trans (g.toEquiv.trans d.symm)
    refine ⟨⟨fun i j => f i = j, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i _
      rw [iSup_Prop_eq]
      exact ⟨_,rfl⟩
    · intro j _
      rw [iSup_Prop_eq]
      exact f.surjective j
    · intro i j l ne
      have pos := of_not_not fun hn => ne (propext ⟨hn,False.elim⟩)
      exact pos.2.1.symm.trans pos.2.2
    · intro i j l ne
      have pos := of_not_not fun hn => ne (propext ⟨hn,False.elim⟩)
      exact f.injective (pos.2.1.trans pos.2.2.symm)
    · rintro i j a b ⟨_,rfl,rfl⟩
      apply (prop_iff _ _).mpr
      rw [h,k]
      simp [f]

theorem calibration (reg : κ.IsRegular) : Solves Prop κ ↔ BAOmega2.BA κ := by
  constructor
  · intro a
    refine ⟨continuum.mp a.continuum, fun X Y hx hy => ?_⟩
    obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans (hx.card reg.aleph0_le).symm)
    obtain ⟨d⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans (hy.card reg.aleph0_le).symm)
    obtain ⟨R,h⟩ := from_real e
    obtain ⟨S,k⟩ := from_real d
    obtain ⟨q,_,ne,m⟩ := a.pairs ⊤ top_ne_bot R S ((h.full reg).mpr hx) ((k.full reg).mpr hy)
    have eq : q = ⊤ := positive_top ne
    exact (h.matching k).mp (eq ▸ m)
  · intro a
    refine ⟨continuum.mpr a.1, fun p ne R S hr hs => ?_⟩
    have eq : p = ⊤ := positive_top ne
    subst p
    obtain ⟨X,e,h⟩ := to_real hr.diff
    obtain ⟨Y,d,k⟩ := to_real hs.diff
    exact ⟨⊤,le_rfl,top_ne_bot,(h.matching k).mpr
      (a.2 X Y ((h.full reg).mp hr) ((k.full reg).mp hs))⟩

/-- On the two-element Boolean algebra our ground-side criterion
agrees with the usual formulation for actual subsets of ℝ. -/
theorem omegaTwo : Solves Prop (ℵ_ 2) ↔ BAOmega2.BA (ℵ_ 2) :=
  calibration (by simpa only [one_add_one_eq_two] using
    isRegular_aleph_add_one (1 : Ordinal.{0}))

end BAOmega2.Calibration
