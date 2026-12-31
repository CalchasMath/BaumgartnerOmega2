module

public import NoAronszajn.ModelsOfZFC.SmallModels
public import NoAronszajn.BooleanModels.WellFoundedModel
public import NoAronszajn.BooleanModels.CardinalsInTheUniverse

@[expose] public section

/-! # The internal sentence and the countable transitive model

The scheme and collapse proofs adapt Calchas’s NoAronszajn/ModelsOfZFC/SmallModels.lean
under the Apache 2.0 license to the two sentences used here. -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Internal
section
open NoAronszajn
variable {M : Type*} (E : M → M → Prop)

/-- k is the first ordinal which does not inject into a. -/
def Next (a k : M) : Prop :=
  IsOrdinal E k ∧ ¬ Injects E k a ∧ ∀ x, E x k → Injects E x a

/-- Strict lexicographic comparison, using the first differing bit. -/
def Before (w r x y : M) : Prop :=
  ∃ n, E n w ∧ ¬Rel E r x n ∧ Rel E r y n ∧
    ∀ m, E m n → (Rel E r x m ↔ Rel E r y m)

/-- The rows form a family of k distinct reals. -/
def Distinct (w k r : M) : Prop :=
  ∀ x, E x k → ∀ y, E y k → x ≠ y → Before E w r x y ∨ Before E w r y x

def Injection (k f : M) : Prop :=
  IsFunction E f k k ∧ ∀ x y z, Rel E f x z → Rel E f y z → x = y

/-- An interval in k has size at most k. For the lower bound we
exhibit an injection of k into that interval. -/
def Big (w k r x y : M) : Prop :=
  ∃ f, Injection E k f ∧ ∀ a b, Rel E f a b → Before E w r x b ∧ Before E w r b y

def Dense (w k r : M) : Prop :=
  Distinct E w k r ∧
  (∀ x, E x k → (∃ y, E y k ∧ Before E w r y x) ∧ (∃ z, E z k ∧ Before E w r x z)) ∧
  ∀ x, E x k → ∀ y, E y k → Before E w r x y → Big E w k r x y

def Iso (w k r s : M) : Prop :=
  ∃ f, IsBijection E f k k ∧ ∀ x y a b, Rel E f x a → Rel E f y b →
    (Before E w r x y ↔ Before E w s a b)

def At (w k : M) : Prop :=
  (∃ r, Distinct E w k r) ∧ ∀ r s, Dense E w k r → Dense E w k s → Iso E w k r s

/-- The first conjunct of At asserts the continuum bound. -/
def BA : Prop :=
  ∃ w a k, IsOmega E w ∧ Next E w a ∧ Next E a k ∧ At E w k
end

section
open NoAronszajn OneFormula

section
variable {M N : Type*} {E : M → M → Prop} {D : N → N → Prop} {n : ℕ}

theorem before_formula (w r x y : Fin n) : OneFormula D E n
    (fun v => Before D (v w) (v r) (v x) (v y))
    (fun v => Before E (v w) (v r) (v x) (v y)) := by
  one_formula [rel _ _ _]

theorem distinct_formula (w k r : Fin n) : OneFormula D E n
    (fun v => Distinct D (v w) (v k) (v r))
    (fun v => Distinct E (v w) (v k) (v r)) := by
  one_formula [before_formula _ _ _ _]

theorem dense_formula (w k r : Fin n) : OneFormula D E n
    (fun v => Dense D (v w) (v k) (v r))
    (fun v => Dense E (v w) (v k) (v r)) := by
  one_formula [distinct_formula _ _ _, isFunction _ _ _, rel _ _ _, before_formula _ _ _ _]

theorem iso_formula (w k r s : Fin n) : OneFormula D E n
    (fun v => Iso D (v w) (v k) (v r) (v s))
    (fun v => Iso E (v w) (v k) (v r) (v s)) := by
  one_formula [isBijection _ _ _, rel _ _ _, before_formula _ _ _ _]

theorem sentence (D : N → N → Prop) (E : M → M → Prop) :
    OneFormula D E 0 (fun _ => BA D) (fun _ => BA E) := by
  one_formula [isOrdinal _, injects _ _, distinct_formula _ _ _,
    dense_formula _ _ _, iso_formula _ _ _ _]

theorem elementary_sentence {P Q : Prop}
    (φ : OneFormula D E 0 (fun _ => P) (fun _ => Q)) (z : ZFC E) (h : Q) (f : N → M)
    (el : ∀ {n : ℕ} (φ : Formula n) (v : Fin n → N),
      φ.Holds D v ↔ φ.Holds E fun i ↦ f (v i)) : ZFC D ∧ P := by
  have down {n : ℕ} {P : (Fin n → N) → Prop} {Q : (Fin n → M) → Prop} (h : OneFormula D E n P Q)
      (v : Fin n → N) (q : Q fun i ↦ f (v i)) : P v := by
    obtain ⟨φ, a, b⟩ := h
    exact (a v).mp ((el φ v).mpr ((b _).mpr q))
  have closed {P Q : Prop} (h : OneFormula D E 0 (fun _ ↦ P) fun _ ↦ Q) (q : Q) : P :=
    down h Fin.elim0 q
  constructor
  · exact {
      extensionality := closed (by one_formula) z.extensionality
      foundation := closed (by one_formula) z.foundation
      pairing := closed (by one_formula) z.pairing
      union := closed (by one_formula) z.union
      powerset := closed (by one_formula) z.powerset
      infinity := closed (by one_formula) z.infinity
      separation := fun n φ p x ↦ by
        have h : OneFormula D E (n + 1) (fun v ↦ ∃ y, ∀ u, D u y ↔ D u (v (Fin.last n)) ∧
            φ.Holds D (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v i.castSucc) u))
            fun v ↦ ∃ y, ∀ u, E u y ↔ E u (v (Fin.last n)) ∧
              φ.Holds E (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v i.castSucc) u) := by
          one_formula [holds₁ _ _ _]
        simpa using down h (Fin.snoc (α := fun _ ↦ N) p x) (by simpa using z.separation n φ _ (f x))
      replacement := fun n φ p x ↦ by
        have h : OneFormula D E (n + 1) (fun v ↦ (∀ u, D u (v (Fin.last n)) → ∃! w, φ.Holds D
              (Fin.snoc (α := fun _ ↦ N) (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v i.castSucc) u) w)) →
            ∃ y, ∀ w, D w y ↔ ∃ u, D u (v (Fin.last n)) ∧ φ.Holds D
              (Fin.snoc (α := fun _ ↦ N) (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v i.castSucc) u) w))
            fun v ↦ (∀ u, E u (v (Fin.last n)) → ∃! w, φ.Holds E
              (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v i.castSucc) u) w)) →
            ∃ y, ∀ w, E w y ↔ ∃ u, E u (v (Fin.last n)) ∧ φ.Holds E
              (Fin.snoc (α := fun _ ↦ M)
                (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v i.castSucc) u) w) := by
          one_formula [holds₂ _ _ _ _]
        simpa using down h (Fin.snoc (α := fun _ ↦ N) p x)
          (by simpa using z.replacement n φ _ (f x))
      choice := closed (by one_formula) z.choice }
  · exact closed φ h

theorem elementary (z : ZFC E) (h : BA E) (f : N → M)
    (el : ∀ {n : ℕ} (φ : Formula n) (v : Fin n → N),
      φ.Holds D v ↔ φ.Holds E fun i ↦ f (v i)) : ZFC D ∧ BA D := by
  exact elementary_sentence (sentence D E) z h f el
end

/-- Collapse a countable well-founded model, retaining any sentence
expressed uniformly by the same first-order formula. -/
theorem collapse_sentence {P : {S : Type} → (S → S → Prop) → Prop}
    {Q : {S : Type 1} → (S → S → Prop) → Prop}
    (φ : ∀ {S : Type 1} {R : Type} (D : S → S → Prop) (E : R → R → Prop),
      OneFormula D E 0 (fun _ => Q D) (fun _ => P E))
    {M : Type} {E : M → M → Prop} [Countable M] (z : ZFC E)
    (h : P E) (wf : WellFounded E) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧ Q (InSet A) := by
  let c : M → ZFSet.{0} := wf.fix fun x f ↦ ZFSet.range (fun y : {y // E y x} ↦ f y y.2)
  have mem (x : M) (b : ZFSet.{0}) : b ∈ c x ↔ ∃ y, E y x ∧ c y = b := by
    have e : c x = ZFSet.range (fun y : {y // E y x} ↦ c y) := WellFounded.fix_eq _ _ _
    rw [e, ZFSet.mem_range]
    exact ⟨fun ⟨y, k⟩ ↦ ⟨y, y.2, k⟩, fun ⟨y, k, l⟩ ↦ ⟨⟨y, k⟩, l⟩⟩
  have inj : Function.Injective c := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro y eq
      refine z.extensionality x y fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · have m := (mem x _).mpr ⟨a, ha, rfl⟩
        rw [eq] at m
        obtain ⟨b, hb, k⟩ := (mem y _).mp m
        exact (ih a ha k.symm).symm ▸ hb
      · have m := (mem y _).mpr ⟨a, ha, rfl⟩
        rw [← eq] at m
        obtain ⟨b, hb, k⟩ := (mem x _).mp m
        exact ih b hb k ▸ hb
  let A := ZFSet.range c
  have tr : A.IsTransitive := by
    intro b hb a ha
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hb
    obtain ⟨y, _, rfl⟩ := (mem x _).mp ha
    exact ZFSet.mem_range_self _
  let e : M ≃ A := Equiv.ofBijective (fun x ↦ ⟨c x, ZFSet.mem_range_self x⟩)
    ⟨fun _ _ eq ↦ inj (congrArg Subtype.val eq), fun b ↦ by
      obtain ⟨x, hx⟩ := ZFSet.mem_range.mp b.property
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨A, tr, e.surjective.countable, elementary_sentence (φ _ _) z h e.symm
    (elementary_of_witnesses e.symm e.symm.injective ?_ ?_)⟩
  · intro x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact (mem b (c a)).trans ⟨fun ⟨i, k, l⟩ ↦ inj l ▸ k, fun k ↦ ⟨_, k, rfl⟩⟩
  · rintro n φ v ⟨x, k⟩
    exact ⟨e x, by rwa [e.symm_apply_apply]⟩

/-- Countability is external. Every cardinal, family and isomorphism
in the BA assertion is still computed inside the collapsed model. -/
theorem collapse {M : Type} {E : M → M → Prop} [Countable M] (z : ZFC E)
    (h : BA E) (wf : WellFounded E) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧ BA (InSet A) := by
  exact collapse_sentence (P := BA) (Q := BA) sentence z h wf
end

open NoAronszajn TreeProperty TreeProperty.BV Cardinal Order

section
variable {B : Type u} [CompleteBooleanAlgebra B] {T a k : Cardinal.{u}}

/-- The old ordinal k is to be the successor cardinal of a. -/
structure Gap (B : Type u) [CompleteBooleanAlgebra B] (a k : Cardinal.{u}) : Prop where
  strict : ontoVal B (Idx a) (Idx k) = ⊥
  below : ∀ o < k.ord, ontoVal B (Idx a) o.ToType = ⊤

theorem Gap.of_regular (lt : a < k) (pres : PreservesRegular B k)
    (small : ∀ o < k.ord, ontoVal B (Idx a) o.ToType = ⊤) : Gap B a k := by
  refine ⟨bot_unique (ontoVal_le_cofinalVal.trans ?_), small⟩
  exact ((cofinalityAtLeast_iff.mp pres) _ (by rw [Idx, mk_toType, card_ord]; exact lt)).le

theorem Gap.successor (pres : PreservesRegular B (succ a)) : Gap B a (succ a) := by
  apply Gap.of_regular (lt_succ a) pres
  intro o ho
  apply ontoVal_of_le
  rw [Idx, mk_toType, mk_toType, card_ord]
  exact lt_succ_iff.mp (lt_ord.mp ho)

variable [IsHeight T B]

theorem Gap.next (g : Gap B a k) (ha : a < T) (hk : k < T) (U : Ultra B) :
    Next Mem (ordIn T U a.ord) (ordIn T U k.ord) := by
  have la := ord_lt_ord.mpr ha
  have lk := ord_lt_ord.mpr hk
  refine ⟨isOrdinal_ordIn lk, ?_, ?_⟩
  · intro f
    have key := onto_of_size la lk ((model_zfc T U).sizeAtMost_of_injects f)
    exact Ultra.bot_notMem (U.up g.strict.le key)
  intro x hx
  apply forall_lt lk ?_ hx
  intro p hp V
  refine (model_zfc T V).injects_of_sizeAtMost (isOrdinal_ordIn la) ?_
  rw [ordIn_eq_family p]
  exact size_of_onto la (mk_toType_lt (hp.trans lk)) _ (V.up (g.below p hp).ge V.top_mem)

/-- Extraction uses the well-founded Skolem hull from the tree property library.
Only one ultrafilter is chosen, after all the Skolem terms are fixed. -/
theorem extract [Nontrivial B] (ha : a < T) (hk : k < T)
    (g₁ : Gap B ℵ₀ a) (g₂ : Gap B a k)
    (orders : ∀ U : Ultra B, At Mem (ordIn T U (ℵ₀ : Cardinal.{u}).ord) (ordIn T U k.ord)) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧ BA (InSet A) := by
  obtain ⟨U, N, f, ct, wf, el⟩ := wellFounded_submodel T B
  have ba : BA (Mem (κ := T) (U := U)) :=
    ⟨_, _, _, isOmega_ordIn, g₁.next (IsHeight.large (B := B)) ha U,
      g₂.next ha hk U, orders U⟩
  obtain ⟨z,h⟩ := elementary (model_zfc T U) ba f el
  exact collapse z h wf
end

section
variable {B : Type u} [CompleteBooleanAlgebra B] {T : Cardinal.{u}} [ht : IsHeight T B]
  {a b : Cardinal.{u}} {U : Ultra B}

abbrev point (T : Cardinal.{u}) (U : Ultra B) [IsHeight T B] (i : Idx a) : Model T U :=
  ordIn T U i

theorem point_mem (ha : a < T) (i : Idx a) :
    Mem (point T U i) (ordIn T U a.ord) :=
  ordIn_mem (ord_lt_ord.mpr ha) i.toOrd.2

theorem point_injective (ha : a < T) :
    Function.Injective (fun i : Idx a => point T U i) := by
  intro i j h
  have l := ord_lt_ord.mpr ha
  exact Ordinal.ToType.mk.symm.injective
    (Subtype.ext (ordIn_injective (j.toOrd.2.trans l) (i.toOrd.2.trans l) h))

/-- Prove a statement about an arbitrary member of the ordinal a by
proving it on every checked index in every ultrafilter. -/
theorem on_points {S : (U : Ultra B) → Model T U → Prop} (ha : a < T)
    (h : ∀ i : Idx a, ∀ V, S V (point T V i)) {z : Model T U}
    (hz : Mem z (ordIn T U a.ord))
    (v : ∀ y, HasValue fun V => S V (obj V y) := by has_value) : S U z := by
  apply forall_lt (ord_lt_ord.mpr ha) _ hz v
  intro p hp V
  simpa [point] using h (Ordinal.ToType.mk ⟨p,hp⟩) V

theorem some_point {S : (U : Ultra B) → Model T U → Prop} (ha : a < T)
    (f : Idx a → B) (eval : ∀ i V, S V (point T V i) ↔ f i ∈ V)
    (v : ∀ y, HasValue fun V => S V (obj V y) := by has_value) :
    (∃ z, Mem z (ordIn T U a.ord) ∧ S U z) ↔ (⨆ i, f i) ∈ U := by
  constructor
  · rintro ⟨z,hz,h⟩
    revert h
    exact on_points (S := fun V z => S V z → iSup f ∈ V) ha (fun i V hi => V.up (le_iSup f i) ((eval i V).mp hi)) hz
      (fun y => (v y).imp (.of _))
  · intro h
    exact by_cases_iSup (S := fun V => ∃ z, Mem z (ordIn T V a.ord) ∧ S V z)
      (fun i V hi => ⟨_, point_mem ha i, (eval i V).mpr hi⟩) h
      (HasValue.ex (S := fun V z => Mem z (ordIn T V a.ord) ∧ S V z)
        fun y => HasValue.and (.mem _ _) (v y))

theorem all_points {S : (U : Ultra B) → Model T U → Prop} (ha : a < T)
    (f : Idx a → B) (eval : ∀ i V, S V (point T V i) ↔ f i ∈ V)
    (v : ∀ y, HasValue fun V => S V (obj V y) := by has_value) :
    (∀ z, Mem z (ordIn T U a.ord) → S U z) ↔ (⨅ i, f i) ∈ U := by
  constructor
  · intro h
    exact iInf_mem (H := fun V => ∀ z, Mem z (ordIn T V a.ord) → S V z)
      (fun i V hi => (eval i V).mp (hi _ (point_mem ha i))) h
      (HasValue.all (S := fun V z => Mem z (ordIn T V a.ord) → S V z)
        fun y => HasValue.imp (.mem _ _) (v y))
  · intro h z hz
    revert h
    exact on_points (S := fun V z => iInf f ∈ V → S V z) ha (fun i V hi => (eval i V).mpr (V.up (iInf_le f i) hi)) hz
      (fun y => (HasValue.of _).imp (v y))

/-- The name for the graph of a Boolean matrix. -/
def graphName (T : Cardinal.{u}) [IsHeight T B] (F : Idx a → Idx b → B) : Names T B :=
  pairs (fun z : Idx a × Idx b => check z.1) (fun z => check z.2) (fun z => F z.1 z.2)

theorem matrix_small (inf : ℵ₀ ≤ T) (ha : a < T) (hb : b < T) : #(Idx a × Idx b) < T := by
  exact prod_small inf (mk_toType_lt (ord_lt_ord.mpr ha)) (mk_toType_lt (ord_lt_ord.mpr hb))

theorem matrix_entry (ha : a < T) (hb : b < T) (F : Idx a → Idx b → B)
    (x : Idx a) (y : Idx b) :
    Rel Mem (obj U (graphName T F)) (point T U x) (point T U y) ↔ F x y ∈ U := by
  have small := matrix_small ht.large.le ha hb
  constructor
  · intro h
    refine forall_pairs (S := fun V p q => p = point T V x → q = point T V y → F x y ∈ V)
      small ?_ h (by has_value) rfl rfl
    rintro ⟨i,j⟩ V hij hi hj
    obtain rfl := point_injective (U := V) ha (show point T V i = _ from hi)
    obtain rfl := point_injective (U := V) hb (show point T V j = _ from hj)
    exact hij
  · exact rel_pairs small (f := fun z => check z.1) (g := fun z => check z.2)
      (w := fun z => F z.1 z.2) (x,y)
end

section
variable {B : Type u} [CompleteBooleanAlgebra B] {T : Cardinal.{u}} [ht : IsHeight T B]
  {k : Cardinal.{u}} {U : Ultra B}

abbrev Rows (B : Type u) (k : Cardinal.{u}) := Idx k → Idx (ℵ₀ : Cardinal.{u}) → B

/-- The Boolean value that the first difference is in the indicated direction. -/
def lex (R : Rows B k) (x y : Idx k) : B :=
  ⨆ n, (R x n)ᶜ ⊓ (R y n ⊓ ⨅ m, if m < n then bihimp (R x m) (R y m) else ⊤)

abbrev omega (T : Cardinal.{u}) (U : Ultra B) [IsHeight T B] :=
  ordIn T U (ℵ₀ : Cardinal.{u}).ord

def ReadsBits (r : Names T B) (R : Rows B k) :=
  ∀ (x : Idx k) (n : Idx ℵ₀) (V : Ultra B),
    Rel Mem (obj V r) (point T V x) (point T V n) ↔ R x n ∈ V

/-- Every name can be read as a matrix, without hypotheses on entries
outside the relevant rectangle. -/
theorem bits (r : Names T B) (k : Cardinal.{u}) : ∃ R : Rows B k, ReadsBits r R := by
  refine ⟨fun x n => val (fun V => Rel Mem (obj V r) (point T V x) (point T V n)), ?_⟩
  intro x n V
  have h : HasValue fun W => Rel Mem (obj W r) (point T W x) (point T W n) := by has_value
  exact h.val_mem.symm

theorem ReadsBits.graph (hk : k < T) (R : Rows B k) : ReadsBits (graphName T R) R :=
  fun x n _ => matrix_entry hk ht.large R x n

section
variable {r : Names T B} {R : Rows B k}

theorem ReadsBits.before (h : ReadsBits r R) (x y : Idx k) :
    Before Mem (omega T U) (obj U r) (point T U x) (point T U y) ↔ lex R x y ∈ U := by
  unfold Before lex
  refine some_point (S := fun V n => ¬Rel Mem (obj V r) (point T V x) n ∧
    Rel Mem (obj V r) (point T V y) n ∧ ∀ m, Mem m n →
    (Rel Mem (obj V r) (point T V x) m ↔ Rel Mem (obj V r) (point T V y) m)) ht.large _ ?_
  intro n V
  rw [Ultra.inf_mem, Ultra.compl_mem, Ultra.inf_mem, h x n V, h y n V]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have bound := ord_lt_ord.mpr ht.large
  have e : ∀ m : Model T V, Mem m (point T V n) → Mem m (omega T V) :=
    fun _ hm => ordIn_mono n.toOrd.2.le bound hm
  refine Iff.trans (b := ∀ m, Mem m (omega T V) → Mem m (point T V n) →
      (Rel Mem (obj V r) (point T V x) m ↔ Rel Mem (obj V r) (point T V y) m))
    ⟨fun p m _ => p m, fun p m hm => p m (e m hm) hm⟩ ?_
  apply all_points (S := fun W m => Mem m (point T W n) →
    (Rel Mem (obj W r) (point T W x) m ↔ Rel Mem (obj W r) (point T W y) m)) ht.large _ ?_
  intro m W
  have em : Mem (point T W m) (point T W n) ↔ m < n :=
    ordIn_mem_iff (n.toOrd.2.trans bound) (m.toOrd.2.trans bound)
  rw [em, h x m W, h y m W]
  by_cases lt : m < n
  · rw [ite_eq_left lt, Ultra.iff_mem, imp_iff_right lt]
  · rw [ite_eq_right lt]
    exact ⟨fun _ => W.top_mem, fun _ h => (lt h).elim⟩
end

def Apart (p : B) (R : Rows B k) :=
  ∀ x y, x ≠ y → p ≤ lex R x y ⊔ lex R y x

structure Full (p : B) (R : Rows B k) : Prop where
  diff : Apart p R
  left : ∀ x, p ≤ ⨆ y, lex R y x
  right : ∀ x, p ≤ ⨆ y, lex R x y
  large : ∀ x y t, p ⊓ lex R x y ≤ ⨆ z, ⨆ _ : t ≤ z, lex R x z ⊓ lex R z y

section
variable {R : Rows B k} {r : Names T B} {p : B}

theorem ReadsBits.distinct (h : ReadsBits r R) (hk : k < T) (sep : Apart p R) (hp : p ∈ U) :
    Distinct Mem (omega T U) (ordIn T U k.ord) (obj U r) := by
  intro x hx
  revert hp
  apply on_points hk _ hx
  intro i V hp y hy
  revert hp
  apply on_points hk _ hy
  intro j W hp ne
  rw [h.before, h.before]
  exact Ultra.sup_mem.mp (W.up (sep i j (fun eq => ne (eq ▸ rfl))) hp)

theorem Gap.not_bounded {a : Cardinal.{u}} (g : Gap B a k)
    (hk : k < T) (t : Idx k) :
    ¬Injects Mem (ordIn T U k.ord) (point T U t) := by
  intro h
  have l := ord_lt_ord.mpr hk
  have first := U.up (g.below t t.toOrd.2).ge U.top_mem
  have next := onto_of_size (t.toOrd.2.trans l) l ((model_zfc T U).sizeAtMost_of_injects h)
  have cmp : ontoVal B (Idx a) (Idx k) ∈ U :=
    U.up (ontoVal_inf_rangeVal_le (R := Eq)) (Ultra.inf_mem.mpr ⟨first, next⟩)
  exact Ultra.bot_notMem (U.up g.strict.le cmp)

/-- Re-use the very same graph if the interval were bounded by the ordinal t. -/
theorem Big.above {a : Cardinal.{u}} (g : Gap B a k) (hk : k < T) (t : Idx k)
    {x y : Model T U}
    (h : Big Mem (omega T U) (ordIn T U k.ord) (obj U r) x y) :
    ∃ z, Mem z (ordIn T U k.ord) ∧ ¬Mem z (point T U t) ∧
      Before Mem (omega T U) (obj U r) x z ∧ Before Mem (omega T U) (obj U r) z y := by
  obtain ⟨f,⟨hf,inj⟩,inside⟩ := h
  by_contra bound
  apply g.not_bounded (U := U) hk t
  refine ⟨f, ⟨?_, hf.2⟩, inj⟩
  intro e he
  obtain ⟨u,z,hu,hz,pair⟩ := hf.1 _ he
  exact ⟨u,z,hu,by_contra fun hn => bound ⟨z,hz,hn,inside _ _ ⟨e,pair,he⟩⟩,pair⟩

theorem ReadsBits.full {a : Cardinal.{u}} (h : ReadsBits r R)
    (g : Gap B a k) (hk : k < T)
    (d : ∀ V, p ∈ V → Dense Mem (omega T V) (ordIn T V k.ord) (obj V r)) : Full p R := by
  have l := ord_lt_ord.mpr hk
  constructor
  · intro x y ne
    refine le_iff_ultra.mpr fun V hV => Ultra.sup_mem.mpr ?_
    rw [← h.before, ← h.before]
    exact (d V hV).1 _ (point_mem hk x) _ (point_mem hk y) ((point_injective hk).ne ne)
  · intro x
    refine le_iff_ultra.mpr fun V hV => ?_
    exact (some_point (S := fun W z => Before Mem (omega T W) (obj W r) z (point T W x))
      hk _ (fun y _ => h.before y x)).mp ((d V hV).2.1 _ (point_mem hk x)).1
  · intro x
    refine le_iff_ultra.mpr fun V hV => ?_
    exact (some_point (S := fun W z => Before Mem (omega T W) (obj W r) (point T W x) z)
      hk _ (fun y _ => h.before x y)).mp ((d V hV).2.1 _ (point_mem hk x)).2
  · intro x y t
    refine le_iff_ultra.mpr fun V hv => ?_
    obtain ⟨hV,lt⟩ := Ultra.inf_mem.mp hv
    have b := (d V hV).2.2 _ (point_mem hk x) _ (point_mem hk y) ((h.before x y).mpr lt)
    obtain ⟨z,hz,hi,lo,up⟩ := Big.above g hk t b
    clear hV lt hv b
    revert hi lo up
    apply on_points hk _ hz
    intro i W hi lo up
    have ge : t ≤ i := le_of_not_gt fun bad =>
      hi (ordIn_mem (t.toOrd.2.trans l) (show (i : Ordinal) < t from bad))
    exact W.up (le_iSup_of_le i (le_iSup _ ge))
      (Ultra.inf_mem.mpr ⟨(h.before x i).mp lo,(h.before i y).mp up⟩)
end

/-- Positive weights form a partial bijection on each common condition.
Both projections cover p. No ultrafilter is assumed to be generic. -/
structure Match (p : B) (R S : Rows B k) where
  F : Idx k → Idx k → B
  domain : ∀ x, p ≤ ⨆ y, F x y
  range : ∀ y, p ≤ ⨆ x, F x y
  single : ∀ x y y', p ⊓ (F x y ⊓ F x y') ≠ ⊥ → y = y'
  injective : ∀ y x x', p ⊓ (F x y ⊓ F x' y) ≠ ⊥ → x = x'
  aligned : ∀ x y a b, p ⊓ (F x a ⊓ F y b) ≤ bihimp (lex R x y) (lex S a b)

namespace Match
variable {p : B} {R S : Rows B k} {r s : Names T B} (m : Match p R S)

def name (T : Cardinal.{u}) [IsHeight T B] (m : Match p R S) := graphName T m.F

theorem typed (hk : k < T) {e : Model T U} (he : Mem e (obj U (name T m))) :
    ∃ x y, Mem x (ordIn T U k.ord) ∧ Mem y (ordIn T U k.ord) ∧ IsPair Mem e x y := by
  apply forall_family (matrix_small ht.large.le hk hk) _ he
  rintro ⟨x,y⟩ V _
  exact ⟨_, _, point_mem hk x, point_mem hk y, isPair_ordered _ _⟩

theorem at_left (hk : k < T) (hp : p ∈ U) (x : Idx k) :
    ∃! y, Rel Mem (obj U (name T m)) (point T U x) y := by
  have small := matrix_small ht.large.le hk hk
  revert hp
  refine fun hp => by_cases_iSup (S := fun V => p ∈ V →
    ∃! y, Rel Mem (obj V (name T m)) (point T V x) y) ?_
      (U.up (m.domain x) hp) (by has_value) hp
  intro j V hj hv
  refine ⟨point T V j,(matrix_entry hk hk m.F x j).mpr hj,?_⟩
  intro y hy
  refine forall_pairs (S := fun W z y => p ∈ W → m.F x j ∈ W →
    z = point T W x → y = point T W j) small ?_ hy (by has_value) hv hj rfl
  rintro ⟨i,l⟩ W hil hw hj' hi
  obtain rfl := point_injective (U := W) hk (show point T W i = _ from hi)
  have pos : p ⊓ (m.F i l ⊓ m.F i j) ≠ ⊥ := fun eq =>
    Ultra.bot_notMem (W.up eq.le (Ultra.inf_mem.mpr ⟨hw,Ultra.inf_mem.mpr ⟨hil,hj'⟩⟩))
  exact congrArg (point T W) (m.single i l j pos)

theorem at_right (hk : k < T) (hp : p ∈ U) (y : Idx k) :
    ∃! x, Rel Mem (obj U (name T m)) x (point T U y) := by
  have small := matrix_small ht.large.le hk hk
  refine by_cases_iSup (S := fun V => p ∈ V →
    ∃! x, Rel Mem (obj V (name T m)) x (point T V y)) ?_
      (U.up (m.range y) hp) (by has_value) hp
  intro i V hi hv
  refine ⟨point T V i,(matrix_entry hk hk m.F i y).mpr hi,?_⟩
  intro x hx
  refine forall_pairs (S := fun W x z => p ∈ W → m.F i y ∈ W →
    z = point T W y → x = point T W i) small ?_ hx (by has_value) hv hi rfl
  rintro ⟨l,j⟩ W hlj hw hi' hj
  obtain rfl := point_injective (U := W) hk (show point T W j = _ from hj)
  have pos : p ⊓ (m.F l j ⊓ m.F i j) ≠ ⊥ := fun eq =>
    Ultra.bot_notMem (W.up eq.le (Ultra.inf_mem.mpr ⟨hw,Ultra.inf_mem.mpr ⟨hlj,hi'⟩⟩))
  exact congrArg (point T W) (m.injective j l i pos)

theorem bijection (hk : k < T) (hp : p ∈ U) :
    IsBijection Mem (obj U (name T m)) (ordIn T U k.ord) (ordIn T U k.ord) := by
  refine ⟨⟨fun _ => m.typed hk, ?_⟩,?_⟩
  · intro x hx
    revert hp
    apply on_points hk _ hx
    exact fun i _ h => m.at_left hk h i
  · intro y hy
    revert hp
    apply on_points hk _ hy
    exact fun j _ h => m.at_right hk h j

include m in
theorem iso (hk : k < T) (hr : ReadsBits r R) (hs : ReadsBits s S) (hp : p ∈ U) :
    Iso Mem (omega T U) (ordIn T U k.ord) (obj U r) (obj U s) := by
  have small := matrix_small ht.large.le hk hk
  refine ⟨_, m.bijection hk hp, ?_⟩
  intro x y a b h
  revert hp y b
  apply forall_pairs small _ h
  rintro ⟨i,j⟩ V hij hv y b hb
  revert hv hij
  apply forall_pairs small _ hb
  rintro ⟨l,q⟩ W hlq hij hv
  change Before Mem _ _ (point T W i) (point T W l) ↔ Before Mem _ _ (point T W j) (point T W q)
  rw [hr.before, hs.before]
  exact Ultra.iff_mem.mp (W.up (m.aligned i l j q)
    (Ultra.inf_mem.mpr ⟨hv, Ultra.inf_mem.mpr ⟨hij,hlq⟩⟩))

end Match

/-- A witness for the continuum bound, and a dense set of matrices
which match any given two dense orders. -/
structure Solves (B : Type u) [CompleteBooleanAlgebra B] (k : Cardinal.{u}) : Prop where
  continuum : ∃ R : Rows B k, Apart ⊤ R
  pairs : ∀ p : B, p ≠ ⊥ → ∀ R S : Rows B k, Full p R → Full p S →
    ∃ q, q ≤ p ∧ q ≠ ⊥ ∧ Nonempty (Match q R S)

theorem Full.below {p q : B} {R : Rows B k} (h : Full p R) (le : q ≤ p) : Full q R :=
  ⟨fun _ _ ne => le.trans (h.diff _ _ ne), fun _ => le.trans (h.left _),
    fun _ => le.trans (h.right _), fun _ _ t => (inf_le_inf le le_rfl).trans (h.large _ _ t)⟩

/-- Lift a dense assertion to an inequality without choosing a generic. -/
theorem by_dense {p : B} {S : Ultra B → Prop} (v : HasValue S)
    (d : ∀ q ≤ p, q ≠ ⊥ → ∃ t ≤ q, t ≠ ⊥ ∧ ∀ V, t ∈ V → S V) (hp : p ∈ U) : S U := by
  by_contra bad
  have hn := Ultra.compl_mem.mpr (mt v.val_mem.mp bad)
  have m := Ultra.inf_mem.mpr ⟨hp,hn⟩
  obtain ⟨t,ht,ne,h⟩ := d _ inf_le_left (fun eq => Ultra.bot_notMem (U.up eq.le m))
  obtain ⟨V, hv⟩ := Ultra.exists_mem ne
  exact Ultra.compl_mem.mp (V.up (ht.trans inf_le_right) hv) (v.val_mem.mpr (h _ hv))

def denseValue (k : Cardinal.{u}) (r : Names T B) (V : Ultra B) :=
  Dense Mem (omega T V) (ordIn T V k.ord) (obj V r)

theorem dense_hasValue (k : Cardinal.{u}) (r : Names T B) :
    HasValue (denseValue k r) := by
  unfold denseValue
  has_value

theorem Solves.at {a : Cardinal.{u}} (s : Solves B k) (g : Gap B a k) (hk : k < T)
    (U : Ultra B) : At Mem (omega T U) (ordIn T U k.ord) := by
  obtain ⟨X,hx⟩ := s.continuum
  refine ⟨⟨_, (ReadsBits.graph hk X).distinct hk hx U.top_mem⟩, ?_⟩
  intro r t hr ht'
  obtain ⟨r,rfl⟩ := obj_surjective r
  obtain ⟨t,rfl⟩ := obj_surjective t
  obtain ⟨R,RR⟩ := bits r k
  obtain ⟨S,SS⟩ := bits t k
  let p := val (denseValue k r) ⊓ val (denseValue k t)
  have hp : p ∈ U := Ultra.inf_mem.mpr
    ⟨(dense_hasValue k r).val_mem.mpr hr,(dense_hasValue k t).val_mem.mpr ht'⟩
  have dr : Full p R := RR.full g hk fun _ h =>
    (dense_hasValue k r).val_mem.mp (Ultra.inf_mem.mp h).1
  have ds : Full p S := SS.full g hk fun _ h =>
    (dense_hasValue k t).val_mem.mp (Ultra.inf_mem.mp h).2
  refine by_dense (S := fun V => Iso Mem (omega T V) (ordIn T V k.ord) (obj V r) (obj V t))
    (by has_value) ?_ hp
  intro q le ne
  obtain ⟨z,lz,uz,⟨M⟩⟩ := s.pairs q ne R S (dr.below le) (ds.below le)
  exact ⟨z,lz,uz,fun _ hz => M.iso hk RR SS hz⟩

/-- All algebraic hypotheses are on the ground side of the construction. -/
theorem Solves.transitive_model {a : Cardinal.{u}} [Nontrivial B]
    (s : Solves B k) (ha : a < T) (hk : k < T) (g₁ : Gap B ℵ₀ a) (g₂ : Gap B a k) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧ BA (InSet A) :=
  extract ha hk g₁ g₂ (s.at g₂ hk)
end

variable {B : Type u} [CompleteBooleanAlgebra B] {T : Cardinal.{u}}
  {k : Cardinal.{u}} {U : Ultra B}
open TauCeti.Forcing
variable {P : Type u} [Preorder P]

/-- Every possible value on a given input has a disjoint nonzero
Boolean value. Choosing conditions below these values bounds their number. -/
theorem preserves (m : CompletionMap P B) (reg : k.IsRegular) (cc : ChainCondition k P) :
    PreservesRegular B k := by
  intro I small f one
  let A (i : I) := {y : Idx k // f i y ≠ ⊥}
  have few (i) : #(A i) < k := by
    choose p hp using fun y : A i => m.exists_le y.property
    apply cc _ p
    rintro x y ne ⟨r,hx,hy⟩
    have le := le_inf ((m.monotone' hx).trans (hp x)) ((m.monotone' hy).trans (hp y))
    exact m.ne_bot r (bot_unique (le.trans (one i _ _ (fun eq => ne (Subtype.ext eq))).le))
  obtain ⟨z, hz⟩ := exists_strict_bound reg (mk_sigma_lt reg small few)
    (fun a => a.2.val)
  refine top_unique (le_iSup_of_le z (le_iInf fun i => le_iInf fun y => le_iInf fun ge => ?_))
  have eq : f i y = ⊥ := by_contra fun ne => (hz ⟨i, y, ne⟩).not_ge ge
  rw [eq,compl_bot]

theorem height_of_small (inacc : T.IsInaccessible) (m : CompletionMap P B) (small : #P < T) :
    IsHeight T B := by
  have bound := completion_small inacc m small
  refine ⟨inacc.aleph0_lt, preserves m inacc.isRegular (cc_of_size small), ?_⟩
  intro X hx
  have tiny : #(X → B) < T := mk_pi_lt inacc hx (fun _ => bound)
  refine top_unique (le_fewVal tiny id (fun g => le_iSup_of_le g (le_iInf fun x => ?_)))
  simp

end BAOmega2.Internal
