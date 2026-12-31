module

public import BAOmega2.Over

@[expose] public section

/-! # Small families and the chain condition relative to the base -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Relative
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Over Boolean
variable {κ : Cardinal.{u}} {P X Y Z : Type u} [Preorder P] {p q r : P} {x : X} {y : Y}
variable {B : Type u} [CompleteBooleanAlgebra B] {b c d : B}

/-- The Boolean map from the preparation. Injectivity is unnecessary here. -/
structure Base (P B : Type u) [Preorder P] [CompleteBooleanAlgebra B] where
  incl : CompleteLatticeHom (RegularCompletion P) B
  cl : IsCountablyClosed P

namespace Base
variable (V : Base P B)

def val (p : P) := V.incl (valB p)

def up (E : P → Prop) : B := V.incl (event valB E)

def alive (p : P) (b : B) := ∀ q ≤ p, V.val q ⊓ b ≠ ⊥

def Small (w : X → B) := Tiny (fun p x => V.val p ⊓ w x ≠ ⊥)

def Big (w : X → B) := ¬ V.Small w

/-- Relative ccc, allowing arbitrarily many incompatible base conditions. -/
def CC := ∀ {X : Type u} (w : X → B), (∀ i j, i ≠ j → w i ⊓ w j = ⊥) → V.Small w

theorem mono (l : q ≤ p) : V.val q ≤ V.val p :=
  OrderHomClass.mono V.incl (valB.monotone' l)

theorem test (h : ∀ p, V.val p ≤ b) : ⊤ ≤ b := by
  have t : (⊤ : RegularCompletion P) ≤ ⨆ p : P, valB p :=
    valB.le_of_forall_le_imp_le fun p _ => le_iSup valB p
  have u := OrderHomClass.mono V.incl t
  rw [map_top, map_iSup] at u
  exact u.trans (iSup_le h)

theorem exists_pos (a : b ≠ ⊥) : ∃ p, V.val p ⊓ b ≠ ⊥ := by
  by_contra! bad
  have t : ⊤ ≤ bᶜ := V.test fun p => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (bad p))
  exact a (by simpa using (eq_top_iff.mpr t))

theorem dense_le (h : ∀ r ≤ p, ∃ q ≤ r, V.val q ≤ b) : V.val p ≤ b := by
  let S := {q : P | V.val q ≤ b}
  have m : valB p ≤ ⨆ q : S, valB q.val := by
    apply valB.le_of_forall_le_exists_le
    intro r l
    obtain ⟨q,u,e⟩ := h r l
    exact ⟨q,u,le_iSup (fun q : S => valB q.val) ⟨q,e⟩⟩
  have w := OrderHomClass.mono V.incl m
  rw [map_iSup] at w
  exact w.trans (iSup_le fun q => q.property)

theorem refine (a : V.val p ⊓ b ≠ ⊥) : ∃ q ≤ p, V.alive q b := by
  by_contra! bad
  refine a (disjoint_iff.mp (le_compl_iff_disjoint_right.mp (V.dense_le ?_)))
  intro r l
  have u := bad r l
  unfold alive at u
  push Not at u
  obtain ⟨q,m,e⟩ := u
  exact ⟨q,m,le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e)⟩

theorem le_up {E : P → Prop} (a : E p) : V.val p ≤ V.up E :=
  OrderHomClass.mono V.incl (event_of valB a)

theorem of_up {E : P → Prop} (d : ∀ ⦃p q⦄, q ≤ p → E p → E q)
    (a : V.val p ⊓ V.up E ≠ ⊥) : ∃ q ≤ p, E q := by
  have t : valB p ⊓ event valB E ≠ ⊥ := by
    intro e
    apply a
    unfold val up
    rw [← map_inf,e,map_bot]
  obtain ⟨q,l,v⟩ := valB.exists_le_apply_le_of_inf_ne_bot t
  obtain ⟨r,u,e⟩ := (event_iff valB E (fun l => d l) q).mp v _ le_rfl
  exact ⟨r,u.trans l,e⟩

variable {V}

theorem alive.pos (a : V.alive p b) : V.val p ⊓ b ≠ ⊥ := a p le_rfl

theorem alive.down (a : V.alive p b) (l : q ≤ p) : V.alive q b :=
  fun r u => a r (u.trans l)

theorem alive.mono (a : V.alive p b) (l : b ≤ c) : V.alive p c :=
  fun q u => ne_bot_of_le_ne_bot (a q u) (inf_le_inf_left _ l)

end Base

variable {V : Base P B} {w u : X → B}

namespace Base
theorem small_iff : V.Small w ↔ ∀ p, ∃ q ≤ p, (Agreement.support (V.val q) w).Countable := by
  unfold Small Tiny
  refine ⟨fun s p => ?_,fun s p => ?_⟩
  · obtain ⟨q,l,a⟩ := s p
    refine ⟨q,l,a.mono ?_⟩
    intro x h
    exact ⟨q,le_rfl,h⟩
  obtain ⟨q,l,a⟩ := s p
  refine ⟨q,l,a.mono ?_⟩
  rintro x ⟨r,m,h⟩
  exact ne_bot_of_le_ne_bot h (inf_le_inf_right _ (V.mono m))

theorem Small.mono (s : V.Small w) (l : ∀ i, u i ≤ w i) : V.Small u :=
  Tiny.mono s fun _ i h => ne_bot_of_le_ne_bot h (inf_le_inf_left _ (l i))

theorem Small.alive (s : V.Small w) : Tiny (fun p i => V.alive p (w i)) :=
  Tiny.mono s fun _ _ h => h.pos

theorem of_alive (s : Tiny (fun p i => V.alive p (w i))) : V.Small w :=
  s.weaken fun _ _ h => V.refine h

theorem of_countable {s : Set X} (a : s.Countable) (m : ∀ x, w x ≠ ⊥ → x ∈ s) :
    V.Small w := by
  refine small_iff.mpr (fun p => ⟨p,le_rfl,a.mono ?_⟩)
  intro i h
  exact m _ (ne_bot_of_le_ne_bot h inf_le_right)

theorem of_tiny {E : P → X → Prop} (s : Tiny E)
    (l : ∀ p i, V.val p ⊓ w i ≠ ⊥ → ∃ q ≤ p, E q i) : V.Small w := s.weaken l

theorem Small.sup (a : V.Small w) (s : V.Small u) : V.Small (fun i => w i ⊔ u i) := by
  refine Tiny.mono (Tiny.either a s) ?_
  intro p i h
  contrapose! h
  rw [inf_sup_left,h.1,h.2,sup_bot_eq]

theorem sum {J : Type*} [Countable J] {f : J → X → B} (s : ∀ j, V.Small (f j))
    (h : ∀ i, w i ≤ ⨆ j, f j i) : V.Small w := by
  refine Tiny.mono (Tiny.sum V.cl s) ?_
  intro p i a
  obtain ⟨j,t,l,r,m⟩ := choose_sup a (inf_le_right.trans (h i))
  exact ⟨j,meet_pos r (l.trans inf_le_left) m⟩

/-- Locally countable unions of locally countable families are locally countable. -/
theorem Small.combine {v : Y → B} (a : V.Small v)
    {f : Y → X → B} (s : ∀ j, V.Small (f j))
    (h : ∀ i, w i ≤ ⨆ j, v j ⊓ f j i) : V.Small w := by
  refine Tiny.mono (Tiny.bind V.cl a s) ?_
  intro p i d
  obtain ⟨j,t,l,r,m⟩ := choose_sup d (inf_le_right.trans (h i))
  exact ⟨j,meet_pos r (l.trans inf_le_left) (m.trans inf_le_left),
    meet_pos r (l.trans inf_le_left) (m.trans inf_le_right)⟩

theorem Big.some {J : Type*} [Countable J] {f : J → X → B} (a : V.Big w)
    (h : ∀ i, w i ≤ ⨆ j, f j i) : ∃ j, V.Big (f j) := by
  by_contra! bad
  exact a (sum (fun j => not_not.mp (bad j)) h)

theorem Big.drop (a : V.Big w) (s : V.Small u) :
    V.Big (fun i => w i ⊓ (u i)ᶜ) := by
  intro d
  refine a ((d.sup s).mono fun i => ?_)
  simp [sup_inf_right]

theorem Big.nonzero (a : V.Big w) : ∃ i, w i ≠ ⊥ := by
  by_contra! bad
  exact a (of_countable (countable_empty) (fun i l => (l (bad i)).elim))

/-- Restriction of a family, keeping the index set fixed. -/
def part (w : X → B) (A : X → Prop) (i : X) := if A i then w i else ⊥

theorem part_pos {A : X → Prop} {i : X} (a : part w A i ≠ ⊥) : A i ∧ w i ≠ ⊥ := by
  by_cases e : A i
  · exact ⟨e,by simpa [part,e] using a⟩
  exact (a (ite_eq_right e)).elim

theorem part_eq {A : X → Prop} {i : X} (h : A i) : part w A i = w i := ite_eq_left h

theorem part_le {A : X → Prop} (i : X) : part w A i ≤ w i := by
  by_cases e : A i
  · exact (part_eq e).le
  exact (ite_eq_right e).le.trans bot_le

theorem Big.pick {J : Type*} [Countable J] (a : V.Big w)
    (A : J → X → Prop) (m : ∀ i, w i ≠ ⊥ → ∃ j, A j i) :
    ∃ j, V.Big (part w (A j)) := by
  refine a.some fun i => ?_
  by_cases e : w i = ⊥
  · exact e.le.trans bot_le
  obtain ⟨j,k⟩ := m i e
  exact (part_eq k).ge.trans (le_iSup (fun j => part w (A j) i) j)

theorem Small.part_mono {A D : X → Prop} (s : V.Small (part w A))
    (l : ∀ i, u i ≤ w i) (r : ∀ i, D i → A i) : V.Small (part u D) := by
  refine s.mono fun i => ?_
  by_cases e : D i
  · rw [part_eq e,part_eq (r i e)]
    exact l i
  simp [part,e]

theorem small_union {J : Type*} [Countable J] {A : J → X → Prop}
    (h : ∀ j, V.Small (part w (A j))) : V.Small (part w (fun i => ∃ j, A j i)) := by
  refine sum h fun i => ?_
  by_cases e : ∃ j, A j i
  · obtain ⟨j,t⟩ := e
    exact (part_le _).trans ((part_eq t).ge.trans (le_iSup (fun j => part w (A j) i) j))
  simp [part,e]

def Few (V : Base P B) (w : X → B) (R : X → X → Prop) :=
  ∀ i, V.Small (part w (R i))

section
variable {R S : X → X → Prop}

theorem diagonal (V : Base P B) (w : X → B) : V.Few w Eq :=
  fun i => of_countable (countable_singleton i) fun _ h => (part_pos h).1.symm

theorem Few.mono (a : V.Few w R) (l : ∀ i, u i ≤ w i) : V.Few u R :=
  fun i => (a i).part_mono l (fun _ e => e)

theorem Few.union (a : V.Few w R) (d : V.Few w S) : V.Few w (fun i j => R i j ∨ S i j) := by
  intro i
  refine ((a i).sup (d i)).mono fun j => ?_
  by_cases e : R i j
  · rw [part_eq e]
    exact (part_le _).trans le_sup_left
  by_cases m : S i j
  · rw [part_eq m]
    exact (part_le _).trans le_sup_right
  simp [part,e,m]

/-- A disjoint refinement of the weights reduces any counterexample
to a locally countable union of small fibres. -/
theorem CC.overlap (cc : V.CC) (a : V.Big w) (s : V.Few w R) :
    ∃ i j, ¬ R i j ∧ w i ⊓ w j ≠ ⊥ := by
  obtain ⟨v,l,e,d⟩ := exists_disjoint_refinement w
  by_contra! bad
  refine a ((cc v d).combine s ?_)
  intro j
  have h : w j ≤ (⨆ i, v i) ⊓ w j := le_inf (e.ge.trans' (le_iSup w j)) le_rfl
  rw [iSup_inf_eq] at h
  refine h.trans (iSup_mono fun i => ?_)
  by_cases m : R i j
  · rw [part_eq m]
  exact (inf_le_inf_right _ (l i)).trans ((bad i j m).le.trans bot_le)
end

/-- The Boolean value on which the family is uncountable in every
smaller nonzero region. -/
def cluster (V : Base P B) (w : X → B) : B :=
  (⨆ t : {d : B // V.Small (fun i => w i ⊓ d)}, t.val)ᶜ

theorem CC.outside (cc : V.CC) (w : X → B) :
    V.Small (fun i => w i ⊓ (V.cluster w)ᶜ) := by
  let D := {d : B // V.Small (fun i => w i ⊓ d)}
  obtain ⟨v,l,e,h⟩ := exists_disjoint_refinement (fun t : D => t.val)
  refine (cc v h).combine (f := fun t i => w i ⊓ t.val) (fun t => t.property) ?_
  intro i
  unfold cluster
  rw [compl_compl,← e,inf_iSup_eq]
  exact iSup_mono fun t => le_inf inf_le_right (inf_le_inf_left _ (l t))

theorem hits (le : b ≤ V.cluster w) (a : b ≠ ⊥)
    {A : X → Prop} (s : V.Small (part w A)) :
    ∃ i, ¬ A i ∧ b ⊓ w i ≠ ⊥ := by
  by_contra! bad
  have e : V.Small (fun i => w i ⊓ b) := by
    refine s.mono fun i => ?_
    by_cases m : A i
    · rw [part_eq m]
      exact inf_le_left
    rw [inf_comm,bad i m]
    exact bot_le
  have h : b ≤ (V.cluster w)ᶜ := by
    unfold cluster
    rw [compl_compl]
    exact le_iSup (fun t : {d : B // V.Small (fun i => w i ⊓ d)} => t.val) ⟨_,e⟩
  exact a (bot_unique ((le_inf le h).trans (by simp)))

/-- Trim the family once for all countably many tests. -/
theorem CC.trim {J : Type*} [Countable J] (cc : V.CC) (a : V.Big w) (f : J → X → B) :
    ∃ v : X → B, V.Big v ∧ (∀ i, v i ≤ w i) ∧
      ∀ i j, v i ⊓ f j i ≤ V.cluster (fun x => w x ⊓ f j x) := by
  let z j := V.cluster (fun x => w x ⊓ f j x)
  let d i := ⨆ j, w i ⊓ f j i ⊓ (z j)ᶜ
  have s : V.Small d := sum (fun j => cc.outside (fun i => w i ⊓ f j i)) (fun _ => le_rfl)
  refine ⟨_,a.drop s,fun _ => inf_le_left,fun i j => ?_⟩
  change w i ⊓ (d i)ᶜ ⊓ f j i ≤ z j
  rw [← compl_compl (z j),le_compl_iff_disjoint_right,disjoint_iff]
  have l : w i ⊓ f j i ⊓ (z j)ᶜ ≤ d i :=
    le_iSup (fun j => w i ⊓ f j i ⊓ (z j)ᶜ) j
  exact bot_unique (le_trans (le_inf
    ((inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)).trans l)
    (inf_le_left.trans (inf_le_left.trans inf_le_right) : _ ≤ (d i)ᶜ)) (by simp))

theorem CC.reduce (cc : V.CC) (f : X → B) (p : P) :
    ∃ q ≤ p, ∃ S : Set X, S.Countable ∧
      V.val q ⊓ (⨆ x, f x) ≤ ⨆ x ∈ S, f x := by
  obtain ⟨v,l,e,h⟩ := exists_disjoint_refinement f
  obtain ⟨q,m,d⟩ := small_iff.mp (cc v h) p
  refine ⟨_,m,_,d,?_⟩
  rw [← e,inf_iSup_eq]
  refine iSup_le fun i => ?_
  by_cases a : V.val q ⊓ v i = ⊥
  · exact a.le.trans bot_le
  exact le_iSup₂_of_le i a (inf_le_right.trans (l i))

theorem Big.localize (a : V.Big w) :
    ∃ p, ∀ q ≤ p, V.Big (fun i => w i ⊓ V.val q) := by
  by_contra! bad
  apply a
  apply small_iff.mpr
  intro p
  obtain ⟨q,l,h⟩ := bad p
  obtain ⟨r,m,s⟩ := small_iff.mp (not_not.mp h) q
  refine ⟨r,m.trans l,s.mono ?_⟩
  intro i d
  exact ne_bot_of_le_ne_bot d (le_inf inf_le_left (le_inf inf_le_right
    (inf_le_left.trans (V.mono m))))

theorem Small.up {E : P → X → Prop} (V : Base P B) (h : Tiny E) (d : Persists E) :
    V.Small (fun i => V.up fun p => E p i) :=
  of_tiny h fun _ _ a => V.of_up (fun _ _ m e => d m e) a

/-- Retain a large subfamily on which the selected values are constant,
when the range of the names is locally countable. -/
theorem Big.fibre (a : V.Big w) {v : Y → B} (h : V.Small v) {f : X → Y}
    (l : ∀ i, w i ≤ v (f i)) : ∃ y, V.Big (part w (fun i => f i = y)) := by
  by_contra! bad
  refine a (h.combine (f := fun y => part w (fun i => f i = y))
    (fun y => not_not.mp (bad y)) ?_)
  intro i
  apply le_iSup_of_le (f i)
  exact le_inf (l i) (part_eq (A := fun j => f j = f i) (i := i) rfl).ge

theorem Big.choose {J : Type*} [Countable J] (a : V.Big w)
    (D : J → X → B → Prop) (down : ∀ j i a b, b ≤ a → D j i a → D j i b)
    (h : ∀ i, ∀ t ≤ w i, t ≠ ⊥ → ∃ j, ∃ v ≤ t, v ≠ ⊥ ∧ D j i v) :
    ∃ j, ∃ u : X → B, V.Big u ∧ (∀ i, u i ≤ w i) ∧
      ∀ i, ∀ t ≤ u i, t ≠ ⊥ → ∃ v ≤ t, v ≠ ⊥ ∧ D j i v := by
  let f j i := ⨆ t : {t | t ≤ w i ∧ D j i t}, t.val
  have all : ∀ i, w i ≤ ⨆ j, f j i := by
    intro i
    apply by_refinement
    intro t l m
    obtain ⟨j,v,d,e,r⟩ := h _ _ l m
    exact ⟨v,d,e,le_iSup_of_le j (le_iSup_of_le ⟨v,d.trans l,r⟩ le_rfl)⟩
  obtain ⟨j,hj⟩ := a.some all
  refine ⟨j,_,hj,fun i => iSup_le fun t => t.property.1,fun i t l m => ?_⟩
  obtain ⟨v,k,u,o,r⟩ := choose_sup m l
  exact ⟨k,u,o,down _ _ _ _ r v.property.2⟩

end Base

section
variable {Q : Type u} [Preorder Q] (m : CompletionMap Q B)

theorem antichain (w : X → B) (dis : ∀ i j, i ≠ j → w i ⊓ w j = ⊥) :
    ∃ (K : Type u) (f : K → Q) (i : K → X),
      (∀ k, m (f k) ≤ w (i k)) ∧
      (∀ j k, j ≠ k → m (f j) ⊓ m (f k) = ⊥) ∧
      ∀ x, w x ≤ ⨆ k, ⨆ _ : i k = x, m (f k) := by
  let Y := {z : Q × X // m z.1 ≤ w z.2}
  let b (z : Y) := m z.val.1
  let R (j k : Y) := Disjoint (b j) (b k)
  have : Std.Symm R := ⟨fun _ _ h => Disjoint.symm h⟩
  have ub (c : Set (Set Y)) (hc : c ⊆ {s | s.Pairwise R})
      (chain : IsChain (· ⊆ ·) c) : ∃ t, t.Pairwise R ∧ ∀ s ∈ c, s ⊆ t := by
    refine ⟨⋃₀ c,?_,fun _ h => subset_sUnion_of_mem h⟩
    rintro j ⟨s,hs,a⟩ k ⟨t,ht,d⟩ ne
    obtain ⟨u,k,l,g⟩ := chain.directedOn s hs t ht
    exact (show u.Pairwise R from hc k) (l a) (g d) ne
  obtain ⟨S,pair,maxi⟩ := zorn_subset {s | s.Pairwise R} ub
  have ok : S.Pairwise R := pair
  refine ⟨S,fun k => k.val.val.1,fun k => k.val.val.2,fun k => k.val.property,
    fun j k ne => disjoint_iff.mp (ok j.property k.property (fun h => ne (Subtype.ext h))),?_⟩
  intro x
  by_contra bad
  obtain ⟨q,l,h⟩ := m.exists_le_le_compl_of_not_le bad
  let z : Y := ⟨(q,x),l⟩
  have apart (j) (k : j ∈ S) : R z j := by
    by_cases e : j.val.2 = x
    · exact (le_compl_iff_disjoint_right.mp h).mono_right
        (le_iSup₂_of_le (⟨j,k⟩ : S) e le_rfl)
    exact (disjoint_iff.mpr (dis x _ (Ne.symm e))).mono l j.property
  have mem : z ∈ S := maxi (show (insert z S).Pairwise R from
    ok.insert_of_symm (fun j k _ => apart j k)) (subset_insert _ _) (mem_insert _ _)
  exact m.ne_bot q (disjoint_self.mp (apart z mem))

theorem condition_test (test : ∀ (K : Type u) (f : K → Q),
    (∀ j k, j ≠ k → ¬ ∃ p, p ≤ f j ∧ p ≤ f k) → V.Small (fun k => m (f k))) :
    V.CC := by
  intro X w dis
  obtain ⟨K,f,i,_,d,e⟩ := antichain m w dis
  have a := test K f fun j k h r => (m.inf_ne_bot_iff.mpr r) (d j k h)
  refine Tiny.mono (Tiny.image a i) ?_
  intro p x t
  obtain ⟨j,b,l,n,h⟩ := choose_sup t (inf_le_right.trans (e x))
  obtain ⟨u,_,r,v,o⟩ := choose_sup n h
  exact ⟨j,meet_pos v ((r.trans l).trans inf_le_left) o,u⟩
end

namespace Base
def ground (cl : IsCountablyClosed P) : Base P (RegularCompletion P) :=
  ⟨.id _,cl⟩

theorem ground_cc (cl : IsCountablyClosed P) : (ground cl).CC := by
  intro X w dis
  refine small_iff.mpr fun p => ?_
  by_cases h : ∃ i, valB p ⊓ w i ≠ ⊥
  · obtain ⟨i,l⟩ := h
    obtain ⟨q,m,e⟩ := valB.exists_le_apply_le_of_inf_ne_bot l
    refine ⟨q,m,(countable_singleton i).mono ?_⟩
    intro j d
    exact by_contra fun n => d (bot_unique ((inf_le_inf_right _ e).trans (dis i j (Ne.symm n)).le))
  exact ⟨p,le_rfl,countable_empty.mono fun i e => (h ⟨i,e⟩).elim⟩

section
variable {Q : Type u} [Preorder Q] (π : Projection Q P) (cl : IsCountablyClosed P)

def project : Base P (RegularCompletion Q) := ⟨inducedHom π valB valB,cl⟩

theorem below (t : Q) (p : P) : valB t ≤ (project π cl).val p ↔ valB (π t) ≤ valB p :=
  le_inducedHom_iff π valB valB _ _

theorem project_pos (t : Q) (p : P) :
    (project π cl).val p ⊓ valB t ≠ ⊥ ↔ valB p ⊓ valB (π t) ≠ ⊥ := by
  constructor
  · intro h u
    apply h
    have l := (below π cl t (π t)).mpr le_rfl
    refine bot_unique ((inf_le_inf_left _ l).trans ?_)
    unfold val
    rw [← map_inf,u,map_bot]
  intro e
  obtain ⟨r,m,a⟩ := valB.inf_ne_bot_iff.mp e
  obtain ⟨s,l,d⟩ := π.lift t r a
  exact meet_pos (valB.ne_bot s) ((below π cl s p).mpr (valB.monotone' (d.trans m)))
    (valB.monotone' l)

theorem project_small (f : X → Q) :
    (project π cl).Small (fun i => valB (f i)) ↔
      (ground cl).Small (fun i => valB (π (f i))) := by
  unfold Small
  simp only [project_pos]
  rfl
end

section
variable {Q : Type u} [Preorder Q] (π : Projection Q P) (cl : IsCountablyClosed P)
    (f : X → Q) (v : X → RegularCompletion P)

def restrict (i : X) := (project π cl).incl (v i) ⊓ valB (f i)

theorem incl_pos (t : Q) (a : RegularCompletion P) :
    (project π cl).incl a ⊓ valB t ≠ ⊥ ↔ a ⊓ valB (π t) ≠ ⊥ := by
  rw [ne_eq,ne_eq,inf_comm,inf_comm a,← disjoint_iff,← disjoint_iff,
    ← le_compl_iff_disjoint_right,← le_compl_iff_disjoint_right,← map_compl]
  exact not_congr (le_inducedHom_iff π valB valB _ _)

theorem restrict_iff (l : ∀ i, v i ≤ valB (π (f i))) (p : P) (i : X) :
    (project π cl).val p ⊓ restrict π cl f v i ≠ ⊥ ↔ valB p ⊓ v i ≠ ⊥ := by
  unfold restrict val
  rw [← inf_assoc,← map_inf,incl_pos,inf_assoc,inf_eq_left.mpr (l i)]

theorem restrict_big (l : ∀ i, v i ≤ valB (π (f i))) (a : (ground cl).Big v) :
    (project π cl).Big (restrict π cl f v) := by
  intro s
  exact a (Tiny.mono s fun p i e => (restrict_iff π cl f v l p i).mpr e)

theorem restrict_few (l : ∀ i, v i ≤ valB (π (f i))) {R : X → X → Prop}
    (a : (ground cl).Few v R) : (project π cl).Few (restrict π cl f v) R := by
  intro i
  refine Tiny.mono (a i) ?_
  intro p j e
  have d := (part_pos (ne_bot_of_le_ne_bot e inf_le_right)).1
  rw [part_eq d] at e ⊢
  exact (restrict_iff π cl f v l p j).mp e
end

/-- Only the root has to stabilize. Disjointness outside the root
is a restriction on the pair eventually selected. -/
theorem finite_root (s : X → Finset Y) (a : V.Big w) (m : ℕ)
    (bound : ∀ i, w i ≠ ⊥ → (s i).card ≤ m) :
    ∃ (r : Set Y) (u : X → B), r.Finite ∧ V.Big u ∧ (∀ i, u i ≤ w i) ∧
      (∀ i, u i ≠ ⊥ → ∀ y ∈ r, y ∈ s i) ∧
      ∀ y ∉ r, V.Small (part u (fun i => y ∈ s i)) := by
  induction m using Nat.strong_induction_on generalizing s w with
  | ind m ih =>
    by_cases all : ∀ y, V.Small (part w (fun i => y ∈ s i))
    · exact ⟨∅,w,finite_empty,a,fun _ => le_rfl,by simp,fun _ _ => all _⟩
    obtain ⟨y,big⟩ := not_forall.mp all
    let v := part w (fun i => y ∈ s i)
    have b : V.Big v := big
    obtain ⟨i,p⟩ := b.nonzero
    have pos : 0 < m := (Finset.card_pos.mpr ⟨y,(part_pos p).1⟩).trans_le
      (bound i (part_pos p).2)
    have next (i) (k : v i ≠ ⊥) : ((s i).erase y).card ≤ m - 1 :=
      Nat.le_sub_one_of_lt ((Finset.card_erase_lt_of_mem (part_pos k).1).trans_le
        (bound i (part_pos k).2))
    obtain ⟨r,u,f,c,l,h,d⟩ := ih _ (Nat.sub_lt pos (Nat.zero_lt_succ _))
      (fun i => (s i).erase y) b next
    refine ⟨insert y r,u,f.insert _,c,fun i => (l i).trans (part_le i),?_,?_⟩
    · rintro i a j (rfl|e)
      · exact (part_pos (ne_bot_of_le_ne_bot a (l i))).1
      exact (Finset.mem_erase.mp (h i a j e)).2
    intro j k
    exact (d j (fun a => k (Or.inr a))).part_mono (fun _ => le_rfl)
      (fun _ e => Finset.mem_erase.mpr ⟨fun n => k (Or.inl n),e⟩)

theorem Big.root (a : V.Big w) (s : X → Set Y) (fin : ∀ i, (s i).Finite) :
    ∃ (r : Set Y) (u : X → B), r.Finite ∧ V.Big u ∧ (∀ i, u i ≤ w i) ∧
      (∀ i, u i ≠ ⊥ → r ⊆ s i) ∧ V.Few u (fun i j => ¬ s i ∩ s j ⊆ r) := by
  let S i := (fin i).toFinset
  obtain ⟨m,b⟩ := a.pick (fun m i => (S i).card ≤ m) (fun i _ => ⟨_,le_rfl⟩)
  obtain ⟨r,u,f,e,l,h,k⟩ := finite_root S b m (fun _ d => (part_pos d).1)
  refine ⟨r,u,f,e,fun i => (l i).trans (part_le i),
    fun i d y q => (fin i).mem_toFinset.mp (h i d y q),?_⟩
  intro i
  have : Countable ↥(s i \ r) := (fin i).sdiff.countable.to_subtype
  refine (small_union (fun y : ↥(s i \ r) => k y y.property.2)).part_mono
    (fun _ => le_rfl) ?_
  intro j m
  obtain ⟨y,⟨v,n⟩,d⟩ := not_subset.mp m
  exact ⟨⟨y,v,d⟩,(fin j).mem_toFinset.mpr n⟩

/-- A locally countable family of possible ordinals admits a strict
upper bound which is a name over the preparation alone. -/
theorem Small.name_bound (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    {v : Idx κ → B} (a : V.Small v) :
    ∃ f : ElementName P (Idx κ), ∀ p y, f.read p y →
      ∀ x, V.val p ⊓ v x ≠ ⊥ → x < y := by
  apply ElementName.choose_mono
  · intro p
    obtain ⟨q,l,h⟩ := small_iff.mp a p
    obtain ⟨y,d⟩ := exists_strict_bound reg (h.le_aleph0.trans_lt unc)
      fun x : Agreement.support (V.val q) v => x.val
    exact ⟨q,l,y,fun x e => d ⟨x,e⟩⟩
  exact fun l h x e => h x (ne_bot_of_le_ne_bot e (inf_le_inf_right _ (V.mono l)))

theorem CC.preserves (cc : V.CC) (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (pres : PreservesRegular (RegularCompletion P) κ) : PreservesRegular B κ := by
  intro X size f one
  choose a h using fun i => (cc (f i) (one i)).name_bound reg unc
  obtain ⟨b,above⟩ := exists_name_above pres size a
  apply top_unique
  apply V.test
  intro p
  apply V.dense_le
  intro q _
  obtain ⟨r,l,z,e⟩ := b.dense q
  refine ⟨r,l,le_iSup_of_le z (le_iInf fun i => le_iInf fun y => le_iInf fun ge => ?_)⟩
  refine V.dense_le fun t u => ?_
  obtain ⟨v,m,x,d⟩ := (a i).dense t
  refine ⟨v,m,le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)⟩
  exact by_contra fun pos => ((h i v x d y pos).trans
    (above i v x z d (b.mono (m.trans u) e))).not_ge ge

end Base

end BAOmega2.Relative
