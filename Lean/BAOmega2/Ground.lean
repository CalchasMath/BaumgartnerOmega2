module

public import BAOmega2.Compare

@[expose] public section

/-! # The dependency order and its interpretation in the ground model -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Ground
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network Row
variable {κ : Cardinal.{u}} {I : Type u} [LinearOrder I]

/-- The support bound, the size of the value alphabet and the size of
the table alphabet are independent. This freedom will let us choose
the last two after seeing how large the measured set is. -/
@[ext] structure Band (κ : Cardinal.{u}) where
  lo : Idx κ
  mid : Idx κ
  hi : Idx κ
  left : lo ≤ mid
  right : mid ≤ hi
  low : (#(Iio lo)).IsInaccessible
  high : (#(Iio hi)).IsInaccessible
  room : #(Iio mid) < #(Iio hi)

namespace Band
variable (l : Band κ)

abbrev Label := ↥(Iio l.hi)
abbrev Value := ↥(Iio l.mid)
def cap := #(Iio l.lo)

theorem low_le : l.cap ≤ #l.Value := mk_le_mk_of_subset (Iio_subset_Iio l.left)

theorem small : l.cap < κ := mk_predecessors_lt κ l.lo

theorem lower : l.lo ≤ l.hi := l.left.trans l.right

theorem infinite : ℵ₀ < #l.Value := l.low.aleph0_lt.trans_le l.low_le

theorem limit : l.cap < #l.Label := l.low_le.trans_lt l.room

instance : Nonempty l.Label := mk_ne_zero_iff.mp l.high.ne_zero

instance : Nonempty l.Value := mk_ne_zero_iff.mp (aleph0_pos.trans l.infinite).ne'

end Band

section
variable {l a : Band κ} {i j : I}

@[ext] structure History (l : Band κ) (I : Type u) [LinearOrder I] where
  col : I
  prev : I → Option l.Label
  before : ∀ j, prev j ≠ none → j < col
  size : #{j | prev j ≠ none} ≤ #l.Value

namespace History
variable (h : History l I)

def dom : Set I := {j | h.prev j ≠ none}
def cols : Set I := insert h.col h.dom

theorem below {t : l.Label} (m : h.prev j = some t) : j < h.col :=
  h.before _ (by simp [m])

theorem bounded : h.cols ⊆ Iic h.col := by
  rintro j (rfl|u)
  · exact le_rfl
  exact (h.before _ u).le

theorem bound : #h.cols ≤ #l.Value :=
  mk_insert_le.trans ((add_le_add_left h.size 1).trans_eq
    (Cardinal.add_eq_left l.infinite.le (one_le_aleph0.trans l.infinite.le)))

def take (j : I) : History l I where
  col := j
  prev k := if k < j then h.prev k else none
  before k m := by_contra fun n => m (ite_eq_right n)
  size := (mk_le_mk_of_subset (t := h.dom) (by
    intro k m a
    exact m (by simp [a]))).trans h.size

theorem take_cols {t : l.Label} (m : h.prev j = some t) : (h.take j).cols ⊆ h.cols := by
  rintro k (rfl|a)
  · exact Or.inr (show h.prev k ≠ none by simp [m])
  exact Or.inr fun n => a (by simp [take,n])

theorem take_prev {t : l.Label} (m : (h.take j).prev i = some t) :
    h.prev i = some t := by
  have u : i < j := (h.take j).below m
  simpa [take,u] using m

theorem take_twice (m : i < j) : (h.take j).take i = h.take i := by
  refine History.ext rfl ?_
  funext k
  by_cases a : k < i
  · simp [take,a,a.trans m]
  simp [take,a]

def ofSet (A : Set I) (b : #A ≤ #l.Value) (f : I → l.Label) (i : I) : History l I where
  col := i
  prev j := if j ∈ A ∧ j < i then some (f j) else none
  before j m := (show j ∈ A ∧ j < i from by_contra fun n => m (ite_eq_right n)).2
  size := (mk_le_mk_of_subset (t := A) (by
    intro j m
    exact (show j ∈ A ∧ j < i from by_contra fun n => m (ite_eq_right n)).1)).trans b

variable {A : Set I} {b : #A ≤ #l.Value} {f : I → l.Label}

theorem ofSet_take (a : j < i) : (ofSet A b f i).take j = ofSet A b f j := by
  refine History.ext rfl ?_
  funext k
  by_cases u : k < j
  · simp [take,ofSet,u,u.trans a]
  simp [take,ofSet,u]

theorem ofSet_cols (e : i ∈ A) : (ofSet A b f i).cols = A ∩ Iic i := by
  ext j
  by_cases a : j = i
  · simp [a,cols,ofSet,e]
  simp [cols,dom,ofSet,a,Ne.symm a,le_iff_lt_or_eq]
  exact fun h _ => h

end History

inductive Key (κ : Cardinal.{u}) (I : Type u) [LinearOrder I]
  | levy (x : Idx κ) (n : Idx (ℵ_ 1))
  | slot (l : Band κ) (h : History l I) (t : l.Label)
  | top (i : I)

namespace Key
variable {x y : Idx κ} {h : History l I} {t : l.Label} {A B : Set I} {n k : Key κ I}

def value : Key κ I → Type u
  | levy x _ => x.toOrd.val.ToType
  | slot l _ _ => l.Value
  | top _ => Entry κ

def within (x : Idx κ) (A : Set I) : Set (Key κ I) := {n | match n with
  | levy y _ => y < x
  | slot l h _ => l.hi < x ∧ h.cols ⊆ A
  | top _ => False}

def chain (h : History l I) : Set (Key κ I) :=
  {n | ∃ j t, h.prev j = some t ∧ n = slot l (h.take j) t}

def back (κ : Cardinal.{u}) (I : Type u) [LinearOrder I] : Set (Key κ I) :=
  {n | match n with
  | levy _ _ => True
  | slot _ _ _ => True
  | top _ => False}

def pre (i : I) : Set (Key κ I) := {n | match n with
  | levy _ _ => True
  | slot _ h _ => h.col ≤ i
  | top j => j < i}

def seg (i : I) : Set (Key κ I) := {n | match n with
  | levy _ _ => True
  | slot _ h _ => h.col < i
  | top j => j < i}

def mem : Key κ I → Set (Key κ I)
  | levy _ _ => ∅
  | slot l h _ => within l.lo h.cols ∪ chain h
  | top i => pre i

theorem monotone (lt : x ≤ y) (sub : A ⊆ B) : within (κ := κ) x A ⊆ within y B := by
  intro n m
  cases n with
  | levy _ _ => exact lt_of_lt_of_le m lt
  | slot _ _ _ => exact ⟨m.1.trans_le lt,m.2.trans sub⟩
  | top _ => exact False.elim m

theorem inside : within x A ⊆ back κ I := by
  rintro (_|_|_) m
  · exact trivial
  · exact trivial
  exact m

theorem closed (m : n ∈ within x A) : mem n ⊆ within x A := by
  cases n with
  | levy _ _ => exact empty_subset _
  | top _ => exact False.elim m
  | slot a w _ =>
    rintro k (u|⟨j,t,e,rfl⟩)
    · exact monotone (a.lower.trans m.1.le) m.2 u
    exact ⟨m.1,(w.take_cols e).trans m.2⟩

theorem subchain (m : n ∈ chain h) :
    mem n ⊆ within l.lo h.cols ∪ chain h := by
  obtain ⟨j,t,e,rfl⟩ := m
  rintro k (u|⟨i,r,a,rfl⟩)
  · exact Or.inl (monotone le_rfl (h.take_cols e) u)
  exact Or.inr ⟨i,r,h.take_prev a,by rw [h.take_twice (show i < j from (h.take j).below a)]⟩

theorem in_cols (m : n ∈ mem (slot l h t)) :
    match n with
    | levy _ _ => True
    | slot _ g _ => g.col ∈ h.cols
    | top _ => False := by
  rcases m with u|⟨j,s,e,rfl⟩
  · cases n with
    | levy _ _ => trivial
    | slot _ g _ => exact u.2 (Or.inl rfl)
    | top _ => exact u
  exact Or.inr (show h.prev j ≠ none by simp [e])

theorem back_closed (m : n ∈ back κ I) : mem n ⊆ back κ I := by
  cases n with
  | top _ => exact False.elim m
  | levy _ _ => exact empty_subset _
  | slot _ _ _ =>
    rintro _ (a|⟨_,_,_,rfl⟩)
    · exact inside a
    exact trivial

theorem seg_le : seg (κ := κ) i ⊆ pre i := by
  intro n m
  cases n with
  | slot a w _ => exact (show w.col < i from m).le
  | _ => exact m

theorem mono (e : i ≤ j) : seg (κ := κ) i ⊆ seg j := by
  intro n m
  cases n with
  | levy _ _ => trivial
  | _ => exact lt_of_lt_of_le m e

theorem pre_seg (e : i < j) : pre (κ := κ) i ⊆ seg j := by
  intro n m
  cases n with
  | levy _ _ => trivial
  | slot _ _ _ => exact lt_of_le_of_lt m e
  | top _ => exact lt_trans m e

theorem pre_closed (m : n ∈ pre i) : mem n ⊆ pre i := by
  cases n with
  | levy _ _ => exact empty_subset _
  | top j => exact (pre_seg m).trans seg_le
  | slot a g r =>
    intro k u
    have l := in_cols u
    cases k with
    | levy _ _ => trivial
    | slot _ _ _ => exact le_trans (g.bounded l) m
    | top _ => exact False.elim l

theorem seg_closed (m : n ∈ seg i) : mem n ⊆ seg i := by
  cases n with
  | levy _ _ => exact empty_subset _
  | top j => exact pre_seg m
  | slot a g r =>
    intro k u
    have l := in_cols u
    cases k with
    | levy _ _ => trivial
    | slot _ _ _ => exact lt_of_le_of_lt (g.bounded l) m
    | top _ => exact False.elim l

theorem trans (m : n ∈ mem k) : mem n ⊆ mem k := by
  cases k with
  | levy _ _ => exact False.elim m
  | top i => exact pre_closed m
  | slot _ _ _ =>
    rcases m with a|b
    · exact (closed a).trans subset_union_left
    exact subchain b

variable [WellFoundedLT I]

abbrev Earlier (n k : Key κ I) := n ∈ mem k

omit [WellFoundedLT I] in
theorem levy_acc (x : Idx κ) (j : Idx (ℵ_ 1)) :
    Acc Earlier (levy (I := I) x j) :=
  .intro _ (fun _ e => False.elim e)

theorem slot_acc (x : Idx κ) : ∀ (a : Band κ), a.hi = x →
    ∀ (w : History a I) (r : a.Label), Acc Earlier (slot a w r) := by
  induction x using WellFoundedLT.induction with
  | ind x outer =>
    intro a u
    have aux (i : I) : ∀ w : History a I, w.col = i →
        ∀ r : a.Label, Acc Earlier (slot a w r) := by
      induction i using WellFoundedLT.induction with
      | ind i inner =>
        rintro w rfl r
        refine .intro _ ?_
        rintro k (m|⟨j,t,h,rfl⟩)
        · cases k with
          | levy _ _ => exact levy_acc _ _
          | top _ => exact False.elim m
          | slot b v s => exact outer _ (m.1.trans_le (a.lower.trans_eq u)) b rfl v s
        exact inner j (w.below h) _ rfl _
    exact fun w => aux _ w rfl

theorem wf : WellFounded (Earlier (κ := κ) (I := I)) := by
  have earlier (n : Key κ I) (m : n ∈ back κ I) : Acc Earlier n := by
    cases n with
    | levy _ _ => exact levy_acc _ _
    | slot _ _ _ => exact slot_acc _ _ rfl _ _
    | top _ => exact False.elim m
  have last (i : I) : Acc Earlier (top (κ := κ) i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply Acc.intro
      intro n m
      cases n with
      | top j => exact ih _ m
      | _ => exact earlier _ trivial
  constructor
  intro n
  cases n with
  | top i => exact last i
  | _ => exact earlier _ trivial

end Key

inductive Level (κ : Cardinal.{u})
  | first
  | row (l : Band κ)
  | last

def Key.level : Key κ I → Level κ
  | .levy _ _ => .first
  | .slot l _ _ => .row l
  | .top _ => .last

def Level.cap : Level κ → Cardinal.{u}
  | .first => ℵ_ 1
  | .row l => l.cap
  | .last => κ

theorem Level.regular (hi : κ.IsInaccessible) (r : Level κ) :
    r.cap.IsRegular ∧ ℵ₀ < r.cap ∧ r.cap ≤ κ := by
  cases r with
  | first =>
    have e : ℵ_ 1 < κ := by simpa using hi.isSuccLimit.succ_lt hi.aleph0_lt
    exact ⟨isRegular_aleph_one,aleph0_lt_aleph_one,e.le⟩
  | row l => exact ⟨l.low.isRegular,l.low.aleph0_lt,l.small.le⟩
  | last => exact ⟨hi.isRegular,hi.aleph0_lt,le_rfl⟩

def slice (A : Set (Key κ I)) (r : Level κ) := {n ∈ A | n.level = r}

structure Allowed (A : Set (Key κ I)) : Prop where
  count : (Key.level '' A).Countable
  size : ∀ r, #(slice A r) < r.cap

namespace Allowed
variable {A B : Set (Key κ I)}

theorem sub (h : A ⊆ B) (a : Allowed B) : Allowed A :=
  ⟨a.count.mono (image_mono h), fun r =>
    (mk_le_mk_of_subset (show slice A r ⊆ slice B r from fun _ u => ⟨h u.1,u.2⟩)).trans_lt
      (a.size r)⟩

theorem add (hi : κ.IsInaccessible) (h : Allowed A) (a : Allowed B) : Allowed (A ∪ B) := by
  refine ⟨by rw [image_union]; exact h.count.union a.count,fun r => ?_⟩
  have e : slice (A ∪ B) r = slice A r ∪ slice B r := by ext; simp [slice,or_and_right]
  rw [e]
  exact (mk_union_le _ _).trans_lt
    (add_lt_of_lt (r.regular hi).2.1.le (h.size r) (a.size r))

theorem of_small (hi : κ.IsInaccessible) {r : Level κ}
    (h : ∀ n ∈ A, Key.level n = r) (a : #A < r.cap) : Allowed A := by
  have c : Key.level '' A ⊆ {r} := by
    rintro _ ⟨n,m,rfl⟩
    exact h _ m
  refine ⟨(countable_singleton _).mono c,fun s => ?_⟩
  by_cases u : s = r
  · subst s
    exact (mk_le_mk_of_subset (sep_subset A _)).trans_lt a
  have e : slice A s = ∅ := eq_empty_of_forall_notMem fun n m =>
    u (m.2.symm.trans (h n m.1))
  simpa [e] using aleph0_pos.trans (s.regular hi).2.1

theorem one (hi : κ.IsInaccessible) (n : Key κ I) : Allowed {n} :=
  of_small (r := n.level) hi (fun _ m => (mem_singleton_iff.mp m) ▸ rfl) (by
    rw [mk_singleton]; exact one_lt_aleph0.trans (n.level.regular hi).2.1)

end Allowed

section
variable (hi : κ.IsInaccessible)

theorem Allowed.many (A : ℕ → Set (Key κ I)) (h : ∀ n, Allowed (A n))
    (hi : κ.IsInaccessible) : Allowed (⋃ n, A n) := by
  refine ⟨by rw [image_iUnion]; exact countable_iUnion fun n => (h n).count,fun r => ?_⟩
  let B (n : ULift.{u} ℕ) := slice (A n.down) r
  have e : slice (⋃ n, A n) r ⊆ ⋃ n, B n := by
    intro x m
    obtain ⟨n,t⟩ := mem_iUnion.mp m.1
    exact mem_iUnion.mpr ⟨⟨n⟩,t,m.2⟩
  exact (mk_le_mk_of_subset e).trans_lt (Ranks.small_many (r.regular hi).1
    (mk_le_aleph0.trans_lt (r.regular hi).2.1) fun n => (h n.down).size r)

theorem Allowed.few {A : Set (Key κ I)} (h : Allowed A) (hi : κ.IsInaccessible) :
    #A < κ := by
  let B (r : Key.level '' A) := slice A r.val
  have e : A ⊆ ⋃ r, B r := by
    intro x m
    exact mem_iUnion.mpr ⟨⟨_,mem_image_of_mem _ m⟩,m,rfl⟩
  exact (mk_le_mk_of_subset e).trans_lt (Ranks.small_many hi.isRegular
    (h.count.le_aleph0.trans_lt hi.aleph0_lt) fun r =>
      (h.size _).trans_le (r.val.regular hi).2.2)

variable [WellFoundedLT I]

def shape (hi : κ.IsInaccessible) (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    Shape (Key κ I) where
  V := Key.value
  mem := Key.mem
  trans := Key.trans
  wf := Key.wf
  small := Allowed
  empty := Allowed.of_small (r := .last) hi (fun _ e => False.elim e)
    (by simpa [Level.cap] using aleph0_pos.trans hi.aleph0_lt)
  one := Allowed.one hi
  sub := Allowed.sub
  add := Allowed.add hi
  many A h := Allowed.many A h hi

theorem WordSmall (p : Word (shape hi I)) : #p.supp < κ := Allowed.few p.small hi
end

variable [WellFoundedLT I] {hi : κ.IsInaccessible}
variable {x : Idx κ} {h : History l I} {t : l.Label} {A B : Set I} {n k : Key κ I}
open Key

def layout (hi : κ.IsInaccessible) (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    Layout (shape hi I) I κ where
  seg := Key.seg
  closed _ := fun _ e => seg_closed e
  mono := fun _ _ e => Key.mono e
  node := Key.top
  inj := fun _ _ h => Key.top.inj h
  value _ := Equiv.refl _
  earlier _ _ := Iff.rfl
  column _ _ := Iff.rfl
  sub _ := seg_le
  background := by
    have e : (range (Key.top (κ := κ) (I := I)))ᶜ = Key.back κ I := by
      ext x
      cases x <;> simp [Key.back]
    rw [e]
    exact fun _ m => back_closed m
  thin p := (mk_preimage_of_injective _ _
    (show Injective (Key.top (κ := κ) (I := I)) from fun _ _ h => Key.top.inj h)).trans_lt
      (WordSmall _ p)
  allowed a b := Allowed.of_small (r := .last) hi
    (by rintro _ ⟨_,_,rfl⟩; rfl) (mk_image_le.trans_lt b)

theorem back_eq (hi : κ.IsInaccessible) :
    (layout hi I).back = Key.back κ I := by
  change (range (Key.top (κ := κ) (I := I)))ᶜ = _
  ext n
  cases n <;> simp [Key.back]

theorem levy_back (hi : κ.IsInaccessible) (x : Idx κ) (r : Idx (ℵ_ 1)) :
    levy x r ∈ (layout hi I).back := by rw [back_eq]; exact trivial

theorem slot_back (hi : κ.IsInaccessible) (h : History l I) (t : l.Label) :
    slot l h t ∈ (layout hi I).back := by rw [back_eq]; exact trivial

theorem bounded (hi : κ.IsInaccessible) (large : κ < cof I) :
    Prepare.Bounded (layout hi I) := by
  apply Prepare.bounded_of_support _ large (fun _ => (WordSmall hi _).le)
  have u (j : I) : ∃ i, j < i := by
    obtain ⟨i,g⟩ := below_cof (A := {j}) (by
      rw [mk_singleton]
      exact (one_lt_aleph0.trans hi.aleph0_lt).trans large)
    exact ⟨_,g _ (mem_singleton _)⟩
  rintro (⟨x,r⟩|⟨l,h,t⟩|⟨i⟩)
  · obtain ⟨i,_⟩ := below_cof (A := (∅ : Set I)) (by
      simpa using (aleph0_pos.trans hi.aleph0_lt).trans large)
    exact ⟨i,trivial⟩
  · exact u h.col
  exact u i

theorem few (hi : κ.IsInaccessible) (m : n ∈ (layout hi I).back) :
    #((shape hi I).V n) < κ := by
  rw [back_eq] at m
  cases n with
  | levy u _ => exact mk_toType_lt u.toOrd.2
  | slot _ _ _ => exact mk_predecessors_lt _ _
  | top _ => exact False.elim m

def levels (hi : κ.IsInaccessible) (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    Levels (shape hi I) (layout hi I).back (Level κ) κ where
  lev := Key.level
  count p _ := (show Allowed p.supp from p.small).count
  cap r := if r = .last then 0 else r.cap
  small r := by
    cases r with
    | first => simpa [Level.cap] using hi.isSuccLimit.succ_lt hi.aleph0_lt
    | row l => simpa [Level.cap] using l.small
    | last => simpa using aleph0_pos.trans hi.aleph0_lt
  bound p a r := by
    split
    next e =>
      subst r
      have b : {n ∈ p.supp | n.level = .last} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro n ⟨m,h⟩
        have u := a m
        rw [back_eq] at u
        cases n <;> simp [Key.level,Key.back] at u h
      simp [b]
    exact ((show Allowed p.supp from p.small).size r).le
  few _ m := few hi m
end

def discrete (V : Type u) : Cell V where
  le a b := b = none ∨ a = b
  refl _ := Or.inr rfl
  trans := by
    rintro a b c h (e|e)
    · exact Or.inl e
    subst c
    exact h
  top _ := Or.inl rfl
  strict h := h.elim id Eq.symm

def constant (X V : Type u) : Action X V where
  test _ := discrete V
  uniform s := by
    by_cases a : ∀ n, s n = none
    · exact ⟨none,fun _ _ => ⟨fun i => Or.inl (a i),fun _ _ => Or.inl rfl⟩⟩
    push Not at a
    obtain ⟨n,e⟩ := a
    refine ⟨s n,fun _ b => ⟨fun i => ?_,fun t l => l n⟩⟩
    rcases le_total i n with h|h
    · exact b h
    exact Or.inr ((show s n = none ∨ s i = s n from b h).resolve_left e).symm

theorem one_word {N : Type u} (S : Shape N) (i : N) (x : S.V i) :
    ∃ p : Word S, p.get i = some x ∧ p.supp ⊆ {i} := by
  let f (j : N) : Option (S.V j) := if e : i = j then some (e ▸ x) else none
  have sub : {j | f j ≠ none} ⊆ {i} := by
    intro j m
    exact (show i = j from by_contra fun n => m (dite_eq_right n)).symm
  exact ⟨⟨f,S.sub sub (S.one i)⟩,by simp [f],sub⟩

variable {l a : Band κ} {i j : I}

section
variable [WellFoundedLT I] {hi : κ.IsInaccessible}
variable {x : Idx κ} {h : History l I} {t : l.Label} {A B : Set I} {n k : Key κ I}
open Key
variable {F : Rules (shape hi I)}

abbrev First := Idx (ℵ_ (1 : Ordinal.{u}))

theorem fresh (p : Word (shape hi I)) (x : Idx κ) :
    ∃ r : First.{u}, p.get (levy x r) = none := by
  by_contra! all
  let f (r : First.{u}) : slice p.supp .first := ⟨levy x r,all r,rfl⟩
  have inj : Injective f := by
    intro r s e
    exact (Key.levy.inj (congrArg Subtype.val e)).2
  exact (show Allowed p.supp from p.small).size .first |>.not_ge
    ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))

def Flat (F : Rules (shape hi I)) :=
  ∀ (x : Idx κ) r v, F.cell (levy x r) v = discrete _

theorem collapse (a : Flat F) : Collapses (Force F) (ℵ_ 1) κ := by
  intro x _
  refine ⟨⟨fun p r y => p.val.get (levy x r) = some y,?_,?_,?_⟩⟩
  · intro p q r y l e
    have t := (l (levy x r)).apply q.val (Rules.prior.refl _ _ _)
    rw [a,e] at t
    exact (show some y = none ∨ _ from t).resolve_left (by simp)
  · exact fun e u => Option.some.inj (e.symm.trans u)
  intro p y
  obtain ⟨r,u⟩ := fresh p.val x
  obtain ⟨b,g,m⟩ := one_word (shape hi I) (levy x r) y
  have c : ∀ i ∈ p.val.supp ∩ b.supp, p.val.get i = b.get i := by
    intro i h
    obtain rfl := mem_singleton_iff.mp (m h.2)
    exact (h.1 u).elim
  obtain ⟨q,l,k⟩ := Force.joint (x := p) (y := (⟨b⟩ : Force F)) c
  have t := (k (levy x r)).apply q.val (Rules.prior.refl _ _ _)
  rw [a] at t
  exact ⟨q,l,r,((show b.get (levy x r) = none ∨ _ from t).resolve_left
    (by simp [g])).trans g⟩
end

section
variable {X : Set (Idx κ)} {A : Set I}

namespace History
def graph (h : History l I) : Set (I × Idx κ) :=
  {p | ∃ t, h.prev p.1 = some t ∧ p.2 = t.val}

theorem graph_size (h : History l I) : #h.graph < κ := by
  have inj : InjOn Prod.fst h.graph := by
    rintro ⟨i,x⟩ ⟨t,e,rfl⟩ ⟨j,y⟩ ⟨s,u,rfl⟩ a
    change i = j at a
    subst j
    have : t = s := Option.some.inj (e.symm.trans u)
    rw [this]
  have sub : Prod.fst '' h.graph ⊆ h.dom := by
    rintro _ ⟨p,⟨t,e,_⟩,rfl⟩
    exact show h.prev p.1 ≠ none by simp [e]
  rw [← mk_image_eq_of_injOn _ _ inj]
  exact ((mk_le_mk_of_subset sub).trans h.size).trans_lt (mk_predecessors_lt _ _)

theorem graph_sub (h : History l I) (x : Iio l.hi ⊆ X) (a : h.cols ⊆ A) :
    h.graph ⊆ A ×ˢ X := by
  rintro p ⟨t,e,u⟩
  exact ⟨a (Or.inr (show h.prev p.1 ≠ none by simp [e])), u.symm ▸ x t.property⟩

theorem graph_inj {h w : History l I} (c : h.col = w.col) (e : h.graph = w.graph) :
    h = w := by
  refine History.ext c ?_
  have u (g : History l I) (j : I) (r : l.Label) :
      (j,r.val) ∈ g.graph ↔ g.prev j = some r := by
    constructor
    · rintro ⟨t,m,eq⟩
      exact (show r = t from Subtype.ext eq).symm ▸ m
    exact fun a => ⟨r,a,rfl⟩
  funext j
  apply Option.ext
  intro r
  rw [← u,← u,e]

end History
end

namespace Key
variable {x y : Idx κ} {h : History l I} {t : l.Label} {A B : Set I} {n k : Key κ I}

section
variable {X : Set (Idx κ)}

def room (X : Set (Idx κ)) (A : Set I) : Set (Key κ I) := {n | match n with
  | levy x _ => x ∈ X
  | slot a h _ => a.hi ∈ X ∧ h.cols ⊆ A
  | top _ => False}

abbrev Data (κ : Cardinal.{u}) (I : Type u) :=
  Idx κ × Idx κ × Idx κ × Idx κ × I × Set (I × Idx κ)

def store : Key κ I → ((Idx κ × First.{u}) ⊕ Data κ I) ⊕ I
  | levy x r => .inl (.inl (x,r))
  | slot a w s => .inl (.inr (a.lo,a.mid,a.hi,s.val,w.col,w.graph))
  | top i => .inr i

theorem store_inj : Injective (store (κ := κ) (I := I)) := by
  rintro (_|⟨a,w,s⟩|_) (_|⟨b,v,r⟩|_) e <;> simp [store] at e
  · obtain ⟨rfl,rfl⟩ := e
    rfl
  · obtain ⟨d,m,c,h,i,g⟩ := e
    have eq : a = b := Band.ext d m c
    subst b
    rw [show s = r from Subtype.ext h,History.graph_inj i g]
  · rw [e]

def data (X : Set (Idx κ)) (A : Set I) : Set (Data κ I) :=
  X ×ˢ X ×ˢ X ×ˢ X ×ˢ A ×ˢ candidates κ (A ×ˢ X)

theorem store_room (down : IsLowerSet X) :
    store '' room X A ⊆ Sum.inl '' (Sum.inl '' (X ×ˢ (Set.univ : Set First.{u})) ∪ Sum.inr '' data X A) := by
  rintro _ ⟨n,m,rfl⟩
  cases n with
  | levy x r => exact ⟨_,Or.inl ⟨(x,r),⟨m,mem_univ _⟩,rfl⟩,rfl⟩
  | top _ => exact False.elim m
  | slot a w s =>
    have sub : Iio a.hi ⊆ X := fun _ e => down (le_of_lt e) m.1
    exact ⟨_,Or.inr ⟨(a.lo,a.mid,a.hi,s.val,w.col,w.graph),
      ⟨down a.lower m.1,down a.right m.1,m.1,sub s.property,m.2 (Or.inl rfl),
        w.graph_sub sub m.2,w.graph_size⟩,rfl⟩,rfl⟩
end

variable {X : Set (Idx κ)} {μ : Cardinal.{u}}

theorem pair_lt {V W : Type u} {b : Set V} {c : Set W} (inf : ℵ₀ ≤ μ)
    (h : #b < μ) (r : #c < μ) : #(b ×ˢ c) < μ := by
  rw [(Equiv.Set.prod _ _).cardinal_eq]
  exact prod_small inf h r

theorem room_small (down : IsLowerSet X) (unc : ℵ_ 1 < μ)
    (sx : #X < μ) (sa : #A < μ)
    (few : #(candidates κ (A ×ˢ X)) < μ) : #(room X A) < μ := by
  have inf := (aleph0_lt_aleph_one.trans unc).le
  have s : #(data X A) < μ := pair_lt inf sx (pair_lt inf sx
    (pair_lt inf sx (pair_lt inf sx (pair_lt inf sa few))))
  have r : #(X ×ˢ (Set.univ : Set First.{u})) < μ :=
    pair_lt inf sx (by rw [mk_univ,mk_ord_toType]; exact unc)
  rw [← mk_image_eq_of_injOn _ _ store_inj.injOn]
  exact (mk_le_mk_of_subset (store_room down)).trans_lt (mk_image_le.trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt inf (mk_image_le.trans_lt r)
      (mk_image_le.trans_lt s))))

theorem within_size (h : History l I) : #(within l.lo h.cols) < #l.Label := by
  change #(room (Iio l.lo) h.cols) < #l.Label
  have inf := l.high.aleph0_lt
  have unc : ℵ_ 1 < #l.Label := by simpa using l.high.isSuccLimit.succ_lt inf
  have c := h.bound.trans_lt l.room
  exact room_small (IsLowerSet.Iio _) unc l.limit c
    (few_inside l.high (pair_lt inf.le c l.limit))

theorem room_bound (hi : κ.IsInaccessible) (u : #A ≤ κ) :
    #(room (κ := κ) Set.univ A) ≤ κ := by
  have lt : ℵ_ 1 < κ := by simpa using hi.isSuccLimit.succ_lt hi.aleph0_lt
  have s : #(Set.univ : Set (Idx κ)) ≤ κ := by rw [mk_univ,mk_ord_toType]
  have t : #(A ×ˢ (Set.univ : Set (Idx κ))) ≤ κ := by
    rw [(Equiv.Set.prod _ _).cardinal_eq]
    exact Iteration.product_le hi.aleph0_lt.le u s
  exact lt_succ_iff.mp (room_small isLowerSet_univ (lt.trans (lt_succ _))
    (lt_succ_iff.mpr s) (lt_succ_iff.mpr u) (few_top hi (lt_succ_iff.mpr t)))

def memory (h : History l I) := within l.lo h.cols ∪ chain h

theorem chain_size (h : History l I) : #(chain h) < #l.Label := by
  let f (j : h.dom) : Key κ I :=
    slot l (h.take j) ((h.prev j).get (Option.isSome_iff_ne_none.mpr j.property))
  have u : chain h ⊆ range f := by
    rintro n ⟨j,t,m,rfl⟩
    refine ⟨⟨j,show h.prev j ≠ none by simp [m]⟩,?_⟩
    simp [f,m]
  exact (mk_le_mk_of_subset u).trans_lt (mk_range_le.trans_lt (h.size.trans_lt l.room))

theorem memory_size (h : History l I) : #(memory h) < #l.Label :=
  Ranks.small_union l.high (within_size h) (chain_size h)

theorem memory_value (m : n ∈ memory h) : #n.value < #l.Label := by
  rcases m with a|⟨j,t,e,rfl⟩
  · cases n with
    | levy x _ =>
      have b : #x.toOrd.val.ToType = #(Iio x) := (mk_toType _).trans (mk_predecessors _).symm
      exact b.trans_lt ((mk_le_mk_of_subset (Iio_subset_Iio (le_of_lt a))).trans_lt l.limit)
    | slot g w s =>
      exact (mk_le_mk_of_subset (Iio_subset_Iio (g.right.trans a.1.le))).trans_lt l.limit
    | top _ => exact False.elim a
  exact l.room

end Key

variable [WellFoundedLT I] {hi : κ.IsInaccessible}
variable {x : Idx κ} {h : History l I} {t : l.Label} {A B : Set I} {n k : Key κ I}
open Key

section
open Prepare

omit [LinearOrder I] [WellFoundedLT I] in
theorem actions {X V : Type u} {μ : Cardinal.{u}} (big : μ.IsInaccessible)
    (a : #X < μ) (b : #V < μ) : #(Action X V) < μ := by
  let f (r : Action X V) := {z : X × Option V × Option V | (r.test z.1).le z.2.1 z.2.2}
  have inj : Injective f := by
    rintro ⟨s,u⟩ ⟨t,v⟩ h
    have eq : s = t := by
      funext x
      have g : (s x).le = (t x).le :=
        funext fun i => funext fun j => propext (Set.ext_iff.mp h (x,i,j))
      have ext : ∀ c d : Cell V, c.le = d.le → c = d := by
        rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ e
        exact Cell.mk.injEq .. |>.mpr e
      exact ext _ _ g
    subst t
    rfl
  have c := option_small big.aleph0_lt.le b
  apply (mk_le_of_injective inj).trans_lt
  rw [mk_set]
  exact big.isStrongLimit.isStrongPrelimit
    (prod_small big.aleph0_lt.le a (prod_small big.aleph0_lt.le c c))

abbrev Local (hi : κ.IsInaccessible) (h : History l I) :=
  Region (shape hi I) (memory h)

theorem local_size (hi : κ.IsInaccessible) (h : History l I) :
    #(Local hi h) < #l.Label := by
  let f (v : Local hi h) (n : memory h) := v.val.get n
  have inj : Injective f := by
    intro v w e
    apply Subtype.ext
    apply Word.ext
    funext n
    by_cases m : n ∈ memory h
    · exact congrFun e ⟨n,m⟩
    exact (not_not.mp fun a => m (v.property a)).trans
      (not_not.mp fun a => m (w.property a)).symm
  exact (mk_le_of_injective inj).trans_lt (mk_pi_lt l.high (memory_size h)
    (fun n => option_small l.high.aleph0_lt.le (memory_value n.property)))

theorem tables (hi : κ.IsInaccessible) (h : History l I) :
    ∃ f : l.Label → Action (Local hi h) l.Value, Surjective f := by
  have b := actions l.high (local_size hi h) l.room
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp b.le
  have : Nonempty (Action (Local hi h) l.Value) := ⟨constant _ _⟩
  exact ⟨invFun g,invFun_surjective g.injective⟩
end

variable {D : Prepare.Codes (layout hi I)}

def view (h : History l I) (p : Word (shape hi I)) : Local hi h :=
  ⟨p.trim (memory h),Word.supported.mp (Word.restrict_left Subset.rfl _)⟩

def lower (hi : κ.IsInaccessible) (n : Key κ I) :
    Action (Word (shape hi I)) ((shape hi I).V n) :=
  match n with
  | .slot _ h t => ((tables hi h).choose t).map (view h)
  | _ => constant _ _

def order (D : Prepare.Codes (layout hi I)) :=
  D.rules hi (fun n _ => lower hi n)

theorem evaluates (D : Prepare.Codes (layout hi I)) : D.Evaluates (order D) :=
  D.evaluates hi _

theorem input (D : Prepare.Codes (layout hi I)) (m : n ∈ (layout hi I).back)
    (p : Word (shape hi I)) :
    (order D).cell n p = (lower hi n).test (p.trim n.mem) := by
  change (D.which hi (fun n _ => lower hi n) n _).test _ = _
  rw [D.low hi _ n m]
  rfl

theorem collapses (D : Prepare.Codes (layout hi I)) :
    Collapses (Force (order D)) (ℵ_ 1) κ := by
  apply collapse
  intro x r v
  rw [input D (levy_back hi x r)]
  rfl

theorem realizes (D : Prepare.Codes (layout hi I)) (h : History l I)
    (B : Action (Word (shape hi I)) l.Value) :
    ∃ t, ∀ p, (order D).cell (slot l h t) p = B.test (p.trim (memory h)) := by
  obtain ⟨t,e⟩ := (tables hi h).choose_spec (B.map Subtype.val)
  refine ⟨t,fun p => ?_⟩
  rw [input D (slot_back hi h t)]
  change ((tables hi h).choose t).test (view h (p.trim (memory h))) = _
  rw [e]
  exact congrArg B.test (Word.restrict_left Subset.rfl _)

variable (hi : κ.IsInaccessible)

theorem through_le (i : I) : (layout hi I).through i ⊆ room Set.univ (Iic i) := by
  rintro n ⟨a,b⟩
  rw [back_eq] at a
  cases n with
  | levy x _ => exact mem_univ x
  | slot _ w _ => exact ⟨mem_univ _,w.bounded.trans (Iic_subset_Iic.mpr b)⟩
  | top _ => exact False.elim a

theorem columns (size : ∀ i : I, #(Iio i) ≤ κ) (i : I) :
    #((layout hi I).through i) ≤ κ := by
  have a : #(Iic i) ≤ κ := by
    rw [show Iic i = insert i (Iio i) from by ext; simp [le_iff_eq_or_lt]]
    exact mk_insert_le.trans ((add_le_add_left (size _) 1).trans_eq
      (Cardinal.add_eq_left hi.aleph0_lt.le (one_le_aleph0.trans hi.aleph0_lt.le)))
  exact (mk_le_mk_of_subset (through_le hi _)).trans (room_bound hi a)

theorem triggers (size : ∀ i : I, #(Iio i) ≤ κ) (i : I) :
    #(Prepare.Region (shape hi I) ((layout hi I).through i)) ≤ κ :=
  Prepare.words hi (columns hi size i) (fun _ h => (few hi h.1).le)
    (fun _ _ => WordSmall hi _)

theorem keys (hi : κ.IsInaccessible) (size : ∀ i : I, #(Iio i) ≤ κ) (large : κ < cof I)
    (total : #I ≤ 2 ^ κ) : #(Key κ I) ≤ 2 ^ κ := by
  let a (i) := insert (Key.top i) ((layout hi I).through i)
  have sub : Set.univ ⊆ ⋃ i, a i := by
    rintro n _
    cases n with
    | levy x r =>
      obtain ⟨i,_⟩ := below_cof (A := (∅ : Set I))
        (by simpa using (aleph0_pos.trans hi.aleph0_lt).trans large)
      exact mem_iUnion.mpr ⟨i,Or.inr ⟨levy_back hi _ _,trivial⟩⟩
    | slot l w t => exact mem_iUnion.mpr ⟨w.col,Or.inr ⟨slot_back hi w t,le_rfl⟩⟩
    | top i => exact mem_iUnion.mpr ⟨i,Or.inl rfl⟩
  have b (i) : #(a i) ≤ κ := mk_insert_le.trans
    ((add_le_add_left (columns hi size i) 1).trans_eq
      (Cardinal.add_eq_left hi.aleph0_lt.le (one_le_aleph0.trans hi.aleph0_lt.le)))
  exact mk_univ.ge.trans ((mk_le_mk_of_subset sub).trans
    (union_bound (hi.aleph0_lt.trans (cantor κ)).le total a
      (fun i => (b i).trans (cantor κ).le)))

omit [LinearOrder I] [WellFoundedLT I] in
theorem entries (hi : κ.IsInaccessible) : #(Entry κ) ≤ (2 : Cardinal.{u}) ^ κ := by
  let μ := (2 : Cardinal.{u}) ^ κ
  have inf := hi.aleph0_lt.le
  have k : κ ≤ μ := (cantor κ).le
  have b := inf.trans k
  have tags : #(Tag κ) ≤ μ := (Reading.tag_size inf).le.trans k
  have guards : #(Row.Guard κ) ≤ μ := by
    rw [Row.Guard,mk_sum,lift_id,lift_id,mk_ord_toType,mk_ord_toType]
    exact (Cardinal.add_eq_right b k).le
  have pow : μ ^ κ = μ := by unfold μ; rw [← power_mul,mul_eq_self inf]
  let f (e : Entry κ) : Pieces κ (Tag κ) × Pieces κ (Row.Guard κ) :=
    (⟨e.pos,e.few.le⟩,⟨e.neg,e.small.le⟩)
  have inj : Injective f := fun p q e =>
    Entry.ext (congrArg (fun u => u.1.val) e) (congrArg (fun u => u.2.val) e)
  exact (mk_le_of_injective inj).trans (Iteration.product_le b
    (pieces_size b pow tags) (pieces_size b pow guards))

theorem words (size : ∀ i : I, #(Iio i) ≤ κ) (large : κ < cof I)
    (total : #I ≤ 2 ^ κ) : #(Word (shape hi I)) ≤ 2 ^ κ := by
  apply Prepare.word_bound hi.aleph0_lt.le (keys hi size large total) _ (fun _ => (WordSmall hi _).le)
  intro n
  rcases (layout hi I).split n with b|⟨i,rfl⟩
  · exact (few hi b).le.trans (cantor κ).le
  exact entries hi

theorem codes (size : ∀ i : I, #(Iio i) ≤ κ) (large : κ < cof I)
    (total : #I ≤ 2 ^ κ) : Nonempty (Prepare.Codes (layout hi I)) :=
  Prepare.codes _ hi.isRegular (words hi size large total) (triggers hi size)

end BAOmega2.Ground
