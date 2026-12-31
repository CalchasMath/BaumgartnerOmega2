module

public import BAOmega2.Network

@[expose] public section

/-! # The upper coordinates of the preparation -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Row
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network
variable {κ : Cardinal.{u}}

/-- A positive entry supplies one output when finitely many conditions
on the background hold. A guard either bounds addresses or gives a
code for a prediction. -/
abbrev Tag (κ : Cardinal.{u}) := Idx κ × Finset (Idx κ)
abbrev Guard (κ : Cardinal.{u}) := Idx κ ⊕ Idx ((2 : Cardinal.{u}) ^ κ)

@[ext] structure Entry (κ : Cardinal.{u}) where
  pos : Set (Tag κ)
  neg : Set (Guard κ)
  few : #pos < κ
  small : #neg < κ

abbrev Term (κ : Cardinal.{u}) := Option (Entry κ)

def pos : Term κ → Set (Tag κ)
  | none => ∅
  | some a => a.pos

def neg : Term κ → Set (Guard κ)
  | none => ∅
  | some a => a.neg

theorem few_pos (reg : κ.IsRegular) (a : Term κ) : #(pos a) < κ := by
  cases a with
  | none => simpa [pos] using aleph0_pos.trans_le reg.aleph0_le
  | some a => exact a.few

theorem few_neg (reg : κ.IsRegular) (a : Term κ) : #(neg a) < κ := by
  cases a with
  | none => simpa [neg] using aleph0_pos.trans_le reg.aleph0_le
  | some a => exact a.small

/-- At a fixed earlier condition the activation and prohibition
predicates have fixed truth values. -/
structure Test (κ : Cardinal.{u}) where
  holds : Idx κ → Prop
  ban : Guard κ → Idx κ → Prop

namespace Test
variable (v : Test κ) {p q r : Term κ} {y : Idx κ}

def Hit (p : Term κ) (y : Idx κ) :=
  ∃ a, (y,a) ∈ pos p ∧ ∀ t ∈ a, v.holds t

structure Le (p q : Term κ) : Prop where
  occupied : q ≠ none → p ≠ none
  guards : neg q ⊆ neg p
  hit : ∀ y, v.Hit q y → v.Hit p y
  safe : ∀ y, v.Hit p y → ¬v.Hit q y → ∀ g ∈ neg q, ¬v.ban g y

def cell : Cell (Entry κ) where
  le := v.Le
  refl _ := ⟨id,Subset.rfl,fun _ => id,fun _ h n => (n h).elim⟩
  trans {a b c} h t := by
    refine ⟨fun p => h.occupied (t.occupied p),t.guards.trans h.guards,
      fun _ p => h.hit _ (t.hit _ p),?_⟩
    intro y u d g m
    by_cases old : v.Hit b y
    · exact t.safe y old d g m
    exact h.safe y u old g (t.guards m)
  top _ := ⟨fun h => (h rfl).elim,empty_subset _,by simp [Hit,pos],by simp [neg]⟩
  strict h := not_not.mp fun n => h.occupied n rfl

variable {v}

theorem Le.mono (e : neg q ⊆ neg p) (a : q ≠ none → p ≠ none)
    (h : ∀ y, v.Hit p y ↔ v.Hit q y) : v.Le p q :=
  ⟨a,e,fun y => (h y).mpr,fun y u m => (m ((h y).mp u)).elim⟩

theorem Hit.bound (h : v.Hit p y) : y ∈ Prod.fst '' pos p := by
  obtain ⟨a,h,_⟩ := h
  exact ⟨_,h,rfl⟩

end Test

section
variable {v : Test κ} {p q r : Term κ} {x y b : Idx κ} {g : Guard κ}

/-- For a small family the union has exactly the positive and negative
entries supplied by members of the family. -/
structure Joins (A : Set (Term κ)) (p : Term κ) : Prop where
  active : p ≠ none ↔ ∃ q ∈ A, q ≠ none
  positive : ∀ a, a ∈ pos p ↔ ∃ q ∈ A, a ∈ pos q
  negative : ∀ g, g ∈ neg p ↔ ∃ q ∈ A, g ∈ neg q

section
variable {A : Set (Term κ)}

theorem union (reg : κ.IsRegular) (size : #A < κ) :
    ∃ p, Joins A p := by
  by_cases h : ∃ q ∈ A, q ≠ none
  · let e : Entry κ := ⟨⋃ a : A, pos a.val,⋃ a : A, neg a.val,
      Ranks.small_many reg size (fun _ => few_pos reg _),
      Ranks.small_many reg size (fun _ => few_neg reg _)⟩
    refine ⟨some e,iff_of_true (by simp) h,?_,?_⟩
    · intro a
      exact ⟨fun m => by
        obtain ⟨q,m⟩ := mem_iUnion.mp (show a ∈ ⋃ x : A, pos x.val from m)
        exact ⟨_,q.property,m⟩,fun ⟨q,u,m⟩ => mem_iUnion.mpr ⟨⟨q,u⟩,m⟩⟩
    intro a
    exact ⟨fun m => by
      obtain ⟨q,m⟩ := mem_iUnion.mp (show a ∈ ⋃ x : A, neg x.val from m)
      exact ⟨_,q.property,m⟩,fun ⟨q,u,m⟩ => mem_iUnion.mpr ⟨⟨q,u⟩,m⟩⟩
  refine ⟨none,iff_of_false (by simp) h,?_,?_⟩
  · exact fun _ => iff_of_false (by simp [pos]) (fun ⟨q,m,u⟩ =>
      h ⟨q,m,fun e => by subst q; exact u⟩)
  exact fun _ => iff_of_false (by simp [neg]) (fun ⟨q,m,u⟩ =>
    h ⟨q,m,fun e => by subst q; exact u⟩)

namespace Joins
theorem hits (a : Joins A p) : v.Hit p y ↔ ∃ q ∈ A, v.Hit q y := by
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨q,e,u⟩ := (a.positive _).mp m
    exact ⟨q,e,t,u,h⟩
  rintro ⟨q,e,t,m,h⟩
  exact ⟨t,(a.positive _).mpr ⟨q,e,m⟩,h⟩

theorem below (a : Joins A p) (directed : ∀ q ∈ A, ∀ r ∈ A, ∃ s ∈ A, v.Le s q ∧ v.Le s r)
    (m : q ∈ A) : v.Le p q := by
  refine ⟨fun h => a.active.mpr ⟨_,m,h⟩,fun _ h => (a.negative _).mpr ⟨_,m,h⟩,
    fun _ h => a.hits.mpr ⟨_,m,h⟩,?_⟩
  intro y h n
  obtain ⟨r,b,u⟩ := a.hits.mp h
  obtain ⟨s,_,l,k⟩ := directed q m r b
  exact l.safe _ (k.hit _ u) n

theorem greatest (a : Joins A p) (b : ∀ q ∈ A, v.Le r q) : v.Le r p := by
  refine ⟨fun h => ?_,fun g h => ?_,fun y h => ?_,?_⟩
  · obtain ⟨q,m,u⟩ := a.active.mp h
    exact (b _ m).occupied u
  · obtain ⟨q,m,u⟩ := (a.negative _).mp h
    exact (b _ m).guards u
  · obtain ⟨q,m,u⟩ := a.hits.mp h
    exact (b _ m).hit _ u
  intro y h n g u
  obtain ⟨q,m,t⟩ := (a.negative _).mp u
  exact (b _ m).safe y h (fun e => n (a.hits.mpr ⟨q,m,e⟩)) g t

theorem uniform (reg : κ.IsRegular) (gt : ℵ₀ < κ) (s : ℕ → Term κ) :
    ∃ x, ∀ v : Test κ, v.cell.Down s → v.cell.Greatest s x := by
  obtain ⟨p,h⟩ := Row.union reg ((countable_range s).le_aleph0.trans_lt gt)
  refine ⟨p,fun v a => ⟨fun n => h.below ?_ (mem_range_self _),fun _ b =>
    h.greatest (by rintro _ ⟨n,rfl⟩; exact b n)⟩⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact ⟨s (max i j),mem_range_self _,a (le_max_left _ _),a (le_max_right _ _)⟩

end Joins
end

/-- The new guards are added unconditionally. A positive entry
from p requires one extra condition b on the background. -/
def mix (hi : κ.IsInaccessible) (p q : Term κ) (b : Idx κ) : Term κ :=
  if p = none ∧ q = none then none else
    some ⟨pos q ∪ (fun a : Tag κ => (a.1,insert b a.2)) '' pos p,neg q ∪ neg p,
      Ranks.small_union hi (few_pos hi.isRegular q)
        (mk_image_le.trans_lt (few_pos hi.isRegular p)),
      Ranks.small_union hi (few_neg hi.isRegular q) (few_neg hi.isRegular p)⟩

section
variable {hi : κ.IsInaccessible}

theorem mix_empty : mix hi none none b = none := ite_eq_left ⟨rfl,rfl⟩

theorem mix_ne (a : p ≠ none ∨ q ≠ none) : mix hi p q b ≠ none := by
  unfold mix
  rw [ite_eq_right (show ¬(p = none ∧ q = none) from
    fun e => a.elim (fun u => u e.1) (fun u => u e.2))]
  simp

theorem mix_pos : pos (mix hi p q b) =
    pos q ∪ (fun a : Tag κ => (a.1,insert b a.2)) '' pos p := by
  unfold mix
  split
  · next h => simp [h.1,h.2,pos]
  rfl

theorem mix_neg : neg (mix hi p q b) = neg q ∪ neg p := by
  unfold mix
  split
  · next h => simp [h.1,h.2,neg]
  rfl

theorem mix_hit : v.Hit (mix hi p q b) y ↔ v.Hit q y ∨ v.holds b ∧ v.Hit p y := by
  constructor
  · rintro ⟨t,h,u⟩
    rw [mix_pos] at h
    rcases h with m|⟨⟨x,a⟩,m,e⟩
    · exact Or.inl ⟨t,m,u⟩
    change (x,insert b a) = (y,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Or.inr ⟨u _ (Finset.mem_insert_self _ _),a,m,
      fun z h => u z (Finset.mem_insert_of_mem h)⟩
  rintro (⟨t,h,u⟩|⟨l,t,h,u⟩)
  · exact ⟨t,mix_pos.symm ▸ Or.inl h,u⟩
  refine ⟨insert b t,?_,?_⟩
  · rw [mix_pos]
    exact Or.inr ⟨(y,t),h,rfl⟩
  intro z h
  exact (Finset.mem_insert.mp h).elim (fun e => e.symm ▸ l) (u _)

theorem mix_left (m : v.holds b) (a : v.Le p q) : v.Le (mix hi p q b) p :=
  Test.Le.mono (by rw [mix_neg]; exact subset_union_right)
    (fun h => mix_ne (Or.inl h)) fun y => by
      rw [mix_hit]
      exact ⟨fun h => h.elim (a.hit _) And.right,fun h => Or.inr ⟨m,h⟩⟩

theorem mix_right (a : v.holds b → v.Le p q) : v.Le (mix hi p q b) q := by
  by_cases m : v.holds b
  · exact v.cell.trans (mix_left m (a m)) (a m)
  exact Test.Le.mono (by rw [mix_neg]; exact subset_union_left)
    (fun h => mix_ne (Or.inr h)) fun y => by simp [mix_hit,m]
end

variable (hi : κ.IsInaccessible)

theorem singleton (hi : κ.IsInaccessible) {X : Type u} (x : X) : #({x} : Set X) < κ := by
  simpa using one_lt_aleph0.trans hi.aleph0_lt

def reserve (p : Term κ) (g : Guard κ) : Term κ :=
  some ⟨pos p,{g} ∪ neg p,few_pos hi.isRegular p,
    Ranks.small_union hi (singleton hi g) (few_neg hi.isRegular p)⟩

def supply (p : Term κ) (y : Idx κ) : Term κ :=
  some ⟨{(y,∅)} ∪ pos p,neg p,Ranks.small_union hi (singleton hi _) (few_pos hi.isRegular p),
    few_neg hi.isRegular p⟩

theorem reserve_le (v : Test κ) (p : Term κ) (g : Guard κ) : v.Le (reserve hi p g) p :=
  Test.Le.mono subset_union_right (fun _ => by simp [reserve]) (fun _ => Iff.rfl)

theorem new_hit : v.Hit (supply hi p y) y :=
  ⟨∅,Or.inl rfl,by simp⟩

theorem supply_le (a : ∀ g ∈ neg p, ¬v.ban g y) : v.Le (supply hi p y) p := by
  refine ⟨fun _ => by simp [supply],Subset.rfl,fun _ ⟨t,m,h⟩ => ⟨t,Or.inr m,h⟩,?_⟩
  rintro z ⟨t,mem,h⟩ n
  change (z,t) ∈ ({(y,∅)} : Set (Tag κ)) ∪ pos p at mem
  have eq : z = y := congrArg Prod.fst (show (z,t) = (y,∅) from
    mem.resolve_right (fun m => n ⟨t,m,h⟩))
  exact eq.symm ▸ a

def combine (p q : Term κ) : Term κ :=
  if p = none ∧ q = none then none else
    some ⟨pos p ∪ pos q,neg p ∪ neg q,
      Ranks.small_union hi (few_pos hi.isRegular p) (few_pos hi.isRegular q),
      Ranks.small_union hi (few_neg hi.isRegular p) (few_neg hi.isRegular q)⟩

theorem combine_same (h : p = none ∨ q = none ∨ pos p = pos q) (v : Test κ) :
    v.Le (combine hi p q) p ∧ v.Le (combine hi p q) q := by
  unfold combine
  split
  · next e => rw [e.1,e.2]; exact ⟨v.cell.refl _,v.cell.refl _⟩
  rcases h with rfl|rfl|eq
  · simp only [pos,neg,empty_union]
    exact ⟨v.cell.top _,Test.Le.mono Subset.rfl (fun _ => by simp) (fun _ => Iff.rfl)⟩
  · simp only [pos,neg,union_empty]
    exact ⟨Test.Le.mono Subset.rfl (fun _ => by simp) (fun _ => Iff.rfl),v.cell.top _⟩
  have a (y) : v.Hit (some ⟨pos p ∪ pos q,neg p ∪ neg q,
      Ranks.small_union hi (few_pos hi.isRegular p) (few_pos hi.isRegular q),
      Ranks.small_union hi (few_neg hi.isRegular p) (few_neg hi.isRegular q)⟩) y ↔
      v.Hit q y := by
    simp only [Test.Hit,show ∀ x : Entry κ, pos (some x) = x.pos from fun _ => rfl,eq,union_self]
  exact ⟨Test.Le.mono subset_union_left (fun _ => by simp)
    (fun y => (a y).trans (by simp only [Test.Hit,eq])),
    Test.Le.mono subset_union_right (fun _ => by simp) a⟩
end

variable {N I : Type u} [LinearOrder I] {S : Shape N} {F : Rules S}
variable {i j : I} {n : N} {p q r : Word S} {k l : Force F}

/-- A single top slot at each column. The background through a given
column includes whatever lower slots occur in its memory. -/
structure Layout (S : Shape N) (I : Type u) [LinearOrder I] (κ : Cardinal.{u})
    extends Filtration S I where
  node : I → N
  inj : Injective node
  value : ∀ i, S.V (node i) ≃ Entry κ
  earlier : ∀ j i, node j ∈ S.mem (node i) ↔ j < i
  column : ∀ j i, node j ∈ seg i ↔ j < i
  sub : ∀ i, seg i ⊆ S.mem (node i)
  background : S.Closed (range node)ᶜ
  thin : ∀ p : Word S, #(node ⁻¹' p.supp) < κ
  allowed : ∀ a : Set I, #a < κ → S.small (node '' a)

namespace Layout
variable (T : Layout S I κ)

def back := (range T.node)ᶜ

def front := range T.node

def through (i : I) := T.back ∩ S.mem (T.node i)

theorem back_closed : S.Closed T.back := T.background

theorem through_closed (i) : S.Closed (T.through i) := T.back_closed.inter (S.closed _)

theorem through_mono : Monotone T.through := by
  intro i j h
  rcases h.lt_or_eq with l|rfl
  · exact fun _ e => ⟨e.1,S.trans ((T.earlier i j).mpr l) e.2⟩
  exact Subset.rfl

theorem top_out (i) : T.node i ∉ T.back := fun h => h (mem_range_self _)

theorem split (n : N) : n ∈ T.back ∨ ∃ i, n = T.node i := by
  by_cases h : n ∈ T.back
  · exact Or.inl h
  obtain ⟨i,e⟩ := not_not.mp (show ¬¬n ∈ range T.node from h)
  exact Or.inr ⟨i,e.symm⟩

def get (p : Word S) (i : I) : Term κ :=
  (Equiv.optionCongr (T.value i)) (p.get (T.node i))

theorem empty_iff : T.get p i = none ↔ p.get (T.node i) = none := by
  change (Equiv.optionCongr (T.value i)) _ = (Equiv.optionCongr (T.value i)) none ↔ _
  exact (Equiv.optionCongr _).injective.eq_iff

theorem equal : T.get p i = T.get q i ↔ p.get (T.node i) = q.get (T.node i) :=
  (Equiv.optionCongr _).injective.eq_iff

theorem small (p : Word S) : #{i | T.get p i ≠ none} < κ :=
  (mk_le_mk_of_subset (show {i | T.get p i ≠ none} ⊆ T.node ⁻¹' p.supp from
    fun _ u h => u (T.empty_iff.mpr h))).trans_lt (T.thin p)

theorem ext (a : ∀ n ∈ T.back, p.get n = q.get n) (b : ∀ i, T.get p i = T.get q i) :
    p = q := by
  apply Word.ext
  funext n
  rcases T.split n with h|⟨i,rfl⟩
  · exact a n h
  exact T.equal.mp (b i)

end Layout

variable {T : Layout S I κ} {x y : Idx κ}

namespace Layout
variable (T : Layout S I κ)

private def assign (p : Word S) (f : I → Term κ) (n : N) : Option (S.V n) := by
  classical
  exact if h : n ∈ range T.node then
      h.choose_spec ▸ (Equiv.optionCongr (T.value h.choose)).symm (f h.choose)
    else p.get n

private theorem assign_node (p : Word S) (f : I → Term κ) (i : I) :
    T.assign p f (T.node i) = (Equiv.optionCongr (T.value i)).symm (f i) := by
  unfold assign
  have h : T.node i ∈ range T.node := mem_range_self _
  rw [dite_eq_left h]
  have aux (j : I) (e : T.node j = T.node i) :
      (e ▸ (Equiv.optionCongr (T.value j)).symm (f j) : Option (S.V (T.node i))) =
      (Equiv.optionCongr (T.value i)).symm (f i) := by
    have eq := T.inj e
    subst j
    rfl
  exact aux h.choose h.choose_spec

theorem assemble (p : Word S) (f : I → Term κ) (small : #{i | f i ≠ none} < κ) :
    ∃ q : Word S, (∀ n ∈ T.back, q.get n = p.get n) ∧ ∀ i, T.get q i = f i := by
  have back (n) (h : n ∈ T.back) : T.assign p f n = p.get n := dite_eq_right h
  have ok : S.small {n | T.assign p f n ≠ none} := by
    refine S.sub ?_ (S.add p.small (T.allowed _ small))
    intro n h
    rcases T.split n with a|⟨i,rfl⟩
    · exact Or.inl fun e => h ((back _ a).trans e)
    refine Or.inr ⟨i,?_,rfl⟩
    intro u
    exact h ((T.assign_node _ _ _).trans (by rw [u]; rfl))
  refine ⟨⟨T.assign p f,ok⟩,back,fun i => ?_⟩
  change (Equiv.optionCongr (T.value i)) (T.assign p f (T.node i)) = _
  rw [T.assign_node,Equiv.apply_symm_apply]

theorem set_one (hi : κ.IsInaccessible) (p : Word S) (i : I) (v : Term κ) :
    ∃ q : Word S, (∀ n ∈ T.back, q.get n = p.get n) ∧ T.get q i = v ∧
      ∀ j, j ≠ i → T.get q j = T.get p j := by
  let f (j) := if j = i then v else T.get p j
  have sub : {j | f j ≠ none} ⊆ {i} ∪ {j | T.get p j ≠ none} := by
    intro j a
    by_cases l : j = i
    · exact Or.inl l
    exact Or.inr fun h => a ((ite_eq_right l).trans h)
  obtain ⟨q,b,e⟩ := T.assemble p f ((mk_le_mk_of_subset sub).trans_lt
    (Ranks.small_union hi (singleton hi i) (T.small p)))
  exact ⟨q,b,(e i).trans (ite_eq_left rfl),fun j h => (e j).trans (ite_eq_right h)⟩

theorem front_eq (p : Word S) (i : I) :
    T.get (p.trim T.front) i = T.get p i :=
  T.equal.mpr (Word.get_trim (mem_range_self i) _)

end Layout

/-- All the statements about purity and mixing only use the test at
a fixed earlier word and the possibility of checking its background. -/
structure Reading (T : Layout S I κ) (F : Rules S) where
  test : I → Word S → Test κ
  run : ∀ i v (p q : Word S),
    (F.cell (T.node i) v).le (p.get (T.node i)) (q.get (T.node i)) ↔
      (test i v).Le (T.get p i) (T.get q i)
  code : I → Word S → Idx κ
  monotone : ∀ i v p, F.On (T.through i) v p → ∀ z, (test i p).holds z → (test i v).holds z
  active : ∀ i v p, (test i v).holds (code i p) ↔ F.On (T.through i) v p

namespace Reading
section
variable (R : Reading T F) {v w : Word S}

abbrev Before (T : Layout S I κ) (F : Rules S) (i : I) := F.prior (T.node i)

theorem rule : F.check (T.node i) p q ↔
    ∀ v, Before T F i v p → (R.test i v).Le (T.get p i) (T.get q i) := by
  rw [F.check_iff]
  exact forall_congr' fun v => forall_congr' fun _ => R.run i v p q

theorem holds (a : Before T F i v p) : (R.test i v).holds (R.code i p) :=
  (R.active _ _ _).mpr (fun _ h => a _ h.2)

theorem hit (a : Before T F i v p) (h : (R.test i p).Hit (T.get q i) y) : (R.test i v).Hit (T.get q i) y := by
  obtain ⟨s,m,l⟩ := h
  refine ⟨s,m,?_⟩
  exact fun z hz => R.monotone _ _ _ ((R.active _ _ _).mp (R.holds a)) z (l z hz)

theorem prior_iff : Before T F i v p ↔ F.On (T.through i) v p ∧
    ∀ j < i, F.check (T.node j) v p := by
  constructor
  · exact fun h => ⟨fun _ m => h _ m.2,fun j l => h _ ((T.earlier _ _).mpr l)⟩
  rintro ⟨a,b⟩ n e
  rcases T.split n with h|⟨j,rfl⟩
  · exact a ⟨h,e⟩
  exact b j ((T.earlier _ _).mp e)
end

section
variable {R : Reading T F} {v w : Word S} {a c : Force F} {hi : κ.IsInaccessible}

abbrev Part (F : Rules S) (A : Set N) := {p : Force F // p.val.supp ⊆ A}

def take (A : Set N) (p : Force F) : Part F A :=
  ⟨Force.cut A p,Force.fixed.mp (Force.narrow Subset.rfl _)⟩

theorem part_le {A : Set N} {p q : Part F A} (h : F.On A p.val.val q.val.val) : p ≤ q :=
  Force.of_on h q.property

theorem trivial {A : Set N} (p : Part F A) (e : n ∉ A) : p.val.val.get n = none :=
  not_not.mp fun h => e (p.property h)

abbrev Pure (T : Layout S I κ) (F : Rules S) := Part F T.front
abbrev Base (T : Layout S I κ) (F : Rules S) := Part F T.back

def merge (m : Pure T F) (b : Base T F) := Force.put T.back m.val b.val

section
variable {m t : Pure T F} {b d : Base T F}

theorem bg (m : Pure T F) (b : Base T F) (h : n ∈ T.back) :
    (merge m b).val.get n = b.val.val.get n := Word.get_patch h _ _

theorem top (m : Pure T F) (b : Base T F) (i) :
    T.get (merge m b).val i = T.get m.val.val i :=
  T.equal.mpr (Word.get_other (T.top_out _) _ _)

theorem merge_pure (m : Pure T F) (b : Base T F) : merge m b ≤ m.val := by
  refine Force.of_on (A := T.front) ?_ m.property
  rintro _ ⟨i,rfl⟩
  exact F.eq (T.equal.mp (top m b i))

theorem merge_base (m : Pure T F) (b : Base T F) : merge m b ≤ b.val :=
  Force.of_on (fun _ h => F.eq (bg m b h)) b.property

theorem merge_mono (h : m ≤ t) (l : b ≤ d) : merge m b ≤ merge t d := by
  intro n
  rcases T.split n with s|⟨i,rfl⟩
  · exact ((merge_base m b).trans (show b.val ≤ d.val from l) n).right (bg _ _ s).symm
  exact ((merge_pure m b).trans (show m.val ≤ t.val from h) _).right
    (T.equal.mp (top t d i)).symm

theorem merge_take (T : Layout S I κ) (k : Force F) :
    merge (take T.front k) (take T.back k) = k := by
  apply Force.ext
  refine T.ext (fun n a => (bg _ _ a).trans (Word.get_trim a _)) ?_
  exact fun i => (top _ _ i).trans (T.front_eq _ _)

theorem pure_word (T : Layout S I κ) (F : Rules S) (f : I → Term κ)
    (small : #{i | f i ≠ none} < κ) :
    ∃ m : Pure T F, ∀ i, T.get m.val.val i = f i := by
  obtain ⟨q,b,h⟩ := T.assemble (Word.zero S) f small
  exact ⟨⟨⟨q⟩,fun _ e => not_not.mp fun a => e (b _ a)⟩,h⟩
end

section
variable {m t : Pure T F} {b : Base T F}

/-- Insert all new guards and condition the new positive entries at i
on the background of k through i. -/
def Mix (R : Reading T F) (hi : κ.IsInaccessible) (k : Force F) (t m : Pure T F) :=
  ∀ i, T.get m.val.val i = mix hi (T.get k.val i) (T.get t.val.val i) (R.code i k.val)

theorem exists_mix (R : Reading T F) (hi : κ.IsInaccessible) (k : Force F) (t : Pure T F) :
    ∃ m, R.Mix hi k t m := by
  apply pure_word
  refine (mk_le_mk_of_subset ?_).trans_lt
    (Ranks.small_union hi (T.small k.val) (T.small t.val.val))
  intro i h
  by_contra n
  have a := not_not.mp (fun l => n (Or.inl l))
  have e := not_not.mp (fun l => n (Or.inr l))
  exact h (by rw [a,e]; exact mix_empty)

namespace Mix
variable (h : R.Mix hi k t m) (le : k ≤ merge t b)
include h le

theorem when_active (p : Before T F i v k.val) :
    (R.test i v).Le (T.get m.val.val i) (T.get k.val i) := by
  rw [h i]
  apply mix_left (R.holds p)
  rw [← top t b i]
  exact R.rule.mp (le _) v p

variable [WellFoundedLT I]

/-- An earlier word extending the localized row and the new background
through i extends k on the entire memory of i. -/
theorem under (a : Before T F i v m.val.val) (bg : F.On (T.through i) v k.val) :
    Before T F i v k.val := by
  have earlier : ∀ j < i, F.check (T.node j) v k.val := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro l
      have u : Before T F j v k.val := prior_iff.mpr
        ⟨bg.mono (T.through_mono l.le),fun d e => ih d e (e.trans l)⟩
      apply R.rule.mpr
      intro w p
      exact (R.test j w).cell.trans (R.rule.mp ((prior_iff.mp a).2 j l) w p)
        (h.when_active le (Rules.prior.trans p u))
  exact prior_iff.mpr ⟨bg,earlier⟩

theorem lower : m ≤ t := by
  apply part_le
  rintro _ ⟨i,rfl⟩
  apply R.rule.mpr
  intro v p
  rw [h i]
  apply mix_right
  intro a
  rw [← top t b i]
  exact R.rule.mp (le _) v (h.under le p ((R.active _ _ _).mp a))

theorem realizes : merge m (take T.back k) ≤ k := by
  intro n
  rcases T.split n with u|⟨i,rfl⟩
  · exact F.eq ((bg _ _ u).trans (Word.get_trim u _))
  apply R.rule.mpr
  intro v p
  rw [top]
  have l := Rules.prior.trans p (Force.prior (merge_pure _ _) _)
  have lg : F.On (T.through i) v k.val := by
    intro j g
    exact (p j g.2).right ((bg _ _ g.1).trans (Word.get_trim g.1 _))
  exact h.when_active le (h.under le l lg)

end Mix
end

section
variable [WellFoundedLT I] (R : Reading T F) (hi : κ.IsInaccessible)

def projection : Projection (Pure T F × Base T F) (Force F) where
  toFun p := merge p.1 p.2
  mono := fun _ _ h => merge_mono h.1 h.2
  lift p k h := by
    obtain ⟨m,a⟩ := R.exists_mix hi k p.1
    have l : k ≤ p.2.val := le_trans h (merge_base _ _)
    have b : take T.back k ≤ p.2 :=
      (Force.cut_mono T.back_closed l).trans_eq (Force.fixed.mpr p.2.property)
    exact ⟨(m,_),⟨a.lower h,b⟩,a.realizes h⟩

theorem dense : (R.projection hi).HasDenseImage :=
  fun p => ⟨(take T.front p,take T.back p),(merge_take T p).le⟩
end

section
variable {J : Type u} (R : Reading T F)

theorem union_pure (T : Layout S I κ) (reg : κ.IsRegular)
    (f : J → Pure T F) (size : #J < κ) :
    ∃ m : Pure T F, ∀ i, Joins (range (fun a => T.get (f a).val.val i))
      (T.get m.val.val i) := by
  choose g u using fun i => Row.union reg (A := range (fun a => T.get (f a).val.val i))
    (mk_range_le.trans_lt size)
  have sub : {i | g i ≠ none} ⊆ ⋃ a, {i | T.get (f a).val.val i ≠ none} := by
    intro i h
    obtain ⟨_,⟨a,rfl⟩,v⟩ := (u i).active.mp h
    exact mem_iUnion.mpr ⟨a,v⟩
  obtain ⟨m,h⟩ := pure_word T F g ((mk_le_mk_of_subset sub).trans_lt
    (Ranks.small_many reg size (fun a => T.small (f a).val.val)))
  exact ⟨m,fun i => (h i).symm ▸ u i⟩

variable [WellFoundedLT I]
include R

theorem pure_bound (reg : κ.IsRegular) (f : J → Pure T F) (size : #J < κ)
    (dir : ∀ a b, ∃ c, f c ≤ f a ∧ f c ≤ f b) : ∃ m, ∀ n, m ≤ f n := by
  obtain ⟨m,h⟩ := union_pure T reg f size
  have all (i : I) (n : J) : F.check (T.node i) m.val.val (f n).val.val := by
    induction i using WellFoundedLT.induction generalizing n with
    | ind i ih =>
      apply R.rule.mpr
      intro v u
      have lower (a : J) : Before T F i v (f a).val.val := by
        apply Rules.prior.trans u
        refine prior_iff.mpr ⟨?_,fun j e => ih j e a⟩
        exact fun _ e => F.off (trivial _ e.1)
      refine (h i).below ?_ (mem_range_self n)
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      obtain ⟨c,l,r⟩ := dir a b
      exact ⟨_,mem_range_self c,R.rule.mp (l _) v (lower c),R.rule.mp (r _) v (lower c)⟩
  refine ⟨m,fun n => part_le ?_⟩
  rintro _ ⟨i,rfl⟩
  exact all i n

theorem pure_closed (reg : κ.IsRegular) : IsLtClosed κ (Pure T F) := by
  apply isLtClosed_iff.mpr
  intro J _ _ _ size f a
  exact R.pure_bound reg f size (fun n m =>
    ⟨max n m,a (le_max_left _ _),a (le_max_right _ _)⟩)

theorem preserves (hi : κ.IsInaccessible) (cc : ChainCondition κ (Base T F)) :
    PosetPreservesRegular (Force F) κ :=
  ((FactorsUpToProjection.of_prod hi.isRegular (R.pure_closed hi.isRegular) cc).down
    (R.projection hi) (R.dense hi)).preservesRegular
end

theorem tag_size (inf : ℵ₀ ≤ κ) : #(Tag κ) = κ := by
  have : Infinite (Idx κ) := infinite_iff.mpr (inf.trans_eq (mk_ord_toType _).symm)
  rw [Tag,mk_prod,lift_id,lift_id,mk_finset_of_infinite,mk_ord_toType,mul_eq_self inf]

abbrev Record (κ : Cardinal.{u}) := {s : Set (Tag κ) // #s < κ}

def record (T : Layout S I κ) (reg : κ.IsRegular) (k : Force F) (D : Set I) (i : D) :
    Record κ := ⟨pos (T.get k.val i),few_pos reg _⟩

omit [LinearOrder I] in
theorem few_records (hi : κ.IsInaccessible) {D : Set I} (small : #D < κ) :
    #(D → Record κ) ≤ κ := by
  have few := small_subsets hi (tag_size hi.aleph0_lt.le).le
  let f (g : D → Record κ) := {t : D × Record κ | g t.1 = t.2}
  have size : #(D × Record κ) ≤ κ := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' small.le few).trans_eq (mul_eq_self hi.aleph0_lt.le)
  have sm (g : D → Record κ) : #(f g) < κ :=
    (mk_le_mk_of_subset (show f g ⊆ range (fun i => (i,g i)) from
      fun t e => ⟨t.1,Prod.ext rfl e⟩)).trans_lt (mk_range_le.trans_lt small)
  let h (g) : {s : Set (D × Record κ) // #s < κ} := ⟨_,sm g⟩
  refine (mk_le_of_injective (f := h) ?_).trans (small_subsets hi size)
  intro g g' e
  have eq : f g = f g' := congrArg Subtype.val e
  funext i
  exact show (i,g' i) ∈ f g from eq.symm ▸ (show (i,g' i) ∈ f g' from rfl)

variable (R : Reading T F)
include R

theorem joint (hi : κ.IsInaccessible)
    (match_pos : ∀ i, T.get k.val i = none ∨ T.get l.val i = none ∨
      pos (T.get k.val i) = pos (T.get l.val i))
    (base : Meet (take T.back k) (take T.back l)) : Meet k l := by
  obtain ⟨w,a,b⟩ := base
  let f (i) := combine hi (T.get k.val i) (T.get l.val i)
  have sub : {i | f i ≠ none} ⊆ {i | T.get k.val i ≠ none} ∪ {i | T.get l.val i ≠ none} := by
    intro i e
    by_contra u
    exact e (ite_eq_left ⟨not_not.mp fun x => u (Or.inl x),not_not.mp fun x => u (Or.inr x)⟩)
  obtain ⟨p,bg,top⟩ := T.assemble w.val.val f ((mk_le_mk_of_subset sub).trans_lt
    (Ranks.small_union hi (T.small k.val) (T.small l.val)))
  have eq : Force.cut T.back (⟨p⟩ : Force F) = w.val :=
    (Force.ext (Word.ext (by
      funext n
      change (p.trim T.back).get n = (w.val.val.trim T.back).get n
      by_cases h : n ∈ T.back <;> simp [h,bg]))).trans (Force.fixed.mpr w.property)
  have h : (⟨p⟩ : Force F) ≤ w.val := (Force.le_cut _ _).trans_eq eq
  have ok (i v) := combine_same hi (match_pos i) (R.test i v)
  refine ⟨⟨p⟩,?_,?_⟩
  · intro n
    rcases T.split n with m|⟨i,rfl⟩
    · exact (h.trans a n).right (Word.get_trim m _)
    apply R.rule.mpr
    intro v _
    rw [top]
    exact (ok i v).1
  intro n
  rcases T.split n with m|⟨i,rfl⟩
  · exact (h.trans b n).right (Word.get_trim m _)
  apply R.rule.mpr
  intro v _
  rw [top]
  exact (ok i v).2

theorem chain (hi : κ.IsInaccessible) (cc : ChainCondition κ (Base T F)) :
    ChainCondition (succ κ) (Force F) := by
  intro J f apart
  by_contra! large
  have card := mk_ord_toType (succ κ)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (card.le.trans large)
  let s (j) := {i | T.get (f (e j)).val i ≠ none}
  obtain ⟨d,D,small,_,inter⟩ := Network.delta (isRegular_succ hi.aleph0_lt.le)
    hi.isRegular (lt_succ _) s (fun _ => T.small _) card (fun _ h => few_top hi h)
  let key (j) := record T hi.isRegular (f (e (d j))) D
  obtain ⟨a,big⟩ := large_fibre hi.aleph0_lt.le ((lt_succ κ).trans_eq card.symm)
    key ((mk_set_le _).trans (few_records hi small))
  apply big.not_ge
  apply le_of_lt
  apply cc _ (fun j : {j | key j = a} => take T.back (f (e (d j))))
  rintro j n ne met
  have diff : j.val ≠ n.val := fun m => ne (Subtype.ext m)
  apply apart _ _ (e.injective.ne (d.injective.ne diff))
  refine R.joint hi ?_ met
  intro i
  by_cases jn : i ∈ s (d j)
  · by_cases nn : i ∈ s (d n)
    · have h := (inter j n diff).subset (show i ∈ s (d j) ∩ s (d n) from ⟨jn,nn⟩)
      exact Or.inr (Or.inr (congrArg Subtype.val
        (congrFun (j.property.trans n.property.symm) ⟨i,h⟩)))
    exact Or.inr (Or.inl (not_not.mp nn))
  exact Or.inl (not_not.mp jn)
end

variable {v w : Word S} {a c : Force F}
variable {L : Type u} (B : Levels S T.back L κ) (hi : κ.IsInaccessible)
include hi B

theorem base_cc (F : Rules S) : ChainCondition κ (Base T F) := by
  intro J f apart
  by_contra! large
  have card := mk_ord_toType κ
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (card.le.trans large)
  obtain ⟨i,j,ne,h⟩ := B.pair hi card (fun n => (f (e n)).val.val)
    (fun _ => (f _).property)
  obtain ⟨w,a,b⟩ := Force.joint (x := (f (e i)).val) (y := (f (e j)).val) h
  exact apart _ _ (e.injective.ne ne) ⟨take T.back w,
    (Force.cut_mono T.back_closed a).trans_eq (Force.fixed.mpr (f _).property),
    (Force.cut_mono T.back_closed b).trans_eq (Force.fixed.mpr (f _).property)⟩

variable [WellFoundedLT I] (R : Reading T F)
include R

theorem properties : IsLtClosed (ℵ_ (1 : Ordinal.{u})) (Force F) ∧
    ChainCondition (succ κ) (Force F) ∧ PosetPreservesRegular (Force F) κ :=
  ⟨Force.closed _,R.chain hi (base_cc B hi F),R.preserves hi (base_cc B hi F)⟩

end Reading

end BAOmega2.Row
