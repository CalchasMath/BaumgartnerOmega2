module

public import BAOmega2.Agreement
public import BAOmega2.Counting

@[expose] public section

/-! # Partial injections with countable sets of positive and negative requirements -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Diagonal
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]

/-- A code y names an edge in exactly one input cell. The preparation
decides when this edge is available at column i. The ordinal stage of a
preparatory condition is used only for registration of earlier names. -/
structure Supply (κ : Cardinal.{u}) (I K : Type u) [Preorder K] where
  cell : Idx κ → Idx κ
  stage : K → I
  permits : K → I → Idx κ → Prop
  mono : ∀ {p q}, q ≤ p → ∀ {i y}, permits p i y → permits q i y
  many : ∀ k i x b, ∃ l ≤ k, ∃ y, b ≤ y ∧ cell y = x ∧ permits l i y

/-- An edge is a positive entry. A guard (i,b,g) controls only new
edges below b. Its label g refers to a table of earlier conditions. -/
structure State (D : Supply κ I K) (G : Type u) where
  base : K
  edges : Set (I × Idx κ)
  guards : Set (I × Idx κ × G)
  es : edges.Countable
  gs : guards.Countable
  allowed : ∀ e ∈ edges, D.permits base e.1 e.2

section
variable {D : Supply κ I K}

def Early (i : I) (p : State D G) :=
  D.stage p.base < i ∧ (∀ e ∈ p.edges, e.1 < i) ∧ ∀ a ∈ p.guards, a.1 < i

def unit (D : Supply κ I K) (G : Type u) (k : K) : State D G :=
  ⟨k,∅,∅,countable_empty,countable_empty,by simp⟩

abbrev Table (D : Supply κ I K) (G : Type u) :=
  {a : Idx κ → Set (State D G) // ∀ y, #(a y) ≤ κ}

structure Labels (D : Supply κ I K) (G : Type u) where
  list : G → Table D G
  all : Surjective list

namespace Labels
variable (L : Labels D G)

abbrev Rel (D : Supply κ I K) (G : Type u) := State D G → State D G → Prop

def linked (R : Rel D G) (p q) := ∃ t, R t p ∧ R t q

/-- A table is used only if the entries are early and two distinct
predictions for one input are incompatible in the earlier order. -/
structure Sound (R : Rel D G) (i : I) (g : G) : Prop where
  early : ∀ y, ∀ p ∈ (L.list g).val y, Early i p
  unique : ∀ y z, D.cell y = D.cell z → y ≠ z →
    ∀ p ∈ (L.list g).val y, ∀ q ∈ (L.list g).val z, ¬linked R p q

def Miss (R : Rel D G) (p : State D G) (i : I) (b : Idx κ) (g : G) (y : Idx κ) :=
  y < b → L.Sound R i g → ∀ q ∈ (L.list g).val y, ¬linked R p q

structure Entry (R : Rel D G) (i : I) (p q : State D G) : Prop where
  edges : ∀ y, (i,y) ∈ q.edges → (i,y) ∈ p.edges
  guards : ∀ b g, (i,b,g) ∈ q.guards → (i,b,g) ∈ p.guards
  miss : ∀ y, (i,y) ∈ p.edges → (i,y) ∉ q.edges →
    ∀ b g, (i,b,g) ∈ q.guards → L.Miss R p i b g y

variable [WellFoundedLT I]

/-- This recursion uses only the earlier relation. No name for the
forcing being defined occurs in a condition. -/
def prior : I → Rel D G :=
  wellFounded_lt.fix (C := fun _ => Rel D G)
    (fun i r p q => p.base ≤ q.base ∧ ∀ j, ∀ h : j < i, L.Entry (r j h) j p q)

theorem prior_iff {i : I} {p q : State D G} : L.prior i p q ↔
    p.base ≤ q.base ∧ ∀ j < i, L.Entry (L.prior j) j p q := by
  conv => lhs; unfold prior; rw [WellFounded.fix_eq]
  rfl

def Ext (p q : State D G) := p.base ≤ q.base ∧ ∀ i, L.Entry (L.prior i) i p q

theorem entry_refl (i) (p : State D G) : L.Entry (L.prior i) i p p :=
  ⟨fun _ h => h,fun _ _ h => h,fun _ h n => (n h).elim⟩

theorem entry_trans (i : I) (tr : ∀ ⦃p q r⦄, L.prior i p q → L.prior i q r → L.prior i p r)
    {p q r : State D G} (pq : L.prior i p q)
    (a : L.Entry (L.prior i) i p q) (b : L.Entry (L.prior i) i q r) :
    L.Entry (L.prior i) i p r := by
  refine ⟨fun y h => a.edges _ (b.edges _ h),
    fun x g h => a.guards _ _ (b.guards _ _ h),?_⟩
  intro y hp hr x g hg
  by_cases hq : (i,y) ∈ q.edges
  · rintro lt sound t ht ⟨v,vp,vt⟩
    exact b.miss y hq hr x g hg lt sound t ht ⟨v,tr vp pq,vt⟩
  exact a.miss y hp hq x g (b.guards x g hg)

theorem trans (i : I) : ∀ ⦃p q r⦄, L.prior i p q → L.prior i q r → L.prior i p r := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro p q r a b
    rw [prior_iff] at a b ⊢
    exact ⟨a.1.trans b.1,fun j h => L.entry_trans j (ih j h)
      (L.prior_iff.mpr ⟨a.1,fun k l => a.2 k (l.trans h)⟩) (a.2 j h) (b.2 j h)⟩

end Labels

structure Cond (L : Labels D G) where
  val : State D G

namespace Cond
variable {L : Labels D G} [WellFoundedLT I]

instance : Preorder (Cond L) where
  le p q := L.Ext p.val q.val
  le_refl p := ⟨le_rfl,fun i => L.entry_refl i _⟩
  le_trans p q r a b := ⟨a.1.trans b.1,fun i => L.entry_trans i (L.trans i)
    (L.prior_iff.mpr ⟨a.1,fun j _ => a.2 j⟩) (a.2 i) (b.2 i)⟩

variable {p q : Cond L}

theorem earlier (h : p ≤ q) (i : I) : L.prior i p.val q.val :=
  L.prior_iff.mpr ⟨h.1,fun j _ => h.2 j⟩

theorem edges (h : p ≤ q) : q.val.edges ⊆ p.val.edges :=
  fun e => (h.2 e.1).edges e.2

theorem guards (h : p ≤ q) : q.val.guards ⊆ p.val.guards :=
  fun e => (h.2 e.1).guards e.2.1 e.2.2

/-- The old suffix is empty, so comparison in the prefix suffices. -/
theorem of_early (i : I) (e : Early i q.val) (h : L.prior i p.val q.val) : p ≤ q := by
  obtain ⟨k,l⟩ := L.prior_iff.mp h
  refine ⟨k,fun j => ?_⟩
  rcases lt_or_ge j i with lt|le
  · exact l j lt
  exact ⟨fun y a => ((e.2.1 (j,y) a).not_ge le).elim,
    fun b g a => ((e.2.2 (j,b,g) a).not_ge le).elim,
    fun _ _ _ b g a => ((e.2.2 (j,b,g) a).not_ge le).elim⟩

end Cond
end

/-- The initial segments of the preparation. Pasting a stronger
prefix is a greatest lower bound with that prefix. -/
structure Cuts (I K : Type u) [LinearOrder I] [Preorder K] where
  part : I → K → K
  mono : ∀ i, Monotone (part i)
  thin : ∀ i k, k ≤ part i k
  narrow : ∀ {i j}, i ≤ j → ∀ k, part i (part j k) = part i k
  wide : ∀ {i j}, i ≤ j → ∀ k, part j (part i k) = part i k
  patch : I → K → K → K
  law : ∀ i k l, part i l = l → l ≤ part i k →
    part i (patch i k l) = l ∧ patch i k l ≤ k ∧ patch i k l ≤ l ∧
    ∀ m, m ≤ k → m ≤ l → m ≤ patch i k l

section
variable {D : Supply κ I K} {L : Labels D G}

/-- The supply up to i can be read in the corresponding prefix.
The ordinal attached to a name is only an upper bound on its support. -/
structure Series (D : Supply κ I K) extends Cuts I K where
  stage : ∀ {k i}, D.stage k < i → part i k = k
  localizes : ∀ {k i j y}, j < i → D.permits k j y → D.permits (part i k) j y

namespace Series
variable (C : Series D) (i : I) (p : Cond L)

def take : Cond L :=
  ⟨⟨C.part i p.val.base,{e ∈ p.val.edges | e.1 < i},{g ∈ p.val.guards | g.1 < i},
    p.val.es.mono (fun _ h => h.1),p.val.gs.mono (fun _ h => h.1),
    fun e h => C.localizes h.2 (p.val.allowed e h.1)⟩⟩

def At (i : I) (q : Cond L) := C.take i q = q

variable {C i p} {j : I} {q : Cond L} {k : K}

omit [LinearOrder I] in
theorem cond_ext (a : p.val.base = q.val.base)
    (b : p.val.edges = q.val.edges) (c : p.val.guards = q.val.guards) : p = q := by
  rcases p with ⟨⟨p,s,t,_,_,_⟩⟩
  rcases q with ⟨⟨q,r,u,_,_,_⟩⟩
  cases a
  cases b
  cases c
  rfl

theorem at_iff : C.At i p ↔ C.part i p.val.base = p.val.base ∧
    (∀ e ∈ p.val.edges, e.1 < i) ∧ ∀ g ∈ p.val.guards, g.1 < i := by
  constructor
  · intro h
    change C.take i p = p at h
    refine ⟨congrArg (fun t => t.val.base) h,?_,?_⟩
    · intro e he
      exact (show e ∈ (C.take i p).val.edges by rwa [h]).2
    intro a ha
    exact (show a ∈ (C.take i p).val.guards by rwa [h]).2
  rintro ⟨a,b,c⟩
  exact cond_ext a (subset_antisymm (fun _ h => h.1) (fun e h => ⟨h,b e h⟩))
    (subset_antisymm (fun _ h => h.1) (fun g h => ⟨h,c g h⟩))

theorem early (C : Series D) (h : Early i p.val) : C.At i p :=
  at_iff.mpr ⟨C.stage h.1,h.2⟩

theorem at_take (C : Series D) (i : I) (p : Cond L) : C.At i (C.take i p) :=
  at_iff.mpr ⟨C.narrow le_rfl _,fun _ h => h.2,fun _ h => h.2⟩

theorem take_take (C : Series D) (h : i ≤ j) (p : Cond L) :
    C.take i (C.take j p) = C.take i p := by
  refine cond_ext (C.narrow h _) ?_ ?_
  · exact subset_antisymm (fun _ a => ⟨a.1.1,a.2⟩)
      (fun _ a => ⟨⟨a.1,a.2.trans_le h⟩,a.2⟩)
  exact subset_antisymm (fun _ a => ⟨a.1.1,a.2⟩) (fun _ a => ⟨⟨a.1,a.2.trans_le h⟩,a.2⟩)

variable [WellFoundedLT I]

theorem le_take (C : Series D) (i : I) (p : Cond L) : p ≤ C.take i p := by
  refine ⟨C.thin _ _,fun j => ⟨fun _ a => a.1,fun _ _ a => a.1,?_⟩⟩
  exact fun _ a n _ _ h => (n ⟨a,h.2⟩).elim

theorem At.full (h : C.At i q) (prior : L.prior i p.val q.val) : p ≤ q := by
  obtain ⟨_,a,b⟩ := at_iff.mp h
  obtain ⟨le,e⟩ := L.prior_iff.mp prior
  refine ⟨le,fun j => ?_⟩
  rcases lt_or_ge j i with lt|ge
  · exact e j lt
  exact ⟨fun y hy => ((a (j,y) hy).not_ge ge).elim,
    fun x g hg => ((b (j,x,g) hg).not_ge ge).elim,
    fun _ _ _ x g hg => ((b (j,x,g) hg).not_ge ge).elim⟩

end Series
end

section
variable {D : Supply κ I K} {L : Labels D G} [WellFoundedLT I]

section
variable {i j : I} {k : K} {p q r : Cond L}

namespace Cond
def strengthen (p : Cond L) (k : K) (h : k ≤ p.val.base) : Cond L :=
  ⟨⟨k,_,_,p.val.es,p.val.gs,fun e he => D.mono h (p.val.allowed e he)⟩⟩

theorem stronger (h : k ≤ p.val.base) : p.strengthen k h ≤ p :=
  ⟨h,fun _ => ⟨fun _ a => a,fun _ _ a => a,fun _ a b => (b a).elim⟩⟩

end Cond

namespace Series
variable {C : Series D}

theorem prior_of_take (a : q ≤ C.take i p) (b : q.val.base ≤ p.val.base) :
    L.prior i q.val p.val := by
  refine L.prior_iff.mpr ⟨b,fun j l => ⟨?_,?_,?_⟩⟩
  · exact fun y h => (a.2 j).edges y ⟨h,l⟩
  · exact fun x g h => (a.2 j).guards x g ⟨h,l⟩
  exact fun y hy n x g h => (a.2 j).miss y hy (fun m => n m.1) x g ⟨h,l⟩

/-- A common extension in the earlier order can be used under the
old preparatory coordinate, by restoring only the latter's tail. -/
theorem restore (a : C.At i r) (b : r ≤ C.take i p) (d : r ≤ q) :
    Labels.linked (L.prior i) p.val q.val := by
  have eq := (at_iff.mp a).1
  obtain ⟨_,le,h,_⟩ := C.law i p.val.base r.val.base eq b.1
  exact ⟨(r.strengthen _ h).val,prior_of_take ((Cond.stronger h).trans b) le,
    Cond.earlier ((Cond.stronger h).trans d) i⟩

theorem restrict_prior (C : Series D) (i : I) :
    ∀ {p q : Cond L}, L.prior i p.val q.val → C.take i p ≤ C.take i q := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro p q a
    obtain ⟨base,e⟩ := L.prior_iff.mp a
    refine (C.at_take i q).full (L.prior_iff.mpr ⟨C.mono i base,fun j l => ?_⟩)
    refine ⟨fun y h => ⟨(e j l).edges y h.1,l⟩,fun x g h => ⟨(e j l).guards x g h.1,l⟩,?_⟩
    rintro y hy n x g hg lt sound t ht ⟨w,u,v⟩
    have first := ih j l (p := ⟨w⟩) (q := C.take i p) u
    rw [C.take_take l.le] at first
    have last := ih j l (p := ⟨w⟩) (q := ⟨t⟩) v
    rw [show C.take j (⟨t⟩ : Cond L) = _ from C.early (sound.early _ _ ht)] at last
    exact (e j l).miss y hy.1 (fun m => n ⟨m,l⟩) x g hg.1 lt sound t ht
      (restore (C.at_take _ _) first last)

theorem monotone (C : Series D) (i : I) : Monotone (C.take i (L := L)) :=
  fun _ _ h => C.restrict_prior i (Cond.earlier h i)

theorem At.below (a : C.At i q) (h : p ≤ q) : C.take i p ≤ q :=
  (C.monotone i h).trans (le_of_eq a)

theorem linked_iff (C : Series D) (a : C.At i q) :
    Labels.linked (L.prior i) p.val q.val ↔ ∃ r ≤ C.take i p, r ≤ q := by
  constructor
  · rintro ⟨v,k,l⟩
    exact ⟨_,C.restrict_prior i (p := ⟨v⟩) k,a.below (p := ⟨v⟩) (a.full l)⟩
  rintro ⟨v,h,k⟩
  exact restore (C.at_take i v) ((C.at_take i p).below h) (a.below k)

end Series

namespace Cond
def merge (p q : Cond L) (k : K) (hp : k ≤ p.val.base) (hq : k ≤ q.val.base) : Cond L :=
  ⟨⟨k,_,_,p.val.es.union q.val.es,p.val.gs.union q.val.gs,fun e h =>
    h.elim (fun m => D.mono hp (p.val.allowed e m)) (fun m => D.mono hq (q.val.allowed e m))⟩⟩

omit [LinearOrder I] [WellFoundedLT I] in
theorem merge_comm (hp : k ≤ p.val.base) (hq : k ≤ q.val.base) :
    merge p q k hp hq = merge q p k hq hp :=
  Series.cond_ext rfl (union_comm _ _) (union_comm _ _)

theorem le_merge {hp : k ≤ p.val.base} {hq : k ≤ q.val.base}
    (a : r ≤ p) (b : r ≤ q) (c : r.val.base ≤ k) : r ≤ merge p q k hp hq := by
  refine ⟨c,fun i => ⟨fun y h => h.elim ((a.2 i).edges y) ((b.2 i).edges y),
    fun x g h => h.elim ((a.2 i).guards x g) ((b.2 i).guards x g),?_⟩⟩
  intro y hy n x g hg
  exact hg.elim ((a.2 i).miss y hy (fun h => n (Or.inl h)) x g)
    ((b.2 i).miss y hy (fun h => n (Or.inr h)) x g)

theorem merge_left {hp : k ≤ p.val.base} {hq : k ≤ q.val.base}
    (avoid : ∀ i y, (i,y) ∈ q.val.edges → (i,y) ∉ p.val.edges → ∀ x g,
      (i,x,g) ∈ p.val.guards → L.Miss (L.prior i) (merge p q k hp hq).val i x g y) :
    merge p q k hp hq ≤ p := by
  refine ⟨hp,fun i => ⟨fun _ h => Or.inl h,fun _ _ h => Or.inl h,?_⟩⟩
  exact fun y hy n => avoid i y (hy.resolve_left n) n

end Cond

namespace Series
variable {C : Series D}

theorem paste {hp : k ≤ p.val.base} {hq : k ≤ q.val.base}
    (u : C.At i q) (le : q ≤ C.take i p) :
    Cond.merge p q k hp hq ≤ q ∧ Cond.merge p q k hp hq ≤ p := by
  have b : Cond.merge p q k hp hq ≤ q := by
    rw [Cond.merge_comm hp hq]
    apply Cond.merge_left
    intro j y hy n x g hg
    exact (n ((le.2 j).edges y ⟨hy,(at_iff.mp u).2.2 _ hg⟩)).elim
  refine ⟨b,Cond.merge_left ?_⟩
  rintro j y hy n x g hg lt sound t ht ⟨w,h,v⟩
  have ji := (at_iff.mp u).2.1 _ hy
  exact (le.2 j).miss y hy (fun m => n m.1) x g ⟨hg,ji⟩ lt sound t ht
    ⟨w,L.trans j h (Cond.earlier b j),v⟩

/-- A replacement after a stronger earlier condition has been chosen.
No look-ahead or change to later names is needed. -/
theorem splice (u : C.At i q) (le : q ≤ C.take i p) :
    ∃ r ≤ p, r ≤ q ∧ C.take i r = q ∧ r.val.edges = p.val.edges ∪ q.val.edges ∧
      r.val.guards = p.val.guards ∪ q.val.guards ∧
      (∀ k, k ≤ p.val.base → k ≤ q.val.base → k ≤ r.val.base) ∧
      ∀ s ≤ p, s ≤ q → s ≤ r := by
  obtain ⟨eq,h,k,g⟩ := C.law i p.val.base q.val.base (at_iff.mp u).1 le.1
  obtain ⟨l,a⟩ := paste (hp := h) (hq := k) u le
  refine ⟨_,a,l,cond_ext eq ?_ ?_,rfl,rfl,g,fun s m n => Cond.le_merge m n (g _ m.1 n.1)⟩
  · exact subset_antisymm (fun e hx => hx.1.elim (fun t => (le.2 e.1).edges _ ⟨t,hx.2⟩) id)
      (fun e he => ⟨Or.inr he,(at_iff.mp u).2.1 _ he⟩)
  exact subset_antisymm (fun e hx => hx.1.elim (fun t => (le.2 e.1).guards _ _ ⟨t,hx.2⟩) id)
    (fun e he => ⟨Or.inr he,(at_iff.mp u).2.2 _ he⟩)

end Series
end

namespace Cond
variable (p : Cond L) (i : I)

theorem register (b : Idx κ) (g : G) :
    ∃ q ≤ p, (i,b,g) ∈ q.val.guards ∧ q.val.edges = p.val.edges := by
  let q : Cond L := ⟨⟨_,_,_,p.val.es,p.val.gs.insert (i,b,g),p.val.allowed⟩⟩
  exact ⟨q,⟨le_rfl,fun j => ⟨fun _ h => h,fun _ _ h => Or.inr h,
    fun _ h n => (n h).elim⟩⟩,Or.inl rfl,rfl⟩

theorem add (reg : κ.IsRegular) (unc : ℵ₀ < κ) (x : Idx κ) :
    ∃ q ≤ p, ∃ y, D.cell y = x ∧ (i,y) ∈ q.val.edges := by
  obtain ⟨b,hb⟩ := exists_strict_bound reg
    ((mk_le_aleph0_iff.mpr p.val.gs.to_subtype).trans_lt unc)
    (fun a : p.val.guards => a.val.2.1)
  obtain ⟨k,l,y,ge,eq,h⟩ := D.many p.val.base i x b
  have ok : ∀ e ∈ insert (i,y) p.val.edges, D.permits k e.1 e.2 := by
    rintro e (rfl|he)
    · exact h
    exact D.mono l (p.val.allowed e he)
  let q : Cond L := ⟨⟨k,_,_,p.val.es.insert (i,y),p.val.gs,ok⟩⟩
  refine ⟨q,⟨l,fun j => ⟨fun _ a => Or.inr a,fun _ _ a => a,?_⟩⟩,y,eq,Or.inl rfl⟩
  intro z hz hn a g hg lt
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hz.resolve_right hn)
  exact (lt.not_ge ((hb ⟨_,hg⟩).le.trans ge)).elim

variable {p i}

theorem missed {q : Cond L} {g : G} {x y : Idx κ}
    (sound : L.Sound (L.prior i) i g) (hg : (i,x,g) ∈ p.val.guards)
    (lt : y < x) (old : q.val ∈ (L.list g).val y)
    {r : Cond L} (l : r ≤ p) (u : r ≤ q) (he : (i,y) ∈ r.val.edges) :
    (i,y) ∈ p.val.edges := by
  by_contra hn
  exact (l.2 i).miss y he hn x g hg lt sound q.val old
    ⟨r.val,earlier le_rfl i,earlier u i⟩

end Cond

abbrev Alg (L : Labels D G) := RegularCompletion (Cond L)

abbrev valB (p : Cond L) : Alg L := regularCompletionMap p

def retains (L : Labels D G) (i : I) (y : Idx κ) (p : Cond L) := (i,y) ∈ p.val.edges

theorem retains_mono {i y} {p q : Cond L} (h : q ≤ p) (a : retains L i y p) :
    retains L i y q := Cond.edges h a

def kept (L : Labels D G) (i : I) (y : Idx κ) : Alg L := event regularCompletionMap (retains L i y)

def column (L : Labels D G) (reg : κ.IsRegular) (unc : ℵ₀ < κ) (i : I) : Agreement.Column (Alg L) κ where
  cell := D.cell
  kept := kept L i
  dense x := by
    apply top_unique
    apply regularCompletionMap.le_of_forall_le_imp_le
    intro p _
    apply regularCompletionMap.le_of_forall_le_exists_le
    intro q _
    obtain ⟨r,k,y,eq,hr⟩ := q.add i reg unc x
    exact ⟨r,k,le_iSup₂_of_le y eq (event_of _ (A := retains L i y) hr)⟩

section
open Agreement

/-- Read a guard as the join of its earlier conditions at each edge.
The coordinate x of the prediction matrix is determined by y. -/
def eval (L : Labels D G) (g : G) (y : Idx κ) : Alg L :=
  ⨆ q ∈ (L.list g).val y, valB (L := L) ⟨q⟩

structure Records (L : Labels D G) (i : I) (g : G) (f : Matrix (Alg L) κ) : Prop where
  sound : L.Sound (L.prior i) i g
  reads : ∀ y, f (D.cell y) y = eval L g y

section
variable {i : I} {g : G} {f : Matrix (Alg L) κ}

theorem Records.forces (h : Records L i g f) {p : Cond L} {b y : Idx κ}
    (guard : (i,b,g) ∈ p.val.guards) (lt : y < b)
    (pos : valB p ⊓ (kept L i y ⊓ f (D.cell y) y) ≠ ⊥) : (i,y) ∈ p.val.edges := by
  let m := regularCompletionMap (P := Cond L)
  obtain ⟨q,l,k⟩ := m.exists_le_apply_le_of_inf_ne_bot pos
  obtain ⟨r,u,rh⟩ := (event_iff m (retains L i y) retains_mono q).mp
    (k.trans inf_le_left) q le_rfl
  have w := (m.monotone' u).trans ((k.trans inf_le_right).trans (h.reads y).le)
  obtain ⟨s,v,t,e⟩ := exists_le_component m
    (fun a => ⨆ _ : a ∈ (L.list g).val y, m ⟨a⟩) w
  obtain ⟨a,ha,ht,z⟩ := exists_le_component m
    (fun _ : t ∈ (L.list g).val y => m ⟨t⟩) e
  obtain ⟨d,ld,dd⟩ := m.inf_ne_bot_iff.mp (m.inf_ne_bot_of_le z)
  have dr := (ld.trans ha).trans v
  exact Cond.missed h.sound guard lt (q := ⟨t⟩) ht
    (dr.trans (u.trans l)) dd (Cond.edges dr rh)

theorem Records.prevent (h : Records L i g f) (reg : κ.IsRegular) (unc : ℵ₀ < κ) :
    OnInitial ((column L reg unc i).test f) := by
  intro b v n
  obtain ⟨p,u⟩ := regularCompletionMap.exists_le n
  obtain ⟨q,l,w,_⟩ := p.register i b g
  refine ⟨valB q,(regularCompletionMap.monotone' l).trans u,regularCompletionMap.ne_bot q,?_⟩
  apply (q.val.es.image Prod.snd).mono
  rintro y ⟨a,lt⟩
  exact ⟨(i,y),h.forces w lt a,rfl⟩
end

theorem code_value (cc : Width (Alg L) κ) (b : Alg L) :
    ∃ A : Set (State D G), #A ≤ κ ∧ b = ⨆ a ∈ A, valB (L := L) ⟨a⟩ := by
  let S := {p : Cond L // valB p ≤ b}
  obtain ⟨s,small,le⟩ := cc.reduce (fun p : S => valB p.val)
  let r (p : S) := p.val.val
  refine ⟨r '' s,mk_image_le.trans small,le_antisymm ?_ ?_⟩
  · have high : b ≤ ⨆ p : S, valB p.val :=
      regularCompletionMap.le_of_forall_le_imp_le
        (fun p h => le_iSup (fun x : S => valB x.val) ⟨p,h⟩)
    exact high.trans (le.trans (iSup_le fun p => iSup_le fun hp =>
      le_iSup₂_of_le (r p) (mem_image_of_mem _ hp) le_rfl))
  refine iSup_le fun a => iSup_le ?_
  rintro ⟨p,_,rfl⟩
  exact p.property

variable (large : κ < cof I) (inf : ℵ₀ ≤ κ)

include large inf in
omit [WellFoundedLT I] in
theorem early (s : Set (State D G)) (size : #s ≤ κ) :
    ∃ i, ∀ p ∈ s, Early i p := by
  let stages (p : State D G) := insert (D.stage p.base)
    (Prod.fst '' p.edges ∪ Prod.fst '' p.guards)
  have ct (p) : (stages p).Countable :=
    ((p.es.image _).union (p.gs.image _)).insert _
  obtain ⟨i,h⟩ := below_cof ((smallUnion inf size stages fun p _ =>
    (mk_le_aleph0_iff.mpr (ct p).to_subtype).trans inf).trans_lt large)
  refine ⟨i,fun p hp => ?_⟩
  have k := fun y (hy : y ∈ stages p) => h y (mem_iUnion₂.mpr ⟨p,hp,hy⟩)
  exact ⟨k _ (Or.inl rfl),fun e he => k _ (Or.inr (Or.inl (mem_image_of_mem _ he))),
    fun g hg => k _ (Or.inr (Or.inr (mem_image_of_mem _ hg)))⟩

theorem record {i : I} {f : Matrix (Alg L) κ} (one : IsSingleValued f)
    (s : Idx κ → Set (State D G)) (size : ∀ y, #(s y) ≤ κ)
    (read : ∀ y, f (D.cell y) y = ⨆ a ∈ s y, valB (L := L) ⟨a⟩)
    (low : ∀ y, ∀ a ∈ s y, Early i a) : ∃ g, Records L i g f := by
  obtain ⟨g,hg⟩ := L.all ⟨s,size⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · rw [hg]
    exact low
  · rw [hg]
    rintro y z eq ne p hp q hq ⟨t,a,b⟩
    have up {v w : State D G} {x} (mem : v ∈ s x) (l : L.prior i w v) :
        valB (L := L) ⟨w⟩ ≤ f (D.cell x) x := by
      rw [read x]
      exact le_iSup₂_of_le v mem (regularCompletionMap.monotone'
        (Cond.of_early i (low _ _ mem) l))
    have k := up hp a
    rw [eq] at k
    exact Boolean.meet_pos (regularCompletionMap.ne_bot _) k (up hq b) (one _ y z ne)
  intro y
  rw [eval,hg]
  exact read y

include large inf in
theorem localize (cc : ChainCondition (succ κ) (Cond L))
    (f : Idx κ → Matrix (Alg L) κ) (sv : ∀ j, IsSingleValued (f j)) :
    ∃ i, ∀ j, ∃ g, Records L i g (f j) := by
  have width := width_of_cc regularCompletionMap cc
  choose s size read using fun j y => code_value width (f j (D.cell y) y)
  have small : #(⋃ j, ⋃ y, s j y) ≤ κ := union_small inf (mk_ord_toType _).le _ (fun j =>
    union_small inf (mk_ord_toType _).le _ (size j))
  obtain ⟨i,h⟩ := early large inf _ small
  exact ⟨i,fun j => record (sv j) (s j) (size j) (read j)
    (fun y a ha => h a (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨y,ha⟩⟩))⟩

include large in
/-- Any preparatory order with these preservation properties and
cofinally many available edges gives the entire avoidance conclusion. -/
theorem diagonalizes (reg : κ.IsRegular) (lt : ℵ_ 1 < κ)
    (cc : ChainCondition (succ κ) (Cond L)) (pres : PreservesRegular (Alg L) κ)
    (keep : PreservesRegular (Alg L) (ℵ_ 1)) : Avoids (Alg L) κ := by
  have h := aleph0_lt_aleph_one.trans lt
  apply avoid_of_columns pres keep lt
  intro f sv
  obtain ⟨i,t⟩ := localize large h.le cc f sv
  refine ⟨column L reg h i,fun j => ?_⟩
  obtain ⟨g,record⟩ := t j
  exact record.prevent reg h
end

theorem Cond.union_chain {J : Type*} [LinearOrder J] [Countable J]
    (f : J → Cond L) (anti : Antitone f) {k : K} (hk : ∀ j, k ≤ (f j).val.base) :
    ∃ p : Cond L, (∀ j, p ≤ f j) ∧ p.val.base = k ∧
      p.val.edges = ⋃ j, (f j).val.edges ∧ p.val.guards = ⋃ j, (f j).val.guards := by
  let s := ⋃ j, (f j).val.edges
  let a := ⋃ j, (f j).val.guards
  have ok : ∀ e ∈ s, D.permits k e.1 e.2 := by
    intro e he
    obtain ⟨j,h⟩ := mem_iUnion.mp he
    exact D.mono (hk j) ((f j).val.allowed _ h)
  let p : Cond L := ⟨⟨k,s,a,countable_iUnion (fun j => (f j).val.es),
    countable_iUnion (fun j => (f j).val.gs),ok⟩⟩
  have entry (i : I) : ∀ j, L.Entry (L.prior i) i p.val (f j).val := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j
      refine ⟨fun _ h => mem_iUnion.mpr ⟨j,h⟩,fun _ _ h => mem_iUnion.mpr ⟨j,h⟩,?_⟩
      rintro y hy hn b g hg lt good t ht ⟨v,vp,vt⟩
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      have jl : j ≤ l := le_of_not_ge (fun le => hn (Cond.edges (anti le) hl))
      have step : L.prior i p.val (f l).val :=
        L.prior_iff.mpr ⟨hk l,fun m u => ih m u l⟩
      exact ((anti jl).2 i).miss y hl hn b g hg lt good t ht ⟨v,L.trans i vp step,vt⟩
  exact ⟨p,(fun j => ⟨hk j,fun i => entry i j⟩),rfl,rfl,rfl⟩

/-- Only the preparatory coordinate needs a separately chosen bound.
For both parts of a thinning condition the bound is the union. -/
theorem closed (L : Labels D G) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K) :
    IsLtClosed (ℵ_ (1 : Ordinal.{u})) (Cond L) := by
  apply isLtClosed_iff.mpr
  intro J _ _ _ size f anti
  have : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp size)
  obtain ⟨k,hk⟩ := isLtClosed_iff.mp cl J size (fun j => (f j).val.base) (fun _ _ h => (anti h).1)
  obtain ⟨p,hp,_⟩ := Cond.union_chain f anti hk
  exact ⟨p,hp⟩

theorem regular_of_closed {P B : Type u} [Preorder P] [CompleteBooleanAlgebra B]
    (reg : κ.IsRegular) (cl : IsLtClosed κ P) (m : CompletionMap P B) :
    PreservesRegular B κ := by
  have cc : ChainCondition κ PUnit.{u+1} :=
    cc_of_size (by simpa using one_lt_aleph0.trans_le reg.aleph0_le)
  have h := FactorsUpToProjection.of_prod reg cl cc
  exact (h.down (Projection.fst _ _) (fun p => ⟨(p,⟨⟩),le_rfl⟩)).isRegular m

theorem omega_one (L : Labels D G) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K) :
    PreservesRegular (Alg L) (ℵ_ 1) :=
  regular_of_closed isRegular_aleph_one (closed L cl) regularCompletionMap

namespace Cond
variable (p q : Cond L)

def cols := Prod.fst '' p.val.edges ∪ Prod.fst '' p.val.guards
def common (u : Set I) := {e ∈ p.val.edges | e.1 ∈ u}

omit [WellFoundedLT I] [LinearOrder I] in
theorem columns : p.cols.Countable := (p.val.es.image _).union (p.val.gs.image _)

omit [WellFoundedLT I] [LinearOrder I] in
theorem overlap {u : Set I} (su : p.cols ∩ q.cols ⊆ u) (eq : p.common u = q.common u)
    {i : I} {b : Idx κ} {g : G} {y : Idx κ} (hg : (i,b,g) ∈ p.val.guards)
    (h : (i,y) ∈ q.val.edges) : (i,y) ∈ p.val.edges := by
  have hi : i ∈ u := su ⟨Or.inr (mem_image_of_mem _ hg),Or.inl (mem_image_of_mem _ h)⟩
  exact (show (i,y) ∈ p.common u from eq.ge ⟨h,hi⟩).1

/-- Only the positive entries on the common columns must be equal.
The guards may be unrelated. -/
theorem join {u : Set I} (su : p.cols ∩ q.cols ⊆ u) (eq : p.common u = q.common u)
    {k : K} (l : k ≤ p.val.base) (h : k ≤ q.val.base) : ∃ r ≤ p, r ≤ q := by
  have good : ∀ e ∈ p.val.edges ∪ q.val.edges, D.permits k e.1 e.2 :=
    fun e he => he.elim (fun a => D.mono l (p.val.allowed e a))
      (fun a => D.mono h (q.val.allowed e a))
  let r : Cond L := ⟨⟨k,_,_,p.val.es.union q.val.es,p.val.gs.union q.val.gs,good⟩⟩
  refine ⟨r,⟨l,fun i => ⟨fun _ a => Or.inl a,fun _ _ a => Or.inl a,?_⟩⟩,
    ⟨h,fun i => ⟨fun _ a => Or.inr a,fun _ _ a => Or.inr a,?_⟩⟩⟩
  · intro y hy hn b g hg
    exact (hn (p.overlap q su eq hg (hy.resolve_left hn))).elim
  intro y hy hn b g hg
  exact (hn (q.overlap p ((inter_comm _ _).le.trans su) eq.symm hg (hy.resolve_right hn))).elim

end Cond

theorem large_fibre {J Y : Type u} (inf : ℵ₀ ≤ κ) (big : κ < #J) (f : J → Y)
    (size : #(range f) ≤ κ) : ∃ y, κ < #{j | f j = y} := by
  by_contra! small
  have h := smallUnion inf size (fun y => {j | f j = y}) (fun y _ => small y)
  have eq : (⋃ y ∈ range f, {j | f j = y}) = Set.univ := eq_univ_of_forall
    fun j => mem_iUnion₂.mpr ⟨f j,mem_range_self _,rfl⟩
  rw [eq,mk_univ] at h
  exact big.not_ge h

theorem chain (L : Labels D G) (h : ℵ_ 1 ≤ κ) (seq : κ ^ ℵ₀ = κ)
    (cc : ChainCondition (succ κ) K) : ChainCondition (succ κ) (Cond L) := by
  intro J f bad
  by_contra! large
  have inf := (aleph0_le_aleph 1).trans h
  have card := mk_ord_toType (succ κ)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (card.le.trans large)
  obtain ⟨d,r,small,_,meet⟩ :=
    delta_succ h seq card (fun i => (f (e i)).cols) (fun _ => Cond.columns _)
  let p (i) := f (e (d i))
  let key (i) := (p i).common r
  have bound : #(r ×ˢ (univ : Set (Idx κ))) ≤ κ := by
    rw [(Equiv.Set.prod _ _).cardinal_eq,mk_prod,lift_id,lift_id,mk_univ,mk_ord_toType]
    exact (mul_le_mul' ((mk_le_aleph0_iff.mpr small.to_subtype).trans inf)
      le_rfl).trans_eq (mul_eq_self inf)
  have size : #(range key) ≤ κ := by
    refine (mk_le_mk_of_subset ?_).trans (Delta.roots_count h seq bound)
    rintro _ ⟨i,rfl⟩
    exact ⟨fun _ a => ⟨a.2,trivial⟩,(p i).val.es.mono (fun _ a => a.1)⟩
  obtain ⟨y,big⟩ := large_fibre inf ((lt_succ κ).trans_eq card.symm) key size
  apply big.not_ge
  apply lt_succ_iff.mp
  apply cc _ (fun i : {i | key i = y} => (p i).val.base)
  rintro i j ne ⟨k,l,u⟩
  have diff : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact bad _ _ (e.injective.ne (d.injective.ne diff)) ((p i).join (p j)
    (meet i j diff).le (i.property.trans j.property.symm) l u)
end

section
variable {D : Supply κ I K} {μ : Cardinal.{u}} {X : Type u}

abbrev Pieces (κ : Cardinal.{u}) (X : Type u) := {s : Set X // #s ≤ κ}

theorem pieces_size (inf : ℵ₀ ≤ μ) (pow : μ ^ κ = μ) (small : #X ≤ μ) :
    #(Pieces κ X) ≤ μ := by
  let r (f : Idx κ → X) : Set X := range f
  have sub : {s : Set X | #s ≤ κ} ⊆ insert ∅ (range r) := by
    intro s hs
    rcases s.eq_empty_or_nonempty with e|ne
    · exact Or.inl e
    have : Nonempty s := ne.to_subtype
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (show #s ≤ #(Idx κ) from
      (show #s ≤ κ from hs).trans_eq (mk_ord_toType _).symm)
    refine Or.inr ⟨fun i => (invFun e i).val,subset_antisymm ?_ ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (invFun e i).property
    intro x hx
    exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (leftInverse_invFun e.injective ⟨x,hx⟩)⟩
  have count : #(Idx κ → X) ≤ μ := by
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right small).trans_eq pow
  exact (mk_le_mk_of_subset sub).trans (mk_insert_le.trans
    ((add_le_add_left (mk_range_le.trans count) 1).trans_eq
      (Cardinal.add_eq_left inf (one_le_aleph0.trans inf))))

omit [LinearOrder I] in
theorem state_size (inf : ℵ₀ ≤ κ) (pow : μ ^ κ = μ)
    (hk : #K ≤ μ) (hi : #I ≤ μ) (le : κ ≤ μ) (hg : #G ≤ μ) :
    #(State D G) ≤ μ := by
  have a := inf.trans le
  have se := Iteration.product_le a hi ((mk_ord_toType κ).le.trans le)
  have sg := Iteration.product_le a hi
    (Iteration.product_le a ((mk_ord_toType κ).le.trans le) hg)
  let f : State D G → K × Pieces κ (I × Idx κ) × Pieces κ (I × Idx κ × G) :=
    fun p => (p.base,⟨p.edges,(mk_le_aleph0_iff.mpr p.es.to_subtype).trans inf⟩,
      ⟨p.guards,(mk_le_aleph0_iff.mpr p.gs.to_subtype).trans inf⟩)
  have inj : Injective f := by
    rintro ⟨k,e,g,_,_,_⟩ ⟨k',e',g',_,_,_⟩ h
    simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  exact (mk_le_of_injective inj).trans (Iteration.product_le a hk (Iteration.product_le a
    (pieces_size a pow se) (pieces_size a pow sg)))

omit [LinearOrder I] in
theorem labels (D : Supply κ I K) (inf : ℵ₀ ≤ κ) (pow : μ ^ κ = μ)
    (hk : #K ≤ μ) (hi : #I ≤ μ) (le : κ ≤ μ) : Nonempty (Labels D (Idx μ)) := by
  have size := state_size (D := D) inf pow hk hi le (mk_ord_toType μ).le
  let f : Table D (Idx μ) → Idx κ → Pieces κ (State D (Idx μ)) :=
    fun t x => ⟨t.val x,t.property x⟩
  have inj : Injective f := fun _ _ e => Subtype.ext (funext fun x =>
    congrArg Subtype.val (congrFun e x))
  have bound : #(Table D (Idx μ)) ≤ #(Idx μ) := by
    refine (mk_le_of_injective inj).trans ?_
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType]
    exact (power_le_power_right (pieces_size (inf.trans le) pow size)).trans_eq pow
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp bound
  have : Nonempty (Table D (Idx μ)) := ⟨⟨fun _ => ∅,by simp⟩⟩
  exact ⟨⟨invFun e,invFun_surjective e.injective⟩⟩
end

variable {D : Supply κ I K} {L : Labels D G} [WellFoundedLT I]

/-- A projection to the preparation is obtained by forgetting all
the edges and all the guards. Its lift leaves both lists unchanged. -/
def project (L : Labels D G) : Projection (Cond L) K where
  toFun p := p.val.base
  mono := fun _ _ h => h.1
  lift p k h := by
    let q : Cond L := ⟨⟨k,_,_,p.val.es,p.val.gs,fun e he => D.mono h (p.val.allowed e he)⟩⟩
    exact ⟨q,⟨h,fun _ => ⟨fun _ a => a,fun _ _ a => a,fun _ a b => (b a).elim⟩⟩,le_rfl⟩

/-- The combined order inherits closure and the upper chain condition.
If it preserves the regularity of κ, every family of κ names is defeated
by one name for an injection. -/
theorem reduction (L : Labels D G) (reg : κ.IsRegular) (lt : ℵ_ 1 < κ) (seq : κ ^ ℵ₀ = κ)
    (large : κ < cof I) (cc : ChainCondition (succ κ) K)
    (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K) :
    IsLtClosed (ℵ_ (1 : Ordinal.{u})) (Cond L) ∧ ChainCondition (succ κ) (Cond L) ∧
    PreservesRegular (Alg L) (ℵ_ 1) ∧
    (PreservesRegular (Alg L) κ → Agreement.Avoids (Alg L) κ) :=
  ⟨closed L cl,chain L lt.le seq cc,omega_one L cl,fun keep =>
    diagonalizes large reg lt (chain L lt.le seq cc) keep (omega_one L cl)⟩

end BAOmega2.Diagonal
