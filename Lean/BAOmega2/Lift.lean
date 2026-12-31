module

public import BAOmega2.Preservation

@[expose] public section

/-! # Comparison of a ground condition with a family of upper conditions -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Lift
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation
variable {Z I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {U : Measure κ Z} {D : Supply κ I K} {C : Series D} {L : Labels D G}

/-- The image of an object is its constant representative. -/
def fixed {X : Type u} (x : X) : Z → X := fun _ => x

abbrev LEq {P : Type u} [Preorder P] (U : Measure κ Z) (a b : Z → P) :=
  ∀ᶠ z in U, a z ≤ b z

abbrev pre (C : Series D) (i : I) (a : Z → K) (z : Z) := C.part i (a z)

/-- The copy map reads the preparatory coordinate of an upper condition.
The master comparison concerns each prefix separately. Imposing a stronger
copy is literal replacement, leaving the remaining coordinates unchanged. -/
structure Copy (C : Series D) (U : Measure κ Z) where
  master : Z → K
  read : (Z → K) → K
  eq : ∀ {a b}, (∀ᶠ z in U, a z = b z) → read a = read b
  mono : ∀ {a b}, LEq U a b → read a ≤ read b
  top : ∀ k, k ≤ read master
  cut : ∀ i a, read (pre C i a) = C.part i (read a)
  image : ∀ i a, LEq U a (pre C i master) → LEq U (pre C i a) (fixed (C.part i (read a)))
  impose : (Z → K) → K → Z → K
  lift : ∀ a k, k ≤ read a → LEq U (impose a k) a ∧ read (impose a k) = k ∧
    ∀ v, LEq U v a → read v ≤ k → LEq U v (impose a k)
  past : ∀ i a k, k ≤ read a →
    LEq U (impose (pre C i a) (C.part i k)) (pre C i (impose a k))
  splice : ∀ i a b k, (∀ᶠ z in U, C.part i (b z) = b z) → LEq U b (pre C i a) →
    k ≤ read a → k ≤ read b → k ≤ read (fun z => C.patch i (a z) (b z))

section
variable {a b c : Z → K} {k l : K} {i j : I}

theorem trans {P : Type u} [Preorder P] {a b c : Z → P} (x : LEq U a b) (y : LEq U b c) :
    LEq U a c := (x.and y).mono fun _ h => h.1.trans h.2

theorem refl {P : Type u} [Preorder P] (a : Z → P) : LEq U a a :=
  .of_forall fun _ => le_rfl

namespace Copy
variable (M : Copy C U)

theorem lower (h : k ≤ M.read a) : LEq U (M.impose a k) a := (M.lift _ _ h).1
theorem value (h : k ≤ M.read a) : M.read (M.impose a k) = k := (M.lift _ _ h).2.1

theorem strongest (h : k ≤ M.read a) (l : LEq U b a) (g : M.read b ≤ k) :
    LEq U b (M.impose a k) := (M.lift _ _ h).2.2 _ l g

theorem compares (i : I) (h : LEq U a (pre C i M.master))
    (l : M.read a ≤ k) : LEq U (pre C i a) (fixed (C.part i k)) :=
  trans (M.image i _ h) (.of_forall fun _ => C.mono i l)

end Copy
end

variable [WellFoundedLT I] {i j : I} {M : Copy C U}

abbrev Ray (L : Labels D G) (Z : Type u) := Z → Cond L

section
variable {r s t : Ray L Z} {p q : Cond L} {k : K}

abbrev base (r : Ray L Z) (z : Z) := (r z).val.base
abbrev before (C : Series D) (i : I) (r : Ray L Z) (z : Z) := C.take i (r z)

def Contact (U : Measure κ Z) (r : Ray L Z) (p : Cond L) :=
  ∀ᶠ z in U, Meet (r z) p

def Under (M : Copy C U) (i : I) (r : Ray L Z) :=
  (∀ᶠ z in U, C.At i (r z)) ∧ LEq U (base r) (pre C i M.master)

theorem select {X : Type u} [Nonempty X] {P : Z → X → Prop}
    (d : ∀ᶠ z in U, ∃ x, P z x) : ∃ f : Z → X, ∀ᶠ z in U, P z (f z) := by
  let f (z : Z) : X := if h : ∃ x, P z x then h.choose else Classical.arbitrary _
  refine ⟨f,d.mono fun z h => ?_⟩
  rw [show f z = h.choose by exact dite_eq_left h]
  exact h.choose_spec

theorem Contact.witness (c : Contact U r p) :
    ∃ w : Ray L Z, LEq U w r ∧ LEq U w (fixed p) := by
  have : Nonempty (Cond L) := ⟨p⟩
  obtain ⟨w,h⟩ := select (U := U) (P := fun z w => w ≤ r z ∧ w ≤ p) c
  exact ⟨w,h.mono fun _ a => a.1,h.mono fun _ a => a.2⟩

theorem contact_of (s : Ray L Z) (a : LEq U s r) (b : LEq U s (fixed p)) :
    Contact U r p := (a.and b).mono fun z h => ⟨s z,h⟩

theorem Contact.weaken (c : Contact U r p) (a : LEq U r s) (b : p ≤ q) :
    Contact U s q := by
  refine (Filter.Eventually.and c a).mono ?_
  rintro z ⟨⟨w,h,l⟩,u⟩
  exact ⟨w,h.trans u,l.trans b⟩

theorem base_mono (h : LEq U r s) : LEq U (base r) (base s) :=
  h.mono fun _ a => a.1

theorem before_mono (C : Series D) (i : I) (h : LEq U r s) :
    LEq U (before C i r) (before C i s) := h.mono fun _ a => C.monotone i a

theorem Under.down (h : Under M i r) (l : LEq U s r) :
    Under M i (before C i s) := by
  refine ⟨.of_forall fun _ => C.at_take i _,?_⟩
  exact (trans (base_mono l) h.2).mono fun _ e => (C.mono i e).trans_eq (C.narrow le_rfl _)

omit [WellFoundedLT I] in
theorem Under.fixed_base (h : Under M i r) : C.part i (M.read (base r)) = M.read (base r) :=
  (M.cut i _).symm.trans (M.eq (h.1.mono fun _ a => (Series.at_iff.mp a).1))

omit [WellFoundedLT I] in
theorem Under.small (h : Under M i r) (le : M.read (base r) ≤ k) :
    LEq U (base r) (fixed (C.part i k)) :=
  (h.1.and (M.compares i h.2 le)).mono fun _ e =>
    (Series.at_iff.mp e.1).1.ge.trans e.2

omit [WellFoundedLT I] in
theorem Under.above (h : Under M i r) : LEq U (base r) (fixed (M.read (base r))) :=
  h.fixed_base ▸ h.small le_rfl
end

variable {r s t : Ray L Z} {p q : Cond L} {k l : K}

/-- Strengthen the preparatory coordinate without touching either list. -/
theorem rebase (r : Ray L Z) {a : Z → K} (h : LEq U a (base r)) :
    ∃ s : Ray L Z, LEq U s r ∧ ∀ᶠ z in U, base s z = a z ∧
      (s z).val.edges = (r z).val.edges ∧ (s z).val.guards = (r z).val.guards := by
  have : Nonempty (Cond L) := ⟨r h.exists.choose⟩
  obtain ⟨s,w⟩ := select (U := U) (P := fun z (s : Cond L) =>
    s ≤ r z ∧ s.val.base = a z ∧ s.val.edges = (r z).val.edges ∧
    s.val.guards = (r z).val.guards) (h.mono (fun z l =>
      ⟨_,Cond.stronger l,rfl,rfl,rfl⟩))
  exact ⟨s,w.mono fun _ m => m.1,w.mono fun _ m => m.2⟩

theorem Under.tighten (h : Under M i r) (l : k ≤ M.read (base r)) :
    ∃ s : Ray L Z, Under M i s ∧ LEq U s r ∧ M.read (base s) = C.part i k := by
  obtain ⟨t,a,b⟩ := rebase r (M.lower l)
  refine ⟨before C i t,h.down a,(a.and h.1).mono (fun _ d => d.2.below d.1),?_⟩
  exact (M.cut i _).trans (congrArg _ ((M.eq (b.mono fun _ e => e.1)).trans (M.value l)))

/-- Compatibility with a fixed earlier condition can always be
witnessed with the copied coordinate extending its old base. -/
theorem Under.sync (h : Under M i r) (a : C.At i p) (c : Contact U r p) :
    ∃ t : Ray L Z, Under M i t ∧ LEq U t r ∧ LEq U t (fixed p) ∧ M.read (base t) ≤ p.val.base := by
  obtain ⟨v,hv,hp⟩ := c.witness
  have y := h.down hv
  have le : LEq U (before C i v) r :=
    (hv.and h.1).mono fun _ e => e.2.below e.1
  have vsmall : LEq U (before C i v) (fixed p) := hp.mono fun _ l => a.below l
  obtain ⟨z,g,b⟩ := (y.above.and (base_mono vsmall)).exists
  obtain ⟨s,hs,ls,eq⟩ := y.tighten g
  exact ⟨s,hs,trans ls le,trans ls vsmall,
    eq.le.trans ((C.mono i b).trans_eq (Series.at_iff.mp a).1)⟩

omit [WellFoundedLT I] in
theorem restore_base (C : Series D) (eq : C.part i l = l) (h : Meet (C.part i k) l) :
    Meet k l := by
  obtain ⟨d,u,v⟩ := h
  obtain ⟨_,a,b,_⟩ := C.law i k (C.part i d) (C.narrow le_rfl _)
    ((C.mono i u).trans_eq (C.narrow le_rfl _))
  exact ⟨_,a,b.trans ((C.mono i v).trans_eq eq)⟩

theorem hit_antichain (cc : ChainCondition (succ κ) (Cond L)) (test : C.Test L i)
    (h : Under M i r) (a : C.At i p) (c : Contact U r p)
    {A : Set (Cond L)} (early : ∀ q ∈ A, C.At i q)
    (anti : A.Pairwise fun p q => ¬Meet p q)
    (maximal : ∀ q ≤ p, C.At i q → ∃ v ∈ A, Meet q v) :
    ∃ v ∈ A, Contact U r v := by
  obtain ⟨t,ht,l,g,_⟩ := h.sync a c
  obtain ⟨k,hk,size⟩ := Local.small test cc (A := A) (fun _ e => early _ e) anti
    (M.read (base t))
  obtain ⟨w,hw,le,eq⟩ := ht.tighten hk
  let S := {v ∈ A | Meet k (project L v)}
  have many : ∀ᶠ z in U, ∃ v : S, Meet (w z) v.val := by
    filter_upwards [hw.1,trans le g,hw.above] with z e f b
    obtain ⟨v,hv,x,u,d⟩ := maximal (w z) f e
    have good : v ∈ S := ⟨hv,restore_base C (Series.at_iff.mp (early _ hv)).1
      ⟨x.val.base,u.1.trans (b.trans_eq eq),d.1⟩⟩
    exact ⟨⟨v,good⟩,x,u,d⟩
  obtain ⟨v,hv⟩ := U.select size (A := fun v : S => fun z => Meet (w z) v.val) many
  exact ⟨v.val,v.property.1,Contact.weaken hv (trans le l) le_rfl⟩

/-- A reduction promises compatibility with every further lower extension.
The antichain used here belongs to the earlier prefix only. -/
def Reduces (C : Series D) (U : Measure κ Z) (i : I) (r : Ray L Z) (p : Cond L) :=
  ∀ q ≤ p, C.At i q → Contact U r q

theorem reduction (cc : ChainCondition (succ κ) (Cond L)) (test : C.Test L i)
    (h : Under M i r) (a : C.At i p) (c : Contact U r p) :
    ∃ q ≤ p, C.At i q ∧ Reduces C U i r q := by
  by_contra! n
  let S := {v : Cond L | v ≤ p ∧ C.At i v ∧ ¬Contact U r v}
  obtain ⟨A,_,sub,anti,maximal⟩ := exists_superset_isAntichain_forall_compatible
    IsAntichain.empty (empty_subset S)
  have pred (q) (le : q ≤ p) (atq : C.At i q) : ∃ v ∈ A, Meet q v := by
    have no := n q le atq
    unfold Reduces at no
    push Not at no
    obtain ⟨t,lt,at',bad⟩ := no
    obtain ⟨v,hv,w,u,d⟩ := maximal t ⟨lt.trans le,at',bad⟩
    exact ⟨v,hv,w,u.trans lt,d⟩
  obtain ⟨v,hv,hc⟩ := hit_antichain cc test h a c (A := A)
    (fun _ e => (sub e).2.1) anti pred
  exact (sub hv).2.2 hc

section
variable {X : Type u}

def pull (U : Measure κ Z) (A : Z → Set X) := {x | ∀ᶠ z in U, x ∈ A z}

/-- No enumeration of an upper list needs to be chosen. An alleged
uncountable pullback would already occur in one component. -/
theorem count_pull (gt : ℵ_ 1 < κ) (A : Z → Set X) (c : ∀ z, (A z).Countable) :
    (pull U A).Countable := by
  by_contra no
  have ge : ℵ_ 1 ≤ #(pull U A) := by
    by_contra! lt
    exact no (countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp lt)))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType _).le.trans ge)
  obtain ⟨z,h⟩ := (U.complete ((mk_ord_toType _).trans_lt gt)
    (A := fun i z => (e i).val ∈ A z) (fun i => (e i).property)).exists
  let f (i) : A z := ⟨_,h i⟩
  have le := mk_le_of_injective (f := f) (fun _ _ eq =>
    e.injective (Subtype.ext (congrArg (Subtype.val : A z → X) eq)))
  exact aleph0_lt_aleph_one.not_ge ((mk_ord_toType _).ge.trans
    (le.trans (mk_le_aleph0_iff.mpr (c _).to_subtype)))

theorem all_pull (gt : ℵ_ 1 < κ) (A : Z → Set X) (c : ∀ z, (A z).Countable) :
    ∀ᶠ z in U, pull U A ⊆ A z := by
  have sz := (mk_le_aleph0_iff.mpr (count_pull (U := U) gt A c).to_subtype).trans_lt
    (aleph0_lt_aleph_one.trans gt)
  exact (U.complete sz (A := fun x z => x.val ∈ A z) (fun x => x.property)).mono
    (fun _ h _ hx => h ⟨_,hx⟩)

def inner (U : Measure κ Z) (r : Ray L Z) := pull U (fun z => (r z).val.edges)
def tracked (U : Measure κ Z) (r : Ray L Z) :=
  pull U (fun z => Prod.fst '' (r z).val.guards)

omit [WellFoundedLT I] [LinearOrder I] in
theorem inner_small (gt : ℵ_ 1 < κ) (r : Ray L Z) :
    (inner U r).Countable := count_pull gt _ (fun z => (r z).val.es)

omit [WellFoundedLT I] [LinearOrder I] in
theorem track_small (gt : ℵ_ 1 < κ) (r : Ray L Z) :
    (tracked U r).Countable := count_pull gt _ (fun z => (r z).val.gs.image _)

theorem inner_mono (h : LEq U s r) : inner U r ⊆ inner U s := by
  intro e he
  exact (Filter.Eventually.and he h).mono fun _ a => Cond.edges a.2 a.1

theorem track_mono (h : LEq U s r) : tracked U r ⊆ tracked U s := by
  intro e he
  exact (Filter.Eventually.and he h).mono fun _ a => image_mono (Cond.guards a.2) a.1

/-- A reduction which carries all the interior edges. The last
strengthening is obtained by choosing one ordinary component. -/
theorem strong_reduction (gt : ℵ_ 1 < κ) (cc : ChainCondition (succ κ) (Cond L))
    (test : C.Test L i) (h : Under M i r) (a : C.At i p) (c : Contact U r p) :
    ∃ q ≤ p, C.At i q ∧ Reduces C U i r q ∧ q.val.base ≤ M.read (base r) ∧
      inner U r ⊆ q.val.edges := by
  obtain ⟨b,l,ab,d⟩ := reduction cc test h a c
  obtain ⟨t,ht,u,v,_⟩ := h.sync ab (d b le_rfl ab)
  have all := all_pull (U := U) gt _ (fun z => (r z).val.es)
  obtain ⟨z,at',le,sv,bd,e⟩ :=
    (ht.1.and (u.and (v.and (ht.above.and all)))).exists
  exact ⟨_,sv.trans l,at',fun q k => d q (k.trans sv),
    bd.trans (M.mono (base_mono u)),e.trans (Cond.edges le)⟩
end

/-- Countably many downward closed dense requirements can be met at once. -/
theorem simultaneous {P X : Type u} [Preorder P] [Countable X]
    (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) P) (R : P → X → Prop)
    (lower : ∀ {p q}, q ≤ p → ∀ x, R p x → R q x) (dense : ∀ p x, ∃ q ≤ p, R q x)
    (p : P) : ∃ q ≤ p, ∀ x, R q x := by
  obtain ⟨q,h,l⟩ := isLtDistributive_iff.mp cl.isLtDistributive X
    (lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr inferInstance))
    (fun x => {q | R q x}) (fun x p => by
      obtain ⟨q,u,v⟩ := dense p x
      exact ⟨q,v,u⟩) (fun x _ _ l => lower l x) p
  exact ⟨q,l,mem_iInter.mp h⟩

abbrev Guard (κ : Cardinal.{u}) (G : Type u) := Idx κ × G

def possible (i : I) (p : Cond L) (g : Guard κ G) (y : Idx κ) :=
  ¬L.Miss (L.prior i) p.val i g.1 g.2 y

def Sharp (i : I) (p : Cond L) (g : Guard κ G) (x : Idx κ) :=
  ∀ y z, D.cell y = x → D.cell z = x → possible i p g y → possible i p g z → y = z

section
variable {g : Guard κ G} {x y z : Idx κ}

theorem possible.weaken (h : possible i p g y) (le : p ≤ q) : possible i q g y := by
  intro bad
  apply h
  rintro lt ok v hv ⟨w,a,b⟩
  exact bad lt ok v hv ⟨w,L.trans _ a (Cond.earlier le i),b⟩

theorem possible.restrict (h : possible i (C.take i p) g y) : possible i p g y := by
  intro bad
  apply h
  rintro lt ok v hv e
  have a : C.At i (⟨v⟩ : Cond L) := C.early (ok.early y v hv)
  apply bad lt ok v hv
  rw [C.linked_iff a]
  rw [C.linked_iff (p := C.take i p) a,C.take_take le_rfl] at e
  exact e

/-- If there is any possible value for this guard at x, an earlier
condition listing that value rules out all its competitors. -/
theorem sharp_dense (C : Series D) (i : I) (g : Guard κ G) (x : Idx κ) (p : Cond L) :
    ∃ q ≤ p, Sharp i q g x := by
  by_cases a : ∃ y, D.cell y = x ∧ possible i p g y
  · obtain ⟨y,cy,h⟩ := a
    unfold possible Labels.Miss at h
    push Not at h
    obtain ⟨_,ok,t,ht,w⟩ := h
    have early : C.At i (⟨t⟩ : Cond L) := C.early (ok.early _ _ ht)
    obtain ⟨v,u,l⟩ := (C.linked_iff (p := p) early).mp w
    obtain ⟨q,hq,j,_⟩ := Series.splice (C.at_take i v) ((C.at_take i p).below u)
    have ans (z) (cz : D.cell z = x) (m : possible i q g z) : z = y := by
      by_contra ne
      apply m
      rintro _ _ s hs ⟨r,a,b⟩
      exact ok.unique z y (cz.trans cy.symm) ne s hs t ht
        ⟨r,b,L.trans i a (Cond.earlier (j.trans (early.below l)) i)⟩
    exact ⟨q,hq,fun _ _ b c e d => (ans _ b e).trans (ans _ c d).symm⟩
  exact ⟨p,le_rfl,fun y _ hy _ m _ => (a ⟨y,hy,m⟩).elim⟩

theorem sharp_all (C : Series D) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (p : Cond L) (hp : C.At i p) (A : Set (Guard κ G)) (B : Set (Idx κ))
    (ac : A.Countable) (bc : B.Countable) :
    ∃ q ≤ p, C.At i q ∧ ∀ g ∈ A, ∀ x ∈ B, Sharp i q g x := by
  have : Countable A := ac.to_subtype
  have : Countable B := bc.to_subtype
  obtain ⟨q,l,h⟩ := simultaneous (Diagonal.closed L cl)
    (fun p (t : A × B) => Sharp i p t.1 t.2)
    (fun l _ s y z a b e f => s y z a b (e.weaken l) (f.weaken l))
    (fun p t => sharp_dense C i _ _ p) p
  exact ⟨_,hp.below l,C.at_take i q,fun g hg x hx y z a b e f =>
    h (⟨g,hg⟩,⟨x,hx⟩) y z a b e.restrict f.restrict⟩
end

/-- Pull back only old output indices, even when the list of
prohibitions belongs to the image rather than the ground order. -/
def Ban (U : Measure κ Z) (i : I) (A : Z → Set (Guard κ G)) (B : Set (Idx κ)) (r : Ray L Z) :=
  pull U fun z => {y | D.cell y ∈ B ∧ ∃ g ∈ A z, possible i (r z) g y}

theorem few_choices {A : Set (Guard κ G)} {B : Set (Idx κ)}
    (ac : A.Countable) (bc : B.Countable)
    (s : ∀ g ∈ A, ∀ x ∈ B, Sharp i p g x) :
    {y | D.cell y ∈ B ∧ ∃ g ∈ A, possible i p g y}.Countable := by
  let R (g : Guard κ G) (x) := {y | D.cell y = x ∧ possible i p g y}
  have few (g) (hg : g ∈ A) (x) (hx : x ∈ B) : (R g x).Countable :=
    Set.Subsingleton.countable fun y a z b => s g hg x hx y z a.1 b.1 a.2 b.2
  apply (ac.biUnion (fun g hg => bc.biUnion (few g hg))).mono
  rintro y ⟨h,g,a,u⟩
  exact mem_biUnion a (mem_biUnion h ⟨rfl,u⟩)

theorem small_ban (gt : ℵ_ 1 < κ) {A : Z → Set (Guard κ G)} {B : Set (Idx κ)}
    (ac : ∀ z, (A z).Countable) (bc : B.Countable)
    (s : ∀ᶠ z in U, ∀ g ∈ A z, ∀ x ∈ B, Sharp i (r z) g x) :
    (Ban U i A B r).Countable := by
  let F (z) := {y | D.cell y ∈ B ∧ ∃ g ∈ A z, possible i (r z) g y}
  let H (z) := if (F z).Countable then F z else ∅
  have small (z) : (H z).Countable := by
    unfold H
    split
    · assumption
    exact countable_empty
  apply (count_pull (U := U) gt H small).mono
  intro y h
  refine (Filter.Eventually.and h s).mono ?_
  intro z e
  rw [show H z = F z from ite_eq_left (few_choices (ac z) bc e.2)]
  exact e.1

theorem decide (gt : ℵ_ 1 < κ) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (h : Under M i r) {A : Z → Set (Guard κ G)} {B : Set (Idx κ)}
    (ac : ∀ z, (A z).Countable) (bc : B.Countable) :
    ∃ w : Ray L Z, LEq U w r ∧ Under M i w ∧ (Ban U i A B w).Countable := by
  have : Nonempty (Cond L) := ⟨r h.1.exists.choose⟩
  obtain ⟨w,a⟩ := select (U := U) (P := fun z (p : Cond L) =>
    p ≤ r z ∧ C.At i p ∧ ∀ g ∈ A z, ∀ x ∈ B, Sharp i p g x)
    (h.1.mono fun z e => sharp_all C cl (r z) e _ _ (ac z) bc)
  have le : LEq U w r := a.mono fun _ e => e.1
  exact ⟨w,le,⟨a.mono fun _ e => e.2.1,trans (base_mono le) h.2⟩,
    small_ban gt ac bc (a.mono fun _ e => e.2.2)⟩

theorem miss_of_not_banned {A : Z → Set (Guard κ G)} {B : Set (Idx κ)} {y : Idx κ}
    (e : D.cell y ∈ B) (n : y ∉ Ban U i A B r) :
    ∀ᶠ z in U, ∀ g ∈ A z, L.Miss (L.prior i) (r z).val i g.1 g.2 y := by
  by_contra! bad
  apply n
  exact bad.mono fun _ d => ⟨e,d⟩

/-- Leave the copy of the current lower base out of the request.
The recorded upper base is the one before that copy was strengthened. -/
structure Record (D : Supply κ I K) (G Z : Type u) where
  initial : Z → K
  edges : Z → Set (I × Idx κ)
  guards : Z → Set (I × Idx κ × G)

structure Request (D : Supply κ I K) (G Z : Type u) where
  old : Record D G Z
  here : Z → Set (Guard κ G)
  capture : Set (I × Idx κ)
  cells : Set (Idx κ)

def Record.Above (R : Record D G Z) (U : Measure κ Z) (w : Ray L Z) :=
  LEq U (base w) R.initial ∧ ∀ᶠ z in U, ∃ v : Cond L, w z ≤ v ∧
    v.val.edges = R.edges z ∧ v.val.guards = R.guards z

variable {R : Record D G Z} {T : Request D G Z}

theorem Record.Above.mono (h : R.Above U r) (l : LEq U s r) : R.Above U s := by
  refine ⟨trans (base_mono l) h.1,(h.2.and l).mono ?_⟩
  rintro _ ⟨⟨p,a,b⟩,le⟩
  exact ⟨p,le.trans a,b⟩

/-- A lower condition is eligible if its image meets some realization
of the request. This allows the copy to be refined between moves. -/
structure Eligible (M : Copy C U) (i : I) (T : Request D G Z) (p : Cond L) : Prop where
  early : C.At i p
  capture : T.capture ⊆ p.val.edges
  meet : ∃ r : Ray L Z, Under M i r ∧ T.old.Above U r ∧ Contact U r p

structure Answer (M : Copy C U) (i : I) (T : Request D G Z) (q : Cond L) where
  w : Ray L Z
  under : Under M i w
  earlier : C.At i q
  stronger : T.old.Above U w
  capture : T.capture ⊆ inner U w
  narrow : (Ban U i T.here T.cells w).Countable
  reduces : Reduces C U i w q
  base_le : q.val.base ≤ M.read (base w)
  cover : inner U w ⊆ q.val.edges

theorem answer_below (gt : ℵ_ 1 < κ) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (cc : ChainCondition (succ κ) (Cond L)) (test : C.Test L i)
    (ac : ∀ z, (T.here z).Countable) (bc : T.cells.Countable) (e : Eligible M i T p) :
    ∃ q ≤ p, Nonempty (Answer M i T q) := by
  obtain ⟨r,h,old,c⟩ := e.meet
  obtain ⟨t,ht,u,v,_⟩ := h.sync e.early c
  obtain ⟨w,l,hw,b⟩ := decide gt cl ht ac bc
  have wp := trans l v
  obtain ⟨q,hq,aq,d,f,g⟩ := strong_reduction gt cc test hw e.early
    (contact_of w (refl _) wp)
  exact ⟨q,hq,⟨w,hw,aq,old.mono (trans l u),fun _ he =>
    wp.mono (fun _ m => Cond.edges m (e.capture he)),b,d,f,g⟩⟩

structure Table (M : Copy C U) (L : Labels D G) (i : I) (T : Request D G Z) where
  entries : Set (Cond L)
  anti : entries.Pairwise fun p q => ¬Meet p q
  reply : ∀ p ∈ entries, Answer M i T p
  enough : (∀ z, (T.here z).Countable) → T.cells.Countable →
    ∀ p, Eligible M i T p → ∃ q ∈ entries, Meet p q

/-- One fixed table is enough for every lower condition. The maximal
antichain is formed among all answers, including their reductions. -/
def answers (M : Copy C U) (gt : ℵ_ 1 < κ) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (cc : ChainCondition (succ κ) (Cond L)) (test : C.Test L i)
    (T : Request D G Z) : Table M L i T := by
  let S := {q : Cond L | Nonempty (Answer M i T q)}
  apply Classical.choice
  obtain ⟨A,_,sub,a,m⟩ := exists_superset_isAntichain_forall_compatible
    IsAntichain.empty (empty_subset S)
  refine ⟨A,a,fun _ hp => Classical.choice (sub hp),?_⟩
  intro ac bc p e
  obtain ⟨q,l,w⟩ := answer_below gt cl cc test ac bc e
  obtain ⟨v,hv,t,k,d⟩ := m q w
  exact ⟨v,hv,t,k.trans l,d⟩

/-- The unmodified upper base u is recorded. The actual base of r
is obtained by imposing the current lower coordinate k on u. -/
structure Imposed (M : Copy C U) (u v : Z → K) (k : K) : Prop where
  below : LEq U v u
  onto : M.read v = k
  greatest : ∀ w, LEq U w u → M.read w ≤ k → LEq U w v

namespace Imposed
variable {u v a b : Z → K}

omit [WellFoundedLT I] in
theorem available (h : Imposed M u v k) : k ≤ M.read u :=
  h.onto.ge.trans (M.mono h.below)

omit [WellFoundedLT I] in
theorem impose (M : Copy C U) (le : k ≤ M.read u) : Imposed M u (M.impose u k) k :=
  ⟨M.lower le,M.value le,fun _ => M.strongest le⟩

omit [WellFoundedLT I] in
theorem monotone (h : Imposed M u v k) (f : Imposed M a b l) (hu : LEq U u a)
    (hk : k ≤ l) : LEq U v b :=
  f.greatest _ (trans h.below hu) (h.onto.le.trans hk)

omit [WellFoundedLT I] in
theorem prior (h : Imposed M u v k) (i : I) :
    Imposed M (pre C i u) (pre C i v) (C.part i k) := by
  refine ⟨h.below.mono fun _ e => C.mono i e,
    (M.cut i _).trans (congrArg _ h.onto),fun w l e => ?_⟩
  have s := h.greatest _ (M.lower h.available) (M.value h.available).le
  exact trans (M.strongest ((C.mono i h.available).trans_eq (M.cut _ _).symm) l e)
    (trans (M.past i _ _ h.available) (s.mono fun _ d => C.mono i d))

end Imposed

/-- The two conditions used in a comparison. The upper stem and lists
are ordinary representatives, and no rank is stored in either condition. -/
structure Frame (M : Copy C U) (L : Labels D G) where
  p : Cond L
  r : Ray L Z
  raw : Z → K
  master : LEq U raw M.master
  sync : Imposed M raw (base r) p.val.base

namespace Frame
variable (f g : Frame M L)

def Ext := g.p ≤ f.p ∧ LEq U g.r f.r ∧ LEq U g.raw f.raw

def Agree (i : I) := Contact U (before C i f.r) (C.take i f.p)

def Inside := inner U f.r ⊆ f.p.val.edges

omit [WellFoundedLT I] in
theorem under (i : I) : Under M i (before C i f.r) :=
  ⟨.of_forall fun _ => C.at_take i _,(trans f.sync.below f.master).mono fun _ l =>
    C.mono i l⟩

omit [WellFoundedLT I] in
theorem old_base (i : I) :
    LEq U (pre C i (base f.r)) (fixed (C.part i f.p.val.base)) := by
  have h := (f.under i).above
  have e : M.read (base (before C i f.r)) = C.part i f.p.val.base := (f.sync.prior i).onto
  rw [e] at h
  exact h

theorem ext_refl : f.Ext f := ⟨le_rfl,refl _,refl _⟩

variable {f g} {d : Frame M L}

theorem Ext.trans (a : f.Ext g) (b : g.Ext d) : f.Ext d :=
  ⟨b.1.trans a.1,Lift.trans b.2.1 a.2.1,Lift.trans b.2.2 a.2.2⟩

theorem Agree.weaken (h : g.Agree i) (a : f.Ext g) : f.Agree i :=
  Contact.weaken h (before_mono C _ a.2.1) (C.monotone _ a.1)

end Frame

/-- A change of the weaker base cannot affect the tests on new entries. -/
theorem replace_base {s : Cond L} (h : p ≤ q) (l : p.val.base ≤ s.val.base)
    (es : q.val.edges = s.val.edges) (gs : q.val.guards = s.val.guards) : p ≤ s := by
  refine ⟨l,fun j => ⟨fun _ a => (h.2 j).edges _ (es.symm ▸ a),
    fun _ _ a => (h.2 j).guards _ _ (gs.symm ▸ a),?_⟩⟩
  exact fun y hy n b g hg =>
    (h.2 j).miss y hy (fun m => n (es ▸ m)) b g (gs.symm ▸ hg)

/-- Paste an agreeing earlier condition at a common stronger base.
Only agreement on the entries of the old prefix is required. -/
theorem merge_copy {p q : Cond L} (h : C.At i q) (hp : k ≤ p.val.base) (hq : k ≤ q.val.base)
    (old : ∃ v : Cond L, q ≤ v ∧ v.val.edges = (C.take i p).val.edges ∧
      v.val.guards = (C.take i p).val.guards) :
    ∃ t ≤ p, t ≤ q ∧ t.val.base = k ∧ t.val.edges = p.val.edges ∪ q.val.edges ∧
      t.val.guards = p.val.guards ∪ q.val.guards := by
  obtain ⟨v,d,e,g⟩ := old
  have b := (C.mono i hq).trans_eq (Series.at_iff.mp h).1
  let u := q.strengthen _ b
  have hu : C.At i u := Series.at_iff.mpr
    ⟨C.narrow le_rfl _,(Series.at_iff.mp h).2⟩
  have a : u ≤ C.take i p := replace_base ((Cond.stronger b).trans d) (C.mono i hp) e g
  obtain ⟨l,m⟩ := Series.paste hu a (hp := hp) (hq := C.thin i k)
  exact ⟨_,m,l.trans (Cond.stronger b),rfl,rfl,rfl⟩

def group (i : I) (Y : Set (Idx κ)) := (fun y => (i,y)) '' Y

theorem insert_group {Y : Set (Idx κ)} (sm : Y.Countable) (h : C.At i q)
    (hp : k ≤ p.val.base) (hq : k ≤ q.val.base)
    (old : ∃ v : Cond L, q ≤ v ∧ v.val.edges = (C.take i p).val.edges ∧
      v.val.guards = (C.take i p).val.guards)
    (allow : ∀ y ∈ Y, D.permits k i y)
    (miss : ∀ y ∈ Y, ∀ b g, (i,b,g) ∈ p.val.guards → L.Miss (L.prior i) q.val i b g y) :
    ∃ t ≤ p, t ≤ q ∧ t.val.base = k ∧ t.val.edges = p.val.edges ∪ q.val.edges ∪ group i Y ∧
      t.val.guards = p.val.guards ∪ q.val.guards := by
  obtain ⟨a,u,v,eq,e,g⟩ := merge_copy h hp hq old
  let t : Cond L := ⟨⟨k,a.val.edges ∪ group i Y,a.val.guards,a.val.es.union (sm.image _),
    a.val.gs,by
      rintro _ (he|⟨y,hy,rfl⟩)
      · exact D.mono eq.ge (a.val.allowed _ he)
      exact allow y hy⟩⟩
  have prior : L.prior i t.val a.val := by
    refine L.prior_iff.mpr ⟨eq.ge,fun j l => ⟨fun _ m => Or.inl m,fun _ _ m => m,?_⟩⟩
    intro y hy n
    obtain ⟨_,_,f⟩ := hy.resolve_left n
    exact (l.ne (congrArg Prod.fst f).symm).elim
  have ta : t ≤ a := by
    refine ⟨eq.ge,fun j => ⟨fun _ m => Or.inl m,fun _ _ m => m,?_⟩⟩
    intro y hy n b d hd
    obtain ⟨z,hz,f⟩ := hy.resolve_left n
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    rw [g] at hd
    have guard := hd.resolve_right fun m => lt_irrefl i ((Series.at_iff.mp h).2.2 _ m)
    rintro lt ok w hw ⟨s,l,r⟩
    exact miss _ hz b d guard lt ok w hw ⟨s,L.trans i l (L.trans i prior (Cond.earlier v i)),r⟩
  exact ⟨t,ta.trans u,ta.trans v,rfl,congrArg (· ∪ group i Y) e,g⟩

variable {f g : Frame M L} {γ c : I}

/-- Earlier entries and the list of prohibitions at a single column.
There is no restriction on the upper conditions or the lower array used
to produce a record. -/
structure Mark (D : Supply κ I K) (G Z : Type u) extends Record D G Z where
  here : Z → Set (Guard κ G)

def atGuard (i : I) (s : Set (I × Idx κ × G)) := {g | (i,g) ∈ s}

omit [LinearOrder I] [WellFoundedLT I] in
theorem atGuard_small (i : I) {s : Set (I × Idx κ × G)} (small : s.Countable) :
    (atGuard i s).Countable := by
  refine (small.image (fun x => x.2)).mono ?_
  exact fun g h => ⟨(i,g),h,rfl⟩

def mark (C : Series D) (i : I) (u : Z → K) (r : Ray L Z) : Mark D G Z where
  initial := pre C i u
  edges z := (C.take i (r z)).val.edges
  guards z := (C.take i (r z)).val.guards
  here z := atGuard i (r z).val.guards

def Mark.query (m : Mark D G Z) (X : Set (I × Idx κ)) (B : Set (Idx κ)) :
    Request D G Z := ⟨m.toRecord,m.here,X,B⟩

def Mark.same (U : Measure κ Z) (m n : Mark D G Z) :=
  ∀ᶠ z in U, m.initial z = n.initial z ∧ m.edges z = n.edges z ∧
    m.guards z = n.guards z ∧ m.here z = n.here z

def Frame.Shows (f : Frame M L) (i : I) (m : Mark D G Z) :=
  (∀ z, (m.here z).Countable) ∧ m.same U (mark C i f.raw f.r)

section
variable {m : Mark D G Z} {X : Set (I × Idx κ)} {B : Set (Idx κ)}

theorem Frame.eligible (a : f.Agree i) (showing : f.Shows i m)
    (h : X ⊆ (C.take i f.p).val.edges) : Eligible M i (m.query X B) (C.take i f.p) := by
  refine ⟨C.at_take _ _,h,_,f.under i,⟨?_,?_⟩,a⟩
  · filter_upwards [showing.2,(f.sync.prior i).below] with z e le
    exact le.trans_eq e.1.symm
  exact showing.2.mono fun z e => ⟨C.take i (f.r z),le_rfl,e.2.1.symm,e.2.2.1.symm⟩

variable {a : Cond L}

theorem Answer.earlier_base (w : Answer M i (m.query X B) a) (h : f.Shows i m) :
    LEq U (base w.w) (pre C i f.raw) :=
  (w.stronger.1.and h.2).mono fun _ e => e.1.trans_eq e.2.1

theorem Answer.earlier_entries (w : Answer M i (m.query X B) a) (h : f.Shows i m) :
    ∀ᶠ z in U, ∃ v : Cond L, w.w z ≤ v ∧
      v.val.edges = (C.take i (f.r z)).val.edges ∧
      v.val.guards = (C.take i (f.r z)).val.guards := by
  filter_upwards [w.stronger.2,h.2] with z e d
  obtain ⟨v,l,u,t⟩ := e
  exact ⟨_,l,u.trans d.2.1,t.trans d.2.2.1⟩
end

section
variable {m : Mark D G Z} {X : Set (I × Idx κ)} {B Y : Set (Idx κ)} {a : Cond L}

namespace Frame
def replace (f : Frame M L) (i : I) (w : Ray L Z) (z : Z) :=
  C.patch i (f.raw z) (base w z)

end Frame

namespace Answer
variable (w : Answer M i (m.query X B) a) (h : f.Shows i m)

include h in
theorem patched : ∀ᶠ z in U, C.part i (f.replace i w.w z) = base w.w z ∧
    f.replace i w.w z ≤ f.raw z ∧ f.replace i w.w z ≤ base w.w z ∧
    ∀ t, t ≤ f.raw z → t ≤ base w.w z → t ≤ f.replace i w.w z := by
  filter_upwards [w.under.1,w.earlier_base h] with z e l
  exact C.law i _ _ (Series.at_iff.mp e).1 l

include h in
theorem can_impose (lp : p ≤ f.p) (la : C.take i p ≤ a) :
    p.val.base ≤ M.read (f.replace i w.w) := by
  exact M.splice i f.raw (base w.w) _ (w.under.1.mono fun _ e => (Series.at_iff.mp e).1)
    (w.earlier_base h) (lp.1.trans f.sync.available)
    (((C.thin i p.val.base).trans la.1).trans w.base_le)

include h in
/-- The new base below the old one extends the base of the answer
and still lies below the master. -/
theorem new_base (lp : p ≤ f.p) (la : C.take i p ≤ a) :
    ∃ d : Z → K, Imposed M (f.replace i w.w) d p.val.base ∧
      LEq U d (base f.r) ∧ LEq U d (base w.w) ∧ LEq U (f.replace i w.w) f.raw := by
  have u := Imposed.impose M (w.can_impose h lp la)
  have l := (w.patched h).mono fun _ e => e.2.1
  exact ⟨_,u,u.monotone f.sync l lp.1,trans u.below
    ((w.patched h).mono fun _ e => e.2.2.1),l⟩

include h in
theorem clear (gt : ℵ_ 1 < κ) (sm : Y.Countable)
    (inB : ∀ y ∈ Y, D.cell y ∈ B) (avoid : ∀ y ∈ Y, y ∉ Ban U i m.here B w.w) :
    ∀ᶠ z in U, ∀ y ∈ Y, ∀ b g, (i,b,g) ∈ (f.r z).val.guards →
      L.Miss (L.prior i) (w.w z).val i b g y := by
  have sz := (mk_le_aleph0_iff.mpr sm.to_subtype).trans_lt (aleph0_lt_aleph_one.trans gt)
  have many := U.complete sz (A := fun y z => ∀ g ∈ m.here z,
    L.Miss (L.prior i) (w.w z).val i g.1 g.2 y.val)
    (fun y => miss_of_not_banned (inB _ y.property) (avoid _ y.property))
  filter_upwards [many,h.2] with z ans eq
  intro y hy b g hg
  exact ans ⟨y,hy⟩ (b,g) (eq.2.2.2.symm ▸
    (show (b,g) ∈ (mark C i f.raw f.r).here z from hg))

end Answer

omit [WellFoundedLT I] in
theorem permits_upper {d : Z → K} (h : LEq U d M.master) (l : M.read d ≤ p.val.base)
    (e : i < γ) : ∀ᶠ z in U, ∀ y, (i,y) ∈ p.val.edges → D.permits (d z) i y := by
  have le := M.compares γ (trans h (.of_forall fun _ => C.thin _ _)) l
  filter_upwards [le] with z hz
  exact fun _ hy => D.mono ((C.thin γ _).trans hz) (C.localizes e (p.val.allowed _ hy))

/-- A move is recorded by the inserted group and the representative
of the answer. These data suffice for computing every later record. -/
structure Change (f g : Frame M L) (i : I) (w : Ray L Z) (Y : Set (Idx κ)) : Prop where
  stronger : f.Ext g
  raw : g.raw = f.replace i w
  lower : LEq U g.r w
  entries : ∀ᶠ z in U, (g.r z).val.edges =
    (f.r z).val.edges ∪ (w z).val.edges ∪ group i Y ∧
    (g.r z).val.guards = (f.r z).val.guards ∪ (w z).val.guards

theorem Answer.change (w : Answer M i (m.query X B) a) (h : f.Shows i m)
    (gt : ℵ_ 1 < κ) (e : i < γ) (lp : p ≤ f.p) (la : C.take i p ≤ a)
    (sm : Y.Countable) (live : ∀ y ∈ Y, (i,y) ∈ p.val.edges)
    (inB : ∀ y ∈ Y, D.cell y ∈ B) (avoid : ∀ y ∈ Y, y ∉ Ban U i m.here B w.w) :
    ∃ g : Frame M L, g.p = p ∧ Change f g i w.w Y := by
  obtain ⟨d,u,d₁,d₂,raw⟩ := w.new_base h lp la
  have master := trans raw f.master
  have ok := permits_upper (p := p) (M := M) (trans u.below master) u.onto.le e
  have : Nonempty (Cond L) := ⟨p⟩
  obtain ⟨t,ht⟩ := select (U := U) (P := fun z (t : Cond L) => t ≤ f.r z ∧ t ≤ w.w z ∧
      t.val.base = d z ∧ t.val.edges = (f.r z).val.edges ∪ (w.w z).val.edges ∪ group i Y ∧
      t.val.guards = (f.r z).val.guards ∪ (w.w z).val.guards) (by
    filter_upwards [w.under.1,d₁,d₂,w.earlier_entries h,ok,w.clear h gt sm inB avoid]
      with z atz l k old hit clear
    exact insert_group sm atz l k old (fun y hy => hit y (live y hy)) clear)
  have eq : ∀ᶠ z in U, base t z = d z := ht.mono fun _ z => z.2.2.1
  have sync : Imposed M (f.replace i w.w) (base t) p.val.base :=
    ⟨(eq.and u.below).mono (fun _ a => a.1.le.trans a.2),
      (M.eq eq).trans u.onto,fun b l k =>
      ((u.greatest b l k).and eq).mono fun _ a => a.1.trans_eq a.2.symm⟩
  exact ⟨⟨p,t,_,master,sync⟩,rfl,⟨lp,ht.mono (fun _ e => e.1),raw⟩,rfl,
    ht.mono (fun _ e => e.2.1),ht.mono (fun _ e => e.2.2.2)⟩

theorem keep_earlier {w : Cond L} (e : C.At i w) (l : p ≤ w)
    (old : ∃ v : Cond L, w ≤ v ∧ v.val.edges = (C.take i q).val.edges ∧
      v.val.guards = (C.take i q).val.guards)
    (edges : p.val.edges = q.val.edges ∪ w.val.edges ∪ group i Y)
    (guards : p.val.guards = q.val.guards ∪ w.val.guards) :
    w.val.edges = (C.take i p).val.edges ∧ w.val.guards = (C.take i p).val.guards := by
  obtain ⟨v,h,b,d⟩ := old
  refine ⟨subset_antisymm (Cond.edges (e.below l)) ?_,
    subset_antisymm (Cond.guards (e.below l)) ?_⟩
  · rintro x ⟨a,c⟩
    rw [edges] at a
    rcases a with (u|u)|⟨y,_,rfl⟩
    · exact Cond.edges h (b.symm ▸ (show x ∈ (C.take i q).val.edges from ⟨u,c⟩))
    · exact u
    exact (lt_irrefl i c).elim
  rintro x ⟨a,c⟩
  rw [guards] at a
  rcases a with u|u
  · exact Cond.guards h (d.symm ▸ (show x ∈ (C.take i q).val.guards from ⟨u,c⟩))
  exact u

variable {w : Answer M i (m.query X B) a}

theorem Change.prefix_entries (d : Change f g i w.w Y) (h : f.Shows i m) :
    ∀ᶠ z in U, (w.w z).val.edges = (C.take i (g.r z)).val.edges ∧
      (w.w z).val.guards = (C.take i (g.r z)).val.guards := by
  filter_upwards [w.under.1,d.lower,w.earlier_entries h,d.entries] with z e l old t
  exact keep_earlier e l old t.1 t.2

/-- The prefix below i remains compatible even after the two copies
of the preparatory coordinate have been synchronized again. -/
theorem Change.agree (d : Change f g i w.w Y) (h : f.Shows i m)
    (le : C.take i g.p ≤ a) : g.Agree i := by
  obtain ⟨t,_,l,u,b⟩ := w.under.sync (C.at_take i g.p)
    (w.reduces _ le (C.at_take i g.p))
  have lt : LEq U (base t) (pre C i g.raw) := by
    rw [d.raw]
    exact ((base_mono l).and (w.patched h)).mono fun _ e => e.1.trans_eq e.2.1.symm
  have base_le := (g.sync.prior i).greatest _ lt b
  refine contact_of t ?_ u
  filter_upwards [d.prefix_entries h,l,base_le] with z e v k
  exact replace_base v k e.1 e.2

theorem Change.inside (d : Change f g i w.w Y) (a₀ : f.Inside)
    (le : C.take i g.p ≤ a) (live : ∀ y ∈ Y, (i,y) ∈ g.p.val.edges) : g.Inside := by
  intro e he
  by_cases old : e ∈ inner U f.r
  · exact Cond.edges d.stronger.1 (a₀ old)
  by_cases recent : e ∈ inner U w.w
  · exact Cond.edges ((C.le_take i _).trans le) (w.cover recent)
  obtain ⟨z,actual,eq,n,r⟩ := (Filter.Eventually.and he (d.entries.and
    ((Ultrafilter.eventually_not.mpr old).and (Ultrafilter.eventually_not.mpr recent)))).exists
  change e ∈ (g.r z).val.edges at actual
  rw [eq.1] at actual
  obtain ⟨y,hy,rfl⟩ := actual.resolve_left (fun m => m.elim n r)
  exact live y hy

theorem Change.group_sub {w : Ray L Z} (d : Change f g i w Y) :
    group i Y ⊆ inner U g.r :=
  fun e h => d.entries.mono fun z a => show e ∈ (g.r z).val.edges from a.1.symm ▸ Or.inr h

theorem Change.tracks {w : Ray L Z} (d : Change f g i w Y) :
    tracked U g.r = tracked U f.r ∪ tracked U w := by
  refine subset_antisymm ?_ (union_subset (track_mono d.stronger.2.1) (track_mono d.lower))
  intro j hj
  rw [mem_union]
  by_contra! n
  obtain ⟨z,h,e,u,v⟩ := (Filter.Eventually.and hj (d.entries.and
    ((Ultrafilter.eventually_not.mpr n.1).and (Ultrafilter.eventually_not.mpr n.2)))).exists
  change j ∈ Prod.fst '' (g.r z).val.guards at h
  rw [e.2,image_union] at h
  exact h.elim u v
end

/-- The limit operation is chosen in the preparatory order. Only
countable chains need a bound. It must be unchanged on tails, commute
with the prefixes and be preserved by restriction to the copy. -/
structure Continuous (M : Copy C U) where
  limit : (ℕ → K) → K
  below : ∀ {s : ℕ → K}, Antitone s → ∀ n, limit s ≤ s n
  tail : ∀ {s : ℕ → K}, Antitone s → ∀ n, limit (fun j => s (n+j)) = limit s
  initial : ∀ {s : ℕ → K}, Antitone s → ∀ i, C.part i (limit s) = limit (fun n => C.part i (s n))
  read : ∀ {s : ℕ → Z → K}, (∀ᶠ z in U, Antitone (fun n => s n z)) →
    ∀ k, (∀ n, k ≤ M.read (s n)) → k ≤ M.read (fun z => limit (fun n => s n z))
  patch : ∀ i j, i < j → ∀ x y, C.part i y = y → y ≤ C.part i x →
    C.part j (C.patch i x y) = C.patch i (C.part j x) y

theorem countable_all {X : Type*} [Countable X] (lt : ℵ₀ < κ)
    {A : X → Z → Prop} (h : ∀ x, ∀ᶠ z in U, A x z) :
    ∀ᶠ z in U, ∀ x, A x z := by
  let S := range (fun x => {z | A x z})
  have small := (mk_le_aleph0_iff.mpr (countable_range (fun x => {z | A x z})).to_subtype).trans_lt lt
  have m : ∀ s : S, ∀ᶠ z in U, z ∈ s.val := by
    rintro ⟨_,x,rfl⟩
    exact h x
  filter_upwards [U.complete small m] with z hz
  exact fun x => hz ⟨_,mem_range_self x⟩

theorem countable_some {X : Type*} [Countable X] (lt : ℵ₀ < κ)
    {A : X → Z → Prop} (h : ∀ᶠ z in U, ∃ x, A x z) : ∃ x, ∀ᶠ z in U, A x z := by
  by_contra! no
  obtain ⟨z,⟨i,hi⟩,bad⟩ := (h.and (countable_all lt no)).exists
  exact bad i hi

theorem anti_ae {P : Type u} [Preorder P] {s : ℕ → Z → P} (lt : ℵ₀ < κ)
    (h : ∀ n, LEq U (s (n+1)) (s n)) : ∀ᶠ z in U, Antitone (fun n => s n z) :=
  (countable_all lt (A := fun n z => s (n+1) z ≤ s n z) h).mono
    fun _ e => antitone_nat_of_succ_le e

theorem union_pull {A : Type u} {P : Z → Set A} {Q : ℕ → Z → Set A} (lt : ℵ₀ < κ)
    (eq : ∀ᶠ z in U, P z = ⋃ n, Q n z) : pull U P = ⋃ n, pull U (Q n) := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro h
    exact countable_some lt (A := fun n z => x ∈ Q n z)
      ((Filter.Eventually.and h eq).mono fun _ e => mem_iUnion.mp (e.2 ▸ e.1))
  rintro ⟨n,h⟩
  exact (Filter.Eventually.and h eq).mono fun _ e => e.2.symm ▸ mem_iUnion.mpr ⟨n,e.1⟩

section
variable {H : Continuous M} {s : ℕ → Frame M L}

def Descending (s : ℕ → Frame M L) := ∀ ⦃n m⦄, n ≤ m → (s n).Ext (s m)

structure Limit (H : Continuous M) (s : ℕ → Frame M L) (f : Frame M L) : Prop where
  seq : Descending s
  stronger : ∀ n, (s n).Ext f
  raw : f.raw = fun z => H.limit (fun n => (s n).raw z)
  entries : f.p.val.edges = ⋃ n, (s n).p.val.edges
  upper : ∀ᶠ z in U, (f.r z).val.edges = ⋃ n, ((s n).r z).val.edges ∧
    (f.r z).val.guards = ⋃ n, ((s n).r z).val.guards

theorem Descending.raw (h : Descending s) (lt : ℵ₀ < κ) :
    ∀ᶠ z in U, Antitone (fun n => (s n).raw z) :=
  anti_ae (s := fun n => (s n).raw) lt fun _ => (h (Nat.le_succ _)).2.2

theorem Descending.rays (h : Descending s) (lt : ℵ₀ < κ) :
    ∀ᶠ z in U, Antitone (fun n => (s n).r z) :=
  anti_ae (s := fun n => (s n).r) lt fun _ => (h (Nat.le_succ _)).2.1

theorem Descending.prepare (H : Continuous M) (h : Descending s) (lt : ℵ₀ < κ) :
    ∃ p : Cond L, (∀ n, p ≤ (s n).p) ∧
      p.val.edges = (⋃ n, (s n).p.val.edges) ∧
      p.val.base ≤ M.read (fun z => H.limit (fun n => (s n).raw z)) := by
  have anti : Antitone (fun n => (s n).p.val.base) := fun _ _ l => (h l).1.1
  obtain ⟨p,l,_,e,_⟩ := Cond.union_chain (fun n => (s n).p)
    (fun _ _ u => (h u).1) (H.below anti)
  exact ⟨p,l,e,H.read (h.raw lt) _ (fun n => (l n).1.trans (s n).sync.available)⟩

theorem Descending.bound (H : Continuous M) (h : Descending s) (lt : ℵ₀ < κ) :
    ∃ f, Limit H s f := by
  obtain ⟨p,lp,ep,le⟩ := h.prepare H lt
  let u := fun z => H.limit (fun n => (s n).raw z)
  let v := M.impose u p.val.base
  have lv : Imposed M u v p.val.base := Imposed.impose M le
  have raw (n) : LEq U u (s n).raw := (h.raw lt).mono fun _ a => H.below a n
  have coord (n) : LEq U v (base (s n).r) :=
    lv.monotone (s n).sync (raw n) (lp n).1
  have : Nonempty (Cond L) := ⟨p⟩
  obtain ⟨r,a⟩ := select (U := U) (P := fun z (q : Cond L) =>
    (∀ n, q ≤ (s n).r z) ∧ q.val.base = v z ∧ q.val.edges = (⋃ n, ((s n).r z).val.edges) ∧
      q.val.guards = (⋃ n, ((s n).r z).val.guards)) (by
    filter_upwards [h.rays lt,countable_all lt (A := fun n z =>
      v z ≤ base (s n).r z) coord] with z anti b
    exact Cond.union_chain (fun n => (s n).r z) anti b)
  have eq : ∀ᶠ z in U, base r z = v z := a.mono fun _ e => e.2.1
  have sync : Imposed M u (base r) p.val.base :=
    ⟨(eq.and lv.below).mono (fun _ e => e.1.le.trans e.2),(M.eq eq).trans lv.onto,
      fun b l k => ((lv.greatest b l k).and eq).mono fun _ e => e.1.trans_eq e.2.symm⟩
  exact ⟨⟨p,r,u,trans (raw 0) (s 0).master,sync⟩,h,fun n => ⟨lp n,
    a.mono (fun _ e => e.1 n),raw n⟩,rfl,ep,a.mono (fun _ e => e.2.2)⟩

theorem Limit.interior (l : Limit H s f) (lt : ℵ₀ < κ) :
    inner U f.r = ⋃ n, inner U (s n).r :=
  union_pull (Q := fun n z => ((s n).r z).val.edges) lt (l.upper.mono fun _ e => e.1)

theorem Limit.tracks (l : Limit H s f) (lt : ℵ₀ < κ) :
    tracked U f.r = ⋃ n, tracked U (s n).r :=
  union_pull (Q := fun n z => Prod.fst '' ((s n).r z).val.guards) lt
    (l.upper.mono fun _ e => by rw [e.2,image_iUnion])

theorem Limit.inside (l : Limit H s f) (lt : ℵ₀ < κ) (h : ∀ n, (s n).Inside) : f.Inside := by
  unfold Frame.Inside
  rw [l.interior lt,l.entries]
  exact iUnion_mono h

def combine (H : Continuous M) (m : ℕ → Mark D G Z) : Mark D G Z where
  initial z := H.limit (fun n => (m n).initial z)
  edges z := ⋃ n, (m n).edges z
  guards z := ⋃ n, (m n).guards z
  here z := ⋃ n, (m n).here z

theorem Limit.stems (l : Limit H s f) (lt : ℵ₀ < κ) (n : ℕ) :
    ∀ᶠ z in U, (f.r z).val.edges = ⋃ j, ((s (n+j)).r z).val.edges ∧
      (f.r z).val.guards = ⋃ j, ((s (n+j)).r z).val.guards := by
  filter_upwards [l.upper,l.seq.rays lt] with z e a
  have shift {X : Type u} {V : ℕ → Set X} (mono : Monotone V) :
      (⋃ j, V j) = ⋃ j, V (n+j) :=
    subset_antisymm (iUnion_subset fun j =>
      (mono (Nat.le_add_left j n)).trans (subset_iUnion (fun j => V (n+j)) j))
      (iUnion_subset fun j => subset_iUnion _ (n+j))
  exact ⟨e.1.trans (shift fun _ _ h => Cond.edges (a h)),
    e.2.trans (shift fun _ _ h => Cond.guards (a h))⟩

theorem Limit.shows (l : Limit H s f) (lt : ℵ₀ < κ) (n : ℕ) (m : ℕ → Mark D G Z)
    (h : ∀ j, (s (n+j)).Shows i (m j)) : f.Shows i (combine H m) := by
  refine ⟨fun z => countable_iUnion (fun j => (h j).1 z),?_⟩
  have together := countable_all (U := U) lt (A := fun j z =>
    (m j).initial z = C.part i ((s (n+j)).raw z) ∧
    (m j).edges z = (C.take i ((s (n+j)).r z)).val.edges ∧
    (m j).guards z = (C.take i ((s (n+j)).r z)).val.guards ∧
    (m j).here z = atGuard i ((s (n+j)).r z).val.guards) (fun j => (h j).2)
  filter_upwards [l.seq.raw lt,l.stems lt n,together] with z a e t
  refine ⟨?_,?_,?_,?_⟩
  · change H.limit (fun j => (m j).initial z) = C.part i (f.raw z)
    rw [l.raw,H.initial a]
    exact (congrArg H.limit (funext fun j => (t j).1)).trans
      (H.tail (fun _ _ h => C.mono i (a h)) n)
  · ext x
    change x ∈ (⋃ j, (m j).edges z) ↔ x ∈ (f.r z).val.edges ∧ x.1 < i
    rw [e.1,mem_iUnion,mem_iUnion]
    simp only [fun j => (t j).2.1,Series.take,mem_ofPred_eq,exists_and_right]
  · ext x
    change x ∈ (⋃ j, (m j).guards z) ↔ x ∈ (f.r z).val.guards ∧ x.1 < i
    rw [e.2,mem_iUnion,mem_iUnion]
    simp only [fun j => (t j).2.2.1,Series.take,mem_ofPred_eq,exists_and_right]
  ext x
  change x ∈ (⋃ j, (m j).here z) ↔ (i,x) ∈ (f.r z).val.guards
  rw [e.2,mem_iUnion,mem_iUnion]
  exact exists_congr fun j => by rw [(t j).2.2.2]; rfl
end

variable {m : Mark D G Z} {X : Set (I × Idx κ)} {B Y : Set (Idx κ)} {a : Cond L}

def current (m : Mark D G Z) (w : Ray L Z) : Mark D G Z where
  initial := base w
  edges z := (w z).val.edges
  guards z := (w z).val.guards
  here := m.here

def later (C : Series D) (n : Mark D G Z) (i : I) (w : Ray L Z)
    (Y : Set (Idx κ)) : Mark D G Z where
  initial z := C.patch i (n.initial z) (base w z)
  edges z := n.edges z ∪ (w z).val.edges ∪ group i Y
  guards z := n.guards z ∪ (w z).val.guards
  here := n.here

namespace Change
variable {w : Answer M i (m.query X B) a}

theorem new_guard (d : Change f g i w.w Y) (l : i ≤ j) :
    ∀ᶠ z in U, atGuard j (g.r z).val.guards = atGuard j (f.r z).val.guards := by
  filter_upwards [d.entries,w.under.1] with z e h
  ext v
  change (j,v) ∈ (g.r z).val.guards ↔ (j,v) ∈ (f.r z).val.guards
  rw [e.2]
  exact ⟨fun x => x.resolve_right fun hv => ((Series.at_iff.mp h).2.2 (j,v) hv).not_ge l,Or.inl⟩

theorem tracks_before (d : Change f g i w.w Y) (h : f.Shows i m)
    (l : j < i) (t : j ∈ tracked U g.r) : j ∈ tracked U w.w := by
  refine (Filter.Eventually.and t (d.prefix_entries h)).mono ?_
  rintro z ⟨⟨v,hv,rfl⟩,_,eq⟩
  exact ⟨v,eq.symm ▸ (show v ∈ (C.take i (g.r z)).val.guards from ⟨hv,l⟩),rfl⟩

theorem tracks_after (d : Change f g i w.w Y) (l : i ≤ j)
    (t : j ∈ tracked U g.r) : j ∈ tracked U f.r := by
  rw [d.tracks] at t
  refine t.resolve_right fun e => ?_
  obtain ⟨z,⟨v,hv,eq⟩,at'⟩ := (Filter.Eventually.and e w.under.1).exists
  exact (((Series.at_iff.mp at').2.2 v hv).not_ge (eq.symm ▸ l))

theorem earlier_mark (d : Change f g i w.w Y) (h : f.Shows i m) (l : j < i) :
    g.Shows j (mark C j (base w.w) w.w) := by
  refine ⟨fun z => atGuard_small _ (w.w z).val.gs,?_⟩
  filter_upwards [d.prefix_entries h,w.patched h] with z e u
  have base_eq : C.part i (g.raw z) = base w.w z := d.raw.symm ▸ u.1
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg (C.part j) base_eq.symm).trans (C.narrow l.le _)
  · ext v
    change v ∈ (w.w z).val.edges ∧ v.1 < j ↔ v ∈ (g.r z).val.edges ∧ v.1 < j
    rw [e.1]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans l⟩,a.2⟩⟩
  · ext v
    change v ∈ (w.w z).val.guards ∧ v.1 < j ↔ v ∈ (g.r z).val.guards ∧ v.1 < j
    rw [e.2]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans l⟩,a.2⟩⟩
  ext v
  change (j,v) ∈ (w.w z).val.guards ↔ (j,v) ∈ (g.r z).val.guards
  rw [e.2]
  exact ⟨fun a => a.1,fun a => ⟨a,l⟩⟩

theorem current_mark (d : Change f g i w.w Y) (h : f.Shows i m) :
    g.Shows i (current m w.w) := by
  refine ⟨h.1,?_⟩
  filter_upwards [d.prefix_entries h,w.patched h,d.new_guard le_rfl,h.2] with z e u eq v
  have base_eq : C.part i (g.raw z) = base w.w z := d.raw.symm ▸ u.1
  exact ⟨base_eq.symm,e.1,e.2,v.2.2.2.trans eq.symm⟩

theorem later_mark (H : Continuous M) (d : Change f g i w.w Y) (h : f.Shows i m)
    (l : i < j) {n : Mark D G Z} (a : f.Shows j n) :
    g.Shows j (later C n i w.w Y) := by
  refine ⟨a.1,?_⟩
  filter_upwards [d.entries,w.under.1,w.earlier_base h,d.new_guard l.le,a.2]
    with z e t u eq v
  refine ⟨?_,?_,?_,v.2.2.2.trans eq.symm⟩
  · change C.patch i (n.initial z) _ = C.part j (g.raw z)
    rw [d.raw,v.1]
    exact (H.patch i j l _ _ (Series.at_iff.mp t).1 u).symm
  · ext b
    change b ∈ n.edges z ∪ (w.w z).val.edges ∪ group i Y ↔ b ∈ (g.r z).val.edges ∧ b.1 < j
    rw [e.1,v.2.1]
    constructor
    · rintro ((x|x)|⟨y,hy,rfl⟩)
      · exact ⟨Or.inl (Or.inl x.1),x.2⟩
      · exact ⟨Or.inl (Or.inr x),((Series.at_iff.mp t).2.1 b x).trans l⟩
      exact ⟨Or.inr ⟨y,hy,rfl⟩,l⟩
    rintro ⟨((x|x)|x),r⟩
    · exact Or.inl (Or.inl ⟨x,r⟩)
    · exact Or.inl (Or.inr x)
    exact Or.inr x
  ext b
  change b ∈ n.guards z ∪ (w.w z).val.guards ↔ b ∈ (g.r z).val.guards ∧ b.1 < j
  rw [e.2,v.2.2.1]
  exact ⟨fun x => x.elim (fun m => ⟨Or.inl m.1,m.2⟩)
    (fun m => ⟨Or.inr m,((Series.at_iff.mp t).2.2 b m).trans l⟩),
    fun x => x.1.imp (fun m => ⟨m,x.2⟩) id⟩

end Change

end BAOmega2.Lift
