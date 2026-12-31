module

public import BAOmega2.Compare

@[expose] public section

/-! # The master condition and its restrictions -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Network
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation
variable {N : Type u} {S : Shape N} {A B : Set N} {i j : N} {F : Rules S} {p q r t : Word S}
open Lift
variable {I Z : Type u} [LinearOrder I] {κ : Cardinal.{u}} {U : Measure κ Z}
variable {E : Filtration S I} {v w : Z → Force F} {x y : Force F}

/-- A closed set of coordinates at each index of the measure. Decoding
the restriction of any word family yields a constant word almost
everywhere. The order is tested on just these coordinates. -/
structure Encoding (F : Rules S) (E : Filtration S I) (U : Measure κ Z) where
  keys : Z → Set N
  closed : ∀ z, S.Closed (keys z)
  up : Z → Force F → Force F
  down : Z → Force F → Force F
  back : ∀ x, ∀ᶠ z in U, down z (up z x) = x
  localizes : ∀ v : Z → Force F, ∃ y, ∀ᶠ z in U, down z (v z) = y
  order : ∀ v w : Z → Force F,
    (∀ᶠ z in U, down z (v z) ≤ down z (w z)) ↔
    ∀ᶠ z in U, Force.cut (keys z) (v z) ≤ Force.cut (keys z) (w z)
  part : ∀ i (v : Z → Force F), ∀ᶠ z in U,
    down z (Force.cut (E.seg i) (v z)) = Force.cut (E.seg i) (down z (v z))
  depends : ∀ z v, down z (Force.cut (keys z) v) = down z v

namespace Encoding
variable (e : Encoding F E U)

def read (v : Z → Force F) := Classical.choose (e.localizes v)

theorem exact_read (v) : ∀ᶠ z in U, e.down z (v z) = e.read v :=
  Classical.choose_spec (e.localizes v)

theorem read_eq (h : ∀ᶠ z in U, e.down z (v z) = x) : e.read v = x := by
  obtain ⟨_,a,b⟩ := ((e.exact_read v).and h).exists
  exact a.symm.trans b

theorem congr (h : ∀ᶠ z in U, v z = w z) : e.read v = e.read w :=
  e.read_eq ((h.and (e.exact_read w)).mono fun _ a => a.1.symm ▸ a.2)

theorem read_le : e.read v ≤ e.read w ↔
    ∀ᶠ z in U, Force.cut (e.keys z) (v z) ≤ Force.cut (e.keys z) (w z) := by
  rw [← e.order]
  constructor
  · intro h
    filter_upwards [e.exact_read v,e.exact_read w] with z a b
    rw [a,b]
    exact h
  intro h
  obtain ⟨z,a,b,c⟩ := (h.and ((e.exact_read v).and (e.exact_read w))).exists
  rw [b,c] at a
  exact a

theorem mono (h : LEq U v w) : e.read v ≤ e.read w :=
  e.read_le.mpr (h.mono fun z a => Force.cut_mono (e.closed z) a)

theorem restrict (i) (v : Z → Force F) :
    e.read (fun z => Force.cut (E.seg i) (v z)) = Force.cut (E.seg i) (e.read v) :=
  e.read_eq (((e.part i v).and (e.exact_read v)).mono fun _ a =>
    a.1.trans (congrArg _ a.2))

def write (x : Force F) (z : Z) := Force.cut (e.keys z) (e.up z x)

theorem supported (x : Force F) (z : Z) :
    Force.cut (e.keys z) (e.write x z) = e.write x z :=
  Force.narrow Subset.rfl _

theorem read_write (x : Force F) : e.read (e.write x) = x :=
  e.read_eq ((e.back x).mono fun z a => (e.depends z _).trans a)

theorem write_le : (∀ᶠ z in U, e.write x z ≤ Force.cut (e.keys z) (v z)) ↔ x ≤ e.read v := by
  have eq := e.read_le (v := e.write x) (w := v)
  simpa only [e.read_write,e.supported] using eq.symm

theorem le_write : LEq U v (e.write x) ↔ e.read v ≤ x := by
  constructor
  · exact fun h => (e.mono h).trans_eq (e.read_write x)
  intro h
  filter_upwards [e.read_le.mp (h.trans_eq (e.read_write x).symm)] with z b
  exact (Force.le_cut _ _).trans (b.trans_eq (e.supported _ _))

def impose (v : Z → Force F) (x : Force F) (z : Z) :=
  Force.put (e.keys z) (v z) (e.write x z)

theorem imposed (v x z) : Force.cut (e.keys z) (e.impose v x z) = e.write x z :=
  (Force.cut_put _ _ _).trans (e.supported x z)

theorem read_impose (v x) : e.read (e.impose v x) = x := by
  apply e.read_eq
  filter_upwards [e.exact_read (e.write x)] with z h
  rw [← e.depends z (e.impose v x z),e.imposed]
  exact h.trans (e.read_write _)

theorem below (h : x ≤ e.read v) : LEq U (e.impose v x) v :=
  (e.write_le.mpr h).mono fun z b =>
    (Force.put_law _ _ _ (e.supported x z) b).2.1

theorem greatest (a : LEq U w v) (h : e.read w ≤ x) : LEq U w (e.impose v x) :=
  (a.and (e.le_write.mpr h)).mono fun _ u => Force.put_above _ u.1 u.2

theorem past (i : I) (v : Z → Force F) (x : Force F) (h : x ≤ e.read v) :
    LEq U (e.impose (fun z => Force.cut (E.seg i) (v z)) (Force.cut (E.seg i) x))
      (fun z => Force.cut (E.seg i) (e.impose v x z)) := by
  have below := e.below (v := fun z => Force.cut (E.seg i) (v z))
    ((Force.cut_mono (E.closed i) h).trans_eq (e.restrict i v).symm)
  let a z := Force.cut (E.seg i) (e.write x z)
  have r : e.read a = Force.cut (E.seg i) x :=
    (e.restrict i _).trans (congrArg _ (e.read_write x))
  have comp := (e.read_le (v := e.impose (fun z => Force.cut (E.seg i) (v z))
    (Force.cut (E.seg i) x)) (w := a)).mp ((e.read_impose _ _).trans r.symm).le
  filter_upwards [below,comp] with z b c
  change _ ≤ Force.cut (e.keys z) (Force.cut (E.seg i) (e.write x z)) at c
  rw [Force.cut_comm (e.keys z),e.supported] at c
  unfold impose
  rw [Force.cut_mix]
  exact Force.put_above _ b ((Force.le_cut _ _).trans c)

theorem splice (i : I) (u : x ≤ e.read v) (l : x ≤ e.read w) :
    x ≤ e.read (fun z => Force.put (E.seg i) (v z) (w z)) := by
  apply e.write_le.mp
  filter_upwards [e.write_le.mpr u,e.write_le.mpr l] with z a b
  rw [Force.cut_mix]
  exact Force.put_above _ a b

end Encoding

variable {D : Supply κ I (Force F)} {C : Series D}

/-- A master has no entries on the copy. Comparison is required
only for a whole word extending the master. -/
structure Master (e : Encoding F E U) (m : Z → Force F) : Prop where
  top : ∀ x, x ≤ e.read m
  below : ∀ v, LEq U v m → LEq U v (fixed (e.read v))

namespace Encoding
variable {e : Encoding F E U} {m : Z → Force F}

theorem prefix_image (g : Master e m) (i : I) (v : Z → Force F)
    (h : LEq U v (fun z => Force.cut (E.seg i) (m z))) :
    LEq U (fun z => Force.cut (E.seg i) (v z)) (fixed (Force.cut (E.seg i) (e.read v))) := by
  let A := E.seg i
  let r (z) := Force.put A (m z) (Force.cut A (v z))
  have eq (z) : Force.cut A (r z) = Force.cut A (v z) :=
    (Force.cut_put _ _ _).trans (Force.narrow Subset.rfl _)
  have b : LEq U r m := h.mono fun z a => (Force.put_law _ _ _ (Force.narrow Subset.rfl _)
    ((Force.cut_mono (E.closed i) a).trans_eq (Force.narrow Subset.rfl _))).2.1
  have l : Force.cut A (e.read r) = Force.cut A (e.read v) :=
    (e.restrict i r).symm.trans ((e.congr (.of_forall eq)).trans (e.restrict i v))
  exact (g.below r b).mono fun z a =>
    (eq z).symm.le.trans ((Force.cut_mono (E.closed i) a).trans_eq l)

def copy (g : Master e m) (u : C.toCuts = E.cuts F) : Copy C U where
  master := m
  read := e.read
  eq := e.congr
  mono := e.mono
  top := g.top
  cut i a := by unfold pre; rw [u]; exact e.restrict i a
  image i a h := by
    unfold pre at h ⊢
    rw [u] at h ⊢
    exact prefix_image g i a h
  impose := e.impose
  lift v k h := ⟨e.below h,e.read_impose v k,fun _ => e.greatest⟩
  past i a k h := by unfold pre; rw [u]; exact e.past i a k h
  splice i a b k _ _ x y := by rw [u]; exact e.splice i x y

theorem read_limit (e : Encoding F E U) (lt : ℵ₀ < κ) {s : ℕ → Z → Force F}
    (h : ∀ᶠ z in U, Antitone (fun n => s n z)) (x : Force F)
    (l : ∀ n, x ≤ e.read (s n)) : x ≤ e.read (fun z => Force.limit (fun n => s n z)) := by
  apply e.write_le.mp
  filter_upwards [h,countable_all lt (A := fun n z => e.write x z ≤
    Force.cut (e.keys z) (s n z)) (fun n => e.write_le.mpr (l n))] with z a b
  rw [Force.limit_cut (e.closed z) a]
  exact Force.le_limit ((Force.cut_mono (e.closed z)).comp_antitone a) b

def continuous (g : Master e m) (u : C.toCuts = E.cuts F) (lt : ℵ₀ < κ) :
    Continuous (copy g u) where
  limit := Force.limit
  below := Force.limit_le
  tail := Force.limit_tail
  initial a i := by rw [u]; exact Force.limit_cut (E.closed i) a
  read := e.read_limit lt
  patch i j l x y _ _ := by rw [u]; exact Force.past (E.mono l.le) x y

end Encoding

end BAOmega2.Network

namespace BAOmega2.MasterRow
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network Row
variable {κ : Cardinal.{u}} {N I : Type u} [LinearOrder I] {S : Shape N} {F : Rules S}
variable {T : Layout S I κ} {i j : I} {n : N} {p q r v : Word S} {k l : Force F}

section
variable {x y b : Idx κ} {g : Row.Guard κ}
open Row.Reading Prepare Lift
variable {D : Prepare.Codes T} {c : Chart S κ}
variable {Z : Type u} {U : Measure κ Z} {e : Encoding F T.toFiltration U} {f w m : Z → Force F}

def past (T : Layout S I κ) (i : I) := insert (T.node i) (S.mem (T.node i))

theorem closed (T : Layout S I κ) (i : I) : S.Closed (past T i) := by
  rintro _ (rfl|a)
  · exact subset_insert _ _
  exact (S.trans a).trans (subset_insert _ _)

theorem through (T : Layout S I κ) (i : I) : T.through i ⊆ past T i :=
  fun _ h => Or.inr h.2

/-- The old background and the duplicate of the top through i are
available on the upper background through i. -/
structure Place (e : Encoding F T.toFiltration U) : Prop where
  inside : ∀ᶠ z in U, e.keys z ⊆ T.back
  old : ∀ f, ∀ᶠ z in U, F.On T.back (f z).val (e.read f).val
  fixed : ∀ p, F.On T.back (e.read (Lift.fixed p)).val p.val
  part : ∀ i f, e.read (fun z => Force.cut (T.through i) (f z)) =
    Force.cut (past T i) (e.read f)

namespace Place
variable (P : Place e)
include P

theorem lower (h : ∀ᶠ z in U, F.On (T.through i) (f z).val (w z).val) :
    F.On (past T i) (e.read f).val (e.read w).val := by
  have u : LEq U (fun z => Force.cut (T.through i) (f z))
      (fun z => Force.cut (T.through i) (w z)) :=
    h.mono fun _ a => (Force.cut_iff (T.through_closed i)).mpr a
  have a := e.mono u
  rw [P.part,P.part] at a
  exact (Force.cut_iff (closed T i)).mp a

theorem lower_fixed (h : ∀ᶠ z in U, F.On (T.through i) (f z).val k.val) :
    F.On (T.through i) (e.read f).val k.val :=
  ((P.lower (w := Lift.fixed k) h).mono (through T i)).trans
    ((P.fixed k).mono inter_subset_left) (T.through_closed i)

theorem lower_write (h : ∀ᶠ z in U, F.On (T.through i) (f z).val (e.write k z).val) :
    F.On (past T i) (e.read f).val k.val := by
  have a := P.lower h
  rw [e.read_write] at a
  exact a

omit P in
theorem written (e : Encoding F T.toFiltration U) (f : Z → Force F) (i : I) :
    ∀ᶠ z in U, F.On (T.through i) (f z).val (e.write (e.read f) z).val :=
  (e.le_write.mpr (le_refl (e.read f))).mono fun _ a => Force.within a _

theorem top (bg : ∀ᶠ z in U, ∀ n ∈ T.back, (m z).val.get n = none)
    (k : Force F) : k ≤ e.read m := by
  apply e.write_le.mp
  filter_upwards [P.inside,bg] with z h b
  intro n
  apply F.off
  by_cases hn : n ∈ e.keys z
  · exact (Word.get_trim hn _).trans (b _ (h hn))
  exact Word.get_out hn _

end Place

variable {P : Place e} {H : D.Evaluates F}

theorem reflect_activates (P : Place e) (H : D.Evaluates F)
    (f : Z → Force F) (i : I) (x : Idx κ) :
    ∀ᶠ z in U, (D.eval F i (f z).val).holds x ↔ (D.eval F i (e.read f).val).holds x := by
  by_cases a : (D.eval F i (e.read f).val).holds x
  · exact (P.old f).mono fun _ b => iff_of_true
      (H.reading.monotone i _ _ (b.mono inter_subset_left) x a) a
  have no : ¬∀ᶠ z in U, (D.eval F i (f z).val).holds x :=
    fun t => a ((D.holds _ _ _ _).mpr (P.lower_fixed (k := ⟨(D.key i x).val⟩) (t.mono fun _ b => (D.holds _ _ _ _).mp b)))
  exact (Ultrafilter.eventually_not.mpr no).mono fun _ b => iff_of_false b a

theorem reflect_hits (P : Place e) (H : D.Evaluates F) (hi : κ.IsInaccessible)
    (f : Z → Force F) (i : I) (p : Term κ) :
    ∀ᶠ z in U, ∀ y, (D.eval F i (f z).val).Hit p y ↔ (D.eval F i (e.read f).val).Hit p y := by
  have one (t : pos p) : ∀ᶠ z in U, ∀ x ∈ t.val.2,
      (D.eval F i (f z).val).holds x ↔ (D.eval F i (e.read f).val).holds x := by
    have h (x : t.val.2) := reflect_activates P H f i x
    exact (countable_all hi.aleph0_lt h).mono fun _ a x hx => a ⟨x,hx⟩
  filter_upwards [U.complete (few_pos hi.isRegular p) one] with z h
  intro y
  exact ⟨fun ⟨t,m,u⟩ => ⟨t,m,fun x a => (h ⟨(y,t),m⟩ x a).mp (u _ a)⟩,
    fun ⟨t,m,u⟩ => ⟨t,m,fun x a => (h ⟨(y,t),m⟩ x a).mpr (u _ a)⟩⟩

theorem live_mono (H : D.Evaluates F) (a : F.On (past T i) l.val k.val)
    (b : Live D k i y) : Live D l i y :=
  (H.reading.rule.mp (a (Or.inl rfl)) l.val (Rules.prior.refl _ _ _)).hit _
    (H.reading.hit (i := i) (a.prior (subset_insert _ _)) b)
end

section
variable {x y : Idx κ} {g : Row.Guard κ}
open Row.Reading Prepare Lift
variable {D : Prepare.Codes T} {c : Chart S κ}
variable {Z : Type u} {U : Measure κ Z} {e : Encoding F T.toFiltration U} {f w m : Z → Force F}
variable {P : Place e} {H : D.Evaluates F}

structure Window (U : Measure κ Z) (X : Type u) where
  seen : Z → Set X
  normal : IsNormalFineFor U seen
  small : ∀ z, #(seen z) < κ

structure Lists (F : Rules S) (I : Type u) (U : Measure κ Z) where
  cols : Window U I
  pairs : Window U (Force F × Idx κ)
  guards : Window U (Row.Guard κ)

namespace Lists
variable (A : Lists F I U) (e : Encoding F T.toFiltration U) (D : Prepare.Codes T)

def tag (z : Z) (i : I) (a : Force F × Idx κ) : Tag κ :=
  (a.2,{D.index i (e.write a.1 z).val})

def entry (z : Z) (i : I) : Entry κ where
  pos := tag e D z i '' {a ∈ A.pairs.seen z | Live D a.1 i a.2}
  neg := A.guards.seen z
  few := mk_image_le.trans_lt ((mk_le_mk_of_subset (sep_subset _ _)).trans_lt
    (A.pairs.small z))
  small := A.guards.small z

def term (z : Z) (i : I) : Term κ :=
  if i ∈ A.cols.seen z then some (A.entry e D z i) else none

structure Builds (m : Z → Force F) : Prop where
  back : ∀ z, ∀ n ∈ T.back, (m z).val.get n = none
  front : ∀ z i, T.get (m z).val i = A.term e D z i

theorem build : ∃ m, A.Builds e D m := by
  have sm (z) : #{i | A.term e D z i ≠ none} < κ :=
    (mk_le_mk_of_subset (show {i | A.term e D z i ≠ none} ⊆ A.cols.seen z from
      fun _ h => by_contra fun a => h (ite_eq_right a))).trans_lt (A.cols.small z)
  choose p back front using fun z => T.assemble (Word.zero S) _ (sm z)
  exact ⟨fun z => ⟨p z⟩,back,front⟩

variable {A e D}

namespace Builds
variable (b : A.Builds e D m)
include b

theorem column (i : I) : ∀ᶠ z in U, T.get (m z).val i = some (A.entry e D z i) :=
  (A.cols.normal.fine i).mono fun z h => (b.front z i).trans (ite_eq_left h)

theorem hit_iff (i : I) (f : Z → Force F) :
    ∀ᶠ z in U, ∀ y, (D.eval F i (f z).val).Hit (T.get (m z).val i) y ↔
      ∃ k : Force F, (k,y) ∈ A.pairs.seen z ∧ Live D k i y ∧
        F.On (T.through i) (f z).val (e.write k z).val := by
  filter_upwards [b.column i] with z h
  rw [h]
  intro y
  constructor
  · rintro ⟨t,⟨⟨k,x⟩,⟨a,u⟩,eq⟩,r⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨k,a,u,(D.active _ _ _ _).mp (r _ (Finset.mem_singleton_self _))⟩
  rintro ⟨k,a,u,l⟩
  exact ⟨_,⟨(k,y),⟨a,u⟩,rfl⟩,fun x hx => (Finset.mem_singleton.mp hx).symm ▸
    (D.active _ _ _ _).mpr l⟩

end Builds

end Lists

variable {A : Lists F I U}

namespace Lists.Builds
variable (b : A.Builds e D m)
include b

theorem supplies (hi : κ.IsInaccessible) (f : Z → Force F) (i : I) :
    ∀ᶠ z in U, ∀ y, Live D (e.read f) i y →
      (D.eval F i (f z).val).Hit (T.get (m z).val i) y := by
  let s := Prod.fst '' pos (T.get (e.read f).val i)
  have size : #s < κ := mk_image_le.trans_lt (few_pos hi.isRegular _)
  have one (y : s) := A.pairs.normal.fine (e.read f,y.val)
  filter_upwards [b.hit_iff i f,Place.written e f i,U.complete size one] with z h l a
  exact fun y u => (h y).mpr ⟨_,a ⟨y,Test.Hit.bound u⟩,u,l⟩

/-- A hypothetical extra positive output comes with a pair in the
normal list. Press down the pair once, then read its background test. -/
theorem reflects (P : Place e) (H : D.Evaluates F) (f : Z → Force F) (i : I) :
    ∀ᶠ z in U, ∀ y, (D.eval F i (f z).val).Hit (T.get (m z).val i) y →
      Live D (e.read f) i y := by
  by_contra! no
  let R (a : Force F × Idx κ) (z : Z) :=
    Live D a.1 i a.2 ∧ F.On (T.through i) (f z).val (e.write a.1 z).val ∧
      ¬Live D (e.read f) i a.2
  have bad : ∀ᶠ z in U, ∃ a ∈ A.pairs.seen z, R a z := by
    filter_upwards [b.hit_iff i f,no] with z h n
    obtain ⟨y,u,v⟩ := n
    obtain ⟨k,w,x,a⟩ := (h y).mp u
    exact ⟨(k,y),w,x,a,v⟩
  obtain ⟨⟨k,y⟩,t⟩ := A.pairs.normal.press R bad
  obtain ⟨_,x,_,n⟩ := t.exists
  exact n (live_mono H (P.lower_write (k := k) (t.mono fun _ a => a.2.1)) x)

theorem same (P : Place e) (H : D.Evaluates F) (hi : κ.IsInaccessible)
    (f : Z → Force F) (i : I) :
    ∀ᶠ z in U, (D.eval F i (f z).val).Le (T.get (m z).val i)
      (T.get (e.read f).val i) := by
  have size := few_neg hi.isRegular (T.get (e.read f).val i)
  have all := U.complete size (fun t => A.guards.normal.fine t.val)
  filter_upwards [b.column i,b.supplies hi f i,b.reflects P H f i,all,
    reflect_hits P H hi f i (T.get (e.read f).val i)] with z a p q l t
  apply Test.Le.mono
  · rw [a]
    exact fun g m => l ⟨g,m⟩
  · simp [a]
  exact fun y => ⟨fun u => (t y).mpr (q _ u),fun h => p y ((t y).mp h)⟩

end Lists.Builds
end

variable {x y b : Idx κ} {g : Row.Guard κ}
open Row.Reading Prepare Lift
variable {D : Prepare.Codes T} {c : Chart S κ}
variable {Z : Type u} {U : Measure κ Z} {e : Encoding F T.toFiltration U} {f w m : Z → Force F}
variable {P : Place e} {H : D.Evaluates F}

section
variable {A : Lists F I U}

theorem everywhere (sm : ∀ p : Word S, #p.supp < κ)
    {B : Set N} {p : Word S}
    (h : ∀ n ∈ B, ∀ᶠ z in U, F.check n (f z).val p) :
    ∀ᶠ z in U, F.On B (f z).val p := by
  have r (n : p.supp) : ∀ᶠ z in U, n.val ∈ B → F.check n.val (f z).val p := by
    by_cases a : n.val ∈ B
    · exact (h _ a).mono fun _ u _ => u
    exact .of_forall fun _ e => (a e).elim
  filter_upwards [U.complete (sm _) r] with z a
  intro n t
  by_cases m : n ∈ p.supp
  · exact a ⟨_,m⟩ t
  exact F.off (not_not.mp m)

def Checks (e : Encoding F T.toFiltration U) (m : Z → Force F) (i : I) :=
  ∀ f : Z → Force F, (∀ᶠ z in U, F.On (past T i) (f z).val (m z).val) →
    ∀ᶠ z in U, F.check (T.node i) (f z).val (e.read f).val

theorem earlier (P : Place e) (sm : ∀ p : Word S, #p.supp < κ)
    (ih : ∀ j < i, Checks e m j)
    (a : ∀ᶠ z in U, Before T F i (w z).val (m z).val) :
    ∀ᶠ z in U, Before T F i (w z).val (e.read w).val := by
  have all : ∀ᶠ z in U, F.On (S.mem (T.node i)) (w z).val (e.read w).val := by
    refine everywhere sm ?_
    intro n u
    rcases T.split n with b|⟨j,rfl⟩
    · exact (P.old w).mono fun _ p => p b
    apply ih _ ((T.earlier j i).mp u) w
    exact a.mono fun _ h => h.on.mono (insert_subset u (S.trans u))
  exact all.mono fun _ u => Rules.prior.of_on u

theorem check_at (b : A.Builds e D m) (P : Place e) (H : D.Evaluates F)
    (hi : κ.IsInaccessible) (sm : ∀ p : Word S, #p.supp < κ)
    (ih : ∀ j < i, Checks e m j) : Checks e m i := by
  intro f h
  by_contra! bad
  have ex : ∀ᶠ z in U, ∃ w : Force F, Before T F i w.val (f z).val ∧
      ¬(D.eval F i w.val).Le (T.get (f z).val i) (T.get (e.read f).val i) := by
    filter_upwards [bad] with z q
    rw [H.reading.rule] at q
    push Not at q
    obtain ⟨v,a,u⟩ := q
    exact ⟨⟨v⟩,a,u⟩
  have : Nonempty (Force F) := ⟨⊤⟩
  obtain ⟨w,u⟩ := Lift.select ex
  have pre : ∀ᶠ z in U, Before T F i (w z).val (m z).val :=
    (u.and h).mono fun _ a => a.1.1.trans (a.2.prior (subset_insert _ _))
  have le := P.lower (f := w) (w := f) (i := i)
    (u.mono fun _ a => (prior_iff.mp a.1).1)
  obtain ⟨z,l,⟨a,no⟩,order,q⟩ := (h.and (u.and
    ((b.same P H hi w i).and (earlier P sm ih pre)))).exists
  apply no
  apply (D.eval F i (w z).val).cell.trans
  · exact H.reading.rule.mp (l (Or.inl rfl)) _ a
  exact (D.eval F i (w z).val).cell.trans order
    (H.reading.rule.mp (le (Or.inl rfl)) _ q)
end

variable [WellFoundedLT I] {L : Type u} {θ : Cardinal.{u}}

theorem master (A : Lists F I U) (P : Place e) (H : D.Evaluates F)
    (hi : κ.IsInaccessible) (sm : ∀ p : Word S, #p.supp < κ) :
    ∃ m, Master e m := by
  obtain ⟨m,b⟩ := A.build e D
  have all (i : I) : Checks e m i := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact check_at b P H hi sm ih
  refine ⟨m,P.top (.of_forall b.back),?_⟩
  intro f h
  suffices ∀ᶠ z in U, F.On univ (f z).val (e.read f).val from
    this.mono fun _ a n => a (mem_univ n)
  apply everywhere sm
  intro n _
  rcases T.split n with u|⟨i,rfl⟩
  · exact (P.old f).mono fun _ q => q u
  exact all i f (h.mono fun _ a => Force.within a _)

end BAOmega2.MasterRow

namespace BAOmega2.Reflect
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network
variable {N : Type u} {S : Shape N} {A B : Set N} {i j : N} {F : Rules S} {p q r t : Word S}
open Lift
variable {I Z : Type u} [LinearOrder I] {κ : Cardinal.{u}} {U : Measure κ Z}
variable {E : Filtration S I} {v w : Z → Word S}

/-- The support and position calculations required to read a local copy.
No comparison of conditions is included here. -/
structure Frame (S : Shape N) (U : Measure κ Z) where
  keys : Z → Set N
  closed : ∀ z, S.Closed (keys z)
  atKey : Z → N → N
  down : Z → Word S → Word S
  depends : ∀ z p, down z (p.trim (keys z)) = down z p
  represented : ∀ p, ∃ v : Z → Word S, ∀ᶠ z in U, down z (v z) = p
  constant : ∀ v : Z → Word S, ∃ p, ∀ᶠ z in U, down z (v z) = p
  covers : ∀ v : Z → Word S, ∀ᶠ z in U,
    keys z ∩ (v z).supp ⊆ atKey z '' (down z (v z)).supp
  here : ∀ i, ∀ᶠ z in U, atKey z i ∈ keys z
  before : ∀ i j, ∀ᶠ z in U, atKey z j ∈ S.mem (atKey z i) ↔ j ∈ S.mem i

namespace Frame
section
variable (d : Frame S U)

def Reads (v : Z → Word S) (p : Word S) :=
  ∀ᶠ z in U, d.down z (v z) = p

def Agrees (F : Rules S) :=
  ∀ i, ∀ᶠ z in U, ∀ a b c : Word S,
    (F.cell (d.atKey z i) a).le (b.get (d.atKey z i)) (c.get (d.atKey z i)) ↔
      (F.cell i (d.down z a)).le ((d.down z b).get i) ((d.down z c).get i)

def Same (F : Rules S) (i : N) :=
  ∀ ⦃v w p q⦄, d.Reads v p → d.Reads w q →
    (F.check i p q ↔ ∀ᶠ z in U, F.check (d.atKey z i) (v z) (w z))

structure Fits (A : Set N) (B : Z → Set N) : Prop where
  sub : ∀ᶠ z in U, B z ⊆ d.keys z
  mem : ∀ j, ∀ᶠ z in U, d.atKey z j ∈ B z ↔ j ∈ A

theorem memory (i) : d.Fits (S.mem i) (fun z => S.mem (d.atKey z i)) :=
  ⟨(d.here i).mono fun z h => d.closed z h,d.before i⟩

theorem whole : d.Fits univ d.keys :=
  ⟨.of_forall fun _ => Subset.rfl, fun j =>
    (d.here j).mono fun _ h => iff_of_true h (mem_univ _)⟩
end

variable {d : Frame S U}

theorem on_iff {B : Z → Set N} (b : d.Fits A B)
    (sm : ∀ p : Word S, #p.supp < κ)
    (same : ∀ j ∈ A, d.Same F j) (x : d.Reads v p) (y : d.Reads w q) :
    F.On A p q ↔ ∀ᶠ z in U, F.On (B z) (v z) (w z) := by
  constructor
  · intro h
    have ck (j : q.supp) : ∀ᶠ z in U, d.atKey z j.val ∈ B z →
        F.check (d.atKey z j.val) (v z) (w z) := by
      by_cases a : j.val ∈ A
      · exact ((same _ a x y).mp (h a)).mono fun _ g _ => g
      exact (b.mem j.val).mono fun _ l m => (a (l.mp m)).elim
    filter_upwards [U.complete (sm q) ck,d.covers w,b.sub,y] with z c l a e
    rw [e] at l
    intro i m
    by_cases u : i ∈ (w z).supp
    · obtain ⟨j,hj,rfl⟩ := l ⟨a m,u⟩
      exact c ⟨j,hj⟩ m
    exact F.off (not_not.mp u)
  intro h j a
  exact (same j a x y).mpr ((h.and (b.mem j)).mono fun _ r => r.1 (r.2.mpr a))

theorem prior_iff (sm : ∀ p : Word S, #p.supp < κ)
    (same : ∀ j ∈ S.mem i, d.Same F j) (x : d.Reads v p) (y : d.Reads w q) :
    F.prior i p q ↔ ∀ᶠ z in U, F.prior (d.atKey z i) (v z) (w z) := by
  have h := on_iff (d.memory i) sm same x y
  exact ⟨fun l => (h.mp l.on).mono fun _ a => .of_on a,
    fun l => .of_on (h.mpr (l.mono fun _ a => a.on))⟩

theorem same_at (sm : ∀ p : Word S, #p.supp < κ)
    (h : d.Agrees F) (ih : ∀ j ∈ S.mem i, d.Same F j) :
    d.Same F i := by
  intro v w p q x y
  constructor
  · intro a
    by_contra! bad
    have ex : ∀ᶠ z in U, ∃ r, F.prior (d.atKey z i) r (v z) ∧
        ¬(F.cell (d.atKey z i) r).le ((v z).get (d.atKey z i)) ((w z).get (d.atKey z i)) := by
      filter_upwards [bad] with z e
      rw [F.check_iff] at e
      push Not at e
      exact e
    have : Nonempty (Word S) := ⟨Word.zero S⟩
    obtain ⟨u,b⟩ := Lift.select ex
    obtain ⟨r,c⟩ := d.constant u
    have before := (prior_iff sm ih c x).mpr (b.mono fun _ l => l.1)
    obtain ⟨z,g,⟨_,no⟩,er,ep,eq⟩ := ((h i).and (b.and (c.and (x.and y)))).exists
    apply no
    apply (g _ _ _).mpr
    rw [er,ep,eq]
    exact a.apply _ before
  intro a
  apply (F.check_iff _ _ _).mpr
  intro r l
  obtain ⟨u,c⟩ := d.represented r
  have b := (prior_iff sm ih c x).mp l
  obtain ⟨z,g,t,before,er,ep,eq⟩ := ((h i).and (a.and (b.and (c.and (x.and y))))).exists
  rw [← er,← ep,← eq]
  exact (g _ _ _).mp (t.apply _ before)

theorem same (sm : ∀ p : Word S, #p.supp < κ)
    (h : d.Agrees F) (i) : d.Same F i := by
  induction i using S.wf.induction with
  | h i ih => exact same_at sm h ih

theorem order (sm : ∀ p : Word S, #p.supp < κ) (h : d.Agrees F)
    (v w : Z → Force F) :
    (∀ᶠ z in U, (⟨d.down z (v z).val⟩ : Force F) ≤ ⟨d.down z (w z).val⟩) ↔
    ∀ᶠ z in U, Force.cut (d.keys z) (v z) ≤ Force.cut (d.keys z) (w z) := by
  obtain ⟨p,x⟩ := d.constant (fun z => (v z).val)
  obtain ⟨q,y⟩ := d.constant (fun z => (w z).val)
  have eq := on_iff d.whole sm (fun j _ => same sm h j) x y
  constructor
  · intro a
    obtain ⟨z,b,c,e⟩ := (a.and (x.and y)).exists
    rw [c,e] at b
    exact (eq.mp (Force.within b _)).mono fun z l => (Force.cut_iff (d.closed z)).mpr l
  intro a
  have b := eq.mpr (a.mono fun z l => (Force.cut_iff (d.closed z)).mp l)
  filter_upwards [x,y] with z l r
  rw [l,r]
  exact fun _ => b (mem_univ _)

def Cuts (d : Frame S U) (A : Set N) (B : Set N) :=
  ∀ᶠ z in U, ∀ p, d.down z (Word.trim B p) = (d.down z p).trim A

def encode (sm : ∀ p : Word S, #p.supp < κ) (h : d.Agrees F)
    (c : ∀ i, d.Cuts (E.seg i) (E.seg i)) : Encoding F E U where
  keys := d.keys
  closed := d.closed
  up z x := ⟨(d.represented x.val).choose z⟩
  down z x := ⟨d.down z x.val⟩
  back x := (d.represented x.val).choose_spec.mono fun _ a => Force.ext a
  localizes v := by
    obtain ⟨p,hp⟩ := d.constant (fun z => (v z).val)
    exact ⟨⟨p⟩,hp.mono fun _ a => Force.ext a⟩
  order := order sm h
  part i v := (c i).mono fun z a => Force.ext (a (v z).val)
  depends z v := Force.ext (d.depends z v.val)

open Row MasterRow
variable {T : Layout S I κ}

/-- This involves only the coordinates and their entries. -/
structure Positioned (d : Frame S U) (T : Layout S I κ) : Prop where
  inside : ∀ᶠ z in U, d.keys z ⊆ T.back
  old : ∀ i ∈ T.back, ∀ᶠ z in U, ∀ p, (d.down z p).get i = p.get i
  seg : ∀ i, d.Cuts (T.seg i) (T.seg i)
  part : ∀ i, d.Cuts (past T i) (T.through i)

variable (a : d.Positioned T) (sm : ∀ p : Word S, #p.supp < κ) (h : d.Agrees F)

def encoding : Encoding F T.toFiltration U :=
  encode sm h a.seg

theorem place : Place (encoding a sm h) := by
  let e := encoding a sm h
  have old (f : Z → Force F) (n) (u : n ∈ T.back) :
      ∀ᶠ z in U, (e.read f).val.get n = (f z).val.get n := by
    filter_upwards [a.old n u,e.exact_read f] with z b c
    rw [← c]
    exact b _
  refine ⟨a.inside,fun f => everywhere sm ?_,?_,?_⟩
  · exact fun i t => (old f _ t).mono fun _ l => F.eq l.symm
  · intro p i u
    obtain ⟨_,l⟩ := (old (fixed p) _ u).exists
    exact F.eq l
  intro i f
  apply e.read_eq
  filter_upwards [a.part i,e.exact_read f] with z l u
  rw [← u]
  exact Force.ext (l _)

end Frame

end BAOmega2.Reflect
