module

public import BAOmega2.Limits
public import BAOmega2.Tickets

@[expose] public section

/-! # Comparison by the least pending height -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Compare
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Lift Ranks
variable {Z I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {U : Measure κ Z} {D : Supply κ I K} {C : Series D} {L : Labels D G}
variable [WellFoundedLT I] {M : Copy C U} {γ δ i j : I} {x y b d : Idx κ} {k l : K}

structure Plan (M : Copy C U) (L : Labels D G) (γ : I) where
  P : Book M L γ
  H : Continuous M
  W : Growth C
  S : Book.Setup C L γ

namespace Plan
section
variable (T : Plan M L γ)

abbrev height := T.P.height T.H T.W T.S

def Decided (p : Cond L) :=
  ∀ a ∈ p.val.edges, ∃ d, (T.height a.1 (T.W.addr a.2)).read p.val.base d

/-- Decide the names without adding any edges or guards. -/
theorem decide (p : Cond L) :
    ∃ k, ∃ h : k ≤ p.val.base, T.Decided (p.strengthen k h) := by
  have : Countable p.val.edges := p.val.es.to_subtype
  let n (a : p.val.edges) := T.height a.val.1 (T.W.addr a.val.2)
  obtain ⟨k,h,u⟩ := simultaneous T.S.closed (fun k a => ∃ d, (n a).read k d)
    (fun l a ⟨d,m⟩ => ⟨d,(n a).mono l m⟩) (fun k a => (n a).dense k) p.val.base
  exact ⟨k,h,fun a ha => u ⟨a,ha⟩⟩

/-- The same edge has a unique ticket throughout a comparison, since
the lower base always decides the height before an edge is inspected. -/
structure Ticket where
  edge : I × Idx κ
  below : edge.1 < γ
  z : Idx κ
  high : T.W.addr edge.2 < z
  gap : Gap z

/-- A failed growth inequality puts the first rank below the positive
column code. Thus a safe pending edge always satisfies the inequality. -/
def first (e : T.Ticket) :=
  if e.z < e.edge.2 then T.W.addr e.edge.2 else min T.P.low (T.W.addr e.edge.2)

def data : HeightData I T.Ticket (Idx κ) where
  col e := e.edge.1
  first := T.first
  height e := e.z
  bad := T.P.code
  above e := by
    unfold first
    split
    · exact e.high
    exact (min_le_right _ _).trans_lt e.high
  gap e := e.gap.1

variable {T} {e a : T.Ticket}

theorem Ticket.good (h : T.P.code e.edge.1 ≤ T.first e) :
    e.z < e.edge.2 ∧ T.first e = T.W.addr e.edge.2 := by
  by_cases m : e.z < e.edge.2
  · exact ⟨m,ite_eq_left m⟩
  rw [first,ite_eq_right m] at h
  exact ((T.P.positive _ e.below).not_ge (h.trans (min_le_left _ _))).elim

theorem Ticket.low (h : T.first e < d) :
    T.W.addr e.edge.2 < d ∨ e.edge.2 ≤ e.z := by
  by_cases m : e.z < e.edge.2
  · exact Or.inl (by simpa only [first,ite_eq_left m] using h)
  exact Or.inr (le_of_not_gt m)

theorem Ticket.unique (w : (T.height e.edge.1 (T.W.addr e.edge.2)).read k e.z)
    (v : (T.height a.edge.1 (T.W.addr a.edge.2)).read k a.z)
    (h : e.edge = a.edge) : e = a := by
  cases e
  cases a
  cases h
  congr 1
  exact ElementName.unique _ w v
end

section
variable {T : Plan M L γ} {e a : T.Ticket} {f g : Frame M L}

section
variable (T) (δ) (f)

def lower := {e : T.Ticket | e.edge ∈ f.p.val.edges ∧
    (T.height e.edge.1 (T.W.addr e.edge.2)).read f.p.val.base e.z}

def upper := {e : T.Ticket | e.edge ∈ inner U f.r}

def active := {i | i ∈ tracked U f.r ∧ i < δ}

def view (i : I) (b : Idx κ) : View I T.Ticket (Idx κ) :=
  ⟨T.lower f,T.upper f,active δ f,i,b⟩

variable {T δ f}

theorem lower_small (T : Plan M L γ) (f : Frame M L) : (T.lower f).Countable := by
  exact MapsTo.countable_of_injOn (f := Ticket.edge) (fun _ h => h.1)
    (fun _ a _ b e => Ticket.unique a.2 b.2 e) f.p.val.es

theorem lower_mono (h : f.Ext g) : T.lower f ⊆ T.lower g :=
  fun _ a => ⟨Cond.edges h.1 a.1,(T.height _ _).mono h.1.1 a.2⟩

theorem upper_mono (h : f.Ext g) : T.upper f ⊆ T.upper g :=
  fun _ a => inner_mono h.2.1 a

theorem active_mono (h : f.Ext g) : active δ f ⊆ active δ g :=
  fun _ a => ⟨track_mono h.2.1 a.1,a.2⟩

theorem pull (dec : T.Decided f.p) (le : g.p ≤ f.p) (h : e ∈ T.lower g)
    (old : e.edge ∈ f.p.val.edges) : e ∈ T.lower f := by
  obtain ⟨z,m⟩ := dec _ old
  have eq := (T.height _ _).unique ((T.height _ _).mono le.1 m) h.2
  exact ⟨old,eq ▸ m⟩

theorem closed (h : e ∈ T.lower f) :
    T.P.ClosedAt T.H T.W T.S e.edge.1 f.p.val.base e.z :=
  ⟨_,h.2⟩

theorem no_pending (dec : T.Decided f.p) (le : δ ≤ γ)
    (h : ∀ e, ¬T.data.Pending (T.view δ f i b) e) : f.Done δ i := by
  intro s hs z c a
  obtain ⟨y,v⟩ := dec s hs
  obtain ⟨l,r⟩ := Book.height_spec (a.trans_le le) v
  let t : T.Ticket := ⟨s,a.trans_le le,y,l,r.1⟩
  by_contra miss
  exact h t ⟨⟨hs,v⟩,miss,⟨z,a⟩,c⟩
end

variable {c : I} {m : Mark D G Z}

def Bounded (T : Plan M L γ) (δ : I) (f : Frame M L) (b : Idx κ) := ∀ j ∈ active δ f, ∀ l ≤ f.p.val.base, ∀ d, b < d →
    T.P.ClosedAt T.H T.W T.S j l d → ∃ m, f.Shows j m ∧ m ∈ T.P.stock T.H d

structure Ready (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ) : Prop where
  le : δ ≤ γ
  cut : c ≤ δ
  dec : T.Decided f.p
  inside : f.Inside
  agree : f.Agree c
  bounded : T.Bounded δ f b

abbrev Safe (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ) := T.data.Safe (T.view δ f c b)
abbrev Pending (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ) := T.data.Pending (T.view δ f c b)

theorem Ready.shorter (r : T.Ready δ f c b) (hi : i ≤ δ) (lo : c ≤ i) :
    T.Ready i f c b :=
  ⟨hi.trans r.le,lo,r.dec,r.inside,r.agree,
    fun j h => r.bounded j ⟨h.1,h.2.trans_le hi⟩⟩

theorem safe_shorter (h : T.Safe δ f c b) (hi : i ≤ δ) : T.Safe i f c b :=
  ⟨fun j t => h.1 j ⟨t.1,t.2.trans_le hi⟩,fun e p =>
    h.2 e ⟨p.1,p.2.1,⟨p.2.2.1.1,p.2.2.1.2.trans_le hi⟩,p.2.2.2⟩⟩

theorem Ready.finish (r : T.Ready δ f c b) (h : ∀ e, ¬T.Pending δ f c b e) :
    f.Agree δ :=
  Frame.finish T.S.gt r.cut r.agree r.inside (no_pending r.dec r.le h)

/-- A focus is any safe pending edge. Minimality is used only
at the very end of the step, in the abstract cutoff argument. -/
structure Focus (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ)
    (e : T.Ticket) : Prop where
  ready : T.Ready δ f c b
  safe : T.Safe δ f c b
  pending : T.Pending δ f c b e

namespace Focus
variable (h : T.Focus δ f c b e)
include h

theorem lower : e ∈ T.lower f := h.pending.1
theorem tracked : e.edge.1 ∈ active δ f := h.pending.2.2.1
theorem above : b < e.z := (h.safe.2 _ h.pending).2
theorem proper : e.z < e.edge.2 := (Ticket.good (h.safe.2 _ h.pending).1).1
theorem codes (a : i ∈ active δ f) : T.P.code i < e.z := (h.safe.1 i a).trans_lt h.above
theorem code : T.P.code e.edge.1 < e.z := h.codes h.tracked

theorem shows : ∃ m, f.Shows e.edge.1 m ∧ m ∈ T.P.stock T.H e.z :=
  h.ready.bounded _ h.tracked _ le_rfl _ h.above (closed h.lower)

theorem before (l : a.edge.1 < e.edge.1) (lo : a ∈ T.lower f)
    (t : a.edge.1 ∈ active δ f) (z : T.first a < e.z) : a.edge.2 < e.z :=
  (closed h.lower).earlier e.below l (h.codes t) (f.p.val.allowed _ lo.1) lo.2
    (Ticket.low z)

/-- Equal heights among pending edges identify the column. -/
theorem same (v : T.Pending δ f c b a) (eq : a.z = e.z) : a.edge.1 = e.edge.1 := by
  have p : T.Focus δ f c b a := ⟨h.ready,h.safe,v⟩
  rcases lt_trichotomy a.edge.1 e.edge.1 with l|l|l
  · have x := h.before l p.lower p.tracked ((T.data.above a).trans_eq eq)
    exact ((p.proper.trans x).ne eq).elim
  · exact l
  have x := p.before l h.lower h.tracked ((T.data.above e).trans_eq eq.symm)
  exact ((h.proper.trans x).ne eq.symm).elim

end Focus

def capture (T : Plan M L γ) (δ : I) (f : Frame M L) (e : T.Ticket) :=
  Ticket.edge '' {a ∈ T.lower f | a.edge.1 ∈ active δ f ∧ a.edge.1 < e.edge.1 ∧ T.first a < e.z}

def outputs (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ) (e : T.Ticket) :=
  (fun a => a.edge.2) '' {a : T.Ticket | T.Pending δ f c b a ∧ a.z = e.z}

def cells (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ) (e : T.Ticket) :=
  D.cell '' T.outputs δ f c b e

theorem capture_small (T : Plan M L γ) (δ : I) (f : Frame M L) (e : T.Ticket) :
    (T.capture δ f e).Countable :=
  by
    apply Set.Countable.image
    exact (T.lower_small f).mono fun _ h => h.1

theorem outputs_small (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I)
    (b : Idx κ) (e : T.Ticket) : (T.outputs δ f c b e).Countable :=
  by
    apply Set.Countable.image
    exact (T.lower_small f).mono fun _ h => h.1.1

theorem cells_small (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I)
    (b : Idx κ) (e : T.Ticket) : (T.cells δ f c b e).Countable :=
  (T.outputs_small δ f c b e).image _

theorem to_capture : T.capture δ f e ⊆ (C.take e.edge.1 f.p).val.edges := by
  rintro _ ⟨_,⟨h,_,lt,_⟩,rfl⟩
  exact ⟨h.1,lt⟩

theorem cells_low (h : x ∈ T.cells δ f c b e) : x < e.z := by
  obtain ⟨_,⟨a,⟨_,eq⟩,rfl⟩,rfl⟩ := h
  exact (T.W.cell _).trans_lt (a.high.trans_eq eq)

namespace Focus
variable (h : T.Focus δ f c b e)
include h

theorem capture_low (t) (ht : t ∈ T.capture δ f e) :
    t.1 < γ ∧ T.P.code t.1 < e.z ∧ t.2 < e.z := by
  obtain ⟨a,⟨low,act,lt,z⟩,rfl⟩ := ht
  exact ⟨a.below,h.codes act,h.before lt low act z⟩

theorem output (hy : y ∈ T.outputs δ f c b e) :
    (e.edge.1,y) ∈ f.p.val.edges ∧ e.z < y ∧
      (T.height e.edge.1 (T.W.addr y)).read f.p.val.base e.z := by
  obtain ⟨a,⟨p,eq⟩,rfl⟩ := hy
  rw [← h.same p eq,← eq]
  exact ⟨p.1.1,(Ticket.good (h.safe.2 _ p).1).1,p.1.2⟩

theorem output_low (lt : e.edge.1 < j) (act : j ∈ active δ f)
    (le : l ≤ f.p.val.base) (v : e.z < d) (cl : T.P.ClosedAt T.H T.W T.S j l d)
    (y) (hy : y ∈ T.outputs δ f c b e) : y < d := by
  obtain ⟨a,_,r⟩ := h.output hy
  exact cl.earlier (act.2.trans_le h.ready.le) lt (h.code.trans v)
    (D.mono le (f.p.val.allowed _ a)) ((T.height _ _).mono le r)
    (Or.inl ((Book.height_spec e.below r).1.trans v))

end Focus

abbrev request (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ)
    (e : T.Ticket) (m : Mark D G Z) :=
  m.query (T.capture δ f e) (T.cells δ f c b e)

/-- All information needed from the chosen entry, including the
ground bounds at the very same height. -/
structure Chosen (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ)
    (e : T.Ticket) where
  m : Mark D G Z
  shows : f.Shows e.edge.1 m
  low : m ∈ T.P.stock T.H e.z
  q : Cond L
  w : Answer M e.edge.1 (T.request δ f c b e m) q
  meet : Meet (C.take e.edge.1 f.p) q
  known : T.P.Known T.H e.z w.w
  avoid : ∀ y ∈ T.outputs δ f c b e, y ∉ Ban U e.edge.1 m.here (T.cells δ f c b e) w.w
  codes : ∀ j ∈ tracked U w.w, T.P.code j < e.z

theorem Focus.choose (h : T.Focus δ f c b e) (agree : f.Agree e.edge.1) :
    Nonempty (T.Chosen δ f c b e) := by
  obtain ⟨m,showing,low⟩ := h.shows
  let R := T.request δ f c b e m
  let A := T.P.table e.edge.1 e.below R
  have ok : Eligible M e.edge.1 R (C.take e.edge.1 f.p) :=
    Frame.eligible agree showing to_capture
  obtain ⟨q,u,meet⟩ := A.enough showing.1 (T.cells_small δ f c b e) _ ok
  have compat : Meet f.p.val.base q.val.base := by
    obtain ⟨t,a,v⟩ := meet
    exact restore_base C (Series.at_iff.mp (A.reply q u).earlier).1 ⟨t.val.base,a.1,v.1⟩
  obtain ⟨kn,ban,z⟩ := (closed h.lower).answer e.below low h.code (T.capture_small δ f e)
    h.capture_low (T.cells_small δ f c b e) (fun _ => cells_low) ⟨q,u⟩ compat
  exact ⟨⟨m,showing,low,q,A.reply q u,meet,kn,
    fun y hy m => (h.output hy).2.1.not_ge (ban y m).le,z⟩⟩

namespace Chosen
variable (s : T.Chosen δ f c b e)

/-- The prefix splice is followed only by a strengthening of the
preparatory coordinate. All new lower edges lie below the cut. -/
theorem extend (s : T.Chosen δ f c b e) :
    ∃ p ≤ f.p, C.take e.edge.1 p ≤ s.q ∧ T.Decided p ∧
      ∀ a ∈ p.val.edges, e.edge.1 ≤ a.1 → a ∈ f.p.val.edges := by
  obtain ⟨t,v,z⟩ := s.meet
  let i := e.edge.1
  obtain ⟨r,rp,_,eq,edges,_⟩ := Series.splice (C.at_take i t) ((C.at_take i f.p).below v)
  obtain ⟨l,le,a⟩ := T.decide r
  have good : C.take i r ≤ s.q := eq.le.trans (s.w.earlier.below z)
  refine ⟨_,(Cond.stronger le).trans rp,(C.monotone i (Cond.stronger le)).trans good,a,?_⟩
  intro w m h
  change w ∈ r.val.edges at m
  rw [edges] at m
  exact m.resolve_right fun n => n.2.not_ge h

end Chosen
end

section
variable {T : Plan M L γ} {e : T.Ticket} {f g : Frame M L} {c : I} {m : Mark D G Z}

structure Act (T : Plan M L γ) (δ : I) (f : Frame M L) (c : I) (b : Idx κ)
    (e : T.Ticket) (g : Frame M L) where
  focus : T.Focus δ f c b e
  s : T.Chosen δ f c b e
  change : Change f g e.edge.1 s.w.w (T.outputs δ f c b e)
  le : C.take e.edge.1 g.p ≤ s.q
  dec : T.Decided g.p
  old : ∀ a ∈ g.p.val.edges, e.edge.1 ≤ a.1 → a ∈ f.p.val.edges

theorem Focus.act (h : T.Focus δ f c b e) (agree : f.Agree e.edge.1) :
    ∃ g, Nonempty (T.Act δ f c b e g) := by
  obtain ⟨s⟩ := h.choose agree
  obtain ⟨p,pf,pq,dec,old⟩ := s.extend
  obtain ⟨g,eq,d⟩ := s.w.change s.shows T.S.gt e.below pf pq (T.outputs_small δ f c b e)
    (fun y hy => Cond.edges pf (h.output hy).1) (fun y hy => mem_image_of_mem _ hy) s.avoid
  exact ⟨g,⟨⟨h,s,d,by rw [eq]; exact pq,eq.symm ▸ dec,by rw [eq]; exact old⟩⟩⟩

namespace Act
variable (a : T.Act δ f c b e g)
include a

theorem before (lt : i < e.edge.1) (t : i ∈ active δ g) : T.P.code i < e.z :=
  a.s.codes i (a.change.tracks_before a.s.shows lt t.1)

theorem after (le : e.edge.1 ≤ i) (t : i ∈ active δ g) : i ∈ active δ f :=
  ⟨a.change.tracks_after le t.1,t.2⟩

theorem bounded : T.Bounded δ g e.z := by
  intro j t l le d v cl
  have h := a.focus
  have gap := cl.gap (t.2.trans_le h.ready.le)
  have below := le.trans a.change.stronger.1.1
  rcases lt_trichotomy j e.edge.1 with lt|eq|lt
  · exact ⟨_,a.change.earlier_mark a.s.shows lt,
      Book.stock_mono v.le (a.s.known.earlier (lt.trans e.below) (a.before lt t))⟩
  · subst j
    exact ⟨_,a.change.current_mark a.s.shows,
      Book.stock_mono v.le (a.s.known.current e.gap a.s.low)⟩
  have old := a.after lt.le t
  obtain ⟨n,showing,low⟩ := h.ready.bounded _ old l below d (h.above.trans v) cl
  exact ⟨_,a.change.later_mark T.H a.s.shows lt showing,
    (a.s.known.mono v.le).later gap low e.below (h.code.trans v)
      (T.outputs_small δ f c b e) (h.output_low lt old below v cl)⟩

theorem ready : T.Ready δ g e.edge.1 e.z :=
  ⟨a.focus.ready.le,a.focus.tracked.2.le,a.dec,
    a.change.inside a.focus.ready.inside a.le
      (fun _ hy => Cond.edges a.change.stronger.1 (a.focus.output hy).1),
    a.change.agree a.s.shows a.le,a.bounded⟩

end Act
end

variable {T : Plan M L γ} {e a : T.Ticket} {f g : Frame M L} {c : I} {m : Mark D G Z}

theorem Act.move (u : T.Act δ f c b e g)
    (least : ∀ t, T.Pending δ f c b t → e.z ≤ t.z) :
    T.data.Move (T.view δ f c b) (T.view δ g e.edge.1 e.z) e := by
  have h := u.change.stronger
  refine ⟨u.focus.pending,least,lower_mono h,upper_mono h,active_mono h,rfl,rfl,?_,
    fun _ t l => u.after l t,?_,?_,fun _ t l => (u.before l t).le⟩
  · intro t ht ge
    exact pull u.focus.ready.dec h.1 ht (u.old _ ht.1 ge)
  · intro t ht eq
    have sub : t.edge.2 ∈ T.outputs δ f c b e := ⟨t,⟨ht,eq⟩,rfl⟩
    exact u.change.group_sub ⟨t.edge.2,sub,Prod.ext (u.focus.same ht eq).symm rfl⟩
  intro t lo act lt small
  exact inner_mono u.change.lower (u.s.w.capture ⟨t,⟨lo,act,lt,small⟩,rfl⟩)

def Compares (T : Plan M L γ) (δ : I) := ∀ f c b, T.Ready δ f c b → T.Safe δ f c b → f.Agree δ

theorem advance (ih : ∀ i < δ, T.Compares i) (r : T.Ready δ f c b) (s : T.Safe δ f c b)
    (p : T.Pending δ f c b e) (least : ∀ t, T.Pending δ f c b t → e.z ≤ t.z) :
    ∃ g, f.Ext g ∧ T.Ready δ g e.edge.1 e.z ∧
      T.data.Move (T.view δ f c b) (T.view δ g e.edge.1 e.z) e := by
  have h : T.Focus δ f c b e := ⟨r,s,p⟩
  have lt := h.tracked.2
  have agree := ih _ lt f c b (r.shorter lt.le p.2.2.2) (safe_shorter s lt.le)
  obtain ⟨g,⟨u⟩⟩ := h.act agree
  exact ⟨g,u.change.stronger,u.ready,u.move least⟩

end Plan

section
variable {X : Type u} {A : Set X} {r : X → X → Prop}

/-- The sequence need not retain the order of enumeration. It is
cofinal for the reflexive extension relation. -/
theorem sequence (h : OpenChain r A) {q : X → X → Prop}
    (base : ∀ x, q x x) (tr : ∀ ⦃x y z⦄, q x y → q y z → q x z)
    (imp : ∀ ⦃x y⦄, r x y → q x y) :
    ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ (∀ ⦃n m⦄, n ≤ m → q (s n) (s m)) ∧
      ∀ x ∈ A, ∃ n, q x (s n) := by
  obtain ⟨e,onto⟩ := h.countable.exists_surjective h.nonempty
  have upper (a b : A) : ∃ t : A, q a t ∧ q b t := by
    by_cases eq : a.val = b.val
    · exact ⟨b,eq.symm ▸ base _,base _⟩
    rcases h.chain a.property b.property eq with l|l
    · exact ⟨b,imp l,base _⟩
    exact ⟨a,base _,imp l⟩
  choose join hj using upper
  let t : ℕ → A := Nat.rec (e 0) (fun n u => join u (e n))
  refine ⟨fun n => (t n).val,fun n => (t n).property,?_,?_⟩
  · intro n m l
    induction m, l using Nat.le_induction with
    | base => exact base _
    | succ m _ ih => exact tr ih (hj (t m) (e m)).1
  intro x hx
  obtain ⟨n,en⟩ := onto ⟨x,hx⟩
  have eq : (e n).val = x := congrArg Subtype.val en
  refine ⟨n+1,?_⟩
  rw [← eq]
  exact (hj (t n) (e n)).2

theorem supremum (hi : κ.IsInaccessible) {s : Set (Idx κ)} (sm : s.Countable) :
    ∃ d, IsLUB s d := by
  obtain ⟨a,h⟩ := union_size_bound hi.isRegular (sm.le_aleph0.trans_lt hi.aleph0_lt)
  obtain ⟨b,hb,hm⟩ := wellFounded_lt.has_min (upperBounds s) ⟨a,fun _ m => (h _ m).le⟩
  exact ⟨b,hb,fun _ m => le_of_not_gt (hm _ m)⟩

theorem first (i : I) : ∃ j : I, ∀ l, j ≤ l := by
  obtain ⟨j,_,h⟩ := wellFounded_lt.has_min univ ⟨i,mem_univ _⟩
  exact ⟨j,fun l => le_of_not_gt (h _ (mem_univ _))⟩
end

namespace Plan
variable {T : Plan M L γ} {e a : T.Ticket} {f g : Frame M L} {c : I} {m : Mark D G Z}

section
variable {s : ℕ → Frame M L} {v : ℕ → I} {w : ℕ → Idx κ}

theorem limit_decided (h : Limit T.H s f) (a : ∀ n, T.Decided (s n).p) :
    T.Decided f.p := by
  intro e m
  rw [h.entries] at m
  obtain ⟨n,u⟩ := mem_iUnion.mp m
  obtain ⟨z,l⟩ := a n e u
  exact ⟨z,(T.height _ _).mono (h.stronger n).1.1 l⟩

theorem limit_lower (h : Limit T.H s f) (a : ∀ n, T.Decided (s n).p)
    (u : e ∈ T.lower f) : ∃ n, e ∈ T.lower (s n) := by
  have p := u.1
  rw [h.entries] at p
  obtain ⟨n,i⟩ := mem_iUnion.mp p
  exact ⟨n,pull (a n) (h.stronger n).1 u i⟩

theorem limit_active (h : Limit T.H s f) (u : i ∈ active δ f) :
    ∃ n, i ∈ active δ (s n) := by
  have p := u.1
  rw [h.tracks T.S.inaccessible.aleph0_lt] at p
  obtain ⟨n,a⟩ := mem_iUnion.mp p
  exact ⟨n,a,u.2⟩

theorem limit_upper (h : Limit T.H s f) (u : e ∈ T.upper f) :
    ∃ n, e ∈ T.upper (s n) := by
  change e.edge ∈ inner U f.r at u
  rw [h.interior T.S.inaccessible.aleph0_lt] at u
  obtain ⟨n,a⟩ := mem_iUnion.mp u
  exact ⟨n,a⟩

/-- No record is required at the finitely many stages before this
column first appeared. Countable closure of the stock is used at the
future height d. -/
theorem limit_bounded (h : Limit T.H s f)
    (r : ∀ n, T.Ready δ (s n) (v n) (w n)) (sup : ∀ n, w n ≤ b) :
    T.Bounded δ f b := by
  intro i a l u d z cl
  obtain ⟨n,t⟩ := limit_active h a
  have get (j : ℕ) : ∃ m, (s (n+j)).Shows i m ∧ m ∈ T.P.stock T.H d :=
    (r _).bounded i (active_mono (h.seq (Nat.le_add_right n j)) t) l
      (u.trans (h.stronger _).1.1) d ((sup _).trans_lt z) cl
  choose m showm hm using get
  exact ⟨_,h.shows T.S.inaccessible.aleph0_lt n m showm,
    Book.combine_mem (cl.gap (a.2.trans_le (r n).le)) m hm⟩

theorem limit_ready (h : Limit T.H s f)
    (r : ∀ n, T.Ready δ (s n) (v n) (w n)) (sup : ∀ n, w n ≤ b) (min : ∀ i, c ≤ i) :
    T.Ready δ f c b :=
  ⟨(r 0).le,min _,limit_decided h (fun n => (r n).dec),
    h.inside T.S.inaccessible.aleph0_lt (fun n => (r n).inside),f.start min,limit_bounded h r sup⟩
end

structure Run (T : Plan M L γ) (δ : I) (f : Frame M L) where
  pair : Frame M L
  cut : I
  bound : Idx κ
  stronger : f.Ext pair
  ok : T.Ready δ pair cut bound

namespace Run
variable {r t : T.Run δ f}

def scan (r : T.Run δ f) := T.view δ r.pair r.cut r.bound

def ext (r t : T.Run δ f) := r.pair.Ext t.pair

/-- A countable chain has a limit whose visible data are exactly the
unions, even if the original order type is not ω. -/
theorem union (A : Set (T.Run δ f)) (h : OpenChain (T.data.Advances scan ext) A) :
    ∃ t, (∀ a ∈ A, ext a t) ∧ HeightData.UnionView (scan '' A) (scan t) ∧
      ∀ i, (scan t).cut ≤ i := by
  obtain ⟨s,hs,mono,cof⟩ := sequence h (q := ext) (fun r => r.pair.ext_refl)
    (fun _ _ _ a b => Frame.Ext.trans a b) (fun _ _ a => a.1)
  have desc : Descending (fun n => (s n).pair) := mono
  obtain ⟨g,u⟩ := desc.bound T.H T.S.inaccessible.aleph0_lt
  obtain ⟨b,hb⟩ := supremum T.S.inaccessible ((h.countable.image scan).image View.bound)
  have sup (n) : (s n).bound ≤ b := hb.1 (mem_image_of_mem _ (mem_image_of_mem _ (hs n)))
  obtain ⟨c,hc⟩ := Compare.first δ
  let t : T.Run δ f := ⟨g,c,b,(s 0).stronger.trans (u.stronger 0),
    limit_ready u (fun n => (s n).ok) sup hc⟩
  have all (a) (ha : a ∈ A) : a.pair.Ext g := by
    obtain ⟨n,v⟩ := cof a ha
    exact Frame.Ext.trans v (u.stronger n)
  have present (n) : scan (s n) ∈ scan '' A := mem_image_of_mem _ (hs n)
  refine ⟨t,all,⟨?_,?_,?_,hb⟩,hc⟩
  · refine subset_antisymm (fun e he => ?_) (iUnion₂_subset_iff.mpr ?_)
    · obtain ⟨n,a⟩ := limit_lower u (fun n => (s n).ok.dec) he
      exact mem_biUnion (present n) a
    rintro _ ⟨a,ha,rfl⟩
    exact lower_mono (all a ha)
  · refine subset_antisymm (fun e he => ?_) (iUnion₂_subset_iff.mpr ?_)
    · obtain ⟨n,a⟩ := limit_upper u he
      exact mem_biUnion (present n) a
    rintro _ ⟨a,ha,rfl⟩
    exact upper_mono (all a ha)
  refine subset_antisymm (fun i hi => ?_) (iUnion₂_subset_iff.mpr ?_)
  · obtain ⟨n,a⟩ := limit_active (δ := δ) u hi
    exact mem_biUnion (present n) a
  rintro _ ⟨a,ha,rfl⟩
  exact active_mono (all a ha)

end Run

/-- Induct on prefix length. At fixed length the process takes
successive least heights. A countable limit is taken within the
actual order of pairs of conditions, with the cutoff reset. -/
theorem compares (T : Plan M L γ) (δ : I) : T.Compares δ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro f c b r s
    let start : T.Run δ f := ⟨f,c,b,f.ext_refl,r⟩
    have step (a : T.Run δ f) (safe : T.data.Safe a.scan) (t : T.Ticket)
        (p : T.data.Pending a.scan t)
        (least : ∀ u, T.data.Pending a.scan u → t.z ≤ u.z) :
        ∃ v, a.ext v ∧ T.data.Move a.scan v.scan t := by
      obtain ⟨g,h,ready,move⟩ := advance ih a.ok safe p least
      exact ⟨⟨g,_,_,a.stronger.trans h,ready⟩,h,move⟩
    obtain ⟨t,_,h⟩ := T.data.stabilize Run.scan Run.ext
      (fun _ _ _ a b => Frame.Ext.trans a b) (fun a => T.lower_small a.pair) step
      (fun A u _ => Run.union A u) start s
    exact (t.ok.finish h).weaken t.stronger

theorem compare (r : T.Ready γ f c b) (s : T.Safe γ f c b) : f.Agree γ :=
  T.compares γ f c b r s

end Plan

section
variable {r : Ray L Z} {v : Z → K}

omit [WellFoundedLT I] in
/-- Once the comparison prefix reaches the stage of the lower
condition, the imposed upper condition extends it on a measure-one set. -/
theorem imposed (M : Copy C U) (inf : ℵ₀ ≤ κ) (large : κ < cof I)
    (h : LEq U v M.master) (l : k ≤ M.read v) :
    LEq U (M.impose v k) (fixed k) := by
  have sm : #({D.stage k} : Set I) < cof I := by
    simpa using ((one_lt_aleph0.trans_le inf).trans large)
  obtain ⟨i,a⟩ := below_cof sm
  have eq := C.stage (a _ (mem_singleton _))
  have p := M.compares i (Lift.trans (Lift.trans (M.lower l) h)
    (Filter.Eventually.of_forall (fun z => C.thin i (M.master z)))) (M.value l).le
  exact p.mono fun z b => (C.thin i _).trans (b.trans_eq eq)

omit [WellFoundedLT I] [LinearOrder I] in
theorem trace (U : Measure κ Z) (r : Ray L Z) (A : Set (I × Idx κ)) (small : #A < κ) :
    ∀ᶠ z in U, ∀ a ∈ A, a ∈ (r z).val.edges ↔ a ∈ inner U r := by
  let R (a : A) (z : Z) := a.val ∈ (r z).val.edges ↔ a.val ∈ inner U r
  have one (a) : ∀ᶠ z in U, R a z := by
    by_cases m : a.val ∈ inner U r
    · exact Filter.Eventually.mono m fun _ h => iff_of_true h m
    exact (Ultrafilter.eventually_not.mpr m).mono fun _ h => iff_of_false h m
  exact (U.complete small one).mono fun _ h a ha => h ⟨a,ha⟩

omit [WellFoundedLT I] [LinearOrder I] in
theorem traces (U : Measure κ Z) (r : Ray L Z) (hi : κ.IsInaccessible) (gt : ℵ_ 1 < κ)
    (d : Idx κ) :
    ∀ᶠ z in U, inner U r ⊆ (r z).val.edges ∧
      ∀ a ∈ (r z).val.edges, a.1 ∈ tracked U r → a.2 ≤ d → a ∈ inner U r := by
  let A := tracked U r ×ˢ Iic d
  have size : #A < κ := small_pairs hi
    ((track_small gt r).le_aleph0.trans_lt hi.aleph0_lt) (small_segment hi.isRegular d)
  filter_upwards [trace U r _ ((inner_small gt r).le_aleph0.trans_lt hi.aleph0_lt),
    trace U r A size] with z h l
  exact ⟨fun a ha => (h a ha).mpr ha,fun a ha t low => (l a ⟨t,low⟩).mp ha⟩
end

namespace Plan
variable {T : Plan M L γ} {e a : T.Ticket} {f g : Frame M L} {c : I} {m : Mark D G Z}
variable {r : Ray L Z} {p : Cond L}

/-- The initial records can be fixed before choosing either the
component of the ray or the final lower base. -/
theorem make (master : LEq U (base r) M.master)
    (h : p.val.base ≤ M.read (base r)) :
    ∃ f : Frame M L, f.p = p ∧ LEq U f.r r ∧ inner U f.r = inner U r ∧
      tracked U f.r = tracked U r ∧ ∀ i, f.Shows i (mark C i (base r) r) := by
  obtain ⟨s,a,w⟩ := rebase r (M.lower h)
  have eq : ∀ᶠ z in U, base s z = M.impose (base r) p.val.base z := w.mono fun _ e => e.1
  have sync : Imposed M (base r) (base s) p.val.base :=
    ⟨base_mono a,(M.eq eq).trans (M.value h),fun _ l y =>
      ((M.strongest h l y).and eq).mono fun _ e => e.1.trans_eq e.2.symm⟩
  refine ⟨⟨p,s,base r,master,sync⟩,rfl,a,subset_antisymm ?_ (inner_mono a),
    subset_antisymm ?_ (track_mono a),?_⟩
  · intro x hx
    exact (Filter.Eventually.and hx w).mono fun _ u => u.2.2.1.subset u.1
  · intro x hx
    exact (Filter.Eventually.and hx w).mono fun _ u => image_mono u.2.2.2.subset u.1
  intro i
  refine ⟨fun z => atGuard_small _ (r z).val.gs,?_⟩
  filter_upwards [w] with z t
  change _ = _ ∧ {e ∈ (r z).val.edges | e.1 < i} = {e ∈ (s z).val.edges | e.1 < i} ∧
    {e ∈ (r z).val.guards | e.1 < i} = {e ∈ (s z).val.guards | e.1 < i} ∧
    atGuard i (r z).val.guards = atGuard i (s z).val.guards
  rw [t.2.1,t.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

def Prepared (T : Plan M L γ) (r : Ray L Z) (k : K) (b d : Idx κ) :=
  (∀ i ∈ tracked U r, T.P.code i < b) ∧
  ∀ i ∈ tracked U r, ∀ y ∈ T.W.exceptions (T.P.heights T.H T.W T.S i) b k, y < d

theorem prepare (T : Plan M L γ) (r : Ray L Z) :
    ∃ k ≤ M.read (base r), ∃ b d, T.Prepared r k b d := by
  have sz := (track_small (U := U) T.S.gt r).le_aleph0.trans_lt T.S.inaccessible.aleph0_lt
  obtain ⟨b,h⟩ := exists_strict_bound T.S.inaccessible.isRegular sz (fun i => T.P.code i)
  obtain ⟨k,le,d,g⟩ := T.W.many T.S.safe sz (fun i => T.P.heights T.H T.W T.S i) b
    (M.read (base r))
  exact ⟨k,le,b,d,fun i hi => h ⟨i,hi⟩,fun i hi => g ⟨i,hi⟩⟩

theorem Prepared.safe (a : T.Prepared r k b d)
    (eq : tracked U f.r = tracked U r) (le : f.p.val.base ≤ k)
    (low : ∀ s ∈ f.p.val.edges, s.1 ∈ tracked U r → s.2 ≤ d → s ∈ inner U f.r) :
    T.Safe γ f c b := by
  refine ⟨fun i hi => (a.1 i (eq.subset hi.1)).le,?_⟩
  intro e he
  have act := eq.subset he.2.2.1.1
  have no : ¬(T.W.addr e.edge.2 ≤ b ∨ e.edge.2 ≤ e.z) := by
    intro bad
    have sm := a.2 e.edge.1 act e.edge.2
      ⟨_,le,f.p.val.allowed _ he.1.1,_,he.1.2,bad⟩
    exact he.2.1 (low _ he.1.1 act sm.le)
  have m := lt_of_not_ge (show ¬T.W.addr e.edge.2 ≤ b from fun h => no (Or.inl h))
  have n := lt_of_not_ge (show ¬e.edge.2 ≤ e.z from fun h => no (Or.inr h))
  refine ⟨?_,m.trans e.high⟩
  change T.P.code e.edge.1 ≤ T.first e
  rw [first,ite_eq_left n]
  exact (a.1 _ act).le.trans m.le

theorem initial (master : LEq U (base r) M.master)
    (start : T.P.start = fun i => mark C i (base r) r)
    (a : T.Prepared r k b d) (basele : k ≤ M.read (base r))
    (le : p.val.base ≤ k) (dec : T.Decided p) (inward : inner U r ⊆ p.val.edges)
    (low : ∀ s ∈ p.val.edges, s.1 ∈ tracked U r → s.2 ≤ d → s ∈ inner U r) :
    Contact U (before C γ r) (C.take γ p) := by
  obtain ⟨f,eq,u,inside,t,shows⟩ := make master (le.trans basele)
  subst p
  obtain ⟨c,hc⟩ := Compare.first γ
  have h : T.Ready γ f c b := by
    refine ⟨le_rfl,hc _,dec,inside.subset.trans inward,f.start hc,?_⟩
    intro i hi l _ z lz _
    have code := (a.1 _ (t.subset hi.1)).trans lz
    exact ⟨T.P.start i,by rw [start]; exact shows i,Book.start_mem hi.2 code⟩
  have s : T.Safe γ f c b := a.safe t le (fun v w x y => inside.symm.subset (low v w x y))
  exact Contact.weaken (compare h s) (before_mono C _ u) le_rfl

/-- For almost every z the restricted component r(z) is compatible
with almost every other restricted component. -/
theorem contact (large : κ < cof I) (master : LEq U (base r) M.master)
    (start : T.P.start = fun i => mark C i (base r) r) :
    ∀ᶠ z in U, Contact U (before C γ r) (before C γ r z) := by
  obtain ⟨k,h,b,d,a⟩ := T.prepare r
  filter_upwards [imposed M T.S.inaccessible.aleph0_lt.le large master h,M.lower h,
    traces U r T.S.inaccessible T.S.gt d] with z u v tr
  let q := (r z).strengthen _ v
  obtain ⟨l,le,w⟩ := T.decide q
  have p := initial master start a h (p := q.strengthen l le) (le.trans u) w tr.1 tr.2
  exact Contact.weaken p (refl _) (C.monotone γ ((Cond.stronger le).trans (Cond.stronger v)))

end Plan

def Tall (U : Measure κ Z) := ∃ a : Z → Idx κ, ∀ i, ∀ᶠ z in U, i < a z

theorem tall_of_fine {a : Z → Idx κ} (h : IsNormalFineFor U (fun z => Iio (a z))) :
    Tall U := ⟨a,h.fine⟩

def Reflects (M : Copy C U) (L : Labels D G) (γ : I) :=
  ∀ r : Ray L Z, LEq U (base r) M.master →
    ∀ᶠ z in U, Contact U (before C γ r) (before C γ r z)

theorem reflects (H : Continuous M) (W : Growth C) (S : Book.Setup C L γ)
    (large : κ < cof I) (size : #(Iio γ) ≤ κ)
    (cc : ChainCondition (succ κ) (Cond L)) : Reflects M L γ := by
  intro r h
  obtain ⟨P,eq⟩ := book M S.inaccessible.isRegular S.gt size S.closed cc S.test
    (fun i => mark C i (base r) r)
  let T : Plan M L γ := ⟨P,H,W,S⟩
  exact Plan.contact (T := T) large h eq

theorem test_of_reflects (many : Tall U) (inf : ℵ₀ ≤ κ) (large : κ < cof I)
    (h : Reflects M L γ) : C.Test L γ := by
  obtain ⟨a,ha⟩ := many
  intro s _ early apart k
  by_contra! bad
  have freq (l) (le : l ≤ k) (b) :
      ∃ q : Cond L, q.val.base ≤ l ∧ ∃ j, b ≤ j ∧ ∃ p ∈ s j, q ≤ p := by
    have n := bad l le b
    unfold Preservation.Cuts at n
    push Not at n
    obtain ⟨j,v,p,m,t,u,w⟩ := n
    exact ⟨_,u,j,v,p,m,Cond.stronger w⟩
  let v := M.impose M.master k
  have : Nonempty (Cond L) := ⟨⟨unit D G k⟩⟩
  obtain ⟨r,good⟩ := Lift.select (U := U) (P := fun z (q : Cond L) =>
    q.val.base ≤ v z ∧ ∃ j, a z ≤ j ∧ ∃ p ∈ s j, q ≤ p)
    ((imposed M inf large (refl _) (M.top k)).mono fun z u => freq _ u (a z))
  have le : LEq U (base r) v := good.mono fun _ g => g.1
  have reflect := h r (Lift.trans le (M.lower (M.top k)))
  obtain ⟨z,⟨_,i,_,p,hp,rp⟩,contact⟩ := (good.and reflect).exists
  obtain ⟨w,⟨_,j,y,q,hq,rq⟩,x,t,l,b⟩ := (good.and ((ha i).and contact)).exists
  exact apart j i (x.trans_le y).ne' q hq p hp ⟨t,l.trans ((early j hq).below rq),
    b.trans ((early i hp).below rp)⟩

theorem uncountable (hi : κ.IsInaccessible) : ℵ_ 1 < κ := by
  simpa using hi.isSuccLimit.succ_lt hi.aleph0_lt

theorem sequences (hi : κ.IsInaccessible) : κ ^ ℵ₀ = κ := by
  let X := Idx κ
  let Y := ULift.{u} ℕ
  have sm : #(Y × X) ≤ κ := by
    change #(ULift.{u} ℕ × Idx κ) ≤ κ
    rw [mk_prod,lift_id,lift_id,mk_uLift,mk_nat,lift_aleph0,mk_ord_toType,mul_eq_right hi.aleph0_lt.le
      hi.aleph0_lt.le aleph0_pos.ne']
  let g (v : Y → X) : {s : Set (Y × X) // #s < κ} :=
    ⟨range (fun y => (y,v y)),mk_range_le.trans_lt (by simpa [Y] using hi.aleph0_lt)⟩
  have inj : Injective g := by
    intro v w h
    have eq := congrArg Subtype.val h
    funext y
    have m : (y,v y) ∈ (g w).val := eq ▸ (show (y,v y) ∈ (g v).val from ⟨y,rfl⟩)
    obtain ⟨z,hz⟩ := m
    obtain ⟨rfl,e⟩ := Prod.mk.inj hz
    exact e.symm
  have a := (mk_le_of_injective inj).trans (small_subsets hi sm)
  exact le_antisymm (by simpa [Y,X,mk_arrow] using a) (self_le_power _ one_le_aleph0)

/-- No condition on the preservation of the combined order appears
in these hypotheses. The copy, limits and growth all concern K. -/
structure Preparation (C : Series D) (M : Copy C U) where
  inaccessible : κ.IsInaccessible
  tall : Tall U
  large : κ < cof I
  size : ∀ i : I, #(Iio i) ≤ κ
  cc : ChainCondition (succ κ) K
  safe : PosetPreservesRegular K κ
  cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K
  cont : Continuous M
  growth : Growth C

namespace Preparation
variable (F : Preparation C M) (L : Labels D G)
include F

theorem tests (γ : I) : C.Test L γ := by
  have hi := F.inaccessible
  have gt := uncountable hi
  have cc := chain L gt.le (sequences hi) F.cc
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    exact test_of_reflects F.tall hi.aleph0_lt.le F.large (reflects F.cont F.growth
      ⟨hi,gt,F.safe,F.cl,ih⟩ F.large (F.size γ) cc)

theorem preserves : PreservesRegular (Alg L) κ :=
  C.preserves (uncountable F.inaccessible) (sequences F.inaccessible) F.large F.cc F.safe
    (F.tests L)

end Preparation

end BAOmega2.Compare
