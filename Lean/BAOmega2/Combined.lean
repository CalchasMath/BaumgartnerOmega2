module

public import BAOmega2.Amalgamation
public import BAOmega2.Product

@[expose] public section

/-! # Finite conditions, complete projections, limits and the reading of names -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Combined
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Boolean Relative
variable {P I E : Type u} [Preorder P] [LinearOrder I]

/-- A coordinate specifies which finite entries are allowed by an
earlier condition. Only strengthening the earlier condition matters
for preservation of an existing entry. -/
structure Rule (P I E : Type u) [Preorder P] where
  run : P → Set (I × E) → Set E → Prop
  empty : ∀ p s, run p s ∅
  mono : ∀ {p q s t m}, q ≤ p → s ⊆ t → run p s m → run q t m

abbrev System (P I E : Type u) [Preorder P] := I → Rule P I E

def blank : Rule P I E := ⟨fun _ _ m => m = ∅, fun _ _ => rfl, fun _ _ h => h⟩

def freeze (F : System P I E) (i : I) : System P I E := fun j => if j < i then F j else blank

theorem freeze_twice (F : System P I E) {i j : I} (lt : j < i) :
    freeze (freeze F i) j = freeze F j := by
  funext k
  by_cases h : k < j
  · simp [freeze,h,h.trans lt]
  simp [freeze,h]

section
open Iteration (col before col_mono before_mono col_empty col_finite)

section
variable {s t : Set (I × E)} {i j : I}

def Valid (F : System P I E) (p : P) (s : Set (I × E)) :=
  ∀ i, (F i).run p (before s i) (col s i)

variable {F : System P I E} {U V : Set I}

theorem Valid.union {p q r : P} (a : Valid F p s) (b : Valid F q t)
    (l : r ≤ p) (u : r ≤ q)
    (h : ∀ i, col s i ⊆ col t i ∨ col t i ⊆ col s i) : Valid F r (s ∪ t) := by
  intro i
  change (F i).run r _ (col s i ∪ col t i)
  rcases h i with k|k
  · rw [union_eq_self_of_subset_left k]
    exact (F i).mono u (before_mono _ subset_union_right) (b i)
  rw [union_eq_self_of_subset_right k]
  exact (F i).mono l (before_mono _ subset_union_left) (a i)

structure Cond (F : System P I E) (U : Set I) where
  base : P
  val : Set (I × E)
  fin : val.Finite
  supp : ∀ a ∈ val, a.1 ∈ U
  ok : Valid F base val

abbrev Past (F : System P I E) (i : I) := Cond (freeze F i) (Iio i)
abbrev All (F : System P I E) := Cond F univ

namespace Cond
instance : Preorder (Cond F U) where
  le p q := p.base ≤ q.base ∧ q.val ⊆ p.val
  le_refl _ := ⟨le_rfl,Subset.rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem subset {p q : Cond F U} (le : p ≤ q) : q.val ⊆ p.val := le.2

theorem ext {p q : Cond F U} (a : p.base = q.base) (e : p.val = q.val) : p = q := by
  cases p
  cases q
  congr

def unit (F : System P I E) (U : Set I) (p : P) : Cond F U :=
  ⟨p,∅,finite_empty,by simp,fun i => (F i).empty _ _⟩

instance [Nonempty P] : Inhabited (Cond F U) := ⟨unit _ _ (Classical.arbitrary _)⟩

def lower (p : Cond F U) {r : P} (l : r ≤ p.base) : Cond F U :=
  ⟨r,p.val,p.fin,p.supp,fun i => (F i).mono l Subset.rfl (p.ok i)⟩

def join (p q : Cond F U) {r : P} (l : r ≤ p.base) (u : r ≤ q.base)
    (h : ∀ i, col p.val i ⊆ col q.val i ∨ col q.val i ⊆ col p.val i) : Cond F U :=
  ⟨r,p.val ∪ q.val,p.fin.union q.fin,fun a k => k.elim (p.supp a) (q.supp a),p.ok.union q.ok l u h⟩

/-- The same set of pairs is a condition of any longer iteration
agreeing through its support. -/
def cast (p : Cond F U) {G : System P I E} (hu : U ⊆ V) (eq : EqOn G F U) : Cond G V where
  base := p.base
  val := p.val
  fin := p.fin
  supp := fun a h => hu (p.supp _ h)
  ok := by
    intro i
    by_cases h : i ∈ U
    · rw [eq h]
      exact p.ok i
    rw [col_empty (s := p.val) (by rintro ⟨a,ha,rfl⟩; exact h (p.supp a ha))]
    exact (G i).empty _ _

def past (p : Cond F U) (i : I) : Past F i where
  base := p.base
  val := before p.val i
  fin := p.fin.sep _
  supp := fun _ h => h.2
  ok := by
    intro j
    by_cases lt : j < i
    · have b : before (before p.val i) j = before p.val j :=
        Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans lt⟩,h.2⟩⟩
      have c : col (before p.val i) j = col p.val j :=
        Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h,lt⟩⟩
      rw [b,c,freeze,ite_eq_left lt]
      exact p.ok j
    rw [col_empty (s := before p.val i) (by rintro ⟨a,ha,rfl⟩; exact lt ha.2)]
    exact (freeze F i j).empty _ _

theorem past_mono (i : I) : Monotone (fun p : Cond F U => p.past i) :=
  fun _ _ le => ⟨le.1,before_mono i le.2⟩

def up (t : Past F i) (hu : Iio i ⊆ U) : Cond F U :=
  t.cast hu (fun _ h => (ite_eq_left h).symm)

end Cond
end

section
variable {F : System P I E} {U : Set I} {i j : I}

namespace Cond
variable {p : Cond F U} {t : Past F i}

theorem up_iff (hu : Iio i ⊆ U) : p ≤ t.up hu ↔ p.past i ≤ t :=
  ⟨fun h => ⟨h.1,fun a ha => ⟨subset h ha,t.supp a ha⟩⟩, fun h => ⟨h.1,fun _ ha => (subset h ha).1⟩⟩

theorem past_up (hu : Iio i ⊆ U) (t : Past F i) : (t.up hu).past i = t :=
  ext rfl (subset_antisymm (fun _ h => h.1) ((up_iff hu).mp le_rfl).2)

theorem past_col (le : t ≤ p.past i) (lt : j < i) : col p.val j ⊆ col t.val j :=
  fun _ h => subset le ⟨h,lt⟩

theorem lift (hu : Iio i ⊆ U) (le : t ≤ p.past i) : ∃ q ≤ p, q.past i ≤ t := by
  have cols : ∀ j, col p.val j ⊆ col (t.up hu).val j ∨ col (t.up hu).val j ⊆ col p.val j := by
    intro j
    by_cases lt : j < i
    · exact Or.inl (past_col le lt)
    exact Or.inr fun e he => (lt (t.supp (j,e) he)).elim
  exact ⟨p.join (t.up hu) le.1 le_rfl cols, ⟨le.1,subset_union_left⟩,
    (up_iff hu).mp ⟨le_rfl,subset_union_right⟩⟩

end Cond

def baseProj (F : System P I E) (U : Set I) : Projection (Cond F U) P where
  toFun q := q.base
  mono _ _ h := h.1
  lift q _ l := ⟨q.lower l,⟨l,Subset.rfl⟩,le_rfl⟩

def over (F : System P I E) (U : Set I) (cl : IsCountablyClosed P) :=
  Base.project (baseProj F U) cl

def proj (F : System P I E) (i : I) : Projection (All F) (Past F i) where
  toFun p := p.past i
  mono := Cond.past_mono _
  lift _ _ h := Cond.lift (subset_univ _) h

abbrev Alg (F : System P I E) := RegularCompletion (All F)
abbrev Prev (F : System P I E) (i : I) := RegularCompletion (Past F i)

abbrev valB {P : Type u} [Preorder P] := regularCompletionMap (P := P)

def embed (F : System P I E) (i : I) : CompleteLatticeHom (Prev F i) (Alg F) :=
  inducedHom (proj F i) valB valB

theorem embed_injective (F : System P I E) (i : I) : Injective (embed F i) :=
  inducedHom_injective valB valB (π := proj F i)
    (fun t => ⟨t.up (subset_univ _),(Cond.past_up _ t).le⟩)

theorem le_embed_iff (p : All F) (b : Prev F i) :
    valB p ≤ embed F i b ↔ valB (p.past i) ≤ b :=
  le_inducedHom_iff (proj F i) valB valB _ _

theorem embed_val (p : Past F i) : embed F i (valB p) = valB (p.up (subset_univ _)) := by
  refine le_antisymm (valB.le_of_forall_le_imp_le ?_) ?_
  · intro q h
    have le := (le_embed_iff q _).mp h
    apply valB.le_of_forall_le_exists_le
    intro r l
    have u := (valB.monotone' (Cond.past_mono i l)).trans le
    obtain ⟨s,hs,hp⟩ := valB.inf_ne_bot_iff.mp (valB.inf_ne_bot_of_le u)
    obtain ⟨a,la,b⟩ := Cond.lift (subset_univ _) hs
    exact ⟨a,la,valB.monotone' ((Cond.up_iff _).mpr (b.trans hp))⟩
  rw [le_embed_iff,Cond.past_up]

namespace Cond
variable {t : Past F i} {m : Set E} {p q : Cond F U}

/-- Add the i-th entry to the given earlier condition. -/
theorem step (hu : Iio i ⊆ U) (hi : i ∈ U) (fin : m.Finite) (ok : (F i).run t.base t.val m) :
    ∃ r : Cond F U, r.past i ≤ t ∧ col r.val i = m ∧ ∀ j, i < j → col r.val j = ∅ := by
  let s := t.val ∪ Prod.mk i '' m
  have after : ∀ j, i < j → col s j = ∅ := by
    intro j lt
    apply eq_empty_of_forall_notMem
    rintro e (h|⟨a,_,eq⟩)
    · exact lt.asymm (t.supp (j,e) h)
    exact lt.ne (Prod.mk.inj eq).1
  have at_i : col s i = m := by
    ext e
    constructor
    · rintro (h|⟨a,ha,eq⟩)
      · exact (lt_irrefl i (t.supp (i,e) h)).elim
      exact (Prod.mk.inj eq).2 ▸ ha
    intro h
    exact Or.inr (mem_image_of_mem _ h)
  have valid : Valid F t.base s := by
    intro j
    rcases lt_trichotomy j i with lt|rfl|lt
    · have eq : col s j = col t.val j := by
        refine subset_antisymm ?_ (col_mono _ subset_union_left)
        rintro e (h|⟨a,_,eq⟩)
        · exact h
        exact (lt.ne (Prod.mk.inj eq).1.symm).elim
      rw [eq]
      exact (F j).mono le_rfl (before_mono _ subset_union_left) ((t.up hu).ok j)
    · rw [at_i]
      exact (F j).mono le_rfl (fun a ha => ⟨Or.inl ha,t.supp a ha⟩) ok
    rw [after j lt]
    exact (F j).empty _ _
  have supp : ∀ a ∈ s, a.1 ∈ U := by
    rintro a (h|⟨e,_,rfl⟩)
    · exact hu (t.supp _ h)
    exact hi
  exact ⟨⟨t.base,s,t.fin.union (fin.image _),supp,valid⟩,
    ⟨le_rfl,fun a ha => ⟨Or.inl ha,t.supp _ ha⟩⟩,at_i,after⟩

/-- If the two tails have disjoint supports, it suffices to solve
the amalgamation problem at and below i. -/
theorem splice (hu : Iio i ⊆ U) (hi : i ∈ U) (fin : m.Finite) (ok : (F i).run t.base t.val m)
    (a : t ≤ p.past i) (b : t ≤ q.past i) (c : col p.val i ⊆ m) (d : col q.val i ⊆ m)
    (tail : ∀ j, i < j → col p.val j = ∅ ∨ col q.val j = ∅) :
    ∃ r ≤ p, r ≤ q ∧ m ⊆ col r.val i := by
  obtain ⟨r,h,e,z⟩ := step hu hi fin ok
  have covered {s : Cond F U} (l : t ≤ s.past i) (u : col s.val i ⊆ m)
      {j} (hj : j ≤ i) : col s.val j ⊆ col r.val j := by
    rcases hj.eq_or_lt with rfl|lt
    · exact u.trans e.ge
    exact (past_col l lt).trans (fun _ hv => (subset h hv).1)
  have left : ∀ j, col r.val j ⊆ col p.val j ∨ col p.val j ⊆ col r.val j := by
    intro j
    rcases le_or_gt j i with le|lt
    · exact Or.inr (covered a c le)
    exact Or.inl ((z j lt).le.trans (empty_subset _))
  have pa : r.base ≤ p.base := h.1.trans a.1
  have qb : r.base ≤ q.base := h.1.trans b.1
  let w := r.join p le_rfl pa left
  have right : ∀ j, col w.val j ⊆ col q.val j ∨ col q.val j ⊆ col w.val j := by
    intro j
    change col r.val j ∪ col p.val j ⊆ col q.val j ∨ col q.val j ⊆ col r.val j ∪ col p.val j
    rcases le_or_gt j i with le|lt
    · exact Or.inr ((covered b d le).trans subset_union_left)
    rcases tail j lt with x|x <;> simp [z j lt,x]
  exact ⟨w.join q le_rfl qb right,⟨pa,fun _ hx => Or.inl (Or.inr hx)⟩,⟨qb,subset_union_right⟩,
    fun _ hx => Or.inl (Or.inl (e.ge hx))⟩

theorem add (hu : Iio i ⊆ U) (hi : i ∈ U) (fin : m.Finite) (ok : (F i).run t.base t.val m)
    (a : t ≤ p.past i) (c : col p.val i ⊆ m) : ∃ r ≤ p, m ⊆ col r.val i := by
  obtain ⟨r,l,_,h⟩ := splice (q := unit _ _ t.base) hu hi fin ok a
    ⟨le_rfl,fun _ h => (False.elim h.1)⟩ c
    (empty_subset _) (fun _ _ => Or.inr rfl)
  exact ⟨r,l,h⟩

end Cond

variable (cl : IsCountablyClosed P)

/-- The earlier conditions carry arbitrary extra restrictions from
the preparation. The relation R records pairs we must avoid. -/
def Works (G : System P I E) (i : I) (A : Rule P I E) :=
  ∀ {X : Type u} (q : X → Cond G (Iio i)) (m : X → Set E)
    (w : X → RegularCompletion P) (R : X → X → Prop),
    (Base.ground cl).Big w → (Base.ground cl).Few w R →
    (∀ a, w a ≤ valB (q a).base) → (∀ a, (m a).Finite) →
    (∀ a, A.run (q a).base (q a).val (m a)) →
      ∃ a b, ¬ R a b ∧ ∃ t ≤ q a, t ≤ q b ∧ A.run t.base t.val (m a ∪ m b)

def Good (F : System P I E) (i : I) := Works cl (freeze F i) i (F i)

theorem Good.earlier (h : Good cl F j) (lt : j < i) : Good cl (freeze F i) j := by
  unfold Good
  rw [freeze_twice _ lt, show freeze F i j = F j from ite_eq_left lt]
  exact h

/-- This is the only limit argument. Even when a prefix has cofinality
ω, the finite common root is either empty or has a last element. -/
theorem at_limit (low : IsLowerSet U) (good : ∀ i ∈ U, Good cl F i)
    {X : Type u} (p : X → Cond F U)
    (big : (Base.ground cl).Big (fun a => valB (p a).base)) :
    ∃ a b, a ≠ b ∧ ∃ r ≤ p a, r ≤ p b := by
  let s (a) := Prod.fst '' (p a).val
  obtain ⟨root,w,fin,a,le,sub,tail⟩ := big.root s (fun a => (p a).fin.image _)
  let R x y := x = y ∨ ¬ s x ∩ s y ⊆ root
  have few : (Base.ground cl).Few w R := ((Base.ground cl).diagonal w).union tail
  have outside (i j) (k : ¬ R i j) (v : I) (h : v ∉ root) :
      col (p i).val v = ∅ ∨ col (p j).val v = ∅ := by
    by_cases m : v ∈ s i
    · exact Or.inr (col_empty fun n => k (Or.inr fun g => h (g ⟨m,n⟩)))
    exact Or.inl (col_empty m)
  rcases root.eq_empty_or_nonempty with rfl|nonempty
  · obtain ⟨i,j,k,o⟩ := Base.CC.overlap (Base.ground_cc cl) a few
    obtain ⟨t,u,v⟩ := valB.inf_ne_bot_iff.mp (ne_bot_of_le_ne_bot o (inf_le_inf (le i) (le j)))
    have comp (l) : col (p i).val l ⊆ col (p j).val l ∨ col (p j).val l ⊆ col (p i).val l := by
      rcases outside i j k l (by simp) with h|h <;> simp [h]
    exact ⟨i,j,fun e => k (Or.inl e),(p i).join (p j) u v comp,
      ⟨u,subset_union_left⟩,⟨v,subset_union_right⟩⟩
  obtain ⟨i,mem,last⟩ := max_on fin nonempty id
  have hi : i ∈ U := by
    obtain ⟨x,d⟩ := a.nonzero
    obtain ⟨z,hz,rfl⟩ := sub x d mem
    exact (p _).supp z hz
  obtain ⟨x,y,d,t,l,u,h⟩ := good i hi (fun x => (p x).past i)
    (fun x => col (p x).val i) w R a few le (fun x => col_finite (p x).fin i)
    (fun x => (p x).ok i)
  obtain ⟨r,ha,hb,_⟩ := Cond.splice (fun _ lt => low (le_of_lt lt) hi) hi
    ((col_finite (p _).fin _).union (col_finite (p _).fin _)) h l u
    subset_union_left subset_union_right (fun j lt => outside x y d j (fun k => lt.not_ge (last _ k)))
  exact ⟨_,_,fun e => d (Or.inl e),r,ha,hb⟩

theorem chain (low : IsLowerSet U) (good : ∀ i ∈ U, Good cl F i) : (over F U cl).CC := by
  apply condition_test valB
  intro K f bad
  apply (Base.project_small (baseProj F U) cl f).mpr
  by_contra m
  obtain ⟨a,b,ne,r,h,k⟩ := at_limit cl low good f m
  exact bad _ _ ne ⟨r,h,k⟩

theorem past_chain (good : ∀ j < i, Good cl F j) : (over (freeze F i) (Iio i) cl).CC :=
  chain cl (IsLowerSet.Iio i) (fun j lt => Good.earlier cl (good j lt) lt)

theorem all_chain (good : ∀ i, Good cl F i) : (over F univ cl).CC :=
  chain cl isLowerSet_univ (fun i _ => good i)
end

section
open Boolean Internal
variable {X : Type u} {F : System P I (X × X)} {i : I}

section
variable {G : System P I (X × X)}
  (A : Round (RegularCompletion (Cond G (Iio i))) X)

def action : Rule P I (X × X) where
  run p s m := ∃ t : Cond G (Iio i), p ≤ t.base ∧ t.val ⊆ s ∧ A.Legal (valB t) m
  empty p s := ⟨Cond.unit _ _ p,le_rfl,empty_subset _,A.empty _⟩
  mono e h := by
    rintro ⟨p,u,l,k⟩
    exact ⟨p,e.trans u,l.trans h,k⟩

theorem action_iff (p : Cond G (Iio i)) (m : Set (X × X)) :
    (action A).run p.base p.val m ↔ A.Legal (valB p) m := by
  refine ⟨?_,fun h => ⟨p,le_rfl,Subset.rfl,h⟩⟩
  rintro ⟨t,u,l,k⟩
  exact k.below (valB.monotone' (show p ≤ t from ⟨u,l⟩))

theorem action_works (cl : IsCountablyClosed P) (ok : A.Amalgamates (over G (Iio i) cl)) :
    Works cl G i (action A) := by
  intro J q m w R big few le fin law
  let π := baseProj G (Iio i)
  let u := Base.restrict π cl q w
  have sub (j) : u j ≤ valB (q j) := inf_le_right
  obtain ⟨a,b,ne,v,n,l',u',h⟩ := ok u m R (Base.restrict_big π cl q w le big)
    (Base.restrict_few π cl q w le few) fin
    (fun j => ((action_iff A _ _).mp (law j)).below (sub j))
  have l := l'.trans (sub a)
  have right := u'.trans (sub b)
  obtain ⟨p,la,k⟩ := valB.exists_le_apply_le_of_le n l
  obtain ⟨r,lr,lb⟩ := valB.inf_ne_bot_iff.mp (valB.inf_ne_bot_of_le (k.trans right))
  exact ⟨a,b,ne,r,lr.trans la,lb,(action_iff A r _).mpr
    (h.below ((valB.monotone' lr).trans k))⟩

variable {T : Round (Prev F i) X} (h : F i = action T)

include h in
theorem legal (p : All F) : T.Legal (valB (p.past i)) (col p.val i) :=
  (action_iff T _ _).mp (h ▸ p.ok i)

include h in
theorem cover [LinearOrder X] [Nonempty X] (supply : T.Ready)
    (rich : ∀ d, (T.line d).Rich T.base) (p : All F) (le : valB p ≤ embed F i T.base)
    (d : Bool) (x : X) :
    ∃ q ≤ p, ∃ e ∈ col q.val i, T.pt d e = x := by
  obtain ⟨v,l,k,m,sub,fin,ok,e,he,eq⟩ := Round.extend supply rich
    (valB.ne_bot _) ((le_embed_iff _ _).mp le) (legal h p) (col_finite p.fin _) d x
  obtain ⟨t,u,w⟩ := valB.exists_le_apply_le_of_le k l
  have run : (F i).run t.base t.val m := by rw [h]; exact (action_iff T _ _).mpr (ok.below w)
  obtain ⟨q,lq,hq⟩ := Cond.add (subset_univ _) (mem_univ _) fin run u sub
  exact ⟨q,lq,e,hq he,eq⟩
end

def paired (T : Round (Prev F i) X) (x y : X) (p : All F) :=
  ∃ e ∈ col p.val i, T.pt false e = x ∧ T.pt true e = y

variable {T : Round (Prev F i) X} {x y : X} {p q : All F}

theorem keep (l : q ≤ p) (k : paired T x y p) : paired T x y q := by
  obtain ⟨e,h,r⟩ := k
  exact ⟨e,col_mono _ (Cond.subset l) h,r⟩

def graph (T : Round (Prev F i) X) (x y : X) := event valB (paired T x y)

variable (h : F i = action T)
include h

omit h in
theorem simultaneous {a b : X} (pos : graph T x a ⊓ graph T y b ≠ ⊥) :
    ∃ p, paired T x a p ∧ paired T y b p := by
  by_contra bad
  exact pos (event_disjoint valB keep keep (fun p l r => bad ⟨p,l,r⟩))

theorem aligned (x y a b : X) : graph T x a ⊓ graph T y b ≤
    embed F i (bihimp ((T.line false).lt x y) ((T.line true).lt a b)) := by
  apply event_pair valB keep keep
  rintro p ⟨e,he,rfl,rfl⟩ ⟨f,hf,rfl,rfl⟩
  refine ⟨p,le_rfl,(le_embed_iff _ _).mpr ?_⟩
  by_cases eq : e = f
  · subst f
    simp [Line.strict]
  exact Line.Linked.align ((legal h p).inc _ he _ hf eq)

variable [LinearOrder X] [Nonempty X] (supply : T.Ready) (rich : ∀ d, (T.line d).Rich T.base)
include supply rich

theorem total (d : Bool) (x : X) : embed F i T.base ≤
    ⨆ y, if d then graph T y x else graph T x y := by
  apply valB.le_of_forall_le_imp_le
  intro p l
  apply valB.le_of_forall_le_exists_le
  intro q m
  obtain ⟨r,k,e,he,hx⟩ := cover h supply rich q ((valB.monotone' m).trans l) d x
  refine ⟨r,k,le_iSup_of_le (T.pt (!d) e) ?_⟩
  cases d
  · exact event_of valB (A := paired T x _) ⟨e,he,hx,rfl⟩
  exact event_of valB (A := paired T _ x) ⟨e,he,rfl,hx⟩

omit h supply rich
variable {κ : Cardinal.{u}} {D : System P I (Idx κ × Idx κ)}
  {A : Round (Prev D i) (Idx κ)} {R S : Rows (Prev D i) κ}

theorem matched [Nonempty (Idx κ)] (act : D i = action A)
    (enough : A.Ready) (orders : ∀ d, (A.line d).Rich A.base)
    (left : A.line false = ofRows R) (right : A.line true = ofRows S) :
    Nonempty (Match (embed D i A.base) (liftRows (embed D i) R) (liftRows (embed D i) S)) := by
  refine ⟨graph A,total act enough orders false,total act enough orders true,?_,?_,?_⟩
  · intro x a b pos
    obtain ⟨p,⟨e,he,rfl,rfl⟩,⟨f,hf,eq,rfl⟩⟩ :=
      simultaneous (ne_bot_of_le_ne_bot pos inf_le_right)
    exact congrArg _ ((legal act p).unique (valB.ne_bot _) false he hf eq.symm)
  · intro a x y pos
    obtain ⟨p,⟨e,he,rfl,rfl⟩,⟨f,hf,rfl,eq⟩⟩ :=
      simultaneous (ne_bot_of_le_ne_bot pos inf_le_right)
    exact congrArg _ ((legal act p).unique (valB.ne_bot _) true he hf eq.symm)
  intro x y a b
  have k := aligned act x y a b
  rw [left,right,map_bihimp] at k
  rw [← lift_lex,← lift_lex]
  exact inf_le_right.trans k
end

variable {F : System P I E} {U : Set I} {i j : I}
open Iteration (finite_size product_le plus_one)

section
variable {X Y Q : Type u} [Preorder Q] {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

abbrev Name (κ : Cardinal.{u}) (X : Type u) := Option (Idx κ → X)

def value (κ : Cardinal.{u}) (f : X → B) : Name κ X → B
  | none => ⊥
  | some a => ⨆ n, f (a n)

namespace Read
open Schedule

theorem encode (size : #X ≤ κ) (f : X → Y) {B : Type u} [CompleteBooleanAlgebra B]
    (g : Y → B) : ∃ n : Name κ Y, value κ g n = ⨆ x, g (f x) := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨none,by simp [value]⟩
  | inr h =>
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (size.trans_eq (mk_ord_toType _).symm)
    refine ⟨some (f ∘ invFun e),le_antisymm (iSup_le fun i => le_iSup (fun x => g (f x)) _)
      (iSup_le fun x => le_iSup_of_le (e x) ?_)⟩
    simp only [comp_apply,leftInverse_invFun e.injective x,le_refl]

theorem settle (t p : P) :
    ∃ q ≤ p, q ≤ t ∨ valB q ⊓ valB t = ⊥ := by
  by_cases a : valB p ⊓ valB t = ⊥
  · exact ⟨p,le_rfl,Or.inr a⟩
  obtain ⟨q,l,h⟩ := valB.inf_ne_bot_iff.mp a
  exact ⟨q,l,Or.inl h⟩

def face (π : Projection Q P) (c : P) := inducedHom π valB valB (valB c)

def atom (φ : Q → Y) (y : Y) := event valB (fun t : Q => φ t = y)

variable {π : Projection Q P} {φ : Q → Y} {c d : P}

theorem mono (π : Projection Q P) (l : d ≤ c) : face π d ≤ face π c :=
  OrderHomClass.mono _ (valB.monotone' l)

/-- Once the projection is fixed, a label determines the Boolean value of a condition. -/
theorem atom_le (flat : ∀ {t q z}, φ q = φ t → z ≤ q → π z ≤ π t → z ≤ t)
    (t : Q) (l : c ≤ π t) : face π c ⊓ atom φ (φ t) ≤ valB t := by
  refine (inf_le_inf_right _ (mono π l)).trans ?_
  unfold atom event
  rw [inf_iSup_eq]
  apply iSup_le
  rintro ⟨q,eq⟩
  apply valB.le_of_forall_le_imp_le
  intro x h
  have b := (le_inducedHom_iff π valB valB _ _).mp (h.trans inf_le_left)
  apply valB.le_of_forall_le_exists_le
  intro y m
  obtain ⟨z,u,v⟩ := valB.inf_ne_bot_iff.mp
    (valB.inf_ne_bot_of_le ((valB.monotone' m).trans (h.trans inf_le_right)))
  obtain ⟨a,d,e⟩ := valB.inf_ne_bot_iff.mp
    (valB.inf_ne_bot_of_le ((valB.monotone' (π.mono (u.trans m))).trans b))
  obtain ⟨w,k,f⟩ := π.lift z a d
  exact ⟨w,k.trans u,valB.monotone' (flat eq (k.trans v) (f.trans e))⟩

theorem discard (π : Projection Q P) (t : Q) (z : valB c ⊓ valB (π t) = ⊥) :
    face π c ⊓ valB t = ⊥ := by
  have e : valB t ≤ face π (π t) := (le_inducedHom_iff π valB valB _ _).mpr le_rfl
  refine bot_unique ((inf_le_inf_left _ e).trans ?_)
  unfold face
  rw [← map_inf,z,map_bot]

/-- A single argument for reading names over the whole base and over the scheduling factor. -/
theorem local_code (π : Projection Q P) (φ : Q → Y) (cl : IsLtClosed (succ κ) P)
    (flat : ∀ {t q z}, φ q = φ t → z ≤ q → π z ≤ π t → z ≤ t)
    (reduce : ∀ {Z : Type u} (f : Z → RegularCompletion Q) (p : P),
      ∃ q ≤ p, ∃ A : Set Z, #A ≤ κ ∧ face π q ⊓ (⨆ z, f z) ≤ ⨆ z ∈ A, f z)
    (b : RegularCompletion Q) (c : P) :
    ∃ d ≤ c, ∃ n : Name κ Y, On (face π d) b (value κ (atom φ) n) := by
  let S := {t : Q | valB t ≤ b}
  have high : b ≤ ⨆ t : S, valB t.val :=
    valB.le_of_forall_le_imp_le fun t e => le_iSup (fun t : S => valB t.val) ⟨t,e⟩
  obtain ⟨q,l,A,a,m⟩ := reduce (fun t : S => valB t.val) c
  let D (r : P) (t : A) := r ≤ (π t.val.val) ∨ valB r ⊓ valB (π t.val.val) = ⊥
  have down : ∀ {d e x}, e ≤ d → D d x → D e x := by
    intro d e x h w
    exact w.imp (h.trans ·) fun u => bot_unique ((inf_le_inf_right _ (valB.monotone' h)).trans u.le)
  obtain ⟨r,u,k⟩ := Over.together_of_size cl (a.trans_lt (lt_succ _)) q D down fun d t => settle (π t.val.val) d
  let T := {t ∈ A | r ≤ π t.val}
  have sz : #T ≤ κ := (mk_le_mk_of_subset (show T ⊆ A from fun _ h => h.1)).trans a
  obtain ⟨n,hn⟩ := encode sz (fun t : T => φ t.val.val) (atom φ)
  refine ⟨r,u.trans l,n,?_⟩
  rw [hn]
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    have g := (inf_le_inf (mono π u) high).trans m
    have h := le_inf (inf_le_left : face π r ⊓ b ≤ face π r) g
    rw [inf_iSup_eq] at h
    refine h.trans (iSup_le fun t => ?_)
    rw [inf_iSup_eq]
    refine iSup_le fun ht => ?_
    rcases k ⟨t,ht⟩ with e|e
    · exact le_iSup_of_le ⟨t,ht,e⟩ (inf_le_right.trans (event_of _ rfl))
    exact (discard π t.val e).le.trans bot_le
  refine le_inf inf_le_left ?_
  rw [inf_iSup_eq]
  exact iSup_le fun t => (atom_le flat t.val.val t.property.2).trans t.val.property

end Read
end

def place (u : U × E) : I × E := (u.1.val,u.2)

omit [LinearOrder I] in
theorem place_inj : Injective (place (U := U) (E := E)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

def label (t : Cond F U) : Finset (U × E) := (t.fin.preimage place_inj.injOn).toFinset

theorem recover (t : Cond F U) : place '' (label t : Set (U × E)) = t.val := by
  simp only [label,Set.Finite.coe_toFinset]
  refine image_preimage_eq_of_subset ?_
  rintro ⟨i,e⟩ h
  exact ⟨(⟨i,t.supp _ h⟩,e),rfl⟩

theorem size {κ : Cardinal.{u}} (F : System P I E)
    (inf : ℵ₀ ≤ κ) (hp : #P ≤ κ) (hu : #U ≤ κ) (he : #E ≤ κ) : #(Cond F U) ≤ κ := by
  let f (t : Cond F U) := (t.base,label t)
  refine (mk_le_of_injective (f := f) ?_).trans
    (product_le inf hp (finite_size inf (product_le inf hu he)))
  intro p q e
  apply Cond.ext (Prod.mk.inj e).1
  rw [← recover p,← recover q,show label p = label q from (Prod.mk.inj e).2]

variable {κ : Cardinal.{u}} {cl : IsCountablyClosed P}

theorem local_list (cc : (over F U cl).CC) (b : RegularCompletion (Cond F U)) (p : P) :
    ∃ q ≤ p, ∃ c : Name ℵ₀ (Finset (U × E)), Schedule.On ((over F U cl).val q) b
      (value ℵ₀ (Read.atom label) c) := by
  refine Read.local_code (κ := ℵ₀) (baseProj F U) label ?_ ?_ ?_ b p
  · rw [succ_aleph0]; exact isLtClosed_aleph_one_iff.mpr cl
  · intro t q z e l h
    refine ⟨h,Subset.trans ?_ l.2⟩
    rw [← recover t,← e,recover]
  intro Z f p
  obtain ⟨q,l,D,a,v⟩ := cc.reduce f p
  exact ⟨q,l,D,le_aleph0_iff_set_countable.mpr a,v⟩

theorem coded (cc : (over F U cl).CC) (inf : ℵ₀ ≤ κ) (pow : κ ^ ℵ₀ = κ)
    (hu : #U ≤ κ) (he : #E ≤ κ) : (over F U cl).Coded κ := by
  let L := ℕ → Name ℵ₀ (Finset (U × E))
  have card : #L ≤ κ := by
    unfold L
    rw [mk_arrow,mk_nat,lift_aleph0,lift_uzero]
    refine (power_le_power_right (plus_one inf ?_)).trans_eq pow
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right (finite_size inf (product_le inf hu he))).trans_eq pow
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (card.trans_eq (mk_ord_toType _).symm)
  let read (v : L) (j : ℕ) := value ℵ₀ (Read.atom (label (F := F) (U := U))) (v j)
  refine ⟨Function.extend e read (fun _ _ => ⊥),fun z p => ?_⟩
  obtain ⟨q,l,m⟩ := Over.meet cl p fun j => local_list cc (z j)
  choose r a f h using m
  refine ⟨q,l,e f,fun j => ?_⟩
  rw [e.injective.extend_apply]
  exact (h j).below ((over F U cl).mono (a j))
end

abbrev Raw (P I E : Type u) := P × Finset (I × E)
abbrev Code (P I E : Type u) (κ : Cardinal.{u}) := Name κ (Raw P I E)

open Iteration (product_le plus_one finite_size Edge Place Slot Length edge_size slot_size place_size pack unpack coincide col before col_mono before_mono col_empty col_finite)
open Internal
variable {κ : Cardinal.{u}}

abbrev Task (P I : Type u) (κ : Cardinal.{u}) := Slot κ → Code P I (Edge κ) κ

omit [Preorder P] in
theorem task_size {μ : Cardinal.{u}} (inf : ℵ₀ ≤ κ) (le : succ κ ≤ μ)
    (pow : μ ^ κ = μ) (hp : #P ≤ μ) : #(Task P (Length κ) κ) ≤ μ := by
  have k := (le_succ κ).trans le
  have a := inf.trans k
  have b := product_le a ((mk_ord_toType (succ κ)).le.trans le) ((edge_size inf).trans k)
  have raw := product_le a hp (finite_size a b)
  have s : #(Code P (Length κ) (Edge κ) κ) ≤ μ := by
    apply plus_one a
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right raw).trans_eq pow
  unfold Task
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right s).trans ((power_le_power_left
    (aleph0_pos.trans_le a).ne' (slot_size inf)).trans_eq pow)

end BAOmega2.Combined
