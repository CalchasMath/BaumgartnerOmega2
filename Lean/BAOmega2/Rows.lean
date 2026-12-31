module

public import BAOmega2.Agreement
public import BAOmega2.Counting
public import BAOmega2.Models

@[expose] public section

/-! # Lexicographic comparisons of Boolean rows -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Boolean
open Set Cardinal Function Order
variable {B : Type u} [CompleteBooleanAlgebra B] {X : Type u} {p q r : B}

/-- Each strict comparison is the union of the indicated rectangles.
Comparability of distinct points is needed only below the condition
on which the real name is an injection. -/
structure Line (B : Type u) (X : Type u) [CompleteBooleanAlgebra B] where
  lt : X → X → B
  side : ℕ → Bool → X → B
  rect : ∀ x y, lt x y = ⨆ n, side n false x ⊓ side n true y
  strict : ∀ x, lt x x = ⊥
  trans : ∀ x y z, lt x y ⊓ lt y z ≤ lt x z

namespace Line
variable (A : Line B X) {x y z : X}

def Total (p : B) := ∀ x y, x ≠ y → p ≤ A.lt x y ⊔ A.lt y x

theorem asymm (h : p ≤ A.lt x y) (k : p ≤ A.lt y x) : p = ⊥ :=
  bot_unique ((le_inf h k).trans ((A.trans _ _ _).trans (A.strict x).le))

theorem neq (pos : p ≠ ⊥) (h : p ≤ A.lt x y) : x ≠ y := by
  rintro rfl
  exact pos (bot_unique (h.trans (A.strict x).le))

theorem through (h : p ≤ A.lt x y) (k : p ≤ A.lt y z) : p ≤ A.lt x z :=
  (le_inf h k).trans (A.trans _ _ _)

theorem compare (i : ℕ) (h : p ≤ A.side i false x) (k : p ≤ A.side i true y) :
    p ≤ A.lt x y := by
  rw [A.rect]
  exact le_iSup_of_le i (le_inf h k)

theorem separate (pos : p ≠ ⊥) (h : p ≤ A.lt x y) :
    ∃ t ≤ p, t ≠ ⊥ ∧ ∃ i, t ≤ A.side i false x ∧ t ≤ A.side i true y := by
  rw [A.rect] at h
  obtain ⟨i,t,l,hp,b⟩ := choose_sup pos h
  exact ⟨t,l,hp,i,b.trans inf_le_left,b.trans inf_le_right⟩

theorem split (pos : p ≠ ⊥) (total : A.Total p) (ne : x ≠ y) :
    ∃ t ≤ p, t ≠ ⊥ ∧ ∃ i, (t ≤ A.side i false x ∧ t ≤ A.side i true y) ∨
      (t ≤ A.side i false y ∧ t ≤ A.side i true x) := by
  obtain ⟨q,l,ne,h|h⟩ := choose_or pos (total _ _ ne)
  · obtain ⟨t,u,np,i,a⟩ := A.separate ne h
    exact ⟨t,u.trans l,np,i,.inl a⟩
  obtain ⟨t,u,np,i,a⟩ := A.separate ne h
  exact ⟨t,u.trans l,np,i,.inr a⟩

variable {A}

theorem Total.below (h : A.Total p) (le : q ≤ p) : A.Total q :=
  fun _ _ ne => le.trans (h _ _ ne)

def Linked (A C : Line B X) (p : B) (x x' y y' : X) :=
  (p ≤ A.lt x x' ∧ p ≤ C.lt y y') ∨ (p ≤ A.lt x' x ∧ p ≤ C.lt y' y)

variable {C : Line B X} {a b : X}

theorem Linked.below (h : Linked A C p x y a b) (le : q ≤ p) : Linked A C q x y a b :=
  h.imp (fun e => ⟨le.trans e.1, le.trans e.2⟩) (fun e => ⟨le.trans e.1, le.trans e.2⟩)

theorem Linked.flip (h : Linked A C p x y a b) : Linked C A p a b x y :=
  h.imp And.symm And.symm

theorem Linked.ne (h : Linked A C p x y a b) (pos : p ≠ ⊥) : x ≠ y :=
  h.elim (fun l => A.neq pos l.1) (fun l => (A.neq pos l.1).symm)

end Line

/-- For each input tag, src is the vertex to be matched. The two
orientations put that vertex on one or the other of the lines. -/
structure Board (B X : Type u) [CompleteBooleanAlgebra B] where
  line : Bool → Line B X
  src : X → X

namespace Board
section
variable (T : Board B X) {n : ℕ}

abbrev Label := ℕ × Bool
abbrev Box (n : ℕ) := Fin n → Label × Label
def tag (n : ℕ) : Box n ↪ ℕ :=
  ⟨_, Classical.choose_spec (Countable.exists_injective_nat (Box n))⟩

def side (d : Bool) (i : Label) (x : X) := (T.line d).side i.1 i.2 x

def rect (d : Fin n → Bool) (s : Set (Fin n)) (a b : Fin n → X) (c : Box n) : B :=
  ⨅ k ∈ s, T.side (d k) (c k).1 (T.src (a k)) ⊓ T.side (!(d k)) (c k).2 (b k)

def Possible (d : Fin n → Bool) (s : Set (Fin n)) (Z : Box n → B)
    (a b : Fin n → X) (p : B) := ∀ c, p ⊓ T.rect d s a b c ≤ Z c

variable {T} {d : Fin n → Bool} {s : Set (Fin n)} {Z : Box n → B} {a b : Fin n → X}

theorem Possible.below (h : T.Possible d s Z a b p) (le : q ≤ p) :
    T.Possible d s Z a b q := fun c => (inf_le_inf le le_rfl).trans (h c)
end

variable {T : Board B X} {n : ℕ} {d : Fin n → Bool} {s : Set (Fin n)}
  {Z : Box n → B} {g : X → X}

section
variable {a b : Fin n → X} {k : Fin n}

theorem possible_congr {a' b' : Fin n → X}
    (ha : ∀ j ∈ s, a j = a' j) (hb : ∀ j ∈ s, b j = b' j) :
    T.Possible d s Z a b p ↔ T.Possible d s Z a' b' p := by
  have eq (c) : T.rect d s a b c = T.rect d s a' b' c := by
    unfold rect
    apply iInf_congr
    intro j
    apply iInf_congr
    intro hj
    rw [ha _ hj,hb _ hj]
  simp only [Possible,eq]

def Varies (T : Board B X) (d : Fin n → Bool) (s : Set (Fin n)) (Z : Box n → B)
    (a b : Fin n → X) (k : Fin n) (i : ℕ) (q : B) :=
  ∃ y z, q ≤ (T.line (!(d k))).side i false y ∧ q ≤ (T.line (!(d k))).side i true z ∧
    T.Possible d s Z a (update b k y) q ∧ T.Possible d s Z a (update b k z) q

theorem Varies.below {i : ℕ} (h : T.Varies d s Z a b k i p) (le : q ≤ p) :
    T.Varies d s Z a b k i q := by
  obtain ⟨y,z,lo,hi,hy,hz⟩ := h
  exact ⟨y,z,le.trans lo,le.trans hi,hy.below le,hz.below le⟩
end

abbrev Cut := Bool × ℕ × ℕ

def lo (c : Cut) : Label × Label := ((c.2.1,c.1),(c.2.2,c.1))
def hi (c : Cut) : Label × Label := ((c.2.1,!c.1),(c.2.2,!c.1))

def Step (T : Board B X) (d : Bool) (x y : X) (c : Label × Label) :=
  T.side d c.1 (T.src x) ⊓ T.side (!d) c.2 y

def Links (T : Board B X) (d : Bool) (p : B) (x x' y y' : X) :=
  Line.Linked (T.line d) (T.line (!d)) p (T.src x) (T.src x') y y'

section
variable {x x' y y' : X} {e : Bool}

theorem cross (c : Cut) (a : p ≤ T.Step e x y (lo c)) (b : p ≤ T.Step e x' y' (hi c)) :
    T.Links e p x x' y y' := by
  rcases c with ⟨_|_,i,j⟩
  · exact Or.inl ⟨(T.line e).compare i (a.trans inf_le_left) (b.trans inf_le_left),
      (T.line (!e)).compare j (a.trans inf_le_right) (b.trans inf_le_right)⟩
  · exact Or.inr ⟨(T.line e).compare i (b.trans inf_le_left) (a.trans inf_le_left),
      (T.line (!e)).compare j (b.trans inf_le_right) (a.trans inf_le_right)⟩

theorem divide (pos : p ≠ ⊥) (link : T.Links e p x x' y y') :
    ∃ t ≤ p, t ≠ ⊥ ∧ ∃ c, t ≤ T.Step e x y (lo c) ⊓ T.Step e x' y' (hi c) := by
  rcases link with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨q,l,h,i,hx,hx'⟩ := (T.line _).separate pos a
    obtain ⟨t,k,v,j,hy,hy'⟩ := (T.line _).separate h (l.trans b)
    exact ⟨t,k.trans l,v,(false,i,j),le_inf (le_inf (k.trans hx) hy) (le_inf (k.trans hx') hy')⟩
  obtain ⟨q,l,h,i,hx',hx⟩ := (T.line _).separate pos a
  obtain ⟨t,k,v,j,hy',hy⟩ := (T.line _).separate h (l.trans b)
  exact ⟨t,k.trans l,v,(true,i,j),le_inf (le_inf (k.trans hx) hy) (le_inf (k.trans hx') hy')⟩

variable {a b a' b' : Fin n → X}

theorem boxes (pos : p ≠ ⊥) (link : ∀ k ∈ s, T.Links (d k) p (a k) (a' k) (b k) (b' k)) :
    ∃ t ≤ p, t ≠ ⊥ ∧ ∃ c : Fin n → Cut,
      t ≤ T.rect d s a b (lo ∘ c) ∧ t ≤ T.rect d s a' b' (hi ∘ c) := by
  let P k (c : Cut) (t : B) :=
    t ≤ T.Step (d k) (a k) (b k) (lo c) ⊓ T.Step (d k) (a' k) (b' k) (hi c)
  have next : ∀ k ∈ s, ∀ q ≤ p, q ≠ ⊥ → ∃ t ≤ q, t ≠ ⊥ ∧ ∃ c, P k c t := by
    intro k hk q l n
    exact divide (T := T) (e := d k) n (Line.Linked.below (link k hk) l)
  obtain ⟨t,l,v,c,h⟩ := finite_refine (toFinite s) P (fun _ _ _ _ i j => i.trans j) pos next
  exact ⟨t,l,v,c,le_iInf₂ fun k hk => (h k hk).trans inf_le_left,
    le_iInf₂ fun k hk => (h k hk).trans inf_le_right⟩
end

variable {S : Set OmegaOne.{u}} {a b : OmegaOne.{u} → Fin n → X}
    {w : OmegaOne.{u} → B}

def Matched (T : Board B X) (d : Fin n → Bool) (p : B) (a a' b b' : Fin n → X) :=
  ∀ k, (T.src (a k) = T.src (a' k) ∧ b k = b' k) ∨ T.Links (d k) p (a k) (a' k) (b k) (b' k)

end Board

section
open TreeProperty TreeProperty.BV Internal

abbrev Digit := Idx (ℵ₀ : Cardinal.{u})

theorem countable_digit : Countable Digit.{u} :=
  mk_le_aleph0_iff.mp (mk_ord_toType ℵ₀).le

theorem finite_prefix (n : Digit.{u}) : (Iio n).Finite :=
  finite_coe_iff.mp (mk_lt_aleph0_iff.mp (mk_predecessors_lt ℵ₀ n))

abbrev Divider := Σ n : Digit.{u}, Iio n → Bool

theorem index_dividers : ∃ code : ℕ → Divider.{u}, Surjective code := by
  have : Countable Digit.{u} := countable_digit
  have (n : Digit.{u}) : Finite (Iio n) := finite_coe_iff.mpr (finite_prefix n)
  have : Nonempty Digit.{u} := mk_ne_zero_iff.mp ((mk_ord_toType ℵ₀).symm ▸ aleph0_ne_zero)
  have : Nonempty Divider.{u} := ⟨⟨Classical.arbitrary _,fun _ => false⟩⟩
  obtain ⟨f,hf⟩ := (countable_univ (α := Divider.{u})).exists_eq_range univ_nonempty
  exact ⟨f,fun i => show i ∈ range f from hf ▸ mem_univ i⟩

def bit (b : B) (d : Bool) := if d then b else bᶜ

theorem bit_cases (b : B) (hp : p ≠ ⊥) : ∃ q ≤ p, q ≠ ⊥ ∧ ∃ d, q ≤ bit b d := by
  obtain ⟨q,hq,pos,h|h⟩ := choose_or hp (show p ≤ b ⊔ bᶜ by simp)
  · exact ⟨q,hq,pos,true,h⟩
  exact ⟨q,hq,pos,false,h⟩

theorem same_bit {a b : B} {d : Bool} (h : p ≤ bit a d) (k : p ≤ bit b d) :
    p ≤ bihimp a b := by
  refine le_iff_ultra.mpr fun U hi => Ultra.iff_mem.mpr ?_
  cases d with
  | true => exact iff_of_true (U.up h hi) (U.up k hi)
  | false => exact iff_of_false (Ultra.compl_mem.mp (U.up h hi)) (Ultra.compl_mem.mp (U.up k hi))

theorem bit_transfer {a b : B} {d : Bool} (h : p ≤ bit a d) (k : p ≤ bihimp a b) :
    p ≤ bit b d := by
  apply le_iff_ultra.mpr
  intro U hi
  have e := Ultra.iff_mem.mp (U.up k hi)
  cases d with
  | true => exact e.mp (U.up h hi)
  | false => exact Ultra.compl_mem.mpr (mt e.mpr (Ultra.compl_mem.mp (U.up h hi)))

variable {κ : Cardinal.{u}} (R : Internal.Rows B κ) {x y z : Idx κ}

def piece (d : Divider.{u}) (b : Bool) (x : Idx κ) :=
  bit (R x d.1) b ⊓ ⨅ m : Iio d.1, bit (R x m) (d.2 m)

def Hit (p : B) (x y : Idx κ) (n : Digit) :=
  p ≤ (R x n)ᶜ ∧ p ≤ R y n ∧ ∀ m < n, p ≤ bihimp (R x m) (R y m)

theorem hit_lex {n} (h : Hit R p x y n) : p ≤ lex R x y := by
  refine le_iSup_of_le n (le_inf h.1 (le_inf h.2.1 (le_iInf fun m => ?_)))
  split
  · exact h.2.2 m ‹_›
  exact le_top

theorem find_hit (pos : p ≠ ⊥) (l : p ≤ lex R x y) :
    ∃ n, ∃ t ≤ p, t ≠ ⊥ ∧ Hit R t x y n := by
  obtain ⟨n,t,le,h,k⟩ := choose_sup pos l
  refine ⟨n,t,le,h,k.trans inf_le_left,k.trans (inf_le_right.trans inf_le_left),?_⟩
  intro m lt
  have a := k.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ m)))
  rwa [ite_eq_left lt] at a

theorem piece_lex (d : Divider.{u}) (x y : Idx κ) :
    piece R d false x ⊓ piece R d true y ≤ lex R x y := by
  apply hit_lex R (n := d.1)
  refine ⟨inf_le_left.trans inf_le_left,inf_le_right.trans inf_le_left, fun m hm => ?_⟩
  exact same_bit (d := d.2 ⟨m,hm⟩)
    (inf_le_left.trans (inf_le_right.trans (iInf_le _ (⟨m,hm⟩ : Iio d.1))))
    (inf_le_right.trans (inf_le_right.trans (iInf_le _ (⟨m,hm⟩ : Iio d.1))))

theorem lex_rect (c : ℕ → Divider.{u}) (hc : Surjective c) (x y : Idx κ) :
    lex R x y = ⨆ i, piece R (c i) false x ⊓ piece R (c i) true y := by
  refine le_antisymm (by_refinement ?_) (iSup_le fun i => piece_lex R (c i) x y)
  intro t lt pos
  obtain ⟨n,q,lq,pq,a,b,same⟩ := find_hit R pos lt
  obtain ⟨u,le,ne,f,dec⟩ := finite_refine (finite_prefix n)
    (fun i d v => v ≤ bit (R x i) d) (fun _ _ _ _ h k => h.trans k)
    pq (fun i _ _ _ hs => bit_cases (R x i) hs)
  let d : Divider := ⟨n,fun i => f i⟩
  obtain ⟨i,hi⟩ := hc d
  refine ⟨u,le.trans lq,ne,le_iSup_of_le i ?_⟩
  rw [hi]
  exact le_inf (le_inf (le.trans a) (le_iInf fun j => dec j j.property))
    (le_inf (le.trans b) (le_iInf fun j =>
      bit_transfer (dec j j.property) (le.trans (same j j.property))))

theorem lex_strict (x : Idx κ) : lex R x x = ⊥ := by
  by_contra pos
  obtain ⟨_,_,_,n,a,b,_⟩ := find_hit R pos le_rfl
  exact meet_pos n b a inf_compl_eq_bot

theorem lex_trans (x y z : Idx κ) : lex R x y ⊓ lex R y z ≤ lex R x z := by
  apply by_refinement
  intro t l pos
  obtain ⟨i,v,lv,nv,a,b,h⟩ := find_hit R pos (l.trans inf_le_left)
  obtain ⟨j,w,lw,nw,c,d,k⟩ := find_hit R nv (lv.trans (l.trans inf_le_right))
  refine ⟨w,lw.trans lv,nw,?_⟩
  have both (m) (mi : m < i) (mj : m < j) : w ≤ bihimp (R x m) (R z m) :=
    le_iff_ultra.mpr fun U hu => Ultra.iff_mem.mpr
      ((Ultra.iff_mem.mp (U.up (lw.trans (h m mi)) hu)).trans
        (Ultra.iff_mem.mp (U.up (k m mj) hu)))
  rcases lt_trichotomy i j with lt | eq | gt
  · exact hit_lex R (n := i) ⟨lw.trans a,bit_transfer (d := true) (lw.trans b) (k i lt),
      fun m ml => both _ ml (ml.trans lt)⟩
  · subst j
    exact (meet_pos nw (lw.trans b) c inf_compl_eq_bot).elim
  · have same : w ≤ bihimp (R y j) (R x j) := by
      rw [bihimp_comm]
      exact lw.trans (h j gt)
    exact hit_lex R (n := j) ⟨bit_transfer (d := false) c same,d,
      fun m ml => both _ (ml.trans gt) ml⟩

def ofRows : Line B (Idx κ) :=
  ⟨lex R, fun i => piece R (Classical.choose index_dividers i),
    lex_rect R _ (Classical.choose_spec index_dividers),lex_strict R,lex_trans R⟩
end

namespace Line
variable (A : Line B X)

/-- Points bracketed by an upper side of one divider and a lower
side of another. -/
def band (ij : ℕ × ℕ) (z : X) :=
  ⨆ a, ⨆ b, (A.side ij.1 true a ⊓ A.side ij.2 false b) ⊓ (A.lt a z ⊓ A.lt z b)

variable [LinearOrder X] {A}

structure Rich (A : Line B X) (p : B) : Prop where
  total : A.Total p
  left : ∀ x, p ≤ ⨆ y, A.lt y x
  right : ∀ x, p ≤ ⨆ y, A.lt x y
  large : ∀ x y, p ⊓ A.lt x y ≤ often (fun z => A.lt x z ⊓ A.lt z y)

theorem Rich.below (h : A.Rich p) (le : q ≤ p) : A.Rich q :=
  ⟨h.total.below le, fun x => le.trans (h.left x), fun x => le.trans (h.right x),
    fun x y => (inf_le_inf le le_rfl).trans (h.large x y)⟩

variable {x y z : X}

theorem Rich.inside (h : A.Rich p) (pos : p ≠ ⊥) (lt : p ≤ A.lt x y) :
    ∃ z, ∃ q ≤ p, q ≠ ⊥ ∧ q ≤ A.lt x z ∧ q ≤ A.lt z y := by
  have big := (le_inf le_rfl lt).trans (h.large x y)
  obtain ⟨z,t,l,n,v⟩ := choose_sup pos (big.trans (iInf_le _ x))
  obtain ⟨_,q,k,b,u⟩ := choose_sup n v
  exact ⟨z,q,k.trans l,b,u.trans inf_le_left,u.trans inf_le_right⟩

omit [LinearOrder X] in
theorem band_between {i j : ℕ} (lo : p ≤ A.side i false x) (hi : p ≤ A.side j true y)
    (h : p ≤ A.band (i,j) z) : p ≤ A.lt x z ∧ p ≤ A.lt z y := by
  apply le_inf_iff.mp
  apply by_refinement
  intro t l n
  obtain ⟨a,u,m,hu,hx⟩ := choose_sup n (l.trans h)
  obtain ⟨b,v,k,hv,w⟩ := choose_sup hu hx
  have bnd := k.trans (m.trans l)
  have xa := A.compare i (bnd.trans lo) (w.trans (inf_le_left.trans inf_le_left))
  have by' := A.compare j (w.trans (inf_le_left.trans inf_le_right)) (bnd.trans hi)
  exact ⟨v,k.trans m,hv,le_inf
    (A.through xa (w.trans (inf_le_right.trans inf_le_left)))
    (A.through (w.trans (inf_le_right.trans inf_le_right)) by')⟩

/-- Two more interior points produce a countably indexed band forced
to be cofinal in the index order, and confined to the original gap. -/
theorem Rich.band_inside (h : A.Rich p) (pos : p ≠ ⊥) (lt : p ≤ A.lt x y) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ i j, q ≤ A.side i false x ∧ q ≤ A.side j true y ∧
      q ≤ often (A.band (i,j)) := by
  obtain ⟨a,s,ls,ns,xa,ay⟩ := h.inside pos lt
  obtain ⟨b,t,lt',nt,ab,by'⟩ := (h.below ls).inside ns ay
  obtain ⟨u,lu,nu,i,l,a'⟩ := A.separate nt (lt'.trans xa)
  obtain ⟨v,lv,nv,j,b',r⟩ := A.separate nu (lu.trans by')
  have le := lv.trans (lu.trans (lt'.trans ls))
  refine ⟨v,le,nv,i,j,lv.trans l,r,le_iInf fun k => ?_⟩
  have h1 := (le_inf le ((lv.trans lu).trans ab)).trans
    ((h.large a b).trans (iInf_le _ k))
  refine (le_inf le_rfl h1).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun z => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hz => le_iSup₂_of_le z hz ?_
  exact le_iSup₂_of_le a b (inf_le_inf (le_inf (lv.trans a') b') le_rfl)

end Line

section
open TreeProperty

namespace Stage
/-- One tag for each possible source on either line suffices. -/
theorem tags [Infinite X] :
    ∃ (s : X → X) (d : X → Bool), CountableToOne s ∧ ∀ b x, ∃ i, d i = b ∧ s i = x := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat Bool
  let e := ((Embedding.refl X).prodMap (⟨c,hc⟩ : Bool ↪ ℕ)).trans (timesNat X)
  let s := extend e Prod.fst id
  let d := extend e Prod.snd (fun _ => false)
  refine ⟨s,d,fun x => ?_,fun b x => ⟨e (x,b),e.injective.extend_apply _ _ _,e.injective.extend_apply _ _ _⟩⟩
  refine ((countable_range (fun b => e (x,b))).insert x).mono ?_
  intro i h
  change extend e Prod.fst id i = x at h
  by_cases hi : ∃ z, e z = i
  · obtain ⟨⟨y,b⟩,rfl⟩ := hi
    rw [e.injective.extend_apply] at h
    exact Or.inr ⟨b, by rw [← h]⟩
  · rw [extend_apply' _ _ _ hi] at h
    exact Or.inl h

end Stage
end

namespace Line
variable (A : Line B X)

def reverse : Line B X where
  lt x y := A.lt y x
  side i d := A.side i (!d)
  rect x y := by rw [A.rect]; simp [inf_comm]
  strict := A.strict
  trans x y z := (inf_comm _ _).le.trans (A.trans z y x)

variable {A} {s t : Set X}

theorem Total.reverse (a : A.Total p) : A.reverse.Total p :=
  fun _ _ ne => a _ _ ne.symm

theorem Total.peak (a : A.Total p) (hp : p ≠ ⊥) (hs : s.Finite) (ne : s.Nonempty) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ x ∈ s, ∀ y ∈ s, y = x ∨ q ≤ A.lt y x := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ne.elim (by simp)
  | @insert x s hx _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · exact ⟨p,le_rfl,hp,x,mem_insert _ _,by simp⟩
    obtain ⟨q,l,n,y,hy,H⟩ := ih ns
    obtain ⟨r,m,k,h|h⟩ := choose_or n (l.trans (a x y (by rintro rfl; contradiction)))
    · refine ⟨r,m.trans l,k,y,mem_insert_of_mem _ hy,?_⟩
      rintro z (rfl|hz)
      · exact Or.inr h
      exact (H _ hz).imp_right m.trans
    refine ⟨r,m.trans l,k,x,mem_insert _ _,?_⟩
    rintro z (rfl|hz)
    · exact Or.inl rfl
    rcases H _ hz with rfl|w
    · exact Or.inr h
    exact Or.inr (A.through (m.trans w) h)

variable [LinearOrder X]

theorem Rich.gap [Nonempty X] (a : A.Rich p) (hp : p ≠ ⊥) (hs : s.Finite) (ht : t.Finite)
    (sep : ∀ x ∈ s, ∀ y ∈ t, p ≤ A.lt x y) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ l h, q ≤ A.lt l h ∧
      (∀ x ∈ s, x = l ∨ q ≤ A.lt x l) ∧ (∀ y ∈ t, y = h ∨ q ≤ A.lt h y) := by
  have left : ∃ q ≤ p, q ≠ ⊥ ∧ ∃ l, (∀ x ∈ s, x = l ∨ q ≤ A.lt x l) ∧
      ∀ y ∈ t, q ≤ A.lt l y := by
    rcases s.eq_empty_or_nonempty with rfl|ns
    · rcases t.eq_empty_or_nonempty with rfl|nt
      · exact ⟨p,le_rfl,hp,Classical.arbitrary X,by simp,by simp⟩
      obtain ⟨q,l,n,y,_,H⟩ := a.total.reverse.peak hp ht nt
      obtain ⟨x,r,m,k,h⟩ := choose_sup n (l.trans (a.left y))
      refine ⟨r,m.trans l,k,x,by simp,fun z hz => ?_⟩
      rcases H _ hz with rfl|w
      · exact h
      exact A.through h (m.trans w)
    obtain ⟨q,l,n,x,hx,H⟩ := a.total.peak hp hs ns
    exact ⟨q,l,n,x,H,fun y hy => l.trans (sep _ hx y hy)⟩
  obtain ⟨q,l,n,x,H,G⟩ := left
  rcases t.eq_empty_or_nonempty with rfl|nt
  · obtain ⟨y,r,m,k,h⟩ := choose_sup n (l.trans (a.right x))
    exact ⟨r,m.trans l,k,x,y,h,fun z hz => (H _ hz).imp_right m.trans,by simp⟩
  obtain ⟨r,m,k,y,hy,F⟩ := (a.total.reverse.below l).peak n ht nt
  exact ⟨r,m.trans l,k,x,y,m.trans (G _ hy),fun z hz => (H _ hz).imp_right m.trans,F⟩

end Line

open TreeProperty Internal
variable {κ : Cardinal.{u}} {C : Type u} [CompleteBooleanAlgebra C]
  {R : Rows B κ} (L : CompleteLatticeHom B C)

def liftRows (L : CompleteLatticeHom B C) (R : Rows B κ) : Rows C κ :=
  fun x n => L (R x n)

theorem lift_lex (x y) : L (lex R x y) = lex (liftRows L R) x y := by
  simp only [lex,liftRows,map_iSup,map_iInf,map_inf,map_compl,apply_ite L,map_bihimp,map_top]

theorem reflect_le (inj : Injective L) (h : L p ≤ L q) : p ≤ q :=
  inf_eq_left.mp (inj ((map_inf L p q).trans (inf_eq_left.mpr h)))

theorem reflect_full (inj : Injective L) (h : Full (L p) (liftRows L R)) : Full p R := by
  constructor
  · intro x y ne
    apply reflect_le L inj
    rw [map_sup,lift_lex,lift_lex]
    exact h.diff _ _ ne
  · intro x
    apply reflect_le L inj
    simp only [map_iSup,lift_lex]
    exact h.left _
  · intro x
    apply reflect_le L inj
    simp only [map_iSup,lift_lex]
    exact h.right _
  intro x y t
  apply reflect_le L inj
  simp only [map_inf,lift_lex,map_iSup]
  exact h.large x y t

theorem rich (h : Full p R) : (ofRows R).Rich p :=
  ⟨h.diff,h.left,h.right,fun x y => le_iInf (h.large x y)⟩

theorem Line.Linked.align {A D : Line B X} {x y a b : X} (h : Line.Linked A D p x y a b) :
    p ≤ bihimp (A.lt x y) (D.lt a b) := by
  rw [le_bihimp_iff]
  rcases h with h|h
  · exact ⟨inf_le_right.trans h.1,inf_le_right.trans h.2⟩
  exact ⟨(D.asymm inf_le_left (inf_le_right.trans h.2)).le.trans bot_le,
    (A.asymm inf_le_left (inf_le_right.trans h.1)).le.trans bot_le⟩

end BAOmega2.Boolean

namespace BAOmega2.Iteration
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I E : Type u} [LinearOrder I]
open Boolean Internal
variable {κ : Cardinal.{u}}

abbrev Edge (κ : Cardinal.{u}) := Idx κ × Idx κ
abbrev Place (κ : Cardinal.{u}) := Idx κ × Digit.{u}
abbrev Slot (κ : Cardinal.{u}) := Option (Bool × Place κ)
abbrev Length (κ : Cardinal.{u}) := Idx (succ κ)

theorem edge_size (inf : ℵ₀ ≤ κ) : #(Edge κ) ≤ κ :=
  product_le inf (mk_ord_toType κ).le (mk_ord_toType κ).le

theorem place_size (inf : ℵ₀ ≤ κ) : #(Place κ) ≤ κ :=
  product_le inf (mk_ord_toType κ).le ((mk_ord_toType ℵ₀).le.trans inf)

theorem slot_size (inf : ℵ₀ ≤ κ) : #(Slot κ) ≤ κ := by
  apply plus_one inf
  rw [mk_prod,mk_bool,lift_ofNat,lift_uzero]
  have small : (2 : Cardinal.{u}) ≤ ℵ₀ := by simp
  exact (mul_le_mul' (small.trans inf) (place_size inf)).trans_eq (mul_eq_self inf)

def pack {B : Type u} (p : B) (R S : Rows B κ) : Slot κ → B
  | none => p
  | some (false,x,n) => R x n
  | some (true,x,n) => S x n

def unpack {B : Type u} (a : Slot κ → B) (d : Bool) : Rows B κ :=
  fun x n => a (some (d,x,n))

variable {B : Type u} [CompleteBooleanAlgebra B] {p : B} {R : Rows B κ} {x y : Idx κ}

theorem coincide (h : p ≤ (lex R x y ⊔ lex R y x)ᶜ) (n : Digit.{u}) :
    p ≤ bihimp (R x n) (R y n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    refine le_iff_ultra.mpr fun U hp => Ultra.iff_mem.mpr ⟨fun a => by_contra fun b => ?_,fun a => by_contra fun b => ?_⟩
    · have t : p ⊓ ((R y n)ᶜ ⊓ R x n) ∈ U :=
        Ultra.inf_mem.mpr ⟨hp,Ultra.inf_mem.mpr ⟨Ultra.compl_mem.mpr b,a⟩⟩
      have k : p ⊓ ((R y n)ᶜ ⊓ R x n) ≤ lex R y x :=
        hit_lex R (n := n) ⟨inf_le_right.trans inf_le_left,inf_le_right.trans inf_le_right,
          fun m lt => by rw [bihimp_comm]; exact inf_le_left.trans (ih m lt)⟩
      exact Ultra.compl_mem.mp (U.up h hp) (U.up (k.trans le_sup_right) t)
    have t : p ⊓ ((R x n)ᶜ ⊓ R y n) ∈ U :=
      Ultra.inf_mem.mpr ⟨hp,Ultra.inf_mem.mpr ⟨Ultra.compl_mem.mpr b,a⟩⟩
    have k : p ⊓ ((R x n)ᶜ ⊓ R y n) ≤ lex R x y :=
      hit_lex R (n := n) ⟨inf_le_right.trans inf_le_left,inf_le_right.trans inf_le_right,
        fun m lt => inf_le_left.trans (ih m lt)⟩
    exact Ultra.compl_mem.mp (U.up h hp) (U.up (k.trans le_sup_left) t)

end BAOmega2.Iteration
