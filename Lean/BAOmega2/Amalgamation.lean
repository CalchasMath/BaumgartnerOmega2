module

public import BAOmega2.Prediction

@[expose] public section

/-! # Amalgamating a pair over the preparatory forcing -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Relative
section
open Set Cardinal Function Order
open Boolean Over
variable {B : Type u} [CompleteBooleanAlgebra B] {X : Type u} {p q r : B}

/-- The first coordinate of a move is a tag. It specifies the source,
the direction, and the pool of permitted targets. -/
structure Round (B X : Type u) [CompleteBooleanAlgebra B] extends Board B X where
  direction : X → Bool
  allow : X → X → B
  disjoint : ∀ {x y z}, allow x y ⊓ allow z y ≠ ⊥ → x = z
  base : B
  total : ∀ d, (line d).Total base

namespace Round
variable (T : Round B X)

def pt (d : Bool) (e : X × X) :=
  if T.direction e.1 = d then T.src e.1 else e.2

theorem source (e : X × X) : T.pt (T.direction e.1) e = T.src e.1 := by simp [pt]
theorem target (e : X × X) : T.pt (!(T.direction e.1)) e = e.2 := by
  unfold pt
  cases T.direction e.1 <;> rfl

def Agrees (p : B) (e f : X × X) :=
  Line.Linked (T.line false) (T.line true) p (T.pt false e) (T.pt false f) (T.pt true e) (T.pt true f)

theorem side_iff (d : Bool) (e f : X × X) :
    T.Agrees p e f ↔ Line.Linked (T.line d) (T.line (!d)) p
      (T.pt d e) (T.pt d f) (T.pt (!d) e) (T.pt (!d) f) := by
  cases d
  · exact Iff.rfl
  · exact ⟨Line.Linked.flip,Line.Linked.flip⟩

structure Legal (p : B) (M : Set (X × X)) : Prop where
  active : ∀ e ∈ M, p ≤ T.base
  allowed : ∀ e ∈ M, p ≤ T.allow e.1 e.2
  inc : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → T.Agrees p e f

theorem empty (p : B) : T.Legal p ∅ := by constructor <;> simp

section
variable {T} {M N : Set (X × X)} {e f : X × X}

theorem Agrees.symm (h : T.Agrees p e f) : T.Agrees p f e := Or.symm h

theorem Legal.below (h : T.Legal p M) (le : q ≤ p) : T.Legal q M :=
  ⟨fun e he => le.trans (h.active e he),fun e he => le.trans (h.allowed e he),
    fun e he f hf ne => Line.Linked.below (h.inc e he f hf ne) le⟩

theorem Legal.union (a : T.Legal p M) (b : T.Legal p N)
    (cross : ∀ e ∈ M, ∀ f ∈ N, e ≠ f → T.Agrees p e f) : T.Legal p (M ∪ N) := by
  constructor
  · rintro e (he|he)
    · exact a.active e he
    · exact b.active e he
  · rintro e (he|he)
    · exact a.allowed e he
    · exact b.allowed e he
  rintro e (he|he) f (hf|hf) ne
  · exact a.inc e he f hf ne
  · exact cross e he f hf ne
  · exact (cross f hf e he ne.symm).symm
  · exact b.inc e he f hf ne

theorem Legal.unique (h : T.Legal p M) (pos : p ≠ ⊥) (d : Bool) :
    InjOn (T.pt d) M := by
  intro e he f hf eq
  by_contra ne
  exact Line.Linked.ne ((T.side_iff d e f).mp (h.inc _ he _ hf ne)) pos eq

theorem Legal.tags (h : T.Legal p M) (pos : p ≠ ⊥) : InjOn Prod.fst M := by
  intro e he f hf eq
  change e.1 = f.1 at eq
  apply h.unique pos (T.direction e.1) he hf
  rw [T.source e,eq,T.source f]

/-- A pair in the same position of two rows has the same direction.
If its endpoints coincide so do its tags, by disjointness of the pools. -/
theorem same_slot {d : Bool} (pos : p ≠ ⊥) (a : p ≤ T.allow e.1 e.2)
    (b : p ≤ T.allow f.1 f.2) (he : T.direction e.1 = d) (hf : T.direction f.1 = d)
    (h : (T.src e.1 = T.src f.1 ∧ e.2 = f.2) ∨ T.toBoard.Links d p e.1 f.1 e.2 f.2)
    (ne : e ≠ f) : T.Agrees p e f := by
  rcases h with ⟨_,eq⟩|h
  · exact (ne (Prod.ext (T.disjoint (meet_pos pos a (eq.symm ▸ b))) eq)).elim
  apply (T.side_iff d _ _).mpr
  have l (e : X × X) (h : T.direction e.1 = d) : T.pt d e = T.src e.1 := h ▸ T.source e
  have r (e : X × X) (h : T.direction e.1 = d) : T.pt (!d) e = e.2 := h ▸ T.target e
  rw [l _ he,l _ hf,r _ he,r _ hf]
  exact h
end

/-- For comparisons across different positions we use the actual
left and right endpoints of each move. -/
def plain : Board B X := { T.toBoard with src := id }

abbrev Record := Σ n : ℕ, (Fin n → Bool) × (Fin n × Fin n → Board.Cut)

structure Describes (p : B) (M : Set (X × X)) (d : Record) (x : Fin d.1 → X × X) : Prop where
  inj : Injective x
  all : range x = M
  orientation : ∀ i, T.direction (x i).1 = d.2.1 i
  rect : ∀ i j, i ≠ j →
    p ≤ T.plain.Step false (T.pt false (x i)) (T.pt true (x i)) (Board.lo (d.2.2 (i,j))) ⊓
      T.plain.Step false (T.pt false (x j)) (T.pt true (x j)) (Board.hi (d.2.2 (i,j)))

variable {T} {M N : Set (X × X)} {d : Record} {x y : Fin d.1 → X × X}

theorem Describes.mem (h : T.Describes p M d x) (i) : x i ∈ M :=
  h.all ▸ mem_range_self _

theorem Legal.describe (h : T.Legal p M) (pos : p ≠ ⊥) (fin : M.Finite) :
    ∃ (d : Record) (x : Fin d.1 → X × X) (q : B), q ≤ p ∧ q ≠ ⊥ ∧ T.Describes q M d x := by
  have := fin.to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin M
  let x (i : Fin n) := (e.symm i).val
  have inj : Injective x := fun _ _ eq => e.symm.injective (Subtype.ext eq)
  have all : range x = M := by
    refine subset_antisymm (range_subset_iff.mpr fun i => (e.symm i).property) ?_
    intro u hu
    exact ⟨e ⟨u,hu⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩
  let P (ij : Fin n × Fin n) (c : Board.Cut) (t : B) :=
    t ≤ T.plain.Step false (T.pt false (x ij.1)) (T.pt true (x ij.1)) (Board.lo c) ⊓
        T.plain.Step false (T.pt false (x ij.2)) (T.pt true (x ij.2)) (Board.hi c)
  let S := {v : Fin n × Fin n | v.1 ≠ v.2}
  have cover : ∀ v ∈ S, ∀ q ≤ p, q ≠ ⊥ → ∃ t ≤ q, t ≠ ⊥ ∧ ∃ c, P v c t := by
    rintro ⟨i,j⟩ ne q l nq
    have link := (h.below l).inc _ (e.symm i).property _ (e.symm j).property (inj.ne ne)
    exact Board.divide (T := T.plain) (e := false)
      (x := T.pt false (x i)) (x' := T.pt false (x j)) nq link
  obtain ⟨t,l,nz,c,hc⟩ := finite_refine (toFinite S) P (fun _ _ _ _ h k => h.trans k) pos cover
  exact ⟨⟨n, fun i => T.direction (x i).1,c⟩,x,t,l,nz,inj,all,fun _ => rfl,
    fun i j ne => hc (i,j) ne⟩

theorem Describes.join (a : T.Describes p M d x) (b : T.Describes q N d y)
    (h : T.Legal p M) (k : T.Legal q N) (l : r ≤ p) (u : r ≤ q)
    (pos : r ≠ ⊥) (same : T.toBoard.Matched d.2.1 r (Prod.fst ∘ x) (Prod.fst ∘ y) (Prod.snd ∘ x) (Prod.snd ∘ y)) :
    T.Legal r (M ∪ N) := by
  apply (h.below l).union (k.below u)
  rw [← a.all, ← b.all]
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  by_cases e : i = j
  · subst j
    exact same_slot pos (l.trans (h.allowed _ (a.mem i))) (u.trans (k.allowed _ (b.mem i))) (a.orientation _)
      (b.orientation _) (same i) ne
  exact Board.cross (T := T.plain) (e := false) (x := T.pt false (x i)) (x' := T.pt false (y j))
    (d.2.2 (i,j)) (l.trans ((a.rect i j e).trans inf_le_left))
      (u.trans ((b.rect i j e).trans inf_le_right))

theorem Describes.below (a : T.Describes p M d x) (l : q ≤ p) : T.Describes q M d x :=
  ⟨a.inj,a.all,a.orientation,fun i j h => l.trans (a.rect i j h)⟩

/-- For a fixed enumeration, all parts of the description pass to the join. -/
theorem describes_of_dense (pos : p ≠ ⊥)
    (h : ∀ t ≤ p, t ≠ ⊥ → ∃ v ≤ t, v ≠ ⊥ ∧ T.Describes v M d x) :
    T.Describes p M d x := by
  obtain ⟨v,_,_,a⟩ := h p le_rfl pos
  refine ⟨a.inj,a.all,a.orientation,fun i j ne => by_refinement ?_⟩
  intro t l m
  obtain ⟨b,k,r,d⟩ := h _ l m
  exact ⟨b,k,r,d.rect i j ne⟩

end Round
end

section
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Over Boolean
variable {κ : Cardinal.{u}} {P X Y Z : Type u} [Preorder P] {p q r : P} {x : X} {y : Y}
variable {B : Type u} [CompleteBooleanAlgebra B] {b c d : B} {V : Base P B} {w u : X → B}

namespace Round
section
variable {T : Round B X} {I : Type u} {w : I → B} {M : I → Set (X × X)}

/-- Enumerations of a fixed finite set can be assigned natural
numbers. Each row uses its own numbering. -/
theorem number [Nonempty X] (A : Set (X × X)) (fin : A.Finite) (n : ℕ) :
    ∃ e : ℕ → Fin n → X × X, ∀ f, range f = A → ∃ j, e j = f := by
  let S := {f : Fin n → X × X | ∀ i, f i ∈ A}
  let x : Fin n → X × X := Classical.arbitrary _
  have small : S.Countable := countable_pi (fun _ => fin.countable)
  obtain ⟨e,h⟩ := (small.insert x).exists_eq_range (insert_nonempty _ _)
  refine ⟨e,fun f a => ?_⟩
  exact h.subset (Or.inr (show f ∈ S from fun i => a ▸ mem_range_self i))

theorem uniform [Nonempty X] (a : V.Big w) (fin : ∀ i, (M i).Finite)
    (legal : ∀ i, T.Legal (w i) (M i)) :
    ∃ (d : Record) (x : I → Fin d.1 → X × X) (u : I → B),
      V.Big u ∧ (∀ i, u i ≤ w i) ∧ ∀ i, u i ≠ ⊥ → T.Describes (u i) (M i) d (x i) := by
  choose e h using fun i n => number _ (fin i) n
  let A (r : Record × ℕ) (i : I) (b : B) :=
    T.Describes b (M i) r.1 (e i r.1.1 r.2)
  have broad (i) (t : B) (l : t ≤ w i) (n : t ≠ ⊥) :
      ∃ r, ∃ v ≤ t, v ≠ ⊥ ∧ A r i v := by
    obtain ⟨d,x,q,m,u,v⟩ := ((legal i).below l).describe n (fin i)
    obtain ⟨j,rfl⟩ := h i _ x v.all
    exact ⟨(d,j),q,m,u,v⟩
  obtain ⟨⟨d,j⟩,u,b,m,v⟩ := a.choose A (fun _ _ _ _ l n => Describes.below n l) broad
  exact ⟨d,fun i => e i d.1 j,u,b,m,fun i p => describes_of_dense p (v i)⟩
end

open Base

def Amalgamates (T : Round B X) (V : Base P B) :=
  ∀ {I : Type u} (w : I → B) (M : I → Set (X × X)) (R : I → I → Prop),
    V.Big w → V.Few w R → (∀ i, (M i).Finite) → (∀ i, T.Legal (w i) (M i)) →
      ∃ i j, ¬ R i j ∧ ∃ t, t ≠ ⊥ ∧ t ≤ w i ∧ t ≤ w j ∧ T.Legal t (M i ∪ M j)

/-- The earlier weights may all differ. The forbidden relation will
include all pairs with undesired intersections in their later supports. -/
theorem amalgamate (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (cc : V.CC) (T : Round B (Idx κ)) {D : Supply P (Idx κ)} {g : Fn P (Idx κ)}
    (good : Prediction.Good T.toBoard D V cc g) (narrow : CountableToOne T.src)
    (eq : T.allow = D.allow g V) : T.Amalgamates V := by
  have : Infinite (Idx κ) := Over.infinite hi
  intro I w M R big few fin legal
  obtain ⟨d,x,u,a,l,r⟩ := uniform big fin legal
  have laws (i) := (legal i).below (l i)
  by_cases ne : Nonempty (Fin d.1)
  · let L i := Prod.fst ∘ x i
    let F i := Prod.snd ∘ x i
    have inj (i) (p : u i ≠ ⊥) : Injective (L i) :=
      fun _ _ h => (r i p).inj ((laws i).tags p ((r i p).mem _) ((r i p).mem _) h)
    have total (i) (e) : (T.line e).Total (u i) := by
      by_cases pos : u i = ⊥
      · exact fun _ _ _ => pos.le.trans bot_le
      exact (T.total e).below ((laws i).active _ ((r i pos).mem (Classical.choice ne)))
    have choices (i j) : u i ≤ D.allow g V (L i j) (F i j) := by
      by_cases pos : u i = ⊥
      · exact pos.le.trans bot_le
      rw [← eq]
      exact (laws i).allowed _ ((r i pos).mem j)
    obtain ⟨i,j,k,t,pos,v,b,m⟩ := Prediction.compare hi h cc good narrow a (few.mono l)
      inj choices total d.2.1
    exact ⟨i,j,k,t,pos,v.trans (l i),b.trans (l j),
      (r i (ne_bot_of_le_ne_bot pos v)).join (r j (ne_bot_of_le_ne_bot pos b))
        (laws i) (laws j) v b pos m⟩
  have emp (i) (p : u i ≠ ⊥) : M i = ∅ := by
    rw [← (r i p).all]
    exact eq_empty_of_forall_notMem fun _ ⟨j,_⟩ => ne ⟨j⟩
  obtain ⟨i,j,ok,v⟩ := cc.overlap a (few.mono l)
  refine ⟨i,j,ok,_,v,inf_le_left.trans (l i),inf_le_right.trans (l j),?_⟩
  rw [emp i (ne_bot_of_le_ne_bot v inf_le_left),emp j (ne_bot_of_le_ne_bot v inf_le_right),
    union_empty]
  exact T.empty _

end Round

open Board

/-- The permitted moves meet each band which is cofinal on a positive
region. Both orientations use the same assignment of disjoint pools. -/
theorem Covers.hit {J : Type*} {W : J → Idx κ → B} {D : Supply P (Idx κ)}
    (a : Covers W V D) (g : Fn P (Idx κ)) (x : Idx κ) (j : J)
    (pos : b ≠ ⊥) (h : b ≤ often (W j)) :
    ∃ y, ∃ t ≤ b, t ≠ ⊥ ∧ t ≤ D.allow g V x y ∧ t ≤ W j y := by
  obtain ⟨p,m⟩ := V.exists_pos pos
  obtain ⟨q,_,u⟩ := V.refine m
  obtain ⟨r,l,i,e⟩ := (g x).dense q
  obtain ⟨s,k,w⟩ := a i j r
  obtain ⟨y,v,o,np,le⟩ := choose_sup (u s (k.trans l))
    ((inf_le_inf_left _ h).trans w)
  obtain ⟨hy,t,f,n,d⟩ := choose_sup np le
  exact ⟨y,t,f.trans (o.trans inf_le_right),n,(f.trans (o.trans inf_le_left)).trans
    (V.le_up ⟨i,(g x).mono k e,hy⟩),d⟩

namespace Round
def Ready (T : Round B X) :=
  ∀ (d : Bool) (x l h : X) (p : B), p ≤ T.base → p ≠ ⊥ → p ≤ (T.line (!d)).lt l h →
    ∃ t ≤ p, t ≠ ⊥ ∧ ∃ e : X × X, T.pt d e = x ∧ t ≤ T.allow e.1 e.2 ∧
      t ≤ (T.line (!d)).lt l (T.pt (!d) e) ∧ t ≤ (T.line (!d)).lt (T.pt (!d) e) h

theorem prepare (hi : κ.IsInaccessible) (h : Over.Prepared κ P) (cc : V.CC)
    (codes : V.Coded κ) (p : B) (line : Bool → Line B (Idx κ))
    (rich : ∀ d, (line d).Rich p) :
    ∃ T : Round B (Idx κ), T.base = p ∧ T.line = line ∧ T.Amalgamates V ∧ T.Ready := by
  have : Infinite (Idx κ) := Over.infinite hi
  obtain ⟨s,d,narrow,pick⟩ := Stage.tags (X := Idx κ)
  obtain ⟨D,hD⟩ := pools (fun v : Bool × ℕ × ℕ => (line v.1).band v.2) hi h cc
  let board : Board B (Idx κ) := ⟨line,s⟩
  obtain ⟨g,inj,free⟩ := Prediction.choose board D V hi h cc codes
  let A : Round B (Idx κ) := ⟨board,d,D.allow g V,fun {_ _ _} e => D.disjoint g inj e,
    p,fun i => (rich i).total⟩
  refine ⟨A,rfl,rfl,amalgamate hi h cc A free narrow rfl,?_⟩
  intro c x l h q le pos lt
  obtain ⟨u,hu,nu,i,j,a,b,w⟩ := ((rich (!c)).below le).band_inside pos lt
  obtain ⟨z,hz,eq⟩ := pick c x
  obtain ⟨y,t,ht,nt,hy,bt⟩ := hD.hit g z (!c,i,j) nu w
  have gap := Line.band_between (ht.trans a) (ht.trans b) bt
  have src : A.pt c (z,y) = x := (show A.pt c (z,y) = s z from
    (show A.direction (z,y).1 = c from hz) ▸ A.source (z,y)).trans eq
  have dst : A.pt (!c) (z,y) = y := (show A.direction (z,y).1 = c from hz) ▸ A.target (z,y)
  exact ⟨t,ht.trans hu,nt,(z,y),src,hy,dst.symm ▸ gap⟩

end Round
end

open Set Cardinal Function Order
open Boolean Over
variable {B : Type u} [CompleteBooleanAlgebra B] {X : Type u} {p q r : B}

namespace Round
variable (T : Round B X) {M : Set (X × X)}

def cmp (d : Bool) (x : X) (e : X × X) (b : Bool) :=
  if b then (T.line d).lt (T.pt d e) x else (T.line d).lt x (T.pt d e)

variable {T} {d : Bool} {x : X}

theorem Legal.split (a : T.Legal p M) (fin : M.Finite) (hp : p ≠ ⊥)
    (missing : ∀ e ∈ M, T.pt d e ≠ x) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ f : X × X → Bool, ∀ e ∈ M, q ≤ T.cmp d x e (f e) := by
  refine finite_refine fin (fun e b t => t ≤ T.cmp d x e b)
    (fun _ _ _ _ h k => h.trans k) hp ?_
  intro e he q l n
  obtain ⟨t,h,k,hx|hx⟩ := choose_or n ((l.trans (a.active e he)).trans
    (T.total d _ _ (missing e he)))
  · exact ⟨t,h,k,true,hx⟩
  exact ⟨t,h,k,false,hx⟩

theorem Legal.transport (a : T.Legal p M) (hp : p ≠ ⊥) {e f : X × X}
    (he : e ∈ M) (hf : f ∈ M) (h : p ≤ (T.line d).lt (T.pt d e) (T.pt d f)) :
    p ≤ (T.line (!d)).lt (T.pt (!d) e) (T.pt (!d) f) := by
  have ne : e ≠ f := fun eq => (T.line d).neq hp h (congrArg (T.pt d) eq)
  rcases (T.side_iff d _ _).mp (a.inc _ he _ hf ne) with k|k
  · exact k.2
  exact (hp ((T.line d).asymm h k.1)).elim

variable [LinearOrder X] [Nonempty X]

/-- The same extension lemma handles the domain and the range. -/
theorem extend (h : T.Ready) (rich : ∀ d, (T.line d).Rich T.base) (hp : p ≠ ⊥)
    (le : p ≤ T.base) (a : T.Legal p M) (fin : M.Finite) (d : Bool) (x : X) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ N, M ⊆ N ∧ N.Finite ∧ T.Legal q N ∧ ∃ e ∈ N, T.pt d e = x := by
  by_cases done : ∃ e ∈ M, T.pt d e = x
  · exact ⟨p,le_rfl,hp,M,Subset.rfl,fin,a,done⟩
  push Not at done
  obtain ⟨q,l,n,f,hf⟩ := a.split fin hp done
  let side (b) := T.pt (!d) '' {e ∈ M | f e = b}
  have finite (b) : (side b).Finite := (fin.sep _).image _
  have sep : ∀ y ∈ side true, ∀ z ∈ side false, q ≤ (T.line (!d)).lt y z := by
    rintro _ ⟨e,⟨he,be⟩,rfl⟩ _ ⟨g,⟨hg,bg⟩,rfl⟩
    exact (a.below l).transport (d := d) n he hg
      ((T.line d).through (y := x) (be ▸ hf _ he : q ≤ T.cmp d x e true)
        (bg ▸ hf _ hg : q ≤ T.cmp d x g false))
  obtain ⟨r,m,k,y,z,lt,L,U⟩ :=
    ((rich (!d)).below (l.trans le)).gap n (finite _) (finite _) sep
  obtain ⟨v,b,nv,e,src,allow,lo,hi⟩ := h d x y z r (m.trans (l.trans le)) k lt
  have vl := b.trans m
  have vp := vl.trans l
  have single : T.Legal v {e} := by
    constructor <;> simp [vp.trans le,allow]
  refine ⟨v,vp,nv,M ∪ {e},subset_union_left,fin.union (finite_singleton _),
    (a.below vp).union single ?_,e,Or.inr rfl,src⟩
  rintro g hg _ (rfl : _ = e) _
  apply (T.side_iff d _ _).mpr
  rw [src]
  have A := vl.trans (hf g hg)
  cases bg : f g with
  | true =>
    rw [bg] at A
    refine Or.inl ⟨A,?_⟩
    rcases L _ ⟨g,⟨hg,bg⟩,rfl⟩ with u|u
    · exact u.symm ▸ lo
    exact (T.line (!d)).through (b.trans u) lo
  | false =>
    rw [bg] at A
    refine Or.inr ⟨A,?_⟩
    rcases U _ ⟨g,⟨hg,bg⟩,rfl⟩ with u|u
    · exact u.symm ▸ hi
    exact (T.line (!d)).through hi (b.trans u)

end Round

end BAOmega2.Relative
