module

public import BAOmega2.Over

@[expose] public section

/-! # Sparse families and free injections over the base -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Sparsify
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Over
variable {κ : Cardinal.{u}} {P X Y Z : Type u} [Preorder P] {p q r : P} {x : X} {y : Y}
variable {J : Type u} {a b c i j k v w : Idx κ} {t u : X}

structure Row (P X : Type u) [Preorder P] where
  set : X → ElementName P (Counted X)
  self : ∀ {p x A}, (set x).read p A → x ∈ A.val

namespace Row
variable [Infinite X] (C : Coding P X) (x : X) (R : Row P X)

def point (i : X) : ElementName P X :=
  ((R.set i).bind C.code).map (fun c => Sparse.triple X (x,i,c))

def hits (L : X → P → X → Prop) (p : P) (i : X) :=
  ∃ A c, (R.set i).read p A ∧ (C.code A).read p c ∧
    ∃ t ∈ A.val, L t p (Sparse.triple X (x,i,c))

variable {C x R}

theorem points {z t' y : X} {S : Row P X} (u : (point C x R t).read p y)
    (v : (point C z S t').read q y) : x = z ∧ t = t' := by
  obtain ⟨c,_,rfl⟩ := u
  obtain ⟨d,_,eq⟩ := v
  obtain ⟨a,b⟩ := Prod.mk.inj ((Sparse.triple X).injective eq.symm)
  exact ⟨a,(Prod.mk.inj b).1⟩

end Row

theorem sequence (cl : IsCountablyClosed P) (t : ℕ → Fn P X)
    (e : ∀ x, t 0 x = ElementName.const P x) :
    ∃ R : Row P X, ∀ p i A, (R.set i).read p A →
      ∃ f : ℕ → X, (∀ n, (t n i).read p (f n)) ∧ A.val = range f := by
  let good (i : X) (p : P) (A : Counted X) :=
    ∃ f : ℕ → X, (∀ n, (t n i).read p (f n)) ∧ A.val = range f
  have dense (i : X) (p : P) : ∃ q ≤ p, ∃ A, good i q A := by
    have h (n) := (t n i).dense
    obtain ⟨q,l,r⟩ := together cl p (A := fun n p => ∃ x, (t n i).read p x)
      h (fun n _ _ u ⟨x,a⟩ => ⟨x,(t n i).mono u a⟩)
    choose f a using r
    exact ⟨q,l,⟨range f,countable_range _⟩,f,a,rfl⟩
  choose m h using fun i => ElementName.choose_mono (good i) (dense i)
    (fun l ⟨f,a,g⟩ => ⟨f,fun _ => (t _ _).mono l (a _),g⟩)
  refine ⟨⟨m,?_⟩,fun p i => h i p⟩
  intro p x A u
  obtain ⟨f,g,a⟩ := h _ _ _ u
  have b := g 0
  rw [e] at b
  exact a.symm ▸ mem_range.mpr ⟨0,b⟩

theorem one (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    [Infinite (Idx κ)] (C : Coding P (Idx κ)) (x : Idx κ) (e : J ↪ Idx κ)
    (L : J → Idx κ → P → Idx κ → Prop) (l : ∀ a i, Tiny (L a i))
    (m : ∀ a i, Persists (L a i)) :
    ∃ R : Row P (Idx κ), ∀ a, Tiny (Row.hits C x R (L a)) := by
  let U (t : Fn P (Idx κ)) (a : J) (i : Idx κ) (p : P) (r : Idx κ) :=
    ∃ w, (t i).read p w ∧ ∃ y, L a w p y ∧ C.box ((Sparse.triple _).symm y).2.2 p r
  have step (t : Fn P (Idx κ)) := lists h hi e (U t)
    (fun a i => (Tiny.name (t i)).bind (closed h) fun w =>
      (l a w).bind (closed h) fun y => C.small _)
    (fun a i _ _ u _ ⟨w,d,y,k,v⟩ =>
      ⟨w,(t i).mono u d,y,m a _ u k,C.down _ u v⟩)
  choose next _ good using step
  let t : ℕ → Fn P (Idx κ) := Nat.rec (ElementName.const P) (fun _ => next)
  obtain ⟨R,r⟩ := sequence (closed h) t (fun _ => rfl)
  refine ⟨R,fun a => ?_⟩
  apply (Tiny.sum (closed h) (fun n => good (t n) a)).mono
  rintro p i ⟨A,c,f,g,w,d,z⟩
  obtain ⟨q,b,a'⟩ := r _ _ _ f
  obtain ⟨n,rfl⟩ := a'.subset d
  refine ⟨n,q (n+1),b (n+1),q n,b n,_,z,?_⟩
  simp only [Equiv.symm_apply_apply]
  exact C.sub g (a'.symm.subset (mem_range_self _))

structure Graph (P X : Type u) [Preorder P] where
  link : X → P → X → Prop
  down : ∀ x, Persists (link x)
  few : ∀ x, Tiny (link x)
  symm : ∀ {x y p}, link x p y → link y p x

def codes (C : Coding P X) (A : P → X → Prop) (p : P) (c : X) :=
  ∃ T : Counted X, (∀ y ∈ T.val, A p y) ∧ (C.code T).read p c

theorem few_codes {A : P → X → Prop} (C : Coding P X) (a : Tiny A) :
    Tiny (codes C A) := by
  intro p
  obtain ⟨q,l,b⟩ := a p
  obtain ⟨r,m,d⟩ := C.few ⟨_,b⟩ q
  refine ⟨r,m.trans l,d.mono ?_⟩
  rintro v ⟨w,g,T,u,e⟩
  exact ⟨w,g,T,fun y h => ⟨w,g.trans m,u y h⟩,e⟩

section
variable [Infinite X] (C : Coding P X) (G : Graph P X) (y : X) (R : Row P X) (A : P → X → Prop)

def past (p : P) (v : X) :=
  ∃ k, A p k ∧ ∃ u, (Row.point C y R k).read p u ∧ G.link u p v

def future (p : P) (v : X) :=
  ∃ k, A p k ∧ ∃ c, codes C A p c ∧ G.link (Sparse.triple X (y,k,c)) p v

theorem few_past (cl : IsCountablyClosed P) (a : Tiny A) :
    Tiny (past C G y R A) :=
  a.bind cl (fun k => (Tiny.name (Row.point C y R k)).bind cl G.few)

theorem few_future (cl : IsCountablyClosed P) (a : Tiny A) :
    Tiny (future C G y A) :=
  a.bind cl (fun _ => (few_codes C a).bind cl (fun _ => G.few _))

theorem past_mono (a : Persists A) : Persists (past C G y R A) := by
  rintro p q h v ⟨k,u,t,r,e⟩
  exact ⟨k,a h u,t,(Row.point _ _ _ _).mono h r,G.down _ h e⟩

theorem future_mono (a : Persists A) : Persists (future C G y A) := by
  rintro p q h v ⟨k,u,c,⟨T,d,r⟩,e⟩
  exact ⟨k,a h u,c,⟨T,fun _ z => a h (d _ z),(C.code _).mono h r⟩,G.down _ h e⟩
end

variable [Infinite (Idx κ)] (C : Coding P (Idx κ)) (R : Ranking P κ)
variable (G : Graph P (Idx κ)) (S T : Row P (Idx κ))

def forwards (x y b : Idx κ) :=
  Row.hits C x S (fun i => future C G y (R.cut b i))

def backwards (x y b : Idx κ) :=
  Row.hits C y T (fun i => past C G x S (R.cut b i))

theorem rows (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (D : Idx κ → Graph P (Idx κ)) :
    ∃ F : Idx κ → Row P (Idx κ), ∀ x y, x < y → ∀ k b,
      Tiny (forwards C R (D k) (F x) x y b) ∧
        Tiny (backwards C R (D k) (F x) (F y) x y b) := by
  let X := Idx κ
  let empty : Row P X :=
    ⟨fun i => .const P ⟨{i},countable_singleton _⟩,fun {p i A} e => by
      change A = _ at e
      subst A
      exact mem_singleton _⟩
  have : Nonempty (Row P X) := ⟨empty⟩
  let Q (y : X) (f : Iio y → Row P X) (T : Row P X) :=
    (∀ k x b, Tiny (forwards C R (D k) T y x b)) ∧
    ∀ x : Iio y, ∀ k b, Tiny (backwards C R (D k) (f x) T x y b)
  have step (y : X) (f : Iio y → Row P X) : ∃ T, Q y f T := by
    let prior (x : X) := if e : x < y then f ⟨x,e⟩ else empty
    let L (v : X × X × X) (i : X) (p : P) (z : X) :=
      future C (D v.1) v.2.1 (R.cut v.2.2 i) p z ∨
        past C (D v.1) v.2.1 (prior v.2.1) (R.cut v.2.2 i) p z
    have u (v i) : Tiny (L v i) := by
      have l := R.few_cut (closed h) v.2.2 i
      exact (few_future _ _ _ _ (closed h) l).either (few_past _ _ _ _ _ (closed h) l)
    have m (v i) : Persists (L v i) := fun _ _ e _ a =>
      a.imp (fun d => future_mono _ _ _ _ (R.cut_mono _ _) e d)
        (fun d => past_mono _ _ _ _ _ (R.cut_mono _ _) e d)
    obtain ⟨T,t⟩ := one hi h C y (Sparse.triple _).toEmbedding L u m
    refine ⟨T,fun k x b => (t (k,x,b)).mono ?_,fun x k b => (t (k,x,b)).mono ?_⟩
    · rintro p i ⟨a,c,w,l,j,e,r⟩
      exact ⟨a,c,w,l,j,e,Or.inl r⟩
    rintro p i ⟨a,c,w,l,j,e,r⟩
    refine ⟨a,c,w,l,j,e,Or.inr ?_⟩
    have a' : prior x.val = f x := dite_eq_left (show x.val < y from x.property)
    exact a'.symm ▸ r
  obtain ⟨F,b⟩ := exists_recursion (Y := fun _ => Row P X) Q (fun i f _ => step i f)
  exact ⟨F,fun x y l k i => ⟨(b x).1 k y i,(b y).2 ⟨x,l⟩ k i⟩⟩

section
variable (x y : Idx κ)

def edge (i j : Idx κ) (p : P) := ∃ v w,
  (Row.point C x S i).read p v ∧ (Row.point C y T j).read p w ∧ G.link v p w

theorem exchange {p : P} {i j : Idx κ} (m : edge C G S T x y i j p) :
    edge C G T S y x j i p := by
  obtain ⟨v,w,a,b,h⟩ := m
  exact ⟨w,v,b,a,G.symm h⟩

theorem deeper {p q : P} {i j : Idx κ} (l : q ≤ p) (m : edge C G S T x y i j p) :
    edge C G S T x y i j q := by
  obtain ⟨v,w,a,b,h⟩ := m
  exact ⟨v,w,(Row.point _ _ _ _).mono l a,(Row.point _ _ _ _).mono l b,G.down _ l h⟩

theorem neighbours (cl : IsCountablyClosed P) (i) :
    Tiny (fun p j => edge C G S T x y i j p) := by
  apply (((Tiny.name (Row.point C x S i)).bind cl G.few).image
    (fun v => ((Sparse.triple (Idx κ)).symm v).2.1)).mono
  rintro p j ⟨v,w,a,⟨c,_,rfl⟩,h⟩
  exact ⟨_,⟨v,a,h⟩,by simp⟩

omit [Infinite (Idx κ)] in
theorem from_few {E : P → X → Prop} {A : X → P → Y → Prop}
    (cl : IsCountablyClosed P) (a : Tiny E) (u : ∀ x, Tiny (A x)) :
    Tiny (fun p (z : X × Y) => E p z.1 ∧ A z.1 p z.2) := by
  apply (a.bind cl (fun i => (u i).image (Prod.mk i))).mono
  rintro p ⟨x,y⟩ ⟨m,l⟩
  exact ⟨x,m,y,l,rfl⟩

theorem bad_pairs (cl : IsCountablyClosed P) (b : Idx κ)
    (a : Tiny (forwards C R G S x y b)) (v : Tiny (backwards C R G S T x y b)) :
    Tiny (fun p (z : Idx κ × Idx κ) => edge C G S T x y z.1 z.2 p ∧
      (forwards C R G S x y b p z.1 ∨ backwards C R G S T x y b p z.2)) := by
  have m := from_few cl a (neighbours C G S T x y cl)
  have n := (from_few cl v (neighbours C G T S y x cl)).image Prod.swap
  apply (m.either n).mono
  rintro p z ⟨d,u|u⟩
  · exact Or.inl ⟨u,d⟩
  exact Or.inr ⟨z.swap,⟨u,exchange _ _ _ _ _ _ d⟩,rfl⟩

def fits (T : Row P (Idx κ)) (b j : Idx κ) (p : P) :=
  ∃ A, (T.set j).read p A ∧ A.val ⊆ Iio b

def limited (b : Idx κ) (p : P) (z : Idx κ × Idx κ) :=
  edge C G S T x y z.1 z.2 p ∧ z.1 < b ∧ fits T b z.2 p

theorem few_here (cl : IsCountablyClosed P) (b : Idx κ)
    (a : Tiny (forwards C R G S x y b)) (v : Tiny (backwards C R G S T x y b)) :
    Tiny (limited C G S T x y b) := by
  apply (bad_pairs C R G S T x y cl b a v).weaken
  rintro p ⟨i,j⟩ ⟨m,low,A,d,sub⟩
  change i < b at low
  change (T.set j).read p A at d
  have : Countable A.val := A.property.to_subtype
  obtain ⟨r,l,α,t⟩ := (R.rank b i).dense p
  obtain ⟨q,k,g,w⟩ := decide cl r (fun z : A.val => R.rank b z)
  have u := k.trans l
  have e : edge C G S T x y i j q := deeper C G S T x y u m
  refine ⟨q,u,e,?_⟩
  obtain ⟨v,z,hx,hy,h⟩ := e
  obtain ⟨c,⟨B,m',c'⟩,rfl⟩ := hy
  obtain rfl := (T.set j).unique ((T.set _).mono u d) m'
  by_cases cond : ∃ z : A.val, α ≤ g z
  · obtain ⟨z,f⟩ := cond
    exact Or.inr ⟨A,c,m',c',z.val,z.property,i,
      R.below low ((R.rank _ _).mono k t) (w z) f,v,hx,h⟩
  have all : ∀ z ∈ A.val, R.cut b i q z :=
    fun z hz => R.below (sub hz) (w ⟨z,hz⟩) ((R.rank _ _).mono k t)
      (le_of_not_ge (fun o => cond ⟨⟨z,hz⟩,o⟩))
  obtain ⟨e,⟨U,u,e'⟩,rfl⟩ := hx
  exact Or.inl ⟨U,e,u,e',i,S.self u,j,all j (T.self m'),c,⟨A,all,c'⟩,G.symm h⟩

def active (p : P) (j : Idx κ) := ∃ i, edge C G S T x y i j p

def request (j : Idx κ) (p : P) (i : Idx κ) :=
  edge C G T S y x j i p ∨ ∃ A, (T.set j).read p A ∧ i ∈ A.val

theorem request_down (j) : Persists (request C G S T x y j) := by
  rintro _ _ l i (e|⟨A,m,n⟩)
  · exact Or.inl (deeper _ _ _ _ _ _ l e)
  exact Or.inr ⟨A,(T.set _).mono l m,n⟩

theorem request_few (cl : IsCountablyClosed P) (j) : Tiny (request C G S T x y j) :=
  (neighbours C G T S y x cl j).either (Tiny.read (T.set j) (A := Subtype.val) (fun A => A.property))

def pairs (p : P) (z : Idx κ × Idx κ) := edge C G S T x y z.1 z.2 p

theorem collisions (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (a : ∀ b, Tiny (limited C G S T x y b)) : Tiny (pairs C G S T x y) := by
  have small : Tiny (active C G S T x y) := by
    apply Over.global h hi
    · rintro _ _ l j ⟨i,m⟩
      exact ⟨i,deeper _ _ _ _ _ _ l m⟩
    intro c p
    obtain ⟨q,l,b,t⟩ := Tiny.bound (A := fun j : Iio c => request C G S T x y j)
      h hi (mk_predecessors_lt _ c) (fun j => request_few C G S T x y (closed h) j)
      (fun j => request_down C G S T x y j) p
    obtain ⟨r,u,d⟩ := (a b).image Prod.snd q
    refine ⟨r,u.trans l,d.mono ?_⟩
    rintro j ⟨v,m,⟨i,e⟩,k⟩
    have w := t v (m.trans u) ⟨j,k⟩
    obtain ⟨_,_,_,⟨_,⟨A,g,_⟩,_⟩,_⟩ := show edge C G S T x y i j v from e
    exact ⟨v,m,(i,j),⟨e,w i (Or.inl (exchange _ _ _ _ _ _ e)),
      A,g,fun z n => w z (Or.inr ⟨A,g,n⟩)⟩,rfl⟩
  apply ((from_few (closed h) small (neighbours C G T S y x (closed h))).image Prod.swap).mono
  exact fun _ z e => ⟨z.swap,⟨⟨z.1,e⟩,exchange _ _ _ _ _ _ e⟩,rfl⟩
end

theorem grid (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (C : Coding P (Idx κ)) (D : Idx κ → Graph P (Idx κ)) :
    ∃ F : Idx κ → Row P (Idx κ), ∀ a x y, x ≠ y → Tiny (pairs C (D a) (F x) (F y) x y) := by
  obtain ⟨R⟩ := ranking h
  obtain ⟨F,e⟩ := rows C R hi h D
  have small (x y : Idx κ) (m : x < y) (a) :=
    collisions C (D a) (F x) (F y) x y hi h
      (fun b => few_here C R (D a) (F x) (F y) x y (closed h) b
        (e _ _ m a b).1 (e _ _ m a b).2)
  refine ⟨F,fun a x y u => ?_⟩
  rcases u.lt_or_gt with l|l
  · exact small _ _ l _
  exact ((small _ _ l a).image Prod.swap).mono fun _ z m =>
    ⟨z.swap,exchange _ _ _ _ _ _ m,rfl⟩

variable (F : Idx κ → Row P (Idx κ)) (x y : Idx κ) (a b : Fn P (Idx κ))

def first (v : Idx κ × Idx κ) := ((square (Idx κ)).symm v.1).1
def last (v : Idx κ × Idx κ) := ((square (Idx κ)).symm v.2).2

def leftList (y x : Idx κ) (p : P) (i : Idx κ) :=
  x ≠ y ∧ ∃ z, pairs C G (F x) (F y) x y p z ∧ first z = i

def rightList (p : P) (j : Idx κ) :=
  ∃ x, Meets a (leftList C G F y) p x ∧
    ∃ z, pairs C G (F x) (F y) x y p z ∧ last z = j

def pick (y : Idx κ) (j : Idx κ) :=
  (a y).bind fun i => Row.point C y (F y) (square _ (i,j))

def result (y : Idx κ) := (b y).bind (pick C F a y)

theorem pick_key {p q} (r : (pick C F a x i).read p v) (t : (pick C F a y j).read q v) :
    x = y ∧ i = j := by
  obtain ⟨_,_,d⟩ := r
  obtain ⟨_,_,e⟩ := t
  obtain ⟨u,w⟩ := Row.points d e
  exact ⟨u,(Prod.mk.inj ((square _).injective w)).2⟩

theorem separate : Separated (result C F a b) := by
  rintro p x y v ⟨_,_,r⟩ ⟨_,_,t⟩
  exact (pick_key C F x y a r t).1

def unary (L : Idx κ → P → Idx κ → Prop) (y : Idx κ) (p : P) (j : Idx κ) :=
  ∃ v, (pick C F a y j).read p v ∧ L y p v

theorem unary_small {L : Idx κ → P → Idx κ → Prop} (l : Tiny (L y)) :
    Tiny (unary C F a L y) := by
  intro p
  obtain ⟨q,u,e⟩ := l p
  let S (v : Idx κ) := {j | ∃ r ≤ q, (pick C F a y j).read r v}
  have f (v) : (S v).Countable := Set.Subsingleton.countable (by
    rintro i ⟨_,_,r⟩ j ⟨_,_,t⟩
    exact (pick_key C F y y a r t).2)
  refine ⟨q,u,(e.biUnion (fun v _ => f v)).mono ?_⟩
  rintro i ⟨r,m,v,d,h⟩
  exact mem_iUnion₂.mpr ⟨v,⟨_,m,h⟩,r,m,d⟩

theorem left_down : Persists (leftList C G F y x) := by
  rintro _ _ l i ⟨u,z,m,rfl⟩
  exact ⟨u,z,deeper _ _ _ _ _ _ l m,rfl⟩

theorem right_down : Persists (rightList C G F y a) := by
  rintro _ _ l i ⟨x,⟨v,m,d⟩,z,u,rfl⟩
  exact ⟨x,⟨v,(a _).mono l m,left_down C G F x y l d⟩,z,deeper _ _ _ _ _ _ l u,rfl⟩

theorem unary_down {L : Idx κ → P → Idx κ → Prop} (l : Persists (L y)) :
    Persists (unary C F a L y) := by
  rintro _ _ u i ⟨v,m,t⟩
  exact ⟨v,(pick C F a y i).mono u m,l u t⟩

section
variable (small : ∀ x y, x ≠ y → Tiny (pairs C G (F x) (F y) x y))
include small

theorem left_small : Tiny (leftList C G F y x) := by
  by_cases e : x = y
  · exact (Tiny.fixed (countable_empty : (∅ : Set (Idx κ)).Countable)).mono
      fun _ _ a => (a.1 e).elim
  exact ((small x y e).image first).mono fun _ _ a => a.2

theorem right_small (cl : IsCountablyClosed P)
    (t : Tiny (Meets a (leftList C G F y))) : Tiny (rightList C G F y a) := by
  let E (x : Idx κ) (p : P) (j : Idx κ) :=
    x ≠ y ∧ ∃ z, pairs C G (F x) (F y) x y p z ∧ last z = j
  have m (x) : Tiny (E x) := by
    by_cases e : x = y
    · exact (Tiny.fixed (countable_empty : (∅ : Set (Idx κ)).Countable)).mono
        fun _ _ a => (a.1 e).elim
    exact ((small x y e).image last).mono fun _ _ a => a.2
  apply (t.bind cl m).mono
  rintro p i ⟨x,d,r⟩
  have e : x ≠ y := by obtain ⟨_,_,v,_⟩ := d; exact v
  exact ⟨x,d,e,r⟩
end

def clash (G : Graph P X) (g : Fn P X) (p : P) (y : X) :=
  ∃ x, x ≠ y ∧ ∃ v w, (g y).read p v ∧ (g x).read p w ∧ G.link v p w

theorem account (m : clash G (result C F a b) p y) :
    Meets b (fun y => rightList C G F y a) p y := by
  obtain ⟨x,u,v,w,⟨j,d,i,l,h⟩,⟨j',d',i',l',k⟩,g⟩ := m
  let z := (square (Idx κ) (i',j'),square (Idx κ) (i,j))
  have e : pairs C G (F x) (F y) x y p z := ⟨w,v,k,h,G.symm g⟩
  exact ⟨j,d,x,⟨i',l',u,z,e,by simp [z,first]⟩,z,e,by simp [z,last]⟩

theorem select (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (C : Coding P (Idx κ)) (D : Idx κ → Graph P (Idx κ))
    (L : Idx κ → Idx κ → P → Idx κ → Prop) (l : ∀ i x, Tiny (L i x))
    (m : ∀ i x, Persists (L i x)) :
    ∃ g : Fn P (Idx κ), Separated g ∧ ∀ i, Tiny (fun p y =>
      Meets g (L i) p y ∨ clash (D i) g p y) := by
  obtain ⟨F,s⟩ := grid hi h C D
  obtain ⟨a,_,t⟩ := lists h hi (square _).toEmbedding
    (fun i => leftList C (D i.1) F i.2)
    (fun i x => left_small C _ F x _ (s _)) (fun i x => left_down C _ F x _)
  let B (i y : Idx κ) (p : P) (z : Idx κ) :=
    unary C F a (L i) y p z ∨ rightList C (D i) F y a p z
  have b (i y) : Tiny (B i y) :=
    (unary_small C F y a (l i y)).either
      (right_small C _ F y a (s i) (closed h) (t (i,y)))
  have d (i y) : Persists (B i y) :=
    fun _ _ u _ e => e.imp (fun r => unary_down C F y a (m i y) u r)
      (fun r => right_down C _ F y a u r)
  obtain ⟨r,_,o⟩ := lists h hi (Embedding.refl _) B b d
  refine ⟨_,separate C F a r,fun i => (o i).mono ?_⟩
  rintro p y (⟨v,⟨j,k,u⟩,e⟩|e)
  · exact ⟨j,k,Or.inl ⟨v,u,e⟩⟩
  obtain ⟨j,k,u⟩ := account C _ F y a r e
  exact ⟨j,k,Or.inr u⟩

end BAOmega2.Sparsify

namespace BAOmega2.FreeName
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Over Sparsify
variable {κ : Cardinal.{u}} {P X Y Z : Type u} [Preorder P] {p q r : P} {x : X} {y : Y}
variable {J : Type u} {a b c i j k v w : Idx κ} {t u : X}

structure Op (P X : Type u) [Preorder P] where
  act : Set X → P → X → Prop
  mono : ∀ {A B}, A ⊆ B → ∀ {p x}, act A p x → act B p x
  down : ∀ A, Persists (act A)
  few : ∀ A, A.Countable → Tiny (act A)

namespace Op
variable (O : Op P X)

def applyTo (A : P → X → Prop) (p : P) (x : X) := O.act {y | A p y} p x

theorem count {A : P → X → Prop} (a : Tiny A) : Tiny (O.applyTo A) := by
  intro p
  obtain ⟨q,u,h⟩ := a p
  obtain ⟨r,v,c⟩ := O.few (options A q) h q
  refine ⟨r,v.trans u,c.mono ?_⟩
  rintro x ⟨s,w,e⟩
  exact ⟨s,w,O.mono (show {x | A s x} ⊆ options A q from
    fun _ m => ⟨s,w.trans v,m⟩) e⟩

theorem stable {A : P → X → Prop} (d : Persists A) : Persists (O.applyTo A) :=
  fun _ _ l _ h => O.mono (fun _ e => d l e) (O.down _ l h)

end Op

def Free (O : Op P (Idx κ)) (g : Fn P (Idx κ)) :=
  ∀ b, ∃ E : P → Idx κ → Prop, Tiny E ∧ Persists E ∧
    ∀ (p : P) (T : Set (Idx κ)) (f : Idx κ → Idx κ), T.Finite → T.Nonempty →
    (∀ x ∈ T, x < b ∧ f x < b ∧ (g x).read p (f x)) →
    (∀ x ∈ T, O.act (T ∪ f '' (T \ {x})) p (f x)) →
    ∃ q ≤ p, ∃ x ∈ T, E q x

variable (O : Op P (Idx κ)) (R : Ranking P κ) (b : Idx κ) (g : Fn P (Idx κ))

def test (x : Idx κ) (p : P) (v : Idx κ) :=
  R.cut b x p v ∨ O.applyTo (R.cut b x) p v

def predicts (v : Idx κ) (p : P) (w : Idx κ) :=
  O.applyTo (R.cut b v) p w ∧ R.cut b w p v

theorem few (cl : IsCountablyClosed P) (x) : Tiny (test O R b x) :=
  (R.few_cut cl _ _).either (O.count (R.few_cut cl _ _))

theorem down (x) : Persists (test O R b x) :=
  fun _ _ l _ h => h.imp (fun t => R.cut_mono _ _ l t)
    (fun t => O.stable (R.cut_mono _ _) l t)

theorem step {p q : P} {x y} (h : q ≤ p) (e : predicts O R b x p y) :
    predicts O R b x q y :=
  ⟨O.stable (R.cut_mono _ _) h e.1,R.cut_mono _ _ h e.2⟩

def graph (cl : IsCountablyClosed P) : Sparsify.Graph P (Idx κ) where
  link v p w := predicts O R b v p w ∨ predicts O R b w p v
  symm h := h.symm
  down _ _ _ l _ h := h.imp (step O R b l) (step O R b l)
  few v := ((O.count (R.few_cut cl b v)).mono (F := predicts O R b v)
    (fun _ _ e => e.1)).either ((R.few_cut cl _ _).mono (fun _ _ e => e.2))

def bad (cl : IsCountablyClosed P) (p : P) (x : Idx κ) :=
  Meets g (test O R b) p x ∨ clash (graph O R b cl) g p x

theorem persists (cl : IsCountablyClosed P) : Persists (bad O R b g cl) := by
  rintro p q l x (⟨v,a,m⟩|⟨y,n,v,w,d,e,u⟩)
  · exact Or.inl ⟨v,(g _).mono l a,down O R b _ l m⟩
  exact Or.inr ⟨y,n,v,w,(g _).mono l d,(g _).mono l e,(graph O R b cl).down _ l u⟩

theorem last (cl : IsCountablyClosed P) (p : P)
    (T : Set (Idx κ)) (f : Idx κ → Idx κ) (fin : T.Finite) (ne : T.Nonempty)
    (m : ∀ x ∈ T, x < b ∧ f x < b ∧ (g x).read p (f x))
    (d : ∀ x ∈ T, O.act (T ∪ f '' (T \ {x})) p (f x))
    (r : Idx κ → OmegaOne.{u}) (read : ∀ z ∈ T ∪ f '' T, (R.rank b z).read p (r z)) :
    ∃ x ∈ T, bad O R b g cl p x := by
  by_contra! no
  have left (x) (a : x ∈ T) := read x (Or.inl a)
  have right (x) (a : x ∈ T) := read (f x) (Or.inr (mem_image_of_mem _ a))
  have rise (x) (a : x ∈ T) : r x < r (f x) := by
    by_contra! h
    exact no x a (Or.inl ⟨_,(m x a).2.2, Or.inl
      (R.below (m x a).2.1 (right x a) (left x a) h)⟩)
  obtain ⟨x,hx,top⟩ := max_on fin ne (fun x => r (f x))
  let A := insert x (f '' (T \ {x}))
  have fa : A.Finite := (fin.sdiff.image f).insert _
  obtain ⟨v,hv,upper⟩ := max_on fa (insert_nonempty _ _) r
  have pred : O.applyTo (R.cut b v) p (f x) := by
    have ev : v ∈ T ∪ f '' T := by
      rcases hv with h|h
      · exact Or.inl (h.symm ▸ hx)
      exact Or.inr (image_mono sdiff_subset h)
    apply O.mono _ (d x hx)
    rintro z (a|⟨j,u,rfl⟩)
    · apply R.below (m z a).1 (left _ a) (read _ ev)
      by_cases e : z = x
      · exact upper z (Or.inl e)
      exact (rise z a).le.trans (upper _ (Or.inr (mem_image_of_mem _ ⟨a,e⟩)))
    exact R.below (m j u.1).2.1 (right j u.1) (read _ ev)
      (upper _ (Or.inr (mem_image_of_mem _ u)))
  rcases hv with h|⟨j,⟨a,u⟩,e⟩
  · exact no x hx (Or.inl ⟨_,(m x hx).2.2,Or.inr (h ▸ pred)⟩)
  subst v
  exact no j a (Or.inr ⟨x,Ne.symm u,_,_,(m j a).2.2,(m x hx).2.2,
    Or.inl ⟨pred,R.below (m j a).2.1 (right _ a) (right _ hx) (top _ a)⟩⟩)

theorem free (cl : IsCountablyClosed P) (small : ∀ b, Tiny (bad O R b g cl)) :
    Free O g := by
  refine fun b => ⟨_,small b,persists O R b g cl,?_⟩
  intro p T f fin ne m d
  let A := T ∪ f '' T
  have : Countable A := (fin.union (fin.image f)).countable.to_subtype
  obtain ⟨q,l,r,h⟩ := decide cl p (fun z : A => R.rank b z)
  have : Nonempty OmegaOne.{u} :=
    mk_ne_zero_iff.mp (mk_one.trans_ne isRegular_aleph_one.ne_zero)
  let s := extend Subtype.val r (fun _ => Classical.arbitrary OmegaOne.{u})
  refine ⟨q,l,last O R b g cl q T f fin ne
    (fun x e => ⟨(m x e).1,(m x e).2.1,(g x).mono l (m x e).2.2⟩)
    (fun x e => O.down _ l (d x e)) s ?_⟩
  intro z v
  have e : s z = r ⟨z,v⟩ := Subtype.val_injective.extend_apply r (fun _ => Classical.arbitrary _) (⟨z,v⟩ : A)
  rw [e]
  exact h ⟨z,v⟩

theorem choose (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (e : X ↪ Idx κ) (A : X → Op P (Idx κ)) :
    ∃ g : Fn P (Idx κ), Separated g ∧ ∀ i, Free (A i) g := by
  have : Infinite (Idx κ) := infinite hi
  obtain ⟨C⟩ := coding hi h
  obtain ⟨R⟩ := ranking h
  let pair : X × Idx κ ↪ Idx κ :=
    (e.prodMap (Embedding.refl _)).trans (square _).toEmbedding
  have step : ∃ g : Fn P (Idx κ), Separated g ∧
      ∀ i b, Tiny (bad (A i) R b g (closed h)) := by
    by_cases u : Nonempty X
    · let v := invFun pair
      obtain ⟨g,s,r⟩ := Sparsify.select hi h C
        (fun z => graph (A (v z).1) R (v z).2 (closed h))
        (fun z => test (A (v z).1) R (v z).2) (fun _ => few _ _ _ (closed h))
        (fun _ => down _ _ _)
      refine ⟨g,s,fun i b => ?_⟩
      have t := r (pair (i,b))
      have eq : v (pair (i,b)) = (i,b) := leftInverse_invFun pair.injective _
      rw [eq] at t
      exact t
    exact ⟨ElementName.const P,fun _ _ _ _ a b => (Eq.symm a).trans b,
      fun i => (u ⟨i⟩).elim⟩
  obtain ⟨g,d,s⟩ := step
  exact ⟨g,d,fun i => free _ R g (closed h) (s i)⟩

end BAOmega2.FreeName
