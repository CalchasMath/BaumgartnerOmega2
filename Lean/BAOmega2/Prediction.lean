module

public import BAOmega2.Free
public import BAOmega2.Relative

@[expose] public section

/-! # Reducing the possible interactions between two finite conditions -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Relative
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Over Boolean
variable {κ : Cardinal.{u}} {P X Y Z : Type u} [Preorder P] {p q r : P} {x : X} {y : Y}
variable {B : Type u} [CompleteBooleanAlgebra B] {b c d : B}

section
variable {V : Base P B} {w u : X → B}

/-- The pools are names, represented by persistent positive decisions. -/
structure Supply (P X : Type u) [Preorder P] where
  points : X → P → X → Prop
  few : ∀ i, Tiny (points i)
  down : ∀ i, Persists (points i)
  unique : ∀ ⦃i j p y⦄, points i p y → points j p y → i = j

namespace Supply
variable (D : Supply P X) (g : Fn P X) {y : X}

def picks (x : X) (p : P) (y : X) := ∃ i, (g x).read p i ∧ D.points i p y

theorem stable (x : X) : Persists (D.picks g x) := by
  rintro _ _ h _ ⟨i,e,m⟩
  exact ⟨i,(g x).mono h e,D.down _ h m⟩

def allow (V : Base P B) (x y : X) := V.up (fun p => D.picks g x p y)

theorem small (V : Base P B) (x : X) : V.Small (D.allow g V x) :=
  Base.Small.up V (Tiny.bind V.cl (Tiny.name (g x)) D.few) (D.stable g x)

theorem choose (a : V.alive p b) (l : b ≤ D.allow g V x y) :
    ∃ q ≤ p, D.picks g x q y :=
  V.of_up (fun _ _ u e => D.stable g x u e) (a.mono l).pos

theorem disjoint (sep : Separated g) {z : X}
    (h : D.allow g V x y ⊓ D.allow g V z y ≠ ⊥) : x = z := by
  obtain ⟨p,e⟩ := V.exists_pos h
  obtain ⟨q,_,a⟩ := V.refine e
  obtain ⟨r,l,i,u,d⟩ := D.choose g a inf_le_left
  obtain ⟨s,m,j,v,k⟩ := D.choose g (a.down l) inf_le_right
  have eq := D.unique (D.down _ m d) k
  subst j
  exact sep ((g x).mono m u) v

end Supply

section
variable {J : Type*} [Countable J] (W : J → Idx κ → B)

theorem above (cc : V.CC) (t : Idx κ) (p : P) :
    ∃ q ≤ p, ∃ A : Counted (Idx κ), A.val ⊆ Ici t ∧
      ∀ j, V.val q ⊓ often (W j) ≤ ⨆ y ∈ A.val, W j y := by
  let f j y := ⨆ _ : t ≤ y, W j y
  obtain ⟨q,l,m⟩ := meet V.cl p (fun j => cc.reduce (f j))
  choose r qr S few e using m
  let A := (⋃ j, S j) ∩ Ici t
  refine ⟨q,l,⟨A,(countable_iUnion few).mono inter_subset_left⟩,inter_subset_right,fun j => ?_⟩
  refine (inf_le_inf (V.mono (qr j)) (iInf_le _ t)).trans ((e j).trans ?_)
  exact iSup_le fun y => iSup_le fun hy => iSup_le fun u =>
    le_iSup₂_of_le y (show y ∈ A from ⟨mem_iUnion.mpr ⟨j,hy⟩,u⟩) le_rfl

def Covers (V : Base P B) (D : Supply P (Idx κ)) :=
  ∀ i j p, ∃ q ≤ p, V.val q ⊓ often (W j) ≤ ⨆ y, ⨆ _ : D.points i q y, W j y

theorem pools (hi : κ.IsInaccessible) (h : Over.Prepared κ P) (cc : V.CC) :
    ∃ D : Supply P (Idx κ), Covers W V D := by
  let X := Idx κ
  let N := ElementName P (Counted X)
  let A (n : N) (p : P) (x : X) := ∃ s, n.read p s ∧ x ∈ s.val
  have small (n : N) : Tiny (A n) := Tiny.read n (fun s => s.property)
  have st (n : N) : Persists (A n) := by
    rintro _ _ l _ ⟨s,e,a⟩
    exact ⟨s,n.mono l e,a⟩
  let R (i : X) (f : Iio i → N) (p : P) (s : Counted X) :=
    (∀ r ≤ p, ∀ j x, A (f j) r x → x ∉ s.val) ∧
    ∀ j, V.val p ⊓ often (W j) ≤ ⨆ y ∈ s.val, W j y
  let Q (i : X) (f : Iio i → N) (n : N) :=
    ∀ p s, n.read p s → R i f p s
  have step (i : X) (f : Iio i → N) : ∃ n, Q i f n := by
    apply ElementName.choose_mono (R i f)
    · intro p
      obtain ⟨q,l,t,a⟩ := Tiny.bound h hi (mk_predecessors_lt _ i)
        (fun j => small (f j)) (fun j => st (f j)) p
      obtain ⟨r,m,s,u,b⟩ := above W cc t q
      exact ⟨r,m.trans l,s,(fun v k j x e d => (a v (k.trans m) j x e).not_ge (u d)),b⟩
    intro p q s l a
    exact ⟨fun r m => a.1 r (m.trans l),fun j =>
      (inf_le_inf_right _ (V.mono l)).trans (a.2 j)⟩
  have : Nonempty N := ⟨ElementName.const P ⟨∅,countable_empty⟩⟩
  obtain ⟨F,d⟩ := exists_recursion (Y := fun _ => N) Q (fun i f _ => step i f)
  have sep (i j : X) (l : i < j) (p : P) (x : X) (e : A (F i) p x) (m : A (F j) p x) :
      False := by
    obtain ⟨s,u,k⟩ := m
    exact (d j p s u).1 p le_rfl ⟨i,l⟩ x e k
  refine ⟨⟨fun i => A (F i),fun _ => small _,fun _ => st _,?_⟩,?_⟩
  · intro i j p x a b
    exact le_antisymm (le_of_not_gt fun l => sep _ _ l p x b a)
      (le_of_not_gt fun l => sep _ _ l p x a b)
  intro i j p
  obtain ⟨q,l,s,m⟩ := (F i).dense p
  refine ⟨q,l,((d i q s m).2 j).trans ?_⟩
  exact iSup_le fun y => iSup_le fun e =>
    le_iSup₂_of_le y (show A (F i) q y from ⟨s,m,e⟩) le_rfl
end

open Board FreeName

namespace Prediction
variable {n : ℕ} (T : Board B X) (d : Fin n → Bool) (s : Set (Fin n)) (z : Box n → B)

section
variable (a f : Fin n → X) (k : Fin n)

def only (y : X) (b : B) :=
  T.Possible d s z a (update f k y) b ∧
    ∀ t, ∀ u ≤ b, u ≠ ⊥ → T.Possible d s z a (update f k t) u → t = y

def weight (y : X) : B := ⨆ b : {b // only T d s z a f k y b}, b.val

theorem few (cc : V.CC) : V.Small (weight T d s z a f k) := by
  apply cc
  intro x y ne
  unfold weight
  rw [iSup_inf_eq,iSup_eq_bot]
  intro u
  rw [inf_iSup_eq,iSup_eq_bot]
  intro v
  exact by_contra fun pos =>
    ne (v.property.2 _ _ inf_le_right pos (u.property.1.below inf_le_left))

variable {T d s z a f k}

/-- Two patterns that agree below the base condition have identical
tests on each smaller Boolean region. -/
def Agree (b : B) (z z' : Box n → B) := ∀ c, b ⊓ z c = b ⊓ z' c

theorem transfer {z' : Box n → B} (eq : Agree b z z') (l : c ≤ b)
    (m : T.Possible d s z a f c) : T.Possible d s z' a f c := by
  intro i
  exact (le_inf (inf_le_left.trans l) (m i)).trans ((eq i).le.trans inf_le_right)
end

variable (D : Supply P X) (V : Base P B)

def candidates (A : Set X) (p : P) (y : X) := y ∈ A ∨ ∃ i ∈ A, D.points i p y

def guesses (A : Set X) (p : P) (i : X) :=
  ∃ (k : Fin n) (f : Fin n → X × X),
    (∀ j, candidates D A p (f j).1 ∧ candidates D A p (f j).2) ∧
    ∃ y, V.alive p (weight T d s z (Prod.fst ∘ f) (Prod.snd ∘ f) k y) ∧ D.points i p y

theorem monotone {A C : Set X} (l : A ⊆ C) (e : guesses T d s z D V A p x) :
    guesses T d s z D V C p x := by
  have r (y) : candidates D A p y → candidates D C p y := by
    rintro (m|⟨i,a,b⟩)
    · exact Or.inl (l m)
    exact Or.inr ⟨i,l a,b⟩
  obtain ⟨k,f,m,u⟩ := e
  exact ⟨k,f,fun j => And.imp (r _) (r _) (m j),u⟩

theorem down (A : Set X) : Persists (guesses T d s z D V A) := by
  rintro p q l x ⟨k,f,m,y,a,b⟩
  have r (y) : candidates D A p y → candidates D A q y := by
    rintro (h|⟨i,e,v⟩)
    · exact Or.inl h
    exact Or.inr ⟨i,e,D.down _ l v⟩
  exact ⟨k,f,fun j => And.imp (r _) (r _) (m j),y,a.down l,D.down _ l b⟩

theorem small (cc : V.CC) {A : Set X} (h : A.Countable) :
    Tiny (guesses T d s z D V A) := by
  have m : Tiny (candidates D A) :=
    Tiny.either (Tiny.fixed h) (Tiny.bind V.cl (Tiny.fixed h) D.few)
  let F p (f : Fin n → X × X) :=
    ∀ j, candidates D A p (f j).1 ∧ candidates D A p (f j).2
  have u : Tiny F := by
    intro p
    obtain ⟨q,l,v⟩ := m p
    refine ⟨q,l,(countable_pi (fun _ : Fin n => v.prod v)).mono ?_⟩
    rintro f ⟨r,k,e⟩ j
    exact ⟨⟨r,k,(e j).1⟩,⟨r,k,(e j).2⟩⟩
  have back (y : X) : Tiny (fun p i => D.points i p y) :=
    Tiny.subsingleton (fun _ _ l _ e => D.down _ l e) (fun _ _ _ a b => D.unique a b)
  exact Tiny.sum V.cl fun k => Tiny.bind V.cl u fun f =>
    Tiny.bind V.cl (few T d s z (Prod.fst ∘ f) (Prod.snd ∘ f) k cc).alive back

def all (z : ℕ → B) (A : Set X) (p : P) (x : X) :=
  ∃ (m : ℕ) (d : Fin m → Bool) (s : Set (Fin m)), guesses T d s (z ∘ tag m) D V A p x

def operation (cc : V.CC) (z : ℕ → B) : Op P X where
  act := all T D V z
  mono := by
    rintro A C l p x ⟨m,e,t,h⟩
    exact ⟨m,e,t,monotone _ _ _ _ _ _ l h⟩
  down := by
    rintro A p q l x ⟨m,e,t,h⟩
    exact ⟨m,e,t,down _ _ _ _ _ _ _ l h⟩
  few := fun _ h => Tiny.sum V.cl fun _ => Tiny.sum V.cl fun _ =>
    Tiny.sum V.cl fun _ => small _ _ _ _ _ _ cc h

end Prediction
end

/-- A countable sequence of Boolean values can be read locally from
one of at most κ many fixed sequences. -/
def Base.Coded (V : Base P B) (κ : Cardinal.{u}) :=
  ∃ C : Idx κ → ℕ → B, ∀ (z : ℕ → B) (p : P), ∃ q ≤ p, ∃ i,
    ∀ n, V.val q ⊓ z n = V.val q ⊓ C i n

section
open Board FreeName

namespace Prediction
variable (T : Board B (Idx κ)) (D : Supply P (Idx κ)) (V : Base P B)

def op (cc : V.CC) {n : ℕ} (d : Fin n → Bool) (s : Set (Fin n)) (z : Box n → B) :
    Op P (Idx κ) where
  act := guesses T d s z D V
  mono := fun {_ _} h {_ _} e => monotone _ _ _ _ _ _ h e
  down := down _ _ _ _ _ _
  few := fun _ => small _ _ _ _ _ _ cc

def Good (cc : V.CC) (g : Fn P (Idx κ)) :=
  ∀ {n : ℕ} (d : Fin n → Bool) (s : Set (Fin n)) (z : Box n → B) (p : P),
    ∃ q ≤ p, ∃ z', Agree (V.val q) z z' ∧ FreeName.Free (op T D V cc d s z') g

theorem choose (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (cc : V.CC) (codes : V.Coded κ) :
    ∃ g, Separated g ∧ Good T D V cc g := by
  obtain ⟨C,localCode⟩ := codes
  obtain ⟨g,inj,free⟩ := FreeName.choose hi h (Embedding.refl _) (fun i => operation T D V cc (C i))
  refine ⟨g,inj,fun {n} d s z p => ?_⟩
  let u := extend (tag n) z (fun _ => ⊥)
  obtain ⟨q,l,i,e⟩ := localCode u p
  refine ⟨q,l,C i ∘ tag n,?_,fun b => ?_⟩
  · intro c
    have r := e (tag n c)
    rw [show u (tag n c) = z c from (tag n).injective.extend_apply _ _ _] at r
    exact r
  obtain ⟨E,a,t,m⟩ := free i b
  exact ⟨E,a,t,fun p S f fin ne v w => m p S f fin ne v fun x hx => ⟨n,d,s,w x hx⟩⟩

end Prediction
end

variable {V : Base P B} {w u : X → B}

namespace Base
theorem Big.bounded (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (a : V.Big w) (f : X → Idx κ) :
    ∃ z, V.Big (part w (fun i => f i < z)) := by
  by_contra! bad
  have s (z) : V.Small (part w (fun i => f i < z)) := not_not.mp (bad z)
  let E p (z : Idx κ) := ∃ i, V.alive p (w i) ∧ f i = z
  have few : Tiny E := by
    apply Over.global h hi
    · rintro p q l _ ⟨i,m,rfl⟩
      exact ⟨i,m.down l,rfl⟩
    intro z
    refine ((s z).alive.image f).mono ?_
    rintro p _ ⟨⟨i,m,rfl⟩,e⟩
    exact ⟨i,(part_eq (w := w) (A := fun i => f i < z) e).symm ▸ m,rfl⟩
  have fib (z : Idx κ) : V.Small (part w (fun i => f i = z)) := by
    obtain ⟨t,l⟩ := exists_strict_bound hi.isRegular
      ((mk_lt_aleph0 (PUnit.{u+1})).trans hi.aleph0_lt) (fun _ => z)
    exact (s t).part_mono (fun _ => le_rfl) (fun _ e => e.symm ▸ l PUnit.unit)
  refine a (of_alive ((Tiny.bind V.cl few (fun z => (fib z).alive)).mono ?_))
  intro p i m
  exact ⟨f i,⟨i,m,rfl⟩,(part_eq (w := w) (A := fun j => f j = f i) (i := i) rfl).symm ▸ m⟩

theorem Big.rows (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (a : V.Big w) {n : ℕ} (f : X → Fin n → Idx κ) :
    ∃ z, ∃ u : X → B, V.Big u ∧ (∀ i, u i ≤ w i) ∧ ∀ i, u i ≠ ⊥ → ∀ j, f i j < z := by
  choose t l using fun i => exists_strict_bound hi.isRegular
    ((countable_range (f i)).le_aleph0.trans_lt hi.aleph0_lt)
    (fun y : range (f i) => y.val)
  obtain ⟨z,m⟩ := a.bounded hi h t
  exact ⟨z,_,m,part_le,fun i e j =>
    (l i ⟨_,mem_range_self j⟩).trans (part_pos e).1⟩

end Base

theorem Supply.simultaneous {I : Type*} {s : Set I} (D : Supply P X) (g : Fn P X)
    (a : V.alive p b) (fin : s.Finite) {f t : I → X}
    (l : ∀ i ∈ s, b ≤ D.allow g V (f i) (t i)) :
    ∃ q ≤ p, ∀ i ∈ s, D.picks g (f i) q (t i) := by
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨p,le_rfl,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨q,u,m⟩ := ih (fun j e => l j (mem_insert_of_mem _ e))
    obtain ⟨r,v,k⟩ := D.choose g (a.down u) (l i (mem_insert _ _))
    refine ⟨r,v.trans u,?_⟩
    rintro j (rfl|e)
    · exact k
    exact D.stable g _ v (m j e)

open Board FreeName Base

namespace Prediction
variable {n : ℕ} {T : Board B (Idx κ)} {D : Supply P (Idx κ)} {g : Fn P (Idx κ)}
variable {d : Fin n → Bool} {s : Set (Fin n)} {z z' : Box n → B}
variable {a f : Fin n → Idx κ} {k : Fin n} {cc : V.CC}

/-- If no two refinements are separated by a common cut, then the
fibre of the present target is a singleton throughout this region. -/
theorem rigid (inside : T.Possible d s z a f b) (tot : (T.line (!(d k))).Total b)
    (no : ∀ c ≤ b, c ≠ ⊥ → ∀ i, ¬ T.Varies d s z a f k i c) :
    only T d s z a f k (f k) b := by
  have here : T.Possible d s z a (update f k (f k)) b := by rwa [update_eq_self]
  refine ⟨here,fun y c l m v => ?_⟩
  by_contra ne
  obtain ⟨t,h,nt,i,e|e⟩ := (T.line (!(d k))).split m (tot.below l) ne
  · exact no _ (h.trans l) nt i ⟨y,f k,e.1,e.2,v.below h,here.below (h.trans l)⟩
  exact no _ (h.trans l) nt i ⟨f k,y,e.1,e.2,here.below (h.trans l),v.below h⟩

/-- Only the other targets may enter the prediction for the selected
coordinate. A dummy entry fills all unused positions. -/
theorem predicts (hk : k ∈ s) (inj : InjOn a s) (m : V.alive p b)
    (forced : only T d s z a f k (f k) b)
    (r : Idx κ → Idx κ) (pick : ∀ j ∈ s, D.points (r (a j)) p (f j)) :
    guesses T d s z D V (a '' s ∪ r '' ((a '' s) \ {a k})) p (r (a k)) := by
  let U := a '' s ∪ r '' ((a '' s) \ {a k})
  let F j := if j ∈ s then (a j, if j = k then a k else f j) else (a k,a k)
  have src (j) (h : j ∈ s) : candidates D U p (a j) :=
    Or.inl (Or.inl (mem_image_of_mem _ h))
  have left (j) (h : j ∈ s) : (Prod.fst ∘ F) j = a j := by simp [F,h]
  have right (y : Idx κ) (j) (h : j ∈ s) :
      update (Prod.snd ∘ F) k y j = update f k y j := by
    by_cases e : j = k
    · simp [e]
    simp [F,h,e]
  refine ⟨k,F,?_,f k,m.mono (le_iSup_of_le ⟨b,?_⟩ le_rfl),pick k hk⟩
  · intro j
    by_cases h : j ∈ s
    · rw [show F j = _ from ite_eq_left h]
      refine ⟨src j h,?_⟩
      by_cases e : j = k
      · simp only [ite_eq_left e]
        exact src k hk
      have ne : a j ≠ a k := fun eq => e (inj h hk eq)
      simp only [ite_eq_right e]
      exact Or.inr ⟨r (a j),Or.inr (mem_image_of_mem _ ⟨mem_image_of_mem _ h,ne⟩),pick j h⟩
    rw [show F j = _ from ite_eq_right h]
    exact ⟨src k hk,src k hk⟩
  exact ⟨(possible_congr left (right (f k))).mpr forced.1,
    fun y _ l n e => forced.2 _ _ l n ((possible_congr left (right y)).mp e)⟩

theorem common (l : V.alive p b) (m : b ≤ V.val q) : ∃ r ≤ p, r ≤ q := by
  apply valB.inf_ne_bot_iff.mp
  intro e
  apply (l.mono m).pos
  unfold Base.val
  rw [← map_inf,e,map_bot]

theorem exception (free : FreeName.Free (op T D V cc d s z) g) (t : Idx κ) :
    ∃ E : P → Idx κ → Prop, Tiny E ∧
    ∀ (a f : Fin n → Idx κ) (p : P) (b : B), V.alive p b → s.Nonempty → InjOn a s →
      (∀ j ∈ s, a j < t) →
      (∀ q ≤ p, ∀ j ∈ s, ∀ x, (g (a j)).read q x → x < t) →
      (∀ j ∈ s, b ≤ D.allow g V (a j) (f j)) →
      (∀ j ∈ s, only T d s z a f j (f j) b) →
      ∃ q ≤ p, ∃ j ∈ s, E q (a j) := by
  obtain ⟨E,l,_,e⟩ := free t
  refine ⟨E,l,fun a f p b m ne inj low bound choices fixed => ?_⟩
  obtain ⟨q,h,u⟩ := D.simultaneous g m (toFinite s) choices
  let A := a '' s
  have v (x) (hx : x ∈ A) : ∃ i, (g x).read q i := by
    obtain ⟨j,hj,rfl⟩ := hx
    obtain ⟨i,w,_⟩ := u j hj
    exact ⟨i,w⟩
  have : Nonempty (Idx κ) := ⟨t⟩
  choose! r read using v
  have points (j) (hj : j ∈ s) : D.points (r (a j)) q (f j) := by
    obtain ⟨i,w,y⟩ := u j hj
    exact (g (a j)).unique w (read _ (mem_image_of_mem _ hj)) ▸ y
  have small (x) (hx : x ∈ A) : x < t ∧ r x < t ∧ (g x).read q (r x) := by
    obtain ⟨j,hj,rfl⟩ := hx
    have d := read _ (mem_image_of_mem _ hj)
    exact ⟨low _ hj,bound _ h j hj _ d,d⟩
  have pred (x) (hx : x ∈ A) :
      (op T D V cc d s z).act (A ∪ r '' (A \ {x})) q (r x) := by
    obtain ⟨j,hj,rfl⟩ := hx
    exact predicts hj inj (m.down h) (fixed _ hj) r points
  obtain ⟨v,l,_,⟨j,hj,rfl⟩,a⟩ :=
    e q A r ((toFinite s).image a) (ne.image _) small pred
  exact ⟨v,l.trans h,j,hj,a⟩

section
variable {L : X → Fin n → Idx κ}

def Moving (V : Base P B) (w : X → B) (L : X → Fin n → Idx κ) (s : Set (Fin n)) :=
  ∀ j ∈ s, ∀ x, V.Small (part w (fun i => L i j = x))

theorem Moving.mono (a : Moving V w L s) (h : ∀ i, u i ≤ w i) {r : Set (Fin n)} (l : r ⊆ s) :
    Moving V u L r := fun j e x => (a j (l e) x).part_mono h fun _ m => m

theorem Moving.avoid {E : P → Idx κ → Prop} (a : Moving V w L s) (e : Tiny E)
    (h : ∀ i p, V.alive p (w i) → ∃ q ≤ p, ∃ j ∈ s, E q (L i j)) : V.Small w := by
  refine of_alive ((Tiny.sum V.cl (fun j : s =>
    Tiny.bind V.cl e (fun x => (a _ j.property x).alive))).weaken ?_)
  intro p i l
  obtain ⟨q,m,j,r,k⟩ := h i p l
  refine ⟨q,m,⟨j,r⟩,L i j,k,?_⟩
  rw [part_eq (i := i) (A := fun t => L t j = L i j) rfl]
  exact l.down m
end

variable {L F : X → Fin n → Idx κ}

theorem noRigid (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (good : Good T D V cc g) (ne : s.Nonempty) (a : V.Big w)
    (inj : ∀ i, w i ≠ ⊥ → InjOn (L i) s) (mv : Moving V w L s)
    (choices : ∀ i, ∀ j ∈ s, w i ≤ D.allow g V (L i j) (F i j))
    (fixed : ∀ i, ∀ j ∈ s, only T d s z (L i) (F i) j (F i j) (w i)) : False := by
  obtain ⟨t,u,big,sub,below⟩ := a.rows hi h L
  obtain ⟨p,m⟩ := big.localize
  obtain ⟨q,l,z',eq,free⟩ := good d s z p
  obtain ⟨r,v,y,bound⟩ := Tiny.bound (A := fun i : Iio t => (g i).read) h hi
    (mk_predecessors_lt _ t) (fun _ => Tiny.name _) (fun i _ _ e _ a => (g i).mono e a) q
  obtain ⟨E,e,o⟩ := exception (D := D) free (max t y)
  let U i := u i ⊓ V.val r
  have low (i) : U i ≤ w i := inf_le_left.trans (sub i)
  refine m r (v.trans l) ((mv.mono low Subset.rfl).avoid e ?_)
  intro i p' alive
  have pos : u i ≠ ⊥ := ne_bot_of_le_ne_bot alive.pos (inf_le_right.trans inf_le_left)
  obtain ⟨s',le',hr⟩ := common alive (show U i ≤ V.val r from inf_le_right)
  have fix (j : Fin n) (hj : j ∈ s) : only T d s z' (L i) (F i) j (F i j) (U i) := by
    have lq : U i ≤ V.val q := inf_le_right.trans (V.mono v)
    have e := fixed i j hj
    exact ⟨transfer eq lq (e.1.below (low i)),fun t _ k a b =>
      e.2 t _ (k.trans (low i)) a (transfer (fun c => (eq c).symm) (k.trans lq) b)⟩
  obtain ⟨p'',k,a⟩ := o (L i) (F i) _ _ (alive.down le') ne
    (inj _ (ne_bot_of_le_ne_bot pos (sub i)))
    (fun j _ => (below i pos j).trans_le (le_max_left _ _))
    (fun p m j _ x d => (bound p (m.trans hr) ⟨_,below i pos j⟩ x d).trans_le (le_max_right _ _))
    (fun j hj => (low i).trans (choices i j hj)) fix
  exact ⟨p'',k.trans le',a⟩

/-- Countably many ways to improve a row. It suffices that a family
with no improvement anywhere cannot be large. -/
theorem extract {J : Type*} [Countable J] (a : V.Big w) (A : J → X → B → Prop)
    (lower : ∀ j i b c, c ≤ b → A j i b → A j i c)
    (no : ∀ u : X → B, V.Big u → (∀ i, u i ≤ w i) →
      (∀ i, ∀ t ≤ u i, t ≠ ⊥ → ∀ j, ¬ A j i t) → False) :
    ∃ j, ∃ u : X → B, V.Big u ∧ (∀ i, u i ≤ w i) ∧
      ∀ i, ∀ t ≤ u i, t ≠ ⊥ → ∃ v ≤ t, v ≠ ⊥ ∧ A j i v := by
  let f j i := ⨆ t : {t | t ≤ w i ∧ A j i t}, t.val
  have big : V.Big (fun i => ⨆ j, f j i) := by
    intro s
    refine no _ (a.drop s) (fun i => inf_le_left) ?_
    intro i t l pos j e
    have up : t ≤ ⨆ j, f j i :=
      le_iSup_of_le j (le_iSup_of_le ⟨t,l.trans inf_le_left,e⟩ le_rfl)
    exact meet_pos pos up (l.trans inf_le_right) inf_compl_eq_bot
  obtain ⟨j,r⟩ := big.some (f := f) (fun _ => le_rfl)
  refine ⟨j,_,r,fun i => iSup_le fun t => t.property.1,fun i t l m => ?_⟩
  obtain ⟨v,k,u,o,d⟩ := choose_sup m l
  exact ⟨k,u,o,lower _ _ _ _ d v.property.2⟩

theorem vary (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (good : Good T D V cc g) (ne : s.Nonempty) (big : V.Big w)
    (inj : ∀ i, w i ≠ ⊥ → InjOn (L i) s) (mv : Moving V w L s)
    (choices : ∀ i, ∀ j ∈ s, w i ≤ D.allow g V (L i j) (F i j))
    (total : ∀ i e, (T.line e).Total (w i))
    (inside : ∀ i, T.Possible d s z (L i) (F i) (w i)) :
    ∃ k ∈ s, ∃ l : ℕ, ∃ u : X → B, V.Big u ∧ (∀ i, u i ≤ w i) ∧
      ∀ i, ∀ t ≤ u i, t ≠ ⊥ → ∃ v ≤ t, v ≠ ⊥ ∧ T.Varies d s z (L i) (F i) k l v := by
  let A (j : s × ℕ) i := T.Varies d s z (L i) (F i) j.1 j.2
  have no (u) (b : V.Big u) (le : ∀ i, u i ≤ w i)
      (m : ∀ i, ∀ t ≤ u i, t ≠ ⊥ → ∀ j, ¬ A j i t) : False := by
    refine noRigid (cc := cc) (z := z) (d := d) (F := F) hi h good ne b
      (fun i p => inj i (ne_bot_of_le_ne_bot p (le i))) (mv.mono le Subset.rfl)
      (fun i j e => (le i).trans (choices i j e)) ?_
    intro i j e
    exact rigid ((inside i).below (le i)) ((total i _).below (le i))
      (fun _ d p r => m i _ d p (⟨j,e⟩,r))
  obtain ⟨⟨k,l⟩,u,r⟩ := extract big A (fun _ _ _ _ l m => Varies.below m l) no
  exact ⟨k,k.property,l,u,r⟩

variable {R : X → X → Prop}

def pattern (V : Base P B) (T : Board B (Idx κ)) (d : Fin n → Bool) (s : Set (Fin n))
    (L F : X → Fin n → Idx κ) (w : X → B) (c : Box n) :=
  V.cluster (fun i => w i ⊓ T.rect d s (L i) (F i) c)

def Paired (T : Board B (Idx κ)) (d : Fin n → Bool) (s : Set (Fin n))
    (L F : X → Fin n → Idx κ) (w : X → B) (R : X → X → Prop) :=
  ∃ i j, ¬ R i j ∧ ∃ t, t ≠ ⊥ ∧ t ≤ w i ∧ t ≤ w j ∧
    ∀ k ∈ s, T.Links (d k) t (L i k) (L j k) (F i k) (F j k)

theorem pick {A : X → Prop} (few : V.Small (part w A)) (pos : b ≠ ⊥)
    (h : T.Possible d s (pattern V T d s L F w) a f b)
    {e : Box n} (fits : b ≤ T.rect d s a f e) :
    ∃ i, ¬ A i ∧ ∃ t ≤ b, t ≠ ⊥ ∧ t ≤ w i ∧ t ≤ T.rect d s (L i) (F i) e := by
  have l := (le_inf le_rfl fits).trans (h e)
  obtain ⟨i,m,u⟩ := hits (A := A) l pos
    (few.part_mono (fun _ => inf_le_left) (fun _ d => d))
  exact ⟨i,m,_,inf_le_left,u,inf_le_right.trans inf_le_left,inf_le_right.trans inf_le_right⟩

theorem realize {a' f' : Fin n → Idx κ} (few : V.Few w R) (pos : b ≠ ⊥)
    (left : T.Possible d s (pattern V T d s L F w) a f b)
    (right : T.Possible d s (pattern V T d s L F w) a' f' b)
    (link : ∀ k ∈ s, T.Links (d k) b (a k) (a' k) (f k) (f' k)) :
    Paired T d s L F w R := by
  obtain ⟨q,hq,nq,c,hc,kc⟩ := boxes pos link
  have emp : V.Small (part w (fun _ => False)) :=
    of_countable countable_empty (fun _ h => (part_pos h).1.elim)
  obtain ⟨i,_,v,hv,nv,iv,ic⟩ := pick emp nq (left.below hq) hc
  obtain ⟨j,ok,t,ht,nt,jt,jc⟩ := pick (few i) nv (right.below (hv.trans hq)) (hv.trans kc)
  exact ⟨i,j,ok,t,nt,ht.trans iv,jt,fun k hk =>
    cross (c k) (ht.trans (ic.trans (iInf₂_le k hk))) (jc.trans (iInf₂_le k hk))⟩

theorem align (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (cc : V.CC) (good : Good T D V cc g)
    (big : V.Big w) (few : V.Few w R)
    (inj : ∀ i, w i ≠ ⊥ → InjOn (L i) s) (mv : Moving V w L s)
    (apart : ∀ i j, ¬ R i j → ∀ k ∈ s, T.src (L i k) ≠ T.src (L j k))
    (choices : ∀ i, ∀ j ∈ s, w i ≤ D.allow g V (L i j) (F i j))
    (total : ∀ i e, (T.line e).Total (w i)) (d : Fin n → Bool) :
    Paired T d s L F w R := by
  induction s using WellFoundedLT.induction generalizing w with
  | ind s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · obtain ⟨i,j,n,m⟩ := cc.overlap big few
      exact ⟨i,j,n,_,m,inf_le_left,inf_le_right,by simp⟩
    let z := pattern V T d s L F w
    obtain ⟨v,large,le,inside⟩ := cc.trim big (fun c i => T.rect d s (L i) (F i) c)
    obtain ⟨k,hk,r,u,a,l,split⟩ := vary (cc := cc) (d := d) (z := z)
      hi h good ne large (fun i m => inj i (ne_bot_of_le_ne_bot m (le i)))
      (mv.mono le Subset.rfl) (fun i j hj => (le i).trans (choices i j hj))
      (fun i e => (total i e).below (le i)) inside
    have sub (i) := (l i).trans (le i)
    obtain ⟨i,j,ok,t,pos,ti,tj,pair⟩ := ih _ (sdiff_singleton_ssubset.mpr hk) a
      (few.mono sub) (fun i e => (inj i (ne_bot_of_le_ne_bot e (sub i))).mono sdiff_subset)
      (mv.mono sub sdiff_subset) (fun i j m k e => apart i j m k e.1)
      (fun i j e => (sub i).trans (choices i j e.1)) (fun i e => (total i e).below (sub i))
    have ord := ((total i (d k)).below (ti.trans (sub i))) _ _ (apart i j ok k hk)
    obtain ⟨v,lv,nv,hv⟩ := choose_or pos ord
    obtain ⟨vi,li,ni,si⟩ := split i _ (lv.trans ti) nv
    obtain ⟨vj,lj,nj,sj⟩ := split j _ (li.trans (lv.trans tj)) ni
    have pick : ∃ x y,
        T.Possible d s z (L i) (update (F i) k x) vj ∧
        T.Possible d s z (L j) (update (F j) k y) vj ∧
          T.Links (d k) vj (L i k) (L j k) x y := by
      obtain ⟨x,y,xl,yr,hx,hy⟩ := si.below lj
      obtain ⟨x',y',xl',yr',hx',hy'⟩ := sj
      rcases hv with h | h
      · exact ⟨x,y',hx,hy',Or.inl ⟨lj.trans (li.trans h),(T.line _).compare r xl yr'⟩⟩
      exact ⟨y,x',hy,hx',Or.inr ⟨lj.trans (li.trans h),(T.line _).compare r xl' yr⟩⟩
    obtain ⟨x,y,left,right,aligned⟩ := pick
    refine realize few nj left right ?_
    intro j' hj
    by_cases e : j' = k
    · subst j'
      simpa using aligned
    rw [update_of_ne e,update_of_ne e]
    exact Line.Linked.below (pair j' ⟨hj,e⟩) (lj.trans (li.trans lv))

theorem concentrate (narrow : CountableToOne T.src)
    (choices : ∀ i, w i ≤ D.allow g V (L i k) (F i k))
    (m : ¬ ∀ x, V.Small (part w (fun i => T.src (L i k) = x))) :
    ∃ u : X → B, V.Big u ∧ (∀ i, u i ≤ w i) ∧
      ∀ i j, u i ≠ ⊥ → u j ≠ ⊥ → L i k = L j k ∧ F i k = F j k := by
  obtain ⟨x,r⟩ := not_forall.mp m
  let U := {y | T.src y = x}
  have : Countable U := (narrow x).to_subtype
  let v := part w (fun i => T.src (L i k) = x)
  have a : V.Big v := r
  obtain ⟨y,b⟩ := a.pick (fun y : U => fun i => L i k = y.val)
    (fun i e => ⟨⟨_,(part_pos e).1⟩,rfl⟩)
  let t := part v (fun i => L i k = y.val)
  have l (i) : t i ≤ w i := (part_le _).trans (part_le _)
  have d (i) : t i ≤ D.allow g V y (F i k) := by
    by_cases h : t i = ⊥
    · exact h.le.trans bot_le
    rw [← (part_pos h).1]
    exact (l i).trans (choices i)
  obtain ⟨z,e⟩ := b.fibre (D.small g V y) (f := fun i => F i k) d
  refine ⟨_,e,fun i => (part_le i).trans (l i),fun i j m n => ?_⟩
  exact ⟨(part_pos (part_pos m).2).1.trans (part_pos (part_pos n).2).1.symm,
    (part_pos m).1.trans (part_pos n).1.symm⟩

theorem compare (hi : κ.IsInaccessible) (h : Over.Prepared κ P)
    (cc : V.CC) (good : Good T D V cc g) (narrow : CountableToOne T.src)
    (big : V.Big w) (few : V.Few w R)
    (inj : ∀ i, w i ≠ ⊥ → Injective (L i))
    (choices : ∀ i j, w i ≤ D.allow g V (L i j) (F i j))
    (total : ∀ i e, (T.line e).Total (w i)) (d : Fin n → Bool) :
    ∃ i j, ¬ R i j ∧ ∃ t, t ≠ ⊥ ∧ t ≤ w i ∧ t ≤ w j ∧
      T.Matched d t (L i) (L j) (F i) (F j) := by
  suffices aux : ∀ s : Set (Fin n), V.Big w → V.Few w R →
      ∃ i j, ¬ R i j ∧ ∃ t, t ≠ ⊥ ∧ t ≤ w i ∧ t ≤ w j ∧
        ∀ k ∈ s, (L i k = L j k ∧ F i k = F j k) ∨
          T.Links (d k) t (L i k) (L j k) (F i k) (F j k) by
    obtain ⟨i,j,ok,t,m,l,u,v⟩ := aux univ big few
    exact ⟨i,j,ok,t,m,l,u,fun k =>
      (v k (mem_univ k)).imp (fun e => ⟨congrArg T.src e.1,e.2⟩) id⟩
  clear big few
  intro s
  induction s using WellFoundedLT.induction generalizing w with
  | ind s ih =>
    intro big few
    by_cases mv : ∀ k ∈ s, ∀ x, V.Small (part w (fun i => T.src (L i k) = x))
    · let S i j := ∃ k : s, T.src (L i k) = T.src (L j k)
      have fs : V.Few w S := fun i => small_union (A := fun k : s =>
        fun j => T.src (L i k) = T.src (L j k)) fun k =>
        (mv _ k.property _).part_mono (fun _ => le_rfl) (fun _ e => e.symm)
      have moving : Moving V w L s := fun k m x =>
        (mv k m (T.src x)).part_mono (fun _ => le_rfl) (fun _ e => congrArg T.src e)
      obtain ⟨i,j,m,t,pos,l,u,e⟩ := align hi h cc good big (few.union fs)
        (fun i a => (inj i a).injOn) moving
        (fun _ _ no k e v => no (Or.inr ⟨⟨k,e⟩,v⟩)) (fun i k _ => choices i k) total d
      exact ⟨i,j,fun b => m (.inl b),t,pos,l,u,fun k a => .inr (e k a)⟩
    obtain ⟨k,b⟩ := not_forall.mp mv
    obtain ⟨hk,m⟩ := not_forall.mp b
    obtain ⟨u,a,l,same⟩ := concentrate narrow (fun i => choices i k) m
    obtain ⟨i,j,ok,t,pos,v,w',e⟩ := ih _ (sdiff_singleton_ssubset.mpr hk)
      (fun i m => inj i (ne_bot_of_le_ne_bot m (l i))) (fun i j => (l i).trans (choices i j))
      (fun i c => (total i c).below (l i)) a (few.mono l)
    refine ⟨i,j,ok,t,pos,v.trans (l i),w'.trans (l j),fun j' r => ?_⟩
    by_cases d' : j' = k
    · subst j'
      exact .inl (same i j (ne_bot_of_le_ne_bot pos v) (ne_bot_of_le_ne_bot pos w'))
    exact e _ ⟨r,d'⟩

end Prediction

end BAOmega2.Relative
