module

public import BAOmega2.Measure

@[expose] public section

/-! # Reading countable sets, local ranks and codes over a closed forcing -/

noncomputable section
open scoped Classical
universe u v

namespace BAOmega2.Over
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Boolean
variable {κ : Cardinal.{u}} {P X Y Z : Type u} [Preorder P] {p q r : P} {x : X} {y : Y}

/-- The selection theorem uses neither a size bound nor a chain
condition on the preparatory order. -/
structure Prepared (κ : Cardinal.{u}) (P : Type u) [Preorder P] : Prop where
  closed : IsLtClosed (ℵ_ (1 : Ordinal.{u})) P
  one : PreservesRegular (RegularCompletion P) (ℵ_ 1)
  collapse : Collapses P (ℵ_ 1) κ
  keep : PreservesRegular (RegularCompletion P) κ
  avoid : Agreement.Avoids (RegularCompletion P) κ

/-- Meet any small family of dense lower sets by distributivity. -/
theorem together_of_size {J : Type v} {μ : Cardinal.{v}} (cl : IsLtClosed μ P) (size : #J < μ)
    (c : P) (R : P → J → Prop) (down : ∀ {d e x}, e ≤ d → R d x → R e x)
    (h : ∀ d x, ∃ e ≤ d, R e x) : ∃ d ≤ c, ∀ x, R d x := by
  obtain ⟨d,m,l⟩ := isLtDistributive_iff.mp cl.isLtDistributive J size (fun x => {p | R p x})
    (fun x p => by obtain ⟨q,a,k⟩ := h p x; exact ⟨q,k,a⟩) (fun _ _ _ a => down a) c
  exact ⟨d,l,mem_iInter.mp m⟩

theorem together {J : Type*} [Countable J] (cl : IsCountablyClosed P)
    (p : P) {A : J → P → Prop} (h : ∀ i p, ∃ q ≤ p, A i q)
    (down : ∀ i ⦃p q⦄, q ≤ p → A i p → A i q) : ∃ q ≤ p, ∀ i, A i q :=
  together_of_size (isLtClosed_aleph_one_iff.mpr cl)
    (lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr inferInstance)) p (flip A)
    (fun u => down _ u) (fun p i => h i p)

theorem meet {J : Type*} [Countable J] (cl : IsCountablyClosed P)
    (p : P) {A : J → P → Prop} (h : ∀ i p, ∃ q ≤ p, A i q) :
    ∃ q ≤ p, ∀ i, ∃ r, q ≤ r ∧ A i r :=
  together cl p (A := fun i q => ∃ r, q ≤ r ∧ A i r)
    (fun i s => by obtain ⟨q,l,e⟩ := h i s; exact ⟨q,l,q,le_rfl,e⟩)
    (fun _ _ _ l ⟨r,k,e⟩ => ⟨r,l.trans k,e⟩)

variable {E F : P → X → Prop} {C : P → Y → Prop}

/-- Members that can occur on some refinement. -/
def options (E : P → X → Prop) (p : P) := {x | ∃ q ≤ p, E q x}

def Tiny (E : P → X → Prop) := ∀ p, ∃ q ≤ p, (options E q).Countable

def Persists (E : P → X → Prop) := ∀ ⦃p q⦄, q ≤ p → ∀ ⦃x⦄, E p x → E q x

theorem options_mono (l : q ≤ p) : options E q ⊆ options E p :=
  fun _ ⟨r,u,h⟩ => ⟨r,u.trans l,h⟩

theorem Tiny.weaken (a : Tiny E) (h : ∀ p x, F p x → ∃ q ≤ p, E q x) : Tiny F := by
  intro p
  obtain ⟨q,l,b⟩ := a p
  refine ⟨q,l,b.mono ?_⟩
  rintro x ⟨r,u,m⟩
  obtain ⟨s,v,n⟩ := h _ _ m
  exact ⟨s,v.trans u,n⟩

theorem Tiny.mono (a : Tiny E) (h : ∀ p x, F p x → E p x) : Tiny F :=
  a.weaken (fun p x m => ⟨p,le_rfl,h p x m⟩)

theorem Tiny.image (a : Tiny E) (f : X → Y) :
    Tiny (fun p y => ∃ x, E p x ∧ f x = y) := by
  intro p
  obtain ⟨q,l,b⟩ := a p
  refine ⟨q,l,(b.image f).mono ?_⟩
  rintro y ⟨r,u,x,e,h⟩
  exact ⟨x,⟨r,u,e⟩,h⟩

theorem Tiny.either (a : Tiny E) (b : Tiny F) :
    Tiny (fun p x => E p x ∨ F p x) := by
  intro p
  obtain ⟨q,l,u⟩ := a p
  obtain ⟨r,m,v⟩ := b q
  refine ⟨r,m.trans l,(u.union v).mono ?_⟩
  rintro x ⟨s,k,h|h⟩
  · exact Or.inl ⟨s,k.trans m,h⟩
  exact Or.inr ⟨s,k,h⟩

theorem Tiny.bind (cl : IsCountablyClosed P) (a : Tiny E)
    {A : X → P → Y → Prop} (b : ∀ x, Tiny (A x)) :
    Tiny (fun p y => ∃ x, E p x ∧ A x p y) := by
  intro p
  obtain ⟨q,l,c⟩ := a p
  have : Countable (options E q) := c.to_subtype
  obtain ⟨r,m,g⟩ := together cl q (A := fun x : options E q => fun t =>
    (options (A x) t).Countable) (fun x => b x) (fun _ _ _ h e => e.mono (options_mono h))
  refine ⟨r,m.trans l,(countable_iUnion g).mono ?_⟩
  rintro y ⟨t,h,x,u,v⟩
  exact mem_iUnion.mpr ⟨⟨x,t,h.trans m,u⟩,t,h,v⟩

abbrev Counted (X : Type u) := {s : Set X // s.Countable}

theorem Tiny.cover (h : Tiny E) :
    ∃ a : ElementName P (Counted X), ∀ p s, a.read p s → options E p ⊆ s.val := by
  apply ElementName.choose_mono
  · intro p
    obtain ⟨q,l,c⟩ := h p
    exact ⟨q,l,⟨_,c⟩,Subset.rfl⟩
  exact fun h e => (options_mono h).trans e

theorem Tiny.name (a : ElementName P X) : Tiny a.read := by
  intro p
  obtain ⟨q,l,x,r⟩ := a.dense p
  refine ⟨_,l,(countable_singleton x).mono ?_⟩
  rintro y ⟨s,u,e⟩
  exact a.unique e (a.mono u r)

theorem Tiny.read (a : ElementName P Y) {A : Y → Set X}
    (b : ∀ y, (A y).Countable) : Tiny (fun p x => ∃ y, a.read p y ∧ x ∈ A y) := by
  intro p
  obtain ⟨q,l,y,r⟩ := a.dense p
  refine ⟨_,l,(b y).mono ?_⟩
  rintro x ⟨s,u,z,e,m⟩
  exact a.unique e (a.mono u r) ▸ m

theorem decide {J : Type u} [Countable J] (cl : IsCountablyClosed P)
    (p : P) (f : J → ElementName P X) : ∃ q ≤ p, ∃ g : J → X, ∀ i, (f i).read q (g i) := by
  obtain ⟨q,l,c⟩ := together cl p (A := fun i r => ∃ x, (f i).read r x)
    (fun i => (f i).dense) (fun i _ _ h ⟨x,k⟩ => ⟨x,(f i).mono h k⟩)
  exact ⟨q,l,Classical.axiomOfChoice c⟩

theorem Tiny.sum {J : Type*} [Countable J] (cl : IsCountablyClosed P)
    {E : J → P → X → Prop} (a : ∀ j, Tiny (E j)) :
    Tiny (fun p x => ∃ j, E j p x) := by
  intro p
  obtain ⟨q,l,h⟩ := together cl p (A := fun i t => (options (E i) t).Countable)
    (fun i => a i) (fun _ _ _ u h => h.mono (options_mono u))
  refine ⟨q,l,(countable_iUnion h).mono ?_⟩
  rintro x ⟨r,m,i,e⟩
  exact mem_iUnion.mpr ⟨i,r,m,e⟩

section
open Agreement

abbrev valB {P : Type u} [Preorder P] := regularCompletionMap (P := P)

theorem tiny_of_small {f : X → RegularCompletion P} (h : Small f)
    (e : ∀ p x, E p x → valB p ≤ f x) : Tiny E := by
  intro p
  obtain ⟨b,l,u,c⟩ := h _ (valB.ne_bot p)
  obtain ⟨q,m,d⟩ := valB.exists_le_apply_le_of_le u l
  refine ⟨q,m,c.mono ?_⟩
  rintro x ⟨r,a,w⟩
  exact ne_bot_of_le_ne_bot (valB.ne_bot r) (le_inf ((valB.monotone' a).trans d) (e _ _ w))

def truth (E : P → X → Prop) (x : X) : RegularCompletion P :=
  event valB (fun p => E p x)

theorem support_truth (d : Persists E) (p : P) : support (valB p) (truth E) ⊆ options E p := by
  intro x h
  obtain ⟨q,l,m⟩ := valB.exists_le_apply_le_of_inf_ne_bot h
  obtain ⟨r,u,a⟩ := (event_iff valB (fun p => E p x) (fun l e => d l e) q).mp m _ le_rfl
  exact ⟨r,u.trans l,a⟩

theorem global (h : Over.Prepared κ P) (hi : κ.IsInaccessible)
    {G : P → Idx κ → Prop} (d : Persists G)
    (a : ∀ b, Tiny (fun p x => G p x ∧ x < b)) : Tiny G := by
  have onI : OnInitial (truth G) := by
    intro i b pos
    obtain ⟨p,u⟩ := valB.exists_le pos
    obtain ⟨q,l,c⟩ := a i p
    refine ⟨_,(valB.monotone' l).trans u,valB.ne_bot q,c.mono ?_⟩
    rintro x ⟨m,t⟩
    obtain ⟨r,w,e⟩ := support_truth d _ m
    exact ⟨r,w,e,t⟩
  exact tiny_of_small (onI.small h.keep h.one (Compare.uncountable hi))
    (fun _ _ a => event_of _ a)

abbrev Fn (P : Type u) [Preorder P] (X : Type u) := X → ElementName P X

def Hits (g f : Fn P X) (p : P) (x : X) := ∃ y, (f x).read p y ∧ (g x).read p y

def Separated (g : Fn P X) :=
  ∀ ⦃p x y v⦄, (g x).read p v → (g y).read p v → x = y

theorem realize {a : Matrix (RegularCompletion P) κ} (tot : Total a)
    (one : IsSingleValued a) :
    ∃ g : Fn P (Idx κ), ∀ x p y, (g x).read p y ↔ valB p ≤ a x y := by
  have e (x : Idx κ) : ∃ b : ElementName P (Idx κ),
      ∀ p y, b.read p y ↔ valB p ≤ a x y := by
    let b : ElementName P (Idx κ) := {
      read := fun p y => valB p ≤ a x y
      mono := fun l h => (valB.monotone' l).trans h
      unique := fun {p y z} l h => by_contra fun m =>
        ne_bot_of_le_ne_bot (valB.ne_bot p) (le_inf l h) (one x _ _ m)
      dense := fun p => exists_le_component valB (a x) (le_top.trans_eq (tot x).symm) }
    exact ⟨b,fun _ _ => Iff.rfl⟩
  exact Classical.axiomOfChoice e

theorem match_names (h : Over.Prepared κ P) (e : X ↪ Idx κ)
    (f : X → Fn P (Idx κ)) :
    ∃ g : Fn P (Idx κ), Separated g ∧ ∀ i, Tiny (Hits g (f i)) := by
  let t := extend e f (fun _ x => ElementName.const P x)
  obtain ⟨a,tot,one,inj,u⟩ := h.avoid _ (fun i => ElementName.single valB (t i))
  obtain ⟨g,b⟩ := realize tot one
  refine ⟨g,?_,fun i => ?_⟩
  · intro p x y v l m
    exact by_contra fun ne => ne_bot_of_le_ne_bot (valB.ne_bot p)
      (le_inf ((b x p v).mp l) ((b y p v).mp m)) (inj v x y ne)
  have eq : t (e i) = f i := e.injective.extend_apply _ _ _
  refine tiny_of_small (u (e i)) ?_
  rintro p x ⟨y,l,m⟩
  rw [← eq] at l
  exact le_iSup_of_le y (le_inf (event_of _ l) ((b _ _ _).mp m))
end

section
variable {h : Over.Prepared κ P} {g f : Fn P X}

theorem closed (h : Over.Prepared κ P) : IsCountablyClosed P :=
  isLtClosed_aleph_one_iff.mp h.closed

theorem infinite (hi : κ.IsInaccessible) : Infinite (Idx κ) :=
  aleph0_le_mk_iff.mp (hi.aleph0_lt.le.trans_eq (mk_ord_toType _).symm)

def Meets (g : Fn P X) (L : X → P → X → Prop) (p : P) (x : X) :=
  ∃ y, (g x).read p y ∧ L x p y

theorem enumerate (h : Tiny E) (d : Persists E) (x : X) :
    ∃ f : ℕ → ElementName P X, ∀ p y, E p y → ∃ q ≤ p, ∃ n, (f n).read q y := by
  obtain ⟨a,r⟩ := h.cover
  choose b hb using fun A : Counted X =>
    (A.property.insert x).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun n => a.map (fun A => b A n),fun p y m => ?_⟩
  obtain ⟨q,l,A,t⟩ := a.dense p
  have v := r q A t ⟨_,le_rfl,d l m⟩
  obtain ⟨n,u⟩ := (hb A).subset (mem_insert_of_mem x v)
  exact ⟨q,l,n,A,t,u⟩

theorem lists (h : Over.Prepared κ P) (hi : κ.IsInaccessible) (e : X ↪ Idx κ)
    (L : X → Idx κ → P → Idx κ → Prop) (a : ∀ i x, Tiny (L i x))
    (d : ∀ i x, Persists (L i x)) :
    ∃ g : Fn P (Idx κ), Separated g ∧ ∀ i, Tiny (Meets g (L i)) := by
  have : Infinite (Idx κ) := infinite hi
  let c := (e.prodMap (Infinite.natEmbedding (Idx κ))).trans (square _).toEmbedding
  choose b hb using fun i x => enumerate (a i x) (d i x) x
  obtain ⟨g,t,u⟩ := match_names h c (fun i x => b i.1 x i.2)
  refine ⟨g,t,fun i => ?_⟩
  apply (Tiny.sum (closed h) (fun n => u (i,n))).weaken
  rintro p x ⟨y,r,m⟩
  obtain ⟨q,l,n,v⟩ := hb i x p y m
  exact ⟨q,l,n,y,v,(g x).mono l r⟩
end

variable {a b c i j k v w : Idx κ} {α β : OmegaOne.{u}}

/-- A possibly partial ranking past the endpoint is harmless.
Inside each specified initial segment the ranks are distinct. -/
structure Ranking (P : Type u) [Preorder P] (κ : Cardinal.{u}) where
  rank : Idx κ → Idx κ → ElementName P OmegaOne.{u}
  inj : ∀ {b i j p α}, i < b → j < b → (rank b i).read p α → (rank b j).read p α → i = j

theorem ranking (h : Over.Prepared κ P) : Nonempty (Ranking P κ) := by
  have ne : Nonempty OmegaOne.{u} :=
    mk_ne_zero_iff.mp (mk_one.trans_ne isRegular_aleph_one.ne_zero)
  have step (b : Idx κ) : ∃ f : Iio b → ElementName P OmegaOne.{u},
      ∀ ⦃i j p α⦄, (f i).read p α → (f j).read p α → i = j := by
    by_cases g : #(Iio b) ≤ ℵ_ 1
    · obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (g.trans_eq mk_one.symm)
      exact ⟨fun i => .const P (e i),fun _ _ _ _ m n => e.injective
        ((show _ = _ from Eq.symm m).trans n)⟩
    have e : #(Iio b) = #b.toOrd.val.ToType :=
      (mk_predecessors b).trans (mk_toType _).symm
    obtain ⟨u⟩ := Cardinal.eq.mp e
    obtain ⟨F⟩ := h.collapse b ((lt_of_not_ge g).trans_eq (mk_predecessors _))
    choose f hf using fun i : Iio b => ElementName.choose_mono
      (fun p x => F.read p x (u i)) (fun p => F.hit p (u i)) (fun l => F.mono l)
    exact ⟨f,fun _ _ _ _ m n => u.injective (F.unique (hf _ _ _ m) (hf _ _ _ n))⟩
  choose f t using step
  let r (b i : Idx κ) := if l : i < b then f b ⟨i,l⟩
    else ElementName.const P (Classical.arbitrary OmegaOne.{u})
  refine ⟨r,?_⟩
  intro b i j p α l m u v
  dsimp only [r] at u v
  rw [dite_eq_left l] at u
  rw [dite_eq_left m] at v
  exact congrArg Subtype.val (t b u v)

theorem Tiny.fixed {A : Set X} (h : A.Countable) :
    Tiny (fun (_ : P) x => x ∈ A) := by
  intro p
  refine ⟨p,le_rfl,h.mono ?_⟩
  rintro x ⟨_,_,m⟩
  exact m

theorem Tiny.subsingleton (d : Persists E) (h : ∀ p x y, E p x → E p y → x = y) :
    Tiny E := by
  intro p
  by_cases a : ∃ q ≤ p, ∃ x, E q x
  · obtain ⟨q,l,x,u⟩ := a
    refine ⟨q,l,(countable_singleton x).mono ?_⟩
    rintro y ⟨r,m,e⟩
    exact h r y x e (d m u)
  exact ⟨p,le_rfl,(countable_empty : (∅ : Set X).Countable).mono
    (fun x ⟨q,l,e⟩ => (a ⟨q,l,x,e⟩).elim)⟩

theorem Tiny.bound {A : X → P → Idx κ → Prop}
    (h : Over.Prepared κ P) (hi : κ.IsInaccessible) (small : #X < κ)
    (a : ∀ x, Tiny (A x)) (dwn : ∀ x, Persists (A x)) (p : P) :
    ∃ q ≤ p, ∃ b, ∀ r ≤ q, ∀ x i, A x r i → i < b := by
  choose E e using fun x => (a x).cover
  have step (x) (p) : ∃ q ≤ p, ∃ t, ∀ r ≤ q, ∀ i, A x r i → i < t := by
    obtain ⟨q,l,T,m⟩ := (E x).dense p
    obtain ⟨t,u⟩ := exists_strict_bound hi.isRegular
      (T.property.le_aleph0.trans_lt hi.aleph0_lt) (fun j : T.val => j.val)
    exact ⟨q,l,t,fun _ n _ v => u ⟨_,e x q T m ⟨_,n,v⟩⟩⟩
  choose f a using fun x => ElementName.choose_mono
    (fun p t => ∀ r ≤ p, ∀ i, A x r i → i < t) (step x)
    (fun u h r v => h r (v.trans u))
  obtain ⟨g,m⟩ := exists_name_above h.keep small f
  obtain ⟨q,l,b,d⟩ := g.dense p
  refine ⟨q,l,b,fun r u x i e => ?_⟩
  obtain ⟨w,k,t,c⟩ := (f x).dense r
  exact (a x w t c w le_rfl i (dwn x k e)).trans (m x w t b c (g.mono (k.trans u) d))

namespace Ranking
variable (R : Ranking P κ)

def part (b : Idx κ) (u : OmegaOne.{u}) (p : P) (i : Idx κ) :=
  i < b ∧ ∃ t, (R.rank b i).read p t ∧ t ≤ u

def cut (b j : Idx κ) (p : P) (i : Idx κ) :=
  ∃ u, (R.rank b j).read p u ∧ R.part b u p i

theorem part_mono (b u) : Persists (R.part b u) := by
  rintro p q l i ⟨a,t,h,m⟩
  exact ⟨a,t,(R.rank _ _).mono l h,m⟩

theorem cut_mono (b j) : Persists (R.cut b j) := by
  rintro p q l i ⟨u,h,k⟩
  exact ⟨u,(R.rank _ _).mono l h,R.part_mono _ _ l k⟩

theorem few_part (cl : IsCountablyClosed P) (b u) : Tiny (R.part b u) := by
  have : Countable (Iic u) := (Bounds.initialCountable u).to_subtype
  let E (t : Iic u) (p : P) (i : Idx κ) := i < b ∧ (R.rank b i).read p t.val
  have a (t) : Tiny (E t) := Tiny.subsingleton
    (fun _ _ l _ e => ⟨e.1,(R.rank _ _).mono l e.2⟩)
    (fun _ _ _ h m => R.inj h.1 m.1 h.2 m.2)
  apply (Tiny.sum cl a).mono
  rintro p x ⟨l,t,h,m⟩
  exact ⟨⟨_,m⟩,l,h⟩

theorem few_cut (cl : IsCountablyClosed P) (b j) : Tiny (R.cut b j) :=
  (Tiny.name (R.rank b j)).bind cl (R.few_part cl b)

theorem below (a : i < b) (m : (R.rank b i).read p α)
    (l : (R.rank b j).read p β) (e : α ≤ β) : R.cut b j p i :=
  ⟨β,l,a,α,m,e⟩

end Ranking

structure Coding (P X : Type u) [Preorder P] where
  code : Counted X → ElementName P X
  box : X → P → X → Prop
  down : ∀ v, Persists (box v)
  small : ∀ v, Tiny (box v)
  sub : ∀ {A p v}, (code A).read p v → ∀ ⦃x⦄, x ∈ A.val → box v p x
  few : ∀ A : Counted X, Tiny (fun p v => ∃ T : Counted X, T.val ⊆ A.val ∧ (code T).read p v)

namespace Ranking
section
open Bounds
variable [Nonempty (Idx κ)] [Nonempty OmegaOne.{u}] (R : Ranking P κ)

def stamp (A : Counted (Idx κ)) (p : P) (c : Idx κ × OmegaOne.{u}) :=
  c.1 = bound A.val ∧ ∃ r : A.val → OmegaOne.{u},
    (∀ x : A.val, (R.rank c.1 x).read p (r x)) ∧ c.2 = bound (range r)

theorem stamp_mono (A : Counted (Idx κ)) : Persists (R.stamp A) := by
  rintro _ _ l c ⟨e,r,k,u⟩
  exact ⟨e,r,fun x => (R.rank _ _).mono l (k x),u⟩

theorem stamp_dense (cl : IsCountablyClosed P) (A : Counted (Idx κ)) (p : P) :
    ∃ q ≤ p, ∃ c, R.stamp A q c := by
  have : Countable A.val := A.property.to_subtype
  obtain ⟨q,l,r,h⟩ := decide cl p (fun x : A.val => R.rank (bound A.val) x)
  exact ⟨q,l,⟨_,bound (range r)⟩,rfl,r,h,rfl⟩

def label (cl : IsCountablyClosed P) (A : Counted (Idx κ)) :
    ElementName P (Idx κ × OmegaOne.{u}) where
  read := R.stamp A
  mono := fun l m => R.stamp_mono _ l m
  dense := R.stamp_dense cl A
  unique := by
    rintro p ⟨b,u⟩ ⟨c,v⟩ ⟨e,r,h,a⟩ ⟨t,s,k,f⟩
    change b = _ at e
    change c = _ at t
    subst b c
    have eq : r = s := funext fun x => (R.rank _ _).unique (h x) (k x)
    exact Prod.ext rfl (a.trans ((congrArg (fun z => bound (range z)) eq).trans f.symm))
end

variable (R : Ranking P κ)
open Bounds
variable [Nonempty (Idx κ)] [Nonempty OmegaOne.{u}]

omit [Nonempty OmegaOne.{u}] [Nonempty (Idx κ)] in
theorem high (hi : κ.IsInaccessible) : ℵ₀ < cof (Idx κ) := by
  unfold Idx
  rw [Ordinal.cof_toType,hi.isRegular.cof_ord]
  exact hi.aleph0_lt

omit [Nonempty OmegaOne.{u}] [Nonempty (Idx κ)] in
theorem high_one : ℵ₀ < cof OmegaOne.{u} := by
  unfold OmegaOne
  rw [Ordinal.cof_toType,isRegular_aleph_one.cof_ord]
  exact aleph0_lt_aleph_one

theorem over (cl : IsCountablyClosed P) (A : Counted (Idx κ)) (b : Idx κ) :
    Tiny (fun p (c : Idx κ × OmegaOne.{u}) => c.1 = b ∧ ∃ T : Counted (Idx κ), T.val ⊆ A.val ∧ R.stamp T p c) := by
  have : Countable A.val := A.property.to_subtype
  intro p
  obtain ⟨q,l,r,e⟩ := decide cl p (fun x : A.val => R.rank b x)
  have few := few_bounds (countable_range r)
    ((countable_range r).le_aleph0.trans_lt high_one)
  refine ⟨q,l,(few.image (Prod.mk b)).mono ?_⟩
  rintro ⟨c,t⟩ ⟨w,u,m,T,sub,_,s,h,k⟩
  change c = b at m
  subst c
  have a : range s ⊆ range r := by
    rintro _ ⟨x,rfl⟩
    let y : A.val := ⟨x.val,sub x.property⟩
    exact ⟨y,(R.rank b _).unique ((R.rank _ _).mono u (e y)) (h x)⟩
  exact ⟨t,⟨_,mem_powerset a,k.symm⟩,rfl⟩

theorem few_stamps (hi : κ.IsInaccessible) (cl : IsCountablyClosed P)
    (A : Counted (Idx κ)) :
    Tiny (fun p c => ∃ T : Counted (Idx κ), T.val ⊆ A.val ∧ R.stamp T p c) := by
  have : Countable (bound '' 𝒫 A.val) :=
    (few_bounds A.property (A.property.le_aleph0.trans_lt (high hi))).to_subtype
  apply (Tiny.sum cl (fun b : bound '' 𝒫 A.val => R.over cl A b.val)).mono
  rintro p c ⟨T,u,e⟩
  exact ⟨⟨_,⟨_,mem_powerset u,rfl⟩⟩,e.1,T,u,e⟩

theorem inside (hi : κ.IsInaccessible) {A : Counted (Idx κ)}
    (a : R.stamp A p (b,α)) (m : i ∈ A.val) : R.part b α p i := by
  obtain ⟨t,r,e,l⟩ := a
  have : Countable A.val := A.property.to_subtype
  refine ⟨?_,r ⟨_,m⟩,e ⟨_,m⟩,?_⟩
  · exact (boundedBy (A.property.le_aleph0.trans_lt (high hi)) i m).trans_eq t.symm
  exact ((boundedBy ((countable_range r).le_aleph0.trans_lt high_one)
    _ (mem_range_self _)).trans_eq l.symm).le

include R in
theorem coding (hi : κ.IsInaccessible) (cl : IsCountablyClosed P)
    (e : Idx κ × OmegaOne.{u} ↪ Idx κ) : Nonempty (Coding P (Idx κ)) := by
  let f := invFun e
  refine ⟨fun A => (R.label cl A).map e,
    fun v => R.part (f v).1 (f v).2,fun _ => R.part_mono _ _,
    fun _ => R.few_part cl _ _,?_,?_⟩
  · rintro A p v ⟨⟨b,u⟩,m,rfl⟩ i a
    have r : f (e (b,u)) = (b,u) := leftInverse_invFun e.injective _
    rw [r]
    exact R.inside hi m a
  intro A
  apply ((R.few_stamps hi cl A).image e).mono
  rintro p v ⟨T,u,c,h,rfl⟩
  exact ⟨c,⟨T,u,h⟩,rfl⟩

end Ranking

theorem coding (hi : κ.IsInaccessible) (h : Over.Prepared κ P) :
    Nonempty (Coding P (Idx κ)) := by
  have : Infinite (Idx κ) := infinite hi
  have : Nonempty OmegaOne.{u} := mk_ne_zero_iff.mp
    (mk_one.trans_ne isRegular_aleph_one.ne_zero)
  obtain ⟨e⟩ := (Cardinal.le_def OmegaOne.{u} (Idx κ)).mp (mk_one.le.trans
    ((Compare.uncountable hi).le.trans_eq (mk_ord_toType _).symm))
  obtain ⟨R⟩ := ranking h
  exact R.coding hi (closed h) (((Embedding.refl _).prodMap e).trans (square _).toEmbedding)

end BAOmega2.Over
