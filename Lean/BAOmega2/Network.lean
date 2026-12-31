module

public import BAOmega2.Addresses
public import BAOmega2.MatchingModel

@[expose] public section

/-! # Forcing on a well-founded dependency relation -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Network
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation
variable {N : Type u}

/-- Coordinates can have different types of entries. The memory
relation is transitive. A suborder is specified by a set of coordinates
containing the memories of all its members. -/
structure Shape (N : Type u) where
  V : N → Type u
  mem : N → Set N
  trans : ∀ {i j}, i ∈ mem j → mem i ⊆ mem j
  wf : WellFounded (fun i j => i ∈ mem j)
  small : Set N → Prop
  empty : small ∅
  one : ∀ i, small {i}
  sub : ∀ {s t}, s ⊆ t → small t → small s
  add : ∀ {s t}, small s → small t → small (s ∪ t)
  many : ∀ s : ℕ → Set N, (∀ i, small (s i)) → small (⋃ i, s i)

section
variable {S : Shape N} {A B : Set N} {i j : N}

def Shape.Closed (S : Shape N) (A : Set N) := ∀ ⦃i⦄, i ∈ A → S.mem i ⊆ A

theorem Shape.closed (S : Shape N) (i : N) : S.Closed (S.mem i) :=
  fun _ h => S.trans h

theorem Shape.Closed.inter (a : S.Closed A) (b : S.Closed B) : S.Closed (A ∩ B) :=
  fun _ h _ l => ⟨a h.1 l,b h.2 l⟩

@[ext] structure Word (S : Shape N) where
  get : ∀ i, Option (S.V i)
  small : S.small {i | get i ≠ none}

namespace Word
variable {p q r : Word S}

def supp (p : Word S) := {i | p.get i ≠ none}

def zero (S : Shape N) : Word S :=
  ⟨fun _ => none,by simpa using S.empty⟩

def trim (A : Set N) (p : Word S) : Word S where
  get i := if i ∈ A then p.get i else none
  small := S.sub (t := p.supp) (fun i h e => h (by simp [e])) p.small

def patch (A : Set N) (p q : Word S) : Word S where
  get i := if i ∈ A then q.get i else p.get i
  small := by
    refine S.sub (t := p.supp ∪ q.supp) ?_ (S.add p.small q.small)
    intro i h
    by_cases a : i ∈ A
    · exact Or.inr fun e => h (by simp [a,e])
    exact Or.inl fun e => h (by simp [a,e])

@[simp] theorem get_trim (a : i ∈ A) (p : Word S) : (trim A p).get i = p.get i :=
  ite_eq_left a

@[simp] theorem get_out (a : i ∉ A) (p : Word S) : (trim A p).get i = none :=
  ite_eq_right a

@[simp] theorem get_patch (a : i ∈ A) (p q : Word S) : (patch A p q).get i = q.get i :=
  ite_eq_left a

@[simp] theorem get_other (a : i ∉ A) (p q : Word S) : (patch A p q).get i = p.get i :=
  ite_eq_right a

theorem supported : trim A p = p ↔ p.supp ⊆ A := by
  constructor
  · intro e i h
    by_contra a
    exact h ((congrArg (fun t => t.get i) e).symm.trans (get_out a p))
  intro h
  apply Word.ext
  funext i
  by_cases a : i ∈ A
  · exact get_trim a _
  exact (get_out a _).trans (by_contra fun e => a (h fun m => e m.symm))

theorem restrict (A B : Set N) (p : Word S) : trim A (trim B p) = trim (A ∩ B) p := by
  apply Word.ext
  funext i
  by_cases a : i ∈ A <;> simp [trim,a]

theorem restrict_left (a : A ⊆ B) (p : Word S) : trim A (trim B p) = trim A p := by
  rw [restrict,inter_eq_self_of_subset_left a]

theorem restrict_right (a : A ⊆ B) (p : Word S) : trim B (trim A p) = trim A p := by
  rw [restrict,inter_eq_self_of_subset_right a]

theorem trim_patch (A : Set N) (p q : Word S) : trim A (patch A p q) = trim A q := by
  apply Word.ext
  funext i
  by_cases h : i ∈ A <;> simp [h]

theorem patch_trim (h : A ⊆ B) (p q : Word S) :
    trim B (patch A p q) = patch A (trim B p) q := by
  apply Word.ext
  funext i
  by_cases a : i ∈ A
  · simp [a,h a]
  by_cases b : i ∈ B <;> simp [a,b]

end Word

/-- At each single coordinate, omission is the weakest entry. -/
structure Cell (V : Type u) where
  le : Option V → Option V → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  top : ∀ a, le a none
  strict : ∀ {a}, le none a → a = none

namespace Cell
variable {V : Type u} (R : Cell V)

def Down (a : ℕ → Option V) := ∀ ⦃i j⦄, i ≤ j → R.le (a j) (a i)

def Greatest (a : ℕ → Option V) (v : Option V) :=
  (∀ n, R.le v (a n)) ∧ ∀ t, (∀ n, R.le t (a n)) → R.le t v

theorem Greatest.tail {R : Cell V} {a : ℕ → Option V} (h : R.Down a) (n : ℕ)
    (v : Option V) : R.Greatest (fun i => a (n+i)) v ↔ R.Greatest a v := by
  have eq (x) : (∀ i, R.le x (a (n+i))) ↔ ∀ i, R.le x (a i) :=
    ⟨fun p i => R.trans (p i) (h (Nat.le_add_left _ _)),fun p i => p (n+i)⟩
  simp only [Greatest,eq]

end Cell

/-- A rule may consult the order on its memory. A single choice of
bound must work for every evaluation in which the entries descend. -/
structure Rules (S : Shape N) where
  eval : ∀ i, (Word S → Word S → Prop) → Word S → Cell (S.V i)
  uniform : ∀ i r (s : ℕ → Option (S.V i)), ∃ x, ∀ v,
    (eval i r v).Down s → (eval i r v).Greatest s x

namespace Rules
variable (F : Rules S)

def check : N → Word S → Word S → Prop :=
  S.wf.fix (C := fun _ => Word S → Word S → Prop) fun i past p q =>
    let r (a b) := ∀ j (h : j ∈ S.mem i), past j h a b
    ∀ v, r v p → (F.eval i r (v.trim (S.mem i))).le (p.get i) (q.get i)

def On (A : Set N) (p q : Word S) := ∀ ⦃i⦄, i ∈ A → F.check i p q

def prior (i : N) (p q : Word S) := ∀ j, j ∈ S.mem i → F.check j p q

def cell (i : N) (v : Word S) := F.eval i (F.prior i) (v.trim (S.mem i))

theorem check_iff (i : N) (p q : Word S) : F.check i p q ↔
    ∀ v, F.prior i v p → (F.cell i v).le (p.get i) (q.get i) := by
  conv => lhs; unfold check; rw [WellFounded.fix_eq]
  rfl

variable {F} {p q t : Word S}

theorem check.apply (h : F.check i p q) (v : Word S) (a : F.prior i v p) :
    (F.cell i v).le (p.get i) (q.get i) := (F.check_iff _ _ _).mp h v a

theorem eq (F : Rules S) (e : p.get i = q.get i) : F.check i p q :=
  (F.check_iff _ _ _).mpr (fun v _ => e ▸ (F.cell i v).refl _)

theorem off (F : Rules S) (e : q.get i = none) : F.check i p q :=
  (F.check_iff _ _ _).mpr (fun v _ => e.symm ▸ (F.cell i v).top _)

theorem check.trans (h : F.check i p q) (a : F.check i q t) (l : F.prior i p q) :
    F.check i p t := by
  induction i using S.wf.induction generalizing p q t with
  | h i ih =>
    refine (F.check_iff _ _ _).mpr fun v b => (F.cell i v).trans (h.apply v b) ?_
    apply a.apply
    exact fun j hj => ih j hj (b j hj) (l j hj) (fun k e => b k (S.trans hj e))

theorem check.present (h : F.check i p q) (m : i ∈ q.supp) : i ∈ p.supp := by
  intro e
  have a := h.apply p (fun _ _ => F.eq rfl)
  rw [e] at a
  exact m ((F.cell i p).strict a)

end Rules

variable {F : Rules S} {p q r t : Word S}

namespace Rules
theorem check.right (h : F.check i p q) (e : q.get i = r.get i) : F.check i p r := by
  rw [F.check_iff] at h ⊢
  rw [← e]
  exact h

theorem prior.refl (F : Rules S) (i : N) (p : Word S) : F.prior i p p :=
  fun _ _ => F.eq rfl

theorem prior.trans (h : F.prior i p q) (a : F.prior i q r) :
    F.prior i p r :=
  fun j hj => (h j hj).trans (a j hj) fun k hk => h k (S.trans hj hk)

theorem check.left (h : F.check i p q) (e : r.get i = p.get i) (l : F.prior i r p) :
    F.check i r q := by
  rw [F.check_iff]
  exact fun v a => e.symm ▸ h.apply v (a.trans l)

theorem On.prior (h : F.On A p q) (a : S.mem i ⊆ A) : F.prior i p q :=
  fun _ e => h (a e)

theorem On.trans (h : F.On A p q) (l : F.On A q r) (a : S.Closed A) :
    F.On A p r :=
  fun _ e => (h e).trans (l e) (h.prior (a e))

theorem On.mono (h : F.On A p q) (b : B ⊆ A) : F.On B p q :=
  fun _ e => h (b e)

theorem On.congr (h : F.On A p q) (a : S.Closed A)
    (x : ∀ i ∈ A, r.get i = p.get i) (y : ∀ i ∈ A, t.get i = q.get i) :
    F.On A r t :=
  fun i e => ((h e).right (y i e).symm).left (x i e) fun j u => F.eq (x j (a e u))

theorem On.trim (h : F.On A p q) (a : S.Closed A) :
    F.On A (p.trim A) (q.trim A) :=
  h.congr a (fun _ e => Word.get_trim e _) (fun _ e => Word.get_trim e _)

theorem On.of_trim (h : F.On A (p.trim A) (q.trim A)) (a : S.Closed A) :
    F.On A p q :=
  h.congr a (fun _ e => (Word.get_trim e _).symm) (fun _ e => (Word.get_trim e _).symm)

theorem prior.on (h : F.prior i p q) : F.On (S.mem i) p q :=
  fun j e => h j e

theorem prior.of_on (h : F.On (S.mem i) p q) : F.prior i p q := h.prior Subset.rfl

end Rules

/-- The underlying word is independent of the chosen rules. -/
@[ext] structure Force (F : Rules S) where
  val : Word S

namespace Force
section
variable {x y z : Force F}

instance : Preorder (Force F) where
  le x y := ∀ i, F.check i x.val y.val
  le_refl _ _ := F.eq rfl
  le_trans _ _ _ h a i := (h i).trans (a i) (fun j _ => h j)

instance : OrderTop (Force F) where
  top := ⟨Word.zero S⟩
  le_top _ _ := F.off rfl

theorem mono (h : x ≤ y) : y.val.supp ⊆ x.val.supp :=
  fun i => (h i).present

theorem prior (h : x ≤ y) (i) : F.prior i x.val y.val :=
  fun j _ => h j

theorem within (h : x ≤ y) (A) : F.On A x.val y.val := fun i _ => h i

theorem of_on (h : F.On A x.val y.val) (s : y.val.supp ⊆ A) : x ≤ y := by
  intro i
  by_cases a : i ∈ A
  · exact h a
  exact F.off (not_not.mp fun e => a (s e))

def cut (A : Set N) (x : Force F) : Force F := ⟨x.val.trim A⟩

def put (A : Set N) (x y : Force F) : Force F := ⟨Word.patch A x.val y.val⟩

theorem fixed : cut A x = x ↔ x.val.supp ⊆ A := by
  rw [← Word.supported]
  exact ⟨fun e => congrArg Force.val e,fun e => Force.ext e⟩

theorem narrow (h : A ⊆ B) (x : Force F) : cut A (cut B x) = cut A x :=
  Force.ext (Word.restrict_left h _)

theorem wide (h : A ⊆ B) (x : Force F) : cut B (cut A x) = cut A x :=
  Force.ext (Word.restrict_right h _)

theorem cut_put (A : Set N) (x y : Force F) : cut A (put A x y) = cut A y :=
  Force.ext (Word.trim_patch _ _ _)

theorem past (h : A ⊆ B) (x y : Force F) :
    cut B (put A x y) = put A (cut B x) y :=
  Force.ext (Word.patch_trim h _ _)

theorem le_cut (x : Force F) (A : Set N) : x ≤ cut A x := by
  intro i
  by_cases e : i ∈ A
  · exact F.eq (Word.get_trim e _).symm
  exact F.off (Word.get_out e _)

theorem cut_iff (h : S.Closed A) : cut A x ≤ cut A y ↔ F.On A x.val y.val :=
  ⟨fun e => (within e A).of_trim h,fun e => of_on (e.trim h) (fixed.mp (wide Subset.rfl y))⟩

theorem cut_mono (h : S.Closed A) : Monotone (cut (F := F) A) :=
  fun _ _ a => (cut_iff h).mpr (within a _)

theorem put_law (A : Set N) (x y : Force F) (eq : cut A y = y)
    (le : y ≤ cut A x) :
    cut A (put A x y) = y ∧ put A x y ≤ x ∧ put A x y ≤ y ∧
    ∀ z, z ≤ x → z ≤ y → z ≤ put A x y := by
  have c := (cut_put A x y).trans eq
  have b : put A x y ≤ y := (le_cut _ A).trans_eq c
  refine ⟨c,?_,b,?_⟩
  · have sub := within (b.trans le) A
    intro i
    by_cases a : i ∈ A
    · exact (sub a).right (Word.get_trim a _)
    exact F.eq (Word.get_other a _ _)
  intro z p q i
  by_cases a : i ∈ A
  · exact (q i).right (Word.get_patch a _ _).symm
  exact (p i).right (Word.get_other a _ _).symm

theorem joint (a : ∀ i ∈ x.val.supp ∩ y.val.supp, x.val.get i = y.val.get i) :
    Meet x y := by
  let z := put y.val.supp x y
  have above (i) (h : i ∈ y.val.supp) : z.val.get i = y.val.get i :=
    Word.get_patch h _ _
  refine ⟨z,of_on (A := x.val.supp) ?_ Subset.rfl,of_on (A := y.val.supp)
    (fun i hi => F.eq (above i hi)) Subset.rfl⟩
  intro i hi
  by_cases b : i ∈ y.val.supp
  · exact F.eq ((above i b).trans (a i ⟨hi,b⟩).symm)
  exact F.eq (Word.get_other b _ _)
end

variable {x y z : Force F} {s : ℕ → Force F}

def sees (s : ℕ → Force F) (i : N) (v : Word S) :=
  ∀ n, F.prior i v (s n).val

def stream (s : ℕ → Force F) (i : N) (n : ℕ) := (s n).val.get i

theorem descending (a : Antitone s) (h : sees s i p) :
    (F.cell i p).Down (stream s i) :=
  fun _ n e => (a e i).apply p (h n)

theorem sees_tail (a : Antitone s) (m : ℕ) (i : N) (p : Word S) :
    sees (fun n => s (m+n)) i p ↔ sees s i p :=
  ⟨fun b n => (b n).trans (prior (a (Nat.le_add_left n m)) i),fun b n => b (m+n)⟩

/-- The set of potential choices is defined from the memory and a
single stream of entries. It is independent of the rest of the word. -/
def Choices (s : ℕ → Force F) (i : N) : Set (Option (S.V i)) :=
  {x | (x ≠ none → ∃ n, (s n).val.get i ≠ none) ∧
    ∀ v, sees s i v → (F.cell i v).Greatest (stream s i) x}

theorem available (a : Antitone s) (i : N) : (Choices s i).Nonempty := by
  by_cases h : ∃ n, (s n).val.get i ≠ none
  · obtain ⟨x,u⟩ := F.uniform i (F.prior i) (stream s i)
    exact ⟨x,fun _ => h,fun v e => u _ (descending a e)⟩
  push Not at h
  refine ⟨none,fun ne => (ne rfl).elim,fun v _ => ⟨?_,fun t _ => (F.cell _ _).top t⟩⟩
  intro n
  rw [stream,h]
  exact (F.cell _ _).refl _

theorem choices_tail (a : Antitone s) (m : ℕ) (i : N) :
    Choices (fun n => s (m+n)) i = Choices s i := by
  have eq : (∃ n, (s (m+n)).val.get i ≠ none) ↔ ∃ n, (s n).val.get i ≠ none :=
    ⟨fun ⟨n,e⟩ => ⟨m+n,e⟩,fun ⟨n,e⟩ => ⟨n,mono (a (Nat.le_add_left n m)) e⟩⟩
  apply Set.ext
  intro v
  simp only [Choices,mem_ofPred_eq,eq,sees_tail a]
  apply and_congr_right'
  exact forall_congr' fun p => forall_congr' fun h =>
    Cell.Greatest.tail (descending a h) m v

theorem choices_cut (h : S.Closed A) (s : ℕ → Force F) (hi : i ∈ A) :
    Choices (fun n => cut A (s n)) i = Choices s i := by
  have eq (v) : sees (fun n => cut A (s n)) i v ↔ sees s i v :=
    ⟨fun p n j u => (p n j u).right (Word.get_trim (h hi u) _),
      fun p n j u => (p n j u).right (Word.get_trim (h hi u) _).symm⟩
  have entries : stream (fun n => cut A (s n)) i = stream s i :=
    funext fun _ => Word.get_trim hi _
  have val (n) : (cut A (s n)).val.get i = (s n).val.get i := Word.get_trim hi _
  simp only [Choices,eq,entries,val]

def pick {X : Type u} (t : Set (Option X)) : Option X :=
  if h : t.Nonempty then Classical.choose h else none

theorem picked {X : Type u} {t : Set (Option X)} (h : t.Nonempty) : pick t ∈ t := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

def limit (s : ℕ → Force F) : Force F := by
  refine ⟨⟨fun i => pick (Choices s i),?_⟩⟩
  refine S.sub (t := ⋃ n, (s n).val.supp) ?_ (S.many _ fun n => (s n).val.small)
  intro i hi
  by_cases h : (Choices s i).Nonempty
  · exact mem_iUnion.mpr ((picked h).1 hi)
  exact (hi (dite_eq_right h)).elim

theorem limit_spec (a : Antitone s) (i : N) :
    (limit s).val.get i ∈ Choices s i := picked (available a i)

theorem limit_le (a : Antitone s) (n : ℕ) : limit s ≤ s n := by
  intro i
  induction i using S.wf.induction generalizing n with
  | h i ih =>
    apply (F.check_iff _ _ _).mpr
    intro v b
    have all : sees s i v := fun m => b.trans fun j e => ih j e m
    exact ((limit_spec a i).2 v all).1 n

theorem le_limit (a : Antitone s) (h : ∀ n, x ≤ s n) : x ≤ limit s := by
  intro i
  apply (F.check_iff _ _ _).mpr
  intro v b
  have all : sees s i v := fun m => b.trans (prior (h m) _)
  exact ((limit_spec a i).2 v all).2 _ fun n => (h n i).apply v b

theorem limit_tail (a : Antitone s) (m : ℕ) : limit (fun n => s (m+n)) = limit s := by
  apply Force.ext
  apply Word.ext
  funext i
  exact congrArg pick (choices_tail a m i)

theorem limit_cut (h : S.Closed A) (a : Antitone s) :
    cut A (limit s) = limit (fun n => cut A (s n)) := by
  apply Force.ext
  apply Word.ext
  funext i
  by_cases hi : i ∈ A
  · exact (Word.get_trim hi _).trans (congrArg pick (choices_cut h s hi).symm)
  refine (Word.get_out hi _).trans (Eq.symm ?_)
  by_contra ne
  obtain ⟨n,v⟩ := (limit_spec ((cut_mono h).comp_antitone a) i).1 ne
  exact v (Word.get_out hi _)

theorem closed (F : Rules S) : IsLtClosed (ℵ_ (1 : Ordinal.{u})) (Force F) :=
  isLtClosed_aleph_one_iff.mpr (isCountablyClosed_iff.mpr fun _ h => ⟨_,limit_le h⟩)

theorem cut_comm (A B : Set N) (x : Force F) :
    cut A (cut B x) = cut B (cut A x) :=
  Force.ext ((Word.restrict _ _ _).trans (by rw [inter_comm]; exact (Word.restrict _ _ _).symm))

theorem cut_mix (A B : Set N) (x y : Force F) :
    cut B (put A x y) = put A (cut B x) (cut B y) := by
  apply Force.ext
  apply Word.ext
  funext i
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [cut,put,a,b]

theorem put_above (A : Set N) (h : z ≤ x) (l : z ≤ y) : z ≤ put A x y := by
  intro i
  by_cases a : i ∈ A
  · exact (l i).right (Word.get_patch a _ _).symm
  exact (h i).right (Word.get_other a _ _).symm

end Force

structure Filtration (S : Shape N) (I : Type u) [LinearOrder I] where
  seg : I → Set N
  closed : ∀ i, S.Closed (seg i)
  mono : Monotone seg

variable {I : Type u} [LinearOrder I]

def Filtration.cuts (E : Filtration S I) (F : Rules S) : Diagonal.Cuts I (Force F) where
  part i := Force.cut (E.seg i)
  mono i := Force.cut_mono (E.closed i)
  thin i k := Force.le_cut k (E.seg i)
  narrow h := Force.narrow (E.mono h)
  wide h := Force.wide (E.mono h)
  patch i := Force.put (E.seg i)
  law i := Force.put_law (E.seg i)
end

section
variable {X Y : Type u} {κ μ θ : Cardinal.{u}}

theorem few_top (hi : κ.IsInaccessible) {A : Set Y} (h : #A < succ κ) :
    #(candidates κ A) < succ κ := by
  let f (a : candidates κ A) : {s : Set A // #s < κ} :=
    ⟨Subtype.val ⁻¹' a.val,(mk_preimage_of_injective _ a.val
      Subtype.val_injective).trans_lt a.property.2⟩
  refine lt_succ_iff.mpr ((mk_le_of_injective (f := f) ?_).trans
    (small_subsets hi (lt_succ_iff.mp h)))
  intro a b eq
  have same : Subtype.val ⁻¹' a.val = (Subtype.val : A → Y) ⁻¹' b.val := congrArg Subtype.val eq
  apply Subtype.ext
  ext i
  by_cases m : i ∈ A
  · exact Set.ext_iff.mp same ⟨i,m⟩
  exact iff_of_false (fun u => m (a.property.1 u)) (fun u => m (b.property.1 u))

theorem few_inside (hi : κ.IsInaccessible) {A : Set Y} (h : #A < κ) :
    #(candidates μ A) < κ :=
  (mk_le_mk_of_subset (show candidates μ A ⊆ 𝒫 A from fun _ e => e.1)).trans_lt
    (Ranks.small_sets hi h)
end

section
variable {S : Shape N} {A : Set N} {L X : Type u} {κ : Cardinal.{u}}

/-- Only the values at an individual coordinate and the support
allowed on a fixed level have to be small. -/
structure Levels (S : Shape N) (A : Set N) (L : Type u) (κ : Cardinal.{u}) where
  lev : N → L
  count : ∀ p : Word S, p.supp ⊆ A → (lev '' p.supp).Countable
  cap : L → Cardinal.{u}
  small : ∀ l, cap l < κ
  bound : ∀ p : Word S, p.supp ⊆ A → ∀ l, #{n ∈ p.supp | lev n = l} ≤ cap l
  few : ∀ n ∈ A, #(S.V n) < κ

namespace Levels
variable (B : Levels S A L κ)

theorem restrict (hi : κ.IsInaccessible) {r : Set L} (small : #r < κ) :
    ∃ μ < κ, μ.IsRegular ∧ ∀ p : Word S, p.supp ⊆ A →
      #(p.supp ∩ B.lev ⁻¹' r : Set N) < μ := by
  let Y := Σ l : r, Idx (B.cap l)
  have size : #Y < κ := mk_sigma_lt hi.isRegular small (fun _ =>
    (mk_ord_toType _).trans_lt (B.small _))
  have lt := max_lt hi.aleph0_lt size
  refine ⟨_,hi.isSuccLimit.succ_lt lt,isRegular_succ (le_max_left _ _),fun p a => ?_⟩
  let e (l : r) := Classical.choice ((Cardinal.le_def _ _).mp
    ((B.bound p a l).trans_eq (mk_ord_toType _).symm))
  let f (n : ↥(p.supp ∩ B.lev ⁻¹' r : Set N)) : Y :=
    ⟨⟨_,n.property.2⟩,e _ ⟨_,n.property.1,rfl⟩⟩
  refine lt_succ_iff.mpr ((mk_le_of_injective (f := f) ?_).trans (le_max_right _ _))
  intro x y h
  have unique (l m : r) (n : {n ∈ p.supp | B.lev n = l.val})
      (k : {n ∈ p.supp | B.lev n = m.val})
      (u : (⟨l,e l n⟩ : Y) = ⟨m,e m k⟩) : n.val = k.val := by
    have leq : l = m := congrArg Sigma.fst u
    subst m
    exact congrArg Subtype.val ((e l).injective (eq_of_heq (Sigma.mk.inj u).2))
  exact Subtype.ext (unique _ _ _ _ h)

include B in
theorem pair (hi : κ.IsInaccessible) (card : #X = κ) (f : X → Word S)
    (h : ∀ x, (f x).supp ⊆ A) :
    ∃ x y, x ≠ y ∧ ∀ n ∈ (f x).supp ∩ (f y).supp, (f x).get n = (f y).get n := by
  have lt : ℵ_ 1 < κ := by simpa using hi.isSuccLimit.succ_lt hi.aleph0_lt
  let lev x := B.lev '' (f x).supp
  obtain ⟨e,r,sm,_,inter⟩ := delta hi.isRegular isRegular_aleph_one lt lev
    (fun x => lt_aleph_one_iff.mpr (B.count _ (h x)).le_aleph0) card
    (fun _ l => few_inside hi l)
  obtain ⟨μ,l,reg,bound⟩ := B.restrict hi (sm.trans lt)
  let key x := (f (e x)).supp ∩ B.lev ⁻¹' r
  obtain ⟨d,b,sb,sub,meet⟩ := delta hi.isRegular reg l key
    (fun x => bound _ (h _)) card (fun _ t => few_inside hi t)
  have ne : Nonempty X := mk_ne_zero_iff.mp (card.trans_ne hi.ne_zero)
  have root : b ⊆ A := fun _ hn => h _ (sub (Classical.arbitrary X) hn).1
  let data (x : X) (i : b) := (f (e (d x))).get i
  have size : #((i : b) → Option (S.V i)) < κ :=
    mk_pi_lt hi (sb.trans l) (fun i => option_small hi.aleph0_lt.le (B.few _ (root i.property)))
  have no : ¬Injective data :=
    fun inj => size.not_ge (card.ge.trans (mk_le_of_injective inj))
  unfold Injective at no
  push Not at no
  obtain ⟨x,y,a,z⟩ := no
  have de := d.injective.ne z
  refine ⟨_,_,e.injective.ne de,fun n g => ?_⟩
  have u : B.lev n ∈ r := (inter _ _ de).subset
    ⟨mem_image_of_mem _ g.1,mem_image_of_mem _ g.2⟩
  have v := (meet _ _ z).subset (show n ∈ key (d x) ∩ key (d y) from
    ⟨⟨g.1,u⟩,⟨g.2,u⟩⟩)
  exact congrFun a ⟨n,v⟩

end Levels
end

/-- A table of local orders, one for each possible earlier input. -/
structure Action (X V : Type u) where
  test : X → Cell V
  uniform : ∀ s : ℕ → Option V, ∃ x, ∀ v,
    (test v).Down s → (test v).Greatest s x

variable {V W X Y : Type u}

def Cell.pull (R : Cell V) (f : W → V) : Cell W where
  le a b := R.le (a.map f) (b.map f)
  refl _ := R.refl _
  trans a b := R.trans a b
  top _ := R.top _
  strict {a} h := by simpa using (R.strict (a := a.map f) h)

namespace Action
def map (R : Action X V) (g : Y → X) : Action Y V where
  test y := R.test (g y)
  uniform s := by
    obtain ⟨x,h⟩ := R.uniform s
    exact ⟨x,fun y => h (g y)⟩

def pull (R : Action X V) (e : W ≃ V) : Action X W where
  test x := (R.test x).pull e
  uniform s := by
    obtain ⟨y,h⟩ := R.uniform (fun n => (s n).map e)
    have inv : (y.map e.symm).map e = y := by cases y <;> simp
    refine ⟨y.map e.symm,fun v a => ?_⟩
    have b := h v a
    exact ⟨fun n => show (R.test v).le ((y.map e.symm).map e) _ from inv.symm ▸ b.1 n,
      fun t z => show (R.test v).le (t.map e) ((y.map e.symm).map e) from
        inv.symm ▸ b.2 _ z⟩

end Action

def Rules.ofActions {S : Shape N}
    (g : ∀ i, (Word S → Word S → Prop) → Action (Word S) (S.V i)) : Rules S where
  eval i r := (g i r).test
  uniform i r := (g i r).uniform

end BAOmega2.Network
