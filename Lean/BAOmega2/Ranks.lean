module

public import BAOmega2.Supply

@[expose] public section

/-! # Bounds for previous outputs and replies -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Ranks
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Lift
variable {Z I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {U : Measure κ Z} {D : Supply κ I K} {C : Series D} {L : Labels D G}
variable {i j γ : I} {k l : K} {x y d : Idx κ} {R : Rule K κ}
variable [WellFoundedLT I] {M : Copy C U} {H : Continuous M}

/-- Only columns below the present comparison length γ are needed. -/
structure Book (M : Copy C U) (L : Labels D G) (γ : I) where
  start : I → Mark D G Z
  code : I → Idx κ
  low : Idx κ
  positive : ∀ i, i < γ → low < code i
  few : ∀ b, #{i | i < γ ∧ code i ≤ b} < κ
  table : ∀ i, i < γ → ∀ T : Request D G Z, Lift.Table M L i T
  serial : ∀ i (h : i < γ) T, (table i h T).entries ↪ Idx κ

omit [WellFoundedLT I] in
theorem numbering (reg : κ.IsRegular) (size : #(Iio γ) ≤ κ) :
    ∃ (code : I → Idx κ) (low : Idx κ), (∀ i < γ, low < code i) ∧
      ∀ b, #{i | i < γ ∧ code i ≤ b} < κ := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (size.trans_eq (mk_ord_toType _).symm)
  have ne : Nonempty (Idx κ) := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le reg.aleph0_le).ne')
  let low := Classical.arbitrary (Idx κ)
  choose n hn using fun a : Iio γ => exists_strict_bound reg
    (I := PUnit.{u+1}) (by simpa using (one_lt_aleph0.trans_le reg.aleph0_le))
    (fun _ => max low (e a))
  let code (i : I) := if h : i < γ then n ⟨i,h⟩ else low
  refine ⟨code,low,fun i l => ?_,fun b => ?_⟩
  · rw [show code i = n ⟨i,l⟩ from dite_eq_left l]
    exact (max_lt_iff.mp (hn ⟨i,l⟩ ⟨⟩)).1
  let f (i : {i | i < γ ∧ code i ≤ b}) : Iio b := by
    let a : Iio γ := ⟨i.val,i.property.1⟩
    have l := (max_lt_iff.mp (hn a ⟨⟩)).2
    have eq : code i.val = n a := dite_eq_left i.property.1
    exact ⟨e a,l.trans_le (eq.ge.trans i.property.2)⟩
  refine (mk_le_of_injective (f := f) ?_).trans_lt (mk_predecessors_lt _ b)
  exact fun _ _ h => Subtype.ext (congrArg (Subtype.val : Iio γ → I) (e.injective
    (congrArg (Subtype.val : Iio b → Idx κ) h)))

theorem book (M : Copy C U) (reg : κ.IsRegular) (gt : ℵ_ 1 < κ) (size : #(Iio γ) ≤ κ)
    (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (cc : ChainCondition (succ κ) (Cond L)) (test : ∀ i < γ, C.Test L i)
    (start : I → Mark D G Z) : ∃ P : Book M L γ, P.start = start := by
  obtain ⟨code,low,pos,few⟩ := numbering reg size
  let F i h := answers M gt cl cc (test i h)
  have ser (i) (h : i < γ) (T) : Nonempty ((F i h T).entries ↪ Idx κ) := by
    have z : #((F i h T).entries) ≤ κ :=
      lt_succ_iff.mp (cc _ Subtype.val (fun a b ne => (F _ h _).anti a.property b.property
        (fun eq => ne (Subtype.ext eq))))
    exact (Cardinal.le_def _ _).mp (z.trans_eq (mk_ord_toType _).symm)
  exact ⟨⟨start,code,low,pos,few,F,fun i h T => Classical.choice (ser i h T)⟩,rfl⟩

variable {P : Book M L γ} {b : Idx κ} {A : Set (Mark D G Z)} {m n : Mark D G Z}

namespace Book
def columns (P : Book M L γ) (b : Idx κ) := {i | i < γ ∧ P.code i ≤ b}

def sets (P : Book M L γ) (b : Idx κ) := 𝒫 (P.columns b ×ˢ Iic b)

def issued (P : Book M L γ) (b : Idx κ) (i : I) (h : i < γ) (T : Request D G Z) :=
  (fun a : (P.table i h T).entries => ((P.table i h T).reply _ a.property).w) ''
    {a | P.serial i h T a ≤ b}

def replies (P : Book M L γ) (b : Idx κ) (A : Set (Mark D G Z)) :=
  ⋃ i : P.columns b, ⋃ m : A, ⋃ X : P.sets b, ⋃ B : (𝒫 (Iic b)),
    P.issued b i i.property.1 (m.val.query X B)

theorem sets_small (P : Book M L γ) (hi : κ.IsInaccessible) (b : Idx κ) :
    #(P.sets b) < κ :=
  small_sets hi (small_pairs hi (P.few b) (small_segment hi.isRegular b))

theorem issued_small (P : Book M L γ) (reg : κ.IsRegular) (b : Idx κ)
    (i : I) (h : i < γ) (T : Request D G Z) : #(P.issued b i h T) < κ :=
  mk_image_le.trans_lt ((mk_preimage_of_injective _ (Iic b)
    (P.serial i h T).injective).trans_lt (small_segment reg _))

theorem replies_small (P : Book M L γ) (hi : κ.IsInaccessible) (b : Idx κ)
    (s : #A < κ) : #(P.replies b A) < κ := by
  apply small_many hi.isRegular (P.few b)
  intro i
  apply small_many hi.isRegular s
  intro m
  apply small_many hi.isRegular (P.sets_small hi b)
  intro X
  apply small_many hi.isRegular (small_sets hi (small_segment hi.isRegular b))
  exact fun _ => P.issued_small hi.isRegular _ _ _ _

theorem in_replies (u : i < γ) (c : P.code i ≤ b) (h : m ∈ A)
    {X : Set (I × Idx κ)} {B : Set (Idx κ)}
    (x : X ⊆ P.columns b ×ˢ Iic b) (y : B ⊆ Iic b)
    (a : (P.table i u (m.query X B)).entries)
    (l : P.serial i u (m.query X B) a ≤ b) :
    ((P.table i u (m.query X B)).reply _ a.property).w ∈ P.replies b A := by
  exact mem_iUnion.mpr ⟨⟨i,u,c⟩,mem_iUnion.mpr ⟨⟨m,h⟩,
    mem_iUnion.mpr ⟨⟨X,x⟩,mem_iUnion.mpr ⟨⟨B,y⟩,a,l,rfl⟩⟩⟩⟩

def produce (P : Book M L γ) (A : Set (Mark D G Z)) (b : Idx κ) (w : Ray L Z) :=
  (fun i => mark C i (base w) w) '' P.columns b ∪
    (fun m => current m w) '' A ∪
    ⋃ i : P.columns b, ⋃ m : A, (later C m.val i w) '' (𝒫 (Iic b))

def step (P : Book M L γ) (H : Continuous M) (b : Idx κ) (A : Set (Mark D G Z)) :=
  P.start '' P.columns b ∪
    range (fun t : ℕ → A => combine H (fun j => (t j).val)) ∪
    ⋃ w : P.replies b A, P.produce A b w.val

/-- At b one uses only earlier records and the first b replies.
Each level has size strictly below κ. -/
def stage (P : Book M L γ) (H : Continuous M) : Idx κ → Set (Mark D G Z) :=
  wellFounded_lt.fix (C := fun _ => Set (Mark D G Z))
    (fun b f => P.step H b (⋃ t : Iio b, f t t.property))

def stock (P : Book M L γ) (H : Continuous M) (d : Idx κ) :=
  ⋃ t : Iio d, P.stage H t

theorem stage_eq (P : Book M L γ) (H : Continuous M) (b : Idx κ) :
    P.stage H b = P.step H b (P.stock H b) := by
  conv => lhs; unfold stage; rw [WellFounded.fix_eq]
  rfl

theorem step_small (P : Book M L γ) (H : Continuous M) (hi : κ.IsInaccessible)
    (b : Idx κ) (s : #A < κ) : #(P.step H b A) < κ := by
  refine small_union hi (small_union hi (mk_image_le.trans_lt (P.few b))
    (mk_range_le.trans_lt (small_lists hi s))) ?_
  apply small_many hi.isRegular (P.replies_small hi b s)
  intro w
  refine small_union hi (small_union hi (mk_image_le.trans_lt (P.few b))
    (mk_image_le.trans_lt s)) ?_
  apply small_many hi.isRegular (P.few b)
  intro i
  apply small_many hi.isRegular s
  exact fun _ => mk_image_le.trans_lt (small_sets hi (small_segment hi.isRegular b))

theorem stage_small (P : Book M L γ) (H : Continuous M) (hi : κ.IsInaccessible)
    (b : Idx κ) : #(P.stage H b) < κ := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rw [P.stage_eq]
    exact P.step_small H hi b (small_many hi.isRegular (mk_predecessors_lt _ b)
      (fun t => ih t t.property))

theorem stock_small (P : Book M L γ) (H : Continuous M) (hi : κ.IsInaccessible)
    (d : Idx κ) : #(P.stock H d) < κ :=
  small_many hi.isRegular (mk_predecessors_lt _ d) (fun t => P.stage_small H hi t.val)

theorem stock_mono (h : b ≤ d) : P.stock H b ⊆ P.stock H d := by
  apply iUnion_subset
  intro t
  exact subset_iUnion (fun s : Iio d => P.stage H s.val) ⟨t.val,t.property.trans_le h⟩

theorem step_mem (l : b < d) (h : m ∈ P.step H b (P.stock H b)) : m ∈ P.stock H d := by
  rw [← P.stage_eq] at h
  exact mem_iUnion.mpr ⟨⟨b,l⟩,h⟩

theorem start_mem (u : i < γ) (h : P.code i < d) : P.start i ∈ P.stock H d :=
  step_mem h (Or.inl (Or.inl (mem_image_of_mem _ (show i ∈ P.columns (P.code i) from
    ⟨u,le_rfl⟩))))

theorem closer (gap : Gap d) (h : m ∈ P.stock H d) :
    ∃ b < d, m ∈ P.stock H b := by
  obtain ⟨t,a⟩ := mem_iUnion.mp h
  obtain ⟨b,l,u⟩ := gap.2 _ t.property
  exact ⟨b,l,mem_iUnion.mpr ⟨⟨t.val,u⟩,a⟩⟩

theorem combine_mem (gap : Gap d) (t : ℕ → Mark D G Z) (h : ∀ j, t j ∈ P.stock H d) :
    combine H t ∈ P.stock H d := by
  choose b l a using fun j => closer gap (h j)
  obtain ⟨u,g,e⟩ := gap.room (countable_range b) (by rintro _ ⟨j,rfl⟩; exact l j)
  let s (j) : P.stock H u := ⟨t j,stock_mono (e _ (mem_range_self j)).le (a j)⟩
  exact step_mem g (Or.inl (Or.inr ⟨s,rfl⟩))

section
variable {w : Ray L Z} {Y : Set (Idx κ)}

def Known (P : Book M L γ) (H : Continuous M) (d : Idx κ) (w : Ray L Z) :=
  ∃ b < d, w ∈ P.replies b (P.stock H b)

theorem columns_mono (l : b ≤ d) : P.columns b ⊆ P.columns d :=
  fun _ h => ⟨h.1,h.2.trans l⟩

theorem sets_mono (l : b ≤ d) : P.sets b ⊆ P.sets d :=
  fun _ h _ e => ⟨columns_mono l (h e).1,le_trans (h e).2 l⟩

theorem replies_mono (l : b ≤ d) : P.replies b (P.stock H b) ⊆ P.replies d (P.stock H d) := by
  intro r hr
  obtain ⟨i,h⟩ := mem_iUnion.mp hr
  obtain ⟨m,h⟩ := mem_iUnion.mp h
  obtain ⟨X,h⟩ := mem_iUnion.mp h
  obtain ⟨B,a,u,rfl⟩ := mem_iUnion.mp h
  exact in_replies i.property.1 (i.property.2.trans l) (stock_mono l m.property)
    (sets_mono l X.property) ((show B.val ⊆ Iic b from B.property).trans (Iic_subset_Iic.mpr l))
    a (le_trans u l)

theorem Known.mono (a : P.Known H b w) (le : b ≤ d) : P.Known H d w := by
  obtain ⟨t,h,r⟩ := a
  exact ⟨t,h.trans_le le,r⟩

theorem Known.earlier (a : P.Known H d w) (u : i < γ) (b : P.code i < d) :
    mark C i (base w) w ∈ P.stock H d := by
  obtain ⟨t,h,r⟩ := a
  have l := max_lt h b
  exact step_mem l (Or.inr (mem_iUnion.mpr
    ⟨⟨w,replies_mono (le_max_left _ _) r⟩,Or.inl (Or.inl ⟨i,⟨u,le_max_right _ _⟩,rfl⟩)⟩))

theorem Known.current (a : P.Known H d w) (gap : Gap d) (h : m ∈ P.stock H d) :
    Lift.current m w ∈ P.stock H d := by
  obtain ⟨t,l,r⟩ := a
  obtain ⟨u,g,v⟩ := closer gap h
  exact step_mem (max_lt l g) (Or.inr (mem_iUnion.mpr
    ⟨⟨w,replies_mono (le_max_left _ _) r⟩,Or.inl
      (Or.inr ⟨m,stock_mono (le_max_right _ _) v,rfl⟩)⟩))

theorem Known.later (a : P.Known H d w) (gap : Gap d) (h : m ∈ P.stock H d)
    (u : i < γ) (e : P.code i < d) (sm : Y.Countable) (low : ∀ y ∈ Y, y < d) :
    Lift.later C m i w Y ∈ P.stock H d := by
  obtain ⟨t,l,r⟩ := a
  obtain ⟨v,g,s⟩ := closer gap h
  obtain ⟨b,hb,k⟩ := gap.room sm low
  let q := max (max t v) (max b (P.code i))
  have x : t ≤ q := (le_max_left _ v).trans (le_max_left _ _)
  have y : v ≤ q := (le_max_right t _).trans (le_max_left _ _)
  have z : b ≤ q := (le_max_left _ (P.code i)).trans (le_max_right _ _)
  have wq : P.code i ≤ q := (le_max_right b _).trans (le_max_right _ _)
  exact step_mem (max_lt (max_lt l g) (max_lt hb e)) (Or.inr (mem_iUnion.mpr
    ⟨⟨w,replies_mono x r⟩,Or.inr (mem_iUnion.mpr ⟨⟨i,u,wq⟩,mem_iUnion.mpr
      ⟨⟨m,stock_mono y s⟩,Y,(fun _ a => (k _ a).le.trans z),rfl⟩⟩)⟩))
end

section
variable (P) (i) (u : i < γ) (T : Request D G Z)

abbrev Entry := (P.table i u T).entries

def cost (a : P.Entry i u T) : Set (Idx κ) :=
  let w := ((P.table i u T).reply _ a.property).w
  insert (P.serial i u T a) (Ban U i T.here T.cells w ∪ P.code '' tracked U w)

theorem cost_countable (gt : ℵ_ 1 < κ) (a : P.Entry i u T) :
    (P.cost i u T a).Countable :=
  (((P.table i u T).reply _ a.property).narrow.union
    ((track_small gt _).image _)).insert _

def possible (k : K) := ⋃ a : {a : P.Entry i u T | Meet k a.val.val.base}, P.cost i u T a.val

theorem possible_iff {z : Idx κ} : z ∈ P.possible i u T k ↔
    ∃ a : P.Entry i u T, Meet k a.val.val.base ∧ z ∈ P.cost i u T a := by
  rw [possible,mem_iUnion]
  exact ⟨fun ⟨a,h⟩ => ⟨_,a.property,h⟩,fun ⟨a,m,h⟩ => ⟨⟨a,m⟩,h⟩⟩

theorem possible_mono (h : l ≤ k) : P.possible i u T l ⊆ P.possible i u T k := by
  intro z hz
  obtain ⟨a,⟨t,v,w⟩,g⟩ := (P.possible_iff i u T).mp hz
  exact (P.possible_iff i u T).mpr ⟨a,⟨t,v.trans h,w⟩,g⟩

theorem possible_part : P.possible i u T (C.part i k) ⊆ P.possible i u T k := by
  intro z hz
  obtain ⟨a,m,g⟩ := (P.possible_iff i u T).mp hz
  exact (P.possible_iff i u T).mpr ⟨a,restore_base C
    (Series.at_iff.mp ((P.table i u T).reply _ a.property).earlier).1 m,g⟩

theorem possible_keep (k) (z) (h : z ∈ P.possible i u T k) :
    ∃ l ≤ k, ∀ t ≤ l, z ∈ P.possible i u T t := by
  obtain ⟨a,⟨l,v,w⟩,g⟩ := (P.possible_iff i u T).mp h
  exact ⟨l,v,fun t ht => (P.possible_iff i u T).mpr ⟨a,⟨t,le_rfl,ht.trans w⟩,g⟩⟩

theorem possible_bound (hi : κ.IsInaccessible) (gt : ℵ_ 1 < κ)
    (test : C.Test L i) (k : K) :
    ∃ l ≤ k, ∃ d, ∀ y ∈ P.possible i u T l, y < d := by
  have size : #(P.Entry i u T) ≤ κ :=
    (mk_le_of_injective (P.serial i u T).injective).trans_eq (mk_ord_toType _)
  obtain ⟨l,v,h⟩ := test.few size Subtype.val
    (fun a => ((P.table i u T).reply _ a.property).earlier)
    (fun a b ne => (P.table i u T).anti a.property b.property (fun e => ne (Subtype.ext e))) k
  refine ⟨l,v,union_size_bound hi.isRegular ?_⟩
  apply small_many hi.isRegular h
  exact fun a => (P.cost_countable i u T gt a.val).le_aleph0.trans_lt hi.aleph0_lt
end

section
variable (P H) (i) (u : i < γ)

def queries (b : Idx κ) : Set (Request D G Z) :=
  (fun t : Mark D G Z × Set (I × Idx κ) × Set (Idx κ) => t.1.query t.2.1 t.2.2) ''
    (P.stock H b ×ˢ (P.sets b ×ˢ 𝒫 (Iic b)))

theorem queries_small (hi : κ.IsInaccessible) (b : Idx κ) :
    #(P.queries H b) < κ :=
  mk_image_le.trans_lt (small_pairs hi (P.stock_small H hi b)
    (small_pairs hi (P.sets_small hi b) (small_sets hi (small_segment hi.isRegular b))))

theorem queries_mono (l : b ≤ d) : P.queries H b ⊆ P.queries H d :=
  image_mono fun _ h => ⟨stock_mono l h.1,sets_mono l h.2.1,
    (show _ ⊆ Iic b from h.2.2).trans (Iic_subset_Iic.mpr l)⟩

def LimitsAnswers (k : K) (b d : Idx κ) :=
  ∀ T ∈ P.queries H b, ∀ y ∈ P.possible i u T k, y < d

theorem limits_mono {a c : Idx κ} (e : l ≤ k) (h : a ≤ b) (j : d ≤ c)
    (p : P.LimitsAnswers i H u k b d) : P.LimitsAnswers i H u l a c :=
  fun T ht y hy => (p T (P.queries_mono H h ht) y (P.possible_mono i u T e hy)).trans_le j

theorem limits_part (p : P.LimitsAnswers i H u k b d) :
    P.LimitsAnswers i H u (C.part i k) b d :=
  fun T ht y hy => p T ht y (P.possible_part i u T hy)

theorem limits_dense (hi : κ.IsInaccessible) (gt : ℵ_ 1 < κ)
    (safe : PosetPreservesRegular K κ) (test : C.Test L i) (k b) :
    ∃ l ≤ k, ∃ d, P.LimitsAnswers i H u l b d := by
  obtain ⟨l,e,d,h⟩ := uniform safe (P.queries_small H hi b)
    (fun T => P.possible i u T.val) (fun T _ _ => P.possible_mono i u T.val)
    (fun T => P.possible_keep i u T.val) (fun T => P.possible_bound i u T.val hi gt test) k
  exact ⟨l,e,d,fun T ht => h ⟨T,ht⟩⟩
end

section
variable (W : Growth C) (P) {u : i < γ} (F : ∀ j, j < i → Family C j)

def LimitsEarlier (k : K) (b d : Idx κ) :=
  ∀ j (h : j < i), P.code j ≤ b → ∀ y ∈ W.exceptions (F j h) b k, y < d

theorem earlier_mono {a c : Idx κ} (e : l ≤ k) (h : a ≤ b) (j : d ≤ c)
    (p : P.LimitsEarlier W F k b d) : P.LimitsEarlier W F l a c :=
  fun t u v y hy => (p t u (v.trans h) y (W.mono _ e h hy)).trans_le j

theorem earlier_part (p : P.LimitsEarlier W F k b d) :
    P.LimitsEarlier W F (C.part i k) b d :=
  fun t u v y hy => p t u v y (W.part _ u hy)

theorem earlier_dense (u : i < γ) (safe : PosetPreservesRegular K κ) (k b) :
    ∃ l ≤ k, ∃ d, P.LimitsEarlier W F l b d := by
  let s := {j | j < i ∧ P.code j ≤ b}
  have sub : s ⊆ P.columns b := fun _ h => ⟨h.1.trans u,h.2⟩
  obtain ⟨l,e,d,h⟩ := W.many safe ((mk_le_mk_of_subset sub).trans_lt (P.few b))
    (fun j => F j j.property.1) b k
  exact ⟨l,e,d,fun j a v => h ⟨j,a,v⟩⟩

/-- Hypotheses on the ground preparation and previously checked prefixes. -/
structure Setup (C : Series D) (L : Labels D G) (γ : I) : Prop where
  inaccessible : κ.IsInaccessible
  gt : ℵ_ 1 < κ
  safe : PosetPreservesRegular K κ
  closed : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K
  test : ∀ i < γ, C.Test L i

variable (H) (S : Setup C L γ) (u : i < γ)

def rule (S : Setup C L γ) : Rule K κ where
  good k b d := P.LimitsAnswers i H u k b d ∧ P.LimitsEarlier W F k b d
  mono e h j p := ⟨P.limits_mono i H u e h j p.1,P.earlier_mono W F e h j p.2⟩
  dense k b := by
    obtain ⟨l,h,d,a⟩ := P.limits_dense i H u S.inaccessible S.gt S.safe (S.test i u) k b
    obtain ⟨t,e,z,g⟩ := P.earlier_dense W F u S.safe l b
    exact ⟨t,e.trans h,max d z,P.limits_mono i H u e le_rfl (le_max_left _ _) a,
      P.earlier_mono W F le_rfl le_rfl (le_max_right _ _) g⟩

theorem rule_local : (P.rule H W F u S).Localized C i :=
  fun _ _ _ h => ⟨P.limits_part i H u h.1,P.earlier_part W F h.2⟩
end

section
variable (H P) (W : Growth C) (S : Setup C L γ)

theorem choice (i : I) (F : ∀ j, j < i → Family C j) :
    ∃ f : Family C i, ∀ u : i < γ, ∀ x k d, (f.value x).read k d →
      x < d ∧ (P.rule H W F u S).High k d := by
  by_cases e : i < γ
  · choose n hn using fun x => Rule.prior_name S.inaccessible.isRegular S.gt S.safe S.closed
      (P.rule_local H W F S e) x
    exact ⟨⟨n,fun x => (hn x).1⟩,fun _ x => (hn x).2⟩
  exact ⟨⟨fun x => .const K x,fun _ _ _ a => a⟩,fun h => (e h).elim⟩

def heights : ∀ i, Family C i :=
  wellFounded_lt.fix (C := fun i => Family C i)
    (fun i F => Classical.choose (P.choice H W S i F))

abbrev height (i : I) := (P.heights H W S i).value

def ClosedAt (i : I) (k : K) (d : Idx κ) := ∃ x, (P.height H W S i x).read k d

variable {H P W S}

theorem height_spec (u : i < γ) (a : (P.height H W S i x).read k d) :
    x < d ∧ (P.rule H W (fun j _ => P.heights H W S j) u S).High k d := by
  unfold height at a
  conv at a => enter [1,1]; unfold heights; rw [WellFounded.fix_eq]
  exact Classical.choose_spec (P.choice H W S i (fun j _ => P.heights H W S j)) u x k d a

theorem ClosedAt.high (c : P.ClosedAt H W S i k d) (u : i < γ) :
    (P.rule H W (fun j _ => P.heights H W S j) u S).High k d := by
  obtain ⟨x,a⟩ := c
  exact (height_spec u a).2

theorem ClosedAt.gap (c : P.ClosedAt H W S i k d) (u : i < γ) :
    Gap d := (c.high u).1

theorem ClosedAt.earlier (c : P.ClosedAt H W S i k d) (u : i < γ)
    (h : j < i) (e : P.code j < d) (v : D.permits k j y)
    (r : (P.height H W S j (W.addr y)).read k x)
    (a : W.addr y < d ∨ y ≤ x) : y < d := by
  have small : ∃ b < d, P.code j ≤ b ∧ (W.addr y ≤ b ∨ y ≤ x) := by
    rcases a with m|m
    · exact ⟨_,max_lt e m,le_max_left _ _,Or.inl (le_max_right _ _)⟩
    exact ⟨_,e,le_rfl,Or.inr m⟩
  obtain ⟨b,hb,z,t⟩ := small
  obtain ⟨l,le,q⟩ := (c.high u).2 b hb k le_rfl
  exact q.2 j h z y ⟨l,le_rfl,D.mono le v,x,(P.height H W S j _).mono le r,t⟩
end

variable {W : Growth C} {S : Setup C L γ} {X : Set (I × Idx κ)} {B : Set (Idx κ)}

theorem within (gap : Gap d) (a : m ∈ P.stock H d) (v : P.code i < d)
    (xs : X.Countable) (xl : ∀ e ∈ X, e.1 < γ ∧ P.code e.1 < d ∧ e.2 < d)
    (bs : B.Countable) (bl : ∀ y ∈ B, y < d) :
    ∃ b < d, P.code i ≤ b ∧ m ∈ P.stock H b ∧ X ⊆ P.columns b ×ˢ Iic b ∧ B ⊆ Iic b := by
  obtain ⟨u,h,p⟩ := closer gap a
  let f (e : I × Idx κ) := max (P.code e.1) e.2
  have sub : ∀ t ∈ insert u (insert (P.code i) (f '' X ∪ B)), t < d := by
    rintro t (rfl|rfl|⟨e,z,rfl⟩|z)
    · exact h
    · exact v
    · exact max_lt (xl _ z).2.1 (xl _ z).2.2
    · exact bl t z
  obtain ⟨b,e,g⟩ := gap.room ((((xs.image f).union bs).insert _).insert _) sub
  refine ⟨b,e,(g _ (Or.inr (Or.inl rfl))).le,stock_mono (g _ (Or.inl rfl)).le p,?_,?_⟩
  · intro t ht
    obtain ⟨l,r⟩ := max_le_iff.mp (g (f t) (Or.inr (Or.inr (Or.inl ⟨_,ht,rfl⟩)))).le
    exact ⟨⟨(xl _ ht).1,l⟩,r⟩
  exact fun y hy => (g y (Or.inr (Or.inr (Or.inr hy)))).le

theorem ClosedAt.answer (c : P.ClosedAt H W S i k d) (u : i < γ)
    (a : m ∈ P.stock H d) (v : P.code i < d)
    (xs : X.Countable) (xl : ∀ e ∈ X, e.1 < γ ∧ P.code e.1 < d ∧ e.2 < d)
    (bs : B.Countable) (bl : ∀ y ∈ B, y < d)
    (q : P.Entry i u (m.query X B)) (meet : Meet k q.val.val.base) :
    let w := ((P.table i u (m.query X B)).reply _ q.property).w
    P.Known H d w ∧ (∀ y ∈ Ban U i m.here B w, y < d) ∧
      ∀ j ∈ tracked U w, P.code j < d := by
  obtain ⟨b,hb,ib,mb,xb,bb⟩ := within (c.gap u) a v xs xl bs bl
  obtain ⟨l,e,r⟩ := meet
  obtain ⟨t,lt,h⟩ := (c.high u).2 b hb l e
  have low (y) (hy : y ∈ P.cost i u (m.query X B) q) : y < d :=
    h.1 (m.query X B) ⟨(m,X,B),⟨mb,xb,bb⟩,rfl⟩ y
      ((P.possible_iff i u _).mpr ⟨q,⟨t,le_rfl,lt.trans r⟩,hy⟩)
  have z := low _ (Or.inl rfl)
  have left := le_max_left b (P.serial i u (m.query X B) q)
  refine ⟨⟨_,max_lt hb z,in_replies u (ib.trans left) (stock_mono left mb)
    (sets_mono left xb) (bb.trans (Iic_subset_Iic.mpr left)) q (le_max_right _ _)⟩,?_,?_⟩
  · exact fun y hy => low _ (Or.inr (Or.inl hy))
  exact fun j hj => low _ (Or.inr (Or.inr ⟨j,hj,rfl⟩))

end Book

end BAOmega2.Ranks
