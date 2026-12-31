module

public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

/-!
# Sparse selection and the principle (∗∗) of Moore and Todorčević

The proofs in Section 2 work with ordinary functions on ω₂. The proofs for names in a Boolean
algebra are in `BAOmega2.Free`. Only Mathlib is imported here.

* `A X`: the principle A(κ), for a set X of size κ.
* `sparse`: if κ = ω₂ and A(κ) is true, then for κ many locally countable graphs G and κ many
  countable lists L some injection g has only countably many x with g(x) ∈ L(x), and only countably
  many x such that g(x) is joined to g(y) for some y ≠ x.
* `prediction`: the consequence of `sparse` which is used in the proof of the ccc.
* `starstar`: moreover A(ω₂) implies the principle (∗∗) of Moore and Todorčević, Baumgartner's
  isomorphism problem for ℵ₂-dense suborders of ℝ, Arch. Math. Logic 56 (2017). There (∗∗) is
  introduced as a strengthening of (∗), the restriction of A(ω₂) to total one-to-one functions, and
  it is shown that (∗∗), 2^ℵ₀ ≤ ℵ₂ and 2^ℵ₂ = ℵ₃ together allow one to force BA at ω₁ and at ω₂ by a
  c.c.c. forcing.
-/

set_option autoImplicit false
open Cardinal Set Function

namespace Manuscript
universe u

/-- A(κ) for a set X of size κ: for every family of κ partial functions from X to X there is an
injection which agrees with each of them at countably many places only. -/
def A (X : Type u) : Prop := ∀ f : X → X → Option X, ∃ g : X → X, Injective g ∧
  ∀ ξ, {x | f ξ x = some (g x)}.Countable

/-! ## Avoiding lists -/

section
variable {X : Type u}

theorem enumerate {Y : Type*} {S : Set Y} (h : S.Countable) :
    ∃ e : ℕ → Option Y, ∀ y ∈ S, ∃ n, e n = some y := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp h
  refine ⟨fun n ↦ if c : ∃ y : S, f y = n then some c.choose.1 else none, fun y hy ↦ ?_⟩
  have c : ∃ z : S, f z = f ⟨y, hy⟩ := ⟨_, rfl⟩
  exact ⟨f ⟨y, hy⟩, (dite_eq_left c).trans
    (congrArg (fun z : S ↦ some z.1) (hf c.choose_spec))⟩

/-- The list form of A(κ): some injection avoids at most κ many countable lists, each of them up to
countably many places. -/
theorem A.lists (a : A X) (inf : ℵ₀ ≤ #X) {J : Type u} (small : #J ≤ #X) (L : J → X → Set X)
    (count : ∀ j x, (L j x).Countable) :
    ∃ g : X → X, Injective g ∧ ∀ j, {x | g x ∈ L j x}.Countable := by
  classical
  choose e he using fun j x ↦ enumerate (count j x)
  have le : #(J × ULift.{u} ℕ) ≤ #X := by
    rw [mk_prod, lift_id, lift_id, mk_uLift, mk_nat, lift_aleph0]
    exact (mul_le_mul' small inf).trans (mul_eq_self inf).le
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp le
  obtain ⟨g, inj, hg⟩ := a fun ξ x ↦
    if c : ∃ p, i p = ξ then e c.choose.1 x c.choose.2.down else none
  refine ⟨g, inj, fun j ↦ (countable_iUnion fun n : ℕ ↦ hg (i (j, ⟨n⟩))).mono fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := he j x (g x) hx
  have c : ∃ p, i p = i (j, ⟨n⟩) := ⟨_, rfl⟩
  have eq : c.choose = (j, ⟨n⟩) := i.injective c.choose_spec
  refine mem_iUnion.mpr ⟨n, (dite_eq_left c).trans ?_⟩
  rw [eq]
  exact hn

end

/-! ## Least strict upper bounds, and codes for countable sets -/

/-- The set ω₂ and the set ω₁, as well-ordered types. -/
abbrev Two : Type u := (ℵ_ 2 : Cardinal.{u}).ord.ToType
abbrev One : Type u := (ℵ_ 1 : Cardinal.{u}).ord.ToType

section
variable {Y : Type u} [LinearOrder Y] [WellFoundedLT Y] [Nonempty Y]

/-- The least strict upper bound of s. -/
noncomputable def lub (s : Set Y) : Y :=
  Classical.epsilon fun b ↦ (∀ y ∈ s, y < b) ∧ ∀ c, (∀ y ∈ s, y < c) → b ≤ c

theorem lub_spec {s : Set Y} (h : ∃ b, ∀ y ∈ s, y < b) :
    (∀ y ∈ s, y < lub s) ∧ ∀ c, (∀ y ∈ s, y < c) → lub s ≤ c := by
  refine Classical.epsilon_spec
    (p := fun b ↦ (∀ y ∈ s, y < b) ∧ ∀ c, (∀ y ∈ s, y < c) → b ≤ c) ?_
  obtain ⟨b, hb, least⟩ := WellFounded.has_min (wellFounded_lt (α := Y)) {b | ∀ y ∈ s, y < b} h
  exact ⟨b, hb, fun c hc ↦ not_lt.mp (least c hc)⟩

/-- The subsets of a bounded countable set have only countably many least strict upper bounds. -/
theorem few_lubs {T : Set Y} (count : T.Countable) (h : ∃ b, ∀ y ∈ T, y < b) :
    {b | ∃ U ⊆ T, lub U = b}.Countable := by
  refine ((count.image fun t ↦ lub (T ∩ Iio t)).insert (lub T)).mono ?_
  rintro _ ⟨U, sub, rfl⟩
  have bd : ∀ {V}, V ⊆ T → ∃ b, ∀ y ∈ V, y < b := fun s ↦ h.imp fun b k y hy ↦ k y (s hy)
  have hU := lub_spec (bd sub)
  by_cases c : ∃ t ∈ T, lub U ≤ t
  · obtain ⟨t, ⟨tT, le⟩, least⟩ :=
      WellFounded.has_min (wellFounded_lt (α := Y)) {t | t ∈ T ∧ lub U ≤ t} c
    have eq : T ∩ Iio t = T ∩ Iio (lub U) := by
      ext s
      refine ⟨fun ⟨sT, l⟩ ↦ ⟨sT, ?_⟩, fun ⟨sT, l⟩ ↦ ⟨sT, l.trans_le le⟩⟩
      by_contra n
      exact least s ⟨sT, not_lt.mp n⟩ l
    refine .inr ⟨t, tT, ?_⟩
    change lub (T ∩ Iio t) = lub U
    rw [eq]
    have k := lub_spec (bd (V := T ∩ Iio (lub U)) inter_subset_left)
    exact le_antisymm (k.2 _ fun y hy ↦ hy.2) (hU.2 _ fun y hy ↦ k.1 y ⟨sub hy, hU.1 y hy⟩)
  · push Not at c
    have k := lub_spec h
    exact .inl (le_antisymm (hU.2 _ fun y hy ↦ k.1 y (sub hy)) (k.2 _ c))

end

section
theorem one_regular : (ℵ_ 1 : Cardinal.{u}).IsRegular := isRegular_aleph_one

theorem two_regular : (ℵ_ 2 : Cardinal.{u}).IsRegular := by
  simpa only [one_add_one_eq_two] using isRegular_aleph_add_one (1 : Ordinal.{u})

instance : Nonempty One.{u} := mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact one_regular.ne_zero)
instance : Nonempty Two.{u} := mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact two_regular.ne_zero)

theorem bounded {c : Cardinal.{u}} (reg : c.IsRegular) {s : Set c.ord.ToType} (h : #s < c) :
    ∃ b, ∀ y ∈ s, y < b := by
  refine not_isCofinal_iff.mp fun cof ↦ (Order.cof_le cof).not_gt ?_
  rw [Ordinal.cof_toType, reg.cof_ord]
  exact h

theorem countable_lt {Y : Type u} {s : Set Y} : s.Countable ↔ #s < ℵ_ 1 :=
  le_aleph0_iff_set_countable.symm.trans lt_aleph_one_iff.symm

theorem small_two {s : Set Two.{u}} (h : #s ≤ ℵ_ 1) : ∃ b, ∀ y ∈ s, y < b :=
  bounded two_regular (h.trans_lt (aleph_lt_aleph.mpr (by simp)))

theorem initial_lt (c : Cardinal.{u}) (i : c.ord.ToType) : #(Iio i) < c :=
  (mk_Iio_lt i (by simp)).trans_eq (mk_ord_toType c)

theorem initial_countable (i : One.{u}) : (Iio i).Countable := countable_lt.mpr (initial_lt _ i)

/-- For every b < ω₂ there is an injection r_b of b into ω₁. -/
theorem ranks : ∃ r : Two.{u} → Two.{u} → One.{u}, ∀ b, InjOn (r b) (Iio b) := by
  have h : ∀ b : Two.{u}, ∃ f : Two.{u} → One.{u}, InjOn f (Iio b) := by
    intro b
    have le : #(Iio b) ≤ #One.{u} := by
      rw [mk_ord_toType]
      have eq : (ℵ_ 2 : Cardinal.{u}) = Order.succ (ℵ_ 1) := by rw [succ_aleph, one_add_one_eq_two]
      exact Order.lt_succ_iff.mp ((initial_lt _ b).trans_eq eq)
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp le
    exact exists_injOn_iff_injective.mpr ⟨f, f.injective⟩
  choose r hr using h
  exact ⟨r, hr⟩

variable (r : Two.{u} → Two.{u} → One.{u})

/-- C_b(i) = {t < b : r_b(t) ≤ r_b(i)} for i < b, and C_b(i) = ∅ otherwise. -/
def C (b i : Two.{u}) : Set Two.{u} := {t | i < b ∧ t < b ∧ r b t ≤ r b i}

/-- The code of T is the pair (b,ν), where b is the least strict upper bound of T, and ν is that of
r_b[T]. The box of (b,ν) is {t < b : r_b(t) < ν}. -/
noncomputable def code (T : Set Two.{u}) : Two.{u} × One.{u} := (lub T, lub (r (lub T) '' T))
def box (ξ : Two.{u} × One.{u}) : Set Two.{u} := {t | t < ξ.1 ∧ r ξ.1 t < ξ.2}

variable {r} (hr : ∀ b, InjOn (r b) (Iio b))
include hr

theorem box_countable (ξ : Two.{u} × One.{u}) : (box r ξ).Countable :=
  countable_of_injective_of_countable_image ((hr ξ.1).mono fun _ h ↦ h.1)
    ((initial_countable ξ.2).mono (by rintro _ ⟨t, h, rfl⟩; exact h.2))

theorem C_countable (b i : Two.{u}) : (C r b i).Countable := by
  obtain ⟨ν, hν⟩ := bounded one_regular (s := {r b i}) (by
    rw [mk_singleton]
    exact one_lt_aleph0.trans aleph0_lt_aleph_one)
  exact (box_countable hr (b, ν)).mono fun t (h : i < b ∧ t < b ∧ r b t ≤ r b i) ↦
    show t < b ∧ r b t < ν from ⟨h.2.1, h.2.2.trans_lt (hν _ rfl)⟩

omit hr in
theorem code_box {T : Set Two.{u}} (count : T.Countable) : T ⊆ box r (code r T) := fun t ht ↦
  ⟨(lub_spec (small_two (countable_lt.mp count).le)).1 t ht,
    (lub_spec (bounded one_regular (countable_lt.mp (count.image _)))).1 _ ⟨t, ht, rfl⟩⟩

omit hr in
/-- The subsets of a countable set have only countably many codes. -/
theorem few_codes {T : Set Two.{u}} (count : T.Countable) : {ξ | ∃ U ⊆ T, code r U = ξ}.Countable := by
  have one := few_lubs count (small_two (countable_lt.mp count).le)
  have two : ∀ b, {ν | ∃ V ⊆ r b '' T, lub V = ν}.Countable := fun b ↦
    few_lubs (count.image _) (bounded one_regular (countable_lt.mp (count.image _)))
  refine (one.biUnion (t := fun b _ ↦ Prod.mk b '' {ν | ∃ V ⊆ r b '' T, lub V = ν})
    fun b _ ↦ (two b).image _).mono ?_
  rintro _ ⟨U, sub, rfl⟩
  exact mem_iUnion₂.mpr ⟨lub U, ⟨U, sub, rfl⟩, _, ⟨_, image_mono sub, rfl⟩, rfl⟩

/-! ## One row -/

/-- The points ⟨x,i,ξ⟩. -/
abbrev Point : Type u := Two.{u} × Two.{u} × Two.{u} × One.{u}

omit hr in
theorem two_inf : ℵ₀ ≤ #Two.{u} := by rw [mk_ord_toType]; exact two_regular.aleph0_le

variable (a : A Two.{u})
include a

/-- (One row) For at most κ lists L there are countable sets T(i) ∋ i such that for each L only
countably many i have ⟨x,i,c(T(i))⟩ ∈ L(t) for some t ∈ T(i). -/
theorem row {J : Type u} (small : #J ≤ #Two.{u}) (x : Two.{u}) (L : J → Two.{u} → Set Point.{u})
    (count : ∀ j t, (L j t).Countable) :
    ∃ T : Two.{u} → Set Two.{u}, (∀ i, (T i).Countable ∧ i ∈ T i) ∧
      ∀ j, {i | ∃ t ∈ T i, (x, i, code r (T i)) ∈ L j t}.Countable := by
  have step : ∀ q : Two.{u} → Two.{u}, ∃ q' : Two.{u} → Two.{u}, ∀ j,
      {i | q' i ∈ ⋃ p ∈ L j (q i), {t | p.1 = x ∧ p.2.1 = i ∧ t ∈ box r p.2.2}}.Countable := by
    intro q
    obtain ⟨g, _, hg⟩ := a.lists two_inf small
      (fun j i ↦ ⋃ p ∈ L j (q i), {t | p.1 = x ∧ p.2.1 = i ∧ t ∈ box r p.2.2})
      fun j i ↦ (count j (q i)).biUnion fun p _ ↦ (box_countable hr p.2.2).mono fun t h ↦ h.2.2
    exact ⟨g, hg⟩
  choose next hnext using step
  let q (n : ℕ) : Two.{u} → Two.{u} := next^[n] id
  have qs : ∀ n, q (n + 1) = next (q n) := fun n ↦ iterate_succ_apply' next n id
  have T : ∀ i, (range fun n ↦ q n i).Countable := fun i ↦ countable_range _
  refine ⟨fun i ↦ range fun n ↦ q n i, fun i ↦ ⟨T i, 0, rfl⟩, fun j ↦
    (countable_iUnion fun n ↦ hnext (q n) j).mono ?_⟩
  rintro i ⟨_, ⟨n, rfl⟩, h⟩
  refine mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨_, h, rfl, rfl, ?_⟩⟩
  exact qs n ▸ code_box (r := r) (T i) ⟨n + 1, rfl⟩

/-! ## All rows -/

/-- G is a symmetric relation in which every point has countably many neighbours. -/
structure Graph (Y : Type u) where
  adj : Y → Y → Prop
  symm : ∀ {p q}, adj p q → adj q p
  few : ∀ p, {q | adj p q}.Countable

omit hr a in
theorem triple_small {K : Type u} (small : #K ≤ #Two.{u}) : #(K × Two.{u} × Two.{u}) ≤ #Two.{u} := by
  simp only [mk_prod, lift_id]
  exact (mul_le_mul' small (mul_eq_self two_inf).le).trans (mul_eq_self two_inf).le

/-- There are rows T(x,i) such that between any two rows every graph has only countably many edges.
-/
theorem rows {K : Type u} (small : #K ≤ #Two.{u}) (G : K → Graph Point.{u}) :
    ∃ T : Two.{u} → Two.{u} → Set Two.{u}, ∀ k x y, x ≠ y →
      {p : Two.{u} × Two.{u} | (G k).adj (x, p.1, code r (T x p.1)) (y, p.2, code r (T y p.2))}.Countable := by
  classical
  -- The tests (k,b,y) at row x. For an earlier row y we list the neighbours of the points of this row
  -- with an index in C_b(t). For a later row we list the neighbours of all possible points.
  let L (x : Two.{u}) (old : ∀ y < x, Two.{u} → Set Two.{u}) (m : K × Two.{u} × Two.{u}) (t : Two.{u}) :
      Set Point.{u} :=
    if h : m.2.2 < x then ⋃ j ∈ C r m.2.1 t, {q | (G m.1).adj (m.2.2, j, code r (old m.2.2 h j)) q}
    else ⋃ j ∈ C r m.2.1 t, ⋃ ξ ∈ {ξ | ∃ U ⊆ C r m.2.1 t, code r U = ξ}, {q | (G m.1).adj (m.2.2, j, ξ) q}
  have count : ∀ x old m t, (L x old m t).Countable := by
    intro x old m t
    have c := C_countable hr m.2.1 t
    by_cases h : m.2.2 < x
    · simp only [L, dite_eq_left h]
      exact c.biUnion fun j _ ↦ (G m.1).few _
    · simp only [L, dite_eq_right h]
      exact c.biUnion fun j _ ↦ (few_codes c).biUnion fun ξ _ ↦ (G m.1).few _
  choose new hnew using fun x old ↦ row hr a (triple_small small) x (L x old) (count x old)
  let T : Two.{u} → Two.{u} → Set Two.{u} := (wellFounded_lt (α := Two.{u})).fix new
  have eq : ∀ x, T x = new x fun y _ ↦ T y := fun x ↦ WellFounded.fix_eq _ _ _
  have ct : ∀ x i, (T x i).Countable ∧ i ∈ T x i := fun x i ↦ by rw [eq x]; exact (hnew x _).1 i
  let E (k : K) (x y : Two.{u}) : Set (Two.{u} × Two.{u}) :=
    {p | (G k).adj (x, p.1, code r (T x p.1)) (y, p.2, code r (T y p.2))}
  have exc : ∀ x m, {i | ∃ t ∈ T x i, (x, i, code r (T x i)) ∈ L x (fun y _ ↦ T y) m t}.Countable := by
    intro x m
    have := (hnew x fun y _ ↦ T y).2 m
    rwa [← eq x] at this
  have main : ∀ k x y, x < y → (E k x y).Countable := by
    intro k x y lt
    by_contra un
    -- Choose ℵ₁ edges, and a bound b for all indices which occur in them.
    obtain ⟨F, sub, card⟩ := le_mk_iff_exists_subset.mp
      (not_lt.mp fun l ↦ un (countable_lt.mpr l) : (ℵ_ 1 : Cardinal.{u}) ≤ #(E k x y))
    let B : Set Two.{u} := ⋃ p : F, insert p.1.1 (T y p.1.2)
    have hB : #B ≤ ℵ_ 1 := by
      refine (mk_iUnion_le _).trans ((mul_le_mul' card.le (ciSup_le' fun p ↦ ?_)).trans
        (mul_eq_self one_regular.aleph0_le).le)
      exact (countable_lt.mp ((ct y p.1.2).1.insert _)).le
    obtain ⟨b, hb⟩ := small_two hB
    -- Every edge in F has an exceptional index at row y or at row x.
    let Y := {j | ∃ t ∈ T y j, (y, j, code r (T y j)) ∈ L y (fun z _ ↦ T z) (k, b, x) t}
    let Z := {i | ∃ t ∈ T x i, (x, i, code r (T x i)) ∈ L x (fun z _ ↦ T z) (k, b, y) t}
    have cover : F ⊆ (⋃ j ∈ Y, {p | p ∈ E k x y ∧ p.2 = j}) ∪ ⋃ i ∈ Z, {p | p ∈ E k x y ∧ p.1 = i} := by
      rintro ⟨i, j⟩ hp
      have e : (G k).adj (x, i, code r (T x i)) (y, j, code r (T y j)) := sub hp
      have ib : i < b := hb i (mem_iUnion.mpr ⟨⟨_, hp⟩, .inl rfl⟩)
      have tb : ∀ t ∈ T y j, t < b := fun t ht ↦ hb t (mem_iUnion.mpr ⟨⟨_, hp⟩, .inr ht⟩)
      by_cases c : ∃ t ∈ T y j, i ∈ C r b t
      · obtain ⟨t, ht, m⟩ := c
        refine .inl (mem_iUnion₂.mpr ⟨j, ⟨t, ht, ?_⟩, sub hp, rfl⟩)
        have h : ((k, b, x) : K × Two.{u} × Two.{u}).2.2 < y := lt
        simp only [L, dite_eq_left h]
        exact mem_iUnion₂.mpr ⟨i, m, e⟩
      · push Not at c
        have all : T y j ⊆ C r b i := fun t ht ↦
          ⟨ib, tb t ht, (not_le.mp fun le ↦ c t ht ⟨tb t ht, ib, le⟩).le⟩
        refine .inr (mem_iUnion₂.mpr ⟨i, ⟨i, (ct x i).2, ?_⟩, sub hp, rfl⟩)
        have h : ¬((k, b, y) : K × Two.{u} × Two.{u}).2.2 < x := lt.not_gt
        simp only [L, dite_eq_right h]
        exact mem_iUnion₂.mpr ⟨j, all (ct y j).2, mem_iUnion₂.mpr ⟨_, ⟨_, all, rfl⟩, (G k).symm e⟩⟩
    -- Every index occurs in countably many edges.
    have right : ∀ j, {p | p ∈ E k x y ∧ p.2 = j}.Countable := fun j ↦ by
      refine countable_of_injective_of_countable_image
        (f := fun p ↦ ((x, p.1, code r (T x p.1)) : Point.{u})) ?_
        (((G k).few (y, j, code r (T y j))).mono ?_)
      · rintro ⟨i, _⟩ ⟨_, rfl⟩ ⟨i', _⟩ ⟨_, rfl⟩ h
        exact Prod.ext (congrArg (fun p : Point.{u} ↦ p.2.1) h) rfl
      · rintro _ ⟨⟨i, _⟩, ⟨h, rfl⟩, rfl⟩
        exact (G k).symm h
    have left : ∀ i, {p | p ∈ E k x y ∧ p.1 = i}.Countable := fun i ↦ by
      refine countable_of_injective_of_countable_image
        (f := fun p ↦ ((y, p.2, code r (T y p.2)) : Point.{u})) ?_
        (((G k).few (x, i, code r (T x i))).mono ?_)
      · rintro ⟨_, j⟩ ⟨_, rfl⟩ ⟨_, j'⟩ ⟨_, rfl⟩ h
        exact Prod.ext rfl (congrArg (fun p : Point.{u} ↦ p.2.1) h)
      · rintro _ ⟨⟨_, j⟩, ⟨h, rfl⟩, rfl⟩
        exact h
    have cF : F.Countable := (((exc y _).biUnion fun j _ ↦ right j).union
      ((exc x _).biUnion fun i _ ↦ left i)).mono cover
    exact (countable_lt.mp cF).ne card
  refine ⟨T, fun k x y ne ↦ ?_⟩
  rcases lt_or_gt_of_ne ne with l | l
  · exact main k x y l
  · refine ((main k y x l).image Prod.swap).mono ?_
    rintro ⟨i, j⟩ h
    exact ⟨(j, i), (G k).symm h, rfl⟩

/-! ## The selection -/

/-- (Sparse selection) If κ = ω₂ and A(κ) is true, then for at most κ locally countable graphs G and at
most κ lists L there is an injection g such that for each G and each L only countably many x have
g(x) ∈ L(x), and only countably many x have an edge from g(x) to g(y) for some y ≠ x. -/
theorem sparse_points {K J : Type u} (hK : #K ≤ #Two.{u}) (hJ : #J ≤ #Two.{u})
    (G : K → Graph Point.{u}) (L : J → Two.{u} → Set Point.{u}) (count : ∀ j x, (L j x).Countable) :
    ∃ g : Two.{u} → Point.{u}, Injective g ∧ (∀ j, {x | g x ∈ L j x}.Countable) ∧
      ∀ k, {x | ∃ y, y ≠ x ∧ (G k).adj (g x) (g y)}.Countable := by
  classical
  obtain ⟨T, hT⟩ := rows hr a hK G
  obtain ⟨e⟩ : Nonempty (Two.{u} × Two.{u} ≃ Two.{u}) :=
    Cardinal.eq.mp ((mul_def _ _).symm.trans (mul_eq_self two_inf))
  let E (k : K) (x y : Two.{u}) : Set (Two.{u} × Two.{u}) :=
    {p | x ≠ y ∧ (G k).adj (x, p.1, code r (T x p.1)) (y, p.2, code r (T y p.2))}
  have hE : ∀ k x y, (E k x y).Countable := by
    intro k x y
    by_cases ne : x = y
    · exact countable_empty.mono fun p h ↦ h.1 ne
    · exact (hT k x y ne).mono fun p h ↦ h.2
  have pair_small : #(K × Two.{u}) ≤ #Two.{u} := by
    simp only [mk_prod, lift_id]
    exact (mul_le_mul' hK le_rfl).trans (mul_eq_self two_inf).le
  -- Choose the first coordinates α(x).
  obtain ⟨α, _, hα⟩ := a.lists two_inf pair_small
    (fun m x ↦ (fun p ↦ (e.symm p.1).1) '' E m.1 x m.2) fun m x ↦ (hE m.1 x m.2).image _
  let X (k : K) (y : Two.{u}) : Set Two.{u} := {x | α x ∈ (fun p ↦ (e.symm p.1).1) '' E k x y}
  -- Choose the second coordinates d(y).
  let point (y v : Two.{u}) : Point.{u} := (y, e (α y, v), code r (T y (e (α y, v))))
  have sum_small : #(K ⊕ J) ≤ #Two.{u} := by
    simp only [mk_sum, lift_id]
    exact (add_le_add hK hJ).trans (add_eq_self two_inf).le
  obtain ⟨d, _, hd⟩ := a.lists two_inf sum_small
    (Sum.elim (fun k y ↦ ⋃ x ∈ X k y, (fun p ↦ (e.symm p.2).2) '' E k x y)
      fun j y ↦ {v | point y v ∈ L j y}) (by
    rintro (k | j) y
    · exact (hα (k, y)).biUnion fun x _ ↦ (hE k x y).image _
    · refine (count j y).preimage fun v v' h ↦ ?_
      have h' : e (α y, v) = e (α y, v') := congrArg (fun p : Point.{u} ↦ p.2.1) h
      exact congrArg Prod.snd (e.injective h'))
  refine ⟨fun y ↦ point y (d y), fun x y h ↦ congrArg (fun p : Point.{u} ↦ p.1) h, fun j ↦ hd (.inr j),
    fun k ↦ (hd (.inl k)).mono ?_⟩
  rintro y ⟨x, ne, h⟩
  have m : (e (α x, d x), e (α y, d y)) ∈ E k x y := ⟨ne, (G k).symm h⟩
  refine mem_iUnion₂.mpr ⟨x, ⟨_, m, ?_⟩, _, m, ?_⟩
  · exact congrArg Prod.fst (e.symm_apply_apply _)
  · exact congrArg Prod.snd (e.symm_apply_apply _)

end

/-- (Sparse selection) The lemma of the manuscript, for graphs and lists on ω₂. -/
theorem sparse (a : A Two.{u}) {K J : Type u} (hK : #K ≤ #Two.{u}) (hJ : #J ≤ #Two.{u})
    (G : K → Graph Two.{u}) (L : J → Two.{u} → Set Two.{u}) (count : ∀ j x, (L j x).Countable) :
    ∃ g : Two.{u} → Two.{u}, Injective g ∧ (∀ j, {x | g x ∈ L j x}.Countable) ∧
      ∀ k, {x | ∃ y, y ≠ x ∧ (G k).adj (g x) (g y)}.Countable := by
  obtain ⟨r, hr⟩ := ranks.{u}
  have size : #Point.{u} = #Two.{u} := by
    have le : #One.{u} ≤ #Two.{u} := by
      rw [mk_ord_toType, mk_ord_toType]
      exact aleph_le_aleph.mpr (by simp)
    simp only [mk_prod, lift_id]
    rw [mul_eq_left two_inf le (mk_ne_zero _), mul_eq_self two_inf, mul_eq_self two_inf]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  let G' (k : K) : Graph Point.{u} :=
    ⟨fun p q ↦ (G k).adj (e p) (e q), (G k).symm, fun p ↦ ((G k).few (e p)).preimage e.injective⟩
  obtain ⟨g, inj, one, two⟩ := sparse_points hr a hK hJ G' (fun j x ↦ e ⁻¹' L j x)
    fun j x ↦ (count j x).preimage e.injective
  exact ⟨fun x ↦ e (g x), e.injective.comp inj, one, two⟩

/-! ## Finite prediction -/

theorem exists_max {Y Z : Type u} [LinearOrder Z] (S : Set Y) (f : Y → Z) (fin : S.Finite)
    (ne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
  obtain ⟨x, hx, h⟩ := fin.exists_maximalFor f S ne
  exact ⟨x, hx, fun y hy ↦ (le_total (f y) (f x)).elim id fun l ↦ h hy l⟩

/-- (Finite prediction) The proposition of the manuscript. For at most κ monotone maps O from countable
sets to countable sets there is an injection g such that the following is true for every O and every
b < κ, with a countable set E of exceptions: if S is a nonempty finite set outside E, and S ∪ g[S] ⊆ b,
then g(x) ∉ O(S ∪ g[S∖{x}]) for some x ∈ S. -/
theorem prediction (a : A Two.{u}) {J : Type u} (hJ : #J ≤ #Two.{u})
    (O : J → Set Two.{u} → Set Two.{u}) (count : ∀ j s, s.Countable → (O j s).Countable)
    (mono : ∀ j s t, t.Countable → s ⊆ t → O j s ⊆ O j t) :
    ∃ g : Two.{u} → Two.{u}, Injective g ∧ ∀ j b, ∃ E : Set Two.{u}, E.Countable ∧
      ∀ S : Set Two.{u}, S.Finite → S.Nonempty → S ∪ g '' S ⊆ Iio b → Disjoint S E →
        ∃ x ∈ S, g x ∉ O j (S ∪ g '' (S \ {x})) := by
  obtain ⟨r, hr⟩ := ranks.{u}
  have size : #(J × Two.{u}) ≤ #Two.{u} := by
    simp only [mk_prod, lift_id]
    exact (mul_le_mul' hJ le_rfl).trans (mul_eq_self two_inf).le
  have cC := C_countable hr
  let G (m : J × Two.{u}) : Graph Two.{u} :=
    { adj := fun v w ↦ (w ∈ O m.1 (C r m.2 v) ∧ v ∈ C r m.2 w) ∨ (v ∈ O m.1 (C r m.2 w) ∧ w ∈ C r m.2 v)
      symm := Or.symm
      few := fun v ↦ ((count m.1 _ (cC m.2 v)).union (cC m.2 v)).mono fun w h ↦
        h.imp And.left And.right }
  obtain ⟨g, inj, one, two⟩ := sparse a size size G
    (fun m x ↦ C r m.2 x ∪ O m.1 (C r m.2 x)) fun m x ↦ (cC m.2 x).union (count m.1 _ (cC m.2 x))
  refine ⟨g, inj, fun j b ↦ ⟨_, (one (j, b)).union (two (j, b)), fun S fin ne sub dis ↦ ?_⟩⟩
  have out : ∀ x ∈ S, g x ∉ C r b x ∧ g x ∉ O j (C r b x) ∧
      ∀ y, y ≠ x → ¬(G (j, b)).adj (g x) (g y) := fun x hx ↦
    ⟨fun h ↦ disjoint_left.mp dis hx (.inl (.inl h)), fun h ↦ disjoint_left.mp dis hx (.inl (.inr h)),
      fun y ne h ↦ disjoint_left.mp dis hx (.inr ⟨y, ne, h⟩)⟩
  have lb : ∀ x ∈ S, x < b := fun x hx ↦ sub (.inl hx)
  have lg : ∀ x ∈ S, g x < b := fun x hx ↦ sub (.inr ⟨x, hx, rfl⟩)
  have up : ∀ x ∈ S, r b x < r b (g x) := fun x hx ↦
    not_le.mp fun le ↦ (out x hx).1 ⟨lb x hx, lg x hx, le⟩
  -- x maximizes the rank of g(x), and v has the largest rank in {x} ∪ g[S∖{x}].
  obtain ⟨x, hx, top⟩ := exists_max S (fun x ↦ r b (g x)) fin ne
  obtain ⟨v, hv, tall⟩ := exists_max (insert x (g '' (S \ {x}))) (r b)
    ((fin.sdiff.image g).insert x) ⟨x, mem_insert _ _⟩
  have vb : v < b := by
    rcases hv with rfl | ⟨y, hy, rfl⟩
    exacts [lb _ hx, lg y hy.1]
  have inside : S ∪ g '' (S \ {x}) ⊆ C r b v := by
    rintro y (hy | ⟨y, hy, rfl⟩)
    · refine ⟨vb, lb y hy, ?_⟩
      by_cases eq : y = x
      · exact eq ▸ tall x (mem_insert _ _)
      · exact (up y hy).le.trans (tall (g y) (.inr ⟨y, ⟨hy, eq⟩, rfl⟩))
    · exact ⟨vb, lg y hy.1, tall (g y) (.inr ⟨y, hy, rfl⟩)⟩
  refine ⟨x, hx, fun h ↦ ?_⟩
  have h' := mono j _ _ (cC b v) inside h
  rcases hv with rfl | ⟨y, hy, rfl⟩
  · exact (out v hx).2.1 h'
  · exact (out x hx).2.2 y hy.2 (.inr ⟨h', lg x hx, lg y hy.1, top y hy.1⟩)

/-! ## The principle (∗∗) -/

/-- (∗) of Moore and Todorčević: for every family of at most ℵ₂ one-to-one functions f from ω₂ to ω₂
some one-to-one function g from ω₂ to ω₂ agrees with each f at countably many places only. -/
def Star : Prop := ∀ F : Set (Two.{u} → Two.{u}), #F ≤ ℵ_ 2 → (∀ f ∈ F, Injective f) →
  ∃ g : Two.{u} → Two.{u}, Injective g ∧ ∀ f ∈ F, {α | f α = g α}.Countable

/-- (∗∗) of Moore and Todorčević: moreover, for each f there is a countable set D such that
f(g(α)) ≠ g(β) for all different α, β outside D. -/
def StarStar : Prop := ∀ F : Set (Two.{u} → Two.{u}), #F ≤ ℵ_ 2 → (∀ f ∈ F, Injective f) →
  ∃ g : Two.{u} → Two.{u}, Injective g ∧ ∀ f ∈ F, {α | f α = g α}.Countable ∧
    ∃ D : Set Two.{u}, D.Countable ∧ ∀ α ∉ D, ∀ β ∉ D, α ≠ β → f (g α) ≠ g β

theorem StarStar.star (h : StarStar.{u}) : Star.{u} := fun F small inj ↦
  let ⟨g, i, k⟩ := h F small inj
  ⟨g, i, fun f hf ↦ (k f hf).1⟩

/-- A(ω₂) implies (∗∗). For a one-to-one function f join v and f(v) by an edge, and let {f(x)} be the
list at x. -/
theorem starstar (a : A Two.{u}) : StarStar.{u} := by
  intro F small inj
  let G (f : F) : Graph Two.{u} :=
    { adj := fun p q ↦ f.1 p = q ∨ f.1 q = p
      symm := Or.symm
      few := fun p ↦ by
        refine ((countable_singleton (f.1 p)).union
          ((countable_singleton p).preimage (inj f.1 f.2))).mono ?_
        rintro q (h | h)
        exacts [.inl h.symm, .inr h] }
  have small' : #F ≤ #Two.{u} := small.trans_eq (mk_ord_toType _).symm
  obtain ⟨g, i, one, two⟩ := sparse a small' small' G (fun f x ↦ {f.1 x}) fun f x ↦ countable_singleton _
  refine ⟨g, i, fun f hf ↦ ⟨(one ⟨f, hf⟩).mono fun x hx ↦ hx.symm, _, two ⟨f, hf⟩, ?_⟩⟩
  exact fun α hα β _ ne h ↦ hα ⟨β, ne.symm, .inl h⟩

/-- Krueger's Definition 2.1 uses the same exceptional set for both clauses for each f. -/
def CommonException : Prop := ∀ F : Set (Two.{u} → Two.{u}), #F ≤ ℵ_ 2 → (∀ f ∈ F, Injective f) →
  ∃ g : Two.{u} → Two.{u}, Injective g ∧ ∀ f ∈ F, ∃ D : Set Two.{u}, D.Countable ∧
    (∀ α ∉ D, f α ≠ g α) ∧ (∀ α ∉ D, ∀ β ∉ D, α ≠ β → f (g α) ≠ g β)

/-- Combining the two countable exception sets leaves the quantifier over f unchanged. -/
theorem commonException_iff : CommonException.{u} ↔ StarStar.{u} := by
  constructor
  · intro h F small inj
    obtain ⟨g, i, hg⟩ := h F small inj
    refine ⟨g, i, fun f hf ↦ ?_⟩
    obtain ⟨D, c, one, two⟩ := hg f hf
    refine ⟨c.mono (fun x hx ↦ ?_), D, c, two⟩
    by_contra hD
    exact one x hD hx
  · intro h F small inj
    obtain ⟨g, i, hg⟩ := h F small inj
    refine ⟨g, i, fun f hf ↦ ?_⟩
    obtain ⟨c, D, d, two⟩ := hg f hf
    exact ⟨_, c.union d, fun _ hx eq ↦ hx (.inl eq),
      fun x hx y hy ↦ two x (fun hD ↦ hx (.inr hD)) y (fun hD ↦ hy (.inr hD))⟩

/-- The published single-exception-set version follows directly from sparse selection. -/
theorem commonException (a : A Two.{u}) : CommonException.{u} :=
  commonException_iff.mpr (starstar a)

end Manuscript
