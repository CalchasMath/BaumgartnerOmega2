module

public import BAOmega2.Echo

@[expose] public section

/-! # The normal fine measure and the forcing for countable agreement -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Measured
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network Row Ground Ground.Key Echo
variable {κ : Cardinal.{u}} {I : Type u} [LinearOrder I] {l : Band κ} {i j : I} {n k : Key κ I}
variable {Z X : Type u} {U : Measure κ Z} {d : Z → Idx κ} {V : Z → Set X}

/-- A pointwise limit of sets of size below the local cardinal has
size below κ. Normality on the ambient coordinates then gives equality
with the whole limit almost everywhere. -/
theorem fixed_set (D : IsNormalFineFor U (fun z => Iio (d z)))
    (N : IsNormalFineFor U V) (p : Z → Set X) (sub : ∀ z, p z ⊆ V z)
    (small : ∀ z, #(p z) < #(Iio (d z))) :
    ∃ A : Set X, #A < κ ∧ ∀ᶠ z in U, p z = A := by
  let A := {x | ∀ᶠ z in U, x ∈ p z}
  have size : #A < κ := by
    by_contra! large
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType κ).le.trans large)
    have a : ∀ᶠ z in U, ∀ i ∈ Iio (d z), (e i).val ∈ p z :=
      D.diag fun i => (e i).property
    obtain ⟨z,l⟩ := a.exists
    let f (i : Iio (d z)) : p z := ⟨_,l i i.property⟩
    have inj : Injective f := fun _ _ b => Subtype.ext
      (e.injective (Subtype.ext (congrArg (fun a : p z => a.val) b)))
    exact (small z).not_ge (mk_le_of_injective inj)
  have s (x : X) : ∀ᶠ z in U, x ∈ p z → x ∈ A := by
    by_cases h : x ∈ A
    · exact .of_forall fun _ _ => h
    exact (Ultrafilter.eventually_not.mpr h).mono fun _ n m => (n m).elim
  refine ⟨A,size,?_⟩
  filter_upwards [N.diag s,U.complete size (A := fun x : A => fun z => x.val ∈ p z)
    (fun x => x.property)] with z b c
  exact subset_antisymm (fun _ h => b _ (sub z h) h) (fun _ m => c ⟨_,m⟩)

def box (x : Idx κ) (A : Set I) : Set (Key κ I) :=
  room (Iic x) A ∪ Key.top '' A

theorem box_small (hi : κ.IsInaccessible) (x : Idx κ) {A : Set I} (a : #A < κ) :
    #(box x A) < κ := by
  have u := Ranks.small_segment hi.isRegular x
  have gt : ℵ_ 1 < κ := by simpa using hi.isSuccLimit.succ_lt hi.aleph0_lt
  exact Ranks.small_union hi (room_small (IsLowerSet.Iic _) gt u a
    (few_inside hi (Ranks.small_pairs hi a u))) (mk_image_le.trans_lt a)

theorem subset_event {A : Set X} (N : IsNormalFineFor U V) (a : #A < κ) :
    ∀ᶠ z in U, A ⊆ V z :=
  (U.complete a (fun x : A => N.fine x.val)).mono fun _ h _ m => h ⟨_,m⟩

theorem show_key (q : Strip κ I) (h : n ∈ q.seen) :
    ∃ x ∈ Iio q.band.lo, ∃ A ⊆ q.cols, #A ≤ #(Iic x) ∧ n ∈ box x A := by
  rcases h with a|⟨i,u,rfl⟩
  · cases n with
    | top _ => exact False.elim a
    | levy x r => exact ⟨x,a,∅,empty_subset _,by simp,Or.inl (mem_Iic.mpr (le_refl x))⟩
    | slot b w t =>
      exact ⟨b.hi,a.1,w.cols,a.2,w.bound.trans (mk_le_mk_of_subset
        ((Iio_subset_Iio b.right).trans Iio_subset_Iic_self)),Or.inl ⟨mem_Iic.mpr le_rfl,Subset.rfl⟩⟩
  have : Nonempty (Iio q.band.lo) := mk_ne_zero_iff.mp q.band.low.ne_zero
  obtain ⟨x,v⟩ := Classical.arbitrary (Iio q.band.lo)
  refine ⟨x,v,{i},singleton_subset_iff.mpr u,?_,Or.inr (mem_image_of_mem _ (mem_singleton i))⟩
  rw [mk_singleton,← mk_singleton x]
  exact mk_le_mk_of_subset (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))

section
variable {s : Z → Strip κ I} {hi : κ.IsInaccessible}

structure Scheme (U : Measure κ Z) (s : Z → Strip κ I) : Prop where
  level : IsNormalFineFor U (fun z => Iio (s z).band.lo)
  column : IsNormalFineFor U (fun z => (s z).cols)
  code : IsNormalFineFor U (fun z => range (s z).decode)

namespace Scheme
section
variable (a : Scheme U s)
include a

theorem back (m : n ∈ Key.back κ I) : ∀ᶠ z in U, n ∈ (s z).old := by
  cases n with
  | top i => exact False.elim m
  | levy x _ => exact a.level.fine x
  | slot l h _ =>
    exact (a.level.fine l.hi).and (subset_event a.column
      (h.bound.trans_lt (mk_predecessors_lt _ _)))

theorem normal (hi : κ.IsInaccessible) : IsNormalFineFor U (fun z => (s z).seen) := by
  constructor
  · intro n
    cases n with
    | top i => exact (a.column.fine i).mono fun _ h => Strip.front.mpr h
    | levy x r => exact (a.back (n := .levy x r) trivial).mono fun _ m => Or.inl m
    | slot l h t => exact (a.back (n := .slot l h t) trivial).mono fun _ m => Or.inl m
  intro R h
  let B (x : Idx κ) (A : Set I) (z : Z) := ∃ n ∈ box x A, R n z
  have e : ∀ᶠ z in U, ∃ x ∈ Iio (s z).band.lo,
      ∃ A ⊆ (s z).cols, #A ≤ #(Iic x) ∧ B x A z := by
    filter_upwards [h] with z b
    obtain ⟨n,m,l⟩ := b
    obtain ⟨x,t,A,g,u,p⟩ := show_key (s z) m
    exact ⟨x,t,A,g,u,n,p,l⟩
  obtain ⟨x,r⟩ := a.level.press _ e
  have lt := hi.isSuccLimit.succ_lt (Ranks.small_segment hi.isRegular x)
  obtain ⟨A,b⟩ := (a.column.sets lt).press (fun A z => B x A.val z)
    (r.mono fun _ ⟨t,g,u,v⟩ => ⟨⟨t,lt_succ_iff.mpr u⟩,g,v⟩)
  obtain ⟨n,g⟩ := U.select (box_small hi x (A.property.trans lt))
    (A := fun n z => R n.val z) (b.mono fun _ ⟨n,m,l⟩ => ⟨⟨_,m⟩,l⟩)
  exact ⟨_,g⟩
end

variable [WellFoundedLT I] (a : Scheme U s) (f : ∀ z, I → (s z).band.Label)

section
include a

theorem get (v : Z → Word (shape hi I)) (n : Key κ I) :
    ∃ b, ∀ᶠ z in U, ((s z).read (f z) (v z)).get n = b := by
  let w z := (s z).read (f z) (v z)
  by_cases u : n ∈ (layout hi I).back
  · exact U.const (option_small hi.aleph0_lt.le (Ground.few hi u)) fun z => (w z).get n
  obtain ⟨i,rfl⟩ := ((layout hi I).split n).resolve_left u
  by_cases g : ∀ᶠ z in U, (w z).get (.top i) = none
  · exact ⟨none,g⟩
  have e : ∀ᶠ z in U, ∃ x ∈ range (s z).decode, (w z).get (.top i) = some x := by
    filter_upwards [a.column.fine i,Ultrafilter.eventually_not.mpr g] with z m c
    have b : (w z).get (.top i) =
        ((v z).get ((s z).addr (f z) i)).map (s z).decode :=
      Strip.new_get _ _ m
    cases l : (v z).get ((s z).addr (f z) i) with
    | none => exact (c (b.trans (by rw [l]; rfl))).elim
    | some y => exact ⟨_,mem_range_self y,b.trans (by rw [l]; rfl)⟩
  obtain ⟨x,d⟩ := a.code.press _ e
  exact ⟨some x,d⟩

theorem constant (v : Z → Word (shape hi I)) :
    ∃ p, ∀ᶠ z in U, (s z).read (f z) (v z) = p := by
  let w z := (s z).read (f z) (v z)
  obtain ⟨A,b,u⟩ := fixed_set a.level (a.normal hi) (fun z => (w z).supp)
    (fun _ _ m => by_contra fun e => m (Strip.absent _ _ e)) (fun z => (s z).few (f z) (v z))
  choose g r using a.get f v
  have c := u.and (U.complete b (fun n : A => r n.val))
  obtain ⟨z,d,l⟩ := c.exists
  refine ⟨w z,?_⟩
  filter_upwards [c] with y e
  apply Word.ext
  funext n
  by_cases h : n ∈ A
  · exact (e.2 ⟨_,h⟩).trans (l ⟨_,h⟩).symm
  exact (not_not.mp fun m => h (e.1.subset m)).trans
    (not_not.mp fun m => h (d.subset m)).symm

theorem fits (p : Word (shape hi I)) : ∀ᶠ z in U, (s z).Fits p := by
  obtain ⟨x,h⟩ := exists_le_card_Iio (hi.isSuccLimit.succ_lt (WordSmall hi p))
  let seen (i : I) (z : Z) := ∀ b, p.get (.top i) = some b → b ∈ range (s z).decode
  have fixed (i : I) : ∀ᶠ z in U, seen i z := by
    cases e : p.get (.top i) with
    | none => exact .of_forall fun _ _ r => by rw [e] at r; contradiction
    | some b => exact (a.code.fine b).mono fun _ m _ eq =>
        (Option.some.inj (e.symm.trans eq)) ▸ m
  have u := U.complete ((layout hi I).thin p)
    (fun i : ((layout hi I).node ⁻¹' p.supp) => fixed i.val)
  filter_upwards [a.level.fine x,subset_event (a.normal hi) (WordSmall hi p),u] with z m t v
  refine ⟨t,(lt_succ _).trans_le (h.trans (mk_le_mk_of_subset
    (Iio_subset_Iio (le_of_lt m)))),fun i b e => ?_⟩
  exact v ⟨i,show p.get (.top i) ≠ none by simp [e]⟩ b e

theorem represented (p : Word (shape hi I)) :
    ∃ v : Z → Word (shape hi I), ∀ᶠ z in U, (s z).read (f z) (v z) = p := by
  have : Nonempty (Word (shape hi I)) := ⟨Word.zero _⟩
  exact Lift.select ((a.fits p).mono fun z e => Strip.write (f z) e)
end

def frame (hi : κ.IsInaccessible) (a : Scheme U s) (f : ∀ z, I → (s z).band.Label) :
    Reflect.Frame (shape hi I) U where
  keys z := (s z).keys (f z)
  closed z := fun _ m => (s z).closed (f z) m
  atKey z := (s z).image (f z)
  down z := (s z).read (f z)
  depends z := (s z).depends (f z)
  represented := a.represented f
  constant := a.constant f
  covers v := .of_forall fun z => (s z).covers (f z) (v z)
  here n := ((a.normal hi).fine n).mono fun z e => Strip.sent (f z) e
  before n k := (((a.normal hi).fine n).and ((a.normal hi).fine k)).mono
    fun z u => Strip.before (f z) u.1 u.2

theorem placed (hi : κ.IsInaccessible) :
    (frame hi a f).Positioned (layout hi I) where
  inside := .of_forall fun z => by rw [back_eq]; exact (s z).lower (f z)
  old n m := (a.back (n := n) (by rwa [back_eq] at m)).mono
    fun z u p => Strip.old_get (f z) p u
  seg i := .of_forall fun z p => Strip.cuts (fun n _ => (s z).seg_iff (f z) i n) p
  part i := .of_forall fun z p => Strip.cuts (fun _ m => Strip.part (f z) m i) p

theorem agrees (D : Prepare.Codes (layout hi I))
    (g : ∀ᶠ z in U, ∀ i, (s z).Good D (f z) i) : (frame hi a f).Agrees (Ground.order D) :=
  fun n => (g.and ((a.normal hi).fine n)).mono fun _ u => Strip.agrees u.1 u.2

end Scheme

theorem dependent {Y : Z → Type u} [∀ z, Nonempty (Y z)]
    {P : ∀ z, Y z → Prop} (h : ∀ᶠ z in U, ∃ y, P z y) :
    ∃ f : ∀ z, Y z, ∀ᶠ z in U, P z (f z) :=
  ⟨fun z => Classical.epsilon (P z),h.mono fun _ e => Classical.epsilon_spec e⟩

theorem mapped {Y : Z → Type u} {e : ∀ z, Y z → X}
    (N : IsNormalFineFor U (fun z => range (e z))) (p : ∀ z, Option (Y z)) :
    ∃ b, ∀ᶠ z in U, (p z).map (e z) = b := by
  by_cases g : ∀ᶠ z in U, (p z).map (e z) = none
  · exact ⟨none,g⟩
  have h : ∀ᶠ z in U, ∃ x ∈ range (e z), (p z).map (e z) = some x := by
    filter_upwards [Ultrafilter.eventually_not.mpr g] with z a
    cases m : p z with
    | none => exact (a (by rw [m]; rfl)).elim
    | some y => exact ⟨_,mem_range_self y,rfl⟩
  obtain ⟨x,u⟩ := N.press _ h
  exact ⟨_,u⟩

namespace Scheme
variable (a : Scheme U s)
include a

omit [LinearOrder I] in
theorem complete (hi : κ.IsInaccessible) : ∀ᶠ z in U, (s z).Complete := by
  by_contra! bad
  have ex : ∀ᶠ z in U, ∃ u : ℕ → Option (s z).band.Value,
      ¬∃ x : Option (s z).band.Value, ∀ v : Test κ,
        v.cell.Down (fun n => (u n).map (s z).decode) →
          v.cell.Greatest (fun n => (u n).map (s z).decode) (x.map (s z).decode) :=
    bad.mono fun _ e => not_forall.mp e
  obtain ⟨u,m⟩ := dependent ex
  choose p b using fun n => mapped a.code (fun z => u z n)
  obtain ⟨x,l⟩ := Joins.uniform hi.isRegular hi.aleph0_lt p
  have good : ∀ᶠ z in U, ∃ y : Option (s z).band.Value, y.map (s z).decode = x := by
    cases x with
    | none => exact .of_forall fun _ => ⟨none,rfl⟩
    | some y => exact (a.code.fine y).mono fun z ⟨d,e⟩ => ⟨some d,congrArg some e⟩
  obtain ⟨z,fail,⟨y,e⟩,h⟩ := (m.and (good.and (Lift.countable_all hi.aleph0_lt b))).exists
  apply fail
  exact ⟨y,by rw [e,show (fun n => (u z n).map (s z).decode) = p from funext h]; exact l⟩

end Scheme

open NoAronszajn

namespace Scheme
variable [WellFoundedLT I] (a : Scheme U s) {θ : Cardinal.{u}}
include a

theorem copy (D : Prepare.Codes (layout hi I)) :
    ∃ e : Encoding (Ground.order D) (layout hi I).toFiltration U, MasterRow.Place e := by
  obtain ⟨f,g⟩ := dependent ((a.complete hi).mono fun _ q => Strip.labels D q)
  exact ⟨_,Reflect.Frame.place (a.placed f hi) (WordSmall hi) (a.agrees f D g)⟩

end Scheme
end

section
open MasterRow

def narrow {Y : Type u} (W : Window U X) (e : #Y ≤ #X) : Window U Y := by
  let g := Classical.choice ((Cardinal.le_def _ _).mp e)
  exact ⟨fun z => g ⁻¹' W.seen z, W.normal.narrow g g.injective,
    fun z => (mk_preimage_of_injective _ _ g.injective).trans_lt (W.small z)⟩

theorem initial (W : Window U (Idx κ)) :
    ∃ d : Z → Idx κ, IsNormalFineFor U (fun z => Iio (d z)) := by
  have co (z) : (W.seen z)ᶜ.Nonempty := by
    by_contra h
    have sub : Set.univ ⊆ W.seen z := fun x _ => by_contra fun a => h ⟨_,a⟩
    exact (W.small z).not_ge ((mk_ord_toType _).ge.trans
      (mk_univ.ge.trans (mk_le_mk_of_subset sub)))
  let d z := wellFounded_lt.min _ (co z)
  have b (i) : ∀ᶠ z in U, Iio i ⊆ W.seen z :=
    subset_event W.normal (mk_predecessors_lt _ _)
  refine ⟨d,W.normal.congr ?_⟩
  filter_upwards [W.normal.diag b] with z e
  ext i
  constructor
  · intro m
    have out : d z ∉ W.seen z := wellFounded_lt.min_mem _ (co z)
    rcases lt_trichotomy i (d z) with a|a|a
    · exact a
    · exact (out (a ▸ m)).elim
    exact (out (e i m a)).elim
  exact fun m => by_contra fun a =>
    (not_lt_of_ge (show d z ≤ i from WellFoundedLT.min_le a)) m
end

theorem inaccessible (unc : ℵ₀ < κ) (D : IsNormalFineFor U (fun z => Iio (d z))) :
    κ.IsInaccessible := by
  refine ⟨unc,?_,fun {c} h => ?_⟩
  · rw [← Ordinal.cof_toType, Order.le_cof_iff]
    intro A co
    by_contra! sm
    obtain ⟨z,a⟩ := (subset_event D sm).exists
    obtain ⟨i,m,e⟩ := co (d z)
    exact (not_lt_of_ge e) (a m)
  by_contra! big
  have le : #(Idx κ) ≤ #(Set (Idx c)) := by
    rw [mk_set,mk_ord_toType,mk_ord_toType]
    exact big
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp le
  let B := {i | ∀ᶠ z in U, i ∈ g (d z)}
  have b (i : Idx c) : ∀ᶠ z in U, i ∈ g (d z) ↔ i ∈ B := by
    by_cases u : i ∈ B
    · exact (show ∀ᶠ z in U, i ∈ g (d z) from u).mono fun _ m => iff_of_true m u
    exact (Ultrafilter.eventually_not.mpr u).mono fun _ m => iff_of_false m u
  have all : ∀ᶠ z in U, g (d z) = B :=
    (U.complete ((mk_ord_toType _).trans_lt h) b).mono fun _ e => Set.ext e
  obtain ⟨z,r⟩ := all.exists
  obtain ⟨y,u,m⟩ := (all.and (D.fine (d z))).exists
  exact (show d z < d y from m).ne (g.injective (r.trans u.symm))

theorem band (hi : κ.IsInaccessible) (D : IsNormalFineFor U (fun z => Iio (d z)))
    {x : Idx κ} (h : (#(Iio x)).IsInaccessible) {μ : Cardinal.{u}} (b : μ < κ) :
    ∃ l : Band κ, l.lo = x ∧ μ ≤ #l.Value := by
  obtain ⟨y,p⟩ := exists_le_card_Iio (max_lt b
    (hi.isSuccLimit.succ_lt (mk_predecessors_lt κ x)))
  have u : μ ≤ #(Iio y) := (le_max_left _ _).trans p
  have lt : #(Iio x) < #(Iio y) := (lt_succ _).trans_le ((le_max_right _ _).trans p)
  have a : x ≤ y := le_of_not_gt (fun e =>
    lt.not_ge (mk_le_mk_of_subset (Iio_subset_Iio e.le)))
  obtain ⟨z,⟨f,g⟩,t⟩ := ((D.isInaccessible hi).and (D.fine y)).exists
  exact ⟨⟨x,y,d z,a,le_of_lt t,h,f,g y t⟩,rfl,u⟩

theorem decode {V E : Type u} {B : Set E} (e : B.Nonempty) (h : #B ≤ #V) :
    ∃ f : V → E, range f = B := by
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp h
  have : Nonempty B := e.to_subtype
  refine ⟨fun x => (invFun g x).val,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (invFun g x).property
  exact fun x m => ⟨g ⟨x,m⟩,congrArg Subtype.val (leftInverse_invFun g.injective ⟨x,m⟩)⟩

section
open MasterRow

omit [LinearOrder I] in
theorem scheme (hi : κ.IsInaccessible) (D : IsNormalFineFor U (fun z => Iio (d z)))
    (C : Window U I) (E : Window U (Entry κ)) :
    ∃ s : Z → Strip κ I, Scheme U s := by
  have empty : #(∅ : Set (Tag κ)) < κ := by simpa using aleph0_pos.trans hi.aleph0_lt
  let e : Entry κ := ⟨∅,∅,empty,by simpa using aleph0_pos.trans hi.aleph0_lt⟩
  have h : ∀ᶠ z in U, ∃ q : Strip κ I, q.band.lo = d z ∧ q.cols = C.seen z ∧
      range q.decode = E.seen z := by
    filter_upwards [D.isInaccessible hi,E.normal.fine e] with z a m
    obtain ⟨l,r,b⟩ := band hi D a.1 (max_lt (C.small z) (E.small z))
    obtain ⟨f,t⟩ := decode ⟨e,m⟩ ((le_max_right _ _).trans b)
    exact ⟨⟨l,C.seen z,(le_max_left _ _).trans b,f⟩,r,rfl,t⟩
  obtain ⟨_,q,_⟩ := h.exists
  have : Nonempty (Strip κ I) := ⟨q⟩
  obtain ⟨s,u⟩ := h.choice
  exact ⟨s,D.congr (u.mono fun _ g => congrArg Iio g.1.symm),
    C.normal.congr (u.mono fun _ g => g.2.1.symm),
    E.normal.congr (u.mono fun _ g => g.2.2.symm)⟩

section
variable [WellFoundedLT I] {hi : κ.IsInaccessible}

abbrev Ambient (κ : Cardinal.{u}) := Idx ((2 : Cardinal.{u}) ^ κ)

theorem data (D : Prepare.Codes (layout hi I)) (W : Window U (Ambient κ))
    (large : κ < cof I) (size : ∀ i : I, #(Iio i) ≤ κ) (total : #I ≤ 2 ^ κ) :
    (∃ s : Z → Strip κ I, Scheme U s) ∧
      Nonempty (Lists (Ground.order D) I U) := by
  let μ := (2 : Cardinal.{u}) ^ κ
  have c : #(Ambient κ) = μ := mk_ord_toType _
  have k : κ ≤ μ := (cantor _).le
  have b := hi.aleph0_lt.le.trans k
  have idx : #(Idx κ) ≤ μ := (mk_ord_toType _).le.trans k
  obtain ⟨d,N⟩ := initial (narrow W (idx.trans_eq c.symm))
  let C := narrow W (total.trans_eq c.symm)
  have g : #(Row.Guard κ) ≤ μ := by
    rw [Row.Guard,mk_sum,lift_id,lift_id,mk_ord_toType,mk_ord_toType]
    exact (Cardinal.add_eq_right b k).le
  have p : #(Force (Ground.order D)) ≤ μ :=
    (mk_le_of_injective (f := Force.val) (fun _ _ h => Force.ext h)).trans
      (Ground.words hi size large total)
  exact ⟨scheme hi N C (narrow W ((Ground.entries hi).trans_eq c.symm)),⟨C,
    narrow W ((Iteration.product_le b p idx).trans_eq c.symm),narrow W (g.trans_eq c.symm)⟩⟩
end

abbrev Columns (κ : Cardinal.{u}) := Idx (succ κ)

theorem parameters (hi : κ.IsInaccessible) :
    κ < cof (Columns κ) ∧ (∀ i : Columns κ, #(Iio i) ≤ κ) ∧ #(Columns κ) ≤ 2 ^ κ := by
  refine ⟨?_,fun i => lt_succ_iff.mp (mk_predecessors_lt _ i),?_⟩
  · unfold Columns Idx
    rw [Ordinal.cof_toType,(isRegular_succ hi.aleph0_lt.le).cof_ord]
    exact lt_succ _
  exact (mk_ord_toType _).le.trans (succ_le_of_lt (cantor κ))

abbrev Points (κ : Cardinal.{u}) := SmallSubset κ (Ambient κ)

def Normal (U : Measure κ (Points κ)) : Prop :=
  IsNormalFineFor U (fun z => z.val)

variable {M : Measure κ (Points κ)}

def window (h : Normal M) : Window M (Ambient κ) := ⟨_,h,fun z => z.property⟩

theorem high (unc : ℵ₀ < κ) (h : Normal M) : κ.IsInaccessible := by
  have b : #(Idx κ) ≤ #(Ambient κ) := by
    rw [mk_ord_toType,mk_ord_toType]
    exact (cantor κ).le
  obtain ⟨_,D⟩ := initial (narrow (window h) b)
  exact inaccessible unc D
end

variable {s : Z → Strip κ I} {hi : κ.IsInaccessible}
open Lift

structure Matching (κ : Cardinal.{u}) (P : Type u) [Preorder P] : Prop where
  small : #P ≤ (2 : Cardinal.{u}) ^ κ
  cc : ChainCondition (succ κ) P
  closed : IsLtClosed (ℵ_ (1 : Ordinal.{u})) P
  one : PreservesRegular (RegularCompletion P) (ℵ_ 1)
  collapse : Collapses P (ℵ_ 1) κ
  keep : PreservesRegular (RegularCompletion P) κ
  avoid : Agreement.Avoids (RegularCompletion P) κ

def CanForce (κ : Cardinal.{u}) :=
  ∃ (P : Type u) (_ : Preorder P), Nonempty P ∧ Matching κ P

section
variable [WellFoundedLT I]

theorem force_of_preparation {K : Type u} [Preorder K] [Nonempty K]
    {D : Supply κ I K} {C : Series D} {M : Copy C U} (F : Compare.Preparation C M)
    (collapse : Collapses K (ℵ_ 1) κ) (small : #K ≤ 2 ^ κ) (total : #I ≤ 2 ^ κ) :
    CanForce κ := by
  have h := F.inaccessible
  have inf := h.aleph0_lt.le
  have le := (cantor κ).le
  have pow : ((2 : Cardinal.{u}) ^ κ) ^ κ = 2 ^ κ := by rw [← power_mul,mul_eq_self inf]
  obtain ⟨L⟩ := labels D inf pow small total le
  obtain ⟨cl,cc,one,avoid⟩ := reduction L h.isRegular (Compare.uncountable h)
    (Compare.sequences h) F.large F.cc F.cl
  have keep := F.preserves L
  exact ⟨Cond L,inferInstance,⟨⟨unit D _ (Classical.arbitrary K)⟩⟩,
    Diagonal.size L inf pow small total le (mk_ord_toType _).le,cc,cl,one,
    collapse.pull (project L),keep,avoid keep⟩
end

theorem force_of_scheme [WellFoundedLT I] (a : Scheme U s)
    (D : Prepare.Codes (layout hi I)) (A : MasterRow.Lists (Ground.order D) I U)
    (large : κ < cof I) (size : ∀ i : I, #(Iio i) ≤ κ) (total : #I ≤ 2 ^ κ) :
    CanForce κ := by
  obtain ⟨e,b⟩ := a.copy D
  have h := Ground.evaluates D
  obtain ⟨m,g⟩ := MasterRow.master A b h hi (WordSmall hi)
  obtain ⟨cl,cc,safe⟩ := h.reading.properties (levels hi I) hi
  have bound := Ground.bounded hi large
  let C := h.series hi safe bound
  have raw : C.toCuts = (layout hi I).toFiltration.cuts (Ground.order D) := rfl
  let P : Compare.Preparation C (Encoding.copy g raw) :=
    ⟨hi,Compare.tall_of_fine a.level,large,size,cc,safe,cl,
      Encoding.continuous g raw hi.aleph0_lt,h.growth hi safe bound cc⟩
  have : Nonempty (Force (Ground.order D)) := ⟨⊤⟩
  exact force_of_preparation P (Ground.collapses D)
    ((mk_le_of_injective (f := Force.val) (fun _ _ h => Force.ext h)).trans
      (Ground.words hi size large total)) total

theorem force_of_measure (unc : ℵ₀ < κ) (M : Measure κ (Points κ))
    (normal : IsNormalFineFor M (fun z => z.val)) : CanForce κ := by
  have hi := high unc normal
  obtain ⟨large,size,total⟩ := parameters hi
  obtain ⟨D⟩ := Ground.codes hi size large total
  obtain ⟨⟨s,a⟩,⟨L⟩⟩ := data D (window normal) large size total
  exact force_of_scheme a D L large size total

end BAOmega2.Measured

namespace BAOmega2
open Set Cardinal Order TreeProperty TreeProperty.BV TreeProperty.Posets NoAronszajn TauCeti.Forcing
open Measured
variable {κ θ : Cardinal.{u}}

/-- The collapse and the two preserved cardinals identify ω₂. -/
theorem Measured.Matching.model {P : Type u} [Preorder P] [Nonempty P] (a : Matching κ P)
    (hi : κ.IsInaccessible) (height : θ.IsInaccessible) (lt : κ < θ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.NM (InSet A) := by
  have small := a.small.trans_lt (height.isStrongLimit.isStrongPrelimit lt)
  have : IsHeight θ (RegularCompletion P) := Internal.height_of_small height regularCompletionMap small
  have : Nontrivial (RegularCompletion P) :=
    ⟨⟨_,_,regularCompletionMap.ne_bot (Classical.arbitrary P)⟩⟩
  have eq : succ ℵ₀ = ℵ_ (1 : Ordinal.{u}) := by simp
  have e := Compare.uncountable hi
  refine Internal.nm_model (e.trans lt) lt
    (eq ▸ Internal.Gap.successor (a := ℵ₀) (eq.symm ▸ a.one))
    (Internal.Gap.of_regular e a.keep ?_) a.avoid
  exact fun _ o => a.collapse.ontoVal_eq_top regularCompletionMap (mk_toType_lt o)

/-- A single κ-complete normal fine measure on Pκ(2^κ) supplies the
preparation. The larger inaccessible is used for the model height. -/
theorem matching_model_of_measure (unc : ℵ₀ < κ) (M : Measure κ (Points κ))
    (normal : IsNormalFineFor M (fun z => z.val))
    (height : θ.IsInaccessible) (lt : κ < θ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.NM (InSet A) := by
  obtain ⟨P,_,_,a⟩ := force_of_measure unc M normal
  exact a.model (high unc normal) height lt

/-- The normal-fine-measure formulation of supercompactness. -/
def Supercompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∀ μ : Cardinal.{u}, κ ≤ μ →
    ∃ M : Measure κ (SmallSubset κ (Idx μ)), IsNormalFineFor M (fun z => z.val)

theorem matching_forcing_of_supercompact (sc : Supercompact κ) : CanForce κ := by
  obtain ⟨M,h⟩ := sc.2 _ (cantor κ).le
  exact force_of_measure sc.1 M h

theorem matching_model_of_supercompact (sc : Supercompact κ)
    (height : θ.IsInaccessible) (lt : κ < θ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      Internal.NM (InSet A) := by
  obtain ⟨M,h⟩ := sc.2 _ (cantor κ).le
  exact matching_model_of_measure sc.1 M h height lt

end BAOmega2
