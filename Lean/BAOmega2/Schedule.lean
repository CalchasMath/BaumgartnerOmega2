module

public import BAOmega2.Build
public import BAOmega2.Product

@[expose] public section

/-! # A closed schedule for all requests -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Schedule
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Boolean Over
variable {κ μ : Cardinal.{u}} {C P X Y I : Type u} [Preorder C] [Preorder P]

section
open Relative

namespace Outer
variable {Q : Type u} [Preorder Q] {π : Projection Q (C × P)} {c d : C}

def outer (π : Projection Q (C × P)) : Projection Q C where
  toFun t := (π t).1
  mono _ _ h := (π.mono h).1
  lift t d l := by
    obtain ⟨s,h,k⟩ := π.lift t (d,(π t).2) ⟨l,le_rfl⟩
    exact ⟨s,h,k.1⟩

def cap (π : Projection Q (C × P)) (c : C) : RegularCompletion Q :=
  inducedHom (outer π) valB valB (valB c)

theorem mono (π : Projection Q (C × P)) (l : d ≤ c) : cap π d ≤ cap π c :=
  OrderHomClass.mono _ (valB.monotone' l)

theorem le_cap (t : Q) : valB t ≤ cap π c ↔ valB (π t).1 ≤ valB c :=
  le_inducedHom_iff (outer π) valB valB _ _

theorem width (inf : ℵ₀ ≤ κ) (chain : ChainCondition (succ κ) P)
    (cl : IsLtClosed (succ κ) C) {cl' : IsCountablyClosed (C × P)}
    (cc : (Base.project π cl').CC) (w : X → RegularCompletion Q)
    (dis : ∀ i j, i ≠ j → w i ⊓ w j = ⊥) (c : C) :
    ∃ d ≤ c, #(Agreement.support (cap π d) w) ≤ κ := by
  let V := Base.project π cl'
  let R (r : C) (p : P) (_ : PUnit.{u+1}) (S : Counted X) :=
    Agreement.support (V.val (r,p)) w ⊆ S.val
  have down : ∀ {a b p t S}, b ≤ a → R a p t S → R b p t S :=
    fun {a b p _ _} l h x e => h (ne_bot_of_le_ne_bot e
      (inf_le_inf_right _ (V.mono (show (b,p) ≤ (a,p) from ⟨l,le_rfl⟩))))
  have small : #PUnit.{u+1} < succ κ :=
    (mk_le_aleph0_iff.mpr inferInstance).trans_lt (inf.trans_lt (lt_succ _))
  obtain ⟨d,l,A,size,hit⟩ := exists_few_values (isRegular_succ inf) chain cl small R (fun {a b p t S} => @down a b p t S) c
  refine ⟨d,l,(mk_le_mk_of_subset ?_).trans
    (Agreement.union_small inf (lt_succ_iff.mp size) (fun S : A => S.val.val)
      (fun S => S.val.property.le_aleph0.trans inf))⟩
  intro x e
  obtain ⟨t,k⟩ := valB.exists_le e
  obtain ⟨a,b⟩ := le_inf_iff.mp k
  obtain ⟨g,hg,gd⟩ := valB.inf_ne_bot_iff.mp (valB.inf_ne_bot_of_le ((le_cap _).mp a))
  obtain ⟨⟨r,p⟩,hr,s⟩ := Base.small_iff.mp (cc w dis) (g,(π t).2)
  obtain ⟨S,hs,u,o,v,vu,vp⟩ := hit r (hr.1.trans gd) p PUnit.unit ⟨_,s⟩ (Subset.refl _)
  obtain ⟨y,yt,yv⟩ := π.lift t (r,v) ⟨hr.1.trans hg,vp.trans hr.2⟩
  apply mem_iUnion.mpr
  refine ⟨⟨S,hs⟩,o ?_⟩
  exact meet_pos (valB.ne_bot y) ((Base.below π cl' _ _).mpr
    (valB.monotone' (yv.trans ⟨hr.1.trans gd,vu⟩))) ((valB.monotone' yt).trans b)

theorem reduce (inf : ℵ₀ ≤ κ) (chain : ChainCondition (succ κ) P)
    (cl : IsLtClosed (succ κ) C) {cl' : IsCountablyClosed (C × P)}
    (cc : (Base.project π cl').CC) (f : X → RegularCompletion Q) (c : C) :
    ∃ d ≤ c, ∃ S : Set X, #S ≤ κ ∧
      cap π d ⊓ (⨆ i, f i) ≤ ⨆ i ∈ S, f i := by
  obtain ⟨v,l,e,h⟩ := exists_disjoint_refinement f
  obtain ⟨q,m,s⟩ := width inf chain cl cc v h c
  refine ⟨_,m,_,s,?_⟩
  rw [← e,inf_iSup_eq]
  refine iSup_le fun i => ?_
  by_cases a : cap π q ⊓ v i = ⊥
  · exact a.le.trans bot_le
  exact le_iSup₂_of_le i a (inf_le_right.trans (l i))

end Outer
end

section
open Relative Outer
open Combined hiding valB
variable {E : Type u} [LinearOrder I] {F : System (C × P) I E} {U : Set I}
variable {i j : I} {c d : C} {cl' : IsCountablyClosed (C × P)}

def key (t : Cond F U) : Raw P I E := (t.base.2,t.fin.toFinset)

def atom (F : System (C × P) I E) (U : Set I) (a : Raw P I E) :=
  event valB (fun t : Cond F U => key t = a)

def part (F : System (C × P) I E) (U : Set I) (c : C) :=
  cap (baseProj F U) c

theorem part_mono (F : System (C × P) I E) (U : Set I) (l : d ≤ c) :
    part F U d ≤ part F U c := Outer.mono _ l

theorem le_part (t : Cond F U) : valB t ≤ part F U c ↔ valB t.base.1 ≤ valB c :=
  le_cap _

theorem part_alive (t : Cond F U) (l : c ≤ t.base.1) :
    part F U c ⊓ valB t ≠ ⊥ := by
  let w := t.lower (show (c,t.base.2) ≤ t.base from ⟨l,le_rfl⟩)
  exact meet_pos (valB.ne_bot w) ((le_part w).mpr le_rfl)
    (valB.monotone' (show w ≤ t from ⟨⟨l,le_rfl⟩,Subset.rfl⟩))

theorem family_code (inf : ℵ₀ ≤ κ) (chain : ChainCondition (succ κ) P)
    (cl : IsLtClosed (succ κ) C) (cc : (over F U cl').CC) (size : #X ≤ κ)
    (f : X → RegularCompletion (Cond F U)) (c : C) :
    ∃ d ≤ c, ∃ n : X → Code P I E κ, ∀ x, On (part F U d) (f x) (value κ (atom F U) (n x)) := by
  let D (r : C) (x : X) := ∃ n, On (part F U r) (f x) (value κ (atom F U) n)
  have flat : ∀ {t q z : Cond F U}, key q = key t → z ≤ q → z.base.1 ≤ t.base.1 → z ≤ t := by
    intro t q z eq l h
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    refine ⟨⟨h,l.1.2.trans a.le⟩,Subset.trans ?_ l.2⟩
    rw [← q.fin.coe_toFinset,b,t.fin.coe_toFinset]
  obtain ⟨r,u,k⟩ := together_of_size cl (size.trans_lt (lt_succ _)) c D (fun l ⟨n,h⟩ => ⟨n,h.below (part_mono _ _ l)⟩)
    fun d x => Read.local_code (outer (baseProj F U)) key cl flat
      (fun f p => Outer.reduce inf chain cl cc f p) (f x) d
  choose n hn using k
  exact ⟨r,u,n,hn⟩

theorem embed_part (F : System (C × P) I E) (i : I) (c : C) :
    embed F i (part (freeze F i) (Iio i) c) = part F univ c := by
  apply completion_ext valB
  intro t
  rw [le_embed_iff,le_part,le_part]
  rfl

theorem embed_atom (F : System (C × P) I E) (i : I) (a : Raw P I E)
    (h : ∀ x ∈ a.2, x.1 < i) :
    embed F i (atom (freeze F i) (Iio i) a) = atom F univ a := by
  unfold atom event
  rw [map_iSup]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨t,e⟩
    rw [embed_val]
    exact le_iSup_of_le ⟨_,show key (t.up (subset_univ _)) = a from e⟩ le_rfl
  apply iSup_le
  rintro ⟨t,rfl⟩
  have same : (t.past i).val = t.val := by
    refine subset_antisymm (fun _ w => w.1) (fun x hx => ⟨hx,h _ ?_⟩)
    exact t.fin.mem_toFinset.mpr hx
  have eq : key (t.past i) = key t := by
    refine Prod.ext rfl ?_
    change (t.past i).fin.toFinset = t.fin.toFinset
    ext x
    simp [same]
  refine le_iSup_of_le ⟨t.past i,eq⟩ ?_
  rw [embed_val,show (t.past i).up (subset_univ _) = t from Cond.ext rfl same]

theorem early (F : System (C × P) I E) (inf : ℵ₀ ≤ κ)
    (large : κ < cof I) (n : Code P I E κ) :
    ∃ j, ∀ i, j ≤ i →
      embed F i (value κ (atom (freeze F i) (Iio i)) n) = value κ (atom F univ) n := by
  cases n with
  | none =>
    obtain ⟨j,_⟩ := below_cof (A := (∅ : Set I)) (by simpa using aleph0_pos.trans (inf.trans_lt large))
    exact ⟨j,fun i _ => map_bot _⟩
  | some a =>
    have step (v) := below_cof ((((a v).2.finite_toSet).image Prod.fst).countable.le_aleph0.trans_lt
      (inf.trans_lt large))
    choose t ht using step
    obtain ⟨j,hj⟩ := above_range ((mk_ord_toType _).trans_lt large) t
    refine ⟨j,fun i l => ?_⟩
    simp only [value,map_iSup]
    exact iSup_congr fun v => embed_atom F i (a v) (fun x hx =>
      ((ht v _ (mem_image_of_mem _ hx)).trans (hj v)).trans_le l)

theorem early_family (F : System (C × P) I E) (inf : ℵ₀ ≤ κ)
    (large : κ < cof I) (size : #X ≤ κ) (n : X → Code P I E κ) :
    ∃ j, ∀ i, j ≤ i → ∀ x,
      embed F i (value κ (atom (freeze F i) (Iio i)) (n x)) = value κ (atom F univ) (n x) := by
  choose t ht using fun x => early F inf large (n x)
  obtain ⟨j,hj⟩ := above_range (size.trans_lt large) t
  exact ⟨j,fun i h x => ht x i ((hj x).le.trans h)⟩
end

open Relative
open Combined hiding valB
open Iteration (Edge Place Length Slot pack unpack edge_size slot_size place_size product_le plus_one finite_size)

abbrev Plan (P I : Type u) (κ : Cardinal.{u}) :=
  LtPartialFunction (succ κ) (fun _ : I => Task P I κ)

omit [Preorder P] in
theorem plan_closed (inf : ℵ₀ ≤ κ) : IsLtClosed (succ κ) (Plan P I κ) :=
  LtPartialFunction.isLtClosed (isRegular_succ inf)

omit [Preorder P] in
theorem plan_nonempty (P I : Type u) (κ : Cardinal.{u}) : Nonempty (Plan P I κ) :=
  ⟨⟨fun _ => none,by simp⟩⟩

section
variable [LinearOrder I] {i : I} {n m : Task P I κ} {c d : Plan P I κ}

omit [Preorder P] in
theorem fresh (inf : ℵ₀ ≤ κ) (large : κ < cof I) (coins : Place κ ↪ I)
    (n : Task P I κ) (j : I) (c : Plan P I κ) :
    ∃ i, j ≤ i ∧ i ∉ range coins ∧ ∃ d ≤ c, d.lookup i = some n := by
  obtain ⟨a,ha⟩ := below_cof ((lt_succ_iff.mp c.mk_dom_lt).trans_lt large)
  obtain ⟨b,hb⟩ := above_range ((place_size inf).trans_lt large) coins
  let i := max (max a b) j
  have no : i ∉ c.dom := fun h => ((le_max_left a b).trans (le_max_left _ j)).not_gt (ha _ h)
  refine ⟨i,le_max_right _ _,?_,LtPartialFunction.exists_le_lookup_eq_some
    (inf.trans (le_succ _)) no n⟩
  rintro ⟨v,h⟩
  exact ((le_max_right a b).trans (le_max_left _ j)).not_gt (h.ge.trans_lt (hb v))

abbrev Joint (P I : Type u) (κ : Cardinal.{u}) := Plan P I κ × P

variable {F : System (Joint P I κ) I (Edge κ)} {U : Set I}

theorem exclusive (F : System (Joint P I κ) I (Edge κ)) (U : Set I)
    (h : c.lookup i = some n) (k : d.lookup i = some m) (ne : n ≠ m) :
    part F U c ⊓ part F U d = ⊥ := by
  have z : valB c ⊓ valB d = ⊥ := by
    by_contra a
    obtain ⟨r,l,u⟩ := valB.inf_ne_bot_iff.mp a
    exact ne (Option.some.inj ((LtPartialFunction.le_def.mp l h).symm.trans
      (LtPartialFunction.le_def.mp u k)))
  unfold part Outer.cap
  rw [← map_inf,z,map_bot]

def ask (F : System (Joint P I κ) I (Edge κ)) (i : I) (v : Slot κ) :
    RegularCompletion (Cond F (Iio i)) :=
  ⨆ n : Task P I κ, ⨆ d : {d : Plan P I κ // d.lookup i = some n},
    part F (Iio i) d.val ⊓ value κ (atom F (Iio i)) (n v)

theorem ask_on (F : System (Joint P I κ) I (Edge κ)) (h : c.lookup i = some n)
    (v : Slot κ) :
    On (part F (Iio i) c) (ask F i v) (value κ (atom F (Iio i)) (n v)) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    unfold ask
    rw [inf_iSup_eq]
    refine iSup_le fun m => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun d => ?_
    by_cases e : n = m
    · subst m
      exact inf_le_right.trans inf_le_right
    exact (inf_le_inf_left _ inf_le_left).trans ((exclusive F _ h d.property e).le.trans bot_le)
  exact le_inf inf_le_left (le_iSup_of_le n (le_iSup_of_le ⟨c,h⟩ le_rfl))
end

open Internal
variable {B : Type u} [CompleteBooleanAlgebra B] {p b : B} {R S R' S' : Rows B κ}

def Same (b : B) (R S : Rows B κ) := ∀ x n, On b (R x n) (S x n)

namespace Same
theorem symm (e : Same b R S) : Same b S R := fun x n => (e x n).symm

theorem order (e : Same b R S) (x y : Idx κ) :
    On b (Internal.lex R x y) (Internal.lex S x y) := by
  refine On.sup fun n => (e x n).compl.meet ((e y n).meet (On.inf fun m => ?_))
  split
  · exact (e x m).logic (e y m)
  · exact On.self _ _

theorem full (e : Same b R S) (l : b ≤ p) (h : Full p R) : Full b S := by
  constructor
  · intro x y ne
    exact (((e.order x y).join (e.order y x)).iff le_rfl).mp (l.trans (h.diff x y ne))
  · intro x
    exact ((On.sup fun y => e.order y x).iff le_rfl).mp (l.trans (h.left x))
  · intro x
    exact ((On.sup fun y => e.order x y).iff le_rfl).mp (l.trans (h.right x))
  intro x y t
  apply ((On.sup fun z => On.sup fun _ : t ≤ z =>
    (e.order x z).meet (e.order z y)).iff inf_le_left).mp
  exact (le_inf (inf_le_left.trans l) (e.order x y).symm.le).trans (h.large x y t)

def matching (e : Same b R R') (f : Same b S S') (l : b ≤ p) (m : Match p R S) :
    Match b R' S' where
  F := m.F
  domain x := l.trans (m.domain x)
  range y := l.trans (m.range y)
  single x y z h := m.single x y z (ne_bot_of_le_ne_bot h (inf_le_inf_right _ l))
  injective x y z h := m.injective x y z (ne_bot_of_le_ne_bot h (inf_le_inf_right _ l))
  aligned x y a d := (((e.order x y).logic (f.order a d)).iff inf_le_left).mp
    ((inf_le_inf_right _ l).trans (m.aligned x y a d))

end Same

end BAOmega2.Schedule
