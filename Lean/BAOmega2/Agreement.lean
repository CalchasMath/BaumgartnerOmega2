module

public import NoAronszajn.BooleanModels.NoNewSubsets
public import NoAronszajn.LargeCardinals.NormalMeasures
public import BAOmega2.Bounds

@[expose] public section

/-! # Countable agreement sets in a Boolean algebra -/

noncomputable section
open scoped Classical
universe u v w

namespace BAOmega2.Boolean
open Set Cardinal Function Order
variable {B : Type u} [CompleteBooleanAlgebra B] {X : Type u} {p q r : B}

theorem meet_pos (hp : p ≠ ⊥) (l : p ≤ q) (h : p ≤ r) : q ⊓ r ≠ ⊥ :=
  ne_bot_of_le_ne_bot hp (le_inf l h)

theorem choose_sup {I : Sort*} {f : I → B} (hp : p ≠ ⊥) (h : p ≤ ⨆ i, f i) :
    ∃ i, ∃ t ≤ p, t ≠ ⊥ ∧ t ≤ f i := by
  have d := meet_pos hp le_rfl h
  rw [inf_iSup_eq,ne_eq,iSup_eq_bot] at d
  obtain ⟨i,hi⟩ := not_forall.mp d
  exact ⟨i,_,inf_le_left,hi,inf_le_right⟩

theorem choose_or (hp : p ≠ ⊥) (h : p ≤ q ⊔ r) :
    ∃ t ≤ p, t ≠ ⊥ ∧ (t ≤ q ∨ t ≤ r) := by
  by_cases a : p ⊓ q = ⊥
  · have d := meet_pos hp le_rfl h
    rw [inf_sup_left,a,bot_sup_eq] at d
    exact ⟨_,inf_le_left,d,Or.inr inf_le_right⟩
  exact ⟨_,inf_le_left,a,Or.inl inf_le_right⟩

theorem by_refinement (h : ∀ t ≤ p, t ≠ ⊥ → ∃ u ≤ t, u ≠ ⊥ ∧ u ≤ q) : p ≤ q := by
  have a : p ⊓ qᶜ = ⊥ := by
    by_contra ne
    obtain ⟨u,le,hu,l⟩ := h _ inf_le_left ne
    exact meet_pos hu l (le.trans inf_le_right) inf_compl_eq_bot
  exact compl_compl q ▸ le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr a.le)

/-- Decide finitely many labels by strengthening. The unused slots
receive an arbitrary value. -/
theorem finite_refine {I : Type v} {J : Type w} [Nonempty J] {s : Set I} (hs : s.Finite)
    (P : I → J → B → Prop)
    (lower : ∀ i j a b, b ≤ a → P i j a → P i j b)
    (hp : p ≠ ⊥) (h : ∀ i ∈ s, ∀ q ≤ p, q ≠ ⊥ → ∃ t ≤ q, t ≠ ⊥ ∧ ∃ j, P i j t) :
    ∃ t ≤ p, t ≠ ⊥ ∧ ∃ f : I → J, ∀ i ∈ s, P i (f i) t := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨p,le_rfl,hp,fun _ => Classical.arbitrary J,by simp⟩
  | @insert i s hi _ ih =>
    obtain ⟨q,hq,pos,f,hf⟩ := ih (fun j hj => h j (mem_insert_of_mem i hj))
    obtain ⟨t,ht,ne,j,hj⟩ := h i (mem_insert _ _) _ hq pos
    refine ⟨t,ht.trans hq,ne,update f i j,?_⟩
    rintro a (rfl|ha)
    · simpa using hj
    rw [update_of_ne (show a ≠ i from fun eq => hi (eq ▸ ha))]
    exact lower _ _ _ _ ht (hf a ha)

/-- Cofinality in the index order, expressed by a Boolean value. -/
def often [LinearOrder X] (f : X → B) := ⨅ t, ⨆ y, ⨆ _ : t ≤ y, f y

end BAOmega2.Boolean

namespace BAOmega2.Agreement
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I X P B : Type u} [Preorder P] [CompleteBooleanAlgebra B] {τ κ : Cardinal.{u}} {p q : B}

/-- Every antichain has size at most τ. -/
def Width (B : Type u) [CompleteBooleanAlgebra B] (τ : Cardinal.{u}) :=
  ∀ (I : Type u) (f : I → B), (∀ i, f i ≠ ⊥) →
    (∀ i j, i ≠ j → f i ⊓ f j = ⊥) → #I ≤ τ

theorem width_of_cc (m : CompletionMap P B) (cc : ChainCondition (succ τ) P) : Width B τ := by
  intro J f pos sep
  choose a ha using fun i => m.exists_le (pos i)
  apply lt_succ_iff.mp
  apply cc J a
  rintro i j ne ⟨t,h,k⟩
  exact Boolean.meet_pos (m.ne_bot t) ((m.monotone' h).trans (ha i))
    ((m.monotone' k).trans (ha j)) (sep _ _ ne)

theorem Width.reduce (cc : Width B τ) (g : I → B) :
    ∃ s : Set I, #s ≤ τ ∧ (⨆ i, g i) ≤ ⨆ i ∈ s, g i := by
  obtain ⟨w,l,e,d⟩ := exists_disjoint_refinement g
  let s := {i | w i ≠ ⊥}
  refine ⟨s,cc s (fun i => w i) (fun i => i.property) (fun i j ne =>
    d _ _ (fun h => ne (Subtype.ext h))),?_⟩
  rw [← e]
  apply iSup_le
  intro i
  by_cases hi : w i = ⊥
  · exact hi.le.trans bot_le
  exact le_iSup₂_of_le i hi (l i)

theorem union_small (inf : ℵ₀ ≤ τ) (hi : #I ≤ τ) (s : I → Set X) (h : ∀ i, #(s i) ≤ τ) :
    #(⋃ i, s i) ≤ τ :=
  (mk_iUnion_le _).trans ((mul_le_mul' hi (ciSup_le' h)).trans_eq (mul_eq_self inf))

section
open Boolean

def support (p : B) (h : X → B) := {x | p ⊓ h x ≠ ⊥}

def Small (h : X → B) :=
  ∀ p, p ≠ ⊥ → ∃ q ≤ p, q ≠ ⊥ ∧ (support q h).Countable

def OnInitial (h : Idx κ → B) :=
  ∀ i p, p ≠ ⊥ → ∃ q ≤ p, q ≠ ⊥ ∧ (support q h ∩ Iio i).Countable

theorem support_mono {f g : X → B} (le : q ≤ p) (h : ∀ x, f x ≤ g x) :
    support q f ⊆ support p g :=
  fun _ hx => ne_bot_of_le_ne_bot hx (inf_le_inf le (h _))

theorem Small.mono {f g : X → B} (a : Small g) (h : ∀ x, f x ≤ g x) : Small f := by
  intro p pos
  obtain ⟨q,l,n,k⟩ := a p pos
  exact ⟨q,l,n,k.mono (support_mono le_rfl h)⟩

theorem Small.image {h : X → B} (a : Small h) {Y : Type u} (d : X → Y) :
    Small (fun y => ⨆ x, ⨆ _ : d x = y, h x) := by
  intro p pos
  obtain ⟨q,l,n,k⟩ := a p pos
  refine ⟨q,l,n,(k.image d).mono ?_⟩
  intro y hy
  have e : q ⊓ (⨆ x, ⨆ _ : d x = y, h x) ≠ ⊥ := hy
  simp only [inf_iSup_eq,ne_eq,iSup_eq_bot] at e
  push Not at e
  obtain ⟨x,hx,ne⟩ := e
  exact ⟨x,ne,hx⟩

theorem no_injection (hc : PreservesRegular B κ) (size : #I < κ)
    (g : Idx κ → I → B) (dis : IsSingleValued (flip g))
    (full : ∀ i, p ≤ ⨆ x, g i x) : p = ⊥ := by
  have val : p ≤ cofinalVal B I κ := by
    refine le_trans (le_iInf fun i => ?_) (le_rangeVal (R := (· ≤ ·)) dis)
    exact (full i).trans (iSup_mono fun x => le_iSup₂_of_le i le_rfl le_rfl)
  exact bot_unique (val.trans (cofinalityAtLeast_iff.mp hc I size).le)

variable {h : Idx κ → B}

/-- Select one more point above all earlier choices. -/
theorem another (pres : PreservesRegular B κ) (large : p ≤ often h)
    (size : #I < κ) (f : I → Idx κ → B) (one : IsSingleValued f) :
    ∃ w : Idx κ → B, (∀ x, w x ≤ h x) ∧ p ≤ ⨆ x, w x ∧
      (∀ x y, x ≠ y → w x ⊓ w y = ⊥) ∧ ∀ i x, f i x ⊓ w x = ⊥ := by
  let a (x : Idx κ) := h x ⊓ ⨆ j, ⨆ _ : j ≤ x, belowValue f j
  have cover : p ≤ ⨆ x, a x := by
    apply by_refinement
    intro q l n
    obtain ⟨j,r,u,m,b⟩ := choose_sup n (show q ≤ ⨆ j, belowValue f j from
      le_top.trans (pres I size f one).ge)
    obtain ⟨x,t,v,k,e⟩ := choose_sup m (((u.trans l).trans large).trans (iInf_le _ j))
    obtain ⟨ge,z,y,w,s⟩ := choose_sup k e
    exact ⟨z,y.trans (v.trans u),w,le_iSup_of_le x
      (le_inf s (le_iSup₂_of_le j ge (y.trans (v.trans b))))⟩
  obtain ⟨w,le,eq,dis⟩ := exists_disjoint_refinement a
  refine ⟨w,fun x => (le x).trans inf_le_left,cover.trans_eq eq.symm,dis,?_⟩
  intro i x
  have u : w x ≤ (f i x)ᶜ :=
    ((le x).trans inf_le_right).trans (iSup_le fun j => iSup_le fun hj => bound_at f i hj)
  exact disjoint_iff.mp (le_compl_iff_disjoint_left.mp u)

theorem choose_many (pres : PreservesRegular B κ) (large : p ≤ often h) (lt : τ < κ) :
    ∃ f : Idx τ → Idx κ → B, IsSingleValued f ∧ IsSingleValued (flip f) ∧
      (∀ i x, f i x ≤ h x) ∧ ∀ i, p ≤ ⨆ x, f i x := by
  let H (_ : Idx τ) (w : Idx κ → B) := (∀ x, w x ≤ h x) ∧ p ≤ ⨆ x, w x ∧
    ∀ x y, x ≠ y → w x ⊓ w y = ⊥
  obtain ⟨f,hf,d⟩ := exists_recursive_sequence H (fun _ _ v w => ∀ x, v x ⊓ w x = ⊥) (by
    intro i a ha _
    obtain ⟨w,l,k,m,u⟩ := another pres large ((mk_predecessors_lt τ i).trans lt) a
      (fun j => (ha j).2.2)
    exact ⟨w,⟨l,k,m⟩,u⟩)
  refine ⟨f,fun i => (hf i).2.2,?_,fun i => (hf i).1,fun i => (hf i).2.1⟩
  intro x i j ne
  rcases ne.lt_or_gt with lt|lt
  · exact d i j lt x
  exact (inf_comm _ _).trans (d j i lt x)

theorem OnInitial.bounded (locality : OnInitial h)
    (pres : PreservesRegular B κ) (keep : PreservesRegular B (ℵ_ 1)) (lt : ℵ_ 1 < κ) :
    often h = ⊥ := by
  by_contra pos
  obtain ⟨f,one,dis,le,cover⟩ := choose_many pres (h := h) le_rfl lt
  obtain ⟨b,q,l,n,bd⟩ := choose_sup pos (show often h ≤ ⨆ b, belowValue f b from
    le_top.trans (pres _ ((mk_ord_toType _).trans_lt lt) f one).ge)
  obtain ⟨r,u,k,count⟩ := locality b q n
  let S := support r h ∩ Iio b
  have small : #S < ℵ_ 1 := lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr count.to_subtype)
  apply k
  apply no_injection keep small (fun i x => f i x) (fun x => dis x)
  intro i
  have m : r ≤ ⨆ x, f i x := u.trans (l.trans (cover i))
  refine (le_inf le_rfl m).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun x => ?_
  by_cases e : r ⊓ f i x = ⊥
  · exact e.le.trans bot_le
  have lo : x < b := lt_of_not_ge fun ge =>
    e (disjoint_iff.mp (le_compl_iff_disjoint_right.mp (u.trans (bd.trans (bound_at f i ge)))))
  have mem : x ∈ S := ⟨ne_bot_of_le_ne_bot e (inf_le_inf le_rfl (le i x)),lo⟩
  exact le_iSup_of_le (⟨x,mem⟩ : S) inf_le_right

theorem OnInitial.small (locality : OnInitial h)
    (pres : PreservesRegular B κ) (keep : PreservesRegular B (ℵ_ 1)) (lt : ℵ_ 1 < κ) :
    Small h := by
  intro p pos
  have eq := locality.bounded pres keep lt
  have top := congrArg compl eq
  rw [often,compl_iInf,compl_bot] at top
  obtain ⟨b,q,l,n,k⟩ := choose_sup pos (le_top.trans top.ge)
  obtain ⟨r,u,m,ct⟩ := locality b q n
  refine ⟨r,u.trans l,m,?_⟩
  apply ct.mono
  intro x hx
  refine ⟨hx,show x < b from lt_of_not_ge fun ge => ?_⟩
  exact hx (disjoint_iff.mp (le_compl_iff_disjoint_right.mp
    ((u.trans k).trans (compl_le_compl (le_iSup₂_of_le x ge le_rfl)))))
end

abbrev Matrix (B : Type u) (κ : Cardinal.{u}) := Idx κ → Idx κ → B

def Total (g : Matrix B κ) := ∀ x, (⨆ y, g x y) = ⊤

def agree (f g : Matrix B κ) (x : Idx κ) := ⨆ y, f x y ⊓ g x y

/-- An avoidance principle for Boolean names. Every matrix of the
family may represent a partial function. The new matrix represents a
total injection. For each prediction, the exceptional set is locally
covered by a countable ground set. -/
def Avoids (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :=
  ∀ f : Idx κ → Matrix B κ, (∀ i, IsSingleValued (f i)) →
    ∃ g : Matrix B κ, Total g ∧ IsSingleValued g ∧ IsSingleValued (flip g) ∧
      ∀ i, Small (agree (f i) g)

/-- The values are codes for edges. An edge code belongs to one
specified cell, indexed by its input. -/
structure Column (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) where
  cell : Idx κ → Idx κ
  kept : Idx κ → B
  dense : ∀ x, (⨆ y, ⨆ _ : cell y = x, kept y) = ⊤

namespace Column
variable (C : Column B κ)

def select (x : Idx κ) := firstPart (fun y => ⨆ _ : C.cell y = x, C.kept y)

theorem total : Total C.select := fun x => (firstPart_sup _).trans (C.dense x)
theorem single : IsSingleValued C.select := firstPart_single _

theorem cell_of {x y} (h : C.select x y ≠ ⊥) : C.cell y = x := by
  by_contra ne
  exact h (bot_unique ((firstPart_le _ _).trans (iSup_le fun e => (ne e).elim)))

theorem injective : IsSingleValued (flip C.select) := by
  intro y x z ne
  by_contra h
  exact ne ((C.cell_of (ne_bot_of_le_ne_bot h inf_le_left)).symm.trans
    (C.cell_of (ne_bot_of_le_ne_bot h inf_le_right)))

def test (f : Matrix B κ) (y : Idx κ) := C.kept y ⊓ f (C.cell y) y

theorem diagonal {f : Matrix B κ} (small : Small (C.test f)) : Small (agree f C.select) := by
  refine (small.image C.cell).mono (fun x => iSup_le fun y => ?_)
  by_cases z : C.select x y = ⊥
  · exact inf_le_right.trans (z.le.trans bot_le)
  have eq := C.cell_of z
  refine le_iSup₂_of_le y eq (le_inf ?_ ?_)
  · exact inf_le_right.trans ((firstPart_le _ _).trans (iSup_le fun _ => le_rfl))
  rw [eq]
  exact inf_le_left

end Column

theorem avoid_of_columns (pres : PreservesRegular B κ) (keep : PreservesRegular B (ℵ_ 1))
    (lt : ℵ_ 1 < κ) (produce : ∀ f : Idx κ → Matrix B κ, (∀ i, IsSingleValued (f i)) →
      ∃ C : Column B κ, ∀ i, OnInitial (C.test (f i))) : Avoids B κ := by
  intro f one
  obtain ⟨C,h⟩ := produce f one
  exact ⟨C.select,C.total,C.single,C.injective,
    fun i => C.diagonal ((h i).small pres keep lt)⟩

end BAOmega2.Agreement
