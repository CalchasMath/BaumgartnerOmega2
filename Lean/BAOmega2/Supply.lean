module

public import BAOmega2.Top

@[expose] public section

/-! # Reading eligible edges and proving their growth bounds -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Prepare
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network Row
variable {κ : Cardinal.{u}}

/-- Both maps have unbounded fibers. An address controls the cell
number, but an output can be chosen arbitrarily high at that address. -/
structure Address (κ : Cardinal.{u}) where
  atY : Idx κ → Idx κ
  cell : Idx κ → Idx κ
  below : ∀ u, cell u ≤ u
  high : ∀ x b, ∃ u, b < u ∧ cell u = x
  many : ∀ u b, ∃ y, b < y ∧ atY y = u

theorem address (reg : κ.IsRegular) : Nonempty (Address κ) := by
  have eq : #(Idx κ) = #(Idx κ × Idx κ) := by
    rw [mk_prod,lift_id,mk_ord_toType,mul_eq_self reg.aleph0_le]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let f (y) := (e y).1
  have many (x b) : ∃ u, b < u ∧ f u = x := by
    by_contra! h
    have a (i) : f (e.symm (x,i)) = x := by simp [f]
    let g (i : Idx κ) : Iic b :=
      ⟨_,le_of_not_gt fun t => h _ t (a i)⟩
    have inj : Injective g := fun _ _ l =>
      congrArg Prod.snd (e.symm.injective (congrArg Subtype.val l))
    exact (Ranks.small_segment reg b).not_ge
      ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  refine ⟨⟨f,fun x => min (f x) x,fun _ => min_le_right _ _,?_,many⟩⟩
  intro x b
  obtain ⟨u,l,r⟩ := many x (max b x)
  obtain ⟨hu,hx⟩ := max_lt_iff.mp l
  exact ⟨u,hu,by rw [r,min_eq_left hx.le]⟩

variable {N I : Type u} [LinearOrder I] {S : Shape N} {F : Rules S}
variable {T : Layout S I κ} {i j : I} {n : N} {p q r v : Word S} {k l : Force F}
variable {x y b : Idx κ} {g : Row.Guard κ}

abbrev Chart (S : Shape N) (κ : Cardinal.{u}) := Idx κ → Pieces κ (Word S × Idx κ)

abbrev Region (S : Shape N) (A : Set N) := {p : Word S // p.supp ⊆ A}

/-- The size bounds refer to raw words. No order has to be given
on them until after all the codes have been fixed. -/
structure Codes (T : Layout S I κ) extends Address κ where
  key : ∀ i, Idx κ → Region S (T.through i)
  enough : ∀ i, Surjective (key i)
  chart : Idx ((2 : Cardinal.{u}) ^ κ) → Chart S κ
  covers : Surjective chart

theorem words (hi : κ.IsInaccessible) {A : Set N} (small : #A ≤ κ)
    (values : ∀ n ∈ A, #(S.V n) ≤ κ)
    (supports : ∀ p : Word S, p.supp ⊆ A → #p.supp < κ) :
    #(Region S A) ≤ κ := by
  let e (n : A) := Classical.choice ((Cardinal.le_def _ _).mp
    ((values n n.property).trans_eq (mk_ord_toType _).symm))
  let f (p : Region S A) (n : A) :=
    Option.map (e n) (p.val.get n)
  let a (p : Region S A) := {n | f p n ≠ none}
  have few (p) : #(a p) < κ := by
    have l : a p ⊆ Subtype.val ⁻¹' p.val.supp := by
      intro n h m
      exact h (by simp [f,m])
    exact (mk_le_mk_of_subset l).trans_lt ((mk_preimage_of_injective _ _
      Subtype.val_injective).trans_lt (supports _ p.property))
  let g (p) := (fun n : A => (n,f p n)) '' a p
  let r (p) : {s : Set (A × Option (Idx κ)) // #s < κ} :=
    ⟨g p,mk_image_le.trans_lt (few p)⟩
  have bound : #(A × Option (Idx κ)) ≤ κ := by
    apply Iteration.product_le hi.aleph0_lt.le small
    rw [mk_option,mk_ord_toType,Cardinal.add_eq_left hi.aleph0_lt.le
      (one_le_aleph0.trans hi.aleph0_lt.le)]
  refine (mk_le_of_injective (f := r) ?_).trans (small_subsets hi bound)
  have le (p q) (eq : r p = r q) (n : A) (h : f p n ≠ none) : f p n = f q n := by
    have m : (n,f p n) ∈ (r q).val :=
      (congrArg Subtype.val eq).subset ⟨n,h,rfl⟩
    obtain ⟨j,_,u⟩ := m
    exact ((congrArg (f q) (congrArg Prod.fst u)).symm.trans (congrArg Prod.snd u)).symm
  intro p q eq
  apply Subtype.ext
  apply Word.ext
  funext n
  by_cases m : n ∈ A
  · let t : A := ⟨n,m⟩
    have ef : f p t = f q t := by
      by_cases h : f p t = none
      · by_cases k : f q t = none
        · exact h.trans k.symm
        exact (le _ _ eq.symm _ k).symm
      exact le _ _ eq _ h
    exact Option.map_injective (e t).injective ef
  exact (not_not.mp (fun l => m (p.property l))).trans
    (not_not.mp (fun l => m (q.property l))).symm

theorem word_bound (inf : ℵ₀ ≤ κ) (keys : #N ≤ (2 : Cardinal.{u}) ^ κ)
    (val : ∀ n, #(S.V n) ≤ (2 : Cardinal.{u}) ^ κ)
    (sup : ∀ p : Word S, #p.supp ≤ κ) : #(Word S) ≤ (2 : Cardinal.{u}) ^ κ := by
  let μ := (2 : Cardinal.{u}) ^ κ
  have big : ℵ₀ ≤ μ := inf.trans (cantor κ).le
  have pow : μ ^ κ = μ := by rw [show μ = 2 ^ κ from rfl,← power_mul,mul_eq_self inf]
  let X := Σ i, Option (S.V i)
  have sz : #X ≤ μ := by
    rw [show X = Σ i, Option (S.V i) from rfl,mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' keys (ciSup_le' ?_)).trans_eq
      (mul_eq_self big))
    intro i
    rw [mk_option]
    exact (add_le_add_left (val i) 1).trans_eq
      (Cardinal.add_eq_left big (one_le_aleph0.trans big))
  let f (p : Word S) : Pieces κ X :=
    ⟨(fun i => (⟨i,p.get i⟩ : X)) '' p.supp,mk_image_le.trans (sup p)⟩
  have le (p q : Word S) (h : f p = f q) (i : N) (m : i ∈ p.supp) : p.get i = q.get i := by
    have a : (⟨i,p.get i⟩ : X) ∈ (f q).val := (congrArg Subtype.val h).subset ⟨_,m,rfl⟩
    obtain ⟨j,_,e⟩ := a
    obtain ⟨rfl,t⟩ := Sigma.mk.inj e
    exact (eq_of_heq t).symm
  refine (mk_le_of_injective (f := f) ?_).trans (pieces_size big pow sz)
  intro p q e
  apply Word.ext
  funext i
  by_cases a : p.get i = none
  · by_cases b : q.get i = none
    · exact a.trans b.symm
    exact (le q p e.symm _ b).symm
  exact le p q e _ a

theorem codes (T : Layout S I κ) (reg : κ.IsRegular)
    (size : #(Word S) ≤ (2 : Cardinal.{u}) ^ κ)
    (localSize : ∀ i, #(Region S (T.through i)) ≤ κ) : Nonempty (Codes T) := by
  let μ := (2 : Cardinal.{u}) ^ κ
  have k := (cantor κ).le
  have m := reg.aleph0_le.trans k
  have pow : μ ^ κ = μ := by unfold μ; rw [← power_mul,mul_eq_self reg.aleph0_le]
  have sz : #(Chart S κ) ≤ μ := by
    rw [Chart,mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right (pieces_size m pow
      (Iteration.product_le m size ((mk_ord_toType _).le.trans k)))).trans_eq pow
  have : Nonempty (Chart S κ) := ⟨fun _ => ⟨∅,by simp⟩⟩
  obtain ⟨a⟩ := address reg
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  have good (i : I) : ∃ f : Idx κ → Region S (T.through i), Surjective f := by
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((localSize i).trans_eq (mk_ord_toType _).symm)
    have : Nonempty (Region S (T.through i)) :=
      ⟨⟨Word.zero S,fun _ h => (h rfl).elim⟩⟩
    exact ⟨invFun e,invFun_surjective e.injective⟩
  choose f h using good
  exact ⟨⟨a,f,h,invFun g,invFun_surjective g.injective⟩⟩

section
variable (D : Codes T)

/-- A chart can impose a bound at x only if its predictions at each
argument can be bounded after a refinement in the earlier order. -/
def Valid (R : Word S → Word S → Prop) (c : Chart S κ) :=
  ∀ x p, ∃ q, R q p ∧ ∃ b : Idx κ, ∀ v, R v q →
    ∀ a ∈ (c x).val, R v a.1 → a.2 ≤ b

namespace Codes
def reject (R : Word S → Word S → Prop) (v : Word S) (g : Row.Guard κ) (y : Idx κ) :=
  match g with
  | .inl b => D.atY y ≤ b
  | .inr t => Valid R (D.chart t) ∧
      ∃ a ∈ (D.chart t (D.atY y)).val, R v a.1 ∧ y ≤ a.2

def test (i : I) (R : Word S → Word S → Prop) (v : Word S) : Test κ where
  holds z := R (v.trim T.back) (D.key i z).val
  ban := D.reject R v

def action (hi : κ.IsInaccessible) (i : I) (R : Word S → Word S → Prop) :
    Action (Word S) (S.V (T.node i)) :=
  Action.pull (V := Entry κ) {
    test := fun p => (D.test i R p).cell
    uniform := fun s => by
      obtain ⟨x,h⟩ := Joins.uniform hi.isRegular hi.aleph0_lt s
      exact ⟨x,fun v => h (D.test i R v)⟩ } (T.value i)

variable (hi : κ.IsInaccessible)
    (L : ∀ n, n ∈ T.back → Action (Word S) (S.V n))

def which (n : N) (R : Word S → Word S → Prop) : Action (Word S) (S.V n) :=
  if h : n ∈ range T.node then h.choose_spec ▸ D.action hi h.choose R
  else L n h

def rules : Rules S := Rules.ofActions (D.which hi L)

theorem top (i) (R) : D.which hi L (T.node i) R = D.action hi i R := by
  have m : T.node i ∈ range T.node := mem_range_self _
  rw [which,dite_eq_left m]
  have aux (j : I) (e : T.node j = T.node i) :
      (e ▸ D.action hi j R : Action (Word S) (S.V (T.node i))) = D.action hi i R := by
    have eq := T.inj e
    subst j
    rfl
  exact aux _ m.choose_spec

theorem low (n : N) (h : n ∈ T.back) (R) : D.which hi L n R = L n h := dite_eq_right h

end Codes
end

open Row.Reading

section
variable (D : Codes T) (F : Rules S)

namespace Codes
def eval (i : I) (v : Word S) : Test κ :=
  D.test i (F.prior (T.node i)) v

theorem holds (i) (v : Word S) (x) : (D.eval F i v).holds x ↔
    F.On (T.through i) v (D.key i x).val := by
  constructor
  · intro a n h
    exact (a _ h.2).left (Word.get_trim h.1 _).symm
      fun _ e => F.eq (Word.get_trim (T.back_closed h.1 e) _).symm
  intro a n h
  by_cases b : n ∈ T.back
  · exact (a ⟨b,h⟩).left (Word.get_trim b _) fun _ e => F.eq
      (Word.get_trim (T.back_closed b e) _)
  exact F.off (not_not.mp fun t => b ((D.key i x).property t).1)

def index (i : I) (p : Word S) :=
  Classical.choose (D.enough i ⟨p.trim (T.through i),Word.supported.mp
    (Word.restrict_left Subset.rfl _)⟩)

theorem key_index (i : I) (p : Word S) :
    (D.key i (D.index i p)).val = p.trim (T.through i) :=
  congrArg Subtype.val (Classical.choose_spec (D.enough i _))

theorem active (i : I) (v p : Word S) :
    (D.eval F i v).holds (D.index i p) ↔ F.On (T.through i) v p := by
  rw [D.holds,D.key_index]
  exact ⟨fun h _ m => (h m).right (Word.get_trim m _),
    fun h _ m => (h m).right (Word.get_trim m _).symm⟩

def Evaluates (D : Codes T) (F : Rules S) :=
  ∀ i v (p q : Word S), (F.cell (T.node i) v).le (p.get (T.node i)) (q.get (T.node i)) ↔
    (D.eval F i v).Le (T.get p i) (T.get q i)

theorem evaluates (hi : κ.IsInaccessible) (L : ∀ n, n ∈ T.back → Action (Word S) (S.V n)) :
    D.Evaluates (D.rules hi L) := by
  intro i v p q
  let P := D.rules hi L
  have eq : (P.cell (T.node i) v).le (p.get (T.node i)) (q.get (T.node i)) ↔
      (D.eval P i (v.trim (S.mem (T.node i)))).Le (T.get p i) (T.get q i) := by
    change ((D.which hi L _ (P.prior _)).test _).le _ _ ↔ _
    rw [D.top]
    rfl
  have e : D.eval P i (v.trim (S.mem (T.node i))) = D.eval P i v := by
    have j (a : Word S) : P.prior (T.node i) (v.trim (S.mem (T.node i))) a ↔
        P.prior (T.node i) v a := by
      have c (b d : Word S) (k : ∀ n ∈ S.mem (T.node i), b.get n = d.get n) :
          P.prior (T.node i) b d := fun _ m => P.eq (k _ m)
      exact ⟨fun l => (c _ _ (fun _ m => (Word.get_trim m _).symm)).trans l,
        fun l => (c _ _ (fun _ m => Word.get_trim m _)).trans l⟩
    have l (x) : (D.eval P i (v.trim (S.mem (T.node i)))).holds x ↔
        (D.eval P i v).holds x := by
      rw [D.holds,D.holds]
      exact ⟨fun u => u.congr (T.through_closed i) (fun _ m => (Word.get_trim m.2 _).symm)
        (fun _ _ => rfl),fun u => u.congr (T.through_closed i) (fun _ m => Word.get_trim m.2 _)
          (fun _ _ => rfl)⟩
    have r (g y) : D.reject (P.prior (T.node i)) (v.trim (S.mem (T.node i))) g y =
        D.reject (P.prior (T.node i)) v g y := by
      cases g <;> simp only [reject,j]
    have ext {a b : Test κ} (x : a.holds = b.holds) (y : a.ban = b.ban) : a = b := by
      cases a; cases b; cases x; cases y; rfl
    exact ext (funext fun x => propext (l x)) (funext fun g => funext (r g))
  exact eq.trans (by rw [e])

variable {F D}

def Evaluates.reading (h : D.Evaluates F) : Reading T F where
  test := D.eval F
  run := h
  code := D.index
  monotone i _ _ a _ e := (D.holds _ _ _ _).mpr
    (a.trans ((D.holds _ _ _ _).mp e) (T.through_closed i))
  active := D.active _

end Codes
end

variable {D : Codes T} {c : Chart S κ}

/-- A witness to any earlier comparison can be spliced back into
the entire condition without changing any later entries. -/
theorem refine_before (h : Before T F i v k.val) :
    ∃ l ≤ k, Before T F i l.val v ∧ T.get l.val i = T.get k.val i := by
  let A := S.mem (T.node i)
  have pv : Force.cut A (⟨v⟩ : Force F) ≤ Force.cut A k :=
    (Force.cut_iff (S.closed _)).mpr h.on
  obtain ⟨_,u,l,_⟩ := Force.put_law A k _ (Force.narrow Subset.rfl _) pv
  exact ⟨_,u,fun j hj => (l j).right (Word.get_trim hj v),
    T.equal.mpr (Word.get_other (fun e => (lt_irrefl _ ((T.earlier i i).mp e))) _ _)⟩

def possible (T : Layout S I κ) (F : Rules S) (i : I) (c : Chart S κ) (x : Idx κ) (k : Force F) := {d : Idx κ |
  Valid (Before T F i) c ∧ ∃ v, Before T F i v k.val ∧
    ∃ p, (p,d) ∈ (c x).val ∧ Before T F i v p}

theorem possible_mono (h : l ≤ k) : possible T F i c x l ⊆ possible T F i c x k := by
  rintro _ ⟨u,v,a,t⟩
  exact ⟨u,v,a.trans (Force.prior h _),t⟩

theorem possible_keep (h : b ∈ possible T F i c x k) :
    ∃ l ≤ k, ∀ t ≤ l, b ∈ possible T F i c x t := by
  obtain ⟨u,v,a,p,m,r⟩ := h
  obtain ⟨l,e,g,_⟩ := refine_before a
  exact ⟨l,e,fun t ht => ⟨u,t.val,Rules.prior.refl _ _ _,p,m,
    (Force.prior ht _).trans (g.trans r)⟩⟩

theorem possible_bound (reg : κ.IsRegular) (k : Force F) :
    ∃ l ≤ k, ∃ d, ∀ y ∈ possible T F i c x l, y < d := by
  by_cases u : Valid (Before T F i) c
  · obtain ⟨v,a,b,g⟩ := u x k.val
    obtain ⟨l,e,t,_⟩ := refine_before a
    obtain ⟨d,h⟩ := Ranks.union_size_bound reg (Ranks.small_segment reg b)
    exact ⟨l,e,d,fun y ⟨_,w,l,p,m,r⟩ => h _ (g w (l.trans t) (p,y) m r)⟩
  exact ⟨k,le_rfl,x,fun _ h => (u h.1).elim⟩

def chartOf (D : Codes T) : Row.Guard κ → Chart S κ
  | .inl _ => fun _ => ⟨∅,by simp⟩
  | .inr t => D.chart t

def cutoff (x : Idx κ) : Row.Guard κ → Idx κ
  | .inl b => b
  | .inr _ => x

theorem simultaneous (D : Codes T) (reg : κ.IsRegular)
    (safe : PosetPreservesRegular (Force F) κ) (i) (k : Force F)
    (x) (A : Set (Row.Guard κ)) (size : #A < κ) :
    ∃ l ≤ k, ∃ b, ∀ y, D.atY y = x → b < y → ∀ v, Before T F i v l.val →
      ∀ g ∈ A, cutoff x g < x ∨ (∃ t, g = .inr t) → ¬(D.eval F i v).ban g y := by
  obtain ⟨l,e,b,h⟩ := Ranks.uniform safe size
    (fun g => possible T F i (chartOf D g) x) (fun _ _ _ => possible_mono)
    (fun _ _ _ => possible_keep) (fun _ => possible_bound reg) k
  refine ⟨l,e,b,?_⟩
  intro y eq lt v hv g m test ban
  cases g with
  | inl t =>
    have l : x ≤ t := eq ▸ (show D.atY y ≤ t from ban)
    exact test.elim (fun r => l.not_gt r) (fun ⟨_,a⟩ => nomatch a)
  | inr t =>
    obtain ⟨valid,⟨p,d⟩,a,u,z⟩ := ban
    have low := h ⟨_,m⟩ d ⟨valid,v,hv,p,by rw [eq] at a; exact a,u⟩
    exact low.not_ge (lt.le.trans z)

def Live (D : Codes T) (k : Force F) (i : I) (y : Idx κ) :=
  (D.eval F i k.val).Hit (T.get k.val i) y

namespace Codes.Evaluates
variable (h : D.Evaluates F)
include h

theorem mono (le : l ≤ k) (a : Live D k i y) : Live D l i y :=
  (h.reading.rule.mp (le _) l.val (Rules.prior.refl _ _ _)).hit _
    (h.reading.hit (Force.prior le _) a)

theorem extend (hi : κ.IsInaccessible) (i : I) (k : Force F)
    (t : Term κ) (a : ∀ v, Before T F i v k.val →
      (D.eval F i v).Le t (T.get k.val i)) :
    ∃ l ≤ k, T.get l.val i = t ∧ Before T F i k.val l.val := by
  obtain ⟨p,b,e,d⟩ := T.set_one hi k.val i t
  have same (n) (ne : n ≠ T.node i) : p.get n = k.val.get n := by
    rcases T.split n with m|⟨j,rfl⟩
    · exact b _ m
    exact T.equal.mp (d j fun eq => ne (congrArg _ eq))
  have ir (n) (m : n ∈ S.mem (T.node i)) : n ≠ T.node i := by
    rintro rfl
    exact lt_irrefl _ ((T.earlier i i).mp m)
  refine ⟨⟨p⟩,?_,e,fun n m => F.eq (same n (ir n m)).symm⟩
  intro n
  by_cases z : n = T.node i
  · subst n
    apply h.reading.rule.mpr
    intro v u
    rw [e]
    exact a v (u.trans (fun j m => F.eq (same j (ir _ m))))
  exact F.eq (same _ z)

theorem add_guard (hi : κ.IsInaccessible) (i : I) (k : Force F) (g : Row.Guard κ) :
    ∃ l ≤ k, g ∈ neg (T.get l.val i) := by
  obtain ⟨l,e,u,_⟩ := h.extend hi i k _ (fun v _ => reserve_le hi _ _ g)
  exact ⟨l,e,u.symm ▸ (show g ∈ neg (reserve hi (T.get k.val i) g) from Or.inl rfl)⟩

theorem many (hi : κ.IsInaccessible) (safe : PosetPreservesRegular (Force F) κ)
    (k : Force F) (i : I) (x b : Idx κ) :
    ∃ l ≤ k, ∃ y, b ≤ y ∧ D.cell (D.atY y) = x ∧ Live D l i y := by
  let A := neg (T.get k.val i)
  have size : #A < κ := few_neg hi.isRegular _
  obtain ⟨t,u⟩ := exists_strict_bound hi.isRegular size fun g => cutoff x g
  obtain ⟨a,l,ca⟩ := D.high x t
  obtain ⟨r,e,d,w⟩ := simultaneous D hi.isRegular safe i k a A size
  obtain ⟨q,p,qr,eq⟩ := refine_before (T := T) (i := i) (k := k) (Force.prior e _)
  obtain ⟨y,hy,f⟩ := D.toAddress.many a (max b d)
  obtain ⟨yb,yd⟩ := max_lt_iff.mp hy
  have ok (v) (j : Before T F i v q.val) :
      (D.eval F i v).Le (supply hi (T.get q.val i) y) (T.get q.val i) := by
    apply supply_le
    intro g mg
    rw [eq] at mg
    refine w y f yd v (j.trans qr) g mg ?_
    cases g with
    | inl z => exact Or.inl ((u ⟨_,mg⟩).trans l)
    | inr z => exact Or.inr ⟨z,rfl⟩
  obtain ⟨m,le,mq,_⟩ := h.extend hi i q _ ok
  exact ⟨m,le.trans p,y,yb.le,(congrArg D.cell f).trans ca,by
    unfold Live; rw [mq]; exact new_hit hi⟩

end Codes.Evaluates

/-- Each word appears literally at some bounded stage. -/
def Bounded (T : Layout S I κ) := ∀ p : Word S, ∃ i, p.supp ⊆ T.seg i

theorem bounded_of_support (T : Layout S I κ) (cof : κ < cof I)
    (size : ∀ p : Word S, #p.supp ≤ κ) (enters : ∀ n, ∃ i, n ∈ T.seg i) :
    Bounded T := by
  choose f hf using enters
  intro p
  obtain ⟨i,h⟩ := below_cof (mk_image_le (f := f) (s := p.supp) |>.trans_lt
    ((size _).trans_lt cof))
  exact ⟨i,fun n m => T.mono (h _ (mem_image_of_mem _ m)).le (hf n)⟩

namespace Codes.Evaluates
variable (h : D.Evaluates F) (hi : κ.IsInaccessible)
    (safe : PosetPreservesRegular (Force F) κ) (a : Bounded T)

def supply : Diagonal.Supply κ I (Force F) where
  cell y := D.cell (D.atY y)
  stage k := Classical.choose (a k.val)
  permits := Live D
  mono le := h.mono le
  many := h.many hi safe

include h in
theorem localize (e : j < i) (u : Live D k j y) :
    Live D (Force.cut (T.seg i) k) j y := by
  have eq : T.get (Force.cut (T.seg i) k).val j = T.get k.val j :=
    T.equal.mpr (Word.get_trim ((T.column _ _).mpr e) _)
  unfold Live
  rw [eq]
  exact h.reading.hit (T := T) (i := j) (F := F)
    (fun n m => F.eq (Word.get_trim (T.closed i ((T.column j i).mpr e) m) _)) u

def series : Series (h.supply hi safe a) where
  toCuts := T.toFiltration.cuts F
  stage {k _} l := Force.fixed.mpr ((Classical.choose_spec (a k.val)).trans (T.mono l.le))
  localizes := h.localize

end Codes.Evaluates

end BAOmega2.Prepare

namespace BAOmega2.Ranks
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Lift
variable {Z I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {U : Measure κ Z} {D : Supply κ I K} {C : Series D} {L : Labels D G}
variable {i j γ : I} {k l : K} {x y d : Idx κ} {R : Rule K κ}

/-- A family of names read by the preparation before i. -/
structure Family (C : Series D) (i : I) where
  value : Idx κ → Name K κ
  early : ∀ x, Prior C i (value x)

/-- The only growth property used in comparing pending edges.
For each earlier function, after strengthening, the exceptions
are bounded in the ground ordering of the outputs. -/
structure Growth (C : Series D) where
  addr : Idx κ → Idx κ
  cell : ∀ y, D.cell y ≤ addr y
  fast : ∀ i (h : Family C i) k b, ∃ l ≤ k, ∃ e : Idx κ, ∀ t ≤ l, ∀ y,
    D.permits t i y → ∀ z, (h.value (addr y)).read t z → addr y ≤ b ∨ y ≤ z → y < e

namespace Growth
variable (W : Growth C) {b : Idx κ} (h : Family C i)

def exceptions (b : Idx κ) (k : K) : Set (Idx κ) :=
  {y | ∃ t ≤ k, D.permits t i y ∧ ∃ z, (h.value (W.addr y)).read t z ∧
    (W.addr y ≤ b ∨ y ≤ z)}

theorem mono {a : Idx κ} (le : l ≤ k) (u : a ≤ b) :
    W.exceptions h a l ⊆ W.exceptions h b k := by
  rintro y ⟨t,v,p,z,m,r⟩
  exact ⟨t,v.trans le,p,z,m,r.imp_left (fun e => e.trans u)⟩

theorem keep (b k y) (hy : y ∈ W.exceptions h b k) :
    ∃ l ≤ k, ∀ t ≤ l, y ∈ W.exceptions h b t := by
  obtain ⟨l,v,p,z,m,r⟩ := hy
  exact ⟨l,v,fun t ht => ⟨t,le_rfl,D.mono ht p,z,(h.value _).mono ht m,r⟩⟩

theorem bound (b k) : ∃ l ≤ k, ∃ d, ∀ y ∈ W.exceptions h b l, y < d := by
  obtain ⟨l,e,d,g⟩ := W.fast i h k b
  exact ⟨l,e,d,fun y ⟨t,a,p,z,m,r⟩ => g t a y p z m r⟩

theorem part (lt : i < j) : W.exceptions h b (C.part j k) ⊆ W.exceptions h b k := by
  rintro y ⟨t,v,p,z,m,r⟩
  obtain ⟨_,a,c,_⟩ := C.law j k (C.part j t) (C.narrow le_rfl _)
    ((C.mono j v).trans_eq (C.narrow le_rfl _))
  exact ⟨_,a,D.mono c (C.localizes lt p),z,(h.value _).mono
    (c.trans ((C.thin i _).trans_eq (C.narrow lt.le _))) (h.early _ _ _ m),r⟩

/-- A common bound for any small group of columns, even if they
are visited in an arbitrary order. -/
theorem many (safe : PosetPreservesRegular K κ) {s : Set I} (few : #s < κ)
    (g : ∀ i : s, Family C i.val) (b k) :
    ∃ l ≤ k, ∃ d, ∀ i : s, ∀ y ∈ W.exceptions (g i) b l, y < d :=
  uniform safe few (fun i => W.exceptions (g i) b)
    (fun i _ _ le => W.mono (g i) le le_rfl)
    (fun i => W.keep (g i) b) (fun i => W.bound (g i) b) k

end Growth

end BAOmega2.Ranks

namespace BAOmega2.Prepare
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network Row
variable {κ : Cardinal.{u}} {N I : Type u} [LinearOrder I] {S : Shape N} {F : Rules S}
variable {T : Layout S I κ} {i j : I} {n : N} {p q r v : Word S} {k l : Force F}
variable {x y b : Idx κ} {g : Row.Guard κ}
open Row.Reading
variable {D : Codes T} {c : Chart S κ}
open Ranks

theorem chart (cc : ChainCondition (succ κ) (Force F)) (m : Idx κ → Name (Force F) κ) :
    ∃ c : Chart S κ, (∀ x, ∀ a ∈ (c x).val, (m x).read ⟨a.1⟩ a.2) ∧
      ∀ x (p : Force F), ∃ a ∈ (c x).val, Meet p (⟨a.1⟩ : Force F) := by
  have dense (x) : IsCoinitial {p : Force F | ∃ d, (m x).read p d} := by
    intro p
    obtain ⟨q,h,d,u⟩ := (m x).dense p
    exact ⟨q,⟨d,u⟩,h⟩
  choose A sub ma using fun x => exists_isMaxAntichain_subset (dense x)
  choose val hval using fun x (a : A x) => show ∃ d, (m x).read a.val d from sub x a.property
  have sm (x) : #(A x) ≤ κ := lt_succ_iff.mp (cc _ Subtype.val (fun a b ne =>
    (ma x).isAntichain a.property b.property (fun eq => ne (Subtype.ext eq))))
  let c : Chart S κ := fun x => ⟨range (fun a : A x => (a.val.val,val x a)),
    mk_range_le.trans (sm x)⟩
  refine ⟨c,?_,?_⟩
  · rintro x _ ⟨a,rfl⟩
    exact hval x a
  intro x p
  obtain ⟨a,ha,h⟩ := (isMaxAntichain_iff.mp (ma x)).2 p
  exact ⟨_,mem_range_self (⟨a,ha⟩ : A x),h⟩

theorem before_le (h : Before T F i v k.val) :
    (⟨v⟩ : Force F) ≤ Force.cut (T.seg i) k :=
  Force.of_on (A := T.seg i) (fun n m => (h n (T.sub i m)).right (Word.get_trim m _).symm)
    (Force.fixed.mp (Force.narrow Subset.rfl _))

namespace Codes.Evaluates
section
variable {h : D.Evaluates F} {hi : κ.IsInaccessible}
    {safe : PosetPreservesRegular (Force F) κ} {a : Bounded T}
    {m : Family (h.series hi safe a) i}

theorem shadow (u : Before T F i v k.val) (b : (m.value x).read k y) :
    (m.value x).read ⟨v⟩ y :=
  (m.value _).mono (before_le u) (m.early _ _ _ b)

theorem valid (ok : ∀ x, ∀ t ∈ (c x).val, (m.value x).read ⟨t.1⟩ t.2) :
    Valid (Before T F i) c := by
  intro x p
  obtain ⟨q,e,d,u⟩ := (m.value x).dense ⟨p⟩
  exact ⟨q.val,Force.prior e _,d,fun v l t b k =>
    ((m.value x).unique (shadow (m := m) (k := ⟨t.1⟩) k (ok x t b))
      (shadow (m := m) l u)).le⟩
end

variable (h : D.Evaluates F) (hi : κ.IsInaccessible)
    (safe : PosetPreservesRegular (Force F) κ) (a : Bounded T)

include h in
theorem guards (le : l ≤ k) (i : I) : neg (T.get k.val i) ⊆ neg (T.get l.val i) :=
  (h.reading.rule.mp (le _) _ (Rules.prior.refl _ _ _)).guards

include h in
theorem old (le : l ≤ k) (u : Live D l i y)
    (b : g ∈ neg (T.get k.val i)) (t : (D.eval F i l.val).ban g y) :
    y ∈ Prod.fst '' pos (T.get k.val i) := by
  have z := h.reading.rule.mp (le (T.node i)) l.val (Rules.prior.refl _ _ _)
  exact Test.Hit.bound (v := D.eval F i l.val)
    (by_contra fun miss => z.safe y u miss g b t)

def growth (cc : ChainCondition (succ κ) (Force F)) : Growth (h.series hi safe a) where
  addr := D.atY
  cell _ := D.below _
  fast i m k b := by
    obtain ⟨c,ok,full⟩ := Prepare.chart cc m.value
    obtain ⟨g,eq⟩ := D.covers c
    obtain ⟨l,e,low⟩ := h.add_guard hi i k (.inl b)
    obtain ⟨p,v,ge⟩ := h.add_guard hi i l (.inr g)
    obtain ⟨d,bound⟩ := union_size_bound hi.isRegular (mk_image_le
      (f := Prod.fst) |>.trans_lt (few_pos hi.isRegular (T.get p.val i)))
    refine ⟨p,v.trans e,d,?_⟩
    intro t lt y u x r bad
    apply bound
    rcases bad with z|z
    · exact h.old lt u (h.guards v i low) z
    obtain ⟨w,hw,q,qt,qw⟩ := full (D.atY y) t
    have equal := (m.value _).unique ((m.value _).mono qt r) ((m.value _).mono qw (ok _ w hw))
    apply h.old (qt.trans lt) (h.mono qt u) ge
    change Valid (Before T F i) (D.chart g) ∧
      ∃ s ∈ (D.chart g (D.atY y)).val, Before T F i q.val s.1 ∧ y ≤ s.2
    rw [eq]
    exact ⟨valid (m := m) ok,w,hw,Force.prior qw _,z.trans_eq equal⟩

end Codes.Evaluates

end BAOmega2.Prepare
