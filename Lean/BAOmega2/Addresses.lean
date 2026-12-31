module

public import BAOmega2.Lift

@[expose] public section

/-! # Preserved cofinalities and the choice of high addresses -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Ranks
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Lift
variable {Z I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {U : Measure κ Z} {D : Supply κ I K} {C : Series D} {L : Labels D G}

/-- A request on inputs of rank at most x has a bound y after
a refinement. The bound is a ground ordinal below κ. -/
structure Rule (K : Type u) [Preorder K] (κ : Cardinal.{u}) where
  good : K → Idx κ → Idx κ → Prop
  mono : ∀ {k l x y a b}, l ≤ k → a ≤ x → y ≤ b → good k x y → good l a b
  dense : ∀ k x, ∃ l ≤ k, ∃ y, good l x y

def Gap (d : Idx κ) :=
  (∀ A : Set (Idx κ), A.Countable → (∀ a ∈ A, a < d) → ¬IsLUB A d) ∧
    ∀ b < d, ∃ y < d, b < y

abbrev Name (K : Type u) [Preorder K] (κ : Cardinal.{u}) := ElementName K (Idx κ)

namespace Rule
section
variable (R : Rule K κ) {k l : K} {x d : Idx κ}

def High (k : K) (d : Idx κ) :=
  Gap d ∧ ∀ b < d, ∀ l ≤ k, ∃ t ≤ l, R.good t b d

theorem High.mono {R : Rule K κ} (h : R.High k d) (a : l ≤ k) : R.High l d :=
  ⟨h.1,fun b hb p hp => h.2 b hb p (hp.trans a)⟩

def Grows (a b : Name K κ) :=
  ∀ k x y, a.read k x → b.read k y → x < y ∧ R.good k x y

def Above (x : Idx κ) (a : Name K κ) := ∀ k y, a.read k y → x < y

theorem step (reg : κ.IsRegular) (x : Idx κ) (a : Name K κ) :
    ∃ b : Name K κ, Above x b ∧ ∀ k z, b.read k z → ∃ y, a.read k y ∧ y < z ∧ R.good k y z := by
  let E (k : K) (z : Idx κ) := x < z ∧ ∃ y, a.read k y ∧ y < z ∧ R.good k y z
  have dense (k) : ∃ l ≤ k, ∃ z, E l z := by
    obtain ⟨p,h,y,m⟩ := a.dense k
    obtain ⟨q,l,t,g⟩ := R.dense p y
    obtain ⟨z,v⟩ := exists_strict_bound reg (I := PUnit.{u+1}) (by simpa using (one_lt_aleph0.trans_le reg.aleph0_le)) (fun _ => max x (max y t))
    have e := max_lt_iff.mp (v ⟨⟩)
    exact ⟨q,l.trans h,z,e.1,y,a.mono l m,(max_lt_iff.mp e.2).1,
      R.mono le_rfl le_rfl (max_lt_iff.mp e.2).2.le g⟩
  have lower : ∀ {k l z}, l ≤ k → E k z → E l z := by
    rintro k l z le ⟨h,y,m,u,g⟩
    exact ⟨h,y,a.mono le m,u,R.mono le le_rfl le_rfl g⟩
  obtain ⟨b,hb⟩ := ElementName.choose_mono E dense lower
  exact ⟨b,fun k z h => (hb k z h).1,fun k z h => (hb k z h).2⟩

theorem sequence (reg : κ.IsRegular) (gt : ℵ_ 1 < κ) (safe : PosetPreservesRegular K κ)
    (x : Idx κ) :
    ∃ f : Idx (ℵ_ (1 : Ordinal.{u})) → Name K κ, (∀ i, Above x (f i)) ∧
      ∀ i j, i < j → R.Grows (f i) (f j) := by
  have : Nonempty (Name K κ) := ⟨.const K x⟩
  refine exists_recursive_sequence (fun _ => Above x) (fun _ _ => R.Grows) ?_
  intro i f _ _
  obtain ⟨a,h⟩ := exists_name_above safe ((mk_predecessors_lt _ i).trans gt) f
  obtain ⟨b,above,g⟩ := R.step reg x a
  refine ⟨b,above,fun j k u v l r => ?_⟩
  obtain ⟨y,hy,yv,ok⟩ := g k v r
  have uy := h j k u y l hy
  exact ⟨uy.trans yv,R.mono le_rfl uy.le le_rfl ok⟩
end

abbrev Index := Idx (ℵ_ (1 : Ordinal.{u}))

variable {R : Rule K κ} {k l : K} {d : Idx κ} {s : Index.{u} → Name K κ}

/-- No extension of k can make a value of this sequence reach d. -/
def Bounds (s : Index.{u} → Name K κ) (k : K) (d : Idx κ) :=
  ∀ l ≤ k, ∀ i x, (s i).read l x → x < d

def Tight (s : Index.{u} → Name K κ) (k : K) (d : Idx κ) :=
  Bounds s k d ∧ ∀ b < d, ∀ l ≤ k, ∃ p ≤ l, ∃ i x, (s i).read p x ∧ b ≤ x

theorem least (gt : ℵ_ 1 < κ) (safe : PosetPreservesRegular K κ)
    (s : Index.{u} → Name K κ) (k : K) : ∃ l ≤ k, ∃ d, Tight s l d := by
  obtain ⟨a,ha⟩ := exists_name_above safe ((mk_ord_toType _).trans_lt gt) s
  obtain ⟨p,u,b,hb⟩ := a.dense k
  let A := {d | ∃ l ≤ k, Bounds s l d}
  have ne : A.Nonempty := ⟨b,p,u,fun l h i x m => ha i l x b m (a.mono h hb)⟩
  obtain ⟨d,⟨l,e,t⟩,min⟩ := wellFounded_lt.has_min A ne
  refine ⟨l,e,d,t,?_⟩
  intro y yd q hq
  by_contra! no
  exact min y ⟨q,hq.trans e,fun v f i x m => no v f i x m⟩ yd

theorem Tight.gap (t : Tight s k d) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (inc : ∀ i j, i < j → R.Grows (s i) (s j)) : Gap d := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro b bd
    obtain ⟨p,l,i,x,hx,le⟩ := t.2 b bd k le_rfl
    obtain ⟨j,hj⟩ := exists_strict_bound isRegular_aleph_one
      (I := PUnit.{u+1}) (by simp) (fun _ => i)
    obtain ⟨q,g,y,hy⟩ := (s j).dense p
    exact ⟨y,t.1 q (g.trans l) _ _ hy,le.trans_lt
      (inc i j (hj ⟨⟩) _ _ _ ((s i).mono g hx) hy).1⟩
  intro A small low lub
  have : Countable A := small.to_subtype
  let F (p : K) (a : A) := ∀ l ≤ p, l ≤ k → ∃ i x, (s i).read p x ∧ a.val ≤ x
  have dense (p : K) (a : A) : ∃ q ≤ p, F q a := by
    by_cases h : Meet p k
    · obtain ⟨r,l,g⟩ := h
      obtain ⟨q,hq,v⟩ := t.2 _ (low _ a.property) r g
      exact ⟨q,hq.trans l,fun _ _ _ => v⟩
    exact ⟨p,le_rfl,fun _ l g => (h ⟨_,l,g⟩).elim⟩
  have lower : ∀ {p q}, q ≤ p → ∀ a, F p a → F q a := by
    intro p q h a f l e g
    obtain ⟨i,x,m,u⟩ := f l (e.trans h) g
    exact ⟨i,x,(s i).mono h m,u⟩
  obtain ⟨p,l,u⟩ := simultaneous cl F lower dense k
  choose i x read e using fun a => u a p le_rfl l
  have sz : #A < ℵ_ 1 := lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr small.to_subtype)
  obtain ⟨j,hj⟩ := exists_strict_bound isRegular_aleph_one sz i
  obtain ⟨v,hv,y,hy⟩ := (s j).dense p
  apply (t.1 v (hv.trans l) j y hy).not_ge
  exact lub.2 fun a ha => (e ⟨a,ha⟩).trans
    (inc _ _ (hj ⟨a,ha⟩) _ _ _ ((s _).mono hv (read ⟨a,ha⟩)) hy).1.le

theorem Tight.high (t : Tight s k d) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (inc : ∀ i j, i < j → R.Grows (s i) (s j)) : R.High k d := by
  refine ⟨t.gap cl inc,?_⟩
  intro b l p u
  obtain ⟨q,v,i,x,hx,h⟩ := t.2 b l p u
  obtain ⟨j,hj⟩ := exists_strict_bound isRegular_aleph_one
    (I := PUnit.{u+1}) (by simp) (fun _ => i)
  obtain ⟨r,e,y,m⟩ := (s j).dense q
  exact ⟨r,e.trans v,R.mono le_rfl h (t.1 _ (e.trans (v.trans u)) _ _ m).le
    (inc i j (hj ⟨⟩) _ _ _ ((s i).mono e hx) m).2⟩

theorem high_dense (R : Rule K κ) (reg : κ.IsRegular) (gt : ℵ_ 1 < κ)
    (safe : PosetPreservesRegular K κ) (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K)
    (k : K) (x : Idx κ) : ∃ l ≤ k, ∃ d, x < d ∧ R.High l d := by
  obtain ⟨s,v,g⟩ := R.sequence reg gt safe x
  obtain ⟨l,h,d,t⟩ := least gt safe s k
  have : Nonempty Index.{u} := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (aleph0_pos.trans aleph0_lt_aleph_one).ne')
  let i := Classical.arbitrary Index.{u}
  obtain ⟨q,b,y,a⟩ := (s i).dense l
  exact ⟨l,h,d,(v _ _ _ a).trans (t.1 _ b _ _ a),t.high cl g⟩

end Rule

variable {i j γ : I} {k l : K} {x y d : Idx κ} {R : Rule K κ}

def Prior (C : Series D) (i : I) (n : Name K κ) :=
  ∀ k x, n.read k x → n.read (C.part i k) x

namespace Rule
def Localized (R : Rule K κ) (C : Series D) (i : I) :=
  ∀ k x y, R.good k x y → R.good (C.part i k) x y

/-- Any extension below the shorter prefix can be tested after
reattaching the tail. Hence closure at k implies closure at its prefix. -/
theorem High.prior (h : R.High k d) (e : R.Localized C i) :
    R.High (C.part i k) d := by
  refine ⟨h.1,fun b l p u => ?_⟩
  obtain ⟨a,t,_,_⟩ := C.law i k (C.part i p) (C.narrow le_rfl _)
    ((C.mono i u).trans_eq (C.narrow le_rfl _))
  obtain ⟨q,v,g⟩ := h.2 _ l _ t
  have le := (C.mono i v).trans_eq a
  obtain ⟨_,w,z,_⟩ := C.law i p (C.part i q) (C.narrow le_rfl _) le
  exact ⟨_,w,R.mono z le_rfl le_rfl (e _ _ _ g)⟩

theorem prior_name (reg : κ.IsRegular) (gt : ℵ_ 1 < κ) (safe : PosetPreservesRegular K κ)
    (cl : IsLtClosed (ℵ_ (1 : Ordinal.{u})) K) (e : R.Localized C i) (x : Idx κ) :
    ∃ n : Name K κ, Prior C i n ∧ ∀ k d, n.read k d → x < d ∧ R.High k d := by
  let P := {k : K // C.part i k = k}
  let A (p : P) (d : Idx κ) := x < d ∧ R.High p.val d
  have density (p : P) : ∃ q ≤ p, ∃ d, A q d := by
    obtain ⟨l,h,d,u,v⟩ := R.high_dense reg gt safe cl p.val x
    exact ⟨⟨_,C.narrow (i := i) le_rfl l⟩,(C.mono i h).trans_eq p.property,d,u,v.prior e⟩
  have lower : ∀ {p q x}, q ≤ p → A p x → A q x :=
    fun l h => ⟨h.1,h.2.mono l⟩
  obtain ⟨m,h⟩ := ElementName.choose_mono A density lower
  let cut (k) : P := ⟨_,C.narrow (i := i) le_rfl k⟩
  let n : Name K κ := {
    read k d := m.read (cut k) d
    mono := fun l => m.mono (C.mono i l)
    unique := fun a b => m.unique a b
    dense k := by
      obtain ⟨p,hp,d,b⟩ := m.dense (cut k)
      obtain ⟨a,l,_⟩ := C.law i k p.val p.property hp
      exact ⟨_,l,d,m.mono (show cut _ ≤ p from a.le) b⟩ }
  refine ⟨n,fun k d a => m.mono (show cut (C.part i k) ≤ cut k from
    (C.narrow le_rfl k).le) a,fun k d a => ?_⟩
  obtain ⟨u,v⟩ := h (cut k) d a
  exact ⟨u,v.mono (C.thin i k)⟩

end Rule

section
variable {A E : Type u}

theorem small_union (hi : κ.IsInaccessible) {s t : Set A} (a : #s < κ) (b : #t < κ) :
    #(s ∪ t : Set A) < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt hi.aleph0_lt.le a b)

theorem small_sets (hi : κ.IsInaccessible) {s : Set A} (a : #s < κ) :
    #(𝒫 s) < κ := by
  rw [mk_powerset]
  exact hi.isStrongLimit.isStrongPrelimit a

theorem small_pairs (hi : κ.IsInaccessible) {s : Set A} {t : Set E}
    (a : #s < κ) (b : #t < κ) : #(s ×ˢ t) < κ := by
  rw [(Equiv.Set.prod _ _).cardinal_eq]
  exact prod_small hi.aleph0_lt.le a b

theorem small_lists (hi : κ.IsInaccessible) {s : Set A} (a : #s < κ) : #(ℕ → s) < κ := by
  rw [mk_arrow,mk_nat,lift_aleph0,lift_uzero]
  have small := mk_pi_lt (β := fun _ : ULift.{u} ℕ => ↥s) hi (by
    simpa using hi.aleph0_lt) (fun _ => a)
  simpa [mk_arrow] using small

theorem small_segment (reg : κ.IsRegular) (b : Idx κ) : #(Iic b) < κ := by
  rw [show Iic b = insert b (Iio b) from by ext; simp [le_iff_eq_or_lt]]
  exact mk_insert_le.trans_lt (add_lt_of_lt reg.aleph0_le (mk_predecessors_lt _ _)
    (one_lt_aleph0.trans_le reg.aleph0_le))

/-- A countable set of inputs strictly below d has a common bound
strictly below d, with room to take one more step. -/
theorem Gap.room (h : Gap d) {s : Set (Idx κ)} (sm : s.Countable)
    (sub : ∀ a ∈ s, a < d) :
    ∃ b < d, ∀ a ∈ s, a < b := by
  by_contra! bad
  apply h.1 s sm sub
  refine ⟨fun a ha => (sub _ ha).le,fun a ha => le_of_not_gt fun l => ?_⟩
  obtain ⟨t,td,u⟩ := h.2 _ l
  obtain ⟨b,bm,ge⟩ := bad t td
  exact (u.trans_le ge).not_ge (ha bm)
end

variable {A : Type u}

/-- Each possible value can be made permanent. If each of fewer
than κ sets can separately be bounded after strengthening, then one
strengthening and one ordinal bound work for all of them. -/
theorem uniform (safe : PosetPreservesRegular K κ) (few : #A < κ)
    (s : A → K → Set (Idx κ))
    (mono : ∀ a, ∀ {k l}, l ≤ k → s a l ⊆ s a k)
    (keep : ∀ a k y, y ∈ s a k → ∃ l ≤ k, ∀ t ≤ l, y ∈ s a t)
    (bound : ∀ a k, ∃ l ≤ k, ∃ d, ∀ y ∈ s a l, y < d)
    (k : K) : ∃ l ≤ k, ∃ d, ∀ a, ∀ y ∈ s a l, y < d := by
  choose n hn using fun a => ElementName.choose_mono
    (fun k d => ∀ y ∈ s a k, y < d) (bound a)
    (fun h p y m => p y (mono a h m))
  obtain ⟨m,hm⟩ := exists_name_above safe few n
  obtain ⟨l,le,d,u⟩ := m.dense k
  refine ⟨l,le,d,fun a y h => ?_⟩
  obtain ⟨t,v,ht⟩ := keep a l y h
  obtain ⟨r,w,e,q⟩ := (n a).dense t
  exact (hn a r e q y (ht r w)).trans (hm a r e d q (m.mono (w.trans v) u))

theorem union_size_bound (reg : κ.IsRegular) {s : Set (Idx κ)} (size : #s < κ) :
    ∃ d, ∀ y ∈ s, y < d := by
  obtain ⟨d,h⟩ := exists_strict_bound reg size Subtype.val
  exact ⟨d,fun y hy => h ⟨y,hy⟩⟩

end BAOmega2.Ranks
