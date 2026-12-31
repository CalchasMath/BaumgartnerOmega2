module

public import BAOmega2.Ground
public import BAOmega2.Master

@[expose] public section

/-! # Coherence of the copied coordinates -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Echo
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation Network Row Ground Ground.Key
variable {κ : Cardinal.{u}} {I : Type u} [LinearOrder I] {l : Band κ} {i j : I} {n k : Key κ I}

structure Strip (κ : Cardinal.{u}) (I : Type u) where
  band : Band κ
  cols : Set I
  bound : #cols ≤ #band.Value
  decode : band.Value → Entry κ

namespace Strip
variable (s : Strip κ I) (f : I → s.band.Label)

def old := within s.band.lo s.cols
def hist := History.ofSet s.cols s.bound f
def addr (i) := slot s.band (s.hist f i) (f i)
def seen := s.old ∪ (Key.top '' s.cols)
def keys := s.old ∪ (s.addr f '' s.cols)

def image : Key κ I → Key κ I
  | .top i => s.addr f i
  | n => n

omit [LinearOrder I] in
theorem small : #s.cols < κ := s.bound.trans_lt (mk_predecessors_lt _ _)

theorem inj : Injective (s.addr f) := by
  intro i j h
  let col : Key κ I → Option I
    | .slot _ g _ => some g.col
    | _ => none
  exact Option.some.inj (congrArg col h)

theorem disjoint (i) : s.addr f i ∉ s.old :=
  fun e => (s.band.lower.not_gt e.1)

theorem lower : s.keys f ⊆ Key.back κ I := by
  rintro n (h|⟨_,_,rfl⟩)
  · exact inside h
  exact trivial

variable {s f}

theorem identity (e : n ∈ Key.back κ I) : s.image f n = n := by
  cases n with
  | top _ => exact False.elim e
  | _ => rfl

theorem front : Key.top i ∈ s.seen ↔ i ∈ s.cols := by
  refine ⟨?_,fun m => Or.inr ⟨i,m,rfl⟩⟩
  rintro (h|⟨j,m,e⟩)
  · exact False.elim h
  exact Key.top.inj e ▸ m

theorem sent (f : I → s.band.Label) (m : n ∈ s.seen) : s.image f n ∈ s.keys f := by
  rcases m with a|⟨i,u,rfl⟩
  · rw [identity (inside a)]; exact Or.inl a
  exact Or.inr ⟨i,u,rfl⟩

end Strip

variable {s : Strip κ I} {f g : I → s.band.Label}

namespace Strip
theorem earlier (s : Strip κ I) (f : I → s.band.Label) (i) :
    chain (s.hist f i) = s.addr f '' (s.cols ∩ Iio i) := by
  ext n
  constructor
  · rintro ⟨j,t,h,rfl⟩
    change (if j ∈ s.cols ∧ j < i then some (f j) else none) = some t at h
    split at h
    next u =>
      obtain rfl := Option.some.inj h
      exact ⟨j,u,by rw [hist,History.ofSet_take u.2]; rfl⟩
    contradiction
  rintro ⟨j,⟨a,b⟩,rfl⟩
  refine ⟨j,f j,by simp [hist,History.ofSet,a,show j < i from b],?_⟩
  rw [hist,History.ofSet_take (show j < i from b)]
  rfl

theorem previous (s : Strip κ I) (f : I → s.band.Label) (i) :
    (s.addr f i).mem =
      within s.band.lo (s.hist f i).cols ∪ s.addr f '' (s.cols ∩ Iio i) := by
  rw [← s.earlier f i]
  rfl

theorem through (m : i ∈ s.cols) (f : I → s.band.Label) :
    (s.addr f i).mem =
      within s.band.lo (s.cols ∩ Iic i) ∪ s.addr f '' (s.cols ∩ Iio i) := by
  rw [s.previous, hist,History.ofSet_cols m]

theorem closed (s : Strip κ I) (f : I → s.band.Label) {n : Key κ I} (m : n ∈ s.keys f) :
    n.mem ⊆ s.keys f := by
  rcases m with a|⟨i,b,rfl⟩
  · exact (Key.closed a).trans subset_union_left
  rw [through b]
  exact union_subset_union (Key.monotone le_rfl inter_subset_left) (image_mono inter_subset_left)

theorem edge (m : i ∈ s.cols) (a : j ∈ s.cols) :
    s.addr f j ∈ (s.addr f i).mem ↔ j < i := by
  rw [through m]
  refine ⟨?_,fun h => Or.inr ⟨j,⟨a,h⟩,rfl⟩⟩
  rintro (h|⟨k,u,e⟩)
  · exact (s.disjoint f j (Key.monotone le_rfl inter_subset_left h)).elim
  exact s.inj f e ▸ u.2

theorem old_edge (b : i ∈ s.cols) (a : n ∈ s.old) :
    n ∈ (s.addr f i).mem ↔ n ∈ (Key.top (κ := κ) i).mem := by
  rw [through b]
  have eq : n ∈ within s.band.lo (s.cols ∩ Iic i) ↔ n ∈ (Key.top (κ := κ) i).mem := by
    cases n with
    | levy x _ => exact iff_of_true a trivial
    | top _ => exact False.elim a
    | slot l h t =>
      refine ⟨fun u => (u.2 (Or.inl rfl)).2,fun u => ?_⟩
      exact ⟨a.1,subset_inter a.2 (h.bounded.trans (Iic_subset_Iic.mpr u))⟩
  refine ⟨?_,fun h => Or.inl (eq.mpr h)⟩
  rintro (l|⟨j,_,rfl⟩)
  · exact eq.mp l
  exact (s.disjoint f j a).elim

theorem before (f : I → s.band.Label) (u : n ∈ s.seen) (v : k ∈ s.seen) :
    s.image f k ∈ (s.image f n).mem ↔ k ∈ n.mem := by
  rcases u with a|⟨i,b,rfl⟩
  · rw [identity (inside a)]
    rcases v with d|⟨j,_,rfl⟩
    · rw [identity (inside d)]
    exact iff_of_false (fun h => s.disjoint f _ (Key.closed a h))
      (fun h => False.elim (Key.closed a h))
  rcases v with d|⟨j,c,rfl⟩
  · rw [identity (inside d)]
    exact old_edge b d
  exact edge b c

theorem seg_iff (s : Strip κ I) (f : I → s.band.Label) (i : I) (n : Key κ I) :
    s.image f n ∈ Key.seg i ↔ n ∈ Key.seg i := by
  cases n <;> exact Iff.rfl

variable [WellFoundedLT I] {hi : κ.IsInaccessible}

theorem part (f : I → s.band.Label) (m : n ∈ s.seen) (i : I) :
    s.image f n ∈ (layout hi I).through i ↔ n ∈ MasterRow.past (layout hi I) i := by
  have back : s.image f n ∈ (layout hi I).back := by
    rw [back_eq]; exact s.lower f (sent f m)
  rw [Layout.through,mem_inter_iff,and_iff_right back]
  rcases m with a|⟨j,_,rfl⟩
  · rw [identity (inside a)]
    have ne : n ≠ (layout hi I).node i := by
      intro e
      rw [e] at a
      exact a
    exact (or_iff_right ne).symm
  change j ≤ i ↔ Key.top j = Key.top (κ := κ) i ∨ j < i
  rw [Key.top.injEq,le_iff_eq_or_lt]

variable {p q : Word (shape hi I)}

section
variable (s f)

def entry (p : Word (shape hi I)) (n : Key κ I) : Option ((shape hi I).V n) :=
  match n with
  | .top j => if j ∈ s.cols then (p.get (s.addr f j)).map s.decode else none
  | n => (p.trim s.old).get n

theorem entry_old (p : Word (shape hi I)) (m : n ∈ Key.back κ I) :
    s.entry f p n = (p.trim s.old).get n := by
  cases n with
  | top _ => exact False.elim m
  | _ => rfl

def read (p : Word (shape hi I)) : Word (shape hi I) where
  get := s.entry f p
  small := by
    refine (shape hi I).sub ?_ ((shape hi I).add (p.trim s.old).small
      ((layout hi I).allowed _ s.small))
    intro n h
    cases n with
    | top j => exact Or.inr ⟨j,by_contra fun m => h (ite_eq_right m),rfl⟩
    | _ => exact Or.inl h

variable {s f}

theorem old_get (f : I → s.band.Label) (p : Word (shape hi I)) (u : n ∈ s.old) :
    (s.read f p).get n = p.get n :=
  (s.entry_old f p (inside u)).trans (Word.get_trim u _)

theorem new_get (f : I → s.band.Label) (p : Word (shape hi I)) (m : i ∈ s.cols) :
    (s.read f p).get (.top i) = (p.get (s.addr f i)).map s.decode :=
  ite_eq_left m

theorem absent (f : I → s.band.Label) (p : Word (shape hi I)) (m : n ∉ s.seen) :
    (s.read f p).get n = none := by
  have out : n ∉ s.old := fun h => m (Or.inl h)
  cases n with
  | top i => exact ite_eq_right (fun a => m (front.mpr a))
  | _ => exact Word.get_out out _

theorem covers (s : Strip κ I) (f : I → s.band.Label) (p : Word (shape hi I)) :
    s.keys f ∩ p.supp ⊆ s.image f '' (s.read f p).supp := by
  rintro n ⟨a|⟨i,b,rfl⟩,m⟩
  · exact ⟨n,fun e => m ((old_get f p a).symm.trans e),identity (inside a)⟩
  refine ⟨.top i,fun e => m ?_,rfl⟩
  rw [new_get f p b] at e
  exact Option.map_eq_none_iff.mp e
end

section
variable {A B : Set (Key κ I)}

theorem cuts (e : ∀ n ∈ s.seen, s.image f n ∈ B ↔ n ∈ A)
    (p : Word (shape hi I)) : s.read f (p.trim B) = (s.read f p).trim A := by
  apply Word.ext
  funext n
  by_cases v : n ∈ s.seen
  · have m := e n v
    rcases v with u|⟨i,a,rfl⟩
    · rw [identity (inside u)] at m
      rw [old_get _ _ u]
      by_cases d : n ∈ A
      · rw [Word.get_trim d,old_get _ _ u,Word.get_trim (m.mpr d)]
      rw [Word.get_out d,Word.get_out (mt m.mp d)]
    change s.addr f i ∈ B ↔ _ at m
    rw [new_get _ _ a]
    by_cases d : Key.top i ∈ A
    · rw [Word.get_trim d,new_get _ _ a,Word.get_trim (m.mpr d)]
    rw [Word.get_out d,Word.get_out (mt m.mp d)]
    rfl
  rw [absent _ _ v]
  by_cases m : n ∈ A
  · rw [Word.get_trim m,absent _ _ v]
  rw [Word.get_out m]

theorem depends (s : Strip κ I) (f : I → s.band.Label) (p : Word (shape hi I)) :
    s.read f (p.trim (s.keys f)) = s.read f p := by
  rw [cuts (A := Set.univ) (fun n m => iff_of_true (sent f m) (mem_univ n))]
  exact Word.supported.mpr (subset_univ _)

theorem old_mem (e : n ∈ s.old) (f : I → s.band.Label) (p : Word (shape hi I)) :
    (s.read f p).trim n.mem = p.trim n.mem := by
  apply Word.ext
  funext k
  by_cases a : k ∈ n.mem
  · rw [Word.get_trim a,Word.get_trim a,old_get f _ (Key.closed e a)]
  rw [Word.get_out a,Word.get_out a]

theorem pre (a : i ∈ s.cols) (f : I → s.band.Label) (p : Word (shape hi I)) :
    s.read f (p.trim (s.addr f i).mem) = (s.read f p).trim (Key.pre i) :=
  cuts (fun _ v => before f (front.mpr a) v) _
end

def Fits (s : Strip κ I) (p : Word (shape hi I)) :=
  p.supp ⊆ s.seen ∧ #p.supp < s.band.cap ∧
    ∀ i e, p.get (.top i) = some e → e ∈ range s.decode

theorem encode (a : s.Fits p) :
    ∃ y : I → Option s.band.Value, ∀ i, (y i).map s.decode = p.get (.top i) := by
  have b (i : I) : ∃ x : Option s.band.Value, x.map s.decode = p.get (.top i) := by
    cases e : p.get (.top i) with
    | none => exact ⟨none,rfl⟩
    | some z =>
      obtain ⟨v,m⟩ := a.2.2 i _ e
      exact ⟨some v,congrArg some m⟩
  exact Classical.axiomOfChoice b

def put (s : Strip κ I) (f : I → s.band.Label) (p : Word (shape hi I))
    (y : I → Option s.band.Value) (n : Key κ I) : Option ((shape hi I).V n) :=
  if m : n ∈ range (s.addr f) then
    m.choose_spec ▸ (show Option ((shape hi I).V (s.addr f m.choose)) from y m.choose)
  else p.get n

theorem put_addr (s : Strip κ I) (f : I → s.band.Label) (p : Word (shape hi I))
    (y : I → Option s.band.Value) (i) : s.put f p y (s.addr f i) = y i := by
  have m : s.addr f i ∈ range (s.addr f) := mem_range_self i
  rw [put,dite_eq_left m]
  have b (j) (e : s.addr f j = s.addr f i) :
      (e ▸ (show Option ((shape hi I).V (s.addr f j)) from y j) :
        Option ((shape hi I).V (s.addr f i))) = y i := by
    have eq := s.inj f e
    subst j
    rfl
  exact b _ m.choose_spec

theorem write (f : I → s.band.Label) (a : s.Fits p) : ∃ q, s.read f q = p := by
  obtain ⟨y,e⟩ := encode a
  let A := (Key.top (κ := κ)) ⁻¹' p.supp
  have small : #A < s.band.cap := (mk_preimage_of_injective _ _
    (show Injective (Key.top (κ := κ) (I := I)) from fun _ _ h => Key.top.inj h)).trans_lt a.2.1
  have b : Allowed (s.addr f '' A) :=
    Allowed.of_small (r := .row s.band) hi
      (by rintro _ ⟨_,_,rfl⟩; rfl) (mk_image_le.trans_lt small)
  have sub : {n | s.put f p y n ≠ none} ⊆ p.supp ∪ (s.addr f '' A) := by
    intro n m
    by_cases u : n ∈ range (s.addr f)
    · obtain ⟨i,rfl⟩ := u
      refine Or.inr ⟨i,fun d => m ?_,rfl⟩
      exact (s.put_addr f p y i).trans (Option.map_eq_none_iff.mp ((e i).trans d))
    exact Or.inl fun h => m ((dite_eq_right u).trans h)
  let q : Word (shape hi I) := ⟨_,Allowed.sub sub (Allowed.add hi p.small b)⟩
  refine ⟨q,?_⟩
  apply Word.ext
  funext n
  by_cases m : n ∈ s.seen
  · rcases m with u|⟨i,h,rfl⟩
    · have out : n ∉ range (s.addr f) := by
        rintro ⟨i,rfl⟩
        exact s.disjoint f i u
      exact (old_get f q u).trans (dite_eq_right out)
    exact (new_get f q h).trans ((congrArg (Option.map s.decode) (s.put_addr f p y i)).trans (e i))
  exact (absent f q m).trans (not_not.mp fun e => m (a.1 e)).symm

/-- Closure of the visible alphabet under the common countable
lower-bound operation for top entries. -/
def Complete (s : Strip κ I) :=
  ∀ a : ℕ → Option s.band.Value, ∃ x : Option s.band.Value, ∀ v : Test κ,
    v.cell.Down (fun n => (a n).map s.decode) →
      v.cell.Greatest (fun n => (a n).map s.decode) (x.map s.decode)

theorem pull_id {V : Type u} (R : Cell V) : R.pull id = R := by
  cases R with
  | mk l a b d e =>
    unfold Cell.pull
    rw [Cell.mk.injEq]
    funext x y
    cases x <;> cases y <;> rfl

section
variable (D : Prepare.Codes (layout hi I))

def action (c : s.Complete) (f : I → s.band.Label) (i : I) :
    Action (Word (shape hi I)) s.band.Value where
  test v := ((Ground.order D).cell (Key.top i) (s.read f v)).pull s.decode
  uniform a := by
    obtain ⟨x,h⟩ := c a
    refine ⟨x,fun v d => ?_⟩
    let u := (s.read f v).trim (Key.pre i)
    have eq : (Ground.order D).cell (Key.top i) (s.read f v) =
        (D.eval (Ground.order D) i u).cell := by
      change (D.which hi (fun n _ => Ground.lower hi n) ((layout hi I).node i)
        ((Ground.order D).prior _)).test _ = _
      rw [D.top]
      exact pull_id _
    change (((Ground.order D).cell (Key.top i) (s.read f v)).pull s.decode).Down a at d
    change (((Ground.order D).cell (Key.top i) (s.read f v)).pull s.decode).Greatest a x
    rw [eq] at d ⊢
    have b := h _ d
    exact ⟨b.1,fun y l => b.2 (y.map s.decode) l⟩
end

def SameBefore (f g : I → s.band.Label) (i : I) :=
  ∀ j, j < i → f j = g j

omit [WellFoundedLT I] in
theorem history (u : s.SameBefore f g i) : s.hist f i = s.hist g i := by
  refine History.ext rfl ?_
  funext j
  by_cases a : j < i
  · simp [hist,History.ofSet,u _ a]
  simp [hist,History.ofSet,a]

theorem read_before (u : s.SameBefore f g i) (p : Word (shape hi I)) :
    (s.read f p).trim (Key.pre i) = (s.read g p).trim (Key.pre i) := by
  apply Word.ext
  funext n
  by_cases a : n ∈ Key.pre i
  · rw [Word.get_trim a,Word.get_trim a]
    cases n with
    | levy _ _ => rfl
    | slot _ _ _ => rfl
    | top j =>
      have eq : (show Option s.band.Value from p.get (s.addr f j)) = p.get (s.addr g j) := by
        have v : s.SameBefore f g j := fun k l => u k (l.trans a)
        unfold addr
        rw [history v,u _ a]
      change (if j ∈ s.cols then (p.get (s.addr f j)).map s.decode else none) =
        (if j ∈ s.cols then (p.get (s.addr g j)).map s.decode else none)
      exact congrArg (fun x : Option s.band.Value => if j ∈ s.cols then x.map s.decode else none) eq
  rw [Word.get_out a,Word.get_out a]

section
variable (D : Prepare.Codes (layout hi I))

def Good (s : Strip κ I) (D : Prepare.Codes (layout hi I)) (f : I → s.band.Label) (i : I) :=
  i ∈ s.cols → ∀ p, (Ground.order D).cell (s.addr f i) p =
    ((Ground.order D).cell (Key.top i) (s.read f p)).pull s.decode

theorem next (c : s.Complete) (f : I → s.band.Label) (i : I) :
    ∃ t, ∀ g, s.SameBefore f g i → g i = t → s.Good D g i := by
  obtain ⟨t,e⟩ := Ground.realizes D (s.hist f i) (action D c f i)
  refine ⟨t,fun g b z m p => ?_⟩
  have a : (Ground.order D).cell (s.addr g i) p =
      (Ground.order D).cell (slot s.band (s.hist f i) t) p := by
    unfold addr
    rw [← history b,z]
  refine a.trans ((e p).trans ?_)
  change ((Ground.order D).cell (Key.top i) (s.read f (p.trim (s.addr f i).mem))).pull
    s.decode = _
  rw [pre m,read_before b]
  exact congrArg (fun q => ((Ground.order D).eval (Key.top i)
    ((Ground.order D).prior (Key.top i)) q).pull s.decode)
    (Word.restrict_left (A := Key.pre i) Subset.rfl (s.read g p))

theorem labels (c : s.Complete) : ∃ f, ∀ i, s.Good D f i := by
  let P (i : I) (f : Iio i → s.band.Label) (t : s.band.Label) :=
    ∀ g : I → s.band.Label, (∀ j : Iio i, f j = g j) → g i = t → s.Good D g i
  have step (i : I) (f : Iio i → s.band.Label) : ∃ t, P i f t := by
    let w (j : I) := if m : j < i then f ⟨j,m⟩ else Classical.arbitrary s.band.Label
    obtain ⟨t,u⟩ := next D c w i
    exact ⟨t,fun g v => u g (fun j a => (dite_eq_left a).trans (v ⟨_,a⟩))⟩
  obtain ⟨f,h⟩ := exists_recursion (Y := fun _ => s.band.Label) P (fun i f _ => step i f)
  exact ⟨f,fun i => h i f (fun _ => rfl) rfl⟩
end

variable {D : Prepare.Codes (layout hi I)}

theorem agrees (h : ∀ i, s.Good D f i) (u : n ∈ s.seen) (v p q : Word (shape hi I)) :
    ((Ground.order D).cell (s.image f n) v).le (p.get (s.image f n)) (q.get (s.image f n)) ↔
    ((Ground.order D).cell n (s.read f v)).le ((s.read f p).get n) ((s.read f q).get n) := by
  rcases u with a|⟨i,b,rfl⟩
  · rw [identity (inside a),old_get f p a,old_get f q a]
    have e : (Ground.order D).cell n (s.read f v) = (Ground.order D).cell n v :=
      congrArg ((Ground.order D).eval n ((Ground.order D).prior n)) (old_mem a f v)
    rw [e]
  change ((Ground.order D).cell (s.addr f i) v).le _ _ ↔ _
  rw [h i b v,new_get f p b,new_get f q b]
  rfl

theorem few_old (s : Strip κ I) (p : Word (shape hi I)) :
    #(s.old ∩ p.supp : Set (Key κ I)) < s.band.cap := by
  let A := s.old ∩ p.supp
  have u : Allowed A := Allowed.sub inter_subset_right p.small
  have small (r : Key.level '' A) : #(slice A r.val) < s.band.cap := by
    obtain ⟨r,n,⟨h,_⟩,rfl⟩ := r
    cases n with
    | levy _ _ =>
      exact (u.size _).trans (show ℵ_ 1 < #(Iio s.band.lo) by
        simpa using s.band.low.isSuccLimit.succ_lt s.band.low.aleph0_lt)
    | slot a _ _ =>
      exact (u.size _).trans_le (mk_le_mk_of_subset
        (Iio_subset_Iio (a.lower.trans h.1.le)))
    | top _ => exact False.elim h
  have sub : A ⊆ ⋃ r : Key.level '' A, slice A r.val := by
    intro k m
    exact mem_iUnion.mpr ⟨⟨_,mem_image_of_mem _ m⟩,m,rfl⟩
  exact (mk_le_mk_of_subset sub).trans_lt (Ranks.small_many s.band.low.isRegular
    (u.count.le_aleph0.trans_lt s.band.low.aleph0_lt) small)

theorem few (s : Strip κ I) (f : I → s.band.Label) (p : Word (shape hi I)) :
    #(s.read f p).supp < s.band.cap := by
  let A := {i | (s.read f p).get (.top i) ≠ none}
  have sub : s.addr f '' A ⊆ slice p.supp (.row s.band) := by
    rintro n ⟨j,m,rfl⟩
    have u : j ∈ s.cols := by
      by_contra a
      exact m (absent f p (mt front.mp a))
    exact ⟨fun e => m ((new_get f p u).trans (by rw [e]; rfl)),rfl⟩
  have size : #A < s.band.cap := by
    rw [← mk_image_eq_of_injOn _ _ (s.inj f).injOn]
    exact (mk_le_mk_of_subset sub).trans_lt ((show Allowed p.supp from p.small).size _)
  have a : (s.read f p).supp ⊆ (s.old ∩ p.supp) ∪ Key.top '' A := by
    intro n m
    have seen : n ∈ s.seen := by_contra fun h => m (absent _ _ h)
    rcases seen with b|⟨i,_,rfl⟩
    · exact Or.inl ⟨b,fun e => m ((old_get f p b).trans e)⟩
    exact Or.inr ⟨i,m,rfl⟩
  exact (mk_le_mk_of_subset a).trans_lt
    (Ranks.small_union s.band.low (s.few_old p) (mk_image_le.trans_lt size))

end Strip

end BAOmega2.Echo
