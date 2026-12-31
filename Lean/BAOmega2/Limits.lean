module

public import BAOmega2.Counting

@[expose] public section

/-! # Termination of the least-height procedure and the cutoff at a limit -/

noncomputable section
open scoped Classical
universe u v w z

namespace BAOmega2
open Set

section
variable {S : Type u} {E : Type v}

private theorem countableHull (roots : Set E) (h : roots.Countable)
    (f : E → Set E) (hf : ∀ x, (f x).Countable) :
    ∃ Z : Set E, Z.Countable ∧ roots ⊆ Z ∧ ∀ x ∈ Z, f x ⊆ Z := by
  let gen : ℕ → Set E := Nat.rec roots (fun _ Y => ⋃ x ∈ Y, f x)
  have small (n : ℕ) : (gen n).Countable := by
    induction n with
    | zero => exact h
    | succ n ih => exact ih.biUnion (fun x _ => hf x)
  refine ⟨⋃ n, gen n, countable_iUnion small, subset_iUnion gen 0, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact fun _ he => subset_iUnion gen (n+1) (mem_biUnion hn he)

/-- A countable chain with no final state. -/
structure OpenChain (r : S → S → Prop) (A : Set S) : Prop where
  chain : IsChain r A
  nonempty : A.Nonempty
  countable : A.Countable
  later : ∀ a ∈ A, ∃ b ∈ A, r a b

/-- A proposed space of counterexamples is empty if moves can always be made
and unions at countable limits remain counterexamples. The relation `r` points
from earlier to later states. -/
theorem noInfiniteRun (r : S → S → Prop) (L U : S → Set E)
    (tr : ∀ ⦃s t w⦄, r s t → r t w → r s w)
    (small : ∀ s, (L s).Countable)
    (mono : ∀ ⦃s t⦄, r s t → U s ⊆ U t)
    (move : ∀ s, ∃ t e, r s t ∧ e ∈ L s ∧ e ∉ U s ∧ e ∈ U t)
    (lim : ∀ A, OpenChain r A → ∃ b, (∀ a ∈ A, r a b) ∧ L b ⊆ ⋃ a ∈ A, L a)
    (root : S) : False := by
  choose step edge hs using move
  -- At a successor take the last state. At a limit use exactly the union hypothesis.
  have upper {A : Set S} (chain : IsChain r A) (count : A.Countable) :
      ∃ b, (∀ a ∈ A, a = b ∨ r a b) ∧ L b ⊆ L root ∪ ⋃ a ∈ A, L a := by
    rcases A.eq_empty_or_nonempty with h|ne
    · exact ⟨root,by simp [h],subset_union_left⟩
    by_cases h : ∀ a ∈ A, ∃ b ∈ A, r a b
    · obtain ⟨b,u,l⟩ := lim A ⟨chain,ne,count,h⟩
      exact ⟨b,fun a ha => Or.inr (u a ha),l.trans subset_union_right⟩
    push Not at h
    obtain ⟨b,hb,k⟩ := h
    exact ⟨b,fun a ha => or_iff_not_imp_left.mpr fun n =>
      (chain ha hb n).resolve_right (k _ ha),fun _ hx => Or.inr (mem_biUnion hb hx)⟩
  -- Run ω₁ moves. Every edge used at a stage comes from the root or a previous move.
  have : Nonempty S := ⟨root⟩
  let P (i : OmegaOne.{0}) (f : Iio i → S) (b : S) :=
    (∀ j, r (step (f j)) (step b) ∧ U (step (f j)) ⊆ U b) ∧
    L b ⊆ L root ∪ ⋃ a ∈ range (step ∘ f), L a
  have go (i) (f : Iio i → S)
      (ih : ∀ j : Iio i, P j (fun k => f ⟨k,k.2.trans j.2⟩) (f j)) : ∃ b, P i f b := by
    have chain : IsChain r (range (step ∘ f)) := by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ n
      rcases lt_or_gt_of_ne (ne_of_apply_ne _ n) with l|l
      · exact Or.inl ((ih b).1 ⟨a,l⟩).1
      · exact Or.inr ((ih a).1 ⟨b,l⟩).1
    have : Countable (Iio i) := ((Bounds.initialCountable i).mono Iio_subset_Iic_self).to_subtype
    obtain ⟨b,u,l⟩ := upper chain (countable_range _)
    refine ⟨b,fun j => ?_,l⟩
    rcases u _ (mem_range_self j) with e|e
    · subst b
      exact ⟨(hs _).1,Subset.rfl⟩
    exact ⟨tr e (hs _).1,mono e⟩
  obtain ⟨f,h⟩ := TreeProperty.exists_recursion (I := OmegaOne.{0}) (Y := fun _ => S) P go
  let e := edge ∘ f
  have diff (i j) (l : i < j) : e i ≠ e j := by
    have m : e i ∈ U (f j) := ((h j).1 ⟨i,l⟩).2 (hs _).2.2.2
    exact fun eq => (hs (f j)).2.2.1 (show e j ∈ U (f j) from eq ▸ m)
  have inj : Function.Injective e := fun i j eq => by_contra fun n =>
    (lt_or_gt_of_ne n).elim (fun l => diff _ _ l eq) (fun l => diff _ _ l eq.symm)
  have : Uncountable OmegaOne.{0} := Cardinal.aleph0_lt_mk_iff.mp
    (Cardinal.aleph0_lt_aleph_one.trans_eq mk_one.symm)
  -- Each consumed edge sponsors the countably many entries of just one move.
  let children (x) := L (step (f (Function.invFun e x)))
  obtain ⟨Z,ct,start,closed⟩ := countableHull _ (small root) children (fun _ => small _)
  have mem (i) : e i ∈ Z := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases (h i).2 (hs (f i)).2.1 with m|m
      · exact start m
      obtain ⟨_,⟨j,rfl⟩,m⟩ := mem_iUnion₂.mp m
      apply closed _ (ih j j.2)
      unfold children
      rw [Function.leftInverse_invFun inj]
      exact m
  have count : (Set.univ : Set OmegaOne.{0}).Countable :=
    (ct.preimage inj).mono fun i _ => mem i
  exact not_countable (countable_univ_iff.mp count)
end

section
variable {I : Type u} {E : Type v} {R : Type w} [LinearOrder I] [LinearOrder R]

/-- The ranks used in the proof. The cofinality requirement is stated in
the exact form needed for countable limits. -/
structure HeightData (I : Type u) (E : Type v) (R : Type w) [LinearOrder R] where
  col : E → I
  first : E → R
  height : E → R
  bad : I → R
  above : ∀ e, first e < height e
  gap : ∀ e (D : Set R), D.Countable → (∀ d ∈ D, d < height e) → ¬ IsLUB D (height e)

/-- Data visible to the countable procedure. -/
structure View (I : Type u) (E : Type v) (R : Type w) where
  lower : Set E
  upper : Set E
  track : Set I
  cut : I
  bound : R

namespace HeightData
variable (D : HeightData I E R) (s t : View I E R)

/-- Pending entries occur in tracked columns at or above the cutoff. -/
def Pending (e : E) : Prop :=
  e ∈ s.lower ∧ e ∉ s.upper ∧ D.col e ∈ s.track ∧ s.cut ≤ D.col e

/-- Numerical part of the invariant of the compatibility proof. -/
def Safe : Prop :=
  (∀ i ∈ s.track, D.bad i ≤ s.bound) ∧
  ∀ e, D.Pending s e → D.bad (D.col e) ≤ D.first e ∧ s.bound < D.height e

/-- The part of a move that persists across any nonempty string of moves. -/
structure Later : Prop where
  growth : s.bound < t.bound
  lower : s.lower ⊆ t.lower
  upper : s.upper ⊆ t.upper
  track : s.track ⊆ t.track
  capture : ∀ e ∈ s.lower, D.col e ∈ s.track → D.first e < t.bound →
    e ∈ t.upper ∨ t.cut ≤ D.col e

variable {D s t}

theorem Later.trans {z : View I E R} (a : D.Later s t) (b : D.Later t z) :
    D.Later s z :=
  ⟨a.growth.trans b.growth, a.lower.trans b.lower, a.upper.trans b.upper,
    a.track.trans b.track, fun e he hi => b.capture e (a.lower he) (a.track hi)⟩

/-- The new active part of the stems after a step lies below the new cut.
The processed group is exactly the old pending entries of least height. -/
structure Move (D : HeightData I E R) (s t : View I E R) (e : E) : Prop where
  pending : D.Pending s e
  least : ∀ f, D.Pending s f → D.height e ≤ D.height f
  increase : s.lower ⊆ t.lower
  kept : s.upper ⊆ t.upper
  tracks : s.track ⊆ t.track
  cutoff : t.cut = D.col e
  threshold : t.bound = D.height e
  sameLower : ∀ f ∈ t.lower, t.cut ≤ D.col f → f ∈ s.lower
  sameTrack : ∀ i ∈ t.track, t.cut ≤ i → i ∈ s.track
  group : ∀ f, D.Pending s f → D.height f = D.height e → f ∈ t.upper
  earlier : ∀ f ∈ s.lower, D.col f ∈ s.track → D.col f < t.cut →
    D.first f < D.height e → f ∈ t.upper
  newBounds : ∀ i ∈ t.track, i < t.cut → D.bad i ≤ D.height e

variable {e : E}

theorem Move.later (a : D.Move s t e) (hs : D.Safe s) : D.Later s t := by
  refine ⟨a.threshold.symm ▸ (hs.2 e a.pending).2, a.increase, a.kept, a.tracks, ?_⟩
  intro f hf hi hx
  rcases lt_or_ge (D.col f) t.cut with h | h
  · exact .inl (a.earlier f hf hi h (a.threshold ▸ hx))
  · exact .inr h

theorem Move.safe (a : D.Move s t e) (hs : D.Safe s) : D.Safe t := by
  constructor
  · intro i hi
    rcases lt_or_ge i t.cut with h | h
    · exact (a.newBounds i hi h).trans a.threshold.ge
    · exact (hs.1 i (a.sameTrack i hi h)).trans (a.later hs).growth.le
  · rintro f ⟨hl, hu, hi, hc⟩
    have old : D.Pending s f := ⟨a.sameLower f hl hc, fun h => hu (a.kept h),
      a.sameTrack _ hi hc, a.pending.2.2.2.trans (a.cutoff ▸ hc)⟩
    refine ⟨(hs.2 f old).1, ?_⟩
    rw [a.threshold]
    exact lt_of_le_of_ne (a.least f old) fun eq => hu (a.group f old eq.symm)

/-- Only union data and a supremum are needed at a limit. -/
structure UnionView (A : Set (View I E R)) (z : View I E R) : Prop where
  lower : z.lower = ⋃ a ∈ A, a.lower
  upper : z.upper = ⋃ a ∈ A, a.upper
  track : z.track = ⋃ a ∈ A, a.track
  bound : IsLUB (View.bound '' A) z.bound

variable {A : Set (View I E R)} {z : View I E R}

theorem UnionView.later (ha : OpenChain D.Later A) (u : UnionView A z)
    (hc : ∀ i, z.cut ≤ i) (hs : s ∈ A) : D.Later s z := by
  obtain ⟨t, ht, hst⟩ := ha.later s hs
  refine ⟨hst.growth.trans_le (u.bound.1 (mem_image_of_mem _ ht)), ?_, ?_, ?_,
    fun _ _ _ _ => Or.inr (hc _)⟩
  · rw [u.lower]; exact fun _ hh => mem_biUnion hs hh
  · rw [u.upper]; exact fun _ hh => mem_biUnion hs hh
  · rw [u.track]; exact fun _ hh => mem_biUnion hs hh

/-- Resetting to the first column exposes no entry of insufficient height.
In fact the numerical conclusion holds for any new cutoff. -/
theorem reset (ha : OpenChain D.Later A) (hs : ∀ a ∈ A, D.Safe a)
    (u : UnionView A z) : D.Safe z := by
  have ltSup (a) (h : a ∈ A) : a.bound < z.bound := by
    obtain ⟨b, hb, hab⟩ := ha.later a h
    exact hab.growth.trans_le (u.bound.1 (mem_image_of_mem _ hb))
  have late {a b} (ha' : a ∈ A) (hb : b ∈ A) (h : a.bound < b.bound) : D.Later a b :=
    (ha.chain ha' hb (fun eq => h.ne (congrArg View.bound eq))).resolve_right
      (fun hba => h.not_ge hba.growth.le)
  have bounds (i) (hi : i ∈ z.track) : D.bad i ≤ z.bound := by
    rw [u.track] at hi
    obtain ⟨a, h, h'⟩ := mem_iUnion₂.mp hi
    exact (hs a h).1 _ h' |>.trans (ltSup _ h).le
  refine ⟨bounds, ?_⟩
  rintro e ⟨hl, hu, ht, _⟩
  rcases le_or_gt z.bound (D.first e) with hx | hx
  · exact ⟨(bounds _ ht).trans hx, hx.trans_lt (D.above e)⟩
  rw [u.lower] at hl
  rw [u.track] at ht
  rw [u.upper] at hu
  obtain ⟨a, ha', he⟩ := mem_iUnion₂.mp hl
  obtain ⟨b, hb, hi⟩ := mem_iUnion₂.mp ht
  have high (c) (hc : c ∈ A) :
      D.bad (D.col e) ≤ D.first e ∧ c.bound < D.height e := by
    have below := max_lt (max_lt (ltSup a ha') (ltSup b hb)) (max_lt (ltSup c hc) hx)
    obtain ⟨_, ⟨d, hd, rfl⟩, h, _⟩ := u.bound.exists_between below
    obtain ⟨hab, hcx⟩ := max_lt_iff.mp h
    obtain ⟨hA, hB⟩ := max_lt_iff.mp hab
    obtain ⟨hC, hX⟩ := max_lt_iff.mp hcx
    have ad := late ha' hd hA
    have bd := late hb hd hB
    obtain ⟨f, hf, df⟩ := ha.later d hd
    have miss : e ∉ f.upper := fun hh => hu (mem_biUnion hf hh)
    have cut := (df.capture e (ad.lower he) (bd.track hi) (hX.trans df.growth)).resolve_left miss
    have good := (hs f hf).2 _ ⟨df.lower (ad.lower he), miss, df.track (bd.track hi), cut⟩
    exact ⟨good.1, (hC.trans df.growth).trans good.2⟩
  have hgt : ∀ d ∈ View.bound '' A, d < D.height e := by
    rintro _ ⟨c, hc, rfl⟩
    exact (high c hc).2
  have le := u.bound.2 (show D.height e ∈ upperBounds (View.bound '' A) from
    fun _ hd => (hgt _ hd).le)
  exact ⟨(high a ha').1, lt_of_le_of_ne le fun eq =>
    D.gap e _ (ha.countable.image _) hgt (eq ▸ u.bound)⟩

end HeightData
end

variable {S : Type u} {T : Type v}

theorem OpenChain.map {A : Set S} {r : S → S → Prop} {q : T → T → Prop}
    (h : OpenChain r A) (f : S → T) (hf : ∀ ⦃a b⦄, r a b → q (f a) (f b)) :
    OpenChain q (f '' A) := by
  refine ⟨?_, h.nonempty.image f, h.countable.image f, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ne
    exact (h.chain ha hb (ne ∘ congrArg f)).imp (fun h => hf h) (fun h => hf h)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h.later a ha
    exact ⟨_, mem_image_of_mem f hb, hf hab⟩

namespace HeightData
variable {I : Type v} {E : Type w} {R : Type z} [LinearOrder I] [LinearOrder R]
variable (D : HeightData I E R) (V : S → View I E R) (ext : S → S → Prop)

/-- We take unions only along actual strengthenings of the states, without
assuming that inclusion of stems alone suffices for extension. -/
def Advances (s t : S) : Prop := ext s t ∧ D.Later (V s) (V t)

/-- Every nonempty family of pending edges has one of least height. -/
theorem least [WellFoundedLT R] {s : View I E R} (h : ∃ e, D.Pending s e) :
    ∃ e, D.Pending s e ∧ ∀ f, D.Pending s f → D.height e ≤ D.height f := by
  obtain ⟨e, he⟩ := h
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := wellFounded_lt.has_min
    (D.height '' {x | D.Pending s x}) ⟨_, e, he, rfl⟩
  exact ⟨a, ha, fun f hf => le_of_not_gt (hm _ ⟨f, hf, rfl⟩)⟩

/-- `S` can be restricted to the cone of extensions of an initial pair.
The additional coding requirements of the application go into `S`. -/
theorem stabilize [WellFoundedLT R]
    (trans : ∀ ⦃a b c⦄, ext a b → ext b c → ext a c)
    (small : ∀ s, (V s).lower.Countable)
    (step : ∀ s, D.Safe (V s) → ∀ e, D.Pending (V s) e →
      (∀ f, D.Pending (V s) f → D.height e ≤ D.height f) →
      ∃ t, ext s t ∧ D.Move (V s) (V t) e)
    (limit : ∀ A, OpenChain (D.Advances V ext) A → (∀ a ∈ A, D.Safe (V a)) →
      ∃ t, (∀ a ∈ A, ext a t) ∧ UnionView (V '' A) (V t) ∧ ∀ i, (V t).cut ≤ i)
    (s₀ : S) (hs : D.Safe (V s₀)) :
    ∃ t, D.Safe (V t) ∧ ∀ e, ¬ D.Pending (V t) e := by
  classical
  by_contra! blocked
  let B := {s : S // D.Safe (V s)}
  let r : B → B → Prop := fun s t => D.Advances V ext s.val t.val
  refine noInfiniteRun r (fun s => (V s.val).lower) (fun s => (V s.val).upper)
    (fun _ _ _ h k => ⟨trans h.1 k.1, h.2.trans k.2⟩) (fun s => small s.val)
    (fun _ _ h => h.2.upper) ?_ ?_ ⟨s₀, hs⟩
  · intro s
    obtain ⟨e, he, hm⟩ := D.least (blocked s.val s.property)
    obtain ⟨t, hst, act⟩ := step s.val s.property e he hm
    exact ⟨⟨t, act.safe s.property⟩, e, ⟨hst, act.later s.property⟩, he.1,
      he.2.1, act.group e he rfl⟩
  · intro A hA
    have h := hA.map (fun s => s.val)
      (q := D.Advances V ext) (fun _ _ h => h)
    obtain ⟨t, ht, hu, hc⟩ := limit _ h (by rintro _ ⟨a, _, rfl⟩; exact a.property)
    have chain := h.map V (q := D.Later) (fun _ _ h => h.2)
    have good : D.Safe (V t) := reset chain (by
      rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
      exact a.property) hu
    refine ⟨⟨t, good⟩, ?_, ?_⟩
    · intro a ha
      have mem := mem_image_of_mem (fun s : B => s.val) ha
      exact ⟨ht _ mem, hu.later chain hc (mem_image_of_mem V mem)⟩
    · change (V t).lower ⊆ _
      rw [hu.lower]
      refine iUnion₂_subset_iff.mpr ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact fun _ hx => mem_biUnion ha hx

end HeightData

end BAOmega2
