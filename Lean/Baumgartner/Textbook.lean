import Baumgartner.Tools.Bijections
import Baumgartner.Tools.Covers
import BAOmega2

/-!
# The axiom for the real line of the model

Theorem `Calibration.realIntervals` compares arrays of bits with subsets of the ambient real line.
Here we prove the implication from the sentence about rows to the assertion about Dedekind cuts
inside an arbitrary model of ZFC. The isomorphism, as well as the two orders, must be in the model.

Work in any structure (M,E) which satisfies `NoAronszajn.ZFC`. The real line is that of
`Baumgartner/Statement.lean`: (Q,L) is a countable dense linear order without endpoints, which is a set
of the model, a real is a Dedekind cut in (Q,L), and x < y means that x is a proper subset of y. A set
X of reals is k-dense if and only if for all reals a < b there is a bijection, in the model, from k
onto X ∩ (a,b).

* `exists_rationals`: there is such an order (Q,L) in the model.
* `of_internal`: `Internal.BA` implies `Statement.BA`, that is, 2^ℵ₀ ≥ ℵ₂, and any two ℵ₂-dense sets
  of reals are order isomorphic.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open NoAronszajn NoAronszajnTests Specker

namespace Textbook
universe u
variable {M : Type u} (E : M → M → Prop)

open Statement (Rationals Real Lt Dense Isomorphic IsPower IsOmega2 BA)

variable {E} (h : ZFC E)

/-! ### Dedekind cuts -/

section
variable {w Q L : M} (d : Rationals E w Q L)
include d

omit d in
theorem lt_of_witness {x y q : M} (d : Rationals E w Q L) (hx : Real E Q L x) (hy : Real E Q L y)
    (yq : E q y) (n : ¬ E q x) : Lt E x y := by
  refine ⟨fun e ↦ n (e ▸ yq), fun p hp ↦ ?_⟩
  rcases d.total p q (hx.sub p hp) (hy.sub q yq) with l | rfl | l
  · exact hy.down p q (hx.sub p hp) yq l
  · exact yq
  · exact (n (hx.down q p (hy.sub q yq) hp l)).elim

include h in
theorem lt_iff {x y : M} (hx : Real E Q L x) (hy : Real E Q L y) :
    Lt E x y ↔ ∃ q, E q y ∧ ¬ E q x := by
  refine ⟨fun l ↦ ?_, fun ⟨q, yq, n⟩ ↦ lt_of_witness d hx hy yq n⟩
  by_contra! c
  exact l.1 (h.ext fun q ↦ ⟨l.2 q, c q⟩)

include h in
theorem compare {x y : M} (hx : Real E Q L x) (hy : Real E Q L y) :
    Lt E x y ∨ x = y ∨ Lt E y x := by
  by_cases c : ∃ q, E q y ∧ ¬ E q x
  · exact .inl ((lt_iff h d hx hy).mpr c)
  by_cases c' : ∃ q, E q x ∧ ¬ E q y
  · exact .inr (.inr ((lt_iff h d hy hx).mpr c'))
  push Not at c c'
  exact .inr (.inl (h.ext fun q ↦ ⟨c' q, c q⟩))

include h in
/-- The cut determined by an element of Q. -/
theorem initial {p : M} (hp : E p Q) :
    ∃ c, Real E Q L c ∧ ∀ q, E q c ↔ E q Q ∧ Rel E L q p := by
  obtain ⟨c, hc⟩ := sep3 h (P := fun _ E L p _ q ↦ Rel E L q p) (by define) L p p Q
  refine ⟨c, ⟨fun q hq ↦ ((hc q).mp hq).1, ?_, ⟨p, hp, fun k ↦ d.irrefl p hp ((hc p).mp k).2⟩,
    fun r q hr hq l ↦ ?_, fun q hq ↦ ?_⟩, hc⟩
  · obtain ⟨q, hq, l⟩ := d.below p hp
    exact ⟨q, (hc q).mpr ⟨hq, l⟩⟩
  · obtain ⟨qQ, qp⟩ := (hc q).mp hq
    exact (hc r).mpr ⟨hr, d.trans r q p hr qQ hp l qp⟩
  · obtain ⟨qQ, qp⟩ := (hc q).mp hq
    obtain ⟨r, hr, qr, rp⟩ := d.dense q p qQ hp qp
    exact ⟨r, (hc r).mpr ⟨hr, rp⟩, qr⟩

include h in
/-- Every real has a real below it. -/
theorem exists_lt {x : M} (hx : Real E Q L x) : ∃ c, Real E Q L c ∧ Lt E c x := by
  obtain ⟨p, hp⟩ := hx.nonempty
  obtain ⟨c, rc, hc⟩ := initial h d (hx.sub p hp)
  exact ⟨c, rc, lt_of_witness d rc hx hp fun k ↦ d.irrefl p (hx.sub p hp) ((hc p).mp k).2⟩

omit d in
/-- Let p be outside x. Then x lies below the cut of any larger element. -/
theorem lt_initial {x p r c : M} (d : Rationals E w Q L) (hx : Real E Q L x) (rc : Real E Q L c)
    (hc : ∀ q, E q c ↔ E q Q ∧ Rel E L q r) (hp : E p Q) (n : ¬ E p x) (l : Rel E L p r) :
    Lt E x c := lt_of_witness d hx rc ((hc p).mpr ⟨hp, l⟩) n

include h in
/-- Every real has a real above it. -/
theorem exists_gt {x : M} (hx : Real E Q L x) : ∃ c, Real E Q L c ∧ Lt E x c := by
  obtain ⟨p, hp, n⟩ := hx.proper
  obtain ⟨r, hr, pr⟩ := d.above p hp
  obtain ⟨c, rc, hc⟩ := initial h d hr
  exact ⟨c, rc, lt_initial d hx rc hc hp n pr⟩

end

/-! ### The size of a dense set -/

section
include h

theorem bij_inj {f a b : M} (hf : IsBijection E f a b) : Injects E a b :=
  ⟨f, hf.1, fun _ _ z xz yz ↦ (hf.2 z (fun_dom h hf.1 xz).2).unique xz yz⟩

/-- A k-dense set of reals has exactly k elements, for an infinite cardinal k. -/
theorem size {w Q L k X : M} (d : Rationals E w Q L) (hw : IsOmega E w) (ok : IsOrdinal E k)
    (wk : Sub E w k) (hX : Dense E Q L k X) : ∃ e, IsBijection E e k X := by
  apply csb h
  · obtain ⟨p, hp⟩ := d.nonempty
    obtain ⟨r, hr, pr⟩ := d.above p hp
    obtain ⟨a, ra, ha⟩ := initial h d hp
    obtain ⟨b, rb, hb⟩ := initial h d hr
    obtain ⟨S, f, hS, hf⟩ := hX.exact a b ra rb
      (lt_of_witness d ra rb ((hb p).mpr ⟨hp, pr⟩) fun k ↦ d.irrefl p hp ((ha p).mp k).2)
    exact comp h (bij_inj h hf) (sub_inj h fun x hx ↦ ((hS x).mp hx).1)
  have sq := infinite_square h hw ok wk
  obtain ⟨I, hI⟩ := h.product Q Q
  have Qk : Injects E Q k := comp h d.countable (sub_inj h wk)
  -- For i = (p,p') let the fibre of i be the set of all x ∈ X with p ∈ x and p' ∉ x.
  obtain ⟨R, _, hR⟩ := exists_graph h (G := fun _ E _ _ _ i x ↦
    ∃ p r, IsPair E i p r ∧ E p x ∧ ¬ E r x) (by define) Q Q Q I X
  refine union_bound h ok sq (inject_product h sq hI Qk Qk) (R := R) ?_ ?_
  · intro x hx
    have rx := hX.real x hx
    obtain ⟨p, hp⟩ := rx.nonempty
    obtain ⟨r, hr, n⟩ := rx.proper
    obtain ⟨i, hi⟩ := h.pair p r
    have iI := (hI i).mpr ⟨p, r, rx.sub p hp, hr, hi⟩
    exact ⟨i, iI, (hR i x).mpr ⟨iI, hx, p, r, hi, hp, n⟩⟩
  intro i hi
  obtain ⟨p, r, hp, hr, pr⟩ := (hI i).mp hi
  obtain ⟨s, hs, rs⟩ := d.above r hr
  obtain ⟨a, ra, ha⟩ := initial h d hp
  obtain ⟨b, rb, hb⟩ := initial h d hs
  have fibre : ∀ x, E x X → Rel E R i x → Lt E a x ∧ Lt E x b := by
    intro x hx ix
    obtain ⟨_, _, p', r', pr', px, rx⟩ := (hR i x).mp ix
    obtain ⟨rfl, rfl⟩ := h.inj pr pr'
    exact ⟨lt_of_witness d ra (hX.real x hx) px fun k ↦ d.irrefl p hp ((ha p).mp k).2,
      lt_initial d (hX.real x hx) rb hb hr rx rs⟩
  by_cases ab : Lt E a b
  · obtain ⟨S, f, hS, hf⟩ := hX.exact a b ra rb ab
    exact ⟨S, reverse_bij h hf, fun x hx ix ↦ (hS x).mpr ⟨hx, fibre x hx ix⟩⟩
  refine ⟨w, sub_inj h wk, fun x hx ix ↦ (ab ⟨?_, ?_⟩).elim⟩
  · rintro rfl
    obtain ⟨l, m⟩ := fibre x hx ix
    exact l.1 (h.ext fun q ↦ ⟨l.2 q, m.2 q⟩)
  · exact fun q hq ↦ (fibre x hx ix).2.2 q ((fibre x hx ix).1.2 q hq)

/-! ### The rows of a dense set -/

/-- Let j be an injection of Q into ω, and let e enumerate a dense set X in type k. The rows
{j(q) : q ∈ e(i)} are ordered in the same way as the reals e(i), and they are dense in the sense of
`Internal.Dense`. -/
theorem rows {w Q L k X e : M} (d : Rationals E w Q L) (hw : IsOmega E w)
    (hX : Dense E Q L k X) (he : IsBijection E e k X) :
    ∃ r, BAOmega2.Internal.Dense E w k r ∧
      ∀ i i' x x', Rel E e i x → Rel E e i' x' →
        (BAOmega2.Internal.Before E w r i i' ↔ Lt E x x') := by
  obtain ⟨j, hj, ij⟩ := d.countable
  obtain ⟨r, _, hr⟩ := exists_graph h (G := fun _ E j e _ i n ↦
    ∃ q x, Rel E j q n ∧ Rel E e i x ∧ E q x) (by define) j e e k w
  have bit : ∀ i x, Rel E e i x → ∀ n, Rel E r i n ↔ ∃ q, Rel E j q n ∧ E q x := by
    intro i x ix n
    refine ⟨fun k ↦ ?_, fun ⟨q, qn, qx⟩ ↦ (hr i n).mpr
      ⟨(fun_dom h he.1 ix).1, (fun_dom h hj qn).2, q, x, qn, ix, qx⟩⟩
    obtain ⟨_, _, q, x', qn, ix', qx⟩ := (hr i n).mp k
    obtain rfl := fun_unique h he.1 ix ix'
    exact ⟨q, qn, qx⟩
  have order : ∀ i i' x x', Rel E e i x → Rel E e i' x' →
      (BAOmega2.Internal.Before E w r i i' ↔ Lt E x x') := by
    intro i i' x x' ix ix'
    have rx := hX.real x (fun_dom h he.1 ix).2
    have rx' := hX.real x' (fun_dom h he.1 ix').2
    constructor
    · rintro ⟨n, _, no, yes, _⟩
      obtain ⟨q, qn, qx'⟩ := (bit i' x' ix' n).mp yes
      exact lt_of_witness d rx rx' qx' fun qx ↦ no ((bit i x ix n).mpr ⟨q, qn, qx⟩)
    · intro l
      obtain ⟨q, qx', qx⟩ := (lt_iff h d rx rx').mp l
      obtain ⟨n, qn, _⟩ := hj.2 q (rx'.sub q qx')
      -- We take the least n at which the two rows differ.
      obtain ⟨m, hm, ⟨no, yes⟩, least⟩ := exists_min h
        (P := fun _ E r i i' n ↦ ¬ Rel E r i n ∧ Rel E r i' n) (by define) r i i' w
        ⟨n, (fun_dom h hj qn).2, fun k ↦ by
          obtain ⟨q', qn', q'x⟩ := (bit i x ix n).mp k
          exact qx (ij _ _ _ qn' qn ▸ q'x), (bit i' x' ix' n).mpr ⟨q, qn, qx'⟩⟩
      refine ⟨m, hm, no, yes, fun t ht ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
      · obtain ⟨q', qn', q'x⟩ := (bit i x ix t).mp k
        exact (bit i' x' ix' t).mpr ⟨q', qn', l.2 q' q'x⟩
      · by_contra no'
        exact least t ht (hw.1.1.trans ht hm) ⟨no', k⟩
  refine ⟨r, ⟨?_, ?_, ?_⟩, order⟩
  · -- the rows are distinct
    intro i hi i' hi' ne
    obtain ⟨x, ix, _⟩ := he.1.2 i hi
    obtain ⟨x', ix', _⟩ := he.1.2 i' hi'
    rcases compare h d (hX.real x (fun_dom h he.1 ix).2) (hX.real x' (fun_dom h he.1 ix').2)
      with l | rfl | l
    · exact .inl ((order i i' x x' ix ix').mpr l)
    · exact (ne ((he.2 x (fun_dom h he.1 ix).2).unique ix ix')).elim
    · exact .inr ((order i' i x' x ix' ix).mpr l)
  · -- there is no first and no last row
    intro i hi
    obtain ⟨x, ix, _⟩ := he.1.2 i hi
    have rx := hX.real x (fun_dom h he.1 ix).2
    have hit : ∀ a b, Real E Q L a → Real E Q L b → Lt E a b →
        ∃ i' x', E i' k ∧ Rel E e i' x' ∧ Lt E a x' ∧ Lt E x' b := by
      intro a b ra rb ab
      obtain ⟨S, f, hS, hf⟩ := hX.exact a b ra rb ab
      obtain ⟨x', ix', _⟩ := hf.1.2 i hi
      obtain ⟨mem, l, l'⟩ := (hS x').mp (fun_dom h hf.1 ix').2
      obtain ⟨i', i'x', _⟩ := he.2 x' mem
      exact ⟨i', x', (fun_dom h he.1 i'x').1, i'x', l, l'⟩
    constructor
    · obtain ⟨c, rc, l⟩ := exists_lt h d rx
      obtain ⟨i', x', hi', ix', _, l'⟩ := hit c x rc rx l
      exact ⟨i', hi', (order i' i x' x ix' ix).mpr l'⟩
    · obtain ⟨c, rc, l⟩ := exists_gt h d rx
      obtain ⟨i', x', hi', ix', l', _⟩ := hit x c rx rc l
      exact ⟨i', hi', (order i i' x x' ix ix').mpr l'⟩
  · -- every interval contains k rows
    intro i hi i' hi' b
    obtain ⟨x, ix, _⟩ := he.1.2 i hi
    obtain ⟨x', ix', _⟩ := he.1.2 i' hi'
    obtain ⟨S, f, hS, hf⟩ := hX.exact x x' (hX.real x (fun_dom h he.1 ix).2)
      (hX.real x' (fun_dom h he.1 ix').2) ((order i i' x x' ix ix').mp b)
    obtain ⟨g, gsub, hg⟩ := exists_graph h (G := fun _ E e f _ s t ↦ ∃ y, Rel E f s y ∧ Rel E e t y)
      (by define) e f f k k
    refine ⟨g, ⟨⟨gsub, fun s hs ↦ ?_⟩, fun s t v sv tv ↦ ?_⟩, fun s v sv ↦ ?_⟩
    · obtain ⟨y, sy, _⟩ := hf.1.2 s hs
      obtain ⟨t, ty, _⟩ := he.2 y ((hS y).mp (fun_dom h hf.1 sy).2).1
      refine ⟨t, (hg s t).mpr ⟨hs, (fun_dom h he.1 ty).1, y, sy, ty⟩, fun t' ht' ↦ ?_⟩
      obtain ⟨_, _, y', sy', ty'⟩ := (hg s t').mp ht'
      obtain rfl := fun_unique h hf.1 sy sy'
      exact (he.2 y ((hS y).mp (fun_dom h hf.1 sy).2).1).unique ty' ty
    · obtain ⟨_, _, y, sy, vy⟩ := (hg s v).mp sv
      obtain ⟨_, _, y', ty', vy'⟩ := (hg t v).mp tv
      obtain rfl := fun_unique h he.1 vy vy'
      exact (hf.2 y (fun_dom h hf.1 sy).2).unique sy ty'
    · obtain ⟨_, _, y, sy, vy⟩ := (hg s v).mp sv
      obtain ⟨_, l, l'⟩ := (hS y).mp (fun_dom h hf.1 sy).2
      exact ⟨(order i v x y ix vy).mpr l, (order v i' y x' vy ix').mpr l'⟩

/-! ### The theorem -/

theorem hart_of_next {a k : M} (n : BAOmega2.Internal.Next E a k) : Hart E a k := by
  obtain ⟨ok, no, all⟩ := n
  refine ⟨ok, fun x ↦ ⟨fun hx ↦ ⟨ok.mem hx, all x hx⟩, fun ⟨ox, xa⟩ ↦ ?_⟩⟩
  rcases h.trichotomy ox ok with l | rfl | l
  · exact l
  · exact (no xa).elim
  · exact (no (injects_mono h (fun z hz ↦ ox.trans hz l) xa)).elim

/-- An isomorphism between the rows gives an isomorphism between the sets of reals. -/
theorem transfer {w k r s X Y e e' : M} (he : IsBijection E e k X) (he' : IsBijection E e' k Y)
    (oX : ∀ i i' x x', Rel E e i x → Rel E e i' x' →
      (BAOmega2.Internal.Before E w r i i' ↔ Lt E x x'))
    (oY : ∀ i i' x x', Rel E e' i x → Rel E e' i' x' →
      (BAOmega2.Internal.Before E w s i i' ↔ Lt E x x'))
    (iso : BAOmega2.Internal.Iso E w k r s) : Isomorphic E X Y := by
  obtain ⟨f, hf, hfo⟩ := iso
  obtain ⟨g, gsub, hg⟩ := exists_graph h (G := fun _ E e f e' x y ↦
    ∃ i i', Rel E e i x ∧ Rel E f i i' ∧ Rel E e' i' y) (by define) e f e' X Y
  refine ⟨g, ⟨⟨gsub, fun x hx ↦ ?_⟩, fun y hy ↦ ?_⟩, fun x x' y y' xy x'y' ↦ ?_⟩
  · obtain ⟨i, ix, _⟩ := he.2 x hx
    obtain ⟨i', ii', _⟩ := hf.1.2 i (fun_dom h he.1 ix).1
    obtain ⟨y, iy, _⟩ := he'.1.2 i' (fun_dom h hf.1 ii').2
    refine ⟨y, (hg x y).mpr ⟨hx, (fun_dom h he'.1 iy).2, i, i', ix, ii', iy⟩, fun y' hy' ↦ ?_⟩
    obtain ⟨_, _, l, l', lx, ll', ly⟩ := (hg x y').mp hy'
    obtain rfl := (he.2 x hx).unique ix lx
    obtain rfl := fun_unique h hf.1 ii' ll'
    exact fun_unique h he'.1 ly iy
  · obtain ⟨i', iy, _⟩ := he'.2 y hy
    obtain ⟨i, ii', _⟩ := hf.2 i' (fun_dom h he'.1 iy).1
    obtain ⟨x, ix, _⟩ := he.1.2 i (fun_dom h hf.1 ii').1
    refine ⟨x, (hg x y).mpr ⟨(fun_dom h he.1 ix).2, hy, i, i', ix, ii', iy⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨_, _, l, l', lx, ll', ly⟩ := (hg x' y).mp hx'
    obtain rfl := (he'.2 y hy).unique iy ly
    obtain rfl := (hf.2 i' (fun_dom h he'.1 iy).1).unique ii' ll'
    exact fun_unique h he.1 lx ix
  · obtain ⟨_, _, i, i', ix, ii', iy⟩ := (hg x y).mp xy
    obtain ⟨_, _, l, l', lx, ll', ly⟩ := (hg x' y').mp x'y'
    exact (oX i l x x' ix lx).symm.trans ((hfo i l i' l' ii' ll').trans (oY i' l' y y' iy ly))

/-- k distinct rows give an injection of k into the power set of ω. -/
theorem continuum {w k r P : M} (hP : IsPower E w P) (dis : BAOmega2.Internal.Distinct E w k r) :
    Injects E k P := by
  have row : ∀ i, ∃ s, ∀ n, E n s ↔ E n w ∧ Rel E r i n := fun i ↦
    sep3 h (P := fun _ E r i _ n ↦ Rel E r i n) (by define) r i i w
  refine injects_of h (G := fun _ E r w _ i s ↦ ∀ n, E n s ↔ E n w ∧ Rel E r i n) (by define)
    r w w k P (fun i _ ↦ ?_) (fun _ _ _ _ a b ↦ h.ext fun n ↦ (a n).trans (b n).symm) ?_
  · obtain ⟨s, hs⟩ := row i
    exact ⟨s, (hP s).mpr fun n hn ↦ ((hs n).mp hn).1, hs⟩
  · intro i i' s hi hi' _ a b
    by_contra ne
    rcases dis i hi i' hi' ne with ⟨n, hn, no, yes, _⟩ | ⟨n, hn, no, yes, _⟩
    · exact no ((a n).mp ((b n).mpr ⟨hn, yes⟩)).2
    · exact no ((b n).mp ((a n).mpr ⟨hn, yes⟩)).2

/-! ### A countable dense linear order

The nonempty bounded subsets of ω, ordered by the first difference. -/

/-- s < t: at the first difference n the set t contains n and s does not. -/
def First (E : M → M → Prop) (w s t : M) : Prop :=
  ∃ n, E n w ∧ ¬ E n s ∧ E n t ∧ ∀ m, E m n → (E m s ↔ E m t)

/-- For n ∈ ω the power set of n is countable. -/
theorem power_countable {w : M} (hw : IsOmega E w) :
    ∀ n, E n w → ∀ Y, IsPower E n Y → Injects E Y w := by
  have sq := infinite_square h hw hw.1.1 fun _ k ↦ k
  refine ind h (P := fun _ E w _ _ n ↦ ∀ Y, IsPower E n Y → Injects E Y w)
    (by unfold IsPower; define) w w w hw.1.1 fun n hn ih Y hY ↦ ?_
  obtain ⟨z, hz, emp⟩ := empty_in h hw.1.1 hw.1.2.1
  by_cases ne : ∃ x, E x n
  · obtain ⟨m, hm, mn⟩ := pred h (hw.1.1.mem hn) ne (hw.2 n hn)
    obtain ⟨Z, hZ⟩ := h.powerset m
    have small := ih m hm Z hZ
    obtain ⟨T, hT⟩ := sep3 h (P := fun _ E m _ _ s ↦ E m s) (by define) m m m Y
    have small' : Injects E T Z := by
      refine injects_of h (G := fun _ E m _ _ s t ↦ ∀ x, E x t ↔ E x s ∧ ¬ x = m) (by define)
        m m m T Z (fun s hs ↦ ?_) (fun _ _ _ _ a b ↦ h.ext fun x ↦ (a x).trans (b x).symm) ?_
      · obtain ⟨t, ht⟩ := sep3 h (P := fun _ E m _ _ x ↦ ¬ x = m) (by define) m m m s
        refine ⟨t, (hZ t).mpr fun x hx ↦ ?_, ht⟩
        obtain ⟨xs, xm⟩ := (ht x).mp hx
        exact ((mn x).mp ((hY s).mp ((hT s).mp hs).1 x xs)).resolve_right xm
      · intro s s' t hs hs' _ a b
        refine h.ext fun x ↦ ?_
        by_cases c : x = m
        · rw [c]
          exact iff_of_true ((hT s).mp hs).2 ((hT s').mp hs').2
        exact ⟨fun k ↦ ((b x).mp ((a x).mpr ⟨k, c⟩)).1, fun k ↦ ((a x).mp ((b x).mpr ⟨k, c⟩)).1⟩
    refine two_sets h hw.1 sq small (comp h small' small) fun s hs ↦ ?_
    by_cases c : E m s
    · exact .inr ((hT s).mpr ⟨hs, c⟩)
    refine .inl ((hZ s).mpr fun x hx ↦ ((mn x).mp ((hY s).mp hs x hx)).resolve_right ?_)
    rintro rfl
    exact c hx
  · refine injects_of h (G := fun _ _ z _ _ _ y ↦ y = z) (by define) z z z Y w
      (fun _ _ ↦ ⟨z, hz, rfl⟩) (fun _ _ _ _ a b ↦ a.trans b.symm) fun s s' _ hs hs' _ _ _ ↦ ?_
    exact h.ext fun x ↦ iff_of_false (fun k ↦ ne ⟨x, (hY s).mp hs x k⟩)
      fun k ↦ ne ⟨x, (hY s').mp hs' x k⟩

/-- The model contains a countable dense linear order without endpoints. -/
theorem exists_rationals {w : M} (hw : IsOmega E w) : ∃ Q L, Rationals E w Q L := by
  have ow := hw.1.1
  obtain ⟨P, hP⟩ := h.powerset w
  obtain ⟨Q, hQ⟩ := sep3 h (P := fun _ E w _ _ s ↦
    (∃ x, E x s) ∧ ∃ n, E n w ∧ ∀ x, E x s → E x n) (by define) w w w P
  obtain ⟨L, _, hL⟩ := exists_graph h (G := fun _ E w _ _ s t ↦ First E w s t)
    (by unfold First; define) w w w Q Q
  have mem : ∀ s, E s Q ↔ (∃ x, E x s) ∧ ∃ n, E n w ∧ ∀ x, E x s → E x n := fun s ↦
    (hQ s).trans (and_iff_right_of_imp fun ⟨_, n, hn, k⟩ ↦ (hP s).mpr fun x hx ↦
      ow.trans (k x hx) hn)
  have sub : ∀ s, E s Q → ∀ x, E x s → E x w := fun s hs ↦ (hP s).mp ((hQ s).mp hs).1
  have rel : ∀ s t, E s Q → E t Q → (Rel E L s t ↔ First E w s t) := fun s t hs ht ↦
    (hL s t).trans ⟨fun k ↦ k.2.2, fun k ↦ ⟨hs, ht, k⟩⟩
  -- Two bounded sets have a common bound b, and s ∪ {b} is again a bounded set.
  have bound : ∀ s t, E s Q → E t Q →
      ∃ b, E b w ∧ (∀ x, E x s → E x b) ∧ ∀ x, E x t → E x b := by
    intro s t hs ht
    obtain ⟨_, n, hn, sn⟩ := (mem s).mp hs
    obtain ⟨_, m, hm, tm⟩ := (mem t).mp ht
    rcases ord_linear h ow n m hn hm with l | rfl | l
    · exact ⟨m, hm, fun x hx ↦ (ow.mem hm).trans (sn x hx) l, tm⟩
    · exact ⟨n, hn, sn, tm⟩
    · exact ⟨n, hn, sn, fun x hx ↦ (ow.mem hn).trans (tm x hx) l⟩
  have adjoin : ∀ s b, E b w → (∀ x, E x s → E x b) →
      ∃ c, E c Q ∧ First E w s c ∧ ∀ x, E x c ↔ E x s ∨ x = b := by
    intro s b hb sb
    obtain ⟨c, hc⟩ := adjoining h s b
    obtain ⟨b', hb'⟩ := succ_exists h b
    refine ⟨c, (mem c).mpr ⟨⟨b, (hc b).mpr (.inr rfl)⟩, b', limit_succ h hw.1 hb hb', fun x hx ↦
      (hb' x).mpr (((hc x).mp hx).imp_left (sb x))⟩, ⟨b, hb, fun k ↦ NoAronszajnTests.irrefl h b (sb b k),
      (hc b).mpr (.inr rfl), fun m hm ↦ ⟨fun k ↦ (hc m).mpr (.inl k), fun k ↦ ?_⟩⟩, hc⟩
    refine ((hc m).mp k).resolve_right ?_
    rintro rfl
    exact NoAronszajnTests.irrefl h m hm
  refine ⟨Q, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- countable
    have sq := infinite_square h hw ow fun _ k ↦ k
    obtain ⟨R, _, hR⟩ := exists_graph h (G := fun _ E _ _ _ n s ↦ ∀ x, E x s → E x n) (by define)
      w w w w Q
    refine union_bound h ow sq (sub_inj h fun _ k ↦ k) (I := w) (R := R) ?_ ?_
    · intro s hs
      obtain ⟨_, n, hn, sn⟩ := (mem s).mp hs
      exact ⟨n, hn, (hR n s).mpr ⟨hn, hs, sn⟩⟩
    · intro n hn
      obtain ⟨Y, hY⟩ := h.powerset n
      exact ⟨Y, power_countable h hw n hn Y hY, fun s _ k ↦ (hY s).mpr ((hR n s).mp k).2.2⟩
  · -- nonempty
    obtain ⟨n, hn⟩ := hw.1.2.1
    obtain ⟨s, hs⟩ := h.single n
    obtain ⟨n', hn'⟩ := succ_exists h n
    exact ⟨s, (mem s).mpr ⟨⟨n, (hs n).mpr rfl⟩, n', limit_succ h hw.1 hn hn', fun x hx ↦
      (hn' x).mpr (.inr ((hs x).mp hx))⟩⟩
  · -- irreflexive
    rintro s hs k
    obtain ⟨n, _, no, yes, _⟩ := (rel s s hs hs).mp k
    exact no yes
  · -- transitive
    intro s t v hs ht hv st tv
    obtain ⟨n, hn, no, yes, eq⟩ := (rel s t hs ht).mp st
    obtain ⟨m, hm, no', yes', eq'⟩ := (rel t v ht hv).mp tv
    refine (rel s v hs hv).mpr ?_
    rcases ord_linear h ow n m hn hm with l | rfl | l
    · exact ⟨n, hn, no, (eq' n l).mp yes, fun x hx ↦
        (eq x hx).trans (eq' x ((ow.mem hm).trans hx l))⟩
    · exact (no' yes).elim
    · exact ⟨m, hm, fun k ↦ no' ((eq m l).mp k), yes', fun x hx ↦
        (eq x ((ow.mem hn).trans hx l)).trans (eq' x hx)⟩
  · -- total
    intro s t hs ht
    by_cases c : ∃ n, E n w ∧ ¬ (E n s ↔ E n t)
    · obtain ⟨n, hn, k, least⟩ := exists_min h (P := fun _ E s t _ n ↦ ¬ (E n s ↔ E n t))
        (by define) s t t w c
      have eq : ∀ m, E m n → (E m s ↔ E m t) := fun m hm ↦
        not_not.mp (least m hm (ow.trans hm hn))
      by_cases ns : E n s
      · exact .inr (.inr ((rel t s ht hs).mpr ⟨n, hn, fun nt ↦ k (iff_of_true ns nt), ns,
          fun m hm ↦ (eq m hm).symm⟩))
      · exact .inl ((rel s t hs ht).mpr ⟨n, hn, ns, by_contra fun nt ↦ k (iff_of_false ns nt), eq⟩)
    · push Not at c
      exact .inr (.inl (h.ext fun x ↦ ⟨fun hx ↦ (c x (sub s hs x hx)).mp hx,
        fun hx ↦ (c x (sub t ht x hx)).mpr hx⟩))
  · -- dense
    intro s t hs ht st
    obtain ⟨n, hn, no, yes, eq⟩ := (rel s t hs ht).mp st
    obtain ⟨b, hb, sb, tb⟩ := bound s t hs ht
    obtain ⟨c, hc, sc, k⟩ := adjoin s b hb sb
    refine ⟨c, hc, (rel s c hs hc).mpr sc, (rel c t hc ht).mpr ⟨n, hn, fun nc ↦ ?_, yes, ?_⟩⟩
    · rcases (k n).mp nc with l | rfl
      · exact no l
      · exact NoAronszajnTests.irrefl h n (tb n yes)
    · intro m hm
      refine ((k m).trans (or_iff_left ?_)).trans (eq m hm)
      rintro rfl
      exact h.asymm hm (tb n yes)
  · -- no first element
    intro s hs
    obtain ⟨b, hb, sb, _⟩ := bound s s hs hs
    obtain ⟨c, hc⟩ := h.single b
    obtain ⟨b', hb'⟩ := succ_exists h b
    have cQ : E c Q := (mem c).mpr ⟨⟨b, (hc b).mpr rfl⟩, b', limit_succ h hw.1 hb hb', fun x hx ↦
      (hb' x).mpr (.inr ((hc x).mp hx))⟩
    obtain ⟨n, hn, l⟩ := h.foundation s ((mem s).mp hs).1
    refine ⟨c, cQ, (rel c s cQ hs).mpr ⟨n, sub s hs n hn, fun k ↦ ?_, hn, fun m hm ↦ ?_⟩⟩
    · exact NoAronszajnTests.irrefl h b (((hc n).mp k) ▸ sb n hn)
    · refine iff_of_false (fun k ↦ ?_) (l m hm)
      exact h.asymm (sb n hn) (((hc m).mp k) ▸ hm)
  · -- no last element
    intro s hs
    obtain ⟨b, hb, sb, _⟩ := bound s s hs hs
    obtain ⟨c, hc, sc, _⟩ := adjoin s b hb sb
    exact ⟨c, hc, (rel s c hs hc).mpr sc⟩

/-- The sentence about binary rows implies Baumgartner's axiom for the real line of the model. -/
theorem of_internal (ba : BAOmega2.Internal.BA E) : BA E := by
  obtain ⟨w, a, k, hw, wa, ak, ⟨r, dis⟩, iso⟩ := ba
  have Ha := hart_of_next h wa
  have Hk := hart_of_next h ak
  have sa : Sub E w a := fun x hx ↦ Ha.1.trans hx (hart_mem h hw.1.1 Ha)
  have sk : Sub E w k := fun x hx ↦ Hk.1.trans (sa x hx) (hart_mem h Ha.1 Hk)
  obtain ⟨P, hP⟩ := h.powerset w
  refine ⟨w, k, P, hw, ⟨ak.1, a, ⟨wa.1, w, hw, wa.2⟩, ak.2⟩, hP, continuum h hP dis,
    exists_rationals h hw, ?_⟩
  intro Q L d X Y hX hY
  obtain ⟨e, he⟩ := size h d hw ak.1 sk hX
  obtain ⟨e', he'⟩ := size h d hw ak.1 sk hY
  obtain ⟨s, ds, os⟩ := rows h d hw hX he
  obtain ⟨t, dt, ot⟩ := rows h d hw hY he'
  exact transfer h he he' os ot (iso s t ds dt)

end
end Textbook
