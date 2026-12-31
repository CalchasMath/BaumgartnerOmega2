module

public import BAOmega2.Ranks

@[expose] public section

/-! # Restriction of a comparison to an earlier column -/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2.Diagonal
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
variable {I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {D : Supply κ I K} {L : Labels D G} [WellFoundedLT I] {i j : I} {k : K} {p q r : Cond L}

namespace Series
variable {C : Series D}

/-- Beyond c no guard on the first side can exclude a new edge
from the second side, even before the earlier part is strengthened. -/
def Clear (c : I) (p q : Cond L) :=
  ∀ i, c ≤ i → ∀ y, (i,y) ∈ q.val.edges → (i,y) ∉ p.val.edges →
    ∀ x g, (i,x,g) ∈ p.val.guards → x ≤ y

theorem over_prefix (c : I) (ht : C.At c r) (t : r ≤ C.take c p)
    {a : Cond L} (b : r ≤ C.take c a)
    (hs : k ≤ p.val.base) (hu : k ≤ a.val.base) (hv : k ≤ r.val.base) :
    Cond.merge (Cond.merge p a k hs hu) r k le_rfl hv ≤ r := by
  refine (Cond.merge_comm (p := Cond.merge p a k hs hu) (q := r) (k := k) le_rfl hv).le.trans ?_
  apply Cond.merge_left
  intro j y hy n x g hg
  have lt := (Series.at_iff.mp ht).2.2 _ hg
  exact (n (hy.elim (fun z => (t.2 j).edges y ⟨z,lt⟩)
    (fun z => (b.2 j).edges y ⟨z,lt⟩))).elim

theorem merge_prefix {c : I} (ht : C.At c r) (t : r ≤ C.take c p)
    (b : r ≤ C.take c q) (free : Clear c p q)
    {hs : k ≤ p.val.base} {hu : k ≤ q.val.base} {hv : k ≤ r.val.base} :
    Cond.merge (Cond.merge p q k hs hu) r k le_rfl hv ≤ p := by
  let w := Cond.merge (Cond.merge p q k hs hu) r k le_rfl hv
  have l : w ≤ r := over_prefix c ht t b hs hu hv
  have past := prior_of_take (l.trans t) hs
  refine ⟨hs,fun j => ?_⟩
  rcases lt_or_ge j c with lo|hi
  · exact (L.prior_iff.mp past).2 j lo
  refine ⟨fun _ h => Or.inl (Or.inl h),fun _ _ h => Or.inl (Or.inl h),?_⟩
  intro y h n x g hg lt
  rcases h with (old|added)|earlier
  · exact (n old).elim
  · exact (lt.not_ge (free j hi y added n x g hg)).elim
  exact ((at_iff.mp ht).2.1 (j,y) earlier |>.not_ge hi).elim

theorem overlay (C : Series D) {c : I} (base : p.val.base ≤ q.val.base)
    (ok : ∃ v ≤ C.take c p, v ≤ C.take c q) (pq : Clear c p q) (qp : Clear c q p) :
    ∃ w ≤ p, w ≤ q := by
  obtain ⟨v,h,l⟩ := ok
  have u := C.at_take c v
  have a := (C.at_take c p).below h
  have b := (C.at_take c q).below l
  obtain ⟨_,le,ge,_⟩ := C.law c p.val.base _ (at_iff.mp u).1 a.1
  refine ⟨_,merge_prefix u a b pq (hs := le) (hu := le.trans base) (hv := ge),?_⟩
  refine le_trans ?_ (merge_prefix u b a qp (hs := le.trans base) (hu := le) (hv := ge))
  apply le_of_eq
  apply cond_ext
  · rfl
  · simp only [Cond.merge, union_comm, union_assoc]
  simp only [Cond.merge, union_comm, union_assoc]

end Series

end BAOmega2.Diagonal

namespace BAOmega2.Lift
open Set Cardinal Function Order TreeProperty TreeProperty.Posets TreeProperty.BV TauCeti.Forcing
open Diagonal Preservation
variable {Z I K G : Type u} {κ : Cardinal.{u}} [LinearOrder I] [Preorder K]
variable {U : Measure κ Z} {D : Supply κ I K} {C : Series D} {L : Labels D G}
variable [WellFoundedLT I] {i j : I} {M : Copy C U} {r s t : Ray L Z} {p q : Cond L} {k l : K}
variable {f g : Frame M L} {γ c : I}

namespace Frame
omit [WellFoundedLT I] in
theorem exterior (lt : ℵ_ 1 < κ) (inward : f.Inside) (γ c : I) :
    ∀ᶠ z in U, Series.Clear c (C.take γ f.p) (before C γ f.r z) := by
  have small := (mk_le_aleph0_iff.mpr f.p.val.gs.to_subtype).trans_lt
    (aleph0_lt_aleph_one.trans lt)
  let R (g : f.p.val.guards) (z : Z) := ∀ y : Iio g.val.2.1,
    (g.val.1,y.val) ∈ (f.r z).val.edges → (g.val.1,y.val) ∈ f.p.val.edges
  have all (g) : ∀ᶠ z in U, R g z := by
    refine U.complete (mk_predecessors_lt _ _) (A := fun y z =>
      (g.val.1,y.val) ∈ (f.r z).val.edges → (g.val.1,y.val) ∈ f.p.val.edges) ?_
    intro y
    by_cases m : (g.val.1,y.val) ∈ inner U f.r
    · exact .of_forall fun _ _ => inward m
    exact (Ultrafilter.eventually_not.mpr (show ¬∀ᶠ z in U,
      (g.val.1,y.val) ∈ (f.r z).val.edges from m)).mono fun _ h a => (h a).elim
  filter_upwards [U.complete small all] with z h
  intro i _ y e n b g hg
  exact le_of_not_gt fun d => n ⟨h ⟨(i,b,g),hg.1⟩ ⟨y,d⟩ e.1,e.2⟩

def Done (f : Frame M L) (γ c : I) := ∀ e ∈ f.p.val.edges, e.1 ∈ tracked U f.r →
    c ≤ e.1 → e.1 < γ → e ∈ inner U f.r

omit [WellFoundedLT I] in
theorem clear (lt : ℵ_ 1 < κ) (h : f.Done γ c) :
    ∀ᶠ z in U, Series.Clear c (before C γ f.r z) (C.take γ f.p) := by
  have small := (mk_le_aleph0_iff.mpr f.p.val.es.to_subtype).trans_lt
    (aleph0_lt_aleph_one.trans lt)
  let S (e : f.p.val.edges) (z : Z) := c ≤ e.val.1 → e.val.1 < γ →
    e.val.1 ∈ Prod.fst '' (f.r z).val.guards → e.val ∈ (f.r z).val.edges
  have all (e) : ∀ᶠ z in U, S e z := by
    by_cases a : c ≤ e.val.1 ∧ e.val.1 < γ ∧ e.val.1 ∈ tracked U f.r
    · have m : ∀ᶠ z in U, e.val ∈ (f.r z).val.edges := h _ e.property a.2.2 a.1 a.2.1
      exact m.mono fun _ hz _ _ _ => hz
    by_contra! bad
    have m : ∀ᶠ z in U, ¬S e z := bad
    simp only [S,not_forall] at m
    exact a ⟨m.exists.choose_spec.1,m.exists.choose_spec.2.1,
      m.mono (fun _ b => b.2.2.1)⟩
  filter_upwards [U.complete small all] with z w
  intro i hi y e n b g hg
  exact (n ⟨w ⟨(i,y),e.1⟩ hi e.2 (mem_image_of_mem _ hg.1),e.2⟩).elim

theorem finish (lt : ℵ_ 1 < κ) (le : c ≤ γ) (a : f.Agree c) (inward : f.Inside)
    (h : f.Done γ c) : f.Agree γ := by
  unfold Agree Contact at a ⊢
  filter_upwards [f.old_base γ,a,exterior lt inward γ c,clear lt h] with z u v b d
  apply C.overlay (c := c) u _ d b
  unfold before
  rw [C.take_take le,C.take_take le]
  exact v

theorem start (f : Frame M L) (h : ∀ j, i ≤ j) : f.Agree i := by
  refine contact_of (before C i f.r) (refl _) ?_
  filter_upwards [f.old_base i] with z l
  refine ⟨l,fun j => ⟨?_,?_,?_⟩⟩
  · exact fun _ m => (m.2.not_ge (h j)).elim
  · exact fun _ _ m => (m.2.not_ge (h j)).elim
  exact fun _ _ _ _ _ m => (m.2.not_ge (h j)).elim

end Frame

end BAOmega2.Lift
