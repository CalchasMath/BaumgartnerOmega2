/- Adapted from the NoAronszajnTrees tests. Imports adjusted for this project.
   Apache License 2.0, see ../../TreeLibrary/LICENSE. -/
import Baumgartner.Tools.PairOrder

/-!
# Square and successor arithmetic in a model of ZFC

The successor of an ordinal is its Hartogs number when we speak of
cardinality. We distinguish this from adjoining the ordinal itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open NoAronszajn NoAronszajnTests
namespace Specker
universe u
variable {M : Type u} {E : M → M → Prop}

def Hart (E : M → M → Prop) (b k : M) : Prop :=
  IsOrdinal E k ∧ ∀ a, E a k ↔ IsOrdinal E a ∧ Injects E a b

theorem d_Hart {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Hart E (v i0) (v i1)) := by
  unfold Hart
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Hart _ _)

variable (h : ZFC E)
include h

theorem reverse_bij {f a b : M} (hf : IsBijection E f a b) : Injects E b a :=
  injects_of h (G := fun _ E f _ _ x y ↦ Rel E f y x) (by define) f f f b a
    (fun x hx ↦ by
      obtain ⟨y,r,_⟩ := hf.2 x hx
      exact ⟨y,(fun_dom h hf.1 r).1,r⟩)
    (fun x _ _ hx r s ↦ (hf.2 x hx).unique r s)
    (fun _ _ _ _ _ _ r s ↦ fun_unique h hf.1 r s)

theorem height_inj {X R k : M} (t : IsTree E X R)
    (lin : ∀ p q, E p X → E q X → Rel E R p q ∨ p = q ∨ Rel E R q p)
    (low : ∀ p a, E p X → HasHeight E X R p a → E a k) :
    Injects E X k := by
  refine injects_of h (G := fun _ E X R _ p a ↦ HasHeight E X R p a)
    (by define) X R R X k ?_ (fun _ _ _ _ r s ↦ height_unique h r s) ?_
  · intro p hp
    obtain ⟨a,r⟩ := height_exists h t p hp
    exact ⟨a,low _ _ hp r,r⟩
  intro p q a hp hq _ r s
  rcases lin _ _ hp hq with c|c|c
  exacts [(irrefl h _ (height_lt h t hp hq c r s)).elim,
    c,(irrefl h _ (height_lt h t hq hp c s r)).elim]

theorem square_step {k : M} (ck : IsCardinal E k) (lk : IsLimit E k)
    (sm : ∀ a, E a k → ∀ Y, Grid E a a Y → Below E k Y) :
    Square E k := by
  intro X g
  obtain ⟨R,t,r,lin⟩ := pairs_tree h ck.1 g
  refine height_inj h t lin ?_
  rintro p a hp ⟨ao,P,f,sub,bj,_⟩
  obtain ⟨i,x,y,hi,_,_,u⟩ := triples h ck.1 g hp
  obtain ⟨m,s⟩ := succ_exists h i
  have mo := succ_ord (ck.1.mem hi) s
  obtain ⟨Y,v⟩ := h.product m m
  obtain ⟨b,hb,e⟩ := sm _ (limit_succ h lk hi s) Y v
  have psub : Sub E P Y := by
    intro q hq
    obtain ⟨mem,rel⟩ := (sub q).mp hq
    obtain ⟨j,d,w,_,_,_,kq⟩ := triples h ck.1 g mem
    have ji := (earlier_iff h kq u).mp ((r _ _).mp rel).2.2
    have jm := (s j).mpr (ji.imp_right And.left)
    have bd : ∀ z, z = j ∨ E z j → E z m := by
      rintro z (rfl|c)
      exacts [jm,mo.trans c jm]
    exact (v q).mpr ⟨d,w,bd _ kq.2.2.1,bd _ kq.2.2.2,kq.1⟩
  by_contra n
  exact ck.2 _ hb (comp h (sub_inj h (sub_of_not_gt h ck.1 ao n))
    (comp h (reverse_bij h bj) (injects_mono h psub e)))

/-- Every infinite ordinal, including a singular cardinal, codes pairs
of its elements by elements of itself. -/
theorem infinite_square {w k : M} (hw : IsOmega E w) (ok : IsOrdinal E k) (wk : Sub E w k) :
    Square E k := by
  obtain ⟨K,s⟩ := succ_exists h k
  refine ind h (P := fun _ E w _ _ x ↦ Sub E w x → Square E x)
    (by define) w w w (succ_ord ok s) ?_ k ((s _).mpr (.inr rfl)) wk
  intro x obs ih wx
  have ox := ord_mem (succ_ord ok s) obs
  have small : ∀ a, E a x → ∀ Y, Grid E a a Y → Below E x Y := by
    intro a ax Y g
    by_cases aw : E a w
    · obtain ⟨b,hb,u⟩ := finite_grid h hw aw g
      exact ⟨b,wx b hb,u⟩
    exact ⟨a,ax,ih a ax (sub_of_not_gt h hw.1.1 (ox.mem ax) aw) Y g⟩
  by_cases cx : IsCardinal E x
  · exact square_step h cx (card_limit h hw cx wx) small
  have ex : ∃ a, E a x ∧ Injects E x a := by
    by_contra! n
    exact cx ⟨ox,n⟩
  obtain ⟨a,ax,e⟩ := ex
  obtain ⟨Y,g⟩ := h.product a a
  obtain ⟨b,bx,m⟩ := small a ax Y g
  intro A G
  exact comp h (grid_inj h G g e e) (comp h m (sub_inj h fun _ u ↦ ox.trans u bx))

theorem hart_mem {b k : M} (ob : IsOrdinal E b) (hk : Hart E b k) : E b k :=
  (hk.2 b).mpr ⟨ob,sub_inj h fun _ p ↦ p⟩

theorem hart_not {b k : M} (hk : Hart E b k) : ¬ Injects E k b :=
  fun f ↦ irrefl h k ((hk.2 k).mpr ⟨hk.1,f⟩)

theorem hart_card {b k : M} (hk : Hart E b k) : IsCardinal E k :=
  ⟨hk.1,fun x hx f ↦ hart_not h hk (comp h f ((hk.2 x).mp hx).2)⟩

theorem hart_limit {w b k : M} (hw : IsOmega E w) (wb : Sub E w b)
    (ob : IsOrdinal E b) (hk : Hart E b k) : IsLimit E k :=
  card_limit h hw (hart_card h hk) fun _ u ↦ hk.1.trans (wb _ u) (hart_mem h ob hk)

end Specker
