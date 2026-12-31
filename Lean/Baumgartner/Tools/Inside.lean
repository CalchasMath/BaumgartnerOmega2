/- Adapted from the NoAronszajnTrees tests. Imports adjusted for this project.
   Apache License 2.0, see ../../TreeLibrary/LICENSE. -/
import Baumgartner.Tools.NotVacuous
import NoAronszajn.ModelsOfZFC.ElementarySetTheory

/-!
# Internal arithmetic

All sets in this development belong to the given structure. In particular
a comparison of sizes is witnessed by an internal set of ordered pairs.
No external well-foundedness assumption is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open NoAronszajn NoAronszajnTests
namespace Specker
universe u
variable {M : Type u} {E : M → M → Prop}

def Sub (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x a → E x b

theorem d_Sub {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Sub E (v i0) (v i1)) := by
  unfold Sub
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Sub _ _)

def Next (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x b ↔ E x a ∨ x = a

theorem d_Next {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Next E (v i0) (v i1)) := by
  unfold Next
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Next _ _)

def Grid (E : M → M → Prop) (a b c : M) : Prop :=
  ∀ p, E p c ↔ ∃ x y, E x a ∧ E y b ∧ IsPair E p x y

theorem d_Grid {n : ℕ} (i0 i1 i2 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Grid E (v i0) (v i1) (v i2)) := by
  unfold Grid
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Grid _ _ _)

def Power (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x b ↔ Sub E x a

theorem d_Power {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Power E (v i0) (v i1)) := by
  unfold Power
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Power _ _)

def Below (E : M → M → Prop) (w X : M) : Prop :=
  ∃ b, E b w ∧ Injects E X b

theorem d_Below {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Below E (v i0) (v i1)) := by
  unfold Below
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Below _ _)

def Inj (E : M → M → Prop) (f a b : M) : Prop :=
  IsFunction E f a b ∧ ∀ x y z, Rel E f x z → Rel E f y z → x = y

theorem d_Inj {n : ℕ} (i0 i1 i2 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Inj E (v i0) (v i1) (v i2)) := by
  unfold Inj
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Inj _ _ _)

def Square (E : M → M → Prop) (a : M) : Prop :=
  ∀ X, Grid E a a X → Injects E X a

theorem d_Square {n : ℕ} (i0 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Square E (v i0)) := by
  unfold Square
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Square _)

variable (h : ZFC E)
include h

theorem ind {P : ∀ M : Type u, (M → M → Prop) → M → M → M → M → Prop}
    (df : IsFirstOrder (n := 4) (fun M E v ↦ P M E (v 0) (v 1) (v 2) (v 3)))
    (a b c : M) {k : M} (hk : IsOrdinal E k)
    (step : ∀ x, E x k → (∀ y, E y x → P M E a b c y) → P M E a b c x) :
    ∀ x, E x k → P M E a b c x := by
  by_contra! bad
  obtain ⟨x, hx, no, least⟩ := exists_min h (P := fun M E a b c x ↦ ¬ P M E a b c x)
    df.not a b c k bad
  exact no (step x hx fun y hy ↦ not_not.mp (least y hy (hk.trans hy hx)))

theorem sub_inj {a b : M} (s : Sub E a b) : Injects E a b :=
  injects_of h (G := fun _ _ _ _ _ x y ↦ x = y) (by define) a a a a b
    (fun x hx ↦ ⟨x, s _ hx, rfl⟩)
    (fun _ _ _ _ e f ↦ e.symm.trans f) (fun _ _ _ _ _ _ e f ↦ e.trans f.symm)

theorem comp {a b c : M} (u : Injects E a b) (v : Injects E b c) : Injects E a c := by
  obtain ⟨f, hf, fi⟩ := u
  obtain ⟨g, hg, gi⟩ := v
  refine injects_of h (G := fun _ E f g _ x z ↦ ∃ y, Rel E f x y ∧ Rel E g y z)
    (by define) f g f a c ?_ ?_ ?_
  · intro x hx
    obtain ⟨y, xy, _⟩ := hf.2 x hx
    obtain ⟨z, yz, _⟩ := hg.2 y (fun_dom h hf xy).2
    exact ⟨z, (fun_dom h hg yz).2, y, xy, yz⟩
  · rintro x z z' _ ⟨y, v, w⟩ ⟨y', v', w'⟩
    obtain rfl := fun_unique h hf v v'
    exact fun_unique h hg w w'
  · rintro x x' z _ _ _ ⟨y, v, w⟩ ⟨y', v', w'⟩
    obtain rfl := gi _ _ _ w w'
    exact fi _ _ _ v v'

theorem grid_inj {a b c d X Y : M} (u : Grid E a b X) (v : Grid E c d Y)
    (ac : Injects E a c) (bd : Injects E b d) : Injects E X Y := by
  obtain ⟨f, hf, fi⟩ := ac
  obtain ⟨g, hg, gi⟩ := bd
  refine injects_of h (G := fun _ E f g _ p q ↦
    ∃ x y z w, IsPair E p x y ∧ Rel E f x z ∧ Rel E g y w ∧ IsPair E q z w)
    (by define) f g f X Y ?_ ?_ ?_
  · intro p hp
    obtain ⟨x,y,hx,hy,r⟩ := (u p).mp hp
    obtain ⟨z,hz,_⟩ := hf.2 x hx
    obtain ⟨w,hw,_⟩ := hg.2 y hy
    obtain ⟨q,s⟩ := h.pair z w
    exact ⟨q, (v q).mpr ⟨z,w,(fun_dom h hf hz).2,(fun_dom h hg hw).2,s⟩, x,y,z,w,r,hz,hw,s⟩
  · rintro p q q' _ ⟨x,y,z,w,r,hz,hw,s⟩ ⟨x',y',z',w',r',hz',hw',s'⟩
    obtain ⟨rfl,rfl⟩ := h.inj r r'
    obtain rfl := fun_unique h hf hz hz'
    obtain rfl := fun_unique h hg hw hw'
    exact pair_unique h s s'
  · rintro p p' q _ _ _ ⟨x,y,z,w,r,hz,hw,s⟩ ⟨x',y',z',w',r',hz',hw',s'⟩
    obtain ⟨rfl,rfl⟩ := h.inj s s'
    obtain rfl := fi _ _ _ hz hz'
    obtain rfl := gi _ _ _ hw hw'
    exact pair_unique h r r'

theorem inject_product {a b X l : M} (sq : Square E l) (gr : Grid E a b X)
    (al : Injects E a l) (bl : Injects E b l) : Injects E X l := by
  obtain ⟨Y,hy⟩ := h.product l l
  exact comp h (grid_inj h gr hy al bl) (sq Y hy)

theorem no_mem_of_sub {a b : M} (s : Sub E a b) (m : E b a) : False :=
  irrefl h b (s b m)

theorem pred {a : M} (o : IsOrdinal E a) (ne : ∃ x, E x a) (nl : ¬ IsLimit E a) :
    ∃ b, E b a ∧ Next E b a := by
  have f : ¬ ∀ y, E y a → ∃ z, E z a ∧ E y z := fun g ↦ nl ⟨o, ne, g⟩
  push Not at f
  obtain ⟨b,hb,m⟩ := f
  refine ⟨b,hb,fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · exact (ord_linear h o x b hx hb).imp_right fun r ↦ r.resolve_right (m x hx)
  · rintro (k|rfl)
    exacts [o.trans k hb,hb]

theorem empty_in {a : M} (o : IsOrdinal E a) (ne : ∃ x, E x a) :
    ∃ e, E e a ∧ ∀ x, ¬ E x e := by
  obtain ⟨e,he,k⟩ := h.foundation a ne
  exact ⟨e,he,fun x hx ↦ k x hx (o.trans hx he)⟩

theorem next_inj {a b t : M} (p : Next E a t) (q : Next E b t) : a = b := by
  rcases (p b).mp ((q b).mpr (.inr rfl)) with k|e
  · rcases (q a).mp ((p a).mpr (.inr rfl)) with l|e
    exacts [(h.asymm k l).elim,e]
  · exact e.symm

/-- An infinite ordinal with a last element is equipotent to a subset
of its predecessor. Shift the natural numbers up by one. -/
theorem shift {w a b : M} (hw : IsOmega E w) (aob : Next E a b)
    (wa : Sub E w a) : Injects E b a := by
  obtain ⟨e, he, emp⟩ := empty_in h hw.1.1 hw.1.2.1
  have na : ¬ E a w := fun m ↦ irrefl h _ (wa a m)
  refine injects_of h (G := fun _ E w a e x y ↦
    (x = a ∧ y = e) ∨ (E x w ∧ Next E x y) ∨ (¬ E x w ∧ x ≠ a ∧ x = y))
    (by unfold Ne; define) w a e b a ?_ ?_ ?_
  · intro x hx
    by_cases c : x = a
    · exact ⟨e,wa _ he,.inl ⟨c,rfl⟩⟩
    by_cases d : E x w
    · obtain ⟨s,hs⟩ := succ_exists h x
      exact ⟨s,wa _ (limit_succ h hw.1 d hs),.inr (.inl ⟨d,hs⟩)⟩
    exact ⟨x,((aob x).mp hx).resolve_right c,.inr (.inr ⟨d,c,rfl⟩)⟩
  · rintro x y z _ (⟨h₁,h₂⟩|⟨hx,hy⟩|⟨hx,nx,h₁⟩) (⟨h₃,h₄⟩|⟨hx',hz⟩|⟨hx',nx',h₃⟩)
    all_goals subst_vars
    all_goals first | rfl | contradiction | exact h.ext fun t ↦ (hy t).trans (hz t).symm
  · rintro x y z _ _ _ (⟨h₁,h₂⟩|⟨hx,hy⟩|⟨hx,nx,h₁⟩) (⟨h₃,h₄⟩|⟨hx',hz⟩|⟨hx',nx',h₃⟩)
    all_goals subst_vars
    all_goals
      first
      | rfl
      | contradiction
      | exact next_inj h hy hz
      | exact (emp _ ((hy _).mpr (.inr rfl))).elim
      | exact (emp _ ((hz _).mpr (.inr rfl))).elim
      | exact (hx' (limit_succ h hw.1 hx hy)).elim
      | exact (hx (limit_succ h hw.1 hx' hz)).elim

theorem card_limit {w k : M} (hw : IsOmega E w) (hk : IsCardinal E k)
    (wk : Sub E w k) : IsLimit E k := by
  obtain ⟨x,hx⟩ := hw.1.2.1
  by_contra nl
  obtain ⟨a,ha,s⟩ := pred h hk.1 ⟨x,wk _ hx⟩ nl
  have wa : Sub E w a := by
    intro y hy
    rcases (s _).mp (wk y hy) with m|rfl
    · exact m
    · exact (irrefl h _ (wk _ (limit_succ h hw.1 hy s))).elim
  exact hk.2 _ ha (shift h hw s wa)

end Specker
