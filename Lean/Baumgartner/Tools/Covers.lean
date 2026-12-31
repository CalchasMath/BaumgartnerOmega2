/- Adapted from the NoAronszajnTrees tests. Imports adjusted for this project.
   Apache License 2.0, see ../../TreeLibrary/LICENSE. -/
import Baumgartner.Tools.Square

/-!
# Unions and cofinality

Use one internal choice function to select codes for the fibres of a cover.
The sets in a cover need not be disjoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open NoAronszajn NoAronszajnTests
namespace Specker
universe u
variable {M : Type u} {E : M → M → Prop}

def Serves (E : M → M → Prop) (R X l i f : M) : Prop :=
  (∀ x, E x X → Rel E R i x → ∃ z, E z l ∧ Rel E f x z) ∧
    ∀ x y z, Rel E f x z → Rel E f y z → x = y

theorem d_Serves {n : ℕ} (i0 i1 i2 i3 i4 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Serves E (v i0) (v i1) (v i2) (v i3) (v i4)) := by
  unfold Serves
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Serves _ _ _ _ _)

variable (h : ZFC E)
include h

theorem union_bound {I X l R : M} (ol : IsOrdinal E l) (sq : Square E l)
    (small : Injects E I l)
    (cover : ∀ x, E x X → ∃ i, E i I ∧ Rel E R i x)
    (each : ∀ i, E i I → ∃ S, Injects E S l ∧ ∀ x, E x X → Rel E R i x → E x S) :
    Injects E X l := by
  obtain ⟨Z,hZ⟩ := h.product X l
  obtain ⟨Y,hY⟩ := h.powerset Z
  have supply : ∀ i, E i I → ∃ f, E f Y ∧ Serves E R X l i f := by
    intro i hi
    obtain ⟨S,⟨g,hg,gi⟩,c⟩ := each i hi
    obtain ⟨f,sub,eq⟩ := exists_graph h (G := fun _ E g _ _ x y ↦ Rel E g x y)
      (by define) g g g X l
    refine ⟨f,(hY _).mpr (fun p hp ↦ (hZ _).mpr (sub p hp)),?_,?_⟩
    · intro x hx ix
      obtain ⟨z,r,_⟩ := hg.2 x (c x hx ix)
      have hz := (fun_dom h hg r).2
      exact ⟨z,hz,(eq x z).mpr ⟨hx,hz,r⟩⟩
    exact fun x y z xz yz ↦ gi _ _ _ ((eq _ _).mp xz).2.2 ((eq _ _).mp yz).2.2
  obtain ⟨f,hf,sv⟩ := choice_fun h (G := fun _ E R X l i g ↦ Serves E R X l i g)
    (by define) R X l I Y supply
  obtain ⟨a,ha,ai⟩ := small
  obtain ⟨P,hP⟩ := h.product l l
  obtain ⟨b,hb,bi⟩ := sq P hP
  obtain ⟨u,_,hu⟩ := exists_graph h (G := fun _ E a f b x y ↦
    ∃ i j g z p, Rel E a i j ∧ Rel E f i g ∧ Rel E g x z ∧ IsPair E p j z ∧ Rel E b p y)
    (by define) a f b X l
  refine h.injects_of_sizeAtMost ol ⟨u,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,ix⟩ := cover x hx
    obtain ⟨j,ij,_⟩ := ha.2 i hi
    obtain ⟨g,ig,_⟩ := hf.2 i hi
    obtain ⟨z,hz,xz⟩ := (sv i g ig).1 _ hx ix
    obtain ⟨p,pj⟩ := h.pair j z
    obtain ⟨y,py,_⟩ := hb.2 p ((hP _).mpr ⟨j,z,(fun_dom h ha ij).2,hz,pj⟩)
    have yl := (fun_dom h hb py).2
    exact ⟨y,yl,(hu _ _).mpr ⟨hx,yl,i,j,g,z,p,ij,ig,xz,pj,py⟩⟩
  intro y x x' _ _ xy xy'
  obtain ⟨_,_,i,j,g,z,p,ij,ig,xz,pj,py⟩ := (hu _ _).mp xy
  obtain ⟨_,_,i',j',g',z',p',ij',ig',xz',pj',py'⟩ := (hu _ _).mp xy'
  obtain rfl := bi _ _ _ py py'
  obtain ⟨rfl,rfl⟩ := h.inj pj pj'
  obtain rfl := ai _ _ _ ij ij'
  obtain rfl := fun_unique h hf ig ig'
  exact (sv _ _ ig).2 _ _ _ xz xz'

theorem two_sets {X Y S l : M} (lim : IsLimit E l) (sq : Square E l)
    (a : Injects E X l) (b : Injects E Y l)
    (c : ∀ x, E x S → E x X ∨ E x Y) : Injects E S l := by
  obtain ⟨u,hu⟩ := lim.2.1
  obtain ⟨v,hv,uv⟩ := lim.2.2 _ hu
  obtain ⟨R,_,r⟩ := exists_graph h (G := fun _ E u X Y i x ↦
    (i = u ∧ E x X) ∨ (¬ i = u ∧ E x Y)) (by define) u X Y l S
  refine union_bound h lim.1 sq (sub_inj h (a := l) fun _ p ↦ p) (R := R) ?_ ?_
  · intro x hx
    rcases c x hx with g | g
    · exact ⟨u,hu,(r _ _).mpr ⟨hu,hx,.inl ⟨rfl,g⟩⟩⟩
    exact ⟨v,hv,(r _ _).mpr ⟨hv,hx,.inr ⟨fun e ↦ irrefl h u (e ▸ uv),g⟩⟩⟩
  intro i _
  by_cases hi : i = u
  · exact ⟨X,a,fun _ _ ix ↦ (((r _ _).mp ix).2.2.resolve_right fun k ↦ k.1 hi).2⟩
  exact ⟨Y,b,fun _ _ ix ↦ (((r _ _).mp ix).2.2.resolve_left fun k ↦ hi k.1).2⟩

theorem add_point {X l : M} (lim : IsLimit E l) (sq : Square E l) (a : Injects E X l) (p : M) :
    ∃ S, Injects E S l ∧ ∀ x, E x S ↔ E x X ∨ x = p := by
  obtain ⟨Y,hY⟩ := h.single p
  obtain ⟨S,hS⟩ := adjoining h X p
  obtain ⟨u,hu⟩ := lim.2.1
  have b : Injects E Y l := injects_of h (G := fun _ _ u _ _ _ z ↦ z = u) (by define) u u u Y l
    (fun _ _ ↦ ⟨u,hu,rfl⟩) (fun _ _ _ _ r s ↦ r.trans s.symm)
    (fun _ _ _ x y _ _ _ ↦ ((hY _).mp x).trans ((hY _).mp y).symm)
  exact ⟨S,two_sets h lim sq a b fun x hx ↦
    ((hS _).mp hx).imp_right (hY x).mpr,hS⟩

theorem hart_regular {w b k : M} (hw : IsOmega E w) (wb : Sub E w b)
    (ob : IsOrdinal E b) (hk : Hart E b k) : NoAronszajn.IsRegular E k := by
  have lim := hart_limit h hw wb ob hk
  refine ⟨hart_card h hk,lim,?_⟩
  intro a f ha hf
  by_contra n
  push Not at n
  obtain ⟨R,_,r⟩ := exists_graph h (G := fun _ E f _ _ x z ↦
    ∃ y, Rel E f x y ∧ (E z y ∨ z = y)) (by define) f f f a k
  refine hart_not h hk (union_bound h ob (infinite_square h hw ob wb)
    ((hk.2 _).mp ha).2 (R := R) ?_ ?_)
  · intro z hz
    obtain ⟨x,y,xy,neg⟩ := n z hz
    obtain ⟨hx,hy⟩ := fun_dom h hf xy
    refine ⟨x,hx,(r _ _).mpr ⟨hx,hz,y,xy,?_⟩⟩
    rcases ord_linear h hk.1 z y hz hy with g|g|g
    exacts [.inl g,.inr g,(neg g).elim]
  intro x hx
  obtain ⟨y,xy,_⟩ := hf.2 x hx
  obtain ⟨s,ys⟩ := succ_exists h y
  have sk := limit_succ h lim (fun_dom h hf xy).2 ys
  refine ⟨s,((hk.2 _).mp sk).2,?_⟩
  intro z _ rel
  obtain ⟨_,_,y',xy',m⟩ := (r _ _).mp rel
  obtain rfl := fun_unique h hf xy xy'
  exact (ys _).mpr m

/-- The domain of the map may be any set of internal size below k. -/
theorem bound_map {k A f : M} (reg : NoAronszajn.IsRegular E k)
    (small : Below E k A) (hf : IsFunction E f A k) :
    ∃ b, E b k ∧ ∀ x y, Rel E f x y → E y b := by
  obtain ⟨a,ha,j,hj,ij⟩ := small
  obtain ⟨z,hz⟩ := reg.2.1.2.1
  obtain ⟨g,hg,good⟩ := choice_fun h (G := fun _ E j f _ i y ↦
    ∀ x, Rel E j x i → Rel E f x y) (by define) j f j a k (by
      intro i _
      by_cases ex : ∃ x, Rel E j x i
      · obtain ⟨x,xi⟩ := ex
        obtain ⟨y,xy,_⟩ := hf.2 x (fun_dom h hj xi).1
        exact ⟨y,(fun_dom h hf xy).2,fun t ti ↦ (ij _ _ _ xi ti) ▸ xy⟩
      exact ⟨z,hz,fun x r ↦ (ex ⟨x,r⟩).elim⟩)
  obtain ⟨b,hb,bd⟩ := reg.2.2 a g ha hg
  refine ⟨b,hb,?_⟩
  intro x y xy
  obtain ⟨i,xi,_⟩ := hj.2 x (fun_dom h hf xy).1
  obtain ⟨v,iv,_⟩ := hg.2 i (fun_dom h hj xi).2
  obtain rfl := fun_unique h hf xy (good _ _ iv _ xi)
  exact bd _ _ iv

end Specker
