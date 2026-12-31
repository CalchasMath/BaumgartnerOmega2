/- Adapted from the NoAronszajnTrees tests. Imports adjusted for this project.
   Apache License 2.0, see ../../TreeLibrary/LICENSE. -/
import Baumgartner.Tools.Square

/-!
# Cantor–Schröder–Bernstein inside the model

Given injections f and g, take the least subset C of the first domain
which contains the points outside the range of g and is closed under
g ∘ f. On C take f and on its complement take the inverse of g.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open NoAronszajn NoAronszajnTests
namespace Specker
universe u
variable {M : Type u} {E : M → M → Prop}

def Closed (E : M → M → Prop) (A f g S : M) : Prop :=
  (∀ x, E x A → (¬ ∃ y, Rel E g y x) → E x S) ∧
    ∀ x y z, E x S → Rel E f x y → Rel E g y z → E z S

theorem d_Closed {n : ℕ} (i0 i1 i2 i3 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Closed E (v i0) (v i1) (v i2) (v i3)) := by
  unfold Closed
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Closed _ _ _ _)

def Equinumerous (E : M → M → Prop) (A B : M) : Prop :=
  ∃ f, IsBijection E f A B

theorem d_Equinumerous {n : ℕ} (i0 i1 : Fin n) :
    IsFirstOrder.{u} (fun _ E v ↦ Equinumerous E (v i0) (v i1)) := by
  unfold Equinumerous
  define
macro_rules | `(tactic| def_step) => `(tactic| exact d_Equinumerous _ _)

variable (h : ZFC E)
include h

theorem least_closed {A B f g : M} (hg : Inj E g B A) :
    ∃ C, Sub E C A ∧ Closed E A f g C ∧
      ∀ y x, E x C → Rel E g y x → ∃ u, E u C ∧ Rel E f u y := by
  obtain ⟨C,c⟩ := sep3 h (P := fun _ E A f g x ↦
    ∀ S, Closed E A f g S → E x S) (by define) A f g A
  have cl : Closed E A f g C := by
    constructor
    · exact fun x xa n ↦ (c _).mpr ⟨xa,fun S p ↦ p.1 _ xa n⟩
    intro x y z xc xy yz
    exact (c _).mpr ⟨(fun_dom h hg.1 yz).2,fun S p ↦
      p.2 x y z (((c _).mp xc).2 S p) xy yz⟩
  refine ⟨C,fun _ xc ↦ ((c _).mp xc).1,cl,?_⟩
  intro y x xc yx
  by_contra bad
  obtain ⟨D,d⟩ := sep3 h (P := fun _ _ x _ _ u ↦ u ≠ x) (by define) x x x C
  have cl' : Closed E A f g D := by
    constructor
    · intro u ua n
      refine (d _).mpr ⟨cl.1 _ ua n,?_⟩
      rintro rfl
      exact n ⟨y,yx⟩
    intro u v z ud uv vz
    have uc := ((d _).mp ud).1
    refine (d _).mpr ⟨cl.2 _ _ _ uc uv vz,?_⟩
    rintro rfl
    obtain rfl := hg.2 _ _ _ vz yx
    exact bad ⟨u,uc,uv⟩
  exact ((d _).mp (((c _).mp xc).2 D cl')).2 rfl

theorem csb {A B : M} (ab : Injects E A B) (ba : Injects E B A) :
    Equinumerous E A B := by
  obtain ⟨f,ff,fi⟩ := ab
  obtain ⟨g,gf,gi⟩ := ba
  obtain ⟨C,ca,cl,rev⟩ := least_closed h (f := f) (g := g) ⟨gf,gi⟩
  obtain ⟨v,hv,q⟩ := exists_graph h (G := fun _ E C f g x y ↦
    (E x C ∧ Rel E f x y) ∨ (¬ E x C ∧ Rel E g y x)) (by define) C f g A B
  have left : ∀ x y, E x C → Rel E f x y → Rel E v x y := fun x y xc xy ↦
    (q _ _).mpr ⟨ca _ xc,(fun_dom h ff xy).2,.inl ⟨xc,xy⟩⟩
  have right : ∀ x y, ¬ E x C → Rel E g y x → Rel E v x y := fun x y n yx ↦
    (q _ _).mpr ⟨(fun_dom h gf yx).2,(fun_dom h gf yx).1,.inr ⟨n,yx⟩⟩
  refine ⟨v,⟨hv,?_⟩,?_⟩
  · intro x xa
    by_cases xc : E x C
    · obtain ⟨y,xy,_⟩ := ff.2 _ xa
      refine ⟨y,left _ _ xc xy,?_⟩
      intro z xz
      exact fun_unique h ff ((((q _ _).mp xz).2.2.resolve_right fun z ↦ z.1 xc).2) xy
    have hit : ∃ y, Rel E g y x := by_contra fun n ↦ xc (cl.1 _ xa n)
    obtain ⟨y,yx⟩ := hit
    refine ⟨y,right _ _ xc yx,?_⟩
    intro z xz
    exact gi _ _ _ ((((q _ _).mp xz).2.2.resolve_left fun a ↦ xc a.1).2) yx
  intro y yb
  obtain ⟨x,yx,_⟩ := gf.2 _ yb
  by_cases xc : E x C
  · obtain ⟨u,uc,uy⟩ := rev _ _ xc yx
    refine ⟨u,left _ _ uc uy,?_⟩
    intro z zy
    rcases ((q _ _).mp zy).2.2 with ⟨_,a⟩|⟨n,b⟩
    · exact fi _ _ _ a uy
    exact (n (fun_unique h gf yx b ▸ xc)).elim
  refine ⟨x,right _ _ xc yx,?_⟩
  intro z zy
  rcases ((q _ _).mp zy).2.2 with ⟨u,a⟩|⟨_,b⟩
  · exact (xc (cl.2 z y x u a yx)).elim
  exact fun_unique h gf b yx

theorem comparisons {A B : M} :
    Equinumerous E A B ↔ Injects E A B ∧ Injects E B A := by
  refine ⟨?_,fun p ↦ csb h p.1 p.2⟩
  rintro ⟨f,b⟩
  exact ⟨⟨f,b.1,fun _ _ _ x y ↦
    (b.2 _ (fun_dom h b.1 x).2).unique x y⟩,reverse_bij h b⟩

end Specker
