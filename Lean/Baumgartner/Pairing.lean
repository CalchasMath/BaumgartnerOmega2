import Baumgartner.SparseSelection
import BAOmega2

/-!
# The principle A(κ) of the introduction is the inequality nm(κ) > κ

Pairing each value with its argument turns a witness for nm(κ) > κ into an injective witness for A(κ).

Let F(ξ,x) = v if f(ξ,x) = ⟨x,v⟩, and let G meet every F(ξ,·) at countably many places only. Then
g(x) = ⟨x,G(x)⟩ is injective, and g(x) = f(ξ,x) implies G(x) = F(ξ,x).

Together with `Manuscript.starstar` we obtain that nm(ω₂) > ω₂ implies the principle (∗∗) of Moore and
Todorčević.
-/

set_option autoImplicit false
open Cardinal Set Function

namespace Pairing
universe u
variable (X : Type u)

/-- nm(κ) > κ: for every family of at most κ total functions some total function agrees with each of
them at countably many places only. -/
def NM : Prop := ∀ F : Set (X → X), #F ≤ #X → ∃ G : X → X, ∀ f ∈ F, {x | G x = f x}.Countable

theorem a_iff_nm [Infinite X] : Manuscript.A X ↔ NM X := by
  classical
  constructor
  · intro a F small
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp small
    obtain ⟨g, -, hg⟩ := a fun ξ x ↦ if h : ∃ φ : F, e φ = ξ then some (h.choose.1 x) else none
    refine ⟨g, fun φ hφ ↦ (hg (e ⟨φ, hφ⟩)).mono fun x hx ↦ ?_⟩
    have h : ∃ ψ : F, e ψ = e ⟨φ, hφ⟩ := ⟨_, rfl⟩
    have eq : h.choose = ⟨φ, hφ⟩ := e.injective h.choose_spec
    change (if h : ∃ ψ : F, e ψ = e ⟨φ, hφ⟩ then some (h.choose.1 x) else none) = some (g x)
    rw [dite_eq_left h, eq]
    exact congrArg some (show φ x = g x from hx.symm)
  · intro nm f
    obtain ⟨e⟩ : Nonempty (X × X ≃ X) := Cardinal.eq.mp
      ((mul_def X X).symm.trans (mul_eq_self (aleph0_le_mk X)))
    let F (ξ x : X) : X := (f ξ x).elim x fun y ↦ (e.symm y).2
    obtain ⟨G, hG⟩ := nm (range F) mk_range_le
    refine ⟨fun x ↦ e (x, G x), fun x y h ↦ congrArg Prod.fst (e.injective h), fun ξ ↦ ?_⟩
    refine (hG (F ξ) ⟨ξ, rfl⟩).mono fun x hx ↦ ?_
    have hx : f ξ x = some (e (x, G x)) := hx
    change G x = (f ξ x).elim x fun y ↦ (e.symm y).2
    rw [hx]
    simp

/-- The same for the package: its criterion for the two-element algebra says exactly that no family
of at most κ functions meets every function at uncountably many places. -/
theorem avoids_iff {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) :
    BAOmega2.Agreement.Avoids Prop κ ↔ NM κ.ord.ToType := by
  have : Infinite κ.ord.ToType := infinite_iff.mpr (inf.trans_eq (mk_ord_toType κ).symm)
  rw [BAOmega2.Calibration.functions, ← a_iff_nm]
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h fun ξ x ↦ (f ξ x).getD x
    refine ⟨g, g.injective, fun ξ ↦ (hg ξ).mono fun x hx ↦ ?_⟩
    have hx : f ξ x = some (g x) := hx
    change (f ξ x).getD x = g x
    rw [hx, Option.getD_some]
  · intro h f
    obtain ⟨g, inj, hg⟩ := h fun ξ x ↦ some (f ξ x)
    exact ⟨⟨g, inj⟩, fun ξ ↦ (hg ξ).mono fun x hx ↦ congrArg some hx⟩

/-- If every family of functions from ω₂ to ω₂ which meets every function at uncountably many places has
more than ℵ₂ members, then (∗∗) is true. -/
theorem starstar_of_nm (h : NM Manuscript.Two.{u}) : Manuscript.StarStar.{u} := by
  have : Infinite Manuscript.Two.{u} := infinite_iff.mpr Manuscript.two_inf
  exact Manuscript.starstar ((a_iff_nm _).mpr h)

/-- The avoidance criterion of the package, for the two-element algebra and κ = ω₂, implies (∗∗). -/
theorem starstar_of_avoids (h : BAOmega2.Agreement.Avoids Prop (ℵ_ 2)) : Manuscript.StarStar.{0} :=
  starstar_of_nm ((avoids_iff (aleph0_le_aleph 2)).mp h)

end Pairing
