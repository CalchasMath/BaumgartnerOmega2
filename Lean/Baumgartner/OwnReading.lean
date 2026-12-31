import Baumgartner.Textbook

/-!
# Comparing the statements

`isZFC_of` checks Separation and Replacement for Mathlib's first-order formulas with parameters.
It also gives a choice function for every set of nonempty sets. The lemma `measure` converts
completeness for intersections and normality for regressive functions into the corresponding
hypotheses of the forcing construction.

The last three theorems apply these results and the interpretation of Dedekind cuts to the
countable transitive models constructed in BAOmega2.
-/

set_option autoImplicit false
open Cardinal NoAronszajn NoAronszajnTests FirstOrder

namespace OwnReading
universe u

open Statement (Pk NormalFine IsSupercompact IsPowerSupercompact IsZFC)

/-! ### The axioms of ZFC -/

section
variable {M : Type u} (E : M → M → Prop)

theorem isZFC_of (h : ZFC E) : IsZFC E where
  extensionality := h.extensionality
  foundation x hx := by
    obtain ⟨y, hy, k⟩ := h.foundation x hx
    exact ⟨y, hy, fun ⟨z, zx, zy⟩ ↦ k z zy zx⟩
  pairing := h.pairing
  union := h.union
  power := h.powerset
  infinity := h.infinity
  separation _ φ p x := separation_mathlib h φ p x
  replacement _ φ p x f := replacement_mathlib h φ p x f
  choice x hx := by
    obtain ⟨s, hs⟩ := h.union x
    obtain ⟨f, hf, k⟩ := choice_fun h (G := fun _ E _ _ _ y u ↦ E u y) (by define) x x x x s
      fun y hy ↦ by
        obtain ⟨u, hu⟩ := hx y hy
        exact ⟨u, (hs u).mpr ⟨y, hy, hu⟩, hu⟩
    exact ⟨f, s, hs, hf, k⟩
end

/-! ### Normal fine measures -/

open BAOmega2 TreeProperty

/-- A normal fine ultrafilter in the sense of the textbook, on P_κ(X), gives the measure of the
package on P_κ(Y), for every Y of the same size. -/
theorem measure {κ : Cardinal.{u}} {X Y : Type u} (e : X ≃ Y) {U : Ultrafilter (Pk κ X)}
    (h : NormalFine κ X U) :
    ∃ N : Measure κ (SmallSubset κ Y), IsNormalFineFor N fun z ↦ z.val := by
  let f (x : Pk κ X) : SmallSubset κ Y := ⟨e '' x.1, mk_image_le.trans_lt x.2⟩
  have cmp : ∀ {I : Type u}, #I < κ → ∀ {A : I → SmallSubset κ Y → Prop},
      (∀ i, ∀ᶠ z in (U.map f : Filter _), A i z) → ∀ᶠ z in (U.map f : Filter _), ∀ i, A i z := by
    intro I small A a
    have k := h.complete (Set.range fun i ↦ {x | A i (f x)}) (mk_range_le.trans_lt small) (by
      rintro _ ⟨i, rfl⟩
      exact a i)
    change {x | ∀ i, A i (f x)} ∈ U
    refine U.mem_of_superset k fun x hx i ↦ ?_
    exact Set.mem_sInter.mp hx _ ⟨i, rfl⟩
  refine ⟨⟨U.map f, cmp⟩, fun y ↦ ?_, fun R r ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    change {z | e x ∈ e '' z.1} ∈ U
    exact U.mem_of_superset (h.fine x) fun z hz ↦ Set.mem_image_of_mem e hz
  -- Choose a witness for R where there is one. This is a regressive function.
  · have r' : {z | ∃ y ∈ e '' z.1, R y (f z)} ∈ U := r
    have ne : Nonempty X := by
      obtain ⟨z, _, ⟨x, _, _⟩, _⟩ := U.nonempty_of_mem r'
      exact ⟨x⟩
    classical
    let g (z : Pk κ X) : X := if c : ∃ x ∈ z.1, R (e x) (f z) then c.choose else Classical.arbitrary X
    have good : ∀ z, (∃ y ∈ e '' z.1, R y (f z)) → g z ∈ z.1 ∧ R (e (g z)) (f z) := by
      rintro z ⟨_, ⟨x, hx, rfl⟩, k⟩
      have c : ∃ x ∈ z.1, R (e x) (f z) := ⟨x, hx, k⟩
      simp only [g, dite_eq_left c]
      exact c.choose_spec
    obtain ⟨a, ha⟩ := h.normal g (U.mem_of_superset r' fun z hz ↦ (good z hz).1)
    refine ⟨e a, ?_⟩
    change {z | R (e a) (f z)} ∈ U
    refine U.mem_of_superset (U.inter_mem ha r') fun z hz ↦ ?_
    obtain ⟨rfl, hz⟩ := hz
    exact (good z hz).2

theorem power_measure {κ : Cardinal.{u}} (h : IsPowerSupercompact κ) :
    ∃ N : Measure κ (Measured.Points κ), IsNormalFineFor N fun z ↦ z.val := by
  obtain ⟨_, U, hU⟩ := h
  have eq : #(Set κ.ord.ToType) = #(Measured.Ambient κ) := by
    rw [mk_set, mk_ord_toType, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  exact OwnReading.measure e hU

theorem supercompact_power {κ : Cardinal.{u}} (h : IsSupercompact κ) : IsPowerSupercompact κ := by
  refine ⟨h.1, h.2 _ ?_⟩
  rw [mk_set, mk_ord_toType]
  exact (cantor κ).le

/-- Supercompactness in the formulation used in BAOmega2. -/
theorem supercompact_package {κ : Cardinal.{u}} (h : IsSupercompact κ) :
    BAOmega2.Supercompact κ := by
  refine ⟨h.1, fun μ le ↦ ?_⟩
  obtain ⟨U, hU⟩ := h.2 μ.ord.ToType (le.trans_eq (mk_ord_toType μ).symm)
  exact OwnReading.measure (Equiv.refl _) hU

/-! ### The theorems -/

/-- Suppose that some κ is 2^κ-supercompact. Then there is a countable transitive set A such that
(A,∈) satisfies ZFC and Baumgartner's axiom for ℵ₂-dense sets of reals. -/
theorem model_of_power {κ : Cardinal.{u}} (h : IsPowerSupercompact κ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      IsZFC (fun x y : A ↦ x.1 ∈ y.1) ∧ Statement.BA (fun x y : A ↦ x.1 ∈ y.1) := by
  obtain ⟨N, hN⟩ := power_measure h
  obtain ⟨A, tr, ct, zfc, ba⟩ := ba_of_measure h.1 N hN
  exact ⟨A, tr, ct, isZFC_of _ zfc, Textbook.of_internal zfc ba⟩

theorem model_of_supercompact {κ : Cardinal.{u}} (h : IsSupercompact κ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      IsZFC (fun x y : A ↦ x.1 ∈ y.1) ∧ Statement.BA (fun x y : A ↦ x.1 ∈ y.1) :=
  model_of_power (supercompact_power h)

/-- The same without a change of the type universe, for a height θ above κ. -/
theorem model_below {κ θ : Cardinal.{u}} (h : IsPowerSupercompact κ) (inacc : θ.IsInaccessible)
    (lt : κ < θ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      IsZFC (fun x y : A ↦ x.1 ∈ y.1) ∧ Statement.BA (fun x y : A ↦ x.1 ∈ y.1) := by
  obtain ⟨N, hN⟩ := power_measure h
  obtain ⟨A, tr, ct, zfc, ba⟩ := ba_below h.1 N hN inacc lt
  exact ⟨A, tr, ct, isZFC_of _ zfc, Textbook.of_internal zfc ba⟩

end OwnReading
