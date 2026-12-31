import Baumgartner

/-!
The checks below expand the forcing and model statements. The last two use the
definitions in Baumgartner.Statement, including the model's own Dedekind cuts.
This file is outside the proof library.
-/

set_option autoImplicit false

namespace Review
open Cardinal NoAronszajn Set TreeProperty TreeProperty.BV TreeProperty.Posets TauCeti.Forcing

section Sentence

variable {M : Type*} (E : M → M → Prop)

def successorCardinal (a b : M) :=
  IsOrdinal E b ∧ ¬ Injects E b a ∧ ∀ c, E c b → Injects E c a

def precedes (ω R x y : M) :=
  ∃ n, E n ω ∧ ¬Rel E R x n ∧ Rel E R y n ∧
    ∀ m, E m n → (Rel E R x m ↔ Rel E R y m)

def distinctRows (ω k R : M) :=
  ∀ x, E x k → ∀ y, E y k → x ≠ y → precedes E ω R x y ∨ precedes E ω R y x

def largeIntervals (ω k R : M) :=
  distinctRows E ω k R ∧
  (∀ x, E x k → (∃ y, E y k ∧ precedes E ω R y x) ∧
    (∃ z, E z k ∧ precedes E ω R x z)) ∧
  ∀ x, E x k → ∀ y, E y k → precedes E ω R x y →
    ∃ f, (IsFunction E f k k ∧ ∀ i j a, Rel E f i a → Rel E f j a → i = j) ∧
      ∀ i a, Rel E f i a → precedes E ω R x a ∧ precedes E ω R a y

def sentence :=
  ∃ ω a k, IsOmega E ω ∧ successorCardinal E ω a ∧ successorCardinal E a k ∧
    (∃ R, distinctRows E ω k R) ∧
    ∀ R S, largeIntervals E ω k R → largeIntervals E ω k S →
      ∃ f, IsBijection E f k k ∧ ∀ x y u v, Rel E f x u → Rel E f y v →
        (precedes E ω R x y ↔ precedes E ω S u v)

example : BAOmega2.Internal.BA E ↔ sentence E := Iff.rfl

end Sentence

universe u
variable {κ : Cardinal.{u}}

abbrev Space (κ : Cardinal.{u}) := ((2 : Cardinal.{u}) ^ κ).ord.ToType
abbrev Domain (κ : Cardinal.{u}) := {s : Set (Space κ) // #s < κ}

theorem model (unc : ℵ₀ < κ) (U : Ultrafilter (Domain κ))
    (complete : ∀ {I : Type u}, #I < κ → ∀ {A : I → Domain κ → Prop},
      (∀ i, ∀ᶠ z in (U : Filter (Domain κ)), A i z) → ∀ᶠ z in (U : Filter (Domain κ)), ∀ i, A i z)
    (fine : ∀ x : Space κ, ∀ᶠ z in (U : Filter (Domain κ)), x ∈ z.val)
    (normal : ∀ R : Space κ → Domain κ → Prop,
      (∀ᶠ z in (U : Filter (Domain κ)), ∃ x ∈ z.val, R x z) → ∃ x, ∀ᶠ z in (U : Filter (Domain κ)), R x z) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      ZFC (InSet A) ∧ sentence (InSet A) :=
  BAOmega2.ba_of_measure unc ⟨U,complete⟩ ⟨fine,normal⟩

/-- The forcing statement, without using a larger model height. -/
theorem forcing (sc : BAOmega2.Supercompact κ) :
    ∃ (Q : Type u) (_ : Preorder Q), Nonempty Q ∧ #Q ≤ 2 ^ κ ∧
      PreservesRegular (RegularCompletion Q) (ℵ_ 1) ∧ PreservesRegular (RegularCompletion Q) κ ∧
      Collapses Q (ℵ_ 1) κ ∧ BAOmega2.Internal.Solves (RegularCompletion Q) κ :=
  BAOmega2.realizes_of_supercompact sc

/-- This is an equivalence of statements in the ambient universe. -/
theorem calibration : BAOmega2.Internal.Solves Prop (ℵ_ 2) ↔
    (ℵ_ 2 : Cardinal.{0}) ≤ 2 ^ ℵ₀ ∧ ∀ X Y : Set ℝ,
      (∀ a b : ℝ, a < b → #(X ∩ Ioo a b : Set ℝ) = ℵ_ 2) →
      (∀ a b : ℝ, a < b → #(Y ∩ Ioo a b : Set ℝ) = ℵ_ 2) →
      Nonempty (X ≃o Y) :=
  BAOmega2.Calibration.realIntervals

/-- The single measure specified in Statement suffices for the forcing theorem. -/
theorem measureForcing (h : Statement.IsPowerSupercompact κ) :
    ∃ (Q : Type u) (_ : Preorder Q), Nonempty Q ∧ #Q ≤ 2 ^ κ ∧
      PreservesRegular (RegularCompletion Q) (ℵ_ 1) ∧ PreservesRegular (RegularCompletion Q) κ ∧
      Collapses Q (ℵ_ 1) κ ∧ BAOmega2.Internal.Solves (RegularCompletion Q) κ := by
  obtain ⟨M, hm⟩ := OwnReading.power_measure h
  exact BAOmega2.realizes_of_measure h.1 M hm

/-- The membership structure and its Dedekind cuts, starting from a supercompact. -/
theorem realLine (h : Statement.IsSupercompact κ) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      Statement.IsZFC (fun x y : A ↦ x.1 ∈ y.1) ∧ Statement.BA (fun x y : A ↦ x.1 ∈ y.1) :=
  Baumgartner.fromSupercompact.{u} ⟨κ, h⟩

#check BAOmega2.realizes_of_measure
#check BAOmega2.ba_below
#check BAOmega2.ba_of_supercompact
#print axioms forcing
#print axioms model
#print axioms calibration
#print axioms measureForcing
#print axioms realLine

end Review
