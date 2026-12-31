module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.Ordinal

@[expose] public section

/-!
# The statement of the model theorem

If there is a supercompact cardinal, then there is a countable transitive set A such that (A,∈)
is a model of ZFC in which 2^ℵ₀ ≥ ℵ₂ and any two ℵ₂-dense sets of reals are order isomorphic.

This file uses only Mathlib. It defines both the set theory and the assertion about Dedekind cuts
independently of the forcing argument. The proofs are in `Baumgartner/Main.lean`.
-/

set_option autoImplicit false
open Cardinal FirstOrder
universe u v

namespace Statement

/-! ## 1. Supercompact cardinals -/

/-- P_κ(X): all subsets of X with fewer than κ elements. -/
abbrev Pk (κ : Cardinal.{u}) (X : Type u) := {x : Set X // #x < κ}

/-- U is a κ-complete normal fine ultrafilter on P_κ(X). -/
structure NormalFine (κ : Cardinal.{u}) (X : Type u) (U : Ultrafilter (Pk κ X)) : Prop where
  /-- The intersection of fewer than κ sets in U belongs to U. -/
  complete : ∀ S : Set (Set (Pk κ X)), #S < κ → (∀ A ∈ S, A ∈ U) → ⋂₀ S ∈ U
  /-- Every a ∈ X belongs to almost every x. -/
  fine : ∀ a : X, {x : Pk κ X | a ∈ x.1} ∈ U
  /-- If f(x) ∈ x for almost every x, then f is constant almost everywhere. -/
  normal : ∀ f : Pk κ X → X, {x | f x ∈ x.1} ∈ U → ∃ a, {x | f x = a} ∈ U

/-- κ is supercompact: it is uncountable, and for every set X with at least κ elements there is a
κ-complete normal fine ultrafilter on P_κ(X). -/
def IsSupercompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∀ X : Type u, κ ≤ #X → ∃ U : Ultrafilter (Pk κ X), NormalFine κ X U

/-- κ is 2^κ-supercompact: it is uncountable, and there is a κ-complete normal fine ultrafilter on
P_κ(X), where X is the power set of κ. -/
def IsPowerSupercompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter (Pk κ (Set κ.ord.ToType)), NormalFine κ (Set κ.ord.ToType) U

/-! ## 2. Models of ZFC

The language of set theory has one binary relation symbol. Formulas and their truth in a structure
are those of Mathlib. -/

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language {∈}. -/
def setLanguage : Language := ⟨fun _ ↦ Empty, MemRel⟩

variable {M : Type v} (E : M → M → Prop)

/-- (M,E) as a structure for the language {∈}. -/
@[instance_reducible]
def asStructure {M : Type v} (E : M → M → Prop) : setLanguage.Structure M where
  funMap := fun f ↦ Empty.elim f
  RelMap := fun r ↦ match r with
    | .mem => fun v ↦ E (v 0) (v 1)

/-- The formula φ(x₀,…,xₙ₋₁) is true in (M,E) at v. -/
abbrev Sat {n : ℕ} (φ : setLanguage.Formula (Fin n)) (v : Fin n → M) : Prop :=
  @Language.Formula.Realize setLanguage M (asStructure E) _ φ v

/-- p is the ordered pair (a,b) = {{a},{a,b}}. -/
def IsPair (p a b : M) : Prop :=
  ∀ u, E u p ↔ (∀ z, E z u ↔ z = a) ∨ (∀ z, E z u ↔ z = a ∨ z = b)

/-- (a,b) ∈ r. -/
def Rel (r a b : M) : Prop := ∃ p, IsPair E p a b ∧ E p r

/-- f is a function from a to b: a subset of a × b with exactly one value for every x ∈ a. -/
def IsFunction (f a b : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsPair E p x y) ∧ ∀ x, E x a → ∃! y, Rel E f x y

/-- (M,E) is a model of ZFC. In Separation and in Replacement p is a list of parameters. -/
structure IsZFC : Prop where
  extensionality : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  foundation : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ¬ ∃ z, E z x ∧ E z y
  pairing : ∀ x y, ∃ z, ∀ u, E u z ↔ u = x ∨ u = y
  union : ∀ x, ∃ z, ∀ u, E u z ↔ ∃ y, E y x ∧ E u y
  power : ∀ x, ∃ z, ∀ u, E u z ↔ ∀ w, E w u → E w x
  infinity : ∃ x, (∃ e, E e x ∧ ∀ z, ¬ E z e) ∧
    ∀ y, E y x → ∃ s, E s x ∧ ∀ z, E z s ↔ E z y ∨ z = y
  separation : ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (p : Fin n → M) (x : M),
    ∃ z, ∀ u, E u z ↔ E u x ∧ Sat E φ (Fin.snoc (α := fun _ ↦ M) p u)
  replacement : ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (p : Fin n → M) (x : M),
    (∀ u, E u x → ∃! v, Sat E φ (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) p u) v)) →
    ∃ z, ∀ v, E v z ↔ ∃ u, E u x ∧
      Sat E φ (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) p u) v)
  /-- Every set x of nonempty sets has a choice function f : x → ⋃ x. -/
  choice : ∀ x, (∀ y, E y x → ∃ u, E u y) →
    ∃ f s, (∀ u, E u s ↔ ∃ y, E y x ∧ E u y) ∧ IsFunction E f x s ∧
      ∀ y u, Rel E f y u → E u y

/-! ## 3. Cardinals in a model

Everything in this section and in the next one is a statement about (M,E) in the language {∈}. In
particular all functions are elements of M. -/

/-- |a| ≤ |b|: some injective function maps a to b. -/
def Injects (a b : M) : Prop :=
  ∃ f, IsFunction E f a b ∧ ∀ x y z, Rel E f x z → Rel E f y z → x = y

/-- f is a bijection from a onto b. -/
def IsBijection (f a b : M) : Prop :=
  IsFunction E f a b ∧ ∀ y, E y b → ∃! x, Rel E f x y

def IsTransitive (a : M) : Prop := ∀ x, E x a → ∀ y, E y x → E y a

/-- a is an ordinal: a transitive set of transitive sets. -/
def IsOrdinal (a : M) : Prop := IsTransitive E a ∧ ∀ x, E x a → IsTransitive E x

/-- a is a limit ordinal, not zero. -/
def IsLimit (a : M) : Prop :=
  IsOrdinal E a ∧ (∃ x, E x a) ∧ ∀ x, E x a → ∃ y, E y a ∧ E x y

/-- w = ω, the least limit ordinal. -/
def IsOmega (w : M) : Prop := IsLimit E w ∧ ∀ x, E x w → ¬ IsLimit E x

/-- a = ω₁, the least ordinal which does not inject into ω. -/
def IsOmega1 (a : M) : Prop :=
  IsOrdinal E a ∧ ∃ w, IsOmega E w ∧ ¬ Injects E a w ∧ ∀ x, E x a → Injects E x w

/-- k = ω₂, the least ordinal which does not inject into ω₁. -/
def IsOmega2 (k : M) : Prop :=
  IsOrdinal E k ∧ ∃ a, IsOmega1 E a ∧ ¬ Injects E k a ∧ ∀ x, E x k → Injects E x a

/-- P is the power set of w. -/
def IsPower (w P : M) : Prop := ∀ s, E s P ↔ ∀ n, E n s → E n w

/-! ## 4. The real line of a model, and Baumgartner's axiom -/

/-- (Q,L) is a countable dense linear order without endpoints. By Cantor's theorem it is isomorphic
to the rationals. -/
structure Rationals (w Q L : M) : Prop where
  countable : Injects E Q w
  nonempty : ∃ q, E q Q
  irrefl : ∀ p, E p Q → ¬ Rel E L p p
  trans : ∀ p q r, E p Q → E q Q → E r Q → Rel E L p q → Rel E L q r → Rel E L p r
  total : ∀ p q, E p Q → E q Q → Rel E L p q ∨ p = q ∨ Rel E L q p
  dense : ∀ p q, E p Q → E q Q → Rel E L p q → ∃ r, E r Q ∧ Rel E L p r ∧ Rel E L r q
  below : ∀ p, E p Q → ∃ q, E q Q ∧ Rel E L q p
  above : ∀ p, E p Q → ∃ q, E q Q ∧ Rel E L p q

/-- x is a real, that is, a Dedekind cut: a nonempty proper initial segment of (Q,L) without a last
element. -/
structure Real (Q L x : M) : Prop where
  sub : ∀ q, E q x → E q Q
  nonempty : ∃ q, E q x
  proper : ∃ q, E q Q ∧ ¬ E q x
  down : ∀ p q, E p Q → E q x → Rel E L p q → E p x
  noMax : ∀ q, E q x → ∃ r, E r x ∧ Rel E L q r

/-- x < y for reals: x is a proper subset of y. -/
def Lt (x y : M) : Prop := x ≠ y ∧ ∀ q, E q x → E q y

/-- X is a k-dense set of reals: for all reals a < b there is a bijection from k onto X ∩ (a,b). -/
structure Dense (Q L k X : M) : Prop where
  real : ∀ x, E x X → Real E Q L x
  exact : ∀ a b, Real E Q L a → Real E Q L b → Lt E a b →
    ∃ S f, (∀ x, E x S ↔ E x X ∧ Lt E a x ∧ Lt E x b) ∧ IsBijection E f k S

/-- Some order isomorphism maps X onto Y. -/
def Isomorphic (X Y : M) : Prop :=
  ∃ f, IsBijection E f X Y ∧
    ∀ x x' y y', Rel E f x y → Rel E f x' y' → (Lt E x x' ↔ Lt E y y')

/-- Baumgartner's axiom at ω₂: 2^ℵ₀ ≥ ℵ₂, and any two ℵ₂-dense sets of reals are isomorphic.

The real line can be constructed from any countable dense linear order without endpoints. There is
one in the model, and the assertion is true for all of them. -/
def BA : Prop :=
  ∃ w k P, IsOmega E w ∧ IsOmega2 E k ∧ IsPower E w P ∧ Injects E k P ∧
    (∃ Q L, Rationals E w Q L) ∧
    ∀ Q L, Rationals E w Q L → ∀ X Y, Dense E Q L k X → Dense E Q L k Y → Isomorphic E X Y

/-! ## 5. The two statements -/

/-- There is a countable transitive set A such that (A,∈) is a model of ZFC and of the axiom. -/
def TransitiveModel : Prop :=
  ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
    IsZFC (fun x y : A ↦ x.1 ∈ y.1) ∧ BA (fun x y : A ↦ x.1 ∈ y.1)

/-- If some κ is 2^κ-supercompact, then there is such a model. -/
def FromPowerSupercompact : Prop :=
  (∃ κ : Cardinal.{u}, IsPowerSupercompact κ) → TransitiveModel

/-- If there is a supercompact cardinal, then there is such a model. -/
def FromSupercompact : Prop :=
  (∃ κ : Cardinal.{u}, IsSupercompact κ) → TransitiveModel

end Statement
