module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.Zorn
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-! # Bounds, countable fibres and codes

The least strict bound of a subset of a countable set has only countably
many possible values. This fact is used twice in the choice of codes
in the extension by the countably closed forcing.
-/

noncomputable section
open scoped Classical
universe u

namespace BAOmega2
open Set Cardinal Function

def CountableToOne {X : Type u} (f : X → X) : Prop :=
  ∀ y, {x | f x = y}.Countable

/-- Bijections used for indexing tests and for pairing the two selection coordinates. -/
def square (X : Type u) [Infinite X] : X × X ≃ X :=
  Classical.choice (Cardinal.eq.mp (by
    rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk_iff.mpr inferInstance)]))

def timesNat (X : Type u) [Infinite X] : X × ℕ ↪ X :=
  ((Embedding.refl X).prodMap (Infinite.natEmbedding X)).trans (square X).toEmbedding

abbrev OmegaOne : Type u := (ℵ_ (1 : Ordinal.{u})).ord.ToType

theorem mk_one : #OmegaOne.{u} = ℵ_ 1 := by rw [OmegaOne, mk_toType, card_ord]

theorem Bounds.initialCountable (b : OmegaOne.{u}) : (Iic b).Countable := by
  have h := mk_Iic_lt b (by rw [mk_one, Ordinal.type_toType])
    (mk_one.symm ▸ aleph0_le_aleph 1)
  rw [mk_one] at h
  exact countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp h))

namespace Bounds
variable {Y : Type u} [LinearOrder Y] [WellFoundedLT Y] [Nonempty Y]

/-- The first strict upper bound. The default is unused on bounded sets. -/
def bound (s : Set Y) : Y := by
  classical
  exact if h : ∃ b, ∀ y ∈ s, y < b then
    WellFoundedLT.min {b | ∀ y ∈ s, y < b} h
  else Classical.arbitrary Y

theorem boundedBy {s : Set Y} (hs : #s < Order.cof Y) :
    ∀ y ∈ s, y < bound s := by
  have hb := not_isCofinal_iff.mp (fun h => hs.not_ge (Order.cof_le h))
  rw [bound, dite_eq_left hb]
  exact wellFounded_lt.min_mem {b | ∀ y ∈ s, y < b} hb

private theorem bound_le {s : Set Y} {b : Y} (hb : ∀ y ∈ s, y < b) : bound s ≤ b := by
  rw [bound, dite_eq_left (show ∃ b, ∀ y ∈ s, y < b from ⟨b, hb⟩)]
  exact WellFoundedLT.min_le (s := {b | ∀ y ∈ s, y < b}) hb

/-- Map each cut to its first upper neighbor, including one final endpoint. -/
theorem few_bounds {U : Set Y} (hU : U.Countable) (h : #U < Order.cof Y) :
    (bound '' 𝒫 U).Countable := by
  let S := bound '' 𝒫 U
  let V := insert (bound U) U
  have nonempty (b : S) : {y ∈ V | b.val ≤ y}.Nonempty := by
    obtain ⟨T,hT,e⟩ := b.property
    exact ⟨_,mem_insert _ _,e ▸ bound_le (fun y hy => boundedBy h y (hT hy))⟩
  let key (b : S) := wellFounded_lt.min _ (nonempty b)
  have spec (b : S) : key b ∈ V ∧ b.val ≤ key b := wellFounded_lt.min_mem _ (nonempty b)
  have sep (b c : S) (l : b < c) : key b < key c := by
    obtain ⟨T,hT,e⟩ := c.property
    have w : ∃ y ∈ T, b.val ≤ y := by
      by_contra! bad
      exact l.not_ge (show c.val ≤ b.val from e ▸ bound_le bad)
    obtain ⟨y,hy,m⟩ := w
    have a : key b ≤ y := WellFoundedLT.min_le (s := {z ∈ V | b.val ≤ z})
      ⟨mem_insert_of_mem _ (hT hy),m⟩
    exact a.trans_lt ((show y < c.val from
      e ▸ boundedBy ((mk_le_mk_of_subset hT).trans_lt h) _ hy).trans_le (spec c).2)
  have : Countable V := (hU.insert _).to_subtype
  exact countable_coe_iff.mp (show StrictMono (fun b : S => (⟨key b,(spec b).1⟩ : V)) from
    fun _ _ l => sep _ _ l).injective.countable

end Bounds

/-- A tag, a position in its row and the code of a countable set. -/
def Sparse.triple (X : Type u) [Infinite X] : X × X × X ≃ X :=
  ((Equiv.refl X).prodCongr (square X)).trans (square X)

end BAOmega2
