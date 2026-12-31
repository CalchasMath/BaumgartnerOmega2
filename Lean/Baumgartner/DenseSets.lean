module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Arithmetic

public section

/-!
# The axiom is not vacuous

If ℵ₀ ≤ κ ≤ 2^ℵ₀, then there is a κ-dense set of reals: a set which meets every nonempty open interval
in exactly κ points. So the inequality 2^ℵ₀ ≥ ℵ₂, which is a part of the axiom, guarantees that there
are ℵ₂-dense sets. (This is a theorem of ZFC, and hence it is true in every model of ZFC.)
-/

set_option autoImplicit false
open Cardinal Set

theorem exists_dense {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (le : κ ≤ 2 ^ ℵ₀) :
    ∃ X : Set ℝ, ∀ a b : ℝ, a < b → #(X ∩ Ioo a b : Set ℝ) = κ := by
  -- Choose κ points in every interval with rational endpoints.
  have pick : ∀ p : ℚ × ℚ, ∃ S : Set ℝ, #S ≤ κ ∧ (p.1 < p.2 → S ⊆ Ioo (p.1 : ℝ) p.2 ∧ #S = κ) := by
    intro p
    by_cases lt : p.1 < p.2
    · have big : κ ≤ #(Ioo (p.1 : ℝ) p.2) := by
        rw [mk_Ioo_real (by exact_mod_cast lt)]
        exact le
      obtain ⟨S, sub, eq⟩ := le_mk_iff_exists_subset.mp big
      exact ⟨S, eq.le, fun _ ↦ ⟨sub, eq⟩⟩
    · exact ⟨∅, (mk_eq_zero _).trans_le zero_le, fun l ↦ (lt l).elim⟩
  choose S small good using pick
  refine ⟨⋃ p, S p, fun a b lt ↦ le_antisymm ?_ ?_⟩
  · refine (mk_le_mk_of_subset inter_subset_left).trans ((mk_iUnion_le _).trans ?_)
    refine (mul_le_mul' (mk_le_aleph0.trans inf) (ciSup_le' small)).trans (mul_eq_self inf).le
  · obtain ⟨p, ap, pb⟩ := exists_rat_btwn lt
    obtain ⟨q, pq, qb⟩ := exists_rat_btwn pb
    obtain ⟨sub, eq⟩ := good (p, q) (by exact_mod_cast pq)
    refine eq.symm.trans_le (mk_le_mk_of_subset fun x hx ↦ ⟨mem_iUnion.mpr ⟨_, hx⟩, ?_⟩)
    exact ⟨ap.trans (sub hx).1, (sub hx).2.trans qb⟩
