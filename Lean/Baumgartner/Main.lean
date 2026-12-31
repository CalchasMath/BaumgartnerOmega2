import Baumgartner.Reflection

/-!
# Countable transitive models of ZFC and Baumgartner’s axiom at ω₂

The hypotheses and the conclusion are defined in `Baumgartner/Statement.lean`, which imports only
Mathlib. The reflection argument in the second proof gives a model height below κ.
-/

namespace Baumgartner

universe u

/-- The model is constructed at the height of the type universe of κ, seen one universe higher. -/
theorem fromPowerSupercompact : Statement.FromPowerSupercompact.{u} :=
  fun ⟨_, h⟩ ↦ OwnReading.model_of_power h

/-- Here the height of the model is an inaccessible cardinal below κ, and the universe is not
changed. -/
theorem fromSupercompact : Statement.FromSupercompact.{u} := fun ⟨_, h⟩ ↦
  let ⟨_, _, _, _, _, _, m⟩ := OwnReading.model_inside h
  m

end Baumgartner
