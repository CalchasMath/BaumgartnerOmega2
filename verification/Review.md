# Reading the formal proof

The [statement of the model theorem](../Lean/Baumgartner/Statement.lean) imports only Mathlib. Start with the last four definitions, `BA`, `TransitiveModel`, `FromPowerSupercompact` and `FromSupercompact`. The two proofs are in [Main.lean](../Lean/Baumgartner/Main.lean).

## Which model and which real line?

In `Statement.TransitiveModel` the relation is membership on a countable transitive set $A$. In `Statement.IsZFC`, Separation and Replacement range over first-order formulas with parameters. The order used to form the reals can be any countable dense linear order without endpoints in $A$. For every pair of its Dedekind cuts $a<b$, the required bijection onto $X\cap(a,b)$ belongs to $A$. So does the isomorphism between the two dense sets.

| Question | Where to check it |
| --- | --- |
| What are the large cardinal assumptions? | [Statement.lean](../Lean/Baumgartner/Statement.lean) defines completeness by intersections, fineness by membership and normality by pressing down. [OwnReading.lean](../Lean/Baumgartner/OwnReading.lean) derives the hypotheses used in the forcing proof and checks the ZFC schemes and choice functions. |
| What does the forcing accomplish? | [RealizesBA](../Lean/BAOmega2/Baumgartner.lean) bounds the size of a nonempty preorder, preserves regularity at ω₁ and κ, collapses the gap and asserts `Internal.Solves` for the regular open algebra. [Review.measureForcing](../Lean/Review.lean) expands the conclusion directly from the single measure. |
| How are the rows interpreted? | [Models.lean](../Lean/BAOmega2/Models.lean) defines `Internal.BA`. The equality of this sentence with `Review.sentence` follows by definition. [Textbook.lean](../Lean/Baumgartner/Textbook.lean) constructs a countable dense order and proves that the sentence implies `Statement.BA` inside an arbitrary model of ZFC. |
| Why does the height suffice? | [Reflection.lean](../Lean/Baumgartner/Reflection.lean) finds δ < θ < κ, with δ carrying the required single measure and θ inaccessible. This proves `OwnReading.model_inside` and gives the result from a supercompact without using an inaccessible above it. |
| Where is a larger universe used? | [Baumgartner.lean](../Lean/BAOmega2/Baumgartner.lean) proves `ba_below` at a specified inaccessible height. The separate proof `ba_of_measure` uses `ChangeUniverse.transport` and `IsInaccessible.univ`. The forcing theorem itself requires no model height. |

[Review.lean](../Lean/Review.lean) checks the expanded statements after the proof has been built. `Review.realLine` starts with the supercompact hypothesis and displays the membership structure. `Review.calibration` uses the two-element algebra and actual subsets of ℝ. See [Intervals.lean](../Lean/BAOmega2/Intervals.lean) for this external comparison.

The passage from a general Boolean algebra to a model is in [Models.lean](../Lean/BAOmega2/Models.lean). The Boolean predicate `Full.large` asks for indices cofinal in κ between every ordered pair. The internal formula `Big` asks for an injection into that interval. The key steps are `ReadsBits.full`, `Match.iso`, `Solves.at` and `Solves.transitive_model`.

## The matching inequality and (∗∗)

[Pairing.lean](../Lean/Baumgartner/Pairing.lean) proves the equivalence of the matching inequality and the avoidance principle. [SparseSelection.lean](../Lean/Baumgartner/SparseSelection.lean) gives the proofs of Lemmas 2.1 and 2.2, Proposition 2.3 and Corollary 2.4 using only Mathlib. The theorem `Manuscript.commonException_iff` checks that the same exceptional set can be used for both clauses for each function. `Pairing.starstar_of_nm` gives the direct implication from the matching inequality at ω₂.

## Scope

The relative consistency implication uses the usual forcing theorem. The Lean results concern forcing and existence of models. They do not transform formal derivations of ZFC. In particular, `Schedule.solve` starts from an inaccessible κ and the closed preparation. It does not state Theorem 1.2 in isolation. The joint consequence with Martin’s axiom in Corollary 9.1 uses an external theorem.

## Proof map

Names in the remainder of this guide are in `BAOmega2` unless otherwise indicated. The paper uses generic extensions. The formalization works with Boolean values and conditions indexed by the measure space.

### The closed preparation, Sections 4–9

* [Network](../Lean/BAOmega2/Network.lean), [Ground](../Lean/BAOmega2/Ground.lean) and [Top](../Lean/BAOmega2/Top.lean) give restriction, replacement and the two chain condition calculations for the preparatory order. Check `Network.Force.limit_tail` and `Row.Reading.projection`. At an upper coordinate a positive output may depend on finitely many background conditions. [Supply](../Lean/BAOmega2/Supply.lean) turns decisions about earlier names into bounds at an address. The address may grow while the input stays fixed.
* [Master](../Lean/BAOmega2/Master.lean), [Echo](../Lean/BAOmega2/Echo.lean) and [Measure](../Lean/BAOmega2/Measure.lean) implement the copy directly with the measure. For the role played by the lifted embedding in the paper, see `Lift.Copy` in [Lift](../Lean/BAOmega2/Lift.lean). Its fields express restriction, image comparison below the master, imposition of a stronger copy and compatibility of prefix replacement. Check `MasterRow.master` and `Measured.Scheme.copy` to see how the structure is obtained.
* [Diagonal](../Lean/BAOmega2/Diagonal.lean) puts the preparatory condition, countably many outputs and countably many bounded prediction tables in one condition. In `Entry.miss` the restriction applies only to newly added outputs. The table test uses the earlier order. [Agreement](../Lean/BAOmega2/Agreement.lean) derives countable agreement, and [Functions](../Lean/BAOmega2/Functions.lean) interprets it for ordinary functions. [MatchingModel](../Lean/BAOmega2/MatchingModel.lean) is the separate internal matching sentence.
* In [Lift](../Lean/BAOmega2/Lift.lean) a family of conditions indexed by the measure space represents an upper condition. Check `strong_reduction` and `answers` within `Lift`. In [Ranks](../Lean/BAOmega2/Ranks.lean), `Book.ClosedAt.answer` bounds the decisions and `Book.ClosedAt.earlier` controls earlier outputs. In [Compare](../Lean/BAOmega2/Compare.lean), `Plan.Focus.same` puts the least-height group at one column. `Plan.Focus.choose` obtains an earlier answer and `Plan.advance` makes the move.
* For the limit case, read [Limits](../Lean/BAOmega2/Limits.lean) at `HeightData.Move.safe` and `HeightData.reset`. The actual upper/lower conditions enter at `Lift.Limit.interior`, `Lift.Limit.tracks`, `Compare.Plan.limit_bounded` and `Compare.Plan.Run.union`. A newly tracked column needs control only on a tail. `noInfiniteRun` controls the number of moves. The final preservation argument uses [Preservation](../Lean/BAOmega2/Preservation.lean) and `Compare.Preparation.preserves`. The packaged result is `Measured.force_of_measure`.

### The isomorphism construction, Sections 2–3

* [Bounds](../Lean/BAOmega2/Bounds.lean) and [Over](../Lean/BAOmega2/Over.lean) supply the countable codes and lists. [Free](../Lean/BAOmega2/Free.lean) contains `Sparsify.one`, `Sparsify.rows`, `Sparsify.select` and `FreeName.choose`. The finite maximum-rank argument is `FreeName.last`.
* The proof of the ccc is relative to the closed base in [Relative](../Lean/BAOmega2/Relative.lean). [Prediction](../Lean/BAOmega2/Prediction.lean) uses countable pools and tests of possible finite tuples. Look for `noRigid`, `vary` and `align` within `Relative.Prediction`. [Amalgamation](../Lean/BAOmega2/Amalgamation.lean) joins compatible finite maps. [Combined](../Lean/BAOmega2/Combined.lean) deals with limits by thinning finite supports to a common root and splicing disjoint tails.
* [Product](../Lean/BAOmega2/Product.lean) places a closed scheduling factor alongside the matching forcing. [Build](../Lean/BAOmega2/Build.lean) constructs the iteration. [Schedule](../Lean/BAOmega2/Schedule.lean) gives bounded codes for requests and places them at fresh coordinates. The final bookkeeping and preservation are in `Schedule.solve` in [Baumgartner](../Lean/BAOmega2/Baumgartner.lean). No preservation claim for every cardinal above κ is required.
