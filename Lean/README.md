# The Lean proofs

Begin with [Baumgartner/Statement.lean](Baumgartner/Statement.lean). It imports only Mathlib. The last two definitions state the hypotheses and the conclusion of the two theorems in [Baumgartner/Main.lean](Baumgartner/Main.lean).

* `Baumgartner.fromSupercompact` constructs a countable transitive model of ZFC and Baumgartner’s axiom at ω₂. The [reflection argument](Baumgartner/Reflection.lean) provides the height below the given supercompact.
* `Baumgartner.fromPowerSupercompact` starts from a single measure on $P_\kappa(2^\kappa)$. This construction uses the height supplied by moving to a larger Lean universe.
* The [forcing theorem](BAOmega2/Baumgartner.lean), `BAOmega2.realizes_of_measure`, uses the same single measure and needs no model height.

[Textbook.lean](Baumgartner/Textbook.lean) passes from arrays of bits to the model’s Dedekind cuts. [OwnReading.lean](Baumgartner/OwnReading.lean) compares the two formulations of ZFC and the measure hypotheses. [Intervals.lean](BAOmega2/Intervals.lean) treats ordinary subsets of the ambient real line. [DenseSets.lean](Baumgartner/DenseSets.lean) constructs a κ-dense set whenever ℵ₀ ≤ κ ≤ 2^ℵ₀.

For the combinatorics alone, see [SparseSelection.lean](Baumgartner/SparseSelection.lean) and [Pairing.lean](Baumgartner/Pairing.lean). These give the implication from the matching inequality at ω₂ to the principle (∗∗), including the formulation with one countable exceptional set for each function.

## Reproducing the checks

Use Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies. The first build downloads them unless they are already present at the specified revisions. From this directory run

```sh
sh check.sh
sh check-fresh.sh
```

The first command builds with warnings treated as errors, elaborates [Review.lean](Review.lean), checks the axiom dependencies of every declaration in the three local libraries with [CheckAxioms.lean](CheckAxioms.lean), prints the [named checks](Audit.lean), and replays the local modules. The second command replays [Baumgartner.lean](Baumgartner.lean) and its imports in a fresh Lean kernel environment. It takes more memory than an incremental build.

The three check files are separate from the proofs. For details see the [proof guide](../verification/Review.md) and [record of the checks](../verification/Results.md).

The [bundled library](TreeLibrary/README.md) includes the source attribution and license for the forcing and model theory used here.
