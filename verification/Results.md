# Verification record

The build started with an empty project build directory and a cache of the ten dependencies in the [Lake manifest](../Lean/lake-manifest.json). Their Git revisions and tracked sources matched the pins. The 17 sources in [TreeLibrary](../Lean/TreeLibrary/README.md) and their license matched the cited upstream commit byte for byte.

## Results

| Check | Result |
| --- | --- |
| Lean 4.37.0, warnings treated as errors | Clean build passed |
| [Review.lean](../Lean/Review.lean) | Five expanded statement checks passed |
| [CheckAxioms.lean](../Lean/CheckAxioms.lean) | 5,169 declarations in 71 modules passed |
| [Audit.lean](../Lean/Audit.lean) and the review file | 220 named reports and five statement reports |
| Kernel replay | All 71 local and bundled modules passed |
| Fresh kernel replay | The root module and its transitive imports passed in a fresh environment |
| Tectonic 0.17.0 | 21 pages, all references resolved, no overfull boxes |

The declaration check covers 457 declarations in the 19 modules under `Baumgartner`, 3,538 in the 35 modules under `BAOmega2`, and 1,174 in the 17 modules under `NoAronszajn`. It includes auxiliary declarations. Each of the 225 named reports lists only `propext`, `Classical.choice` and `Quot.sound`. The large cardinal hypotheses are arguments of the theorems.

[Standard run](Lean.txt) · [Fresh run](Fresh.txt) · [Proof guide](Review.md)

Both replays use Lean’s own kernel. The logs omit platform and elapsed-time details. They can be reproduced with `sh Lean/check.sh` and `sh Lean/check-fresh.sh`. The order of build and replay messages can vary.

## Versions

* Lean `leanprover/lean4:v4.37.0`
* Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
* TauCeti `b31dc62b2a489c8c1f7904e3002eea3556927c88`
* NoAronszajnTrees `4697e13c82b4882d30f645f3a65900bb5427b58b`, included subset

## File integrity

Run the following from the repository root before rebuilding the paper.

```sh
shasum -a 256 -c verification/SHA256SUMS
```

The manifest covers all distributed files except the manifest itself.
