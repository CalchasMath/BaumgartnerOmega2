# The consistency of Baumgartner’s axiom at ℵ₂

[Manuscript](Manuscript/Baumgartner.pdf) · [LaTeX](Manuscript/Baumgartner.tex) · [Statement in Lean](Lean/Baumgartner/Statement.lean) · [Proof](Lean/Baumgartner/Main.lean)

A set of reals is $\aleph_2$-dense if it meets every nonempty open interval in exactly $\aleph_2$ points. Baumgartner asked whether it is consistent that there is, up to order isomorphism, exactly one such set.

**Theorem.** Suppose $\kappa$ is uncountable and there is a $\kappa$-complete normal fine ultrafilter on $P_\kappa(2^\kappa)$. There is a forcing of size at most $2^\kappa$ which preserves $\omega_1$ and the regularity of $\kappa$, makes $\kappa=\aleph_2$, and forces Baumgartner’s axiom at $\aleph_2$.

In particular,

$$
\operatorname{Con}(\mathsf{ZFC}+\text{there is a supercompact cardinal})
\ \Longrightarrow\
\operatorname{Con}(\mathsf{ZFC}+\mathrm{BA}_{\aleph_2}).
$$

## The argument

Consider two dense sets $X$ and $Y$. If we try to force an isomorphism by finite approximations, the one-point maps sending a fixed $x$ to different points of $Y$ already form an antichain. Which countably many images should we allow for each $x$?

Sections 2 and 3 give an answer assuming $\operatorname{nm}_{\omega_1}(\aleph_2)>\aleph_2$ and $2^{\aleph_0}\leq\aleph_2$. The same selection lemma gives the principle (∗∗) of Moore and Todorčević. Sections 4 through 9 give a countably closed forcing which establishes the matching inequality together with CH. The last step is the isomorphism construction.

## The formal proof

The [model theorem](Lean/Baumgartner/Main.lean) gives a countable transitive model of ZFC and the axiom from a supercompact cardinal. The [forcing theorem](Lean/BAOmega2/Baumgartner.lean) uses the single measure in the theorem above. Section 10 of the paper explains how the two results are related. The [guide to the proofs](verification/Review.md) gives the relevant definitions and lemmas.

With Lean 4.37.0 and Lake installed, run both checks from the repository root.

```sh
sh Lean/check.sh
sh Lean/check-fresh.sh
```

See the [Lean instructions](Lean/README.md) for the dependencies and the [verification record](verification/Results.md) for the results. The second command replays all imports in a fresh kernel environment.

To typeset the paper with Tectonic, run

```sh
cd Manuscript
SOURCE_DATE_EPOCH=0 tectonic Baumgartner.tex
```

The bibliography is included in the source.
