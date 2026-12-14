# Partial formalization of Mixing of all orders within the orbits of a free group action

Lean 4.19.0, mathlib at the commit in lakefile.toml. All declarations below are in the namespace `Sliding`. In a checkout with Lean and the mathlib cache available, run

```sh
lake update
lake exe cache get
lake env python verify.py
```

The script takes the mathlib paths from the environment, omits local object paths and recompiles the twelve local modules in dependency order into an empty temporary directory. It treats warnings as errors. Each of the 87 named theorems has an explicit axiom query. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The recorded output is in [verification.txt](verification.txt).

## Dictionary

* `Test X` is a real-valued measurable function bounded in absolute value by one. The underlying probability space may be arbitrary. The deterministic step in `Letter μ` is a measure-preserving measurable equivalence. Its target sampling set is `B`, of positive measure, and its source set `A` is the inverse image of `B`. For a letter s these are the paper's D for the inverse of s and D for s, respectively. `K` implements the two branches of the displayed kernel.
* The head of a list is traversed first. Thus `run [s,t] f` applies the t-operator to f and then the s-operator. `exposed w` is the set of starting points encountering a free move on the deterministic path w. `Controls κ p η w` requires the probability lower bound, target-source overlaps for all pairs on w, and the all-pinned bound on every contiguous subword. The empty subword requires η(0) at least one. In the paper the fixed forest supplies these bounds for every reduced path.
* In `Tree.link a w b`, w is a branch-free connector with no interior observations. The root of a is kept. The empty path multiplies observations at the same root. `Tree.cond` evaluates the conditional subtree function and `Tree.value` its integral. The model allows arbitrary successive joins. The analytic laws apply without a hypothesis that all labels at a vertex differ.

## Theorems and hypotheses

| Modules | Content |
| --- | --- |
| SlideBasic, SlideKernel | Integrability, conditional means, preservation of integrals, exact squared-energy loss in `Letter.exact_drop`. |
| SlidePath, SlideBlock, SlideUniform | The all-pinned exceptional set and energy budget, the coarse block inequality in `blocks`, uniform convergence for all centered tests in `uniform_forgetting`. The proof uses C(0) = 0 and C(k+1) = 5 + 2 C(k), not the sharper numerical rate in the text. |
| SlideCovariance, SlideReversal | Centering arbitrary tests, the two-ended estimate `uniform_decoupling`, the trial expansion `Letter.edge_expansion`, exact adjoints and path reversal. |
| SlideTree, SlideMain | `Tree.reroot`, `Tree.trial_expansion`, `Tree.split`, `Tree.isolated`, `Tree.telescope`, `Tree.new_edge`. The telescope assumes each successive difference is a replacement on a path satisfying the length and control conditions. The new-edge estimate is four times the pinned mass for probability one. |
| SlideGram, SlideAverage, SlideDomains | The absolute Gram estimate, counting exceptional pairs by group differences and the trial-position estimate `domain_trial_average`. `PairEvents` is ordinary two-point mixing for each fixed pair of events in translated coordinates. `SmallTail` asks that masses be uniformly small outside finite sets of labels. The averaging test is allowed to vary with the sample size. |

The conclusions above are conditional only on the hypotheses specified by their Lean types. Existence and Borel choice of the ergodic forest, measurable simulation by slides, control of the distribution of trial positions, passage to the limiting action, weak transfer between orbit equivalence classes, and the rank-one construction are in the written proof. The two existence theorems themselves have not been formally verified. The finite rational checks one directory higher are separate from this audit.
