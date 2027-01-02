# Visible partitions and the block model threshold

Lean 4 formalization accompanying the paper *The finest visible partition of a sparse network*.

## Where to start

There are two sets of statements. Each statement file contains every definition it uses and imports only Mathlib, so it can be read on its own.

| | Sparse networks in general | The symmetric block model |
|---|---|---|
| Question | Which groups of vertices can be recognized in one network, whatever the model? | From which mean degree on can `q ≥ 5` equal communities be recovered? |
| Statements | [`Challenge.lean`](Challenge.lean) | [`BlockModel/Challenge.lean`](BlockModel/Challenge.lean) |
| In the paper | Theorems 1.1, 1.4, 1.5 (i), 1.6 (i) and 1.9, for graphs | Theorem 1.7 for `q ≥ 5` and `λ > 0` |
| Proof | [`Solution.lean`](Solution.lean) | [`BlockModel/Solution.lean`](BlockModel/Solution.lean) |
| Modules behind it | 1102, about 112,000 lines | 376, about 33,000 lines |

The two `comparator.json` files tell [Comparator](https://github.com/leanprover/comparator) to check that each `Solution` proves exactly what its `Challenge` states.

## Main statements

### Sparse networks in general

Labels are drawn independently from a law `p` on a finite set. Vertices with the labels `a` and `b` are joined with probability `t * B a b / (n - 1)`. All `p a` and `B a b` are positive, and `B` is symmetric; nothing else is assumed.

A partition of the labels is *equitable* if the labels of a class have the same mean intensity towards every class. Merging the labels of each class then gives a *quotient* of the model. Relative entropies are taken with respect to the null model, in which every pair is joined with probability `t / (n - 1)`.

| Declaration | Content |
|---|---|
| `visible_partitions` | At every density `t` there is a coarsest equitable partition `V_{t-}` whose quotient has the same limit `F t` of the relative entropy per vertex, and a coarsest one, `V_t`, whose quotient also has the same right derivative. Both become finer as `t` grows. |
| `splitting_densities` | They change at finitely many densities, fewer than there are labels. |
| `entropy_rate` | The relative entropy per vertex of a network with `n` vertices differs from `F t` by `O(n^(-1/2))`, uniformly on compact sets of densities. |
| `recovery` | Let `f` be a function of the labels. If `f` has a non-zero mean on a class of `V_{t-}`, some scores are correlated with `f`, with probability tending to one. If its means on the classes of `V_{t-}` vanish but not all those on the classes of `V_t`, the optimal probability of this stays away from `0` and `1`. If the means on the classes of `V_t` vanish, the correlation of every score with `f` tends to zero. |
| `told_apart` | Two labels can be told apart with probability tending to one if and only if they lie in different classes of `V_{t-}`. |
| `learning` | One sequence of maps, the same for all models and densities, finds the number of classes of `V_{t-}`, their probabilities, and `t` times the mean intensities between them, with an error of order `n^(-1/2)`. |
| `learning_rate` | Every sequence of estimators has an error of smaller order for at most countably many densities. |
| `contiguity` | The network and the network of the quotient by the partition just above `t` have bounded relative entropy in both directions and are mutually contiguous. So no test distinguishes them with error probabilities tending to zero. |

### The symmetric block model

There are `q` equally likely communities. Edges have probability `d / (n - 1) * (1 + lam * (q - 1))` inside a community and `d / (n - 1) * (1 - lam)` between two communities, with `0 < lam < 1`.

| Declaration | Content |
|---|---|
| `threshold_bounds` | The threshold satisfies `1 / lam ≤ d_* < 1 / lam ^ 2`. It is strictly below the Kesten–Stigum value for every `q ≥ 5`. |
| `threshold_iff` | The equation of belief propagation has an informative solution with non-negative Bethe potential if and only if `d ≥ d_*`. |
| `recovery_above`, `no_recovery_below` | Weak recovery succeeds with probability tending to one above `d_*`, and every estimator fails below it. |
| `at_threshold` | At `d_*` the optimal probability of weak recovery stays away from `0` and `1`. |
| `divergence_rate`, `divergence_pos` | The relative entropy per vertex differs by `O(n^(-1/2))` from the largest Bethe potential of a solution, for every `q ≥ 2`. For `q ≥ 5` this limit is positive exactly above `d_*`. |
| `weak_signal` | `lam ^ 2 * d_*` converges to a number strictly between `0` and `1` as `lam` decreases to zero. |

### More in the library

These results are proved in the library but are not part of the two statement files. They use the definitions of the library, where the edge probability is `t * B a b / n`.

| File | Declaration | Content |
|---|---|---|
| [`Visibility/EntropyLimit.lean`](Visibility/EntropyLimit.lean) | `SBM.entropy_limit` | The limit `F t` is the largest Bethe potential of a solution of belief propagation, for every model (the limit in Theorem 2.1, without fields, for graphs with one type of edge). |
| [`Visibility/GroupsSplitCase.lean`](Visibility/GroupsSplitCase.lean) | `Critical.split_quotient_fails` | In the model with two communities and the intensities 6 and 2, whose splitting density is 4, the network at this density is not contiguous to that of the quotient by `V_t`. So `contiguity` needs the partition just above `t`. |
| [`Visibility/Hidden.lean`](Visibility/Hidden.lean) | `unbounded_refinements`, `no_count` | At every given density, every model has refinements with arbitrarily many more labels, no two of them twins, whose networks are contiguous to its own. So the number of labels cannot be estimated. |
| [`Astra/SlopeCriterion.lean`](Astra/SlopeCriterion.lean) | `Sym.kink` | At `d_*` the limit of the relative entropy has left derivative zero and a positive right derivative. |
| [`Astra/EffectiveBracket.lean`](Astra/EffectiveBracket.lean) | `Scheme.finite_bracket` | A finite computation encloses `d_*` in an interval of length at most `2 / (N * lam ^ 2)`, for every `N ≥ 2`. |

## How the statements compare with the paper

- **Graphs only.** The paper allows finitely many types of relations among any numbers of vertices. Here the network is a simple graph with one type of edge. For the block model the communities are drawn independently.
- **Small networks.** Edge probabilities are cut off at `1`. This matters only for small `n`, and all statements are about large `n`.
- **Deterministic scores and estimators.** The paper also allows randomized ones, which do no better. The estimated probabilities in `learning` are not required to add up to one.
- **Slightly stronger than the paper.** In `recovery` the function of the labels need not have mean zero, and `contiguity` bounds the relative entropy in both directions.
- **The limit `F`.** `Challenge.lean` defines it as a limit of finite sums, as in the introduction of the paper. The block model file uses the formula with belief propagation, as in Theorem 1.7, and `divergence_rate` identifies the two.
- **Error probabilities.** `O_P(n^(-1/2))` is written out: for every `η > 0` there is a constant `C` such that the error is at most `C / √n` with probability at least `1 - η` for all large `n`.

## Not covered

- Relations among three or more vertices, and several types of relations.
- In Theorem 1.1: the two partitions for small and for large densities, and the sharper bound for the number of changes that follows from them.
- In Theorem 1.6 (i): the same bound for the mutual information.
- Part (ii) of Theorems 1.5 and 1.6: the limit law of the individual estimates, and the critical window.
- In Theorem 1.7: `q ≤ 4`, `λ < 0`, and the variational formula for the limit of `λ² d_*`. Communities of exactly equal size (Theorem 11.9) and several arities (Theorem 1.8).
- Computing time. The estimator in `learning` is a finite but very slow search.

## Build

Lean 4.36.0 and Mathlib v4.36.0 are pinned.

```sh
lake exe cache get
lake build                    # everything; three to four hours on a Windows desktop with 5 threads
lake build Solution           # only the general theorems
lake build BlockModel         # only the block model
lake env lean Audit.lean      # prints the axioms behind the main theorems
```

The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` outside the two `Challenge` files, where it marks the statements to be proved.

## Layout

| Folder | Content |
|---|---|
| [`Astra/`](Astra) | The proof for the symmetric block model. |
| [`Visibility/`](Visibility) | The proof for general networks. It uses 46 modules of `Astra/`. |
| [`VisiblePartition/`](VisiblePartition), [`BlockModel/`](BlockModel) | Copies of the definitions of the two statement files, and the derivation of the statements from the two libraries. |

## Origin and review

The theorems are those of the paper, [hexagon:2701.01528](https://hexagonmath.org/2701.01528). The recovery problem comes from Decelle, Krzakala, Moore and Zdeborová ([arXiv:1109.3041](https://arxiv.org/abs/1109.3041)).

The lower bound `1 / lam ≤ d_*` is weaker than a theorem of Y. Gu and Polyanskiy ([Comm. Math. Phys. 404, 2023](https://doi.org/10.1007/s00220-023-04851-1), Theorem 7). Other statements were found independently, and we claim no priority for them:

- Erichsen ([doi:10.5281/zenodo.25385661](https://doi.org/10.5281/zenodo.25385661)) proved the limit formula for one type of relations of any arity, and described `d_*` for every `q ≥ 2` by solutions of belief propagation. Both are [formalized in Lean](https://github.com/aserich/math/tree/93565792e9ce83fd458f61920a6f2b0f4d71d3cf/selection). The impossibility of recovery below `d_*` uses a theorem of Mossel, Sly and Sohn ([arXiv:2406.15957](https://arxiv.org/abs/2406.15957)) as a hypothesis, and the critical degree is left open. Our development does not use that code.
- The Information Theory Collaboration ([doi:10.5281/zenodo.25775318](https://doi.org/10.5281/zenodo.25775318)) proved recovery below the Kesten–Stigum value for `q ≥ 5` and large degrees, and gave another proof of `1 / lam ≤ d_*`. Both are also [checked in Lean](https://github.com/infotheorycollab/infotheorycollab.github.io/tree/91ed2caecbed9692c0d7c24b2ecbaf40e079047d/lean), with two theorems and the numerical inequalities as hypotheses.
- Q. Gu ([doi:10.5281/zenodo.25873386](https://doi.org/10.5281/zenodo.25873386)) proved `d_* < 1 / lam ^ 2` for every `q ≥ 5` and both signs of `lam`, and that the limiting accuracy at `d_*` exceeds `1 / q`. The manuscript also determines the limiting accuracy at every degree.

The formal proof follows the paper with changes. In particular it replaces the smoothing in Section 6 by a comparison of discrete experiments, and it uses finite sums wherever it can.

GPT Astra 6.3 (OpenAI) wrote `Astra/` and 936 of the 1095 modules in `Visibility/`. Claude Opus 5.6 (Anthropic) wrote the other 159, on the rate `n^(-1/2)`, recovery at the critical densities and contiguity for any number of classes, as well as the two statement files, the files that derive them, and the metadata. Tianhao Huang set up and directed the work. No person has reviewed the formalization independently.

Two files in `Astra/` adapt code from the public OpenAI math repository; see [NOTICE.md](NOTICE.md). Everything is licensed under [Apache 2.0](../../../LICENSE).
