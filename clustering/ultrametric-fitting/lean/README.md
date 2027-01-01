# TreeFit: a verified 800-approximation for least-squares ultrametric fitting

Lean 4 formalization accompanying the paper *Least-Squares Ultrametric Fitting within a Constant Factor*.

## Where to start

[`Challenge.lean`](Challenge.lean) states the two main theorems together with every definition they use, and imports only Mathlib. It is the file to read if you want to know exactly what is proved. [`Solution.lean`](Solution.lean) points to the proofs, and `comparator.json` tells [Comparator](https://github.com/leanprover/comparator) to check that the two agree.

- `Fit.approximation`: take any exact optimum of the linear program and any order of legal merges. The output is an ultrametric, and its squared error is at most 800 times that of any ultrametric. The input is an arbitrary real matrix.
- `Fit.treefit_min`: for every input such an output exists, a best ultrametric exists, and the factor of 800 holds between the two.

## Main statements

| File | Declaration | Content |
|---|---|---|
| `Swarm/Main.lean` | `Fit.approximation` | Every exact optimum of the linear program and every legal order of merges give an ultrametric with squared error at most 800 times that of any ultrametric. |
| `Swarm/Main.lean` | `Fit.treefit_800`, `Fit.treefit_min` | LP optima, merge sequences and an optimal ultrametric exist. |
| `Swarm/Rounding.lean` | `Fit.rounding` | The rounded solution costs at most 779 times the LP cost, for every feasible LP solution. |
| `Swarm/Algorithm.lean` | `Fit.Rational.fit_800`, `Fit.Rational.fit_sse` | The same bound for an executable version in exact rational arithmetic. |
| `Swarm/Certificate.lean` | `Fit.Rational.certified_sound` | Correctness of a checker for LP solutions computed elsewhere. |
| `Swarm/Work.lean` | `Fit.Rational.reduction` | Size of the linear program and of its coefficients. |

`Mat ι` is `ι × ι → ℝ` for a finite linearly ordered type `ι`; only the entries with `i < j` are read. `Ultra U` says that `U` is nonnegative, symmetric, zero on the diagonal and satisfies the strong triangle inequality. `sse` is the sum of squared differences over `i < j`.

## Not covered

- Polynomial running time. The reference LP solver uses Fourier–Motzkin elimination, which can blow up. The paper relies on the known polynomial-time algorithms for rational linear programming.
- Exponents other than 2, hierarchical correlation clustering, tree metrics, and the hardness result.

## Build

Lean 4.36.0 and Mathlib v4.36.0 are pinned.

```sh
lake exe cache get
lake build
lake env lean Audit.lean      # prints the axioms used by every named theorem
```

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Try it

```sh
lake env lean --run Cli.lean solve examples/two.txt        # full algorithm, tiny inputs only
lake env lean --run Cli.lean check examples/certified.txt  # accepts a certified LP solution
lake env lean --run Cli.lean check examples/rejected.txt   # rejects it when the multipliers are removed (exit code 1)
```

Input format: the first line is the number of points; `d i j v` gives the value for a pair `i < j`; numbers are integers or fractions `a/b`; `#` starts a comment.

## Origin and review

The theorem and its proof first appeared in the paper, [hexagon:2701.00254](https://hexagonmath.org/2701.00254). The problem comes from Cavalli-Sforza and Edwards (1967). Cohen-Addad, Das, Kipouridis, Parotsidis and Thorup ([arXiv:2110.02807](https://arxiv.org/abs/2110.02807)) proved a constant factor for the sum of absolute errors and asked for one for least squares. The earlier factor for least squares was O(log n log log n), by Ailon and Charikar (2011). A search of titles and abstracts on arXiv and Hexagon on 1 January 2027 found no earlier constant factor for least squares, and no earlier formalization.

The formal proof follows the paper but replaces its integrals by finite sums.

GPT Astra 6.3 (OpenAI) found the algorithm and the proof and wrote the Lean development. Claude Opus 5.6 (Anthropic) checked the informal proof independently and wrote `Challenge.lean` and the metadata. Tianhao Huang set up and directed the work and understands parts of the argument. No other person has reviewed the formalization.

Licensed under [Apache 2.0](../../../LICENSE).
