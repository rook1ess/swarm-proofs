# TreeFit: a verified 800-approximation for least-squares ultrametric fitting

Lean 4 formalization accompanying the paper *Least-Squares Ultrametric Fitting within a Constant Factor*.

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
lake build Swarm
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
