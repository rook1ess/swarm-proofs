# Least-squares ultrametric fitting within a constant factor

Tianhao Huang · 1 January 2027 · [Hexagon 2701.00254](https://hexagonmath.org/2701.00254) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

![A noisy distance matrix, the tree the algorithm builds, the fitted distances, and its error against three linkage methods](figure/overview.png)

*(a) Noisy distances between ten points, where dark means similar. (b, c) The tree the algorithm builds and the distances it implies. (d) Squared error of three standard linkage methods divided by ours, on 60 random instances.*

## The problem

You have a measured distance $D_{ij}$ for every pair of $n$ points. You want a tree that explains them: two points that merge low in the tree are close, and two that merge high are far apart. The merge heights define a distance $U$ called an *ultrametric*. The task is to find the ultrametric that minimizes

$$\sum_{i<j}(U_{ij}-D_{ij})^2 .$$

Cavalli-Sforza and Edwards posed this in 1967 for evolutionary trees. It is NP-hard.

## The result

**Theorem 1.** There is a deterministic polynomial-time algorithm whose squared error is at most $800$ times the minimum.

| Problem | Best factor before | This paper |
| --- | --- | --- |
| Ultrametric, sum of squares | $O(\log n\log\log n)$ | $800$ |
| Tree metric, sum of squares | $O(\log n\log\log n)$ | $14400$ |
| Hierarchical correlation clustering | $25.7846$ | $21$ |

The same method gives a factor of $O(p)$ in the $\ell_p$ norm for every fixed rational $p\ge1$. Unless P = NP, neither least-squares problem has a polynomial-time approximation scheme, so a constant factor is the best kind of guarantee to hope for.

## The algorithm

1. Solve a linear program that gives each pair of points a probability distribution over merge heights.
2. Go through the heights from low to high. At height $s$, let $x_s(i,j)$ be the probability that $i$ and $j$ merge above $s$.
3. Merge two clusters whenever the average of $x_s$ between them is at most $1/12$.

The height at which two points first share a cluster is their distance in the output.

## What Lean verifies

The factor of $800$ is formalized in Lean 4 with Mathlib: 36 modules, about 4400 lines, no `sorry`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

To see exactly what is claimed, read [`Challenge.lean`](lean/Challenge.lean). It states the main theorems with all their definitions and imports only Mathlib.

| Statement | In Lean |
| --- | --- |
| The output is an ultrametric with squared error at most 800 times that of any ultrametric, for every exact LP optimum and every order of merges | [`Fit.approximation`](lean/Swarm/Main.lean) |
| LP optima, merge sequences and an optimal ultrametric exist | [`Fit.treefit_min`](lean/Swarm/Main.lean) |
| An executable version in exact rational arithmetic has the same bound | [`Fit.Rational.fit_sse`](lean/Swarm/Algorithm.lean) |
| Polynomial running time | Not formalized. The paper cites known results on linear programming |
| Other exponents, tree metrics, hierarchical correlation clustering, hardness | Not formalized. Proved in the paper |

## Reproduce

**Lean**, from `lean/`:

```sh
lake exe cache get
lake build
lake env lean Audit.lean    # prints the axioms behind every named theorem
```

**Figure**, from `figure/`. `plot` redraws it from the saved data, and `run` recomputes the 60 instances first.

```sh
pip install numpy scipy matplotlib
python make_fig.py plot
```

**Paper**, from `paper/`: run `pdflatex main.tex` three times.

## Who did what

The algorithm, the proof of Theorem 1, the proof for general exponents and the Lean development are by GPT Astra 6.3 (OpenAI). Claude Opus 5.6 (Anthropic) checked the proof of Theorem 1 independently, found the proofs for hierarchical correlation clustering and hardness, ran the experiment and drafted the paper. I set up and directed the work and am responsible for the content.

## Cite

```bibtex
@misc{huang2027ultrametric,
  title        = {Least-Squares Ultrametric Fitting within a Constant Factor},
  author       = {Tianhao Huang},
  year         = {2027},
  howpublished = {Hexagon preprint hexagon:2701.00254},
  url          = {https://hexagonmath.org/2701.00254}
}
```
