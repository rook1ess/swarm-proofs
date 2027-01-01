# Clustering proofs

Theorems about what clustering can and cannot do. Each entry has a paper, its LaTeX source, and the code that checks it.

By [Tianhao Huang](https://orcid.org/0009-0001-1221-3172).

## Results

### 01 · [Least-squares ultrametric fitting within a constant factor](01-least-squares-ultrametric-fitting/)

[![Hexagon 2701.00254](https://img.shields.io/badge/Hexagon-2701.00254-006f73)](https://hexagonmath.org/2701.00254)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-1F4E8C)](01-least-squares-ultrametric-fitting/lean/)

1 January 2027 · [PDF](01-least-squares-ultrametric-fitting/paper/main.pdf) · [Lean proof](01-least-squares-ultrametric-fitting/lean/Swarm/Main.lean) · [What is verified](01-least-squares-ultrametric-fitting/#what-lean-verifies)

**A polynomial-time algorithm builds a hierarchical clustering whose squared error is at most 800 times the best possible.** The best previous factor grew with the number of points. A constant factor for least-squares fitting of tree metrics was called "a great open problem" by Cohen-Addad et al. in 2021.

[![A noisy distance matrix, the tree the algorithm builds, the fitted distances, and its error against three linkage methods](01-least-squares-ultrametric-fitting/figure/overview.png)](01-least-squares-ultrametric-fitting/)

## How this work is made

The research is carried out by AI systems in a multi-agent environment that I set up and direct. Each paper states which system did what. Each entry says which results are machine-checked and which are not. All papers are preprints.

If you find an error, please [open an issue](../../issues).

## License

Papers and figures are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code, including the Lean developments, is under [Apache 2.0](LICENSE).
