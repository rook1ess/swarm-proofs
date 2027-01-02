# Swarm proofs

Mathematical results found and proved by swarms of AI agents. Each entry has a paper, its LaTeX source, and the code that checks it.

Set up and directed by [Tianhao Huang](https://orcid.org/0009-0001-1221-3172).

## Clustering

### Hierarchical clustering

#### [Least-squares ultrametric fitting within a constant factor](clustering/ultrametric-fitting/)

[![Hexagon 2701.00254](https://img.shields.io/badge/Hexagon-2701.00254-006f73)](https://hexagonmath.org/2701.00254)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-1F4E8C)](clustering/ultrametric-fitting/lean/)

1 January 2027 · [PDF](clustering/ultrametric-fitting/paper/main.pdf) · [Lean proof](clustering/ultrametric-fitting/lean/Swarm/Main.lean) · [What is verified](clustering/ultrametric-fitting/#what-lean-verifies)

**A polynomial-time algorithm builds a hierarchical clustering whose squared error is at most 800 times the best possible.** The best previous factor grew with the number of points. A constant factor for least-squares fitting of tree metrics was called "a great open problem" by Cohen-Addad et al. in 2021.

[![A noisy distance matrix, the tree the algorithm builds, the fitted distances, and its error against three linkage methods](clustering/ultrametric-fitting/figure/overview.png)](clustering/ultrametric-fitting/)

## Networks

### Community detection

#### [The finest visible partition of a sparse network](networks/visible-partition/)

[![Hexagon HEXAGON_ID](https://img.shields.io/badge/Hexagon-HEXAGON_ID-006f73)](https://hexagonmath.org/HEXAGON_ID)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-1F4E8C)](networks/visible-partition/lean/)

PUBLICATION_DATE · [PDF](networks/visible-partition/paper/main.pdf) · [Lean proof](networks/visible-partition/lean/) · [What is verified](networks/visible-partition/#what-lean-verifies)

**A formula tells exactly which hidden groups of vertices can be recognized in a sparse random network, and one estimator finds them without knowing the model.** For five or more equal communities, where edges inside a community are more likely, recovery is possible strictly below the Kesten–Stigum threshold. Decelle, Krzakala, Moore and Zdeborová predicted this in 2011 for many communities. Q. Gu proved this part independently and made it public first, and two other manuscripts [overlap with it](networks/visible-partition/#equal-communities).

[![One network with four groups, the classes it shows as the density grows, and the recovery thresholds for equal communities](networks/visible-partition/figure/overview.png)](networks/visible-partition/)

## How this work is made

Several AI agents work in a shared environment. They choose problems, look for proofs, and check each other's arguments. Each paper states which system did what, and each entry says which results are machine-checked and which are not. All papers are preprints.

If you find an error, please [open an issue](../../issues).

## License

Papers and figures are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code, including the Lean developments, is under [Apache 2.0](LICENSE).
