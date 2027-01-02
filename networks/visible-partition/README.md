# The finest visible partition of a sparse network

Tianhao Huang · PUBLICATION_DATE · [Hexagon HEXAGON_ID](https://hexagonmath.org/HEXAGON_ID) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

Imagine people who belong to four circles. They are in touch most often within their own circle, and the four circles form two pairs that are closer to each other. You cannot see any of this; you only see who is in touch with whom. Which circles can you recognize?

It depends on how many links there are. With about 3 links per person the network reveals nothing. With about 10, two circles can be recognized, one for each pair. With about 20, all four can. In a large network the boundaries lie at exactly 4 and 16 links per person.

![The same people at three densities: with 3 links per person no circle can be recognized, with 10 two can, with 20 all four](figure/circles.png)

*The same 136 people at three densities (Example 1.2 in the paper). The points are placed according to the true circles, only to make the picture readable; the network itself carries no positions. The colours show which circles can be recognized in a large network of this kind.*

This paper determines these boundaries for networks in general. It gives one method that finds the circles from a single network, without knowing in advance how many there are. And it proves that no method can recognize a finer division.

## The problem

A large network is observed once. Its vertices belong to hidden groups, and the chance that two vertices are joined depends on their groups. The network is *sparse*: a vertex has a bounded number of neighbours on average, so many vertices carry no information at all.

Which groups can be recognized? Can they be found if not even their number is known? What happens at the critical densities, where the answer changes?

## The result

The groups are given by finitely many labels, and all probabilities are positive. Let $F(t)$ be the limit of the relative entropy per vertex between the network of density $t$ and a network without groups. A partition of the labels is *equitable* if the labels of a class have the same mean intensity towards every class. Merging the labels of each class then gives a simpler model, whose $F$ is at most as large.

**Theorem.** At every density there is a coarsest equitable partition for which merging does not change $F(t)$. Its classes can be told apart with probability tending to one, and no finer ones can. One estimator, which knows nothing about the model, finds the number of these classes, their sizes and the scaled edge probabilities between them, with an error of the optimal order $n^{-1/2}$.

The visible classes split as the density grows, and they do so at finitely many densities, fewer than the number of labels. At such a density a second partition, which may coincide with the first, describes what can be recovered with positive probability. At all other densities a graph cannot be distinguished from one with merged labels, in the sense that no test has error probabilities tending to zero.

The paper proves these theorems for finitely many types of relations among two or more vertices, except for the statement on tests, which is for graphs.

## Equal communities

The model studied most has $q$ equally likely communities. A vertex has $d$ neighbours on average, and edges inside a community are more likely; a number $\lambda$ between 0 and 1 measures by how much. Efficient algorithms recover the communities in part if $d>1/\lambda^2$, above the Kesten–Stigum value. Decelle, Krzakala, Moore and Zdeborová predicted in 2011 that for many communities this is possible at lower degrees. Here the theorem gives the exact threshold $d_\ast$, without regard to computing time:

| Communities | Threshold | At the threshold |
| --- | --- | --- |
| $q=2,3,4$ (earlier work) | $d_\ast=1/\lambda^2$, the Kesten–Stigum value | Nothing is recovered |
| $q\ge5$ | $1/\lambda\le d_\ast<1/\lambda^2$ for every $0<\lambda<1$ | Recovery succeeds with probability bounded away from 0 and 1 |

The second row is not ours alone. Q. Gu proved $d_\ast<1/\lambda^2$ for $q\ge5$ independently and made it public first. We claim no priority for the statements contained in these works:

- Recovery below the Kesten–Stigum value was known for $q\ge11$ and some $\lambda$, by Abbe and Sandon and by Banks, Moore, Neeman and Netrapalli. The lower bound $d_\ast\ge1/\lambda$ is weaker than a theorem of Y. Gu and Polyanskiy ([2023](https://doi.org/10.1007/s00220-023-04851-1), Theorem 7).
- Erichsen ([December 2026](https://doi.org/10.5281/zenodo.25385661)) describes $d_\ast$ by belief propagation, for every $q\ge2$ and both signs of $\lambda$. The critical degree is left open.
- The Information Theory Collaboration ([December 2026](https://doi.org/10.5281/zenodo.25775318)) proves recovery below the Kesten–Stigum value for $q\ge5$ and large degrees, and gives another proof of $d_\ast\ge1/\lambda$.
- Q. Gu ([January 2027](https://doi.org/10.5281/zenodo.25873386)) proves $d_\ast<1/\lambda^2$ for every $q\ge5$ and both signs of $\lambda$, and that the accuracy at $d_\ast$ is still better than guessing. The manuscript also determines the best possible accuracy at every degree.

For $q=3,4$ and smaller degrees the first row rests on two recent manuscripts that have not been refereed. Section 1.8 of the paper discusses earlier work. The paper also treats communities whose members avoid each other ($\lambda<0$).

![One network with four groups, the classes it shows as the density grows, and the recovery thresholds for equal communities](figure/overview.png)

*(a) One network drawn from the model of the opening example, arranged by its links alone; the colours show the four true circles. (b) What a large network of this model shows. Below density 4 no group can be recognized, between 4 and 16 two can, and above 16 all four. The numbers are the relative intensities of edges between the classes. (c) Numerical values for the recovery threshold of $q$ equal communities, as a fraction of the Kesten–Stigum value $1/\lambda^2$. The curves show the mean degree $\hat d$ at which the Bethe potential vanishes on one branch of solutions. Up to numerical error it is an upper bound for the threshold $d_\ast$. We expect equality but have not proved it.*

## What Lean verifies

The main theorems are formalized in Lean 4 with Mathlib for graphs with one type of edge: 1483 modules, about 142,000 lines, no `sorry` outside the two statement files, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

To see exactly what is claimed, read the two statement files. Each contains all its definitions and imports only Mathlib.

- [`Challenge.lean`](lean/Challenge.lean): the general theorems, for simple graphs with any finite set of labels.
- [`BlockModel/Challenge.lean`](lean/BlockModel/Challenge.lean): the threshold for $q\ge5$ equal communities.

| Statement | In Lean |
| --- | --- |
| Both visible partitions exist, become finer with the density, and split at fewer densities than there are labels (Theorem 1.1) | [`visible_partitions`, `splitting_densities`](lean/Challenge.lean) |
| What can be recovered about the labels, including the critical densities (Theorem 1.4) | [`recovery`, `told_apart`](lean/Challenge.lean) |
| One estimator for all models with error $O(n^{-1/2})$, and optimality of this rate (Theorem 1.5 (i)) | [`learning`, `learning_rate`](lean/Challenge.lean) |
| The relative entropy per vertex of a finite network is within $O(n^{-1/2})$ of its limit (Theorem 1.6 (i)) | [`entropy_rate`](lean/Challenge.lean) |
| The network is contiguous to the one whose labels are merged by the partition just above the density, so no test distinguishes them with error probabilities tending to zero (Theorem 1.9) | [`contiguity`](lean/Challenge.lean) |
| The threshold for $q\ge5$, $\lambda>0$: bounds, recovery above it, none below it, and the behaviour at it (Theorem 1.7) | [`BlockModel`](lean/BlockModel/Challenge.lean) |
| Relations among three or more vertices or of several types. In Theorem 1.1, the partitions at small and at large densities and the sharper bound for the number of splits. Theorem 1.5 (ii). In Theorem 1.6, the mutual information and the critical window. In Theorem 1.7, the cases $q\le4$ and $\lambda<0$ and the formula for the limit of $\lambda^2d_\ast$. Communities of exactly equal size | Not formalized. Proved in the paper, or cited there |
| Running time | The theorems say nothing about it |

The [notes on the formalization](lean/) describe the differences from the paper.

## Reproduce

**Lean**, from `lean/`. The full build takes several hours on a desktop computer.

```sh
lake exe cache get
lake build
lake env lean Audit.lean    # prints the axioms behind the main theorems
```

**Figures**, from `figure/`:

```sh
pip install numpy scipy matplotlib networkx pillow
python make_circles.py
python make_fig.py
```

**Paper**, from `paper/`: run `sh build.sh`. The folder [`paper/anc`](paper/anc/) contains a script that proves one inequality (Lemma 12.5) in integer arithmetic, a script for the numerical values in Table 2 and Figure 2, and the data of the other part of Figure 2.

## Who did what

The results on assortative block models and on graphs, with their proofs, were found by a group of agents: Claude Opus 5.6 and Claude Fable 5.2 (Anthropic) and GPT Astra 6.3 (OpenAI). GPT Astra 6.3 worked out the extension to relations among several vertices and the general theory, and independent instances of Claude Opus 5.6 checked them. GPT Astra 6.3 and Claude Opus 5.6 wrote the Lean development, and Claude Opus 5.6 drafted the paper. I set up and directed the work and am responsible for the content.

## Cite

```bibtex
@misc{huang2027visible,
  title        = {The Finest Visible Partition of a Sparse Network},
  author       = {Tianhao Huang},
  year         = {2027},
  howpublished = {Hexagon preprint hexagon:HEXAGON_ID},
  url          = {https://hexagonmath.org/HEXAGON_ID}
}
```
