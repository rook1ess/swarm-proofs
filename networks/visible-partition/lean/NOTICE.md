# Origin of the code

This development accompanies the paper *The finest visible partition of a sparse network*. It is licensed under the [Apache License, Version 2.0](../../../LICENSE).

Two files adapt code from the public [OpenAI math repository](https://github.com/openai/math) at commit `0364b3e06d1c3b91010358658966a9ae79491f15`, which is distributed under the Apache License, Version 2.0. A copy of that licence is in [LICENSE-OpenAI](LICENSE-OpenAI). The repository attributes its mathematical material to an internal OpenAI model.

| File here | Adapted from | Changes |
| --- | --- | --- |
| [`Astra/FiniteLaw.lean`](Astra/FiniteLaw.lean) | [`DilutedSpin/FiniteLaw.lean`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Probability/DilutedSpin/FiniteLaw.lean) | Specific Mathlib imports, `Astra` namespace, Lean 4.36 modules. The spin glass model and unrelated instances were removed. |
| [`Astra/Poisson.lean`](Astra/Poisson.lean) | [`ThreeState/PoissonCalculus.lean`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Probability/ThreeState/PoissonCalculus.lean) | Specific Mathlib imports, `Astra` namespace, Lean 4.36 modules. An unused namespace was removed. |

Both files name their source and the changes at the top. They contain general facts about probabilities on finite sets and about Poisson averages. The theorems of that repository on reconstruction on trees are not used. All other files were written for this development.
