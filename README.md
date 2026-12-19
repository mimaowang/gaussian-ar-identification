# Two counterexamples to identification of sampled Gaussian autoregressions

**Can the distribution of a quarterly series uniquely determine the monthly autoregression that generated it?** Even when the order is known, the answer can be no under either of two common ways of recording quarterly data.

This repository gives Lean proofs that disprove [Conjectures 1 and 2 of Marko Mlikota (2026, version 2, p. 2)](https://arxiv.org/pdf/2608.13224v2#page=3).

| Quarterly observation | Counterexample | Lean theorem |
| --- | --- | --- |
| The last month of each quarter | Two autoregressions of order five | `ExactTypes.reject_stock_identified_set` |
| The sum of all three months | Two autoregressions of order four | `ExactTypes.reject_flow_identified_set` |

The two rows use different pairs of models. Within each pair, the autoregressive coefficients and innovation variances differ, yet the observed series have the same joint distribution at every finite collection of dates. Both monthly models are stationary and Gaussian. Their dynamic roots are nonzero and have pairwise distinct cubes.

## How the proof works

Different monthly frequencies can look identical at quarter ends. To construct each pair, the proof also has to match the contribution of those frequencies to the observed covariances. Applying the same invertible filter to both quarterly series reduces this requirement to four polynomial equations. Integer bounds and the contraction mapping theorem establish an exact solution. The proof then constructs both Gaussian processes and verifies equality of the observed path laws.

The entire argument is in [MlikotaRefutation.lean](MlikotaRefutation.lean). The declarations `Cube.AR.stock_exact` and `Cube.AR.flow_exact` establish the two solutions. The declarations `Noise.stock_bad` and `Noise.flow_bad` give the corresponding processes. The last two theorems negate the original statements with their full quantifiers.

## Verification

This branch prepares the same two results for comparison with a standalone statement. It uses Lean and Mathlib 4.36.0. The [original proof](https://github.com/mimaowang/gaussian-ar-identification/tree/051c7aff18bfacfc6dcb1a1f0191b3baaaba77c8) uses 4.33.1.

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root.

```sh
lake exe cache get
lake --wfail build MlikotaRefutation
lake env leanchecker -v MlikotaRefutation
```

The build prints the axioms used by each final theorem. The expected list is `propext`, `Classical.choice` and `Quot.sound`. The last command replays the compiled proof module against its imports. Lean checks the integer certificates directly.

For Palomar, [Challenge.lean](Challenge.lean) collects the relevant definitions and states the two claims. Its two `sorry` placeholders mark the statements to compare. The proof in `MlikotaRefutation` is independent of this file. [comparator.json](comparator.json) identifies the declarations in the two modules. Running `lake build Challenge` separately produces the two expected placeholder warnings.

## Sources and authorship

Marko Mlikota posed the conjectures and characterized the candidate models. Bo Cowgill contributed the [Lean statements and definitions in PR #7949](https://github.com/google-deepmind/formal-conjectures/pull/7949). The two [definition files](FormalConjecturesForMathlib/Probability/TimeSeries) come unchanged from [the pinned revision](https://github.com/bocowgill/formal-conjectures/tree/e84642d13908c660fbd3993f565e472d65335dce/FormalConjecturesForMathlib/Probability/TimeSeries). The proof imports those definitions and establishes the negations of the [two conjectures](https://github.com/bocowgill/formal-conjectures/blob/e84642d13908c660fbd3993f565e472d65335dce/FormalConjectures/Arxiv/2608.13224/Identification.lean#L51-L72) independently.

**Han Wu**  
I worked with OpenAI Codex to develop the mathematical proof and formalize it in Lean. I also used ChatGPT and Codex for literature searches, drafting and verification. I am responsible for the proof and the code.

[Apache License 2.0](LICENSE) · [Citation](CITATION.cff)
