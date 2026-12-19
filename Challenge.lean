/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

Adapted from PR #7949. The declarations below retain the original definitions.
The statements negate the two conjectures.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Algebra.Ring.Parity

/-!
# Two counterexamples to identification from quarterly observations

Mlikota (arXiv:2608.13224v2, Conjectures 1 and 2) asks whether a stationary
Gaussian autoregression can be identified from snapshots or from sums.
The declarations below negate the statements formalized in Formal Conjectures
PR #7949 at e84642d13908c660fbd3993f565e472d65335dce.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace TimeSeries.Autoregression

/-- Integer-indexed real paths, with the product measurable space. -/
abbrev Path := ℤ → ℝ

/-- Real autoregressive coefficients of order at most `p`, with positive innovation variance. -/
structure Parameter (p : ℕ) where
  coefficient : Fin p → ℝ
  innovationVariance : ℝ≥0
  variance_pos : 0 < innovationVariance

/-- The polynomial $1-\sum_{j=1}^p\phi_jz^j$, viewed over the complex numbers. -/
def Parameter.polynomial {p : ℕ} (θ : Parameter p) : Polynomial ℂ :=
  1 - ∑ j : Fin p, Polynomial.C (θ.coefficient j : ℂ) * Polynomial.X ^ (j.val + 1)

/-- Stationary autoregressive parameters have no polynomial zero in the closed unit disk. -/
def Parameter.IsStationary {p : ℕ} (θ : Parameter p) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → θ.polynomial.eval z ≠ 0

/-- Exact order `p`: the coefficient at lag `p` is nonzero. -/
def Parameter.HasExactOrder {p : ℕ} (θ : Parameter p) : Prop :=
  ∃ j : Fin p, j.val + 1 = p ∧ θ.coefficient j ≠ 0

/-- Translating an integer-indexed path. -/
def shift (s : ℤ) (x : Path) : Path := fun t ↦ x (t + s)

/-- The innovation at time `t`, obtained as the autoregressive residual. -/
def innovation {p : ℕ} (θ : Parameter p) (t : ℤ) (x : Path) : ℝ :=
  x t - ∑ j : Fin p, θ.coefficient j * x (t - (j.val + 1 : ℕ))

/-- A centered stationary Gaussian AR law with independent $N(0,v)$ innovations.

The autoregressive equation holds pointwise because `innovation` is the residual map.
Stationarity is equality of the full path law under every integer translation.
-/
structure IsGaussianARLaw {p : ℕ} (θ : Parameter p) (μ : Measure Path) : Prop where
  probability : IsProbabilityMeasure μ
  stationary : ∀ s : ℤ, μ.map (shift s) = μ
  gaussian : IsGaussianProcess (fun t (x : Path) ↦ x t) μ
  centered : ∀ t : ℤ, ∫ x, x t ∂μ = 0
  independent_innovations : iIndepFun (innovation θ) μ
  innovation_law : ∀ t : ℤ, μ.map (innovation θ t) = gaussianReal 0 θ.innovationVariance

/-- Changing all odd-lag coefficient signs, with the same innovation variance. -/
def Parameter.signFlip {p : ℕ} (θ : Parameter p) : Parameter p where
  coefficient j := (-1) ^ (j.val + 1) * θ.coefficient j
  innovationVariance := θ.innovationVariance
  variance_pos := θ.variance_pos

/-- Stock observations: $y_t=x_{qt}$. -/
def snapshot (q : ℕ) (x : Path) : Path := fun t ↦ x ((q : ℤ) * t)

/-- Flow observations: $y_t=\sum_{s=0}^{q-1}x_{qt-s}$. -/
def blockSum (q : ℕ) (x : Path) : Path :=
  fun t ↦ ∑ s ∈ Finset.range q, x ((q : ℤ) * t - s)

/-- The candidate set compares actual observed path measures of Gaussian AR models.

There is no exact-order, powered-root, or variance-equality restriction on a competitor.
-/
def identifiedSet {p : ℕ} (observation : Path → Path) (μ : Measure Path) :
    Set (Parameter p) :=
  {θ | θ.IsStationary ∧ ∃ ν : Measure Path,
    IsGaussianARLaw θ ν ∧ ν.map observation = μ.map observation}

/-- The identified set under observation every `q` periods. -/
def stockIdentifiedSet (p q : ℕ) (μ : Measure Path) : Set (Parameter p) :=
  identifiedSet (snapshot q) μ

/-- The identified set under nonoverlapping sums of `q` consecutive periods. -/
def flowIdentifiedSet (p q : ℕ) (μ : Measure Path) : Set (Parameter p) :=
  identifiedSet (blockSum q) μ

/-- A root factorization with nonzero stationary dynamic roots and distinct `q`th powers.

The dynamic roots are reciprocals of the zeros of the autoregressive polynomial.
-/
def Parameter.HasDistinctPoweredRoots {p : ℕ} (θ : Parameter p) (q : ℕ) : Prop :=
  ∃ roots : Fin p → ℂ,
    θ.polynomial = ∏ i : Fin p, (1 - Polynomial.C (roots i) * Polynomial.X) ∧
    (∀ i, roots i ≠ 0 ∧ ‖roots i‖ < 1) ∧ Function.Injective (fun i ↦ roots i ^ q)

end TimeSeries.Autoregression
end

namespace ExactTypes
open MeasureTheory TimeSeries.Autoregression

set_option linter.unusedVariables false in
/-- Sampling every third value can fail to identify an order-five model. -/
theorem reject_stock_identified_set :
    ¬ (∀ {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (θ : Parameter p) (hstationary : θ.IsStationary) (hexact : θ.HasExactOrder)
    (hroots : θ.HasDistinctPoweredRoots q) (μ : Measure Path) (hμ : IsGaussianARLaw θ μ),
    stockIdentifiedSet p q μ = if Even q then {θ, θ.signFlip} else {θ}) := by
  sorry

set_option linter.unusedVariables false in
/-- Sums of three consecutive values can fail to identify an order-four model. -/
theorem reject_flow_identified_set :
    ¬ (∀ {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (θ : Parameter p) (hstationary : θ.IsStationary) (hexact : θ.HasExactOrder)
    (hroots : θ.HasDistinctPoweredRoots q) (μ : Measure Path) (hμ : IsGaussianARLaw θ μ),
    flowIdentifiedSet p q μ = {θ}) := by
  sorry

end ExactTypes
