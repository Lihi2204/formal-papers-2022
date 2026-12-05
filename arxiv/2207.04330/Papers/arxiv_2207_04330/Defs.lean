module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.FirstOrder.QuadraticLyapunov
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Multi-Model Federated Learning Setting, Objectives, and Assumptions

Core definitions, curvature preservation, minimizer existence on Hilbert spaces, heterogeneity gap,
Assumptions 1–4, and the convergence performance metric for Bhuyan, Moharir, and Joshi,
"Multi-Model Federated Learning with Provable Guarantees" (`arXiv:2207.04330v6`, Section 2).

## Main declarations

* `Papers.arxiv_2207_04330.clientLoss`, `Papers.arxiv_2207_04330.clientGrad`:
  per-client finite-sum empirical loss `F_k^(m)` and its gradient.
* `Papers.arxiv_2207_04330.globalLoss`, `Papers.arxiv_2207_04330.globalGrad`:
  global model loss `F^(m) = N⁻¹ ∑_k F_k^(m)` (Equation (1)) and its gradient.
* `Papers.arxiv_2207_04330.miniBatchGrad`:
  stochastic mini-batch gradient `∇F_k^(m)(w, ξ)` over a nonempty finite batch `ξ`.
* `Papers.arxiv_2207_04330.IsStrongConvexClients`,
  `Papers.arxiv_2207_04330.HasLipschitzGradClients`,
  `Papers.arxiv_2207_04330.HasBoundedStochGradAt`,
  `Papers.arxiv_2207_04330.HasPerSampleGradBound`:
  formal counterparts of Assumptions 1–4.
* `Papers.arxiv_2207_04330.existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2207_04330.globalMinimizer`,
  `Papers.arxiv_2207_04330.globalGrad_globalMinimizer`,
  `Papers.arxiv_2207_04330.heterogeneityGap`,
  `Papers.arxiv_2207_04330.heterogeneityGap_nonneg`:
  global minimizer existence/uniqueness on arbitrary Hilbert spaces and nonnegativity of `Γ^(m)`.
* `Papers.arxiv_2207_04330.perfMetric`:
  the expected-distance performance metric `Δ_P^(m)(t)` (Equation (2)).

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 2 (Equation (1), Assumptions 1–4, Equation (2)).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### Client, global, and mini-batch loss and gradient definitions -/

section LossScalarDefs

variable {H : Type*}

/-- Per-client empirical loss `F_k^(m)(w) = calN⁻¹ * ∑ y, f_{k,y}^(m)(w)` (`assump4`). -/
def clientLoss {M N calN : ℕ} (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (m : Fin M) (k : Fin N) (w : H) : ℝ :=
  (calN : ℝ)⁻¹ * ∑ y : Fin calN, fSample m k y w

/-- Definitional expansion of `clientLoss`. -/
theorem clientLoss_def {M N calN : ℕ} (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (m : Fin M) (k : Fin N) (w : H) :
    clientLoss fSample m k w = (calN : ℝ)⁻¹ * ∑ y : Fin calN, fSample m k y w := by
  rfl

/-- Evaluation of `clientLoss`. -/
@[simp, grind =]
theorem clientLoss_apply {M N calN : ℕ} (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (m : Fin M) (k : Fin N) (w : H) :
    clientLoss fSample m k w = (calN : ℝ)⁻¹ * ∑ y : Fin calN, fSample m k y w := by
  rfl

/-- Global objective `F^(m)(w) = N⁻¹ * ∑ k, F_k^(m)(w)` (`eqn1`). -/
def globalLoss {M N calN : ℕ} (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (m : Fin M) (w : H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, clientLoss fSample m k w

/-- Definitional expansion of `globalLoss`. -/
theorem globalLoss_def {M N calN : ℕ} (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (m : Fin M) (w : H) :
    globalLoss fSample m w = (N : ℝ)⁻¹ * ∑ k : Fin N, clientLoss fSample m k w := by
  rfl

/-- Evaluation of `globalLoss`. -/
@[simp, grind =]
theorem globalLoss_apply {M N calN : ℕ} (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (m : Fin M) (w : H) :
    globalLoss fSample m w = (N : ℝ)⁻¹ * ∑ k : Fin N, clientLoss fSample m k w := by
  rfl

end LossScalarDefs

section LossGradDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Per-client empirical gradient `∇F_k^(m)(w) = calN⁻¹ • ∑ y, ∇f_{k,y}^(m)(w)`. -/
def clientGrad {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (w : H) : H :=
  (calN : ℝ)⁻¹ • ∑ y : Fin calN, gradSample m k y w

/-- Definitional expansion of `clientGrad`. -/
theorem clientGrad_def {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (w : H) :
    clientGrad gradSample m k w = (calN : ℝ)⁻¹ • ∑ y : Fin calN, gradSample m k y w := by
  rfl

/-- Evaluation of `clientGrad`. -/
@[simp, grind =]
theorem clientGrad_apply {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (w : H) :
    clientGrad gradSample m k w = (calN : ℝ)⁻¹ • ∑ y : Fin calN, gradSample m k y w := by
  rfl

/-- Global gradient `∇F^(m)(w) = N⁻¹ • ∑ k, ∇F_k^(m)(w)`. -/
def globalGrad {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (w : H) : H :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, clientGrad gradSample m k w

/-- Definitional expansion of `globalGrad`. -/
theorem globalGrad_def {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (w : H) :
    globalGrad gradSample m w = (N : ℝ)⁻¹ • ∑ k : Fin N, clientGrad gradSample m k w := by
  rfl

/-- Evaluation of `globalGrad`. -/
@[simp, grind =]
theorem globalGrad_apply {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (w : H) :
    globalGrad gradSample m w = (N : ℝ)⁻¹ • ∑ k : Fin N, clientGrad gradSample m k w := by
  rfl

/-- Stochastic mini-batch gradient `∇F_k^(m)(w, ξ) = (#ξ)⁻¹ • ∑ y ∈ ξ, ∇f_{k,y}^(m)(w)`. -/
def miniBatchGrad {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (ξ : Finset (Fin calN)) (w : H) : H :=
  ProbabilityTheory.miniBatchAvg (fun y ↦ gradSample m k y w) ξ

/-- Definitional expansion of `miniBatchGrad`. -/
theorem miniBatchGrad_def {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (ξ : Finset (Fin calN)) (w : H) :
    miniBatchGrad gradSample m k ξ w =
      ProbabilityTheory.miniBatchAvg (fun y ↦ gradSample m k y w) ξ := by
  rfl

/-- Evaluation of `miniBatchGrad`. -/
@[simp, grind =]
theorem miniBatchGrad_apply {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (ξ : Finset (Fin calN)) (w : H) :
    miniBatchGrad gradSample m k ξ w = (#ξ : ℝ)⁻¹ • ∑ y ∈ ξ, gradSample m k y w := by
  rw [miniBatchGrad_def, ProbabilityTheory.miniBatchAvg_def]

/-- Full-batch `miniBatchGrad` over `Finset.univ` coincides with `clientGrad`. -/
theorem miniBatchGrad_univ {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (w : H) :
    miniBatchGrad gradSample m k Finset.univ w = clientGrad gradSample m k w := by
  simp [miniBatchGrad_apply, clientGrad_apply]

end LossGradDefs

/-! ### Assumptions 1–4 and performance metric -/

section Assumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Assumption 1** (`assump1`): all local client loss functions `F_k^(m)` are `μ`-strongly
convex on `Set.univ`. -/
def IsStrongConvexClients {M N calN : ℕ} (μ : ℝ)
    (fSample : Fin M → Fin N → Fin calN → H → ℝ) : Prop :=
  0 < μ ∧ ∀ (m : Fin M) (k : Fin N), StrongConvexOn univ μ (clientLoss fSample m k)

/-- Equational characterization of `IsStrongConvexClients`. -/
@[simp, grind =]
theorem isStrongConvexClients_iff {M N calN : ℕ} {μ : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ} :
    IsStrongConvexClients μ fSample ↔
      0 < μ ∧ ∀ (m : Fin M) (k : Fin N), StrongConvexOn univ μ (clientLoss fSample m k) :=
  Iff.rfl

/-- **Assumption 2** (`assump2`): all local client loss functions `F_k^(m)` are `L`-smooth with
gradient `clientGrad gradSample m k`. -/
def HasLipschitzGradClients {M N calN : ℕ} (L : ℝ)
    (fSample : Fin M → Fin N → Fin calN → H → ℝ)
    (gradSample : Fin M → Fin N → Fin calN → H → H) : Prop :=
  0 < L ∧
    (∀ (m : Fin M) (k : Fin N) (y : Fin calN) (w : H),
      HasFDerivAt (fSample m k y) (innerSL ℝ (gradSample m k y w)) w) ∧
    ∀ (m : Fin M) (k : Fin N),
      TauCeti.HasLipschitzGrad L (clientLoss fSample m k) (clientGrad gradSample m k)

/-- Equational characterization of `HasLipschitzGradClients`. -/
@[simp, grind =]
theorem hasLipschitzGradClients_iff {M N calN : ℕ} {L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H} :
    HasLipschitzGradClients L fSample gradSample ↔
      0 < L ∧
      (∀ (m : Fin M) (k : Fin N) (y : Fin calN) (w : H),
        HasFDerivAt (fSample m k y) (innerSL ℝ (gradSample m k y w)) w) ∧
      ∀ (m : Fin M) (k : Fin N),
        TauCeti.HasLipschitzGrad L (clientLoss fSample m k) (clientGrad gradSample m k) :=
  Iff.rfl

/-- Fréchet derivative of `clientLoss` equals `innerSL ℝ (clientGrad ...)` whenever each
per-sample loss is Fréchet differentiable. -/
theorem hasFDerivAt_clientLoss {M N calN : ℕ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hf : ∀ m k y w, HasFDerivAt (fSample m k y) (innerSL ℝ (gradSample m k y w)) w)
    (m : Fin M) (k : Fin N) (w : H) :
    HasFDerivAt (clientLoss fSample m k) (innerSL ℝ (clientGrad gradSample m k w)) w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ y : Fin calN, fSample m k y x)
      (∑ y : Fin calN, innerSL ℝ (gradSample m k y w)) w := by
    have h0 := HasFDerivAt.sum fun y (_ : y ∈ Finset.univ) ↦ hf m k y w
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact (Finset.sum_apply z _ (fun y ↦ fSample m k y)).symm
  have hsmul : HasFDerivAt (clientLoss fSample m k)
      ((calN : ℝ)⁻¹ • ∑ y : Fin calN, innerSL ℝ (gradSample m k y w)) w :=
    hsum.const_smul (calN : ℝ)⁻¹
  refine hsmul.congr_fderiv ?_
  ext v
  simp [clientGrad_apply]

/-- **Assumption 3** (`assump3`) at a point `w` and mini-batch size `s`: the expected squared norm
of the mini-batch gradient over uniform without-replacement batches of size `s` is bounded by
`G ^ 2`. -/
def HasBoundedStochGradAt {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (s : ℕ) (G : ℝ) (w : H) : Prop :=
  0 ≤ G ∧
    (Nat.choose calN s : ℝ)⁻¹ *
      ∑ ξ ∈ (Finset.univ : Finset (Fin calN)).powersetCard s,
        ‖miniBatchGrad gradSample m k ξ w‖ ^ 2 ≤ G ^ 2

/-- Equational characterization of `HasBoundedStochGradAt`. -/
@[simp, grind =]
theorem hasBoundedStochGradAt_iff {M N calN : ℕ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    {m : Fin M} {k : Fin N} {s : ℕ} {G : ℝ} {w : H} :
    HasBoundedStochGradAt gradSample m k s G w ↔
      0 ≤ G ∧
      (Nat.choose calN s : ℝ)⁻¹ *
        ∑ ξ ∈ (Finset.univ : Finset (Fin calN)).powersetCard s,
          ‖miniBatchGrad gradSample m k ξ w‖ ^ 2 ≤ G ^ 2 :=
  Iff.rfl

/-- **Assumption 4** (`assump4`): per-sample gradient norm squared is bounded affinely in the
client gradient norm squared: `‖∇f_{k,y}^(m)(w)‖ ^ 2 ≤ β₁ m + β₂ m * ‖∇F_k^(m)(w)‖ ^ 2` with
`0 ≤ β₁ m` and `1 ≤ β₂ m`. -/
def HasPerSampleGradBound {M N calN : ℕ} (β₁ β₂ : Fin M → ℝ)
    (gradSample : Fin M → Fin N → Fin calN → H → H) : Prop :=
  (∀ m : Fin M, 0 ≤ β₁ m ∧ 1 ≤ β₂ m) ∧
    ∀ (m : Fin M) (k : Fin N) (y : Fin calN) (w : H),
      ‖gradSample m k y w‖ ^ 2 ≤ β₁ m + β₂ m * ‖clientGrad gradSample m k w‖ ^ 2

/-- Equational characterization of `HasPerSampleGradBound`. -/
@[simp, grind =]
theorem hasPerSampleGradBound_iff {M N calN : ℕ} {β₁ β₂ : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H} :
    HasPerSampleGradBound β₁ β₂ gradSample ↔
      (∀ m : Fin M, 0 ≤ β₁ m ∧ 1 ≤ β₂ m) ∧
      ∀ (m : Fin M) (k : Fin N) (y : Fin calN) (w : H),
        ‖gradSample m k y w‖ ^ 2 ≤ β₁ m + β₂ m * ‖clientGrad gradSample m k w‖ ^ 2 :=
  Iff.rfl

/-- Positivity `0 < μ` extracted from `IsStrongConvexClients`. -/
theorem IsStrongConvexClients.pos {M N calN : ℕ} {μ : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ} (h : IsStrongConvexClients μ fSample) :
    0 < μ :=
  (isStrongConvexClients_iff.mp h).1

/-- Per-client strong convexity extracted from `IsStrongConvexClients`. -/
theorem IsStrongConvexClients.strongConvexOn {M N calN : ℕ} {μ : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ} (h : IsStrongConvexClients μ fSample)
    (m : Fin M) (k : Fin N) : StrongConvexOn univ μ (clientLoss fSample m k) :=
  (isStrongConvexClients_iff.mp h).2 m k

/-- Positivity `0 < L` extracted from `HasLipschitzGradClients`. -/
theorem HasLipschitzGradClients.pos {M N calN : ℕ} {L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (h : HasLipschitzGradClients L fSample gradSample) : 0 < L :=
  (hasLipschitzGradClients_iff.mp h).1

/-- Per-sample Fréchet differentiability extracted from `HasLipschitzGradClients`. -/
theorem HasLipschitzGradClients.hasFDerivAt {M N calN : ℕ} {L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (h : HasLipschitzGradClients L fSample gradSample)
    (m : Fin M) (k : Fin N) (y : Fin calN) (w : H) :
    HasFDerivAt (fSample m k y) (innerSL ℝ (gradSample m k y w)) w :=
  (hasLipschitzGradClients_iff.mp h).2.1 m k y w

/-- Per-client `L`-smoothness extracted from `HasLipschitzGradClients`. -/
theorem HasLipschitzGradClients.hasLipschitzGrad {M N calN : ℕ} {L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (h : HasLipschitzGradClients L fSample gradSample) (m : Fin M) (k : Fin N) :
    TauCeti.HasLipschitzGrad L (clientLoss fSample m k) (clientGrad gradSample m k) :=
  (hasLipschitzGradClients_iff.mp h).2.2 m k

/-- Nonnegativity `0 ≤ G` extracted from `HasBoundedStochGradAt`. -/
theorem HasBoundedStochGradAt.nonneg {M N calN : ℕ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    {m : Fin M} {k : Fin N} {s : ℕ} {G : ℝ} {w : H}
    (h : HasBoundedStochGradAt gradSample m k s G w) : 0 ≤ G :=
  (hasBoundedStochGradAt_iff.mp h).1

/-- Expected squared norm bound extracted from `HasBoundedStochGradAt`. -/
theorem HasBoundedStochGradAt.le {M N calN : ℕ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    {m : Fin M} {k : Fin N} {s : ℕ} {G : ℝ} {w : H}
    (h : HasBoundedStochGradAt gradSample m k s G w) :
    (Nat.choose calN s : ℝ)⁻¹ *
      ∑ ξ ∈ (Finset.univ : Finset (Fin calN)).powersetCard s,
        ‖miniBatchGrad gradSample m k ξ w‖ ^ 2 ≤ G ^ 2 :=
  (hasBoundedStochGradAt_iff.mp h).2

/-- Coefficient bounds `0 ≤ β₁ m` and `1 ≤ β₂ m` extracted from `HasPerSampleGradBound`. -/
theorem HasPerSampleGradBound.coeff_bounds {M N calN : ℕ} {β₁ β₂ : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (h : HasPerSampleGradBound β₁ β₂ gradSample) (m : Fin M) :
    0 ≤ β₁ m ∧ 1 ≤ β₂ m :=
  (hasPerSampleGradBound_iff.mp h).1 m

/-- Pointwise per-sample gradient bound extracted from `HasPerSampleGradBound`. -/
theorem HasPerSampleGradBound.le {M N calN : ℕ} {β₁ β₂ : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (h : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (y : Fin calN) (w : H) :
    ‖gradSample m k y w‖ ^ 2 ≤ β₁ m + β₂ m * ‖clientGrad gradSample m k w‖ ^ 2 :=
  (hasPerSampleGradBound_iff.mp h).2 m k y w

end Assumptions

section PerfMetric

variable {H : Type*} [NormedAddCommGroup H]

/-- Performance metric `Δ_P^(m)(t) = E[‖w_{P,t}^(m) - w_*^(m)‖]` (`eqn2`). -/
def perfMetric {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w : ℕ → Ω → Fin M → H) (wStar : Fin M → H) (m : Fin M) (t : ℕ) : ℝ :=
  ∫ ω, ‖w t ω m - wStar m‖ ∂P

/-- Definitional expansion of `perfMetric`. -/
theorem perfMetric_def {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w : ℕ → Ω → Fin M → H) (wStar : Fin M → H) (m : Fin M) (t : ℕ) :
    perfMetric P w wStar m t = ∫ ω, ‖w t ω m - wStar m‖ ∂P := by
  rfl

end PerfMetric

/-! ### Global curvature, Hilbert-space minimizers, and heterogeneity gap -/

section GlobalMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If every client loss is `μ`-strongly convex (`N ≥ 1`), then the global loss
`globalLoss fSample m` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_globalLoss {M N calN : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    (hconv : IsStrongConvexClients μ fSample) (m : Fin M) :
    StrongConvexOn univ μ (globalLoss fSample m) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have havg := Optimization.strongConvexOn_finset_avg (V := Fin N)
    (f := fun k w ↦ clientLoss fSample m k w) (μ := fun _ ↦ μ) (fun k ↦ hconv.2 m k)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin N ↦ μ) = μ := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ ⟨0, hN⟩)
    · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl
  rw [hinf] at havg
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa [globalLoss_apply, one_div] using havg.2 hx hy ha hb hab

/-- If every client loss has `L`-Lipschitz gradient, then the global loss `globalLoss fSample m`
has `L`-Lipschitz gradient `globalGrad gradSample m`. -/
theorem hasLipschitzGrad_globalLoss {M N calN : ℕ} (hN : 1 ≤ N) {L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hsmooth : HasLipschitzGradClients L fSample gradSample) (m : Fin M) :
    TauCeti.HasLipschitzGrad L (globalLoss fSample m) (globalGrad gradSample m) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have havg := Optimization.hasLipschitzGrad_finset_avg (V := Fin N)
    (f := fun k w ↦ clientLoss fSample m k w) (g := fun k w ↦ clientGrad gradSample m k w)
    (L := fun _ ↦ L) (fun k ↦ hsmooth.2.2 m k)
  have hLsum : (1 : ℝ) / Fintype.card (Fin N) * ∑ _k : Fin N, L = L := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  rw [hLsum] at havg
  refine ⟨havg.1, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := havg.hasFDerivAt w
    have hfun : (fun x ↦ (1 : ℝ) / (Fintype.card (Fin N) : ℝ) *
        ∑ i : Fin N, clientLoss fSample m i x) = globalLoss fSample m := by
      ext x
      simp [globalLoss_apply, one_div]
    have hg : ((1 : ℝ) / (Fintype.card (Fin N) : ℝ)) • ∑ i : Fin N, clientGrad gradSample m i w =
        globalGrad gradSample m w := by
      simp [globalGrad_apply, one_div]
    rw [hfun, hg] at hfd
    exact hfd
  · simpa [globalGrad_apply, one_div] using havg.lipschitz x y

/-- Every `μ`-strongly convex (`0 < μ`), `L`-smooth (`0 < L`) function on a complete real inner
product space admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {g : H → H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    ∃! xStar : H, IsMinOn f univ xStar := by
  by_cases hsub : Subsingleton H
  · refine ⟨0, fun y _ ↦ ?_, fun y _ ↦ Subsingleton.elim y 0⟩
    rw [Subsingleton.elim y 0]
    exact le_rfl
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    set α : ℝ := 1 / L
    have hα0 : 0 ≤ α := by positivity
    have hα_le : α ≤ 2 / (μ + L) := by
      rw [le_div_iff₀ (add_pos hμ hL)]
      dsimp only [α]
      field_simp [hL.ne']
      linarith
    have hmα : μ * α ≤ 1 := by
      dsimp only [α]
      rw [mul_one_div, div_le_one hL]
      exact hμL
    have hlip := TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad
      hμ hL hf hsmooth hα0 hα_le hmα
    set q : ℝ≥0 := Real.toNNReal (1 - μ * α)
    have hq_lt : q < 1 := by
      have hpos : 0 < μ * α := by positivity
      have h1 : 1 - μ * α < (1 : ℝ≥0) := by simpa using sub_lt_self (1 : ℝ) hpos
      exact (Real.toNNReal_lt_iff_lt_coe (sub_nonneg.mpr hmα)).2 h1
    have hcontr : ContractingWith q (fun x ↦ x - α • g x) := ⟨hq_lt, hlip⟩
    obtain ⟨xStar, hfix, _⟩ := hcontr.exists_fixedPoint (0 : H) (by simp)
    have hgx : g xStar = 0 := by
      have hsub0 : xStar - α • g xStar = xStar := hfix
      have hsm : α • g xStar = 0 := by
        have := sub_eq_zero.mpr hsub0.symm
        simpa [sub_sub_cancel] using this
      exact (smul_eq_zero.mp hsm).resolve_left (by positivity)
    have hmin : IsMinOn f univ xStar := by
      intro y _
      have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) y
      rw [hgx, inner_zero_left, add_zero] at htan
      have hnn : 0 ≤ μ / 2 * ‖y - xStar‖ ^ 2 := by positivity
      exact (le_add_of_nonneg_right hnn).trans htan
    refine ⟨xStar, hmin, fun y hy ↦ ?_⟩
    have hquad := hf.half_mul_norm_sub_sq_le_of_isMin hmin y
    have hyx : f y - f xStar ≤ 0 := sub_nonpos.mpr (hy (mem_univ xStar))
    have hnorm : ‖y - xStar‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Canonical global minimizer `w_*^(m)` of `globalLoss fSample m`. -/
def globalMinimizer {M N calN : ℕ}
    (fSample : Fin M → Fin N → Fin calN → H → ℝ) (m : Fin M) : H :=
  Classical.epsilon (fun w ↦ IsMinOn (globalLoss fSample m) univ w)

/-- Definitional specification of `globalMinimizer`: under `1 ≤ N`, `Assump1`, and `Assump2`,
`globalMinimizer fSample m` is the unique global minimizer of `globalLoss fSample m`. -/
theorem globalMinimizer_isMinOn [CompleteSpace H] {M N calN : ℕ} (hN : 1 ≤ N)
    {μ L : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample) (m : Fin M) :
    IsMinOn (globalLoss fSample m) univ (globalMinimizer fSample m) := by
  obtain ⟨w, hw, _⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hconv.1 hsmooth.1 (strongConvexOn_globalLoss hN hconv m)
    (hasLipschitzGrad_globalLoss hN hsmooth m)
  exact Classical.epsilon_spec ⟨w, hw⟩

/-- First-order stationarity at the global minimizer: `∇F^(m)(w_*^(m)) = 0`. -/
theorem globalGrad_globalMinimizer [CompleteSpace H] {M N calN : ℕ} (hN : 1 ≤ N)
    {μ L : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample) (m : Fin M) :
    globalGrad gradSample m (globalMinimizer fSample m) = 0 :=
  (hasLipschitzGrad_globalLoss hN hsmooth m).grad_eq_zero_of_isMin
    (globalMinimizer_isMinOn hN hconv hsmooth m)

/-- Uniqueness characterization of `globalMinimizer`. -/
theorem eq_globalMinimizer_of_isMinOn [CompleteSpace H] {M N calN : ℕ} (hN : 1 ≤ N)
    {μ L : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample) (m : Fin M)
    {w : H} (hw : IsMinOn (globalLoss fSample m) univ w) :
    w = globalMinimizer fSample m := by
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hconv.1 hsmooth.1 (strongConvexOn_globalLoss hN hconv m)
    (hasLipschitzGrad_globalLoss hN hsmooth m)
  exact (hu_uniq w hw).trans (hu_uniq _ (globalMinimizer_isMinOn hN hconv hsmooth m)).symm

/-- Canonical local minimizer `w_{k,*}^(m)` of `clientLoss fSample m k`. -/
def clientMinimizer {M N calN : ℕ}
    (fSample : Fin M → Fin N → Fin calN → H → ℝ) (m : Fin M) (k : Fin N) : H :=
  Classical.epsilon (fun w ↦ IsMinOn (clientLoss fSample m k) univ w)

/-- Specification of `clientMinimizer`. -/
theorem clientMinimizer_isMinOn [CompleteSpace H] {M N calN : ℕ}
    {μ L : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample) (m : Fin M) (k : Fin N) :
    IsMinOn (clientLoss fSample m k) univ (clientMinimizer fSample m k) := by
  obtain ⟨w, hw, _⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hconv.1 hsmooth.1 (hconv.2 m k) (hsmooth.2.2 m k)
  exact Classical.epsilon_spec ⟨w, hw⟩

/-- Heterogeneity gap `Γ^(m) = F^(m)(w_*^(m)) - N⁻¹ ∑ k, F_k^(m)(w_{k,*}^(m))` (`line 163`). -/
def heterogeneityGap {M N calN : ℕ}
    (fSample : Fin M → Fin N → Fin calN → H → ℝ) (m : Fin M) : ℝ :=
  globalLoss fSample m (globalMinimizer fSample m) -
    (N : ℝ)⁻¹ * ∑ k : Fin N, clientLoss fSample m k (clientMinimizer fSample m k)

omit [InnerProductSpace ℝ H] in
/-- Definitional expansion of `heterogeneityGap`. -/
theorem heterogeneityGap_def {M N calN : ℕ}
    (fSample : Fin M → Fin N → Fin calN → H → ℝ) (m : Fin M) :
    heterogeneityGap fSample m =
      globalLoss fSample m (globalMinimizer fSample m) -
        (N : ℝ)⁻¹ * ∑ k : Fin N, clientLoss fSample m k (clientMinimizer fSample m k) := by
  rfl

/-- Nonnegativity `0 ≤ Γ^(m)` (`line 163`). -/
theorem heterogeneityGap_nonneg [CompleteSpace H] {M N calN : ℕ}
    {μ L : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample) (m : Fin M) :
    0 ≤ heterogeneityGap fSample m := by
  rw [heterogeneityGap_def, globalLoss_apply, sub_nonneg]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  exact clientMinimizer_isMinOn hconv hsmooth m k (mem_univ _)

end GlobalMinimizer

end Papers.arxiv_2207_04330
