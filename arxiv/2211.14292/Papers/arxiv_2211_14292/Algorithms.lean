/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Compression.Biased
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-!
# Federated Non-Convex Optimization Algorithms, Assumptions, and Biased Compressors

Formalization of the federated learning objective, stochastic gradient oracle assumptions,
biased compression instantiations, and federated error-feedback schemes from
Xiaoyun Li and Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with
Biased Compression*, `arXiv:2211.14292v1`):

- **Federated objective & smoothness**: client-averaged objective $f(\theta) = \frac{1}{n}
  \sum_{i=1}^n f_i(\theta)$ (`clientAvgObj`), client-averaged gradient `clientAvgGrad`,
  preservation of coordinate-free $L$-smoothness (`hasLipschitzGrad_clientAvg`), and
  `IsSmoothClients`.
- **Rate-parameterized compressors**: rate-parameterized Top-$K$ (`topKRateSupport`,
  `topKRateApply`, `isDeviateCompressor_topKRate`), uniform-block Grouped Sign
  (`isDeviateCompressor_groupedSignUniform`), and general-block Heavy-Sign
  (`isDeviateCompressor_heavySignRate`), building on `Optimization.IsDeviateCompressor` and
  upstream Borel measurability.
- **Federated algorithms & auxiliary sequences**: local SGD trajectories (`localTheta`,
  `localGrad`, `localDelta`, `avgDelta`), Fed-SGD with biased compression (`fedSgdBiasedTheta`),
  Fed-EF-SGD (`fedEfSgdSeq`), Fed-EF-AMS (`fedEfAmsSeq`, moving-average gradient `uncompressedMom`,
  error-accumulator moving average `errorMom`, second-moment denominator difference `invSqrtDiff`,
  and virtual iterates), partial-participation Fed-EF-SGD (`fedEfPartialSeq`), two-way compressed
  Fed-EF-SGD (`fedEfTwoWaySgdSeq`), and the competing stochastic quantizer (`stocQuantizerPMF`,
  `stocQuantizerApply`, `stocQuantizer_unbiased`, `stocQuantizer_sparsity_le`,
  `stocQuantizer_bits_sparsity_le`).
- **Stochastic assumptions & pseudocode sign discrepancy witness**: `HasBoundedVariance`,
  `HasCompressionDiscrepancy`, `HasBoundedGradients`, and
  `exists_pseudocode_ascent_counterexample` (demonstrating exponential divergence under the
  literal `+` update sign in the compiled pseudocode).

## Main declarations

- **Objective & smoothness**: `clientAvgObj`, `clientAvgGrad`, `hasLipschitzGrad_clientAvg`,
  `IsSmoothClients`.
- **Rate compressors**: `topKRateSupport`, `topKRateApply`, `isDeviateCompressor_topKRate`,
  `isDeviateCompressor_groupedSignUniform`, `isDeviateCompressor_heavySignRate`.
- **Algorithms & stochastic assumptions**: `localTheta`, `localGrad`, `localDelta`, `avgDelta`,
  `fedSgdBiasedTheta`, `FedEfSgdState`, `fedEfSgdSeq`, `FedEfAmsState`, `fedEfAmsSeq`,
  `uncompressedMom`, `errorMom`, `invSqrtDiff`, `FedEfPartialState`, `fedEfPartialSeq`,
  `FedEfTwoWayState`, `fedEfTwoWaySgdSeq`, `stocQuantizerPMF`, `stocQuantizerApply`,
  `stocQuantizer_unbiased`, `stocQuantizer_sparsity_le`, `stocQuantizer_bits_sparsity_le`,
  `HasBoundedVariance`, `HasCompressionDiscrepancy`, `HasBoundedGradients`,
  `exists_pseudocode_ascent_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- Eq. `\eqref{eq:opt}` & `\label{ass:smooth}`: `clientAvgObj`, `clientAvgGrad`,
  `hasLipschitzGrad_clientAvg`, `IsSmoothClients`.
- `\label{def:quant}`, Heavy-Sign proposition:
  `Optimization.IsDeviateCompressor`, `topKRateApply`, `isDeviateCompressor_topKRate`,
  `isDeviateCompressor_groupedSignUniform`, `isDeviateCompressor_heavySignRate`.
- `\label{alg:no-EF-SGD}`, `\eqref{def:stoc quantizer}`:
  `fedSgdBiasedTheta`, `fedEfSgdSeq`, `fedEfAmsSeq`, `fedEfPartialSeq`, `fedEfTwoWaySgdSeq`,
  `stocQuantizerApply`, `stocQuantizer_unbiased`, `stocQuantizer_sparsity_le`,
  `stocQuantizer_bits_sparsity_le`.
- `\label{ass:var}`, `\label{ass:boundgrad}`:
  `HasBoundedVariance`, `HasCompressionDiscrepancy`, `HasBoundedGradients`.

## Formalization Notes

- **Algorithm pseudocode update sign discrepancy**: In the compiled pseudocode of the three main
  algorithms,
  $\Delta_{t,i} = \theta_{t,i}^{(K+1)} - \theta_t = -\eta_l \sum_{k=1}^K g_{t,i}^{(k)}$ is
  combined with $\theta_{t+1} = \theta_t - \eta \overline{\widetilde{\Delta}}_t$, which produces
  gradient ascent $\theta_{t+1} = \theta_t + \eta \eta_l \sum_{i,k} g_{t,i}^{(k)}$; the
  convergence proofs use $\Delta_{t,i} = \theta_t - \theta_{t,i}^{(K+1)} = \eta_l \sum_{k=1}^K
  g_{t,i}^{(k)}$ (equivalently $\theta_{t+1} = \theta_t + \eta \overline{\widetilde{\Delta}}_t$).
  Counterexample formalized in `exists_pseudocode_ascent_counterexample`.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Federated objective and smoothness -/

section ObjectiveAndSmoothness

/-- Client-averaged federated objective $f(\theta) = \frac{1}{n}\sum_{i=1}^n f_i(\theta)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def clientAvgObj {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ

/-- Definitional unfolding of `clientAvgObj`. -/
theorem clientAvgObj_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    clientAvgObj f θ = (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ :=
  rfl

/-- Client-averaged gradient field $\nabla f(\theta) = \frac{1}{n}\sum_{i=1}^n \nabla f_i(\theta)$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def clientAvgGrad {n d : ℕ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i θ

/-- Definitional unfolding of `clientAvgGrad`. -/
theorem clientAvgGrad_def {n d : ℕ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    clientAvgGrad gradF θ = (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i θ :=
  rfl

/-- Client smoothness assumption: $0 \le L$ and each local objective $f_i$ has $L$-Lipschitz
gradient `gradF i`. -/
def IsSmoothClients {n d : ℕ} (L : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ L ∧ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i)

/-- Definitional unfolding of `IsSmoothClients`. -/
theorem isSmoothClients_def {n d : ℕ} (L : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothClients L f gradF =
      (0 ≤ L ∧ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :=
  rfl

@[simp, grind =]
theorem isSmoothClients_iff {n d : ℕ} {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsSmoothClients L f gradF ↔
      0 ≤ L ∧ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i) :=
  Iff.rfl

/-- Averaging $L$-smooth local objectives preserves coordinate-free $L$-smoothness on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasLipschitzGrad_clientAvg {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF) :
    TauCeti.HasLipschitzGrad L (clientAvgObj f) (clientAvgGrad gradF) := by
  refine ⟨hsmooth.1, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hsum_fderiv :
        HasFDerivAt (fun x ↦ ∑ i : Fin n, f i x)
          (∑ i : Fin n, innerSL ℝ (gradF i θ)) θ := by
      have hfun : (fun x ↦ ∑ i : Fin n, f i x) = ∑ i : Fin n, f i := by
        ext x
        simp
      rw [hfun]
      exact HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hsmooth.2 i).hasFDerivAt θ
    have hsmul := hsum_fderiv.const_smul (n : ℝ)⁻¹
    refine hsmul.congr_fderiv ?_
    ext v
    simp [clientAvgGrad_def, innerSL_apply_apply, map_sum]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [clientAvgGrad_def, Finset.univ_eq_empty, Finset.sum_empty, smul_zero, sub_self,
        norm_zero]
      exact mul_nonneg hsmooth.1 (norm_nonneg _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [clientAvgGrad_def, clientAvgGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc
        (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradF i θ₁ - gradF i θ₂)‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i θ₁ - gradF i θ₂‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L * ‖θ₁ - θ₂‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ (hsmooth.2 i).lipschitz θ₁ θ₂)
              (inv_nonneg.mpr hn_pos.le)
        _ = L * ‖θ₁ - θ₂‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']

end ObjectiveAndSmoothness

/-! ### Rate-parameterized biased compressors and measurability -/

section RateCompressors

/-- Top-$K$ coordinate support at compression rate $k \in (0, 1]$, retaining $r = \lceil k d \rceil$
largest-magnitude coordinates. -/
noncomputable def topKRateSupport (d : ℕ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  topKSupport (Fin d) (Nat.ceil (k * (d : ℝ))) x

/-- Top-$K$ coordinate sparsifier at compression rate $k \in (0, 1]$. -/
noncomputable def topKRateApply (d : ℕ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  topKApply (Fin d) (Nat.ceil (k * (d : ℝ))) x

/-- Rate-parameterized Top-$K$ sparsifier at rate $k \in (0, 1]$ is a biased
$\sqrt{1 - k}$-deviate compressor whenever $k d \le d$ and $1 \le d$. -/
theorem isDeviateCompressor_topKRate {d : ℕ} (hd : 1 ≤ d) {k : ℝ}
    (hk_pos : 0 < k) (hk_le : k ≤ 1) :
    IsDeviateCompressor (topKRateApply d k) (Real.sqrt (1 - k)) := by
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkd_pos : 0 < k * (d : ℝ) := mul_pos hk_pos hd_real
  have hkd_le : k * (d : ℝ) ≤ d := by nlinarith
  set r : ℕ := Nat.ceil (k * (d : ℝ))
  have hr_pos : 1 ≤ r := Nat.one_le_ceil_iff.mpr hkd_pos
  have hr_le : r ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact Nat.ceil_le.mpr hkd_le
  have hC := isDeviateCompressor_topK (ι := Fin d) hr_pos hr_le
  have hq_le : Real.sqrt (1 - (r : ℝ) / Fintype.card (Fin d)) ≤ Real.sqrt (1 - k) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.card_fin]
    have hceil : k * (d : ℝ) ≤ r := Nat.le_ceil (k * (d : ℝ))
    have hk_div : k ≤ (r : ℝ) / d := (le_div_iff₀ hd_real).mpr hceil
    linarith
  exact hC.mono hq_le ((Real.sqrt_lt' one_pos).mpr (by simpa using sub_lt_self 1 hk_pos))

/-- Grouped Sign compressor over uniform blocks of size $D \ge 1$ (`Fin M × Fin D → Fin M`) is a
biased $\sqrt{1 - 1 / D}$-deviate compressor. -/
theorem isDeviateCompressor_groupedSignUniform {M D : ℕ} (hD : 1 ≤ D) :
    IsDeviateCompressor (groupedSignApply (fun p : Fin M × Fin D ↦ p.1))
      (Real.sqrt (1 - (D : ℝ)⁻¹)) := by
  refine isDeviateCompressor_groupedSign (fun p : Fin M × Fin D ↦ p.1) hD fun g ↦ ?_
  have hfilt :
      (Finset.univ.filter fun p : Fin M × Fin D ↦ p.1 = g) =
        ({g} : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin D)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [blockSize_def, hfilt, Finset.card_product, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin, one_mul]

/-- Heavy-Sign compressor at Top-$K$ rate $k \in (0, 1]$ over blocks of size at most $D \ge 1$
is a biased $\sqrt{1 - k / D}$-deviate compressor. -/
theorem isDeviateCompressor_heavySignRate {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq ι] [DecidableEq κ] (grp : ι → κ) {D : ℕ}
    (hd : 1 ≤ Fintype.card ι) (hD : 1 ≤ D) (hblock : ∀ g : κ, blockSize grp g ≤ D)
    {k : ℝ} (hk_pos : 0 < k) (hk_le : k ≤ 1) :
    IsDeviateCompressor
      (heavySignApply grp (Nat.ceil (k * (Fintype.card ι : ℝ))))
      (Real.sqrt (1 - k / (D : ℝ))) := by
  let d_tot : ℕ := Fintype.card ι
  have hd_real : (0 : ℝ) < d_tot := Nat.cast_pos.mpr hd
  have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  set r : ℕ := Nat.ceil (k * (d_tot : ℝ))
  have hr_pos : 1 ≤ r := Nat.one_le_ceil_iff.mpr (mul_pos hk_pos hd_real)
  have hr_le : r ≤ d_tot := Nat.ceil_le.mpr (by nlinarith)
  have hC := isDeviateCompressor_heavySign grp hr_pos hr_le hD hblock
  have hq_le :
      Real.sqrt (1 - (r : ℝ) / ((d_tot : ℝ) * (D : ℝ))) ≤ Real.sqrt (1 - k / (D : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hceil : k * (d_tot : ℝ) ≤ r := Nat.le_ceil (k * (d_tot : ℝ))
    have hdiv : k / (D : ℝ) ≤ (r : ℝ) / ((d_tot : ℝ) * (D : ℝ)) := by
      rw [div_le_div_iff₀ hD_real (mul_pos hd_real hD_real)]
      nlinarith
    linarith
  have hlt : 1 - k / (D : ℝ) < 1 := by linarith [div_pos hk_pos hD_real]
  exact hC.mono hq_le ((Real.sqrt_lt' one_pos).mpr (by simpa using hlt))

end RateCompressors

/-! ### Local SGD updates and federated algorithms -/

section Algorithms

/-- Local SGD trajectory $\theta_{t,i}^{(k)}$ for client $i$ in round $t$, initialized at
$\theta_{t,i}^{(0)} = \theta_t$ and updated by
$\theta_{t,i}^{(k+1)} = \theta_{t,i}^{(k)} - \eta_l g_{t,i}^{(k)}(\theta_{t,i}^{(k)})$. -/
def localTheta {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (i : Fin n) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, ω => θ_t ω
  | k + 1, ω =>
      let prev := localTheta θ_t g t η_l i k ω
      prev - η_l • g t i k ω prev

@[simp, grind =]
theorem localTheta_zero {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (i : Fin n) (ω : Ω) :
    localTheta θ_t g t η_l i 0 ω = θ_t ω :=
  rfl

@[simp, grind =]
theorem localTheta_succ {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    localTheta θ_t g t η_l i (k + 1) ω =
      localTheta θ_t g t η_l i k ω - η_l • g t i k ω (localTheta θ_t g t η_l i k ω) :=
  rfl

/-- Stochastic gradient $g_{t,i}^{(k)}$ evaluated at local iterate $\theta_{t,i}^{(k)}$. -/
def localGrad {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  g t i k ω (localTheta θ_t g t η_l i k ω)

@[simp, grind =]
theorem localGrad_def {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    localGrad θ_t g t η_l i k ω = g t i k ω (localTheta θ_t g t η_l i k ω) :=
  rfl

/-- Local descent increment $\Delta_{t,i} = \theta_t - \theta_{t,i}^{(K)} =
\eta_l \sum_{k=0}^{K-1} g_{t,i}^{(k)}$. -/
def localDelta {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (K : ℕ) (i : Fin n) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  η_l • ∑ k ∈ Finset.range K, localGrad θ_t g t η_l i k ω

theorem localDelta_def {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (K : ℕ) (i : Fin n) (ω : Ω) :
    localDelta θ_t g t η_l K i ω = η_l • ∑ k ∈ Finset.range K, localGrad θ_t g t η_l i k ω :=
  rfl

/-- Telescope identity $\theta_t - \theta_{t,i}^{(K)} = \Delta_{t,i}$. -/
theorem sub_localTheta_eq_localDelta {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (K : ℕ) (i : Fin n) (ω : Ω) :
    θ_t ω - localTheta θ_t g t η_l i K ω = localDelta θ_t g t η_l K i ω := by
  induction K with
  | zero => simp [localDelta]
  | succ k ih =>
    rw [localDelta, Finset.sum_range_succ, smul_add, ← localDelta, ← ih, localTheta_succ,
      localGrad]
    abel_nf

/-- Client-averaged local descent increment $\overline{\Delta}_t = \frac{1}{n}\sum_{i=1}^n
\Delta_{t,i}$. -/
noncomputable def avgDelta {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (K : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, localDelta θ_t g t η_l K i ω

theorem avgDelta_def {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (η_l : ℝ) (K : ℕ) (ω : Ω) :
    avgDelta θ_t g t η_l K ω = (n : ℝ)⁻¹ • ∑ i : Fin n, localDelta θ_t g t η_l K i ω :=
  rfl

/-- Fed-SGD with direct biased compression (without error feedback):
$\theta_{t+1} = \theta_t - \eta \cdot \frac{1}{n}\sum_{i=1}^n \mathcal{C}(\Delta_{t,i})$. -/
noncomputable def fedSgdBiasedTheta {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, ω => θ₀ ω
  | t + 1, ω =>
      let prev := fedSgdBiasedTheta θ₀ C g K η η_l t ω
      let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (fun ω' ↦
        fedSgdBiasedTheta θ₀ C g K η η_l t ω') g t η_l K i ω)
      prev - η • avgComp

@[simp, grind =]
theorem fedSgdBiasedTheta_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedSgdBiasedTheta θ₀ C g K η η_l 0 ω = θ₀ ω :=
  rfl

theorem fedSgdBiasedTheta_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedSgdBiasedTheta θ₀ C g K η η_l (t + 1) ω =
      fedSgdBiasedTheta θ₀ C g K η η_l t ω -
        η • ((n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (fun ω' ↦
          fedSgdBiasedTheta θ₀ C g K η η_l t ω') g t η_l K i ω)) :=
  rfl

/-- State of Fed-EF-SGD at round $t$: global iterate $\theta_t$ and local error accumulators
$e_{t,i}$. -/
@[ext]
structure FedEfSgdState (n d : ℕ) where
  /-- Global model iterate $\theta_t$. -/
  theta : EuclideanSpace ℝ (Fin d)
  /-- Per-client residual error accumulators $e_{t,i}$. -/
  err : Fin n → EuclideanSpace ℝ (Fin d)

/-- State trajectory of Fed-EF-SGD starting from $\theta_0$ and $e_{0,i} = 0$. -/
noncomputable def fedEfSgdSeq {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) : ℕ → Ω → FedEfSgdState n d
  | 0, ω => ⟨θ₀ ω, fun _ ↦ 0⟩
  | t + 1, ω =>
      let st := fedEfSgdSeq θ₀ C g K η η_l t ω
      let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
        (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω
      let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
      let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n, Δtilde i
      ⟨st.theta - η • avgComp, fun i ↦ st.err i + Δ i - Δtilde i⟩

@[simp, grind =]
theorem fedEfSgdSeq_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfSgdSeq θ₀ C g K η η_l 0 ω = ⟨θ₀ ω, fun _ ↦ 0⟩ :=
  rfl

theorem fedEfSgdSeq_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    let st := fedEfSgdSeq θ₀ C g K η η_l t ω
    let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
      (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω
    let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
    fedEfSgdSeq θ₀ C g K η η_l (t + 1) ω =
      ⟨st.theta - η • ((n : ℝ)⁻¹ • ∑ i : Fin n, Δtilde i),
        fun i ↦ st.err i + Δ i - Δtilde i⟩ :=
  rfl

/-- Error-feedback conservation law $\widetilde{\Delta}_{t,i} + e_{t+1,i} = \Delta_{t,i} + e_{t,i}$
for Fed-EF-SGD. -/
theorem fedEfSgd_comp_add_err_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    let st := fedEfSgdSeq θ₀ C g K η η_l t ω
    let st' := fedEfSgdSeq θ₀ C g K η η_l (t + 1) ω
    let Δ := localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω
    C (Δ + st.err i) + st'.err i = Δ + st.err i := by
  dsimp only
  rw [fedEfSgdSeq]
  module

/-- Virtual iterate sequence $x_t = \theta_t - \eta \overline{e}_t$ for Fed-EF-SGD, satisfying
$x_{t+1} = x_t - \eta \overline{\Delta}_t$. -/
noncomputable def fedEfSgdVirtual {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let st := fedEfSgdSeq θ₀ C g K η η_l t ω
  st.theta - η • ((n : ℝ)⁻¹ • ∑ i : Fin n, st.err i)

theorem fedEfSgdVirtual_def {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfSgdVirtual θ₀ C g K η η_l t ω =
      (fedEfSgdSeq θ₀ C g K η η_l t ω).theta -
        η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) :=
  rfl

@[simp, grind =]
theorem fedEfSgdVirtual_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfSgdVirtual θ₀ C g K η η_l 0 ω = θ₀ ω := by
  simp [fedEfSgdVirtual]

/-- Exact virtual-iterate descent recurrence $x_{t+1} = x_t - \eta \overline{\Delta}_t$ for
Fed-EF-SGD. -/
theorem fedEfSgdVirtual_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfSgdVirtual θ₀ C g K η η_l (t + 1) ω =
      fedEfSgdVirtual θ₀ C g K η η_l t ω -
        η • avgDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K ω := by
  simp only [fedEfSgdVirtual, fedEfSgdSeq, avgDelta]
  have hsum :
      (∑ i : Fin n, ((fedEfSgdSeq θ₀ C g K η η_l t ω).err i +
        localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω -
        C (localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
          (fedEfSgdSeq θ₀ C g K η η_l t ω).err i))) =
      (∑ i : Fin n, (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) +
        (∑ i : Fin n,
          localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω) -
        (∑ i : Fin n,
          C (localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
            (fedEfSgdSeq θ₀ C g K η η_l t ω).err i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum, smul_sub, smul_add, smul_sub, smul_add]
  abel_nf

/-- State of Fed-EF-AMS after $t$ completed rounds: global parameter $\theta_t$, client error
accumulators $e_{t,i}$, first moment $m_t$, second moment $v_t$, running maximum $\hat{v}_t$,
and previous running maximum $\hat{v}_{\mathrm{prev},t}$ ($\hat{v}_0 = 0$,
$\hat{v}_{\mathrm{prev},t+1} = \hat{v}_t$). -/
@[ext]
structure FedEfAmsState (n d : ℕ) where
  /-- Global model iterate $\theta_t$. -/
  theta : EuclideanSpace ℝ (Fin d)
  /-- Per-client residual error accumulators $e_{t,i}$. -/
  err : Fin n → EuclideanSpace ℝ (Fin d)
  /-- First-moment moving average $m_t$. -/
  mom : EuclideanSpace ℝ (Fin d)
  /-- Second-moment moving average $v_t$. -/
  sec : EuclideanSpace ℝ (Fin d)
  /-- Non-decreasing second-moment running maximum $\hat{v}_t$. -/
  vHat : EuclideanSpace ℝ (Fin d)
  /-- Previous-round running maximum $\hat{v}_{\mathrm{prev},t}$. -/
  vHatPrev : EuclideanSpace ℝ (Fin d)

/-- State trajectory of Fed-EF-AMS starting from $\theta_0$ and zero accumulators/moments. -/
noncomputable def fedEfAmsSeq {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) : ℕ → Ω → FedEfAmsState n d
  | 0, ω => ⟨θ₀ ω, fun _ ↦ 0, 0, 0, 0, 0⟩
  | t + 1, ω =>
      let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω
      let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
        (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω
      let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
      let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n, Δtilde i
      let mNext := β₁ • st.mom + (1 - β₁) • avgComp
      let vNext : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j ↦ β₂ * st.sec j + (1 - β₂) * (avgComp j) ^ 2
      let vHatNext : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j ↦ max (vNext j) (st.vHat j)
      let θNext : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j ↦ st.theta j - η * (mNext j / Real.sqrt (vHatNext j + ε))
      ⟨θNext, fun i ↦ st.err i + Δ i - Δtilde i, mNext, vNext, vHatNext, st.vHat⟩

@[simp, grind =]
theorem fedEfAmsSeq_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (ω : Ω) :
    fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε 0 ω = ⟨θ₀ ω, fun _ ↦ 0, 0, 0, 0, 0⟩ :=
  rfl

theorem fedEfAmsSeq_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (t : ℕ) (ω : Ω) :
    let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω
    let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
      (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω
    let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
    let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n, Δtilde i
    let mNext := β₁ • st.mom + (1 - β₁) • avgComp
    let vNext : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j ↦ β₂ * st.sec j + (1 - β₂) * (avgComp j) ^ 2
    let vHatNext : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j ↦ max (vNext j) (st.vHat j)
    let θNext : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j ↦ st.theta j - η * (mNext j / Real.sqrt (vHatNext j + ε))
    fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε (t + 1) ω =
      ⟨θNext, fun i ↦ st.err i + Δ i - Δtilde i, mNext, vNext, vHatNext, st.vHat⟩ :=
  rfl

/-- Uncompressed first-moment moving average sequence $m'_0 = 0$,
$m'_{t+1} = \beta_1 m'_t + (1 - \beta_1)\overline{\Delta}_t$. -/
noncomputable def uncompressedMom {n d : ℕ} {Ω : Type*}
    (θ_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η_l β₁ : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | t + 1, ω =>
      β₁ • uncompressedMom θ_seq g K η_l β₁ t ω +
        (1 - β₁) • avgDelta (θ_seq t) g t η_l K ω

@[simp, grind =]
theorem uncompressedMom_zero {n d : ℕ} {Ω : Type*}
    (θ_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η_l β₁ : ℝ) (ω : Ω) :
    uncompressedMom θ_seq g K η_l β₁ 0 ω = 0 :=
  rfl

@[simp, grind =]
theorem uncompressedMom_succ {n d : ℕ} {Ω : Type*}
    (θ_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η_l β₁ : ℝ) (t : ℕ) (ω : Ω) :
    uncompressedMom θ_seq g K η_l β₁ (t + 1) ω =
      β₁ • uncompressedMom θ_seq g K η_l β₁ t ω +
        (1 - β₁) • avgDelta (θ_seq t) g t η_l K ω :=
  rfl

/-- Error-accumulator moving average sequence $\mathcal{E}_0 = 0$,
$\mathcal{E}_{t+1} = \beta_1 \mathcal{E}_t + (1 - \beta_1)\overline{e}_{t+1}$. -/
noncomputable def errorMom {n d : ℕ} {Ω : Type*}
    (err_seq : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | t + 1, ω =>
      β₁ • errorMom err_seq β₁ t ω +
        (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n, err_seq (t + 1) ω i)

@[simp, grind =]
theorem errorMom_zero {n d : ℕ} {Ω : Type*}
    (err_seq : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (ω : Ω) :
    errorMom err_seq β₁ 0 ω = 0 :=
  rfl

@[simp, grind =]
theorem errorMom_succ {n d : ℕ} {Ω : Type*}
    (err_seq : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (t : ℕ) (ω : Ω) :
    errorMom err_seq β₁ (t + 1) ω =
      β₁ • errorMom err_seq β₁ t ω +
        (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n, err_seq (t + 1) ω i) :=
  rfl

/-- Inverse-square-root denominator difference vector
$D_t = (\hat{v}_{\mathrm{prev},t} + \epsilon)^{-1/2} - (\hat{v}_t + \epsilon)^{-1/2}$
for $t \ge 1$ ($D_0 = 0$). -/
noncomputable def invSqrtDiff {n d : ℕ}
    (st_seq : ℕ → FedEfAmsState n d) (ε : ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
      WithLp.toLp 2 fun j ↦
        (Real.sqrt ((st_seq (t + 1)).vHatPrev j + ε))⁻¹ -
          (Real.sqrt ((st_seq (t + 1)).vHat j + ε))⁻¹

@[simp, grind =]
theorem invSqrtDiff_zero {n d : ℕ}
    (st_seq : ℕ → FedEfAmsState n d) (ε : ℝ) :
    invSqrtDiff st_seq ε 0 = 0 :=
  rfl

theorem invSqrtDiff_succ {n d : ℕ}
    (st_seq : ℕ → FedEfAmsState n d) (ε : ℝ) (t : ℕ) :
    invSqrtDiff st_seq ε (t + 1) =
      WithLp.toLp 2 fun j ↦
        (Real.sqrt ((st_seq (t + 1)).vHatPrev j + ε))⁻¹ -
          (Real.sqrt ((st_seq (t + 1)).vHat j + ε))⁻¹ :=
  rfl

@[simp, grind =]
theorem invSqrtDiff_succ_apply {n d : ℕ}
    (st_seq : ℕ → FedEfAmsState n d) (ε : ℝ) (t : ℕ) (j : Fin d) :
    invSqrtDiff st_seq ε (t + 1) j =
      (Real.sqrt ((st_seq (t + 1)).vHatPrev j + ε))⁻¹ -
        (Real.sqrt ((st_seq (t + 1)).vHat j + ε))⁻¹ :=
  rfl

/-- Virtual iterate sequence $x_t$ for Fed-EF-AMS, defined at coordinate $j$ by
$x_{t,j} = \theta_{t,j} - \eta \frac{\mathcal{E}_{t,j} + \frac{\beta_1}{1-\beta_1} m'_{t,j}}
{\sqrt{\hat{v}_{t,j} + \epsilon}}$. -/
noncomputable def fedEfAmsVirtual {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω
  let m' := uncompressedMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
    g K η_l β₁ t ω
  let E := errorMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err) β₁ t ω
  WithLp.toLp 2 fun j ↦
    st.theta j - η * ((E j + (β₁ / (1 - β₁)) * m' j) / Real.sqrt (st.vHat j + ε))

theorem fedEfAmsVirtual_def {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (t : ℕ) (ω : Ω) :
    fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t ω =
      WithLp.toLp 2 fun j ↦
        (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta j -
          η * ((errorMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err) β₁ t ω j +
            (β₁ / (1 - β₁)) *
              uncompressedMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
                g K η_l β₁ t ω j) /
            Real.sqrt ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).vHat j + ε)) :=
  rfl

@[simp, grind =]
theorem fedEfAmsVirtual_apply {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (t : ℕ) (ω : Ω) (j : Fin d) :
    fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t ω j =
      (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta j -
        η * ((errorMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err) β₁ t ω j +
          (β₁ / (1 - β₁)) *
            uncompressedMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
              g K η_l β₁ t ω j) /
          Real.sqrt ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).vHat j + ε)) :=
  rfl

@[simp, grind =]
theorem fedEfAmsVirtual_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (ω : Ω) :
    fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε 0 ω = θ₀ ω := by
  ext j
  simp

/-- State of partial-participation Fed-EF-SGD at round $t$. -/
@[ext]
structure FedEfPartialState (n d : ℕ) where
  /-- Global model iterate $\theta_t$. -/
  theta : EuclideanSpace ℝ (Fin d)
  /-- Per-client error accumulators $e_{t,i}$ (updated only when $i \in \mathcal{M}_t$). -/
  err : Fin n → EuclideanSpace ℝ (Fin d)

/-- State trajectory of partial-participation Fed-EF-SGD with active client subsets
$\mathcal{M}_t \subseteq [n]$ of cardinality $m$. -/
noncomputable def fedEfPartialSeq {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    (K m : ℕ) (η η_l : ℝ) : ℕ → Ω → FedEfPartialState n d
  | 0, ω => ⟨θ₀ ω, fun _ ↦ 0⟩
  | t + 1, ω =>
      let st := fedEfPartialSeq θ₀ C g M K m η η_l t ω
      let Mt := M t ω
      let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
        (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω
      let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
      let avgComp := (m : ℝ)⁻¹ • ∑ i ∈ Mt, Δtilde i
      ⟨st.theta - η • avgComp,
        fun i ↦ if i ∈ Mt then st.err i + Δ i - Δtilde i else st.err i⟩

@[simp, grind =]
theorem fedEfPartialSeq_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n)) (K m : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfPartialSeq θ₀ C g M K m η η_l 0 ω = ⟨θ₀ ω, fun _ ↦ 0⟩ :=
  rfl

theorem fedEfPartialSeq_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n)) (K m : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    let st := fedEfPartialSeq θ₀ C g M K m η η_l t ω
    let Mt := M t ω
    let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
      (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω
    let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
    fedEfPartialSeq θ₀ C g M K m η η_l (t + 1) ω =
      ⟨st.theta - η • ((m : ℝ)⁻¹ • ∑ i ∈ Mt, Δtilde i),
        fun i ↦ if i ∈ Mt then st.err i + Δ i - Δtilde i else st.err i⟩ :=
  rfl

/-- Virtual iterate sequence $x_t = \theta_t - \frac{\eta}{m}\sum_{i=1}^n e_{t,i}$ for
partial-participation Fed-EF-SGD. -/
noncomputable def fedEfPartialVirtual {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    (K m : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let st := fedEfPartialSeq θ₀ C g M K m η η_l t ω
  st.theta - η • ((m : ℝ)⁻¹ • ∑ i : Fin n, st.err i)

theorem fedEfPartialVirtual_def {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    (K m : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfPartialVirtual θ₀ C g M K m η η_l t ω =
      (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta -
        η • ((m : ℝ)⁻¹ • ∑ i : Fin n, (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i) :=
  rfl

@[simp, grind =]
theorem fedEfPartialVirtual_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    (K m : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfPartialVirtual θ₀ C g M K m η η_l 0 ω = θ₀ ω := by
  simp [fedEfPartialVirtual]

/-- Exact virtual-iterate descent recurrence for partial-participation Fed-EF-SGD:
$x_{t+1} = x_t - \frac{\eta}{m}\sum_{i \in \mathcal{M}_t} \Delta_{t,i}$. -/
theorem fedEfPartialVirtual_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    (K m : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfPartialVirtual θ₀ C g M K m η η_l (t + 1) ω =
      fedEfPartialVirtual θ₀ C g M K m η η_l t ω -
        η • ((m : ℝ)⁻¹ • ∑ i ∈ M t ω,
          localDelta (fun ω' ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta)
            g t η_l K i ω) := by
  simp only [fedEfPartialVirtual, fedEfPartialSeq]
  let st := fedEfPartialSeq θ₀ C g M K m η η_l t ω
  let Mt := M t ω
  let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
    (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω
  let Δtilde := fun i : Fin n ↦ C (Δ i + st.err i)
  change (st.theta - η • ((m : ℝ)⁻¹ • ∑ i ∈ Mt, Δtilde i)) -
      η • ((m : ℝ)⁻¹ • ∑ i : Fin n, if i ∈ Mt then st.err i + Δ i - Δtilde i else st.err i) =
    (st.theta - η • ((m : ℝ)⁻¹ • ∑ i : Fin n, st.err i)) - η • ((m : ℝ)⁻¹ • ∑ i ∈ Mt, Δ i)
  have hsplit_err :
      (∑ i : Fin n, if i ∈ Mt then st.err i + Δ i - Δtilde i else st.err i) =
        (∑ i : Fin n, st.err i) + (∑ i ∈ Mt, Δ i) - (∑ i ∈ Mt, Δtilde i) := by
    have hpt : ∀ i : Fin n,
        (if i ∈ Mt then st.err i + Δ i - Δtilde i else st.err i) =
          st.err i + (if i ∈ Mt then Δ i else 0) - (if i ∈ Mt then Δtilde i else 0) := by
      intro i
      by_cases hi : i ∈ Mt <;> simp [hi]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ Mt) = Mt :=
      Finset.filter_univ_mem Mt
    rw [hfilt]
  rw [hsplit_err, smul_sub, smul_add, smul_sub, smul_add]
  abel_nf

/-- State of two-way compressed Fed-EF-SGD at round $t$: server parameter $\theta_t$, client error
accumulators $e_{t,i}$, and server downlink error accumulator $\phi_t$. -/
@[ext]
structure FedEfTwoWayState (n d : ℕ) where
  /-- Global server model iterate $\theta_t$. -/
  theta : EuclideanSpace ℝ (Fin d)
  /-- Per-client uplink error accumulators $e_{t,i}$. -/
  clientErr : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Central server downlink error accumulator $\phi_t$. -/
  serverErr : EuclideanSpace ℝ (Fin d)

/-- State trajectory of two-way compressed Fed-EF-SGD with uplink compression and server-to-client
error-compensated downlink compression. -/
noncomputable def fedEfTwoWaySgdSeq {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) : ℕ → Ω → FedEfTwoWayState n d
  | 0, ω => ⟨θ₀ ω, fun _ ↦ 0, 0⟩
  | t + 1, ω =>
      let st := fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω
      let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
        (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω
      let Δtilde := fun i : Fin n ↦ C (Δ i + st.clientErr i)
      let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n, Δtilde i
      let Htilde := C (avgComp + st.serverErr)
      ⟨st.theta - η • Htilde,
        fun i ↦ st.clientErr i + Δ i - Δtilde i,
        st.serverErr + avgComp - Htilde⟩

@[simp, grind =]
theorem fedEfTwoWaySgdSeq_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfTwoWaySgdSeq θ₀ C g K η η_l 0 ω = ⟨θ₀ ω, fun _ ↦ 0, 0⟩ :=
  rfl

theorem fedEfTwoWaySgdSeq_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    let st := fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω
    let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
      (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω
    let Δtilde := fun i : Fin n ↦ C (Δ i + st.clientErr i)
    let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n, Δtilde i
    let Htilde := C (avgComp + st.serverErr)
    fedEfTwoWaySgdSeq θ₀ C g K η η_l (t + 1) ω =
      ⟨st.theta - η • Htilde,
        fun i ↦ st.clientErr i + Δ i - Δtilde i,
        st.serverErr + avgComp - Htilde⟩ :=
  rfl

/-- Intermediate virtual iterate $\tilde{\theta}_t = \theta_t - \eta \phi_t$ for two-way
compressed Fed-EF-SGD, satisfying $\tilde{\theta}_{t+1} = \tilde{\theta}_t - \eta
\overline{\widetilde{\Delta}}_t$. -/
noncomputable def fedEfTwoWayTilde {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let st := fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω
  st.theta - η • st.serverErr

theorem fedEfTwoWayTilde_def {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfTwoWayTilde θ₀ C g K η η_l t ω =
      (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta -
        η • (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr :=
  rfl

@[simp, grind =]
theorem fedEfTwoWayTilde_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfTwoWayTilde θ₀ C g K η η_l 0 ω = θ₀ ω := by
  simp [fedEfTwoWayTilde]

theorem fedEfTwoWayTilde_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    let st := fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω
    let Δ := fun i : Fin n ↦ localDelta (fun ω' ↦
      (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω
    fedEfTwoWayTilde θ₀ C g K η η_l (t + 1) ω =
      fedEfTwoWayTilde θ₀ C g K η η_l t ω -
        η • ((n : ℝ)⁻¹ • ∑ i : Fin n, C (Δ i + st.clientErr i)) := by
  simp only [fedEfTwoWayTilde, fedEfTwoWaySgdSeq, smul_sub, smul_add]
  module

/-- Full virtual iterate $x_t = \tilde{\theta}_t - \eta \overline{e}_t$ for two-way compressed
Fed-EF-SGD, satisfying $x_{t+1} = x_t - \eta \overline{\Delta}_t$. -/
noncomputable def fedEfTwoWayVirtual {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let st := fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω
  fedEfTwoWayTilde θ₀ C g K η η_l t ω - η • ((n : ℝ)⁻¹ • ∑ i : Fin n, st.clientErr i)

theorem fedEfTwoWayVirtual_def {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfTwoWayVirtual θ₀ C g K η η_l t ω =
      fedEfTwoWayTilde θ₀ C g K η η_l t ω -
        η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) :=
  rfl

@[simp, grind =]
theorem fedEfTwoWayVirtual_zero {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (ω : Ω) :
    fedEfTwoWayVirtual θ₀ C g K η η_l 0 ω = θ₀ ω := by
  simp [fedEfTwoWayVirtual]

/-- Exact virtual-iterate descent recurrence $x_{t+1} = x_t - \eta \overline{\Delta}_t$ for
two-way compressed Fed-EF-SGD. -/
theorem fedEfTwoWayVirtual_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l : ℝ) (t : ℕ) (ω : Ω) :
    fedEfTwoWayVirtual θ₀ C g K η η_l (t + 1) ω =
      fedEfTwoWayVirtual θ₀ C g K η η_l t ω -
        η • avgDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K ω := by
  simp only [fedEfTwoWayVirtual, fedEfTwoWayTilde, fedEfTwoWaySgdSeq, avgDelta]
  have hsum :
      (∑ i : Fin n, ((fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i +
        localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω -
        C (localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
          (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i))) =
      (∑ i : Fin n, (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) +
        (∑ i : Fin n,
          localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω) -
        (∑ i : Fin n,
          C (localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
            (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum, smul_sub, smul_add, smul_sub, smul_add]
  module

/-- Coordinate transition weight for the stochastic rounding quantizer `stocQuantizerPMF`. -/
noncomputable def stocCoordWeight (s d : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (k : Fin (s + 2)) : ℝ≥0∞ :=
  if u = 0 then (if k.1 = 0 then 1 else 0)
  else
    let r : ℝ := (s : ℝ) * |u j| / ‖u‖
    let l : ℕ := Nat.floor r
    let p : ℝ := r - (l : ℝ)
    if k.1 = l then ENNReal.ofReal (1 - p)
    else if k.1 = l + 1 then ENNReal.ofReal p
    else 0

private lemma sum_fin_prod {d : ℕ} {α M : Type*} [Fintype α] [CommSemiring M]
    (f : Fin d → α → M) :
    (∑ ω : Fin d → α, ∏ j : Fin d, f j (ω j)) = ∏ j : Fin d, ∑ a : α, f j a := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : (Fin (d + 1) → α) ≃ α × (Fin d → α) :=
      { toFun := fun ω ↦ (ω 0, Fin.tail ω)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail
        right_inv := fun p ↦ Prod.ext rfl (by simp) }
    rw [Fintype.sum_equiv e _ (fun p ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
      (fun ω ↦ Fin.prod_univ_succ (fun j ↦ f j (ω j)))]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, ih, Fin.prod_univ_succ]

private lemma stocCoord_floor_le {s d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (j : Fin d) :
    Nat.floor ((s : ℝ) * |u j| / ‖u‖) ≤ s := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hr_nonneg : 0 ≤ (s : ℝ) * |u j| / ‖u‖ := by positivity
  have hr_le : (s : ℝ) * |u j| / ‖u‖ ≤ s := by
    rw [div_le_iff₀ hnorm_pos]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u j) (Nat.cast_nonneg s)
  exact Nat.cast_le.mp ((Nat.floor_le hr_nonneg).trans hr_le)

private lemma stocCoordWeight_sum_two {s d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (j : Fin d) {α : Type*} [AddCommMonoid α] (g : Fin (s + 2) → α)
    (hg0 : ∀ a : Fin (s + 2), a.1 ≠ Nat.floor ((s : ℝ) * |u j| / ‖u‖) →
      a.1 ≠ Nat.floor ((s : ℝ) * |u j| / ‖u‖) + 1 → g a = 0) :
    (∑ a : Fin (s + 2), g a) =
      g ⟨Nat.floor ((s : ℝ) * |u j| / ‖u‖),
          Nat.lt_succ_of_lt (Nat.lt_succ_of_le (stocCoord_floor_le hu j))⟩ +
        g ⟨Nat.floor ((s : ℝ) * |u j| / ‖u‖) + 1,
          Nat.succ_lt_succ (Nat.lt_succ_of_le (stocCoord_floor_le hu j))⟩ := by
  have hl_le : Nat.floor ((s : ℝ) * |u j| / ‖u‖) ≤ s := stocCoord_floor_le hu j
  let k0 : Fin (s + 2) := ⟨Nat.floor ((s : ℝ) * |u j| / ‖u‖), by omega⟩
  let k1 : Fin (s + 2) := ⟨Nat.floor ((s : ℝ) * |u j| / ‖u‖) + 1, by omega⟩
  have hk01 : k0 ≠ k1 := fun h ↦ by have h1 := congrArg Fin.val h; simp [k0, k1] at h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), Finset.sum_eq_single k1]
  · intro k hk_erase hk1
    have hk0 : k ≠ k0 := (Finset.mem_erase.mp hk_erase).1
    exact hg0 k (fun h ↦ hk0 (Fin.ext h)) (fun h ↦ hk1 (Fin.ext h))
  · intro hk1_mem
    exact absurd (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩) hk1_mem

private lemma sum_stocCoordWeight (s d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ k : Fin (s + 2), stocCoordWeight s d u j k) = 1 := by
  by_cases hu : u = 0
  · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
    · simp [stocCoordWeight, hu]
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [stocCoordWeight, hu, hk0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · let r : ℝ := (s : ℝ) * |u j| / ‖u‖
    let l : ℕ := Nat.floor r
    let p : ℝ := r - (l : ℝ)
    have hr_nonneg : 0 ≤ r := by positivity
    have hsum2 := stocCoordWeight_sum_two hu j (stocCoordWeight s d u j)
      (fun k hk_l hk_l1 ↦ by simp [stocCoordWeight, hu, hk_l, hk_l1])
    have hp_nonneg : 0 ≤ p := sub_nonneg.mpr (Nat.floor_le hr_nonneg)
    have hp_le : p ≤ 1 := by
      dsimp [p, l]
      linarith [Nat.lt_floor_add_one r]
    rw [hsum2]
    have hne : l + 1 ≠ l := by omega
    simp only [stocCoordWeight, hu, ↓reduceIte, hne, r, l]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp_le) hp_nonneg]
    simp

/-- Unbiased stochastic rounding quantizer `Q(u)` on `EuclideanSpace ℝ (Fin d)` with $s = 2^{b-1}$
quantization levels: rounds each normalized magnitude $|u_j| / \|u\|$ randomly between
$l / s$ and $(l + 1) / s$. -/
noncomputable def stocQuantizerPMF (s d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    PMF (Fin d → Fin (s + 2)) :=
  PMF.ofFintype (fun ω : Fin d → Fin (s + 2) ↦ ∏ j : Fin d, stocCoordWeight s d u j (ω j))
    (by
      rw [sum_fin_prod (fun j k ↦ stocCoordWeight s d u j k)]
      exact Fintype.prod_eq_one _ (sum_stocCoordWeight s d u))

/-- Coordinate evaluation of the stochastic quantizer `Q(u; ω)`. -/
noncomputable def stocQuantizerApply (s d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (ω : Fin d → Fin (s + 2)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (‖u‖ / (s : ℝ)) * Real.sign (u j) * ((ω j : ℕ) : ℝ)

private lemma stocQuantizer_coord_sum {s d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (j : Fin d) (f : Fin (s + 2) → ℝ) :
    (∑ ω : Fin d → Fin (s + 2),
      (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) * f (ω j)) =
    ∑ a : Fin (s + 2), (stocCoordWeight s d u j a).toReal * f a := by
  have hfactor :
      (∑ ω : Fin d → Fin (s + 2),
        (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) * f (ω j)) =
      ∑ ω : Fin d → Fin (s + 2),
        ∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal *
          (if i = j then f (ω i) else 1) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  rw [hfactor, sum_fin_prod (fun i a ↦ (stocCoordWeight s d u i a).toReal *
    if i = j then f a else 1)]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp only [hij, ↓reduceIte, mul_one]
    have hsum1 := sum_stocCoordWeight s d u i
    have hne_top : ∀ a ∈ (Finset.univ : Finset (Fin (s + 2))),
        stocCoordWeight s d u i a ≠ ⊤ := by
      intro a _
      simp only [stocCoordWeight, hu, ↓reduceIte]
      split_ifs <;> simp
    rw [← ENNReal.toReal_sum hne_top, hsum1, ENNReal.toReal_one]
  · intro hj_mem
    exact absurd (Finset.mem_univ j) hj_mem

private lemma stocCoordWeight_sum_mul {s d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (j : Fin d) (f : Fin (s + 2) → ℝ) :
    let r : ℝ := (s : ℝ) * |u j| / ‖u‖
    let l : ℕ := Nat.floor r
    let p : ℝ := r - (l : ℝ)
    0 ≤ p ∧ p ≤ 1 ∧
      (∑ a : Fin (s + 2), (stocCoordWeight s d u j a).toReal * f a) =
        (1 - p) * f ⟨l, Nat.lt_succ_of_lt (Nat.lt_succ_of_le (stocCoord_floor_le hu j))⟩ +
          p * f ⟨l + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (stocCoord_floor_le hu j))⟩ := by
  intro r l p
  have hr_nonneg : 0 ≤ r := by positivity
  have hp_nonneg : 0 ≤ p := sub_nonneg.mpr (Nat.floor_le hr_nonneg)
  have hp_le : p ≤ 1 := by dsimp [p, l]; linarith [Nat.lt_floor_add_one r]
  have hsum2 := stocCoordWeight_sum_two hu j
    (fun a ↦ (stocCoordWeight s d u j a).toReal * f a)
    (fun a ha0 ha1 ↦ by simp [stocCoordWeight, hu, ha0, ha1])
  have hne : l + 1 ≠ l := by omega
  have hl_le : l ≤ s := stocCoord_floor_le hu j
  have hw0 : (stocCoordWeight s d u j ⟨l, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hl_le)⟩).toReal =
      1 - p := by
    simp only [stocCoordWeight, hu, ↓reduceIte, r, l, p]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp_le)
  have hw1 : (stocCoordWeight s d u j ⟨l + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hl_le)⟩).toReal =
      p := by
    simp only [stocCoordWeight, hu, ↓reduceIte, hne, r, l, p]
    exact ENNReal.toReal_ofReal hp_nonneg
  refine ⟨hp_nonneg, hp_le, ?_⟩
  rw [hsum2, hw0, hw1]

/-- Unbiasedness of the stochastic rounding quantizer `Q(u)` for $s \ge 1$. -/
theorem stocQuantizer_unbiased (s : ℕ) (hs : 1 ≤ s) (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, stocQuantizerApply s d u ω ∂(stocQuantizerPMF s d u).toMeasure = u := by
  rw [PMF.integral_eq_sum]
  ext j
  have hsum_j : ∀ t : Finset (Fin d → Fin (s + 2)),
      ∀ F : (Fin d → Fin (s + 2)) → EuclideanSpace ℝ (Fin d),
      (∑ ω ∈ t, F ω) j = ∑ ω ∈ t, F ω j := by
    intro t F
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_j]
  simp only [PiLp.smul_apply, smul_eq_mul, stocQuantizerApply, stocQuantizerPMF,
    PMF.ofFintype_apply, ENNReal.toReal_prod]
  by_cases hu : u = 0
  · subst hu
    simp
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    let c : ℝ := (‖u‖ / (s : ℝ)) * Real.sign (u j)
    have hfactor :
        (∑ ω : Fin d → Fin (s + 2),
          (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) *
            ((‖u‖ / (s : ℝ)) * Real.sign (u j) * ((ω j : ℕ) : ℝ))) =
        c * ∑ ω : Fin d → Fin (s + 2),
          (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) * ((ω j : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [c]
      ring
    rw [hfactor, stocQuantizer_coord_sum hu j fun a ↦ ((a : ℕ) : ℝ)]
    obtain ⟨_, _, hsum2⟩ := stocCoordWeight_sum_mul hu j (fun a ↦ ((a : ℕ) : ℝ))
    rw [hsum2]
    dsimp only
    let r : ℝ := (s : ℝ) * |u j| / ‖u‖
    let l : ℕ := Nat.floor r
    have hexp : (1 - (r - (l : ℝ))) * (l : ℝ) + (r - (l : ℝ)) * ((l + 1 : ℕ) : ℝ) = r := by
      push_cast
      ring
    rw [hexp]
    dsimp only [c, r]
    calc
      (‖u‖ / (s : ℝ)) * Real.sign (u j) * ((s : ℝ) * |u j| / ‖u‖)
        = Real.sign (u j) * |u j| := by
            field_simp [hnorm_pos.ne', hs_pos.ne']
      _ = u j := by
            rcases lt_trichotomy (u j) 0 with h | h | h
            · rw [Real.sign_of_neg h, abs_of_neg h]
              ring
            · simp [h]
            · rw [Real.sign_of_pos h, abs_of_pos h]
              ring

/-- Expected $\ell_0$ sparsity bound for the stochastic rounding quantizer `Q(u)` (`s ≥ 1`):
$\mathbb{E}[\|\mathcal{Q}(u)\|_0] \le s \sqrt{d}$. -/
theorem stocQuantizer_sparsity_le (s : ℕ) (hs : 1 ≤ s) (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ((Finset.univ.filter fun j : Fin d ↦ stocQuantizerApply s d u ω j ≠ 0).card : ℝ)
      ∂(stocQuantizerPMF s d u).toMeasure ≤ (s : ℝ) * Real.sqrt d := by
  rw [PMF.integral_eq_sum]
  by_cases hu : u = 0
  · subst hu
    have hzero : ∀ ω : Fin d → Fin (s + 2),
        ((Finset.univ.filter fun j : Fin d ↦ stocQuantizerApply s d 0 ω j ≠ 0).card : ℝ) = 0 := by
      intro ω
      simp [stocQuantizerApply]
    simp_rw [hzero, smul_zero, Finset.sum_const_zero]
    positivity
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hcard : ∀ ω : Fin d → Fin (s + 2),
        (stocQuantizerPMF s d u ω).toReal •
          ((Finset.univ.filter fun j : Fin d ↦ stocQuantizerApply s d u ω j ≠ 0).card : ℝ) =
        ∑ j : Fin d, (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) *
          (if stocQuantizerApply s d u ω j ≠ 0 then (1 : ℝ) else 0) := by
      intro ω
      rw [smul_eq_mul, stocQuantizerPMF, PMF.ofFintype_apply, ENNReal.toReal_prod,
        Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hcard]
    rw [Finset.sum_comm]
    have hcoord_le : ∀ j : Fin d,
        (∑ ω : Fin d → Fin (s + 2),
          (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) *
            (if stocQuantizerApply s d u ω j ≠ 0 then (1 : ℝ) else 0)) ≤
        (s : ℝ) * |u j| / ‖u‖ := by
      intro j
      have hpt : ∀ ω : Fin d → Fin (s + 2),
          (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) *
            (if stocQuantizerApply s d u ω j ≠ 0 then (1 : ℝ) else 0) ≤
          (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) *
            (if (ω j).1 ≠ 0 then (1 : ℝ) else 0) := by
        intro ω
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        by_cases hω0 : (ω j).1 = 0
        · simp [stocQuantizerApply, hω0]
        · split_ifs <;> norm_num
      refine (Finset.sum_le_sum fun ω _ ↦ hpt ω).trans ?_
      rw [stocQuantizer_coord_sum hu j (fun a ↦ if a.1 ≠ 0 then (1 : ℝ) else 0)]
      obtain ⟨_, _, hsum2⟩ :=
        stocCoordWeight_sum_mul hu j (fun a ↦ if a.1 ≠ 0 then (1 : ℝ) else 0)
      rw [hsum2]
      dsimp only
      let r : ℝ := (s : ℝ) * |u j| / ‖u‖
      let l : ℕ := Nat.floor r
      let p : ℝ := r - (l : ℝ)
      have hr_nonneg : 0 ≤ r := by positivity
      change (1 - p) * (if l ≠ 0 then (1 : ℝ) else 0) +
          p * (if l + 1 ≠ 0 then (1 : ℝ) else 0) ≤ r
      split_ifs with h0 h1
      · have h1_le_r : (1 : ℝ) ≤ r :=
          (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)).trans (Nat.floor_le hr_nonneg)
        linarith
      · omega
      · have hl0 : l = 0 := not_ne_iff.mp h0
        have heq0 : (1 - p) * 0 + p * 1 = r := by
          dsimp only [p, l] at hl0 ⊢
          rw [hl0]
          simp
        exact heq0.le
      · omega
    have hsum_abs : ∑ j : Fin d, |u j| ≤ Real.sqrt d * ‖u‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |u j|)
      have h1 : (∑ _j : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
      have h2 : (∑ j : Fin d, |u j| ^ 2) = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [sq_abs]
      have hsq : (∑ j : Fin d, |u j|) ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 := by
        calc (∑ j : Fin d, |u j|) ^ 2
            = (∑ j : Fin d, (1 : ℝ) * |u j|) ^ 2 := by simp
          _ ≤ (∑ _j : Fin d, (1 : ℝ) ^ 2) * ∑ j : Fin d, |u j| ^ 2 := hcs
          _ = (d : ℝ) * ‖u‖ ^ 2 := by rw [h1, h2]
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg (u j))]
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hnorm_pos.le]
    calc
      ∑ j : Fin d, ∑ ω : Fin d → Fin (s + 2),
          (∏ i : Fin d, (stocCoordWeight s d u i (ω i)).toReal) *
            (if stocQuantizerApply s d u ω j ≠ 0 then (1 : ℝ) else 0)
        ≤ ∑ j : Fin d, (s : ℝ) * |u j| / ‖u‖ := Finset.sum_le_sum fun j _ ↦ hcoord_le j
      _ = ((s : ℝ) / ‖u‖) * ∑ j : Fin d, |u j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ((s : ℝ) / ‖u‖) * (Real.sqrt d * ‖u‖) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = (s : ℝ) * Real.sqrt d := by field_simp [hnorm_pos.ne']

/-- Expected $\ell_0$ sparsity bound for the $b$-bit `Stoc` quantizer $\mathcal{Q}_b$ (`b ≥ 1`,
$s = 2^{b-1}$, `\eqref{def:stoc quantizer}`, `arxiv.tex:875`):
$\mathbb{E}[\|\mathcal{Q}_b(u)\|_0] \le 2^b + 2^{b-1}\sqrt{d}$. -/
theorem stocQuantizer_bits_sparsity_le (b : ℕ) (_hb : 1 ≤ b) (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ((Finset.univ.filter fun j : Fin d ↦
        stocQuantizerApply (2 ^ (b - 1)) d u ω j ≠ 0).card : ℝ)
      ∂(stocQuantizerPMF (2 ^ (b - 1)) d u).toMeasure ≤
      ((2 ^ b : ℕ) : ℝ) + ((2 ^ (b - 1) : ℕ) : ℝ) * Real.sqrt d := by
  have hs : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow (b - 1) 2 (by norm_num)
  exact (stocQuantizer_sparsity_le (2 ^ (b - 1)) hs d u).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

end Algorithms

/-! ### Stochastic assumptions and pseudocode update-sign counterexample -/

section AssumptionsAndSignCounterexample

/-- Bounded-variance stochastic gradient assumption: across rounds $t < T$, clients $i$, and
local steps $k < K$, the stochastic gradients are square-integrable, conditionally unbiased with
respect to filtration `ℱ` at step $t K + k$, have conditional variance bounded by $\sigma^2$,
zero cross-client covariance at fixed $(t, k)$, and bounded global client heterogeneity
$\frac{1}{n}\sum_{i=1}^n \|\nabla f_i(\theta_t) - \nabla f(\theta_t)\|^2 \le \sigma_g^2$. -/
def HasBoundedVariance {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ m)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T K : ℕ) (η_l σ σ_g : ℝ) : Prop :=
  0 ≤ σ ∧ 0 ≤ σ_g ∧
    (∀ t < T, StronglyMeasurable[ℱ (t * K)] (θ t) ∧ MemLp (θ t) 2 P) ∧
    (∀ t < T, ∀ i : Fin n, ∀ k < K,
      StronglyMeasurable[ℱ (t * K + k + 1)] (localGrad (θ t) g t η_l i k) ∧
      MemLp (localGrad (θ t) g t η_l i k) 2 P ∧
      P[localGrad (θ t) g t η_l i k | ℱ (t * K + k)] =ᵐ[P]
        (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) ∧
      ∫ ω, ‖localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P ≤
        σ ^ 2) ∧
    (∀ t < T, ∀ k < K, ∀ i j : Fin n, i ≠ j →
      ∫ ω, ⟪localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω),
        localGrad (θ t) g t η_l j k ω - gradF j (localTheta (θ t) g t η_l j k ω)⟫ ∂P = 0) ∧
    (∀ t < T,
      ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤ σ_g ^ 2)

/-- Compression discrepancy assumption: there exists $0 \le q_{\mathcal{A}} < 1$ such that in
every round $t < T$,
$\mathbb{E}\bigl[\bigl\|\frac{1}{n}\sum_{i=1}^n \mathcal{C}(\Delta_{t,i} + e_{t,i}) -
\frac{1}{n}\sum_{i=1}^n (\Delta_{t,i} + e_{t,i})\bigr\|^2\bigr] \le q_{\mathcal{A}}^2
\mathbb{E}\bigl[\bigl\|\frac{1}{n}\sum_{i=1}^n (\Delta_{t,i} + e_{t,i})\bigr\|^2\bigr]$. -/
def HasCompressionDiscrepancy {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Δ e : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (q_A : ℝ) : Prop :=
  0 ≤ q_A ∧ q_A < 1 ∧
    ∀ t < T,
      ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, C (Δ t i ω + e t i ω) -
        (n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ∂P ≤
      q_A ^ 2 * ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ∂P

/-- Uniform stochastic gradient bound $\|g_{t,i}^{(k)}\| \le G$ for all $t < T, i \in [n],
k < K$. -/
def HasBoundedGradients {n d : ℕ} {Ω : Type*}
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T K : ℕ) (η_l G : ℝ) : Prop :=
  0 ≤ G ∧ ∀ t < T, ∀ i : Fin n, ∀ k < K, ∀ ω : Ω,
    ‖localGrad (θ t) g t η_l i k ω‖ ≤ G

/-- Counterexample witnessing the pseudocode update-sign discrepancy: on the $1$-smooth convex
objective $f(\theta) = \frac{1}{2}\|\theta\|^2$ over $\mathbb{R}^1$ ($n = 1, K = 1, \sigma = 0,
\sigma_g = 0$) with identity compressor ($q_{\mathcal{C}} = 0$) and nonzero initialization
$\theta_0 = e_0$, the literal pseudocode rule
$\theta_{t+1} = \theta_t - \eta \overline{\widetilde{\Delta}}_t$ with
$\Delta_{t,i} = \theta_{t,i}^{(K)} - \theta_t = -\eta_l g_{t,i}^{(0)}$ yields gradient ascent
$\theta_t = (1 + \eta \eta_l)^t e_0$, so $\|\nabla f(\theta_t)\|^2 = (1 + \eta \eta_l)^{2t} \ge 1$
for every $t \ge 0$ and fails to vanish as $T \to \infty$ for all $\eta, \eta_l > 0$. -/
theorem exists_pseudocode_ascent_counterexample :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2 / 2
    let gradF : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ θ ↦ θ
    let g : ℕ → Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ θ ↦ θ
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let pseudocodeTheta : ℝ → ℝ → ℕ → EuclideanSpace ℝ (Fin 1) := fun η η_l ↦
      Nat.rec (θ₀ ()) fun t prev ↦
        let θ_local := localTheta (fun _ ↦ prev) g t η_l 0 1 ()
        let Δ_signed := θ_local - prev
        prev - η • Δ_signed
    IsSmoothClients 1 f gradF ∧
      ∀ η η_l : ℝ, 0 < η → 0 < η_l → ∀ T : ℕ, 1 ≤ T →
        (1 : ℝ) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ‖clientAvgGrad gradF (pseudocodeTheta η η_l t)‖ ^ 2 := by
  intro f gradF g θ₀ pseudocodeTheta
  refine ⟨⟨zero_le_one, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq⟩,
    fun η η_l hη hη_l T hT ↦ ?_⟩
  have hformula : ∀ t : ℕ, pseudocodeTheta η η_l t = (1 + η * η_l) ^ t • θ₀ () := by
    intro t
    induction t with
    | zero => simp [pseudocodeTheta]
    | succ t ih =>
      have hstep :
          pseudocodeTheta η η_l (t + 1) = (1 + η * η_l) • pseudocodeTheta η η_l t := by
        change (let θ_local := localTheta (fun _ ↦ pseudocodeTheta η η_l t) g t η_l 0 1 ()
          pseudocodeTheta η η_l t - η • (θ_local - pseudocodeTheta η η_l t)) =
          (1 + η * η_l) • pseudocodeTheta η η_l t
        simp only [localTheta_succ, localTheta_zero, g, sub_sub_cancel_left, smul_neg,
          sub_neg_eq_add, smul_smul]
        module
      rw [hstep, ih, smul_smul, pow_succ']
  have hterm : ∀ t : ℕ, 1 ≤ ‖clientAvgGrad gradF (pseudocodeTheta η η_l t)‖ ^ 2 := by
    intro t
    have hgrad : clientAvgGrad gradF (pseudocodeTheta η η_l t) = pseudocodeTheta η η_l t := by
      simp [clientAvgGrad_def, gradF]
    rw [hgrad, hformula t, norm_smul]
    have hθ0 : ‖θ₀ ()‖ = 1 := by simp [θ₀]
    rw [hθ0, mul_one, Real.norm_of_nonneg (pow_nonneg (by positivity) t), ← pow_mul]
    exact one_le_pow₀ (by linarith [mul_pos hη hη_l])
  have hsum : (T : ℝ) ≤ ∑ t ∈ Finset.range T,
      ‖clientAvgGrad gradF (pseudocodeTheta η η_l t)‖ ^ 2 := by
    calc
      (T : ℝ) = ∑ _t ∈ Finset.range T, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ Finset.range T, ‖clientAvgGrad gradF (pseudocodeTheta η η_l t)‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ hterm t
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [← div_eq_inv_mul, le_div_iff₀ hT_pos, one_mul]
  exact hsum

end AssumptionsAndSignCounterexample

end Papers.arxiv_2211_14292
