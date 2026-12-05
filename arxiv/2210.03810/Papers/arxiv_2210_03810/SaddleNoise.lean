module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.Oracles
public import Papers.arxiv_2210_03810.SaddleEnvelope
public import Papers.arxiv_2210_03810.SaddlePointDet

/-!
# Stochastic Saddle-Point Gradient Bias, Noise Variance, and Counterexamples

Formalizes the stochastic saddle-point inexactness parameters, Remark 5 deterministic comparisons,
`L²` regularity of stacked and stochastic saddle gradients, inner and outer conditional bias and
noise variance bounds, and counterexamples to the unamended outer lemma (`arXiv:2210.03810v2`).

## Main declarations

* **Constants and Remark 8**: `stochSaddleDeltaYSq`, `stochSaddleDeltaXSq`,
  `detSaddleDeltaY_sq_le_stochSaddleDeltaYSq`, `detSaddleDeltaY_sq_lt_stochSaddleDeltaYSq`,
  `detSaddleDeltaX_sq_le_stochSaddleDeltaXSq`, `detSaddleDeltaX_sq_lt_stochSaddleDeltaXSq`.
* **Regularity and integrability**: `memLp_stackedGradX_comp`, `memLp_stackedGradY_comp`,
  `memLp_gxTil_comp`, `memLp_gyTil_comp`, `integrable_primalEnvelope_sub_sumSaddle`.
* **Bias and noise estimates**: `est_noise_saddle_Y_le`, `est_noise_saddle_X_le`.
* **Unamended bounds and counterexamples**: `paperStochSaddleBiasBound`,
  `paperStochSaddleNoiseBound`, `erratum3_counterexample_lemma_est_noise_X_bias`,
  `erratum3_counterexample_lemma_est_noise_X_noise`.

## Source correspondence

Read against `main.tex` (Section 4, Remark 8, Appendices D–E, `arXiv:2210.03810v2`):
* Lemma 4.3 (`\label{est_noise_Y_lemma}`, `\label{app:est_noise_Y_lemma}`): `stochSaddleDeltaYSq`,
  `est_noise_saddle_Y_le`.
* Lemma 4.4 (`\label{est_noise_X_lemma}`, `\label{app:est_noise_X_lemma}`): `stochSaddleDeltaXSq`,
  `integrable_primalEnvelope_sub_sumSaddle`, `est_noise_saddle_X_le`.
* Remark 8: `detSaddleDeltaY_sq_*`, `detSaddleDeltaX_sq_*`.
* Note on Lemma 4.4 (`\label{est_noise_X_lemma}`, `\label{app:est_noise_X_lemma}`):
  1. The literal bias bound omits the `n` factor on `2 * ε_y / μ_y + Δ_y^2 / (μ_y^2 * n)`, failing
     at `n = 10` (`erratum3_counterexample_lemma_est_noise_X_bias`).
  2. The literal noise bound omits the inner-gap term
     `6 * localLip Lxy ^ 2 * (2 * n * ε_y / μ_y + Δ_y^2 / μ_y^2) / n`, failing on `Bool` at
     `n = 1` (`erratum3_counterexample_lemma_est_noise_X_noise`).
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Stochastic Saddle Inexactness Constants and Deterministic Comparison -/

section StochSaddleConstants

/-- Squared effective inner-loop stochastic inexactness parameter
`19 * (localLip Lyy ^ 2 * δ'y + localLip Lyx ^ 2 * δ'x + σ ^ 2 + δ ^ 2)`. -/
def stochSaddleDeltaYSq {n : ℕ} (Lyx Lyy : Fin n → ℝ) (δ σ δ'x δ'y : ℝ) : ℝ :=
  19 * (localLip Lyy ^ 2 * δ'y + localLip Lyx ^ 2 * δ'x + σ ^ 2 + δ ^ 2)

/-- Defining formula for `stochSaddleDeltaYSq`. -/
theorem stochSaddleDeltaYSq_def {n : ℕ} (Lyx Lyy : Fin n → ℝ) (δ σ δ'x δ'y : ℝ) :
    stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y =
      19 * (localLip Lyy ^ 2 * δ'y + localLip Lyx ^ 2 * δ'x + σ ^ 2 + δ ^ 2) := by rfl

/-- Evaluation lemma for `stochSaddleDeltaYSq`. -/
@[simp, grind =] theorem stochSaddleDeltaYSq_apply {n : ℕ} (Lyx Lyy : Fin n → ℝ)
    (δ σ δ'x δ'y : ℝ) : stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y =
      19 * (localLip Lyy ^ 2 * δ'y + localLip Lyx ^ 2 * δ'x + σ ^ 2 + δ ^ 2) := by rfl

/-- Nonnegativity of `stochSaddleDeltaYSq` when `0 ≤ δ'x` and `0 ≤ δ'y`. -/
theorem stochSaddleDeltaYSq_nonneg {n : ℕ} {Lyx Lyy : Fin n → ℝ} {δ σ δ'x δ'y : ℝ}
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) : 0 ≤ stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y := by
  rw [stochSaddleDeltaYSq_def]; positivity

/-- Repaired squared effective outer-loop stochastic inexactness parameter. -/
noncomputable def stochSaddleDeltaXSq (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ σ δ'x δ'y εy ΔySq : ℝ) : ℝ :=
  22 * localLip Lxy ^ 2 * δ'y + 19 * localLip Lxx ^ 2 * δ'x + 19 * δ ^ 2 + 18 * σ ^ 2 +
    6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2)

/-- Defining formula for `stochSaddleDeltaXSq`. -/
theorem stochSaddleDeltaXSq_def (n : ℕ) (Lxx Lxy : Fin n → ℝ) (μy δ σ δ'x δ'y εy ΔySq : ℝ) :
    stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq =
      22 * localLip Lxy ^ 2 * δ'y + 19 * localLip Lxx ^ 2 * δ'x + 19 * δ ^ 2 + 18 * σ ^ 2 +
        6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) := by rfl

/-- Evaluation lemma for `stochSaddleDeltaXSq`. -/
@[simp, grind =] theorem stochSaddleDeltaXSq_apply (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ σ δ'x δ'y εy ΔySq : ℝ) : stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq =
      22 * localLip Lxy ^ 2 * δ'y + 19 * localLip Lxx ^ 2 * δ'x + 19 * δ ^ 2 + 18 * σ ^ 2 +
        6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) := by rfl

/-- Nonnegativity of `stochSaddleDeltaXSq` under nonnegative tolerances and `0 < μy`. -/
theorem stochSaddleDeltaXSq_nonneg {n : ℕ} {Lxx Lxy : Fin n → ℝ} {μy δ σ δ'x δ'y εy ΔySq : ℝ}
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) (hεy : 0 ≤ εy) (hμy : 0 < μy) (hΔy : 0 ≤ ΔySq) :
    0 ≤ stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq := by
  rw [stochSaddleDeltaXSq_def]; positivity

private lemma add_sq_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma add_three_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma detSaddleDeltaY_sq_le_three {n : ℕ} (Lyx Lyy : Fin n → ℝ) (δ δ'x δ'y : ℝ)
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) : detSaddleDeltaY Lyx Lyy δ δ'x δ'y ^ 2 ≤
      3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y + 3 * localLip Lyx ^ 2 * δ'x := by
  rw [detSaddleDeltaY_apply]
  have h3 := add_three_sq_le δ (localLip Lyy * Real.sqrt δ'y) (localLip Lyx * Real.sqrt δ'x)
  rw [mul_pow, mul_pow, Real.sq_sqrt hδ'y, Real.sq_sqrt hδ'x] at h3; linarith

/-- At zero oracle variance (`σ = 0`), `detSaddleDeltaY ^ 2 ≤ stochSaddleDeltaYSq`. -/
theorem detSaddleDeltaY_sq_le_stochSaddleDeltaYSq {n : ℕ} (Lyx Lyy : Fin n → ℝ)
    {δ δ'x δ'y : ℝ} (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) :
    detSaddleDeltaY Lyx Lyy δ δ'x δ'y ^ 2 ≤ stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y := by
  have h3 := detSaddleDeltaY_sq_le_three Lyx Lyy δ δ'x δ'y hδ'x hδ'y
  rw [stochSaddleDeltaYSq_apply]
  nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg (localLip Lyy)) hδ'y,
    mul_nonneg (sq_nonneg (localLip Lyx)) hδ'x]

/-- At `σ = 0` and `0 < δ`, `stochSaddleDeltaYSq` is strictly looser than `detSaddleDeltaY ^ 2`. -/
theorem detSaddleDeltaY_sq_lt_stochSaddleDeltaYSq {n : ℕ} (Lyx Lyy : Fin n → ℝ)
    {δ δ'x δ'y : ℝ} (hδ : 0 < δ) (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) :
    detSaddleDeltaY Lyx Lyy δ δ'x δ'y ^ 2 < stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y := by
  have h3 := detSaddleDeltaY_sq_le_three Lyx Lyy δ δ'x δ'y hδ'x hδ'y
  rw [stochSaddleDeltaYSq_apply]
  nlinarith [sq_pos_of_pos hδ, mul_nonneg (sq_nonneg (localLip Lyy)) hδ'y,
    mul_nonneg (sq_nonneg (localLip Lyx)) hδ'x]

private lemma detSaddleDeltaX_sq_le_core (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (μy δ δ'x δ'y εy : ℝ) (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) (hεy : 0 ≤ εy) (hμy : 0 < μy) :
    detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy (detSaddleDeltaY Lyx Lyy δ δ'x δ'y) ^ 2 ≤
      3 * δ ^ 2 + 6 * localLip Lxx ^ 2 * δ'x + 6 * localLip Lxy ^ 2 * δ'y +
        6 * localLip Lxy ^ 2 *
          (2 * (n : ℝ) * εy / μy + stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y / μy ^ 2) := by
  set Δy := detSaddleDeltaY Lyx Lyy δ δ'x δ'y
  have hΔy_le := detSaddleDeltaY_sq_le_stochSaddleDeltaYSq Lyx Lyy (δ := δ) hδ'x hδ'y
  rw [detSaddleDeltaX_apply, show δ + localLip Lxx * Real.sqrt δ'x +
      localLip Lxy * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy + Real.sqrt δ'y) =
      δ + (localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y) +
        localLip Lxy * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy) by ring]
  have h3 := add_three_sq_le δ (localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y)
    (localLip Lxy * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy))
  have h2_1 := add_sq_le_two_mul_sq (localLip Lxx * Real.sqrt δ'x) (localLip Lxy * Real.sqrt δ'y)
  have h2_2 := add_sq_le_two_mul_sq (Real.sqrt (2 * (n : ℝ) * εy / μy)) (Δy / μy)
  rw [mul_pow, mul_pow, Real.sq_sqrt hδ'x, Real.sq_sqrt hδ'y] at h2_1
  rw [Real.sq_sqrt (by positivity), div_pow] at h2_2; rw [mul_pow] at h3
  have hdiv := div_le_div_of_nonneg_right hΔy_le (sq_nonneg μy)
  have hterm3 : 3 * (localLip Lxy ^ 2 * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy) ^ 2) ≤
      6 * localLip Lxy ^ 2 *
        (2 * (n : ℝ) * εy / μy + stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y / μy ^ 2) := by
    nlinarith [sq_nonneg (localLip Lxy)]
  linarith

/-- At zero oracle variance (`σ = 0`), `detSaddleDeltaX ^ 2 ≤ stochSaddleDeltaXSq`. -/
theorem detSaddleDeltaX_sq_le_stochSaddleDeltaXSq (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    {μy δ δ'x δ'y εy : ℝ} (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) (hεy : 0 ≤ εy) (hμy : 0 < μy) :
    detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy (detSaddleDeltaY Lyx Lyy δ δ'x δ'y) ^ 2 ≤
      stochSaddleDeltaXSq n Lxx Lxy μy δ 0 δ'x δ'y εy
        (stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y) := by
  have hcore := detSaddleDeltaX_sq_le_core n Lxx Lxy Lyx Lyy μy δ δ'x δ'y εy hδ'x hδ'y hεy hμy
  rw [stochSaddleDeltaXSq_apply]
  nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg (localLip Lxx)) hδ'x,
    mul_nonneg (sq_nonneg (localLip Lxy)) hδ'y]

/-- At `σ = 0` and `0 < δ`, `stochSaddleDeltaXSq` is strictly looser than `detSaddleDeltaX ^ 2`. -/
theorem detSaddleDeltaX_sq_lt_stochSaddleDeltaXSq (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    {μy δ δ'x δ'y εy : ℝ} (hδ : 0 < δ) (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y)
    (hεy : 0 ≤ εy) (hμy : 0 < μy) :
    detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy (detSaddleDeltaY Lyx Lyy δ δ'x δ'y) ^ 2 <
      stochSaddleDeltaXSq n Lxx Lxy μy δ 0 δ'x δ'y εy
        (stochSaddleDeltaYSq Lyx Lyy δ 0 δ'x δ'y) := by
  have hcore := detSaddleDeltaX_sq_le_core n Lxx Lxy Lyx Lyy μy δ δ'x δ'y εy hδ'x hδ'y hεy hμy
  rw [stochSaddleDeltaXSq_apply]
  nlinarith [sq_pos_of_pos hδ, mul_nonneg (sq_nonneg (localLip Lxx)) hδ'x,
    mul_nonneg (sq_nonneg (localLip Lxy)) hδ'y]

end StochSaddleConstants

/-! ### 2. Product-State Gradient Regularity and Saddle-Gap Integrability -/

section ProductRegularity

private lemma memLp_comp₂_of_lip {Ω A B C : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
    {G : A → B → C} {L₁ L₂ : ℝ} (hcont : Continuous (Function.uncurry G))
    (hlip : ∀ a b, ‖G a b - G 0 0‖ ≤ L₁ * ‖a‖ + L₂ * ‖b‖)
    {x : Ω → A} {y : Ω → B} (hx2 : MemLp x 2 P) (hy2 : MemLp y 2 P) :
    MemLp (fun ω ↦ G (x ω) (y ω)) 2 P := by
  refine ((hx2.norm.const_mul L₁).add ((hy2.norm.const_mul L₂).add (memLp_const ‖G 0 0‖))).mono'
    (hcont.comp_aestronglyMeasurable (hx2.aestronglyMeasurable.prodMk hy2.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖G (x ω) (y ω)‖ ≤ L₁ * ‖x ω‖ + (L₂ * ‖y ω‖ + ‖G 0 0‖)
  linarith [norm_le_norm_sub_add (G (x ω) (y ω)) (G 0 0), hlip (x ω) (y ω)]

section StackedMemLp
variable {n : ℕ} {Ex Ey Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Stacked primal gradient `(X ω, Y ω) ↦ stackedGradX gx (X ω) (Y ω)` belongs to `L²(P)` whenever
`X, Y ∈ L²(P)` and the node family is locally block smooth. -/
theorem memLp_stackedGradX_comp {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) :
    MemLp (fun ω ↦ stackedGradX gx (X ω) (Y ω)) 2 P :=
  memLp_comp₂_of_lip hS.isBlockSmooth_stackedSaddle.continuous_gradX
    (fun X Y ↦ by
      simpa using (isBlockSmooth_iff.1 hS.isBlockSmooth_stackedSaddle).2.2.2.2.2.2.1 X 0 Y 0)
    hX2 hY2

/-- Stacked dual gradient `(X ω, Y ω) ↦ stackedGradY gy (X ω) (Y ω)` belongs to `L²(P)` whenever
`X, Y ∈ L²(P)` and the node family is locally block smooth. -/
theorem memLp_stackedGradY_comp {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) :
    MemLp (fun ω ↦ stackedGradY gy (X ω) (Y ω)) 2 P :=
  memLp_comp₂_of_lip hS.isBlockSmooth_stackedSaddle.continuous_gradY
    (fun X Y ↦ by
      simpa using (isBlockSmooth_iff.1 hS.isBlockSmooth_stackedSaddle).2.2.2.2.2.2.2 X 0 Y 0)
    hX2 hY2

end StackedMemLp

section OracleMemLp
variable {n : ℕ} {Ex Ey Ξ Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} {D : Measure Ξ} [IsProbabilityMeasure P]

/-- Stochastic primal oracle output `ω ↦ gxTil (X ω) (Y ω) (ξ ω)` belongs to `L²(P)` when `X` and
`Y` lie in `L²(P)` and `ξ` is an independent `D`-distributed draw. -/
theorem memLp_gxTil_comp {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ : ℝ} {gxTil : NetSpace n Ex → NetSpace n Ey → Ξ → NetSpace n Ex}
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξ : Ω → Ξ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) D
      (Function.uncurry gxTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hXm : Measurable X) (hYm : Measurable Y) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P) :
    MemLp (fun ω ↦ gxTil (X ω) (Y ω) (ξ ω)) 2 P := by
  have : IsProbabilityMeasure D :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  exact hOracle.memLp_comp hgxTil hS.isBlockSmooth_stackedSaddle.continuous_gradX.stronglyMeasurable
    (hXm.prodMk hYm) hξm hξ_law hindep (memLp_stackedGradX_comp hS hX2 hY2)

/-- Stochastic dual oracle output `ω ↦ gyTil (X ω) (Y ω) (ξ ω)` belongs to `L²(P)` when `X` and `Y`
lie in `L²(P)` and `ξ` is an independent `D`-distributed draw. -/
theorem memLp_gyTil_comp {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ : ℝ} {gyTil : NetSpace n Ex → NetSpace n Ey → Ξ → NetSpace n Ey}
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξ : Ω → Ξ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) D
      (Function.uncurry gyTil))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hXm : Measurable X) (hYm : Measurable Y) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P) :
    MemLp (fun ω ↦ gyTil (X ω) (Y ω) (ξ ω)) 2 P := by
  have : IsProbabilityMeasure D :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  exact hOracle.memLp_comp hgyTil hS.isBlockSmooth_stackedSaddle.continuous_gradY.stronglyMeasurable
    (hXm.prodMk hYm) hξm hξ_law hindep (memLp_stackedGradY_comp hS hX2 hY2)

end OracleMemLp

section SaddleGapIntegrability

private lemma integrable_blockSmooth_comp {Ω Ex Ey : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) {x : Ω → Ex} {y : Ω → Ey}
    (hx2 : MemLp x 2 P) (hy2 : MemLp y 2 P) : Integrable (fun ω ↦ φ (x ω) (y ω)) P := by
  have hdom : Integrable (fun ω ↦ |φ 0 0| + ‖gx 0 0‖ * ‖x ω‖ + ‖gy 0 0‖ * ‖y ω‖ +
      ((Lxx + Lxy) / 2) * ‖x ω‖ ^ 2 + ((Lyy + Lxy) / 2) * ‖y ω‖ ^ 2) P :=
    ((((integrable_const _).add ((hx2.norm.integrable one_le_two).const_mul ‖gx 0 0‖)).add
      ((hy2.norm.integrable one_le_two).const_mul ‖gy 0 0‖)).add
      ((hx2.integrable_norm_pow (by decide)).const_mul _)).add
      ((hy2.integrable_norm_pow (by decide)).const_mul _)
  refine hdom.mono (hS.continuous.comp_aestronglyMeasurable
    (hx2.aestronglyMeasurable.prodMk hy2.aestronglyMeasurable)) (Eventually.of_forall fun ω ↦ ?_)
  have h1 := (hS.hasLipschitzGrad_fst (y ω)).abs_sub_sub_inner_le 0 (x ω)
  have h2 := (hS.hasLipschitzGrad_snd 0).abs_sub_sub_inner_le 0 (y ω)
  have hgx_lip : ‖gx 0 (y ω) - gx 0 0‖ ≤ Lxy * ‖y ω‖ := by
    simpa using (isBlockSmooth_iff.1 hS).2.2.2.2.2.2.1 0 0 (y ω) 0
  rw [sub_zero] at h1 h2
  have hgx_norm : ‖gx 0 (y ω)‖ ≤ Lxy * ‖y ω‖ + ‖gx 0 0‖ := by
    linarith [norm_le_norm_sub_add (gx 0 (y ω)) (gx 0 0)]
  have hcs1 : |⟪gx 0 (y ω), x ω⟫| ≤ Lxy * ‖y ω‖ * ‖x ω‖ + ‖gx 0 0‖ * ‖x ω‖ :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hgx_norm (norm_nonneg _)).trans_eq (by ring))
  have hcs2 : |⟪gy 0 0, y ω⟫| ≤ ‖gy 0 0‖ * ‖y ω‖ := abs_real_inner_le_norm _ _
  have hmul_xy : Lxy * ‖y ω‖ * ‖x ω‖ ≤ (Lxy / 2) * ‖x ω‖ ^ 2 + (Lxy / 2) * ‖y ω‖ ^ 2 := by
    nlinarith [hS.2.1, sq_nonneg (‖x ω‖ - ‖y ω‖)]
  have hid : φ (x ω) (y ω) =
      (φ (x ω) (y ω) - φ 0 (y ω) - ⟪gx 0 (y ω), x ω⟫ + ⟪gx 0 (y ω), x ω⟫) +
      ((φ 0 (y ω) - φ 0 0 - ⟪gy 0 0, y ω⟫ + ⟪gy 0 0, y ω⟫) + φ 0 0) := by ring
  have htri : |φ (x ω) (y ω)| ≤
      (|φ (x ω) (y ω) - φ 0 (y ω) - ⟪gx 0 (y ω), x ω⟫| + |⟪gx 0 (y ω), x ω⟫|) +
      ((|φ 0 (y ω) - φ 0 0 - ⟪gy 0 0, y ω⟫| + |⟪gy 0 0, y ω⟫|) + |φ 0 0|) :=
    (congrArg abs hid).trans_le ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))))
  have hlin1 : ((Lxx + Lxy) / 2) * ‖x ω‖ ^ 2 = Lxx / 2 * ‖x ω‖ ^ 2 + Lxy / 2 * ‖x ω‖ ^ 2 := by ring
  have hlin2 : ((Lyy + Lxy) / 2) * ‖y ω‖ ^ 2 = Lyy / 2 * ‖y ω‖ ^ 2 + Lxy / 2 * ‖y ω‖ ^ 2 := by ring
  have hrhs_nn : 0 ≤ |φ 0 0| + ‖gx 0 0‖ * ‖x ω‖ + ‖gy 0 0‖ * ‖y ω‖ +
      ((Lxx + Lxy) / 2) * ‖x ω‖ ^ 2 + ((Lyy + Lxy) / 2) * ‖y ω‖ ^ 2 := by
    have := hS.1; have := hS.2.1; have := hS.2.2.2.1; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn]; linarith

/-- For any `x, y ∈ L²(P)`, the dual suboptimality gap
`ω ↦ primalEnvelope (sumSaddle φ) (x ω) - sumSaddle φ (x ω) (y ω)` is `P`-integrable. -/
theorem integrable_primalEnvelope_sub_sumSaddle {Ω Ex Ey : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    {n : ℕ} {Lxx Lxy Lyx Lyy : Fin n → ℝ} {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    {x : Ω → Ex} {y : Ω → Ey} (hx2 : MemLp x 2 P) (hy2 : MemLp y 2 P) :
    Integrable (fun ω ↦ primalEnvelope (sumSaddle φ) (x ω) - sumSaddle φ (x ω) (y ω)) P :=
  (integrable_comp_of_memLp_two (hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL) hx2).sub
    (integrable_blockSmooth_comp hS.isBlockSmooth_sumSaddle hx2 hy2)

end SaddleGapIntegrability
end ProductRegularity

/-! ### 3. Shared Conditional-Expectation Split and Inner/Outer Noise Bounds -/

section CondExpSplit

private lemma oracle_avg_condExp_split {n : ℕ} {α Ξ Ω F : Type*}
    [mα : MeasurableSpace α] [MeasurableSpace Ξ] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {D : Measure Ξ} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {δ σ : ℝ} {g : α → NetSpace n F} {gTil : α → Ξ → NetSpace n F}
    {Z : Ω → α} {ξ : Ω → Ξ} {H : Ω → F}
    (hOracle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hg_sm : StronglyMeasurable g)
    (hZm : Measurable Z) (hgZ : MemLp (g ∘ Z) 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D) (hindep : IndepFun Z ξ P)
    (hmZ : m ≤ MeasurableSpace.comap Z inferInstance)
    (hHm : StronglyMeasurable[m] H) (hHL2 : MemLp H 2 P) :
    let gBar : Ω → F := fun ω ↦ netAvg (gTil (Z ω) (ξ ω))
    let M : Ω → F := fun ω ↦ netAvg (oracleMean D gTil (Z ω))
    MemLp gBar 2 P ∧ MemLp M 2 P ∧
      ∫ ω, ‖(P[gBar | m]) ω - H ω‖ ^ 2 ∂P ≤ ∫ ω, ‖M ω - H ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖gBar ω - H ω‖ ^ 2 ∂P ≤ ∫ ω, ‖M ω - H ω‖ ^ 2 ∂P + σ ^ 2 / (n : ℝ) ∧
      ∫ ω, ‖(P[gBar | m]) ω - H ω‖ ^ 2 ∂P + ∫ ω, ‖(P[gBar | m]) ω - gBar ω‖ ^ 2 ∂P =
        ∫ ω, ‖gBar ω - H ω‖ ^ 2 ∂P := by
  intro gBar M
  have : IsProbabilityMeasure D :=
    hξ_law ▸ (Measure.isProbabilityMeasure_map_iff hξm.aemeasurable).2 inferInstance
  have hgTil_L2 := hOracle.memLp_comp hgTil hg_sm hZm hξm hξ_law hindep hgZ
  have hgBar_L2 : MemLp gBar 2 P := (netAvgCLM n F).comp_memLp' hgTil_L2
  have hM_stack_L2 := (hOracle.memLp_oracleMean_comp hgTil hZm hgZ).1
  have hM_L2 : MemLp M 2 P := (netAvgCLM n F).comp_memLp' hM_stack_L2
  have hbias := (integral_norm_condExp_le_of_condExp_sub_zero (hmZ.trans hZm.comap_le) hgBar_L2
    hM_L2 hHm hHL2 (hOracle.condExp_linear_sub_oracleMean_eq_zero (netAvgCLM n F) hgTil hg_sm hZm
      hξm hξ_law hindep hgZ hmZ)).2
  have hM_mZ : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] M :=
    ((netAvgCLM n F).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_oracleMean hgTil)).comp_measurable (comap_measurable Z)
  have haeZ := (integral_norm_condExp_le_of_condExp_sub_zero hZm.comap_le hgBar_L2 hM_L2
    (hHm.mono hmZ) hHL2 (hOracle.condExp_linear_sub_oracleMean_eq_zero (netAvgCLM n F) hgTil hg_sm
      hZm hξm hξ_law hindep hgZ le_rfl)).1
  have hMZ_eq := condExp_of_stronglyMeasurable hZm.comap_le hM_mZ (hM_L2.integrable one_le_two)
  have hpythZ := integral_norm_condExp_sub_sq_add_noise_sq hZm.comap_le hgBar_L2
    (hHm.mono hmZ) hHL2
  have h1 : ∫ ω, ‖(P[gBar | MeasurableSpace.comap Z inferInstance]) ω - H ω‖ ^ 2 ∂P =
      ∫ ω, ‖M ω - H ω‖ ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [haeZ] with ω hω; rw [hω, hMZ_eq])
  have h2 : ∫ ω, ‖gBar ω - (P[gBar | MeasurableSpace.comap Z inferInstance]) ω‖ ^ 2 ∂P =
      ∫ ω, ‖gBar ω - M ω‖ ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [haeZ] with ω hω; rw [hω, hMZ_eq])
  have hgBar_M_le : ∫ ω, ‖gBar ω - M ω‖ ^ 2 ∂P ≤ σ ^ 2 / (n : ℝ) := by
    calc ∫ ω, ‖gBar ω - M ω‖ ^ 2 ∂P
        ≤ ∫ ω, (n : ℝ)⁻¹ * ‖gTil (Z ω) (ξ ω) - oracleMean D gTil (Z ω)‖ ^ 2 ∂P := by
          refine integral_mono ((hgBar_L2.sub hM_L2).integrable_norm_pow (by decide))
            (((hgTil_L2.sub hM_stack_L2).integrable_norm_pow (by decide)).const_mul (n : ℝ)⁻¹)
            fun ω ↦ ?_
          rw [show gBar ω - M ω = netAvg (gTil (Z ω) (ξ ω) - oracleMean D gTil (Z ω)) by
            dsimp only [gBar, M]; rw [← netAvg_sub]]
          exact norm_netAvg_sq_le _
      _ = (n : ℝ)⁻¹ * ∫ ω, ‖gTil (Z ω) (ξ ω) - oracleMean D gTil (Z ω)‖ ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ σ ^ 2 / (n : ℝ) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (hOracle.integral_noise_sq_le hgTil hZm hξm hξ_law hindep)
            (inv_nonneg.2 (Nat.cast_nonneg n))
  have hpyth_m := integral_norm_condExp_sub_sq_add_noise_sq (hmZ.trans hZm.comap_le)
    hgBar_L2 hHm hHL2
  have hrev : ∫ ω, ‖(P[gBar | m]) ω - gBar ω‖ ^ 2 ∂P = ∫ ω, ‖gBar ω - (P[gBar | m]) ω‖ ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      show ‖(P[gBar | m]) ω - gBar ω‖ ^ 2 = ‖gBar ω - (P[gBar | m]) ω‖ ^ 2 by rw [norm_sub_rev])
  exact ⟨hgBar_L2, hM_L2, hbias, by linarith, by rw [hrev, hpyth_m]⟩

end CondExpSplit

section InnerBiasAndNoise

private lemma norm_oracleMean_sub_stackedGradY_consensusProj_sq_le {n : ℕ} {Ex Ey Ξ : Type*}
    {_mΞ : MeasurableSpace Ξ} {D : Measure Ξ}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ : ℝ} {gyTil : NetSpace n Ex → NetSpace n Ey → Ξ → NetSpace n Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) D
      (Function.uncurry gyTil))
    (X : NetSpace n Ex) (Y : NetSpace n Ey) :
    ‖oracleMean D (Function.uncurry gyTil) (X, Y) -
        stackedGradY gy (consensusProj X) (consensusProj Y)‖ ^ 2 ≤
      3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * ‖Y - consensusProj Y‖ ^ 2 +
        3 * localLip Lyx ^ 2 * ‖X - consensusProj X‖ ^ 2 := by
  have hS_iff := isBlockSmooth_iff.1 hS.isBlockSmooth_stackedSaddle
  have h1 : ‖oracleMean D (Function.uncurry gyTil) (X, Y) - stackedGradY gy X Y‖ ≤ δ := by
    rw [oracleMean_apply]; exact hOracle.2.2.2.1 (X, Y)
  have h2 : ‖stackedGradY gy X Y - stackedGradY gy X (consensusProj Y)‖ ≤
      localLip Lyy * ‖Y - consensusProj Y‖ := by
    simpa using hS_iff.2.2.2.2.2.2.2 X X Y (consensusProj Y)
  have h3 : ‖stackedGradY gy X (consensusProj Y) -
        stackedGradY gy (consensusProj X) (consensusProj Y)‖ ≤
      localLip Lyx * ‖X - consensusProj X‖ := by
    simpa using hS_iff.2.2.2.2.2.2.2 X (consensusProj X) (consensusProj Y) (consensusProj Y)
  have htri : ‖oracleMean D (Function.uncurry gyTil) (X, Y) -
        stackedGradY gy (consensusProj X) (consensusProj Y)‖ ≤
      δ + localLip Lyy * ‖Y - consensusProj Y‖ + localLip Lyx * ‖X - consensusProj X‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (oracleMean D (Function.uncurry gyTil) (X, Y))
        (stackedGradY gy X Y) (stackedGradY gy X (consensusProj Y)),
      norm_sub_le_norm_sub_add_norm_sub (oracleMean D (Function.uncurry gyTil) (X, Y))
        (stackedGradY gy X (consensusProj Y)) (stackedGradY gy (consensusProj X) (consensusProj Y))]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h3sq := add_three_sq_le δ (localLip Lyy * ‖Y - consensusProj Y‖)
    (localLip Lyx * ‖X - consensusProj X‖)
  rw [mul_pow, mul_pow] at h3sq; linarith

/-- Inner-variable conditional bias, total `L²` deviation, and conditional noise variance bounds
for `gY ω = netAvg (gyTil (X ω) (Y ω) (ξ ω))` given `(netAvg (X ω), netAvg (Y ω))`. -/
theorem est_noise_saddle_Y_le {n : ℕ} {Ex Ey Ξ Ω : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} {D : Measure Ξ} [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ δ'x δ'y : ℝ} {gyTil : NetSpace n Ex → NetSpace n Ey → Ξ → NetSpace n Ey}
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξ : Ω → Ξ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) D
      (Function.uncurry gyTil))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    (hXm : Measurable X) (hYm : Measurable Y) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P)
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y)
    (hconsX : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hconsY : ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ δ'y) :
    let gY : Ω → Ey := fun ω ↦ netAvg (gyTil (X ω) (Y ω) (ξ ω))
    let mXY : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω ↦ (netAvg (X ω), netAvg (Y ω))) inferInstance
    MemLp gY 2 P ∧
      ∫ ω, ‖gY ω - sumGradY gy (netAvg (X ω)) (netAvg (Y ω))‖ ^ 2 ∂P ≤
        (σ ^ 2 + 3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y + 3 * localLip Lyx ^ 2 * δ'x) /
          (n : ℝ) ∧
      ∫ ω, ‖(P[gY | mXY]) ω - sumGradY gy (netAvg (X ω)) (netAvg (Y ω))‖ ^ 2 ∂P ≤
        (3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y + 3 * localLip Lyx ^ 2 * δ'x) / (n : ℝ) ∧
      ∫ ω, ‖(P[gY | mXY]) ω - gY ω‖ ^ 2 ∂P ≤
        16 * (localLip Lyy ^ 2 * δ'y + localLip Lyx ^ 2 * δ'x + δ ^ 2) / (n : ℝ) +
          18 * σ ^ 2 / (n : ℝ) ∧
      ∫ ω, ‖(P[gY | mXY]) ω - sumGradY gy (netAvg (X ω)) (netAvg (Y ω))‖ ^ 2 ∂P +
          ∫ ω, ‖(P[gY | mXY]) ω - gY ω‖ ^ 2 ∂P ≤
        stochSaddleDeltaYSq Lyx Lyy δ σ δ'x δ'y / (n : ℝ) := by
  intro gY; dsimp only
  let Z : Ω → NetSpace n Ex × NetSpace n Ey := fun ω ↦ (X ω, Y ω)
  let H : Ω → Ey := fun ω ↦ sumGradY gy (netAvg (X ω)) (netAvg (Y ω))
  have hmXY_le_Z : MeasurableSpace.comap (fun ω ↦ (netAvg (X ω), netAvg (Y ω))) inferInstance ≤
      MeasurableSpace.comap Z inferInstance := by
    let φ_avg : NetSpace n Ex × NetSpace n Ey → Ex × Ey := fun p ↦ (netAvg p.1, netAvg p.2)
    change MeasurableSpace.comap (φ_avg ∘ Z) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((continuous_netAvg.comp continuous_fst).prodMk
        (continuous_netAvg.comp continuous_snd)).measurable.comap_le
  have hH_m : StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (netAvg (X ω), netAvg (Y ω))) inferInstance] H :=
    hS.isBlockSmooth_sumSaddle.continuous_gradY.stronglyMeasurable.comp_measurable
      (comap_measurable _)
  have hH_L2 : MemLp H 2 P := memLp_comp₂_of_lip hS.isBlockSmooth_sumSaddle.continuous_gradY
    (fun x y ↦ by
      simpa using (isBlockSmooth_iff.1 hS.isBlockSmooth_sumSaddle).2.2.2.2.2.2.2 x 0 y 0)
    ((netAvgCLM n Ex).comp_memLp' hX2) ((netAvgCLM n Ey).comp_memLp' hY2)
  obtain ⟨hgY_L2, hM_L2, hce_le, htot_le, hpyth_eq⟩ := oracle_avg_condExp_split hOracle hgyTil
    hS.isBlockSmooth_stackedSaddle.continuous_gradY.stronglyMeasurable (hXm.prodMk hYm)
    (memLp_stackedGradY_comp hS hX2 hY2) hξm hξ_law hindep hmXY_le_Z hH_m hH_L2
  dsimp only [Function.uncurry] at hgY_L2 hM_L2 hce_le htot_le hpyth_eq
  have hdiffX_int : Integrable (fun ω ↦ ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (hX2.sub ((consensusProjCLM n Ex).comp_memLp' hX2)).integrable_norm_pow (by decide)
  have hdiffY_int : Integrable (fun ω ↦ ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
    (hY2.sub ((consensusProjCLM n Ey).comp_memLp' hY2)).integrable_norm_pow (by decide)
  have hdom : Integrable (fun ω ↦ (n : ℝ)⁻¹ * (3 * δ ^ 2 +
      3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
      3 * localLip Lyx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2)) P :=
    (((integrable_const _).add (hdiffY_int.const_mul _)).add (hdiffX_int.const_mul _)).const_mul _
  have hMH_le : ∫ ω, ‖netAvg (oracleMean D (Function.uncurry gyTil) (X ω, Y ω)) - H ω‖ ^ 2 ∂P ≤
      (3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y + 3 * localLip Lyx ^ 2 * δ'x) / (n : ℝ) := by
    calc ∫ ω, ‖netAvg (oracleMean D (Function.uncurry gyTil) (X ω, Y ω)) - H ω‖ ^ 2 ∂P
        ≤ ∫ ω, (n : ℝ)⁻¹ * (3 * δ ^ 2 +
            3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
            3 * localLip Lyx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2) ∂P := by
          refine integral_mono ((hM_L2.sub hH_L2).integrable_norm_pow (by decide)) hdom fun ω ↦ ?_
          rw [show netAvg (oracleMean D (Function.uncurry gyTil) (X ω, Y ω)) - H ω =
              netAvg (oracleMean D (Function.uncurry gyTil) (X ω, Y ω) -
                stackedGradY gy (consensusProj (X ω)) (consensusProj (Y ω))) by
            dsimp only [H]; rw [← netAvg_stackedGradY_consensusProj gy, ← netAvg_sub]]
          exact (norm_netAvg_sq_le _).trans (mul_le_mul_of_nonneg_left
            (norm_oracleMean_sub_stackedGradY_consensusProj_sq_le hS hOracle (X ω) (Y ω))
            (inv_nonneg.2 (Nat.cast_nonneg n)))
      _ = (n : ℝ)⁻¹ * (3 * δ ^ 2 +
            3 * localLip Lyy ^ 2 * ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P +
            3 * localLip Lyx ^ 2 * ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P) := by
          have hI1 : Integrable
              (fun ω ↦ 3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
            (integrable_const _).add (hdiffY_int.const_mul _)
          rw [integral_const_mul, integral_add hI1 (hdiffX_int.const_mul _),
            integral_add (integrable_const _) (hdiffY_int.const_mul _), integral_const,
            integral_const_mul, integral_const_mul, probReal_univ, one_smul]
      _ ≤ _ := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (by
            linarith [mul_le_mul_of_nonneg_left hconsY (by positivity : 0 ≤ 3 * localLip Lyy ^ 2),
              mul_le_mul_of_nonneg_left hconsX (by positivity : 0 ≤ 3 * localLip Lyx ^ 2)])
            (inv_nonneg.2 (Nat.cast_nonneg n))
  have htot_bound : ∫ ω, ‖gY ω - H ω‖ ^ 2 ∂P ≤
      (σ ^ 2 + 3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y + 3 * localLip Lyx ^ 2 * δ'x) / (n : ℝ) :=
    (htot_le.trans (add_le_add hMH_le le_rfl)).trans_eq (by ring)
  have hce_nn : 0 ≤ ∫ ω, ‖(P[gY | MeasurableSpace.comap
      (fun ω ↦ (netAvg (X ω), netAvg (Y ω))) inferInstance]) ω - H ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hy_nn := mul_nonneg (sq_nonneg (localLip Lyy)) hδ'y
  have hx_nn := mul_nonneg (sq_nonneg (localLip Lyx)) hδ'x
  refine ⟨hgY_L2, htot_bound, hce_le.trans hMH_le, ?_, ?_⟩
  · refine (by linarith : _ ≤ (σ ^ 2 + 3 * δ ^ 2 + 3 * localLip Lyy ^ 2 * δ'y +
      3 * localLip Lyx ^ 2 * δ'x) / (n : ℝ)).trans ?_
    rw [← add_div]; exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg σ, sq_nonneg δ]) (Nat.cast_nonneg n)
  · rw [hpyth_eq]; refine htot_bound.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    rw [stochSaddleDeltaYSq_apply]; nlinarith [sq_nonneg σ, sq_nonneg δ]

end InnerBiasAndNoise

/-! ### 4. Outer-Variable Bias and Noise Variance Estimates -/

section OuterBiasAndNoise

private lemma norm_oracleMean_sub_primalEnvelopeGrad_sq_le {n : ℕ} [NeZero n] {Ex Ey Ξ : Type*}
    {_mΞ : MeasurableSpace Ξ} {D : Measure Ξ}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ : ℝ} {gxTil : NetSpace n Ex → NetSpace n Ey → Ξ → NetSpace n Ex}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) D
      (Function.uncurry gxTil))
    (X : NetSpace n Ex) (Y : NetSpace n Ey) :
    ‖netAvg (oracleMean D (Function.uncurry gxTil) (X, Y)) -
        primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg X)‖ ^ 2 ≤
      3 * δ ^ 2 / (n : ℝ) +
        3 * localLip Lxx ^ 2 * ‖X - consensusProj X‖ ^ 2 / (n : ℝ) +
        6 * localLip Lxy ^ 2 * ‖Y - consensusProj Y‖ ^ 2 / (n : ℝ) +
        6 * localLip Lxy ^ 2 * (2 / μy) *
          (primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : ‖netAvg (oracleMean D (Function.uncurry gxTil) (X, Y)) -
      sumGradX gx (netAvg X) (netAvg Y)‖ ≤
      (Real.sqrt n)⁻¹ * (δ + localLip Lxx * ‖X - consensusProj X‖ +
        localLip Lxy * ‖Y - consensusProj Y‖) := by
    rw [← netAvg_stackedGradX_consensusProj gx X Y, ← netAvg_sub]
    refine (norm_netAvg_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hbias : ‖oracleMean D (Function.uncurry gxTil) (X, Y) - stackedGradX gx X Y‖ ≤ δ := by
      rw [oracleMean_apply]; exact hOracle.2.2.2.1 (X, Y)
    have hlip := (isBlockSmooth_iff.1 hS.isBlockSmooth_stackedSaddle).2.2.2.2.2.2.1
      X (consensusProj X) Y (consensusProj Y)
    linarith [norm_sub_le_norm_sub_add_norm_sub (oracleMean D (Function.uncurry gxTil) (X, Y))
      (stackedGradX gx X Y) (stackedGradX gx (consensusProj X) (consensusProj Y))]
  set b := ‖sumGradX gx (netAvg X) (netAvg Y) -
    primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg X)‖
  have hb_sq : b ^ 2 ≤ localLip Lxy ^ 2 * ((2 / μy) *
      (primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y))) := by
    have hgap_nn := mul_nonneg (div_nonneg zero_le_two hPL.muy_pos.le)
      (sub_nonneg.2 (le_primalEnvelope hPL (netAvg X) (netAvg Y)))
    exact (norm_gradX_sub_primalEnvelopeGrad_sq_le hS.isBlockSmooth_sumSaddle hPL (netAvg X)
      (netAvg Y)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (globalLip_nonneg fun i ↦ (hS i).2.1.le)
          (globalLip_le_localLip Lxy) 2) hgap_nn)
  have htri : ‖netAvg (oracleMean D (Function.uncurry gxTil) (X, Y)) -
      primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg X)‖ ≤
      (Real.sqrt n)⁻¹ * δ + (Real.sqrt n)⁻¹ * (localLip Lxx * ‖X - consensusProj X‖) +
        ((Real.sqrt n)⁻¹ * (localLip Lxy * ‖Y - consensusProj Y‖) + b) := by
    have hadd := norm_add_le
      (netAvg (oracleMean D (Function.uncurry gxTil) (X, Y)) - sumGradX gx (netAvg X) (netAvg Y))
      (sumGradX gx (netAvg X) (netAvg Y) -
        primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg X))
    rw [sub_add_sub_cancel] at hadd; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h3 := add_three_sq_le ((Real.sqrt n)⁻¹ * δ)
    ((Real.sqrt n)⁻¹ * (localLip Lxx * ‖X - consensusProj X‖))
    ((Real.sqrt n)⁻¹ * (localLip Lxy * ‖Y - consensusProj Y‖) + b)
  have h2_cd := add_sq_le_two_mul_sq ((Real.sqrt n)⁻¹ * (localLip Lxy * ‖Y - consensusProj Y‖)) b
  rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le] at h3
  rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, mul_pow] at h2_cd
  exact (by linarith : _ ≤ 3 * ((n : ℝ)⁻¹ * δ ^ 2) +
    3 * ((n : ℝ)⁻¹ * (localLip Lxx ^ 2 * ‖X - consensusProj X‖ ^ 2)) +
    6 * ((n : ℝ)⁻¹ * (localLip Lxy ^ 2 * ‖Y - consensusProj Y‖ ^ 2)) +
    6 * (localLip Lxy ^ 2 * ((2 / μy) * (primalEnvelope (sumSaddle φ) (netAvg X) -
      sumSaddle φ (netAvg X) (netAvg Y))))).trans_eq (by ring)

/-- Outer-variable conditional bias, total `L²` deviation, and repaired conditional noise variance
bounds for `hX ω = netAvg (gxTil (X ω) (Y ω) (ξ ω))` given `netAvg (X ω)`. -/
theorem est_noise_saddle_X_le {n : ℕ} [NeZero n] {Ex Ey Ξ Ω : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} {D : Measure Ξ} [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ σ δ'x δ'y εy ΔySq : ℝ} {gxTil : NetSpace n Ex → NetSpace n Ey → Ξ → NetSpace n Ex}
    {X : Ω → NetSpace n Ex} {Y : Ω → NetSpace n Ey} {ξ : Ω → Ξ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracle : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) D
      (Function.uncurry gxTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hXm : Measurable X) (hYm : Measurable Y) (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (hξm : Measurable ξ) (hξ_law : Measure.map ξ P = D)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P)
    (hδ'x : 0 ≤ δ'x) (hδ'y : 0 ≤ δ'y) (hεy : 0 ≤ εy) (hΔy : 0 ≤ ΔySq)
    (hconsX : ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ δ'x)
    (hconsY : ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ δ'y)
    (hgapY : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ εy + ΔySq / (2 * μy * (n : ℝ))) :
    let hX : Ω → Ex := fun ω ↦ netAvg (gxTil (X ω) (Y ω) (ξ ω))
    let f := primalEnvelope (sumSaddle φ)
    let gradF := primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)
    let mX : MeasurableSpace Ω := MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance
    MemLp hX 2 P ∧
      Integrable (fun ω ↦ f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) P ∧
      ∫ ω, ‖hX ω - gradF (netAvg (X ω))‖ ^ 2 ∂P ≤
        (σ ^ 2 + 3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
          6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2 + δ'y)) / (n : ℝ) ∧
      ∫ ω, ‖(P[hX | mX]) ω - gradF (netAvg (X ω))‖ ^ 2 ∂P ≤
        (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
          6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2 + δ'y)) / (n : ℝ) ∧
      ∫ ω, ‖(P[hX | mX]) ω - hX ω‖ ^ 2 ∂P ≤
        16 * (localLip Lxy ^ 2 * δ'y + localLip Lxx ^ 2 * δ'x + δ ^ 2) / (n : ℝ) +
          18 * σ ^ 2 / (n : ℝ) +
          6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) / (n : ℝ) ∧
      ∫ ω, ‖(P[hX | mX]) ω - gradF (netAvg (X ω))‖ ^ 2 ∂P +
          ∫ ω, ‖(P[hX | mX]) ω - hX ω‖ ^ 2 ∂P ≤
        stochSaddleDeltaXSq n Lxx Lxy μy δ σ δ'x δ'y εy ΔySq / (n : ℝ) := by
  intro hX f gradF; dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμy_pos : 0 < μy := hPL.muy_pos
  let Z : Ω → NetSpace n Ex × NetSpace n Ey := fun ω ↦ (X ω, Y ω)
  let H : Ω → Ex := fun ω ↦ gradF (netAvg (X ω))
  have havgX_L2 : MemLp (fun ω ↦ netAvg (X ω)) 2 P := (netAvgCLM n Ex).comp_memLp' hX2
  have hgap_int :
      Integrable (fun ω ↦ f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) P :=
    integrable_primalEnvelope_sub_sumSaddle hS hPL havgX_L2 ((netAvgCLM n Ey).comp_memLp' hY2)
  have hL_env := hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hmX_le_Z : MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance ≤
      MeasurableSpace.comap Z inferInstance := by
    let φ_fst : NetSpace n Ex × NetSpace n Ey → Ex := fun p ↦ netAvg p.1
    change MeasurableSpace.comap (φ_fst ∘ Z) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (continuous_netAvg.comp continuous_fst).measurable.comap_le
  have hH_m : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance] H :=
    hL_env.continuous_grad.stronglyMeasurable.comp_measurable (comap_measurable _)
  obtain ⟨hhX_L2, hM_L2, hce_le, htot_le, hpyth_eq⟩ := oracle_avg_condExp_split hOracle hgxTil
    hS.isBlockSmooth_stackedSaddle.continuous_gradX.stronglyMeasurable (hXm.prodMk hYm)
    (memLp_stackedGradX_comp hS hX2 hY2) hξm hξ_law hindep hmX_le_Z hH_m
    (memLp_grad_comp_of_memLp_two hL_env havgX_L2)
  dsimp only [Function.uncurry] at hhX_L2 hM_L2 hce_le htot_le hpyth_eq
  have hdiffX_int : Integrable (fun ω ↦ ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
    (hX2.sub ((consensusProjCLM n Ex).comp_memLp' hX2)).integrable_norm_pow (by decide)
  have hdiffY_int : Integrable (fun ω ↦ ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
    (hY2.sub ((consensusProjCLM n Ey).comp_memLp' hY2)).integrable_norm_pow (by decide)
  have ht2_i := hdiffX_int.const_mul (3 * localLip Lxx ^ 2 / (n : ℝ))
  have ht3_i := hdiffY_int.const_mul (6 * localLip Lxy ^ 2 / (n : ℝ))
  have hdom : Integrable (fun ω ↦ 3 * δ ^ 2 / (n : ℝ) +
      (3 * localLip Lxx ^ 2 / (n : ℝ)) * ‖X ω - consensusProj (X ω)‖ ^ 2 +
      (6 * localLip Lxy ^ 2 / (n : ℝ)) * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
      6 * localLip Lxy ^ 2 * (2 / μy) *
        (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω)))) P :=
    (((integrable_const _).add ht2_i).add ht3_i).add (hgap_int.const_mul _)
  have hgap_term : 6 * localLip Lxy ^ 2 * (2 / μy) *
      ∫ ω, (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤
      6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) / (n : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hgapY
      (by positivity : 0 ≤ 6 * localLip Lxy ^ 2 * (2 / μy))).trans_eq ?_
    have := hn_pos.ne'; have := hμy_pos.ne'; field_simp
  have hMH_le : ∫ ω, ‖netAvg (oracleMean D (Function.uncurry gxTil) (X ω, Y ω)) - H ω‖ ^ 2 ∂P ≤
      (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
        6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2 + δ'y)) / (n : ℝ) := by
    calc ∫ ω, ‖netAvg (oracleMean D (Function.uncurry gxTil) (X ω, Y ω)) - H ω‖ ^ 2 ∂P
        ≤ ∫ ω, (3 * δ ^ 2 / (n : ℝ) +
            (3 * localLip Lxx ^ 2 / (n : ℝ)) * ‖X ω - consensusProj (X ω)‖ ^ 2 +
            (6 * localLip Lxy ^ 2 / (n : ℝ)) * ‖Y ω - consensusProj (Y ω)‖ ^ 2 +
            6 * localLip Lxy ^ 2 * (2 / μy) *
              (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω)))) ∂P := by
          refine integral_mono ((hM_L2.sub (memLp_grad_comp_of_memLp_two hL_env
            havgX_L2)).integrable_norm_pow (by decide)) hdom fun ω ↦ ?_
          have hpt := norm_oracleMean_sub_primalEnvelopeGrad_sq_le hS hPL hOracle (X ω) (Y ω)
          have hrx : 3 * localLip Lxx ^ 2 * ‖X ω - consensusProj (X ω)‖ ^ 2 / (n : ℝ) =
              (3 * localLip Lxx ^ 2 / (n : ℝ)) * ‖X ω - consensusProj (X ω)‖ ^ 2 := by ring
          have hry : 6 * localLip Lxy ^ 2 * ‖Y ω - consensusProj (Y ω)‖ ^ 2 / (n : ℝ) =
              (6 * localLip Lxy ^ 2 / (n : ℝ)) * ‖Y ω - consensusProj (Y ω)‖ ^ 2 := by ring
          dsimp only [H, f, gradF]; linarith
      _ = 3 * δ ^ 2 / (n : ℝ) +
            (3 * localLip Lxx ^ 2 / (n : ℝ)) * ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P +
            (6 * localLip Lxy ^ 2 / (n : ℝ)) * ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P +
            6 * localLip Lxy ^ 2 * (2 / μy) *
              ∫ ω, (f (netAvg (X ω)) - sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P := by
          have hI1 : Integrable (fun ω ↦ 3 * δ ^ 2 / (n : ℝ) +
              (3 * localLip Lxx ^ 2 / (n : ℝ)) * ‖X ω - consensusProj (X ω)‖ ^ 2) P :=
            (integrable_const _).add ht2_i
          have hI2 : Integrable (fun ω ↦ 3 * δ ^ 2 / (n : ℝ) +
              (3 * localLip Lxx ^ 2 / (n : ℝ)) * ‖X ω - consensusProj (X ω)‖ ^ 2 +
              (6 * localLip Lxy ^ 2 / (n : ℝ)) * ‖Y ω - consensusProj (Y ω)‖ ^ 2) P :=
            hI1.add ht3_i
          rw [integral_add hI2 (hgap_int.const_mul _), integral_add hI1 ht3_i,
            integral_add (integrable_const _) ht2_i, integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hconsX
            (by positivity : 0 ≤ 3 * localLip Lxx ^ 2 / (n : ℝ))
          have := mul_le_mul_of_nonneg_left hconsY
            (by positivity : 0 ≤ 6 * localLip Lxy ^ 2 / (n : ℝ))
          linarith [show 3 * δ ^ 2 / (n : ℝ) + (3 * localLip Lxx ^ 2 / (n : ℝ)) * δ'x +
            (6 * localLip Lxy ^ 2 / (n : ℝ)) * δ'y +
            6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) / (n : ℝ) =
            (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x + 6 * localLip Lxy ^ 2 *
              (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2 + δ'y)) / (n : ℝ) by ring]
  have htot_bound : ∫ ω, ‖hX ω - H ω‖ ^ 2 ∂P ≤
      (σ ^ 2 + 3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
        6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2 + δ'y)) / (n : ℝ) :=
    (htot_le.trans (add_le_add hMH_le le_rfl)).trans_eq (by ring)
  have hce_nn : 0 ≤ ∫ ω,
      ‖(P[hX | MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance]) ω - H ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hy_nn := mul_nonneg (sq_nonneg (localLip Lxy)) hδ'y
  have hx_nn := mul_nonneg (sq_nonneg (localLip Lxx)) hδ'x
  have h3 : 0 ≤ 6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2) := by positivity
  refine ⟨hhX_L2, hgap_int, htot_bound, hce_le.trans hMH_le, ?_, ?_⟩
  · refine (by linarith : _ ≤ (σ ^ 2 + 3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
      6 * localLip Lxy ^ 2 * (2 * (n : ℝ) * εy / μy + ΔySq / μy ^ 2 + δ'y)) / (n : ℝ)).trans ?_
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg σ, sq_nonneg δ]) hn_pos.le
  · rw [hpyth_eq]; refine htot_bound.trans (div_le_div_of_nonneg_right ?_ hn_pos.le)
    rw [stochSaddleDeltaXSq_apply]; nlinarith [sq_nonneg σ, sq_nonneg δ]

end OuterBiasAndNoise

/-! ### 5. Literal Unamended Outer Bounds and Verified Counterexamples -/

section Erratum3Counterexamples

/-- Literal unamended outer conditional bias bound from the paper. -/
noncomputable def paperStochSaddleBiasBound (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ δ'x δ'y εy ΔySq : ℝ) : ℝ :=
  (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
    6 * localLip Lxy ^ 2 * (2 * εy / μy + ΔySq / (μy ^ 2 * (n : ℝ)) + δ'y)) / (n : ℝ)

/-- Defining formula for `paperStochSaddleBiasBound`. -/
theorem paperStochSaddleBiasBound_def (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ δ'x δ'y εy ΔySq : ℝ) : paperStochSaddleBiasBound n Lxx Lxy μy δ δ'x δ'y εy ΔySq =
      (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
        6 * localLip Lxy ^ 2 * (2 * εy / μy + ΔySq / (μy ^ 2 * (n : ℝ)) + δ'y)) / (n : ℝ) := by
  rfl

/-- Evaluation lemma for `paperStochSaddleBiasBound`. -/
@[simp, grind =] theorem paperStochSaddleBiasBound_apply (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ δ'x δ'y εy ΔySq : ℝ) : paperStochSaddleBiasBound n Lxx Lxy μy δ δ'x δ'y εy ΔySq =
      (3 * δ ^ 2 + 3 * localLip Lxx ^ 2 * δ'x +
        6 * localLip Lxy ^ 2 * (2 * εy / μy + ΔySq / (μy ^ 2 * (n : ℝ)) + δ'y)) / (n : ℝ) := by
  rfl

/-- Literal unamended outer conditional noise bound from the paper. -/
noncomputable def paperStochSaddleNoiseBound (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (δ σ δ'x δ'y : ℝ) : ℝ :=
  16 * (localLip Lxy ^ 2 * δ'y + localLip Lxx ^ 2 * δ'x + δ ^ 2) / (n : ℝ) +
    18 * σ ^ 2 / (n : ℝ)

/-- Defining formula for `paperStochSaddleNoiseBound`. -/
theorem paperStochSaddleNoiseBound_def (n : ℕ) (Lxx Lxy : Fin n → ℝ) (δ σ δ'x δ'y : ℝ) :
    paperStochSaddleNoiseBound n Lxx Lxy δ σ δ'x δ'y =
      16 * (localLip Lxy ^ 2 * δ'y + localLip Lxx ^ 2 * δ'x + δ ^ 2) / (n : ℝ) +
        18 * σ ^ 2 / (n : ℝ) := by rfl

/-- Evaluation lemma for `paperStochSaddleNoiseBound`. -/
@[simp, grind =] theorem paperStochSaddleNoiseBound_apply (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (δ σ δ'x δ'y : ℝ) : paperStochSaddleNoiseBound n Lxx Lxy δ σ δ'x δ'y =
      16 * (localLip Lxy ^ 2 * δ'y + localLip Lxx ^ 2 * δ'x + δ ^ 2) / (n : ℝ) +
        18 * σ ^ 2 / (n : ℝ) := by rfl

private lemma localLip_const_val {n : ℕ} [NeZero n] (c : ℝ) :
    localLip (fun _ : Fin n ↦ c) = c := by
  rw [localLip_apply]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Fin n ↦ c) (mem_univ 0))

private lemma integral_uniform_bool (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      (f true + f false) / 2 := by
  have hd : ∀ b : Bool, Integrable f (Measure.dirac b) := fun b ↦
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable (max |f true| |f false|)
      (Eventually.of_forall fun x ↦ by cases x <;> simp [Real.norm_eq_abs])
  rw [integral_add_measure ((hd true).smul_measure (by norm_num))
    ((hd false).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp; ring

private lemma coupledQuad_counterexample_setup (n : ℕ) [NeZero n] (D : Measure Unit)
    [IsProbabilityMeasure D] :
    let φ : Fin n → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadSaddle
    let gx : Fin n → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradX
    let gy : Fin n → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradY
    let gxTil : NetSpace n ℝ → NetSpace n ℝ → Unit → NetSpace n ℝ :=
      fun X Y _ ↦ stackedGradX gx X Y
    IsLocalBlockSmoothFamily (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 1)
        φ gx gy ∧
      IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) ∧
      sumSaddle φ = coupledQuadSaddle ∧ sumGradX gx = coupledQuadGradX ∧
      IsBiasedGradOracle 0 0 (Function.uncurry (stackedGradX gx)) D (Function.uncurry gxTil) ∧
      StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)) := by
  intro φ gx gy gxTil
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hS : IsLocalBlockSmoothFamily (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ 10) (fun _ ↦ 10)
      (fun _ ↦ 1) φ gx gy :=
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num, isBlockSmooth_coupledQuadSaddle⟩
  have hsum_φ : sumSaddle φ = coupledQuadSaddle := by
    ext x y; simp [φ, sumSaddle_apply, Finset.sum_const]; field_simp
  have hsum_gx : sumGradX gx = coupledQuadGradX := by
    ext x y; simp [gx, sumGradX_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]; field_simp
  have hsum_gy : sumGradY gy = coupledQuadGradY := by
    ext x y; simp [gy, sumGradY_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]; field_simp
  have hPL : IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) := by
    rw [hsum_φ, hsum_gx, hsum_gy]; exact isTwoSidedPL_coupledQuadSaddle
  have hdet : IsDetBiasedOracle 0 (Function.uncurry (stackedGradX gx))
      (Function.uncurry (stackedGradX gx)) := ⟨le_rfl, fun _ ↦ by simp⟩
  exact ⟨hS, hPL, hsum_φ, hsum_gx, hdet.isBiasedGradOracle D,
    (hS.isBlockSmooth_stackedSaddle.continuous_gradX.comp continuous_fst).stronglyMeasurable⟩

/-- **Counterexample to unamended outer conditional bias bound:** on `n = 10`, `Ex = Ey = ℝ`,
`φ_i = coupledQuadSaddle`, `(Ω, P) = (Unit, Measure.dirac ())`, `(Ξ, D) = (Unit, Measure.dirac ())`,
`δ = σ = δ'x = δ'y = ΔySq = 0`, `εy = 1 / 2`, `X ≡ consensusLift 10 0`, and
`Y ≡ consensusLift 10 1`, all standing assumptions hold while the conditional bias² equals `100`,
strictly exceeding the unscaled literal RHS `60`. -/
theorem erratum3_counterexample_lemma_est_noise_X_bias :
    let Lxx : Fin 10 → ℝ := fun _ ↦ 1; let Lxy : Fin 10 → ℝ := fun _ ↦ 10
    let Lyx : Fin 10 → ℝ := fun _ ↦ 10; let Lyy : Fin 10 → ℝ := fun _ ↦ 1
    let φ : Fin 10 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadSaddle
    let gx : Fin 10 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradX
    let gy : Fin 10 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradY
    let P : Measure Unit := Measure.dirac (); let D : Measure Unit := Measure.dirac ()
    let gxTil : NetSpace 10 ℝ → NetSpace 10 ℝ → Unit → NetSpace 10 ℝ :=
      fun X Y _ ↦ stackedGradX gx X Y
    let X : Unit → NetSpace 10 ℝ := fun _ ↦ consensusLift 10 (0 : ℝ)
    let Y : Unit → NetSpace 10 ℝ := fun _ ↦ consensusLift 10 (1 : ℝ)
    let ξ : Unit → Unit := fun _ ↦ ()
    let hX : Unit → ℝ := fun ω ↦ netAvg (gxTil (X ω) (Y ω) (ξ ω))
    let gradF := primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)
    IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy ∧
      IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) ∧
      IsBiasedGradOracle 0 0 (Function.uncurry (stackedGradX gx)) D (Function.uncurry gxTil) ∧
      StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)) ∧
      Measurable X ∧ Measurable Y ∧ MemLp X 2 P ∧ MemLp Y 2 P ∧
      Measurable ξ ∧ Measure.map ξ P = D ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P ∧
      ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ 0 ∧
      ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ 0 ∧
      ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ (1 / 2 : ℝ) + 0 / (2 * 1 * (10 : ℝ)) ∧
      let mX : MeasurableSpace Unit := MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance
      ∫ ω, ‖(P[hX | mX]) ω - gradF (netAvg (X ω))‖ ^ 2 ∂P = 100 ∧
      paperStochSaddleBiasBound 10 Lxx Lxy 1 0 0 0 (1 / 2) 0 = 60 ∧
      paperStochSaddleBiasBound 10 Lxx Lxy 1 0 0 0 (1 / 2) 0 <
        ∫ ω, ‖(P[hX | mX]) ω - gradF (netAvg (X ω))‖ ^ 2 ∂P := by
  intro Lxx Lxy Lyx Lyy φ gx gy P D gxTil X Y ξ hX gradF; dsimp only
  obtain ⟨hS, hPL, hsum_φ, hsum_gx, hOracle, hgxTil_sm⟩ := coupledQuad_counterexample_setup 10 D
  have hξ_law : Measure.map ξ P = D := by
    dsimp only [ξ]; rw [Measure.map_const, measure_univ, one_smul]
  have hgapY : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
      sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ (1 / 2 : ℝ) + 0 / (2 * 1 * (10 : ℝ)) := by
    have hpt : ∀ ω : Unit, primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y ω)) = 1 / 2 := fun ω ↦ by
      dsimp only [X, Y]; rw [netAvg_consensusLift, netAvg_consensusLift, hsum_φ,
        primalEnvelope_coupledQuadSaddle, coupledQuadSaddle_apply]; norm_num
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]; norm_num
  have hhX_val : hX = fun _ ↦ (10 : ℝ) := by
    ext ω; dsimp only [hX, gxTil, X, Y]
    rw [netAvg_stackedGradX_consensusLift, hsum_gx, coupledQuadGradX_apply]; norm_num
  have hgradF_val : ∀ ω : Unit, gradF (netAvg (X ω)) = 0 := fun ω ↦ by
    dsimp only [gradF, X]
    rw [netAvg_consensusLift, hsum_φ, hsum_gx, primalEnvelopeGrad_coupledQuadSaddle]; norm_num
  have hce_eq : P[hX | MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance] =
      fun _ ↦ (10 : ℝ) := by
    rw [hhX_val]
    have hm_le : MeasurableSpace.comap (fun ω : Unit ↦ netAvg (X ω)) inferInstance ≤
        (inferInstance : MeasurableSpace Unit) := (measurable_of_countable _).comap_le
    exact condExp_const hm_le (10 : ℝ)
  have hbias_val : ∫ ω, ‖(P[hX | MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance]) ω -
      gradF (netAvg (X ω))‖ ^ 2 ∂P = 100 := by
    rw [hce_eq]; simp_rw [hgradF_val]; simp [P]; norm_num
  have hpaper_val : paperStochSaddleBiasBound 10 Lxx Lxy 1 0 0 0 (1 / 2) 0 = 60 := by
    rw [paperStochSaddleBiasBound_apply, localLip_const_val, localLip_const_val]; norm_num
  refine ⟨hS, hPL, hOracle, hgxTil_sm, measurable_const, measurable_const, memLp_const _,
    memLp_const _, measurable_const, hξ_law, indepFun_const_right _ _, by simp [X], by simp [Y],
    hgapY, hbias_val, hpaper_val, by linarith⟩

/-- **Counterexample to unamended outer conditional noise bound:** on `n = 1`, `Ex = Ey = ℝ`,
`φ_0 = coupledQuadSaddle`, `Ω = Bool` with uniform probability measure
`(1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false`,
`(Ξ, D) = (Unit, Measure.dirac ())`, `δ = σ = δ'x = δ'y = ΔySq = 0`, `εy = 1 / 2`,
`X ω = consensusLift 1 0`, and `Y ω = consensusLift 1 (if ω then 1 else -1)`, all standing
assumptions hold while `P[hX | mX] =ᵐ[P] 0` and the conditional noise variance equals `100`,
strictly exceeding the literal RHS `0`. -/
theorem erratum3_counterexample_lemma_est_noise_X_noise :
    let Lxx : Fin 1 → ℝ := fun _ ↦ 1; let Lxy : Fin 1 → ℝ := fun _ ↦ 10
    let Lyx : Fin 1 → ℝ := fun _ ↦ 10; let Lyy : Fin 1 → ℝ := fun _ ↦ 1
    let φ : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadSaddle
    let gx : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradX
    let gy : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradY
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let D : Measure Unit := Measure.dirac ()
    let gxTil : NetSpace 1 ℝ → NetSpace 1 ℝ → Unit → NetSpace 1 ℝ :=
      fun X Y _ ↦ stackedGradX gx X Y
    let X : Bool → NetSpace 1 ℝ := fun _ ↦ consensusLift 1 (0 : ℝ)
    let Y : Bool → NetSpace 1 ℝ := fun ω ↦ consensusLift 1 (if ω then (1 : ℝ) else -1)
    let ξ : Bool → Unit := fun _ ↦ ()
    let hX : Bool → ℝ := fun ω ↦ netAvg (gxTil (X ω) (Y ω) (ξ ω))
    IsProbabilityMeasure P ∧
      IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy ∧
      IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) ∧
      IsBiasedGradOracle 0 0 (Function.uncurry (stackedGradX gx)) D (Function.uncurry gxTil) ∧
      StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)) ∧
      Measurable X ∧ Measurable Y ∧ MemLp X 2 P ∧ MemLp Y 2 P ∧
      Measurable ξ ∧ Measure.map ξ P = D ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) ξ P ∧
      ∫ ω, ‖X ω - consensusProj (X ω)‖ ^ 2 ∂P ≤ 0 ∧
      ∫ ω, ‖Y ω - consensusProj (Y ω)‖ ^ 2 ∂P ≤ 0 ∧
      ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
          sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ (1 / 2 : ℝ) + 0 / (2 * 1 * (1 : ℝ)) ∧
      let mX : MeasurableSpace Bool := MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance
      P[hX | mX] =ᵐ[P] 0 ∧
      ∫ ω, ‖(P[hX | mX]) ω - hX ω‖ ^ 2 ∂P = 100 ∧
      paperStochSaddleNoiseBound 1 Lxx Lxy 0 0 0 0 = 0 ∧
      paperStochSaddleNoiseBound 1 Lxx Lxy 0 0 0 0 <
        ∫ ω, ‖(P[hX | mX]) ω - hX ω‖ ^ 2 ∂P := by
  intro Lxx Lxy Lyx Lyy φ gx gy P D gxTil X Y ξ hX; dsimp only
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, mul_one]; exact ENNReal.add_halves 1⟩
  obtain ⟨hS, hPL, hsum_φ, hsum_gx, hOracle, hgxTil_sm⟩ := coupledQuad_counterexample_setup 1 D
  have hYm : Measurable Y := measurable_of_countable Y
  have hY2 : MemLp Y 2 P := MemLp.of_bound hYm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦
    by dsimp only [Y]; rw [norm_consensusLift]; cases ω <;> norm_num)
  have hξ_law : Measure.map ξ P = D := by
    dsimp only [ξ]; rw [Measure.map_const, hP.measure_univ, one_smul]
  have hgapY : ∫ ω, (primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
      sumSaddle φ (netAvg (X ω)) (netAvg (Y ω))) ∂P ≤ (1 / 2 : ℝ) + 0 / (2 * 1 * (1 : ℝ)) := by
    have hpt : ∀ ω : Bool, primalEnvelope (sumSaddle φ) (netAvg (X ω)) -
        sumSaddle φ (netAvg (X ω)) (netAvg (Y ω)) = 1 / 2 := fun ω ↦ by
      dsimp only [X, Y]; rw [netAvg_consensusLift, netAvg_consensusLift, hsum_φ,
        primalEnvelope_coupledQuadSaddle, coupledQuadSaddle_apply]; cases ω <;> norm_num
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]; norm_num
  have hhX_val : ∀ ω : Bool, hX ω = if ω then (10 : ℝ) else -10 := fun ω ↦ by
    dsimp only [hX, gxTil, X, Y]
    rw [netAvg_stackedGradX_consensusLift, hsum_gx, coupledQuadGradX_apply]; cases ω <;> norm_num
  have hhX_int_zero : ∫ ω, hX ω ∂P = 0 := by
    simp_rw [hhX_val]; dsimp only [P]; rw [integral_uniform_bool]; norm_num
  have hmX_bot : MeasurableSpace.comap (fun ω : Bool ↦ netAvg (X ω)) inferInstance = ⊥ := by
    rw [show (fun ω : Bool ↦ netAvg (X ω)) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [X],
      MeasurableSpace.comap_const]
  have hce_zero : P[hX | MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance] =ᵐ[P] 0 := by
    rw [hmX_bot, condExp_bot' hX]; simp_rw [hhX_int_zero]
    exact Eventually.of_forall fun _ ↦ by simp
  have hnoise_val : ∫ ω, ‖(P[hX | MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance]) ω -
      hX ω‖ ^ 2 ∂P = 100 := by
    have hcongr : ∫ ω, ‖(P[hX | MeasurableSpace.comap (fun ω ↦ netAvg (X ω)) inferInstance]) ω -
        hX ω‖ ^ 2 ∂P = ∫ ω, ‖(0 : ℝ) - hX ω‖ ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [hce_zero] with ω hω; rw [hω]; rfl)
    rw [hcongr]; simp_rw [zero_sub, norm_neg, hhX_val]; dsimp only [P]
    rw [integral_uniform_bool]; norm_num
  have hpaper_val : paperStochSaddleNoiseBound 1 Lxx Lxy 0 0 0 0 = 0 := by
    rw [paperStochSaddleNoiseBound_apply]; norm_num
  refine ⟨hP, hS, hPL, hOracle, hgxTil_sm, measurable_const, hYm, memLp_const _, hY2,
    measurable_const, hξ_law, indepFun_const_right _ _, by simp [X], by simp [Y], hgapY, hce_zero,
    hnoise_val, hpaper_val, by linarith⟩

end Erratum3Counterexamples

end Papers.arxiv_2210_03810
