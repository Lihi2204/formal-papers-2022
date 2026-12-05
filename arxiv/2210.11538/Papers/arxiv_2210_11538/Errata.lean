module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.InitProb
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Moments.Cantelli
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples and Source Discrepancy Witnesses for `arXiv:2210.11538v1` (Part I)

Constructs explicit, compiling Lean 4 counterexamples on genuine `IsRegularSampleLoss`,
`IsBoundedClosedConvex`, `IsClusteringStructure`, `stdGaussianVec`, and `Measure.pi` models
for the linear-regression KL and `ONE_SHOT` discrepancies in `arXiv:2210.11538`
(with remaining counterexamples in `ErrataConvergence.lean`, `ErrataMultiStep.lean`, and
`ErrataConvergenceThm.lean`):

1. **Proposition 1 (`prop:lin_reg`, `theoretical_results.tex:4–6`, `proof.tex:85–98`)**:
   `erratum_lin_reg_counterexample` refutes the extraneous factor of `d` in
   `(d / (2 σ^2)) ‖w₁ - w₂‖^2` at `d = 2, σ = 1`.
2. **Lemma `lem:conv_node` (`proof.tex:143–149, 182–188`) and Lemma `thm:init`
   (`theoretical_results.tex:49–55`)**:
   - `erratum_thm_init_and_lem_conv_node_counterexample` shows for every `b₁, b₂ > 0` that both
     the `d * exp(-n b₂ Δ / (L̂ √d))` local tail bound and the `m d exp(-n b₂ Δ / (L̂ √d))`
     `ONE_SHOT` misclustering bound fail under the reversed side condition
     `n^{2/3} Δ^{4/3} / (D^{2/3} L̂^{2/3}) ≤ b₁ d`, via fourth-moment Paley–Zygmund
     anti-concentration of Rademacher sample means.
   - `erratum_eta_zero_localTrainGD_counterexample` shows that `0 < η` cannot be omitted from
     `η ≤ 1 / L` when `T ≥ 1`.

## Main declarations

* `Papers.arxiv_2210_11538.erratum_lin_reg_counterexample`,
  `Papers.arxiv_2210_11538.erratum_thm_init_and_lem_conv_node_counterexample`,
  `Papers.arxiv_2210_11538.erratum_eta_zero_localTrainGD_counterexample`.

## Source correspondence

* `theoretical_results.tex`: Proposition `\label{prop:lin_reg}`
  and Lemma `\label{thm:init}`.
* `proof.tex`: Appendix B and Appendix C.

## Formalization Notes

See `Papers/arxiv_2210_11538/README.md` and `Papers/arxiv_2210_11538/ErrataConvergence.lean`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Shared 1D Clamped Linear-Quadratic Loss and Exact GD Helpers -/

section OneDimHelpers

/-- Magnitude of the sole coordinate of a 1D Euclidean vector equals its Euclidean norm. -/
lemma abs_coord_one_eq_norm (w : EuclideanSpace ℝ (Fin 1)) :
    |coord w 0| = ‖w‖ := by
  have hsq : |coord w 0| ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_one, sq_abs]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- Euclidean norm of a 1D vector built from `ofCoord ![a]`. -/
lemma norm_ofCoord_one (a : ℝ) : ‖ofCoord ![a]‖ = |a| := by
  rw [← abs_coord_one_eq_norm, coord_ofCoord]
  rfl

/-- Clamping `z : ℝ` onto the closed interval `[-1, 1]`. -/
def clamp1 (z : ℝ) : ℝ := max (-1 : ℝ) (min 1 z)

/-- Definitional unfolding of `clamp1`. -/
lemma clamp1_def (z : ℝ) : clamp1 z = max (-1 : ℝ) (min 1 z) := rfl

/-- Clamped values satisfy `|clamp1 z| ≤ 1`. -/
lemma abs_clamp1_le_one (z : ℝ) : |clamp1 z| ≤ 1 := by
  rw [clamp1_def, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- `clamp1` acts as the identity on `[-1, 1]`. -/
lemma clamp1_eq_self {z : ℝ} (hz : |z| ≤ 1) : clamp1 z = z := by
  rcases abs_le.mp hz with ⟨hz1, hz2⟩
  rw [clamp1_def, min_eq_right hz2, max_eq_right hz1]

/-- Continuity of `clamp1`. -/
lemma continuous_clamp1 : Continuous clamp1 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Measurability of `clamp1`. -/
lemma measurable_clamp1 : Measurable clamp1 :=
  continuous_clamp1.measurable

/-- 1D clamped linear-quadratic sample loss `(μ / 2) * ‖w‖^2 - clamp1 z * coord w 0`. -/
def lqLoss (μ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  (μ / 2) * ‖w‖ ^ 2 - clamp1 z * coord w 0

/-- Definitional unfolding of `lqLoss`. -/
lemma lqLoss_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    lqLoss μ w z = (μ / 2) * ‖w‖ ^ 2 - clamp1 z * coord w 0 := rfl

/-- Gradient `μ • w - ofCoord ![clamp1 z]` of `lqLoss μ · z`. -/
def lqGrad (μ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  μ • w - ofCoord ![clamp1 z]

/-- Definitional unfolding of `lqGrad`. -/
lemma lqGrad_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    lqGrad μ w z = μ • w - ofCoord ![clamp1 z] := rfl

/-- Fréchet differentiability of `lqLoss μ · z` with gradient `lqGrad μ · z`. -/
lemma lqLoss_hasFDerivAt (μ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    HasFDerivAt (fun u ↦ lqLoss μ u z) (innerSL ℝ (lqGrad μ w z)) w := by
  have hq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (μ / 2) * ‖u‖ ^ 2)
      ((μ / 2) • (2 • innerSL ℝ w)) w := by
    convert ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_smul (μ / 2) using 1
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (clamp1 z) • innerSL ℝ (ofCoord ![1])
  have hl : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ clamp1 z * coord u 0) L0 w := by
    have hEq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ clamp1 z * coord u 0) = L0 := by
      ext u
      simp [L0, innerSL_apply_apply, inner_eq_sum_coord]
    rw [hEq]
    exact L0.hasFDerivAt
  refine (hq.sub hl).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, L0,
    innerSL_apply_apply, inner_eq_sum_coord, Fin.sum_univ_one, coord_sub, coord_smul,
    coord_ofCoord, Matrix.cons_val_zero, nsmul_eq_mul, smul_eq_mul, lqGrad]
  ring

/-- `lqLoss μ` / `lqGrad μ` satisfies `IsRegularSampleLoss` on `closedBall 0 D₀` whenever
`0 ≤ D₀`, `0 < μ ≤ L`, and `μ * D₀ + 1 ≤ L₀`. -/
lemma isRegularSampleLoss_lqLoss {D₀ μ L L₀ : ℝ} (hD₀ : 0 ≤ D₀) (hμ : 0 < μ)
    (hμL : μ ≤ L) (hL₀ : μ * D₀ + 1 ≤ L₀) :
    IsRegularSampleLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D₀)
      μ L (fun _ ↦ L₀) (lqLoss μ) (lqGrad μ) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  refine ⟨hμ, hL, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine strongConvexOn_iff_convex.mpr ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [lqLoss, coord_add, coord_smul, smul_eq_mul]
    linarith
  · refine ⟨hL.le, fun w ↦ lqLoss_hasFDerivAt μ w z, fun x y ↦ ?_⟩
    have hsub : lqGrad μ x z - lqGrad μ y z = μ • (x - y) := by
      dsimp only [lqGrad]
      rw [smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_right hμL (norm_nonneg _)
  · refine ⟨fun _ ↦ by linarith [mul_nonneg hμ.le hD₀], fun w ↦ lqLoss_hasFDerivAt μ w z, ?_⟩
    intro w hw k
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    dsimp only [lqGrad]
    rw [coord_sub, coord_smul, coord_ofCoord, Matrix.cons_val_zero]
    have hc : |coord w 0| ≤ D₀ := (abs_coord_one_eq_norm w).le.trans hw
    calc
      |μ * coord w 0 - clamp1 z| ≤ |μ * coord w 0| + |clamp1 z| := abs_sub _ _
      _ = μ * |coord w 0| + |clamp1 z| := by rw [abs_mul, abs_of_pos hμ]
      _ ≤ μ * D₀ + 1 := add_le_add (mul_le_mul_of_nonneg_left hc hμ.le) (abs_clamp1_le_one z)
      _ ≤ L₀ := hL₀

/-- `Metric.closedBall 0 D₀` satisfies `IsBoundedClosedConvex` with diameter `2 * D₀`. -/
lemma isBoundedClosedConvex_closedBall {d : ℕ} {D₀ : ℝ} (hD₀ : 0 ≤ D₀) :
    IsBoundedClosedConvex (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D₀) (2 * D₀) := by
  rw [isBoundedClosedConvex_iff]
  refine ⟨⟨0, by simp [hD₀]⟩, Metric.isClosed_closedBall, convex_closedBall 0 D₀, by linarith,
    fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  exact (norm_sub_le x y).trans (by linarith)

/-- `AEStronglyMeasurable` for `lqLoss μ w` against any client measure `𝒟 i`. -/
lemma aestronglyMeasurable_lqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    (μ : ℝ) (i : Fin m) (w : EuclideanSpace ℝ (Fin 1)) :
    AEStronglyMeasurable (lqLoss μ w) (𝒟 i) :=
  (continuous_const.sub (continuous_clamp1.mul continuous_const)).aestronglyMeasurable

/-- Integrability of `clamp1` against any probability measure on `ℝ`. -/
lemma integrable_clamp1 (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable clamp1 ν :=
  (integrable_const (1 : ℝ)).mono' measurable_clamp1.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using abs_clamp1_le_one z)

/-- Integrability of `lqLoss μ w` against any client probability measure `𝒟 i`. -/
lemma integrable_lqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (μ : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    Integrable (lqLoss μ w) (𝒟 i) :=
  ((integrable_const ((μ / 2) * ‖w‖ ^ 2)).sub
    ((integrable_clamp1 (𝒟 i)).mul_const (coord w 0))).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Closed-form population loss `popLoss (lqLoss μ) 𝒟 i w`. -/
lemma popLoss_lqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (μ : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    popLoss (lqLoss μ) 𝒟 i w = (μ / 2) * ‖w‖ ^ 2 - (∫ z, clamp1 z ∂(𝒟 i)) * coord w 0 := by
  rw [popLoss_def]
  simp only [lqLoss]
  rw [integral_sub (integrable_const _) ((integrable_clamp1 (𝒟 i)).mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const]

/-- Closed-form population gradient `popGrad (lqGrad μ) 𝒟 i w`. -/
lemma popGrad_lqGrad {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (μ : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    popGrad (lqGrad μ) 𝒟 i w = μ • w - ofCoord ![∫ z, clamp1 z ∂(𝒟 i)] := by
  rw [popGrad_def]
  have hfun : (fun z : ℝ ↦ lqGrad μ w z) =
      fun z ↦ μ • w - clamp1 z • ofCoord ![(1 : ℝ)] := by
    ext z k
    dsimp only [lqGrad]
    simp [Fin.eq_zero k]
  rw [hfun, integral_sub (integrable_const _)
    ((integrable_clamp1 (𝒟 i)).smul_const (ofCoord ![(1 : ℝ)])),
    integral_const, probReal_univ, one_smul, integral_smul_const]
  ext k
  fin_cases k
  simp

/-- Closed-form interior argmin for a 1D quadratic `(μ / 2) * ‖w‖^2 - c * coord w 0` on
`closedBall 0 D₀` when `|c / μ| ≤ D₀`. -/
lemma argminOn_quad_interior {μ c D₀ : ℝ} (hμ : 0 < μ) (hc : |c / μ| ≤ D₀) :
    argminOn (fun w : EuclideanSpace ℝ (Fin 1) ↦ (μ / 2) * ‖w‖ ^ 2 - c * coord w 0)
      (Metric.closedBall 0 D₀) = ofCoord ![c / μ] := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (μ / 2) * ‖w‖ ^ 2 - c * coord w 0
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D₀
  let u : EuclideanSpace ℝ (Fin 1) := ofCoord ![c / μ]
  have hu : u ∈ 𝒲 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
    exact hc
  have hF_diff : ∀ w : EuclideanSpace ℝ (Fin 1),
      F w - F u = (μ / 2) * (coord w 0 - c / μ) ^ 2 := by
    intro w
    dsimp only [F, u]
    rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_one, norm_sq_eq_sum_coord_sq, Fin.sum_univ_one,
      coord_ofCoord, Matrix.cons_val_zero]
    field_simp [hμ.ne']
    ring
  have hex : ∃ w ∈ 𝒲, IsMinOn F 𝒲 w := ⟨u, hu, fun w _ ↦ by
    change F u ≤ F w
    have hdiff := hF_diff w
    have hnn : 0 ≤ (μ / 2) * (coord w 0 - c / μ) ^ 2 := by positivity
    linarith⟩
  have hspec := argminOn_spec hex
  have hle : F (argminOn F 𝒲) ≤ F u := hspec.2 hu
  have hdiff := hF_diff (argminOn F 𝒲)
  have hsq_zero : (coord (argminOn F 𝒲) 0 - c / μ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (coord (argminOn F 𝒲) 0 - c / μ)]
  have hcoord : coord (argminOn F 𝒲) 0 = c / μ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  ext k
  fin_cases k
  simpa [u] using hcoord

/-- Closed-form boundary argmin for a 1D quadratic `(μ / 2) * ‖w‖^2 - c * coord w 0` on
`closedBall 0 D₀` when `μ * D₀ < c`. -/
lemma argminOn_quad_upper_boundary {μ c D₀ : ℝ} (hμ : 0 < μ) (hD₀ : 0 ≤ D₀)
    (hc : μ * D₀ < c) :
    argminOn (fun w : EuclideanSpace ℝ (Fin 1) ↦ (μ / 2) * ‖w‖ ^ 2 - c * coord w 0)
      (Metric.closedBall 0 D₀) = ofCoord ![D₀] := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (μ / 2) * ‖w‖ ^ 2 - c * coord w 0
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D₀
  let u : EuclideanSpace ℝ (Fin 1) := ofCoord ![D₀]
  have hu : u ∈ 𝒲 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one, abs_of_nonneg hD₀]
  have hF_diff : ∀ w : EuclideanSpace ℝ (Fin 1),
      F w - F u = (D₀ - coord w 0) * (c - (μ / 2) * (coord w 0 + D₀)) := by
    intro w
    dsimp only [F, u]
    rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_one, norm_sq_eq_sum_coord_sq, Fin.sum_univ_one,
      coord_ofCoord, Matrix.cons_val_zero]
    ring
  have hslope : ∀ w ∈ 𝒲, 0 < c - (μ / 2) * (coord w 0 + D₀) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hcw : coord w 0 ≤ D₀ := (le_abs_self _).trans ((abs_coord_one_eq_norm w).le.trans hw)
    nlinarith
  have hex : ∃ w ∈ 𝒲, IsMinOn F 𝒲 w := ⟨u, hu, fun w hw ↦ by
    change F u ≤ F w
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hcw : coord w 0 ≤ D₀ := (le_abs_self _).trans ((abs_coord_one_eq_norm w).le.trans hw)
    have hpos := hslope w (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hw))
    have hmul : 0 ≤ (D₀ - coord w 0) * (c - (μ / 2) * (coord w 0 + D₀)) :=
      mul_nonneg (sub_nonneg.mpr hcw) hpos.le
    linarith [hF_diff w]⟩
  have hspec := argminOn_spec hex
  have hle : F (argminOn F 𝒲) ≤ F u := hspec.2 hu
  have hmem := hspec.1
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hcw : coord (argminOn F 𝒲) 0 ≤ D₀ :=
    (le_abs_self _).trans ((abs_coord_one_eq_norm _).le.trans hmem)
  have hpos := hslope _ hspec.1
  have hprod_le : (D₀ - coord (argminOn F 𝒲) 0) *
      (c - (μ / 2) * (coord (argminOn F 𝒲) 0 + D₀)) ≤ 0 := by
    linarith [hF_diff (argminOn F 𝒲)]
  have hd_le : D₀ - coord (argminOn F 𝒲) 0 ≤ 0 :=
    nonpos_of_mul_nonpos_left hprod_le hpos
  have hcoord : coord (argminOn F 𝒲) 0 = D₀ := by linarith
  ext k
  fin_cases k
  simpa [u] using hcoord

/-- Metric projection of `ofCoord ![a]` (`D₀ ≤ a`) onto `closedBall 0 D₀` equals `ofCoord ![D₀]`. -/
lemma metricProj_closedBall_one_of_ge {D₀ a : ℝ} (hD₀ : 0 ≤ D₀) (ha : D₀ ≤ a) :
    Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D₀)
      (ofCoord ![a]) = ofCoord ![D₀] := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D₀
  have hne : 𝒲.Nonempty := ⟨0, by simp [𝒲, hD₀]⟩
  refine ((Optimization.eq_metricProj_iff hne Metric.isClosed_closedBall
    (convex_closedBall 0 D₀)).mpr ⟨?_, fun y hy ↦ ?_⟩).symm
  · rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one, abs_of_nonneg hD₀]
  · rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy0 : coord y 0 ≤ D₀ := (le_abs_self _).trans ((abs_coord_one_eq_norm y).le.trans hy)
    rw [inner_eq_sum_coord, Fin.sum_univ_one]
    simp only [coord_sub, coord_ofCoord, Matrix.cons_val_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hy0)

/-- Exact closed form for `T` unit-step projected gradient descent iterates on `closedBall 0 D₀`
for `w ↦ μ • w - ofCoord ![c]` starting at `0` when `|c| ≤ μ * D₀`. -/
lemma iterate_projGDStep_linear_of_bound {D₀ μ c : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hc : |c| ≤ μ * D₀) (T : ℕ) :
    (projGDStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D₀) 1
      (fun w ↦ μ • w - ofCoord ![c]))^[T] 0 =
      ofCoord ![(c / μ) * (1 - (1 - μ) ^ T)] := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D₀
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦ μ • w - ofCoord ![c]
  induction T with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, sub_self, mul_zero]
    ext k
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, projGDStep_def]
    have hstep : ofCoord ![(c / μ) * (1 - (1 - μ) ^ T)] -
        (1 : ℝ) • g (ofCoord ![(c / μ) * (1 - (1 - μ) ^ T)]) =
        ofCoord ![(c / μ) * (1 - (1 - μ) ^ (T + 1))] := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp only [g, one_smul, coord_sub, coord_smul, coord_ofCoord, Matrix.cons_val_zero]
      have hμ_ne : μ ≠ 0 := hμ0.ne'
      rw [pow_succ]
      field_simp [hμ_ne]
      ring
    have hq_nonneg : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1
    have hpow_le : (1 - μ) ^ (T + 1) ≤ 1 := pow_le_one₀ hq_nonneg (by linarith)
    have hcoeff_nn : 0 ≤ 1 - (1 - μ) ^ (T + 1) := sub_nonneg.mpr hpow_le
    have hcoeff_le : 1 - (1 - μ) ^ (T + 1) ≤ 1 := by linarith [pow_nonneg hq_nonneg (T + 1)]
    have hD₀ : 0 ≤ D₀ := by
      have : 0 ≤ μ * D₀ := (abs_nonneg c).trans hc
      exact nonneg_of_mul_nonneg_right this hμ0
    have hmem : ofCoord ![(c / μ) * (1 - (1 - μ) ^ (T + 1))] ∈ 𝒲 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one, abs_mul,
        abs_of_nonneg hcoeff_nn, abs_div, abs_of_pos hμ0]
      calc
        (|c| / μ) * (1 - (1 - μ) ^ (T + 1)) ≤ (|c| / μ) * 1 :=
          mul_le_mul_of_nonneg_left hcoeff_le (div_nonneg (abs_nonneg c) hμ0.le)
        _ = |c| / μ := mul_one _
        _ ≤ (μ * D₀) / μ := div_le_div_of_nonneg_right hc hμ0.le
        _ = D₀ := by field_simp [hμ0.ne']
    rw [hstep, Optimization.metricProj_eq_self hmem]

/-- For `0 < μ ≤ 1/4` and `3 ≤ T`, `T` unit-step projected gradient steps on `closedBall 0 2`
for `w ↦ μ • w - ofCoord ![1]` starting at `0` reach and remain at `ofCoord ![2]`. -/
lemma iterate_projGDStep_unit_step_eq_two {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 4)
    {T : ℕ} (hT : 3 ≤ T) :
    (projGDStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) 1
      (fun w ↦ μ • w - ofCoord ![1]))^[T] 0 = ofCoord ![2] := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦ μ • w - ofCoord ![1]
  have hfix : projGDStep 𝒲 1 g (ofCoord ![2]) = ofCoord ![2] := by
    rw [projGDStep_def]
    have hpt : ofCoord ![2] - (1 : ℝ) • g (ofCoord ![2]) = ofCoord ![2 * (1 - μ) + 1] := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp only [g, one_smul, coord_sub, coord_smul, coord_ofCoord, Matrix.cons_val_zero]
      ring
    rw [hpt]
    exact metricProj_closedBall_one_of_ge (by norm_num) (by linarith)
  have h1 : projGDStep 𝒲 1 g 0 = ofCoord ![1] := by
    rw [projGDStep_def]
    have hpt : (0 : EuclideanSpace ℝ (Fin 1)) - (1 : ℝ) • g 0 = ofCoord ![1] := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp [g]
    rw [hpt]
    refine Optimization.metricProj_eq_self ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
    norm_num
  have h2 : projGDStep 𝒲 1 g (ofCoord ![1]) = ofCoord ![2 - μ] := by
    rw [projGDStep_def]
    have hpt : ofCoord ![1] - (1 : ℝ) • g (ofCoord ![1]) = ofCoord ![2 - μ] := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp only [g, one_smul, coord_sub, coord_smul, coord_ofCoord, Matrix.cons_val_zero]
      ring
    rw [hpt]
    refine Optimization.metricProj_eq_self ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one, abs_le]
    constructor <;> linarith
  have h3 : projGDStep 𝒲 1 g (ofCoord ![2 - μ]) = ofCoord ![2] := by
    rw [projGDStep_def]
    have hpt : ofCoord ![2 - μ] - (1 : ℝ) • g (ofCoord ![2 - μ]) =
        ofCoord ![(1 - μ) * (2 - μ) + 1] := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp only [g, one_smul, coord_sub, coord_smul, coord_ofCoord, Matrix.cons_val_zero]
      ring
    rw [hpt]
    exact metricProj_closedBall_one_of_ge (by norm_num) (by nlinarith)
  have h3_eq : (projGDStep 𝒲 1 g)^[3] 0 = ofCoord ![2] := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_one, h1, h2, h3]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [Function.iterate_add_apply, h3_eq]
  clear h1 h2 h3 h3_eq hT
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]

private lemma trimmedMean1D_eq_of_floor {J : ℕ} {β : ℝ} {q : ℕ}
    (hq : Nat.floor (β * (J : ℝ)) = q) (v : Fin J → ℝ) (h2q : 2 * q < J) :
    trimmedMean1D β v =
      (1 / ((J - 2 * q : ℕ) : ℝ)) *
        ∑ r : Fin (J - 2 * q), v (Tuple.sort v ⟨q + r.1, by omega⟩) := by
  rw [trimmedMean1D_def]
  dsimp only
  have h1 : (1 / ((J - 2 * Nat.floor (β * (J : ℝ)) : ℕ) : ℝ)) = (1 / ((J - 2 * q : ℕ) : ℝ)) := by
    rw [hq]
  rw [h1]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ ⟨r.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun r _ ↦ ?_)
  congr 2
  exact Fin.ext (by simp [hq])

/-- For `J = 2` and `β < 1/2`, `trimmedMean1D β v` equals `(v 0 + v 1) / 2`. -/
lemma trimmedMean1D_two {β : ℝ} (hβ1 : β < 1 / 2) (v : Fin 2 → ℝ) :
    trimmedMean1D β v = (v 0 + v 1) / 2 := by
  have hq0 : Nat.floor (β * ((2 : ℕ) : ℝ)) = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num; linarith)
  rw [trimmedMean1D_eq_of_floor hq0 v (by omega)]
  have hsum : ∑ r : Fin 2, v (Tuple.sort v r) = v 0 + v 1 := by
    rw [Equiv.sum_comp (Tuple.sort v) v, Fin.sum_univ_two]
  norm_num [hsum]
  ring

/-- For `J = 4` and `β = 1/4`, if three entries equal `a` and one equals `b ≥ a`, then
`trimmedMean1D (1/4) v = a`. -/
lemma trimmedMean1D_four_three_one_le {v : Fin 4 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : ∃ i₀ : Fin 4, v i₀ = b ∧ ∀ i : Fin 4, i ≠ i₀ → v i = a) :
    trimmedMean1D (1 / 4) v = a := by
  obtain ⟨i₀, hi₀_b, hi₀_a⟩ := h1
  have hq : Nat.floor ((1 / 4 : ℝ) * ((4 : ℕ) : ℝ)) = 1 := by norm_num
  rw [trimmedMean1D_eq_of_floor hq v (by omega)]
  let σ := Tuple.sort v
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have hval : ∀ r : Fin 4, v (σ r) = a ∨ v (σ r) = b := fun r ↦ by
    by_cases h : σ r = i₀
    · right; rw [h, hi₀_b]
    · left; exact hi₀_a (σ r) h
  have h2_eq : v (σ 2) = a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rcases hval 2 with h | h <;> exact h
    · by_contra hne
      rcases hval 2 with ha2 | hb2
      · exact hne ha2
      · have hle : b ≤ v (σ 3) := hb2 ▸ hmono (by decide : (2 : Fin 4) ≤ 3)
        have hb3 : v (σ 3) = b := by
          rcases hval 3 with ha3 | hb3
          · linarith
          · exact hb3
        have hσ2 : σ 2 = i₀ := by
          by_contra h
          linarith [hi₀_a (σ 2) h]
        have hσ3 : σ 3 = i₀ := by
          by_contra h
          linarith [hi₀_a (σ 3) h]
        exact absurd (σ.injective (hσ2.trans hσ3.symm)) (by decide)
  have h1_eq : v (σ 1) = a := by
    have hle1 : v (σ 1) ≤ a := h2_eq ▸ hmono (by decide : (1 : Fin 4) ≤ 2)
    rcases hval 1 with ha1 | hb1
    · exact ha1
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hb1
      · linarith
  have hsum : ∑ r : Fin (4 - 2 * 1), v (σ ⟨1 + r.1, by omega⟩) = a + a := by
    rw [Fin.sum_univ_two]
    change v (σ ⟨1 + 0, _⟩) + v (σ ⟨1 + 1, _⟩) = a + a
    rw [show (⟨1 + 0, by omega⟩ : Fin 4) = 1 from rfl,
      show (⟨1 + 1, by omega⟩ : Fin 4) = 2 from rfl, h1_eq, h2_eq]
  rw [hsum]
  norm_num
  ring

/-- For `J = 4` and `β = 1/4`, if three entries equal `a` and one equals `b ≤ a`, then
`trimmedMean1D (1/4) v = a`. -/
lemma trimmedMean1D_four_one_three_ge {v : Fin 4 → ℝ} {a b : ℝ} (hba : b ≤ a)
    (h1 : ∃ i₀ : Fin 4, v i₀ = b ∧ ∀ i : Fin 4, i ≠ i₀ → v i = a) :
    trimmedMean1D (1 / 4) v = a := by
  obtain ⟨i₀, hi₀_b, hi₀_a⟩ := h1
  have hq : Nat.floor ((1 / 4 : ℝ) * ((4 : ℕ) : ℝ)) = 1 := by norm_num
  rw [trimmedMean1D_eq_of_floor hq v (by omega)]
  let σ := Tuple.sort v
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have hval : ∀ r : Fin 4, v (σ r) = a ∨ v (σ r) = b := fun r ↦ by
    by_cases h : σ r = i₀
    · right; rw [h, hi₀_b]
    · left; exact hi₀_a (σ r) h
  have h1_eq : v (σ 1) = a := by
    rcases eq_or_lt_of_le hba with rfl | hlt
    · rcases hval 1 with h | h <;> exact h
    · by_contra hne
      rcases hval 1 with ha1 | hb1
      · exact hne ha1
      · have hle : v (σ 0) ≤ b := hb1 ▸ hmono (by decide : (0 : Fin 4) ≤ 1)
        have hb0 : v (σ 0) = b := by
          rcases hval 0 with ha0 | hb0
          · linarith
          · exact hb0
        have hσ0 : σ 0 = i₀ := by
          by_contra h
          linarith [hi₀_a (σ 0) h]
        have hσ1 : σ 1 = i₀ := by
          by_contra h
          linarith [hi₀_a (σ 1) h]
        exact absurd (σ.injective (hσ0.trans hσ1.symm)) (by decide)
  have h2_eq : v (σ 2) = a := by
    have hge2 : a ≤ v (σ 2) := h1_eq ▸ hmono (by decide : (1 : Fin 4) ≤ 2)
    rcases hval 2 with ha2 | hb2
    · exact ha2
    · rcases eq_or_lt_of_le hba with rfl | hlt
      · exact hb2
      · linarith
  have hsum : ∑ r : Fin (4 - 2 * 1), v (σ ⟨1 + r.1, by omega⟩) = a + a := by
    rw [Fin.sum_univ_two]
    change v (σ ⟨1 + 0, _⟩) + v (σ ⟨1 + 1, _⟩) = a + a
    rw [show (⟨1 + 0, by omega⟩ : Fin 4) = 1 from rfl,
      show (⟨1 + 1, by omega⟩ : Fin 4) = 2 from rfl, h1_eq, h2_eq]
  rw [hsum]
  norm_num
  ring

end OneDimHelpers

/-! ### 2. Finite Independent Rademacher Sums, Dirac Projections, and Paley–Zygmund -/

section ProbabilityHelpers

/-- Each coordinate of an i.i.d. Rademacher product vector equals `1` or `-1` almost surely. -/
lemma rademacher_pi_eval_ae {N : ℕ} (j : Fin N) :
    ∀ᵐ v : Fin N → ℝ ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure),
      v j = 1 ∨ v j = -1 := by
  have hmp := measurePreserving_eval
    (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) j
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp.map_eq

/-- Partial sums of an i.i.d. Rademacher vector satisfy `|∑ j ∈ s, v j| ≤ s.card` almost
surely. -/
lemma rademacher_pi_sum_ae_abs_le {N : ℕ} (s : Finset (Fin N)) :
    ∀ᵐ v : Fin N → ℝ ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure),
      |∑ j ∈ s, v j| ≤ (s.card : ℝ) := by
  have hae : ∀ᵐ v : Fin N → ℝ ∂(Measure.pi fun _ : Fin N ↦
      TauCeti.Probability.rademacherMeasure), ∀ j : Fin N, v j = 1 ∨ v j = -1 :=
    ae_all_iff.mpr rademacher_pi_eval_ae
  filter_upwards [hae] with v hv
  calc
    |∑ j ∈ s, v j| ≤ ∑ j ∈ s, |v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rcases hv j with h | h <;> rw [h] <;> norm_num
    _ = (s.card : ℝ) := by simp

/-- Exact first and second moments and Khintchine fourth-moment bound `≤ 3 * |s|^2` for finite
sums of i.i.d. Rademacher random variables. -/
lemma rademacher_pi_sum_moments {N : ℕ} (s : Finset (Fin N)) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure
    (∫ v, (∑ j ∈ s, v j) ∂P = 0) ∧
    (∫ v, (∑ j ∈ s, v j) ^ 2 ∂P = (s.card : ℝ)) ∧
    (∫ v, (∑ j ∈ s, v j) ^ 4 ∂P ≤ 3 * (s.card : ℝ) ^ 2) := by
  classical
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure
  have hindep : iIndepFun (fun (j : Fin N) (v : Fin N → ℝ) ↦ v j) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hj_pow : ∀ (j : Fin N) (k : ℕ),
      ∫ v, (v j) ^ k ∂P = if Even k then 1 else 0 := fun j k ↦ by
    have hmp := measurePreserving_eval
      (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) j
    have hmap := integral_map (μ := P) (φ := Function.eval j) (f := fun x : ℝ ↦ x ^ k)
      (measurable_pi_apply j).aemeasurable (measurable_id.pow_const k).aestronglyMeasurable
    rw [hmp.map_eq, TauCeti.Probability.integral_pow_rademacherMeasure] at hmap
    simpa [P] using hmap.symm
  have hmemLp : ∀ (t : Finset (Fin N)) (k : ℕ),
      Integrable (fun v ↦ (∑ j ∈ t, v j) ^ k) P := fun t k ↦ by
    have hmeas : AEStronglyMeasurable (fun v : Fin N → ℝ ↦ (∑ j ∈ t, v j) ^ k) P :=
      ((Finset.measurable_sum t fun j _ ↦ measurable_pi_apply j).pow_const k).aestronglyMeasurable
    refine (integrable_const ((t.card : ℝ) ^ k)).mono' hmeas ?_
    filter_upwards [rademacher_pi_sum_ae_abs_le t] with v hv
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hv k
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rcases ih with ⟨ih1, ih2, ih4⟩
    let T : (Fin N → ℝ) → ℝ := fun v ↦ ∑ j ∈ s, v j
    let U : (Fin N → ℝ) → ℝ := fun v ↦ v a
    have hTU : IndepFun T U P :=
      PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem hindep
        (fun j ↦ (measurable_pi_apply j).aemeasurable) ha
    have hT_meas : Measurable T := Finset.measurable_sum s fun j _ ↦ measurable_pi_apply j
    have hU_meas : Measurable U := measurable_pi_apply a
    have hT_int : ∀ k : ℕ, Integrable (fun v ↦ (T v) ^ k) P := fun k ↦ hmemLp s k
    have hU_int : ∀ k : ℕ, Integrable (fun v ↦ (U v) ^ k) P := fun k ↦ by
      simpa only [Finset.sum_singleton] using hmemLp {a} k
    have hcross : ∀ k m : ℕ,
        ∫ v, (T v) ^ k * (U v) ^ m ∂P = (∫ v, (T v) ^ k ∂P) * (∫ v, (U v) ^ m ∂P) :=
      fun k m ↦ (hTU.comp (measurable_id.pow_const k)
        (measurable_id.pow_const m)).integral_fun_mul_eq_mul_integral
        ((hT_int k).aestronglyMeasurable) ((hU_int m).aestronglyMeasurable)
    have hTU_prod_int : ∀ k m : ℕ, Integrable (fun v ↦ (T v) ^ k * (U v) ^ m) P := fun k m ↦ by
      have hmeas : AEStronglyMeasurable (fun v : Fin N → ℝ ↦ (T v) ^ k * (U v) ^ m) P :=
        ((hT_meas.pow_const k).mul (hU_meas.pow_const m)).aestronglyMeasurable
      refine (integrable_const ((s.card : ℝ) ^ k)).mono' hmeas ?_
      filter_upwards [rademacher_pi_sum_ae_abs_le s, rademacher_pi_eval_ae a] with v hTv hUv
      have hUa : |U v| = 1 := by rcases hUv with h | h <;> simp [U, h]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, hUa, one_pow, mul_one]
      exact pow_le_pow_left₀ (abs_nonneg _) hTv k
    have hsum_pt : ∀ v : Fin N → ℝ, (∑ j ∈ insert a s, v j) = T v + U v := fun v ↦ by
      rw [Finset.sum_insert ha, add_comm]
    have hT1 : ∫ v, T v ∂P = 0 := ih1
    have hT2 : ∫ v, (T v) ^ 2 ∂P = (s.card : ℝ) := ih2
    have hT4 : ∫ v, (T v) ^ 4 ∂P ≤ 3 * (s.card : ℝ) ^ 2 := ih4
    have hU1 : ∫ v, U v ∂P = 0 := by simpa [U] using hj_pow a 1
    have hU2 : ∫ v, (U v) ^ 2 ∂P = 1 := by simpa [U] using hj_pow a 2
    have hU3 : ∫ v, (U v) ^ 3 ∂P = 0 := by
      simpa [U, show ¬ Even 3 by decide] using hj_pow a 3
    have hU4 : ∫ v, (U v) ^ 4 ∂P = 1 := by
      simpa [U, show Even 4 by decide] using hj_pow a 4
    have h_m1 : ∫ v, (∑ j ∈ insert a s, v j) ∂P = 0 := by
      simp_rw [hsum_pt]
      rw [integral_add (by simpa using hT_int 1) (by simpa using hU_int 1)]
      linarith [hT1, hU1]
    have h_m2 : ∫ v, (∑ j ∈ insert a s, v j) ^ 2 ∂P = ((insert a s).card : ℝ) := by
      have hexp : ∀ v : Fin N → ℝ, (T v + U v) ^ 2 =
          (T v) ^ 2 + 2 * (T v * U v) + (U v) ^ 2 := fun v ↦ by ring
      have hc12 : Integrable (fun v ↦ (T v) ^ 2 + 2 * (T v * U v)) P :=
        (hT_int 2).add ((hTU_prod_int 1 1).const_mul 2 |>.congr
          (Eventually.of_forall fun v ↦ by simp))
      have hcr11 : ∫ v, T v * U v ∂P = 0 := by
        simpa [pow_one] using
          (hcross 1 1).trans (by simp_rw [pow_one]; rw [hT1, hU1, mul_zero])
      simp_rw [hsum_pt, hexp]
      rw [integral_add hc12 (hU_int 2),
        integral_add (hT_int 2) ((hTU_prod_int 1 1).const_mul 2 |>.congr
          (Eventually.of_forall fun v ↦ by simp)),
        integral_const_mul, hcr11, hT2, hU2, Finset.card_insert_of_notMem ha]
      push_cast
      ring
    have h_m4 : ∫ v, (∑ j ∈ insert a s, v j) ^ 4 ∂P ≤ 3 * ((insert a s).card : ℝ) ^ 2 := by
      have hexp : ∀ v : Fin N → ℝ, (T v + U v) ^ 4 =
          (T v) ^ 4 + (4 * (T v ^ 3 * U v) +
            (6 * (T v ^ 2 * U v ^ 2) + (4 * (T v * U v ^ 3) + U v ^ 4))) := fun v ↦ by ring
      have i31 : Integrable (fun v ↦ 4 * (T v ^ 3 * U v)) P :=
        ((hTU_prod_int 3 1).const_mul 4).congr (Eventually.of_forall fun v ↦ by simp)
      have i22 : Integrable (fun v ↦ 6 * (T v ^ 2 * U v ^ 2)) P :=
        (hTU_prod_int 2 2).const_mul 6
      have i13 : Integrable (fun v ↦ 4 * (T v * U v ^ 3)) P :=
        ((hTU_prod_int 1 3).const_mul 4).congr (Eventually.of_forall fun v ↦ by simp)
      have is3 : Integrable (fun v ↦ 4 * (T v * U v ^ 3) + U v ^ 4) P := i13.add (hU_int 4)
      have is2 : Integrable (fun v ↦ 6 * (T v ^ 2 * U v ^ 2) +
          (4 * (T v * U v ^ 3) + U v ^ 4)) P := i22.add is3
      have is1 : Integrable (fun v ↦ 4 * (T v ^ 3 * U v) +
          (6 * (T v ^ 2 * U v ^ 2) + (4 * (T v * U v ^ 3) + U v ^ 4))) P := i31.add is2
      simp_rw [hsum_pt, hexp]
      rw [integral_add (hT_int 4) is1, integral_add i31 is2, integral_add i22 is3,
        integral_add i13 (hU_int 4), integral_const_mul, integral_const_mul, integral_const_mul]
      have h31 : ∫ v, T v ^ 3 * U v ∂P = 0 := by
        simpa using (hcross 3 1).trans (by simp [hU1])
      have h22 : ∫ v, T v ^ 2 * U v ^ 2 ∂P = (s.card : ℝ) := by
        simpa [hT2, hU2] using hcross 2 2
      have h13 : ∫ v, T v * U v ^ 3 ∂P = 0 := by
        simpa using (hcross 1 3).trans (by simp [hU3])
      rw [h31, h22, h13, hU4, Finset.card_insert_of_notMem ha]
      push_cast
      nlinarith
    exact ⟨h_m1, h_m2, h_m4⟩

/-- Fourth-moment Paley–Zygmund anti-concentration lower bound for `N`-term i.i.d. Rademacher
sums (`N > 0`): `Pr[(N / 4) < (∑ j, v j)^2] ≥ 3 / 16`. -/
lemma rademacher_pi_sum_paley_zygmund {N : ℕ} (hN : 0 < N) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure
    (3 / 16 : ℝ) ≤ P.real {v : Fin N → ℝ | ((N : ℝ) / 4) < (∑ j : Fin N, v j) ^ 2} := by
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure
  let S : (Fin N → ℝ) → ℝ := fun v ↦ ∑ j : Fin N, v j
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hS4 : MemLp S 4 P :=
    MemLp.of_bound hS_meas.aestronglyMeasurable (N : ℝ)
      (by filter_upwards [rademacher_pi_sum_ae_abs_le (Finset.univ : Finset (Fin N))] with v hv
          simpa [Real.norm_eq_abs, Finset.card_fin] using hv)
  obtain ⟨_, h2, h4⟩ := rademacher_pi_sum_moments (Finset.univ : Finset (Fin N))
  simp only [Finset.card_fin] at h2 h4
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2_pos : 0 < ∫ v, (S v) ^ 2 ∂P := by rw [h2]; exact hN_pos
  have hpz := ProbabilityTheory.paley_zygmund_pow_four_gt_of_integral_sq_pos
    hS_meas hS4 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) h2_pos
  have hcube := ProbabilityTheory.pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four hS4
  have h4_pos : 0 < ∫ v, (S v) ^ 4 ∂P :=
    pos_of_mul_pos_right ((pow_pos h2_pos 3).trans_le hcube) (sq_nonneg _)
  rw [h2] at hpz
  have hle : (3 / 16 : ℝ) ≤ (1 - 1 / 4 : ℝ) ^ 2 * (N : ℝ) ^ 2 / ∫ v, (S v) ^ 4 ∂P := by
    have heq : (3 / 16 : ℝ) = (1 - 1 / 4 : ℝ) ^ 2 * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ 2) := by
      field_simp [hN_pos.ne']
      norm_num
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) h4_pos h4
  refine hle.trans (hpz.trans_eq ?_)
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, S]
  ring_nf

/-- On `clientMeasure 𝒟 n i` with `𝒟 i = Measure.dirac a`, every sample equals `a` almost
surely. -/
lemma clientMeasure_dirac_ae {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (n : Fin m → ℕ) (i : Fin m) {a : 𝒵} (h𝒟 : 𝒟 i = Measure.dirac a) :
    ∀ᵐ samp_i : Fin (n i) → 𝒵 ∂(clientMeasure 𝒟 n i), ∀ j : Fin (n i), samp_i j = a := by
  rw [ae_all_iff]
  intro j
  have hmp := measurePreserving_eval (fun _ : Fin (n i) ↦ 𝒟 i) j
  have hmap : (clientMeasure 𝒟 n i).map (fun samp_i : Fin (n i) → 𝒵 ↦ samp_i j) =
      Measure.dirac a := by
    rw [clientMeasure_def, hmp.map_eq, h𝒟]
  have hae : ∀ᵐ x : 𝒵 ∂Measure.dirac a, x = a := by
    rw [ae_iff, show {x : 𝒵 | ¬ x = a} = {a}ᶜ from rfl,
      Measure.dirac_apply' _ (measurableSet_singleton a).compl]
    simp
  rw [← hmap] at hae
  exact (ae_map_iff (measurable_pi_apply j).aemeasurable
    (measurableSet_singleton a)).1 hae

/-- On `globalMeasure 𝒟 n` with `𝒟 i = Measure.dirac a`, every sample `samp i j` equals `a`
almost surely. -/
lemma globalMeasure_dirac_ae {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (n : Fin m → ℕ) (i : Fin m) {a : 𝒵} (h𝒟 : 𝒟 i = Measure.dirac a) :
    ∀ᵐ samp : (i' : Fin m) → Fin (n i') → 𝒵 ∂(globalMeasure 𝒟 n),
      ∀ j : Fin (n i), samp i j = a := by
  have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
  have hmap : (globalMeasure 𝒟 n).map (Function.eval i) = clientMeasure 𝒟 n i := by
    rw [globalMeasure_def]
    exact hmp.map_eq
  have hae := clientMeasure_dirac_ae 𝒟 n i h𝒟
  have hset_eq : {u : Fin (n i) → 𝒵 | ∀ j : Fin (n i), u j = a} =
      ⋂ j : Fin (n i), (fun u : Fin (n i) → 𝒵 ↦ u j) ⁻¹' {a} := by
    ext u; simp
  have hmeas : MeasurableSet {u : Fin (n i) → 𝒵 | ∀ j : Fin (n i), u j = a} := by
    rw [hset_eq]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_singleton a)
  rw [← hmap] at hae
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hmeas).1 hae

/-- On `globalMeasure 𝒟 n` with `𝒟 i = TauCeti.Probability.rademacherMeasure`, every entry
`samp i j` takes values in `{1, -1}` almost surely. -/
lemma globalMeasure_eval_rademacher_ae {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (n : Fin m → ℕ) (i : Fin m)
    (h𝒟 : 𝒟 i = TauCeti.Probability.rademacherMeasure) :
    ∀ᵐ samp : (i' : Fin m) → Fin (n i') → ℝ ∂(globalMeasure 𝒟 n),
      ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1 := by
  rw [ae_all_iff]
  intro j
  have hmp_outer := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
  have hmp_inner := measurePreserving_eval (fun _ : Fin (n i) ↦ 𝒟 i) j
  have hae : ∀ᵐ x : ℝ ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 := by
    have hc : MeasurableSet {x : ℝ | ¬ (x = 1 ∨ x = -1)} :=
      ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))).compl
    rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply' _ hc,
      Measure.dirac_apply' _ hc]
    norm_num
  have hset : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
    (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))
  have hae_in : ∀ᵐ u : Fin (n i) → ℝ ∂(clientMeasure 𝒟 n i), u j = 1 ∨ u j = -1 := by
    rw [← h𝒟] at hae
    rw [← hmp_inner.map_eq] at hae
    rw [clientMeasure_def]
    exact (ae_map_iff (measurable_pi_apply j).aemeasurable hset).1 hae
  have hset_in : MeasurableSet {u : Fin (n i) → ℝ | u j = 1 ∨ u j = -1} :=
    ((measurable_pi_apply j : Measurable fun u : Fin (n i) → ℝ ↦ u j) hset)
  rw [← hmp_outer.map_eq] at hae_in
  rw [globalMeasure_def]
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hset_in).1 hae_in

private lemma real_exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx h1

end ProbabilityHelpers

/-! ### 3. Erratum 1: Linear Regression KL Normalization (`prop:lin_reg`) -/

section Erratum1

/-- Counterexample to Proposition 1 (`prop:lin_reg`, `theoretical_results.tex:4–6`,
`proof.tex:85–98`): for `d = 2`, `σ = 1`, `w₁ = ofCoord ![1, 0]`, `w₂ = 0`, the expected KL
divergence `𝔼_{x ∼ 𝒩(0, I_2)}[KL(p(y₁ | x) ‖ p(y₂ | x))]` equals `1 / 2`, whereas the paper's
formula `(d / (2 σ^2)) ‖w₁ - w₂‖^2` evaluates to `1`. -/
theorem erratum_lin_reg_counterexample :
    ∃ (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
      0 < σ ∧ w₁ ≠ w₂ ∧
      ∫ x, (InformationTheory.klDiv
        (ProbabilityTheory.gaussianReal ⟪w₁, x⟫_ℝ ⟨σ ^ 2, sq_nonneg σ⟩)
        (ProbabilityTheory.gaussianReal ⟪w₂, x⟫_ℝ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal
        ∂(stdGaussianVec 2) ≠
        ((2 : ℝ) / (2 * σ ^ 2)) * ‖w₁ - w₂‖ ^ 2 := by
  let w₁ : EuclideanSpace ℝ (Fin 2) := ofCoord ![1, 0]
  let w₂ : EuclideanSpace ℝ (Fin 2) := 0
  have hne : w₁ ≠ w₂ := by
    intro h
    have h0 := congrArg (fun w ↦ coord w 0) h
    simp [w₁, w₂] at h0
  have hnorm : ‖w₁ - w₂‖ ^ 2 = 1 := by
    rw [sub_zero, norm_sq_eq_sum_coord_sq, Fin.sum_univ_two]
    simp [w₁]
  refine ⟨w₁, w₂, 1, one_pos, hne, ?_⟩
  rw [integral_toReal_klDiv_gaussianReal_linear w₁ w₂ one_pos, hnorm]
  norm_num

end Erratum1

/-! ### 4. Erratum 2: `lem:conv_node` and `thm:init` (`theoretical_results.tex:49–55`) -/

section Erratum2

private lemma oneShot_bad_of_zero_shifted {N : ℕ} (hN : 4 ≤ N) (thresh : ℝ)
    (hthresh : thresh = 1 / (4 * Real.sqrt N))
    (wLocal : Fin 3 → EuclideanSpace ℝ (Fin 1))
    (h0 : 1 / (2 * Real.sqrt N) < ‖wLocal 0‖)
    (h1 : wLocal 1 = 0)
    (h2 : wLocal 2 = ofCoord ![1 / (2 * Real.sqrt N)]) :
    ¬ EquivOptClustering (oneShotCluster thresh 1 wLocal)
      (fun i : Fin 3 ↦ if i.1 < 2 then (0 : Fin 2) else 1) := by
  classical
  let CStar : Fin 3 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  let adj : Fin 3 → Fin 3 → Prop := thresholdAdj thresh wLocal
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hn01 : ¬ adj 0 1 := by
    intro ⟨_, hle⟩
    rw [h1, sub_zero] at hle
    have hhalf : thresh < 1 / (2 * Real.sqrt N) := by
      rw [hthresh]
      have hpos : 0 < 1 / (2 * Real.sqrt N) := by positivity
      linarith [show 1 / (4 * Real.sqrt N) = (1 / 2) * (1 / (2 * Real.sqrt N)) by ring]
    linarith
  have hn12 : ¬ adj 1 2 := by
    intro ⟨_, hle⟩
    rw [h1, h2, zero_sub, norm_neg, norm_ofCoord_one, abs_of_pos (by positivity)] at hle
    rw [hthresh] at hle
    have : 1 / (2 * Real.sqrt N) ≤ 1 / (4 * Real.sqrt N) := hle
    have hinv : (4 * Real.sqrt N : ℝ) ≤ 2 * Real.sqrt N :=
      (one_div_le_one_div (by positivity) (by positivity)).mp this
    linarith
  have hsymm : ∀ u v : Fin 3, adj u v ↔ adj v u := fun u v ↦ by
    dsimp only [adj]
    rw [thresholdAdj_iff, thresholdAdj_iff, ne_comm, norm_sub_rev]
  let Q : Fin 3 → Fin 3 := fun u ↦
    if adj 0 2 then (if u = 1 then 1 else 0) else u
  have hQ : ∀ u v : Fin 3, u ≠ v → (Q u = Q v ↔ adj u v) := by
    intro u v huv
    by_cases hadj02 : adj 0 2
    · fin_cases u <;> fin_cases v <;>
        simp_all [Q, (hsymm 0 1).not.mp hn01, (hsymm 1 2).not.mp hn12, (hsymm 0 2).mp hadj02]
    · fin_cases u <;> fin_cases v <;>
        simp_all [Q, (hsymm 0 1).not.mp hn01, (hsymm 1 2).not.mp hn12, (hsymm 0 2).not.mp hadj02]
  have hP := (@optCorrCluster_eq_of_zero_cost (Fin 3) (Fin 3) _ _ adj (Classical.decRel _)
    Q hQ).1
  have hP01 : @optCorrCluster (Fin 3) _ _ adj (Classical.decRel _) 0 ≠
      @optCorrCluster (Fin 3) _ _ adj (Classical.decRel _) 1 := by
    intro heq
    have hq := (hP 0 1).mp heq
    have hadj01 : adj 0 1 := (hQ 0 1 (by decide)).mp hq
    exact hn01 hadj01
  intro hequiv
  have hC01 : CStar 0 = CStar 1 := rfl
  have hopt := ((equivOptClustering_iff.mp hequiv).2 0 1).mpr hC01
  rw [oneShotCluster_def] at hopt
  dsimp only at hopt
  have hcard_ge : ∀ i : Fin 3, 1 ≤ (clusterNodes
      (@optCorrCluster (Fin 3) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _))
      (@optCorrCluster (Fin 3) _ _ (thresholdAdj thresh wLocal)
        (Classical.decRel _) i)).card := fun i ↦
    Finset.card_pos.mpr ⟨i, mem_clusterNodes_iff.mpr rfl⟩
  have heq0 := hcard_ge 0
  have heq1 := hcard_ge 1
  simp only [heq0, heq1, ↓reduceIte, Option.some.injEq] at hopt
  exact hP01 hopt

/-- Counterexample to Lemma `lem:conv_node` (`proof.tex:143–149`) and Lemma `thm:init`
(`theoretical_results.tex:49–55`): for every `b₁, b₂ > 0`, there exists a genuine 1D, 2-cluster,
3-client `IsRegularSampleLoss` system with `0 < η ≤ 1/L`, `ε₁ < thresh < ε₂`,
`t ≤ minClusterSize CStar`, and `0 < Δ` satisfying the paper's reversed side condition
`(n^{2/3} Δ^{4/3}) / (D^{2/3} L̂^{2/3}) ≤ b₁ d`, where BOTH the local tail probability
`Pr[‖w_{0,T} - w_0^*‖ ≥ (ε₂ - ε₁)/4]` and the `ONE_SHOT` misclustering probability
`Pr[¬ EquivOptClustering (oneShotCluster ...) CStar]` are at least `3 / 16` while the paper's
bounds `d exp(-n b₂ Δ / (L̂ √d))` and `m d exp(-n b₂ Δ / (L̂ √d))` are strictly less than
`3 / 16`. -/
theorem erratum_thm_init_and_lem_conv_node_counterexample
    (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t T : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)),
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      t ≤ minClusterSize CStar ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      0 < Δ ∧
      ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
        (D ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) ≤ b₁ * (d : ℝ) ∧
      (d : ℝ) * Real.exp (-(minSampleSize n : ℝ) * b₂ * Δ /
        (euclidLipNorm Lcoord * Real.sqrt d)) <
        (globalMeasure 𝒟 n).real {samp |
          (ε₂ - ε₁) / 4 ≤
            ‖localTrainGD 𝒲 gradF n samp η T w₀ 0 - nodeMinimizer f 𝒟 𝒲 0‖} ∧
      (m : ℝ) * (d : ℝ) * Real.exp (-(minSampleSize n : ℝ) * b₂ * Δ /
        (euclidLipNorm Lcoord * Real.sqrt d)) <
        (globalMeasure 𝒟 n).real {samp |
          ¬ EquivOptClustering
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar} := by
  obtain ⟨D₀_nat, hD₀_nat⟩ := exists_nat_gt ((1 : ℝ) / b₁ + 2)
  let D₀ : ℝ := (D₀_nat : ℝ)
  have hD₀_ge2 : 2 ≤ D₀ := by dsimp only [D₀]; linarith [show (0 : ℝ) < 1 / b₁ by positivity]
  have hD₀_inv : 1 / D₀ < b₁ := by
    have hD₀_gt : 1 / b₁ < D₀ := by dsimp only [D₀]; linarith
    rw [div_lt_iff₀ (by linarith), mul_comm, ← div_lt_iff₀ hb₁]
    exact hD₀_gt
  let L₀ : ℝ := D₀ + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((256 : ℝ) * L₀ / b₂) ^ 2 + 4)
  let N : ℕ := max N₀ 4
  have hN_ge4 : 4 ≤ N := le_max_right _ _
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt : (256 * L₀ / b₂) ^ 2 < (N : ℝ) := by
    have h1 : (256 * L₀ / b₂) ^ 2 + 4 < N₀ := hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D₀
  let Lcoord : Fin 1 → ℝ := fun _ ↦ L₀
  let δ₂ : ℝ := 1 / (2 * Real.sqrt N)
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_le1 : δ₂ ≤ 1 := by
    dsimp only [δ₂]
    have hsq : (2 : ℝ) ≤ 2 * Real.sqrt N := by
      have h1 : (1 : ℝ) ≤ Real.sqrt N := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    rw [div_le_one (by positivity)]
    linarith
  let 𝒟 : Fin 3 → Measure ℝ := fun i ↦
    match i with
    | 0 => TauCeti.Probability.rademacherMeasure
    | 1 => Measure.dirac 0
    | 2 => Measure.dirac δ₂
  have h𝒟_prob : ∀ i : Fin 3, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    fin_cases i <;> dsimp only [𝒟] <;> infer_instance
  let n : Fin 3 → ℕ := fun _ ↦ N
  let CStar : Fin 3 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (lqLoss 1) (lqGrad 1) :=
    isRegularSampleLoss_lqLoss (by linarith) one_pos le_rfl (by dsimp only [L₀]; linarith)
  have h𝒲 := isBoundedClosedConvex_closedBall (d := 1) (D₀ := D₀) (by linarith)
  have hn_min : minSampleSize n = N := by
    rw [minSampleSize_def]
    rcases Finset.mem_image.mp (Finset.min'_mem _ (Finset.univ_nonempty.image n)) with
      ⟨_, _, hi⟩
    exact hi.symm
  have hLhat_eq : euclidLipNorm Lcoord = L₀ := by
    rw [euclidLipNorm_def, Fin.sum_univ_one]
    simp [Lcoord, Real.sqrt_sq (by linarith : 0 ≤ L₀)]
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by rw [hLhat_eq]; dsimp only [L₀]; linarith
  have hw_min0 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 0 = 0 := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 0 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 0 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 0) = 0 := by
        dsimp only [𝒟]
        rw [TauCeti.Probability.integral_rademacherMeasure, clamp1_eq_self (by norm_num),
          clamp1_eq_self (by norm_num)]
        norm_num
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by simp; linarith)]
    ext k; fin_cases k; simp
  have hw_min1 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 1 = 0 := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 1 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 1 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 1) = 0 := by
        dsimp only [𝒟]
        rw [integral_dirac, clamp1_eq_self (by norm_num)]
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by simp; linarith)]
    ext k; fin_cases k; simp
  have hw_min2 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 2 = ofCoord ![δ₂] := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 2 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - δ₂ * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 2 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 2) = δ₂ := by
        dsimp only [𝒟]
        rw [integral_dirac, clamp1_eq_self (by rw [abs_of_pos hδ₂_pos]; exact hδ₂_le1)]
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by
      rw [div_one, abs_of_pos hδ₂_pos]
      exact hδ₂_le1.trans (by linarith)), div_one]
  have hnode : ∀ i : Fin 3, nodeMinimizer (lqLoss 1) 𝒟 𝒲 i =
      match i with | 0 => 0 | 1 => 0 | 2 => ofCoord ![δ₂] := fun i ↦ by
    fin_cases i
    · exact hw_min0
    · exact hw_min1
    · exact hw_min2
  have hclust : IsClusteringStructure (nodeMinimizer (lqLoss 1) 𝒟 𝒲) CStar 0 δ₂ := by
    refine ⟨le_rfl, hδ₂_pos, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> simp_all [CStar]
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> dsimp only [CStar] at hij ⊢
      all_goals first
        | exact absurd rfl hij
        | (rw [zero_sub, norm_neg, norm_ofCoord_one, abs_of_pos hδ₂_pos])
        | (rw [sub_zero, norm_ofCoord_one, abs_of_pos hδ₂_pos])
  have hcmin : minClusterSize CStar = 1 := by
    rw [minClusterSize_def]
    decide
  let thresh : ℝ := 1 / (4 * Real.sqrt N)
  have hthresh0 : 0 < thresh := by positivity
  have hthresh_lt : thresh < δ₂ := by
    dsimp only [thresh, δ₂]
    linarith [show 1 / (4 * Real.sqrt N) < 1 / (2 * Real.sqrt N) by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [Real.sqrt_pos.mpr hN_real_pos]]
  have hΔ_eq : ((1 : ℝ) / 2) * (min (thresh - 0) (δ₂ - thresh) / 2 -
      (1 - 1 * 1) ^ (((1 : ℕ) : ℝ) / 2) * (2 * D₀)) = 1 / (16 * Real.sqrt N) := by
    have hmin : min (thresh - 0) (δ₂ - thresh) = 1 / (4 * Real.sqrt N) := by
      have heq : δ₂ - thresh = 1 / (4 * Real.sqrt N) := by dsimp only [δ₂, thresh]; ring
      rw [sub_zero, heq, min_self]
    rw [hmin, mul_one, sub_self, Real.zero_rpow (by norm_num), zero_mul, sub_zero]
    ring
  have hside : ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (1 / (16 * Real.sqrt N)) ^ ((4 : ℝ) / 3)) /
      ((2 * D₀) ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) ≤ b₁ * (1 : ℝ) := by
    rw [hn_min, hLhat_eq]
    have hnum_eq : (N : ℝ) ^ ((2 : ℝ) / 3) * (1 / (16 * Real.sqrt N)) ^ ((4 : ℝ) / 3) =
        (1 / 16 : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hN_real_pos.le,
        show (1 / 2 : ℝ) * (4 / 3 : ℝ) = 2 / 3 by norm_num, mul_inv]
      have hne : (N : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hN_real_pos _).ne'
      calc
        (N : ℝ) ^ ((2 : ℝ) / 3) * (((16 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ * ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) =
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) *
              ((16 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by ring
        _ = 1 * ((16 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by rw [mul_inv_cancel₀ hne]
        _ = (1 / 16 : ℝ) ^ ((4 : ℝ) / 3) := by rw [one_mul, one_div, Real.inv_rpow (by norm_num)]
    have hnum_le : ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / (16 * Real.sqrt N)) ^ ((4 : ℝ) / 3)) ≤ 1 := by
      rw [hnum_eq]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hden_ge : D₀ ≤ (2 * D₀) ^ ((2 : ℝ) / 3) * L₀ ^ ((2 : ℝ) / 3) := by
      have hD₀_ge1 : 1 ≤ D₀ := by linarith
      have hmul_ge : D₀ ^ ((3 : ℝ) / 2) ≤ (2 * D₀) * L₀ := by
        calc
          D₀ ^ ((3 : ℝ) / 2) ≤ D₀ ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD₀_ge1 (by norm_num)
          _ = D₀ ^ (2 : ℕ) := Real.rpow_natCast D₀ 2
          _ = D₀ * D₀ := by ring
          _ ≤ (2 * D₀) * L₀ := mul_le_mul (by linarith) (by dsimp only [L₀]; linarith)
            (by linarith) (by linarith)
      have hpow := Real.rpow_le_rpow (by positivity) hmul_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (by linarith), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one, Real.mul_rpow (by linarith) (by linarith)] at hpow
      exact hpow
    have hden_pos : 0 < (2 * D₀) ^ ((2 : ℝ) / 3) * L₀ ^ ((2 : ℝ) / 3) := by
      dsimp only [L₀]; positivity
    have hfrac : ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / (16 * Real.sqrt N)) ^ ((4 : ℝ) / 3)) /
        ((2 * D₀) ^ ((2 : ℝ) / 3) * L₀ ^ ((2 : ℝ) / 3)) ≤ 1 / D₀ := by
      calc
        ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / (16 * Real.sqrt N)) ^ ((4 : ℝ) / 3)) /
            ((2 * D₀) ^ ((2 : ℝ) / 3) * L₀ ^ ((2 : ℝ) / 3))
          ≤ 1 / ((2 * D₀) ^ ((2 : ℝ) / 3) * L₀ ^ ((2 : ℝ) / 3)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ 1 / D₀ := div_le_div_of_nonneg_left zero_le_one (by linarith) hden_ge
    exact (hfrac.trans hD₀_inv.le).trans_eq (by ring)
  have hexp_bound : 3 * (1 : ℝ) * Real.exp (-(N : ℝ) * b₂ * (1 / (16 * Real.sqrt N)) /
      (L₀ * Real.sqrt 1)) < 3 / 16 := by
    have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; linarith
    let x : ℝ := b₂ * Real.sqrt N / (16 * L₀)
    have harg_eq : -(N : ℝ) * b₂ * (1 / (16 * Real.sqrt N)) / (L₀ * Real.sqrt 1) = -x := by
      dsimp only [x]
      rw [Real.sqrt_one, mul_one]
      have heqN : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_real_pos.le).symm
      nth_rw 1 [heqN]
      field_simp [(Real.sqrt_pos.mpr hN_real_pos).ne', hL₀_pos.ne']
    have hx_gt : 16 < x := by
      dsimp only [x]
      rw [lt_div_iff₀ (by positivity)]
      have hsq : (256 * L₀ / b₂) ^ 2 < Real.sqrt N ^ 2 := by
        rwa [Real.sq_sqrt hN_real_pos.le]
      have hsqrt_gt : 256 * L₀ / b₂ < Real.sqrt N := by
        nlinarith [Real.sqrt_nonneg N, show 0 < 256 * L₀ / b₂ by positivity]
      rw [div_lt_iff₀ hb₂] at hsqrt_gt
      linarith
    have hexp_lt : Real.exp (-x) < 1 / 16 :=
      (real_exp_neg_le_inv (by linarith)).trans_lt (one_div_lt_one_div_of_lt (by norm_num) hx_gt)
    rw [harg_eq]
    linarith
  let BigSum : Set ((i : Fin 3) → Fin (n i) → ℝ) :=
    {samp | ((N : ℝ) / 4) < (∑ j : Fin (n 0), samp 0 j) ^ 2}
  let Good0 : Set ((i : Fin 3) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 0), samp 0 j = 1 ∨ samp 0 j = -1}
  let Good1 : Set ((i : Fin 3) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 1), samp 1 j = 0}
  let Good2 : Set ((i : Fin 3) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 2), samp 2 j = δ₂}
  let GoodAE : Set ((i : Fin 3) → Fin (n i) → ℝ) := Good0 ∩ (Good1 ∩ Good2)
  have hBigSum_prob : (3 / 16 : ℝ) ≤ (globalMeasure 𝒟 n).real BigSum := by
    let E₀ : Set (Fin N → ℝ) := {u | ((N : ℝ) / 4) < (∑ j : Fin N, u j) ^ 2}
    have hE₀_meas : MeasurableSet E₀ := by
      have hfun : Measurable (fun u : Fin N → ℝ ↦ (∑ j : Fin N, u j) ^ 2) :=
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).pow_const 2
      exact hfun measurableSet_Ioi
    have hmp := measurePreserving_eval (fun i' : Fin 3 ↦ clientMeasure 𝒟 n i') 0
    have heq_set : BigSum = Function.eval 0 ⁻¹' E₀ := rfl
    have heq_real : (globalMeasure 𝒟 n).real BigSum = (clientMeasure 𝒟 n 0).real E₀ := by
      rw [heq_set, globalMeasure_def, Measure.real, Measure.real,
        hmp.measure_preimage hE₀_meas.nullMeasurableSet]
    rw [heq_real, clientMeasure_def]
    exact rademacher_pi_sum_paley_zygmund hN_pos
  have hGoodAE_real : (globalMeasure 𝒟 n).real (BigSum ∩ GoodAE) ≥ 3 / 16 := by
    have hG0 : globalMeasure 𝒟 n Good0ᶜ = 0 :=
      ae_iff.mp (globalMeasure_eval_rademacher_ae 𝒟 n 0 rfl)
    have hG1 : globalMeasure 𝒟 n Good1ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 1 rfl)
    have hG2 : globalMeasure 𝒟 n Good2ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 2 rfl)
    have hGc : globalMeasure 𝒟 n GoodAEᶜ = 0 := by
      have hcompl_eq : GoodAEᶜ = Good0ᶜ ∪ (Good1ᶜ ∪ Good2ᶜ) := by
        simp only [GoodAE, Set.compl_inter]
      rw [hcompl_eq]
      exact measure_union_null hG0 (measure_union_null hG1 hG2)
    have hGc_real : (globalMeasure 𝒟 n).real GoodAEᶜ = 0 := by
      simp [Measure.real, hGc]
    have hsub : BigSum ⊆ (BigSum ∩ GoodAE) ∪ GoodAEᶜ := fun samp hs ↦ by
      by_cases hg : samp ∈ GoodAE
      · exact Or.inl ⟨hs, hg⟩
      · exact Or.inr hg
    have hmono := measureReal_mono hsub (measure_ne_top (globalMeasure 𝒟 n) _)
    have hunion := measureReal_union_le (μ := globalMeasure 𝒟 n) (BigSum ∩ GoodAE) GoodAEᶜ
    linarith [hBigSum_prob, hmono, hunion, hGc_real]
  have hgd_eval : ∀ samp : (i : Fin 3) → Fin (n i) → ℝ, ∀ i : Fin 3,
      localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 i =
        ofCoord ![(1 / (N : ℝ)) * ∑ j : Fin N, clamp1 (samp i j)] := by
    intro samp i
    let a : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, clamp1 (samp i j)
    have ha_abs : |a| ≤ 1 := by
      dsimp only [a]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hN_real_pos)]
      calc
        (1 / (N : ℝ)) * |∑ j : Fin N, clamp1 (samp i j)|
          ≤ (1 / (N : ℝ)) * ∑ j : Fin N, |clamp1 (samp i j)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ _j : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ abs_clamp1_le_one _) (by positivity)
        _ = 1 := by simp [hN_real_pos.ne']
    have ha_mem : ofCoord ![a] ∈ 𝒲 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
      exact ha_abs.trans (by linarith)
    have hstep : (0 : EuclideanSpace ℝ (Fin 1)) -
        (1 : ℝ) • empGrad (lqGrad 1) n samp i 0 = ofCoord ![a] := by
      dsimp only [n]
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      rw [empGrad_def, coord_sub, coord_zero, one_smul, coord_smul, coord_sum, coord_ofCoord]
      simp only [lqGrad_def, one_smul, zero_sub, coord_neg, coord_ofCoord,
        Matrix.cons_val_zero, Finset.sum_neg_distrib, mul_neg, neg_neg, a]
    rw [localTrainGD_def, Function.iterate_one, projGDStep_def, hstep]
    exact Optimization.metricProj_eq_self ha_mem
  have hbad_on : ∀ samp ∈ BigSum ∩ GoodAE,
      ((δ₂ - 0) / 4 ≤
        ‖localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 0 - nodeMinimizer (lqLoss 1) 𝒟 𝒲 0‖) ∧
      ¬ EquivOptClustering
        (oneShotCluster thresh 1 (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0)) CStar := by
    intro samp ⟨hbig, hg0, hg1, hg2⟩
    have h0_val : localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 0 =
        ofCoord ![(1 / (N : ℝ)) * ∑ j : Fin N, samp 0 j] := by
      have hsum_eq : ∑ j : Fin N, clamp1 (samp 0 j) = ∑ j : Fin N, samp 0 j := by
        refine Finset.sum_congr rfl fun j _ ↦ clamp1_eq_self ?_
        rcases hg0 j with hj | hj <;> rw [hj] <;> norm_num
      rw [hgd_eval samp 0, hsum_eq]
    have h0_norm : 1 / (2 * Real.sqrt N) <
        ‖localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 0‖ := by
      rw [h0_val, norm_ofCoord_one, abs_mul, abs_of_pos (one_div_pos.mpr hN_real_pos)]
      have hsq_sum : (Real.sqrt N / 2) ^ 2 < |∑ j : Fin N, samp 0 j| ^ 2 := by
        rw [sq_abs, div_pow, Real.sq_sqrt hN_real_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
        simpa [BigSum, n] using hbig
      have hsum_gt : Real.sqrt N / 2 < |∑ j : Fin N, samp 0 j| := by
        nlinarith [Real.sqrt_nonneg N, abs_nonneg (∑ j : Fin N, samp 0 j)]
      have hscaled := mul_lt_mul_of_pos_left hsum_gt (one_div_pos.mpr hN_real_pos)
      have hlhs : 1 / (2 * Real.sqrt N) = 1 / (N : ℝ) * (Real.sqrt N / 2) := by
        have heqN : (N : ℝ) = Real.sqrt N * Real.sqrt N :=
          (Real.mul_self_sqrt hN_real_pos.le).symm
        nth_rw 2 [heqN]
        field_simp [(Real.sqrt_pos.mpr hN_real_pos).ne']
      rw [← hlhs] at hscaled
      exact hscaled
    have h1_val : localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 1 = 0 := by
      rw [hgd_eval samp 1]
      have hsum0 : ∑ j : Fin N, clamp1 (samp 1 j) = 0 := by
        have hpt : ∀ j : Fin N, clamp1 (samp 1 j) = 0 := fun j ↦ by
          rw [hg1 j, clamp1_eq_self (by norm_num)]
        simp [hpt]
      rw [hsum0, mul_zero]
      ext k; fin_cases k; simp
    have h2_val : localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 2 = ofCoord ![δ₂] := by
      rw [hgd_eval samp 2]
      have havg : (1 / (N : ℝ)) * ∑ j : Fin N, clamp1 (samp 2 j) = δ₂ := by
        have hpt : ∀ j : Fin N, clamp1 (samp 2 j) = δ₂ := fun j ↦ by
          rw [hg2 j, clamp1_eq_self (by rw [abs_of_pos hδ₂_pos]; exact hδ₂_le1)]
        simp [hpt, hN_real_pos.ne']
      rw [havg]
    refine ⟨?_, oneShot_bad_of_zero_shifted hN_ge4 thresh rfl
      (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0) h0_norm h1_val h2_val⟩
    rw [hw_min0, sub_zero, sub_zero]
    have hq : δ₂ / 4 ≤ 1 / (2 * Real.sqrt N) := by
      dsimp only [δ₂]
      linarith
    exact hq.trans h0_norm.le
  refine ⟨1, 3, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 2 * D₀, 0, δ₂, thresh,
    1, Lcoord, lqLoss 1, lqGrad 1, 𝒟, h𝒟_prob, n, CStar, 1, 1, 0,
    hreg, h𝒲, ?_, hLhat_pos, hclust, hthresh0, hthresh_lt, ?_, zero_lt_one,
    (by norm_num : (1 : ℝ) ≤ 1 / 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn_min]; exact hN_pos
  · rw [hcmin]
  · rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; linarith
  · rw [hΔ_eq]; positivity
  · rw [hΔ_eq, Nat.cast_one]; exact hside
  · rw [hn_min, hLhat_eq, hΔ_eq]
    simp only [Nat.cast_one, Real.sqrt_one]
    rw [Real.sqrt_one] at hexp_bound
    have h1 : (1 : ℝ) * Real.exp (-(N : ℝ) * b₂ * (1 / (16 * Real.sqrt N)) /
        (L₀ * 1)) < 3 / 16 := by
      have hexp_pos : 0 < Real.exp (-(N : ℝ) * b₂ * (1 / (16 * Real.sqrt N)) / (L₀ * 1)) :=
        Real.exp_pos _
      linarith [hexp_bound, hexp_pos]
    have hmono : (globalMeasure 𝒟 n).real (BigSum ∩ GoodAE) ≤
        (globalMeasure 𝒟 n).real {samp | (δ₂ - 0) / 4 ≤
          ‖localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 0 - nodeMinimizer (lqLoss 1) 𝒟 𝒲 0‖} :=
      measureReal_mono (fun samp hs ↦ (hbad_on samp hs).1) (measure_ne_top _ _)
    linarith [h1, hGoodAE_real, hmono]
  · rw [hn_min, hLhat_eq, hΔ_eq]
    simp only [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one]
    rw [Real.sqrt_one] at hexp_bound
    have hmono : (globalMeasure 𝒟 n).real (BigSum ∩ GoodAE) ≤
        (globalMeasure 𝒟 n).real {samp | ¬ EquivOptClustering
          (oneShotCluster thresh 1 (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0)) CStar} :=
      measureReal_mono (fun samp hs ↦ (hbad_on samp hs).2) (measure_ne_top _ _)
    linarith [hexp_bound, hGoodAE_real, hmono]

/-- Counterexample showing `0 < η` cannot be omitted from `η ≤ 1 / L` in `lem:conv_node`,
`thm:init`, `thm:refine`, and `lem:cluster_conv` (`theoretical_results.tex:49–74`,
`proof.tex:143–188, 412–423`): at `η = 0`, `localTrainGD` and `trimmedMeanGD` remain frozen at
`w₀ = 0` for all `T` and all sample sizes `n`, leaving error `1 > (1 - μ / L)^(T / 2) * D = 0`
(for `T ≥ 1`) and collapsing both clusters in `oneShotCluster` with probability `1`. -/
theorem erratum_eta_zero_localTrainGD_counterexample :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (CStar : Fin m → Fin C) (t : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)),
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      t ≤ minClusterSize CStar ∧
      0 ≤ η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      ∀ (n : Fin m → ℕ), 0 < minSampleSize n → ∀ T : ℕ, 1 ≤ T →
        (1 - μ / L) ^ ((T : ℝ) / 2) * D = 0 ∧
        (globalMeasure 𝒟 n).real {samp |
          (1 - μ / L) ^ ((T : ℝ) / 2) * D <
            ‖localTrainGD 𝒲 gradF n samp η T w₀ 0 - nodeMinimizer f 𝒟 𝒲 0‖} = 1 ∧
        (globalMeasure 𝒟 n).real {samp |
          ¬ EquivOptClustering
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar} = 1 ∧
        (globalMeasure 𝒟 n).real {samp |
          (1 - μ / L) ^ ((T : ℝ) / 2) * D <
            ‖trimmedMeanGD 𝒲 gradF n samp 0 η T w₀ (clusterNodes CStar 0) -
              clusterMinimizer f 𝒟 𝒲 CStar 0‖} = 1 := by
  classical
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 2
  let 𝒟 : Fin 2 → Measure ℝ := fun i ↦ if i = 0 then Measure.dirac 1 else Measure.dirac (-1)
  have h𝒟_prob : ∀ i : Fin 2, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    fin_cases i <;> dsimp only [𝒟] <;> infer_instance
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (lqLoss 1) (lqGrad 1) :=
    isRegularSampleLoss_lqLoss zero_le_one one_pos le_rfl (by norm_num)
  have h𝒲 := isBoundedClosedConvex_closedBall (d := 1) (D₀ := 1) zero_le_one
  have hw0 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 0 = ofCoord ![1] := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 0 = fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 1 * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 0 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 0) = 1 := by
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]
  have hw1 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 1 = ofCoord ![-1] := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 1 = fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - (-1) * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 1 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 1) = -1 := by
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)]
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]
  have hc0 : clusterMinimizer (lqLoss 1) 𝒟 𝒲 id 0 = ofCoord ![1] := by
    rw [clusterMinimizer_def]
    have hnode_s : clusterNodes (id : Fin 2 → Fin 2) 0 = {0} := by decide
    have hF : clusterPopLoss (lqLoss 1) 𝒟 id 0 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 1 * coord w 0 := by
      ext w
      rw [clusterPopLoss_def, subsetPopLoss_def, hnode_s]
      rw [Finset.card_singleton, Nat.cast_one, div_one, Finset.sum_singleton, one_mul]
      rw [popLoss_lqLoss 𝒟 1 0 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 0) = 1 := by
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]
  have hnode : ∀ i : Fin 2, nodeMinimizer (lqLoss 1) 𝒟 𝒲 i =
      match i with | 0 => ofCoord ![1] | 1 => ofCoord ![-1] := fun i ↦ by
    fin_cases i
    · exact hw0
    · exact hw1
  have hclust : IsClusteringStructure (nodeMinimizer (lqLoss 1) 𝒟 𝒲) id 0 2 := by
    refine ⟨le_rfl, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have hsub : ofCoord ![(1 : ℝ)] - ofCoord ![(-1 : ℝ)] = ofCoord ![2] := by
          ext k; fin_cases k; simp; norm_num
        dsimp only
        rw [hsub, norm_ofCoord_one]
        norm_num
      · have hsub : ofCoord ![(1 : ℝ)] - ofCoord ![(-1 : ℝ)] = ofCoord ![2] := by
          ext k; fin_cases k; simp; norm_num
        dsimp only
        rw [norm_sub_rev, hsub, norm_ofCoord_one]
        norm_num
      · exact absurd rfl hij
  have hcmin : minClusterSize (id : Fin 2 → Fin 2) = 1 := by
    rw [minClusterSize_def]
    decide
  have hzero_proj : ∀ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ∀ T : ℕ, (projGDStep 𝒲 0 g)^[T] 0 = 0 := by
    intro g T
    induction T with
    | zero => rfl
    | succ T ih =>
      rw [Function.iterate_succ_apply', ih, projGDStep_def, zero_smul, sub_zero]
      exact Optimization.metricProj_eq_self (Metric.mem_closedBall_self zero_le_one)
  have hbad_os : ¬ EquivOptClustering
      (oneShotCluster (1 / 2) 1 (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))) id := by
    let adj : Fin 2 → Fin 2 → Prop :=
      thresholdAdj (1 / 2) (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
    let Q : Fin 2 → Fin 2 := fun _ ↦ 0
    have hQ : ∀ u v : Fin 2, u ≠ v → (Q u = Q v ↔ adj u v) := fun u v huv ↦ by
      simp [Q, adj, thresholdAdj_iff, huv]
    have hP := (@optCorrCluster_eq_of_zero_cost (Fin 2) (Fin 2) _ _ adj (Classical.decRel _)
      Q hQ).1
    intro hequiv
    have hopt := ((equivOptClustering_iff.mp hequiv).2 0 1).mp ?_
    · exact absurd hopt (by decide)
    · have h01 : @optCorrCluster (Fin 2) _ _ adj (Classical.decRel _) 0 =
          @optCorrCluster (Fin 2) _ _ adj (Classical.decRel _) 1 := (hP 0 1).mpr rfl
      have hcard_ge : ∀ i : Fin 2, 1 ≤ (clusterNodes
          (@optCorrCluster (Fin 2) _ _ adj (Classical.decRel _))
          (@optCorrCluster (Fin 2) _ _ adj (Classical.decRel _) i)).card := fun i ↦
        Finset.card_pos.mpr ⟨i, mem_clusterNodes_iff.mpr rfl⟩
      rw [oneShotCluster_def]
      dsimp only
      simp only [adj, h01, hcard_ge 1, ↓reduceIte]
  have h𝒲' : IsBoundedClosedConvex 𝒲 2 := by
    rw [show (2 : ℝ) = 2 * 1 by ring]
    exact h𝒲
  refine ⟨1, 2, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 2, 0, 2, 1 / 2, 0,
    Lcoord, lqLoss 1, lqGrad 1, 𝒟, h𝒟_prob, id, 1, 0,
    hreg, h𝒲', hclust, by norm_num, by norm_num, hcmin.le, le_rfl, by norm_num,
    Metric.mem_closedBall_self zero_le_one, fun n _ T hT ↦ ?_⟩
  have hT_ne : (T : ℝ) / 2 ≠ 0 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpow0 : (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * 2 = 0 := by
    rw [div_self one_ne_zero, sub_self, Real.zero_rpow hT_ne, zero_mul]
  have hdiff_norm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - ofCoord ![(1 : ℝ)]‖ = 1 := by
    rw [zero_sub, norm_neg, norm_ofCoord_one, abs_one]
  refine ⟨hpow0, ?_, ?_, ?_⟩
  · have hset : {samp : (i : Fin 2) → Fin (n i) → ℝ |
        (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * 2 <
          ‖localTrainGD 𝒲 (lqGrad 1) n samp 0 T 0 0 - nodeMinimizer (lqLoss 1) 𝒟 𝒲 0‖} =
        Set.univ := by
      ext samp
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [localTrainGD_def, hzero_proj, hw0, hpow0, hdiff_norm]
      norm_num
    rw [hset, probReal_univ]
  · have hset : {samp : (i : Fin 2) → Fin (n i) → ℝ |
        ¬ EquivOptClustering
          (oneShotCluster (1 / 2) 1 (localTrainGD 𝒲 (lqGrad 1) n samp 0 T 0)) id} =
        Set.univ := by
      ext samp
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hfn : localTrainGD 𝒲 (lqGrad 1) n samp 0 T 0 = fun _ ↦ 0 := by
        ext i k
        rw [localTrainGD_def, hzero_proj]
      rw [hfn]
      exact hbad_os
    rw [hset, probReal_univ]
  · have hset : {samp : (i : Fin 2) → Fin (n i) → ℝ |
        (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * 2 <
          ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp 0 0 T 0 (clusterNodes id 0) -
            clusterMinimizer (lqLoss 1) 𝒟 𝒲 id 0‖} = Set.univ := by
      ext samp
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [trimmedMeanGD_def, hzero_proj, hc0, hpow0, hdiff_norm]
      norm_num
    rw [hset, probReal_univ]

end Erratum2

end Papers.arxiv_2210_11538

end
