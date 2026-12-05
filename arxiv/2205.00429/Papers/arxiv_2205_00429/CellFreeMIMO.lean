module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Renato L. G. Cavalcante,
   Slawomir Stanczak, Martin Schubert, Ronald Boehnke, Wen Xu, "Closed-form max-min power
   control for some cellular and cell-free massive MIMO networks", arXiv:2205.00429 (v1),
   https://arxiv.org/abs/2205.00429. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2205_00429.UtilityBounds

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Cell-Free and Cellular Massive MIMO Power Control

Formalizes Section III of Miretti, Cavalcante, Stańczak, Schubert, Böhnke, and Xu
(`arXiv:2205.00429v1`, `powercontrol_vtc22.tex:310-438`):

1. **System model and complex channel statistics (Section III-A)**:
   - `Papers.arxiv_2205_00429.complexExpectation`, `Papers.arxiv_2205_00429.complexVariance`,
     `complexVariance_nonneg`, and `complexVariance_eq_sub` (`Var(Z) = E[‖Z‖²] - ‖E[Z]‖²`).
   - `Papers.arxiv_2205_00429.channelInner`, `channelGainMatrix` (`G`), `desiredSignalVec` (`d`),
     `desiredSignalDiag` (`D`), `sinrUL`, `sinrDL`, `rateUL`, and `rateDL`.
2. **Uplink power control with per-UE power constraint (Section III-B, Eq. (15))**:
   - `Papers.arxiv_2205_00429.ulInterferenceMatrix` (`C = G - D`), entrywise nonnegativity
     `ulInterferenceMatrix_nonneg`, objective/feasible-set reductions to Problem (P1),
     closed-form optimal UL solution `ul_maxMin_closedForm`, and weak-Pareto-boundary recovery
     `ul_boundary_point_of_maxMin_closedForm`.
   - Remark 4 (Eq. (16)): equivalence of max-min rate and max-min SINR for
     unit weights (`ul_rate_maxMin_iff_sinr_maxMin_of_unitWeights`), concrete 2-user separation
     witness (`exists_distinct_rate_and_sinr_maximizers_finTwo`), and uniqueness of the weighted
     SINR maximizer with strictly distinct rate-region boundary point
     (`ul_sinr_maximizer_unique_and_distinct_rate_finTwo`) for non-uniform weights.
3. **Downlink power control with sum and cellular per-AP constraints (Section III-C, Eq. (17))**:
   - `Papers.arxiv_2205_00429.dlInterferenceMatrix` (`C = Gᵀ - D`), `dlConstraintMatrix`,
     reduction to Problem (P1), closed-form DL solution `dl_maxMin_closedForm` with the
     single-matrix spectral radius simplification (no `max` operator), and weak-Pareto-boundary
     recovery `dl_boundary_point_of_maxMin_closedForm`.
   - Remark 6 (cellular network per-AP DL constraint): `cellularConstraintMatrix`,
     `feasibleSet_cellularConstraintMatrix`, and `cellular_dl_maxMin_closedForm`.
4. **MMSE combiner Gram matrix invertibility and joint intended-domain witness (Section III-D)**:
   - `Papers.arxiv_2205_00429.posDef_mmseGram` and `isUnit_mmseGram`: positive definiteness and
     invertibility of `H * Hᴴ + S + (σ / pMax) • I`.
   - `Papers.arxiv_2205_00429.exists_cellFree_fading_joint_witness_finTwo`: explicit 2-user,
     2-antenna Bernoulli-fading cell-free MIMO probability space satisfying full second-moment
     integrability, positive fading variance (`Var = 1`), positive cross-user interference
     (`G_{0,1} = G_{1,0} = 1`), and `ρ(M) = 2 / 9 > 0`, jointly witnessing the uplink, downlink,
     cellular downlink, MMSE Gram invertibility, and Corollary 1 utility-bound theorems.

## Main declarations

* `Papers.arxiv_2205_00429.complexExpectation`, `Papers.arxiv_2205_00429.complexVariance`,
  `Papers.arxiv_2205_00429.complexVariance_eq_sub`.
* `Papers.arxiv_2205_00429.channelGainMatrix`, `Papers.arxiv_2205_00429.desiredSignalVec`,
  `Papers.arxiv_2205_00429.sinrUL`, `Papers.arxiv_2205_00429.sinrDL`,
  `Papers.arxiv_2205_00429.rateUL`, `Papers.arxiv_2205_00429.rateDL`.
* `Papers.arxiv_2205_00429.ul_maxMin_closedForm`,
  `Papers.arxiv_2205_00429.ul_boundary_point_of_maxMin_closedForm`,
  `Papers.arxiv_2205_00429.ul_rate_maxMin_iff_sinr_maxMin_of_unitWeights`,
  `Papers.arxiv_2205_00429.exists_distinct_rate_and_sinr_maximizers_finTwo`,
  `Papers.arxiv_2205_00429.ul_sinr_maximizer_unique_and_distinct_rate_finTwo`.
* `Papers.arxiv_2205_00429.dl_maxMin_closedForm`,
  `Papers.arxiv_2205_00429.dl_boundary_point_of_maxMin_closedForm`,
  `Papers.arxiv_2205_00429.cellular_dl_maxMin_closedForm`.
* `Papers.arxiv_2205_00429.posDef_mmseGram`, `Papers.arxiv_2205_00429.isUnit_mmseGram`,
  `Papers.arxiv_2205_00429.exists_cellFree_fading_joint_witness_finTwo`.

## Source correspondence

Formalizes Section III of `arXiv:2205.00429v1` (`powercontrol_vtc22.tex:310-438`):

* Section III-A (`powercontrol_vtc22.tex:312-335`): `complexExpectation`, `complexVariance`,
  `channelInner`, `channelGainMatrix`, `desiredSignalVec`, `desiredSignalDiag`, `sinrUL`,
  `sinrDL`, `rateUL`, `rateDL`.
* Section III-B, Eq. (15), `\label{prob.UL}` (`powercontrol_vtc22.tex:336-345`):
  `ulInterferenceMatrix`, `ulInterferenceMatrix_nonneg`, `weighted_sinrUL_eq_userUtility`,
  `ul_maxMin_closedForm`, `ul_boundary_point_of_maxMin_closedForm`.
* Remark 4, Eq. (16), `\label{prob.rate.UL}` (`powercontrol_vtc22.tex:346-351`):
  `ul_rate_maxMin_iff_sinr_maxMin_of_unitWeights`,
  `exists_distinct_rate_and_sinr_maximizers_finTwo`,
  `ul_sinr_maximizer_unique_and_distinct_rate_finTwo`.
* Section III-C, Eq. (17), `\label{prob.DL}` (`powercontrol_vtc22.tex:353-362`):
  `dlInterferenceMatrix`, `dlConstraintMatrix`, `dl_maxMin_closedForm`,
  `dl_boundary_point_of_maxMin_closedForm`.
* Remark 6 (`powercontrol_vtc22.tex:366-368`): `cellularConstraintMatrix`,
  `feasibleSet_cellularConstraintMatrix`, `cellular_dl_maxMin_closedForm`.
* Section III-D (`powercontrol_vtc22.tex:413-433`): `posDef_mmseGram`, `isUnit_mmseGram`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00429

open MeasureTheory
open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Complex expectation, variance, and cell-free MIMO system model -/

section ComplexMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complex expectation `E[Z] := ∫ ω, Z ω ∂μ` of a complex-valued random variable. -/
noncomputable def complexExpectation (μ : Measure Ω) (Z : Ω → ℂ) : ℂ :=
  ∫ ω, Z ω ∂μ

/-- Definitional expansion of `complexExpectation`. -/
theorem complexExpectation_def (μ : Measure Ω) (Z : Ω → ℂ) :
    complexExpectation μ Z = ∫ ω, Z ω ∂μ := rfl

/-- Complex variance `Var(Z) := E[‖Z - E[Z]‖²]` of a complex-valued random variable. -/
noncomputable def complexVariance (μ : Measure Ω) (Z : Ω → ℂ) : ℝ :=
  ∫ ω, ‖Z ω - complexExpectation μ Z‖ ^ 2 ∂μ

/-- Definitional expansion of `complexVariance`. -/
theorem complexVariance_def (μ : Measure Ω) (Z : Ω → ℂ) :
    complexVariance μ Z = ∫ ω, ‖Z ω - complexExpectation μ Z‖ ^ 2 ∂μ := rfl

/-- Nonnegativity of `complexVariance`. -/
theorem complexVariance_nonneg (μ : Measure Ω) (Z : Ω → ℂ) : 0 ≤ complexVariance μ Z :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Variance-second-moment identity `Var(Z) = E[‖Z‖²] - ‖E[Z]‖²` on a probability space for any
square-integrable complex random variable `Z`. -/
theorem complexVariance_eq_sub {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℂ}
    (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ) :
    complexVariance μ Z = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖complexExpectation μ Z‖ ^ 2 := by
  set c : ℂ := complexExpectation μ Z
  have hexpand : (fun ω ↦ ‖Z ω - c‖ ^ 2) =
      fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ((starRingEnd ℂ c * Z ω).re) + ‖c‖ ^ 2 := by
    funext ω
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hterm_re : Integrable (fun ω ↦ (starRingEnd ℂ c * Z ω).re) μ :=
    Complex.reCLM.integrable_comp (hZ.const_mul (starRingEnd ℂ c))
  have hint_sub : Integrable (fun ω ↦ ‖Z ω‖ ^ 2 - 2 * (starRingEnd ℂ c * Z ω).re) μ :=
    hZ2.sub (hterm_re.const_mul 2)
  have hint_const : Integrable (fun _ : Ω ↦ ‖c‖ ^ 2) μ := integrable_const _
  have hre_int : ∫ ω, (starRingEnd ℂ c * Z ω).re ∂μ = ‖c‖ ^ 2 := by
    have hcomm := Complex.reCLM.integral_comp_comm (hZ.const_mul (starRingEnd ℂ c))
    change ∫ ω, (starRingEnd ℂ c * Z ω).re ∂μ = ‖c‖ ^ 2
    rw [show (fun ω ↦ (starRingEnd ℂ c * Z ω).re) = fun ω ↦ Complex.reCLM (starRingEnd ℂ c * Z ω)
        from rfl, hcomm, integral_const_mul]
    change (starRingEnd ℂ c * c).re = ‖c‖ ^ 2
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
  rw [complexVariance_def, hexpand, integral_add hint_sub hint_const,
    integral_sub hZ2 (hterm_re.const_mul 2), integral_const_mul, hre_int,
    integral_const, probReal_univ, one_smul]
  ring

end ComplexMoments

section ChannelInner

variable {Ω α : Type*} [Fintype α]

/-- Inner product `hᴴ v` between random fading channel vector `h` and combiner/precoder `v` in
`EuclideanSpace ℂ α`. -/
noncomputable def channelInner (h v : Ω → EuclideanSpace ℂ α) (ω : Ω) : ℂ :=
  inner ℂ (h ω) (v ω)

/-- Definitional expansion of `channelInner`. -/
theorem channelInner_def (h v : Ω → EuclideanSpace ℂ α) (ω : Ω) :
    channelInner h v ω = inner ℂ (h ω) (v ω) := rfl

/-- Coordinatewise Hermitian inner product formula `h(ω)ᴴ v(ω) = ∑ a, conj (h ω a) * v ω a`. -/
theorem channelInner_eq_sum (h v : Ω → EuclideanSpace ℂ α) (ω : Ω) :
    channelInner h v ω = ∑ a : α, starRingEnd ℂ (h ω a) * v ω a := by
  rw [channelInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [mul_comm]

end ChannelInner

section SystemModel

variable {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype α]

/-- Long-term channel gain matrix `G` with entry `G_{j,k} = E[|h_jᴴ v_k|²]`. -/
noncomputable def channelGainMatrix (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ ω, ‖channelInner (h j) (v k) ω‖ ^ 2 ∂μ

/-- Definitional expansion of `channelGainMatrix`. -/
theorem channelGainMatrix_def (μ : Measure Ω) (h v : ι → Ω → EuclideanSpace ℂ α) :
    channelGainMatrix μ h v =
      Matrix.of fun j k ↦ ∫ ω, ‖channelInner (h j) (v k) ω‖ ^ 2 ∂μ := rfl

@[simp, grind =]
theorem channelGainMatrix_apply (μ : Measure Ω) (h v : ι → Ω → EuclideanSpace ℂ α) (j k : ι) :
    channelGainMatrix μ h v j k = ∫ ω, ‖channelInner (h j) (v k) ω‖ ^ 2 ∂μ := rfl

/-- Desired-signal vector `d` with entry `d_k = |E[h_kᴴ v_k]|²`. -/
noncomputable def desiredSignalVec (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) : ι → ℝ :=
  fun k ↦ ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2

/-- Definitional expansion of `desiredSignalVec`. -/
theorem desiredSignalVec_def (μ : Measure Ω) (h v : ι → Ω → EuclideanSpace ℂ α) :
    desiredSignalVec μ h v =
      fun k ↦ ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2 := rfl

@[simp, grind =]
theorem desiredSignalVec_apply (μ : Measure Ω) (h v : ι → Ω → EuclideanSpace ℂ α) (k : ι) :
    desiredSignalVec μ h v k = ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2 := rfl

/-- Diagonal desired-signal matrix `D := diag(d)`. -/
noncomputable def desiredSignalDiag [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) : Matrix ι ι ℝ :=
  Matrix.diagonal (desiredSignalVec μ h v)

/-- Definitional expansion of `desiredSignalDiag`. -/
theorem desiredSignalDiag_def [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) :
    desiredSignalDiag μ h v = Matrix.diagonal (desiredSignalVec μ h v) := rfl

/-- Weighted desired-signal vector `b := diag(ω)⁻¹ d` (`b_k = ω_k⁻¹ d_k`). -/
noncomputable def weightedDesiredSignal (ω d : ι → ℝ) : ι → ℝ :=
  fun k ↦ (ω k)⁻¹ * d k

/-- Definitional expansion of `weightedDesiredSignal`. -/
theorem weightedDesiredSignal_def (ω d : ι → ℝ) :
    weightedDesiredSignal ω d = fun k ↦ (ω k)⁻¹ * d k := rfl

@[simp, grind =]
theorem weightedDesiredSignal_apply (ω d : ι → ℝ) (k : ι) :
    weightedDesiredSignal ω d k = (ω k)⁻¹ * d k := rfl

/-- Uplink effective SINR of UE `k` for power vector `p` and noise variance `σ`. -/
noncomputable def sinrUL [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) : ℝ :=
  (p k * ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2) /
    (p k * complexVariance μ (channelInner (h k) (v k)) +
      (∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖channelInner (h j) (v k) ω‖ ^ 2 ∂μ) + σ)

/-- Definitional expansion of `sinrUL`. -/
theorem sinrUL_def [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) :
    sinrUL μ h v σ p k =
      (p k * ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2) /
        (p k * complexVariance μ (channelInner (h k) (v k)) +
          (∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖channelInner (h j) (v k) ω‖ ^ 2 ∂μ) + σ) := rfl

/-- Downlink effective SINR of UE `k` for power vector `p` and noise variance `σ`. -/
noncomputable def sinrDL [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) : ℝ :=
  (p k * ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2) /
    (p k * complexVariance μ (channelInner (h k) (v k)) +
      (∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖channelInner (h k) (v j) ω‖ ^ 2 ∂μ) + σ)

/-- Definitional expansion of `sinrDL`. -/
theorem sinrDL_def [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) :
    sinrDL μ h v σ p k =
      (p k * ‖complexExpectation μ (channelInner (h k) (v k))‖ ^ 2) /
        (p k * complexVariance μ (channelInner (h k) (v k)) +
          (∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖channelInner (h k) (v j) ω‖ ^ 2 ∂μ) + σ) := rfl

/-- Uplink achievable ergodic rate lower bound `R_k^{UL}(p) := log₂(1 + SINR_k^{UL}(p))`. -/
noncomputable def rateUL [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) : ℝ :=
  Real.logb 2 (1 + sinrUL μ h v σ p k)

/-- Definitional expansion of `rateUL`. -/
theorem rateUL_def [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) :
    rateUL μ h v σ p k = Real.logb 2 (1 + sinrUL μ h v σ p k) := rfl

/-- Downlink achievable ergodic rate lower bound `R_k^{DL}(p) := log₂(1 + SINR_k^{DL}(p))`. -/
noncomputable def rateDL [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) : ℝ :=
  Real.logb 2 (1 + sinrDL μ h v σ p k)

/-- Definitional expansion of `rateDL`. -/
theorem rateDL_def [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) (σ : ℝ) (p : ι → ℝ) (k : ι) :
    rateDL μ h v σ p k = Real.logb 2 (1 + sinrDL μ h v σ p k) := rfl

end SystemModel

private theorem logb_two_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 x ≤ Real.logb 2 y ↔ x ≤ y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right hlog2, Real.log_le_log_iff hx hy]

private theorem logb_two_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 x < Real.logb 2 y ↔ x < y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, div_lt_div_iff_of_pos_right hlog2, Real.log_lt_log_iff hx hy]

private theorem pos_of_logb_two_one_add_pos {s : ℝ} (hs : 0 ≤ s)
    (h : 0 < Real.logb 2 (1 + s)) : 0 < s := by
  have h1 : Real.logb 2 1 < Real.logb 2 (1 + s) := by rwa [Real.logb_one]
  rw [logb_two_lt_iff zero_lt_one (by linarith)] at h1
  linarith

/-! ### 2. Uplink power control with per-UE power constraint (Section III-B) -/

section UplinkMatrix

variable {Ω ι α : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype α]

/-- Uplink interference matrix `C^{UL} := G - D`. -/
noncomputable def ulInterferenceMatrix (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) : Matrix ι ι ℝ :=
  channelGainMatrix μ h v - desiredSignalDiag μ h v

/-- Definitional expansion of `ulInterferenceMatrix`. -/
theorem ulInterferenceMatrix_def (μ : Measure Ω) (h v : ι → Ω → EuclideanSpace ℂ α) :
    ulInterferenceMatrix μ h v = channelGainMatrix μ h v - desiredSignalDiag μ h v := rfl

/-- Entrywise nonnegativity of `C^{UL} = G - D`: diagonal entries equal `Var(h_kᴴ v_k) ≥ 0` and
off-diagonal entries equal `E[|h_jᴴ v_k|²] ≥ 0`. -/
theorem ulInterferenceMatrix_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (j k : ι) : 0 ≤ ulInterferenceMatrix μ h v j k := by
  rw [ulInterferenceMatrix_def, Matrix.sub_apply, channelGainMatrix_apply, desiredSignalDiag_def]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq, desiredSignalVec_apply,
      ← complexVariance_eq_sub (hInt j) (hInt2 j j)]
    exact complexVariance_nonneg μ _
  · rw [Matrix.diagonal_apply_ne _ hjk, sub_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _

end UplinkMatrix

section UplinkPowerControl

variable {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Exact equivalence between weighted uplink SINR `ω_k⁻¹ SINR_k^{UL}(p)` and `userUtility` for
`b = diag(ω)⁻¹ d`, `C = G - D`, and `σ_k = σ`. -/
theorem weighted_sinrUL_eq_userUtility {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (ω : ι → ℝ) (σ : ℝ) (p : ι → ℝ) (k : ι) :
    (ω k)⁻¹ * sinrUL μ h v σ p k =
      userUtility (weightedDesiredSignal ω (desiredSignalVec μ h v))
        (ulInterferenceMatrix μ h v) (fun _ ↦ σ) p k := by
  have hden : ((ulInterferenceMatrix μ h v)ᵀ *ᵥ p) k =
      p k * complexVariance μ (channelInner (h k) (v k)) +
        ∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖channelInner (h j) (v k) ω‖ ^ 2 ∂μ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · rw [ulInterferenceMatrix_def, Matrix.sub_apply, channelGainMatrix_apply,
        desiredSignalDiag_def, Matrix.diagonal_apply_eq, desiredSignalVec_apply,
        ← complexVariance_eq_sub (hInt k) (hInt2 k k), mul_comm]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [ulInterferenceMatrix_def, Matrix.sub_apply, channelGainMatrix_apply,
        desiredSignalDiag_def, Matrix.diagonal_apply_ne _ hjk, sub_zero, mul_comm]
  rw [sinrUL_def, userUtility_apply, weightedDesiredSignal_apply, desiredSignalVec_apply, hden]
  ring

/-- Per-UE power constraint `{p ≥ 0 | ‖p‖ ≤ pMax}` equals `feasibleSet 1 pMax`. -/
theorem ulFeasibleSet_eq_feasibleSet_one {pMax : ℝ} (hpMax : 0 < pMax) :
    {p : ι → ℝ | p ∈ OrthantMonotone.nonnegOrthant ι ∧ ‖p‖ ≤ pMax} =
      feasibleSet (1 : Matrix ι ι ℝ) pMax := by
  ext p
  simp only [Set.mem_ofPred_eq, mem_feasibleSet_iff, Matrix.transpose_one, Matrix.one_mulVec]
  refine and_congr_right fun hp ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hpMax.le]
  exact forall_congr' fun k ↦ by rw [Real.norm_of_nonneg (hp k)]

/-- Closed-form solution to uplink max-min weighted SINR power control: setting `A = I`,
`b = diag(ω)⁻¹ d`, `C = G - D`, and `σ_k = σ`, the power vector `optimalPower` maximizes
`min_k ω_k⁻¹ SINR_k^{UL}(p)` over `{p ≥ 0 | ‖p‖ ≤ pMax}` with optimal value `optimalUtility`. -/
theorem ul_maxMin_closedForm [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (hd : ∀ k, 0 < desiredSignalVec μ h v k)
    {ω : ι → ℝ} (hω : ∀ k, 0 < ω k) {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax) :
    let b := weightedDesiredSignal ω (desiredSignalVec μ h v)
    let C := ulInterferenceMatrix μ h v
    let pStar := optimalPower (1 : Matrix ι ι ℝ) b C (fun _ ↦ σ) pMax
    let tStar := optimalUtility (1 : Matrix ι ι ℝ) b C (fun _ ↦ σ) pMax
    pStar ∈ OrthantMonotone.nonnegOrthant ι ∧ ‖pStar‖ ≤ pMax ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v σ pStar k) = tStar ∧
      ∀ p ∈ OrthantMonotone.nonnegOrthant ι, ‖p‖ ≤ pMax →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v σ p k) ≤ tStar := by
  have h1_nn : ∀ i j : ι, 0 ≤ (1 : Matrix ι ι ℝ) i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hAssump : PowerConstraintAssumption (1 : Matrix ι ι ℝ) pMax :=
    (powerConstraintAssumption_iff_exists_pos_entry h1_nn hpMax).mpr fun k ↦ ⟨k, by simp⟩
  have hb : ∀ k, 0 < weightedDesiredSignal ω (desiredSignalVec μ h v) k := fun k ↦
    mul_pos (inv_pos.mpr (hω k)) (hd k)
  have hC : ∀ i j, 0 ≤ ulInterferenceMatrix μ h v i j :=
    ulInterferenceMatrix_nonneg hInt hInt2
  have hsol := isP1Solution_optimalPower h1_nn hb hC (fun _ ↦ hσ) hpMax hAssump
  have hobj : ∀ p : ι → ℝ,
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v σ p k) =
        minUtility (weightedDesiredSignal ω (desiredSignalVec μ h v))
          (ulInterferenceMatrix μ h v) (fun _ ↦ σ) p := fun p ↦ by
    rw [minUtility_def]
    exact congrArg (Finset.univ.inf' Finset.univ_nonempty)
      (funext fun k ↦ weighted_sinrUL_eq_userUtility hInt hInt2 ω σ p k)
  have hmem := hsol.1.1
  rw [← ulFeasibleSet_eq_feasibleSet_one hpMax] at hmem
  refine ⟨hmem.1, hmem.2, ?_, fun p hp hnorm ↦ ?_⟩
  · rw [hobj]; exact hsol.2.1
  · rw [hobj, ← hsol.2.1]
    have hpS : p ∈ feasibleSet (1 : Matrix ι ι ℝ) pMax := by
      rw [← ulFeasibleSet_eq_feasibleSet_one hpMax]; exact ⟨hp, hnorm⟩
    exact hsol.1.2 p hpS

/-- Every strictly positive weak-Pareto-boundary point of the uplink rate region achieved by
power control is attained by the closed-form solution of Problem `\eqref{prob.UL}` with weights
`ω_k := SINR_k^{UL}(p₀)`. -/
theorem ul_boundary_point_of_maxMin_closedForm [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax)
    {p₀ : ι → ℝ} (hp₀_nn : p₀ ∈ OrthantMonotone.nonnegOrthant ι) (hp₀_norm : ‖p₀‖ ≤ pMax)
    (hpos : ∀ k : ι, 0 < rateUL μ h v σ p₀ k)
    (hbdry : ∀ p ∈ OrthantMonotone.nonnegOrthant ι, ‖p‖ ≤ pMax →
      ¬ ∀ k : ι, rateUL μ h v σ p₀ k < rateUL μ h v σ p k) :
    let ω : ι → ℝ := fun k ↦ sinrUL μ h v σ p₀ k
    let b := weightedDesiredSignal ω (desiredSignalVec μ h v)
    let C := ulInterferenceMatrix μ h v
    let pStar := optimalPower (1 : Matrix ι ι ℝ) b C (fun _ ↦ σ) pMax
    let tStar := optimalUtility (1 : Matrix ι ι ℝ) b C (fun _ ↦ σ) pMax
    (∀ k : ι, 0 < ω k) ∧ tStar = 1 ∧
      pStar ∈ OrthantMonotone.nonnegOrthant ι ∧ ‖pStar‖ ≤ pMax ∧
      (∀ k : ι, sinrUL μ h v σ pStar k = sinrUL μ h v σ p₀ k) ∧
      (∀ k : ι, rateUL μ h v σ pStar k = rateUL μ h v σ p₀ k) := by
  intro ω b C pStar tStar
  have hC : ∀ i j, 0 ≤ C i j := ulInterferenceMatrix_nonneg hInt hInt2
  have hsinr_nn : ∀ k : ι, 0 ≤ ω k := fun k ↦ by
    have h1 := weighted_sinrUL_eq_userUtility hInt hInt2 (fun _ ↦ 1) σ p₀ k
    simp only [inv_one, one_mul, userUtility_apply, weightedDesiredSignal_apply] at h1
    change 0 ≤ sinrUL μ h v σ p₀ k
    rw [h1]
    have hCp : 0 ≤ (Cᵀ *ᵥ p₀) k := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j k) (hp₀_nn j)
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hp₀_nn k)) (by linarith)
  have hω : ∀ k : ι, 0 < ω k := fun k ↦
    pos_of_logb_two_one_add_pos (hsinr_nn k) (by simpa [rateUL_def] using hpos k)
  have hd : ∀ k : ι, 0 < desiredSignalVec μ h v k := fun k ↦ by
    have h1 := weighted_sinrUL_eq_userUtility hInt hInt2 (fun _ ↦ 1) σ p₀ k
    simp only [inv_one, one_mul, userUtility_apply, weightedDesiredSignal_apply] at h1
    by_contra hle
    push Not at hle
    have hd0 : desiredSignalVec μ h v k = 0 := le_antisymm hle (sq_nonneg _)
    have h0 : ω k = 0 := by
      change sinrUL μ h v σ p₀ k = 0
      rw [h1, hd0, zero_mul, zero_div]
    exact (hω k).ne' h0
  have h1_nn : ∀ i j : ι, 0 ≤ (1 : Matrix ι ι ℝ) i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hAssump : PowerConstraintAssumption (1 : Matrix ι ι ℝ) pMax :=
    (powerConstraintAssumption_iff_exists_pos_entry h1_nn hpMax).mpr fun k ↦ ⟨k, by simp⟩
  have hb : ∀ k : ι, 0 < b k := fun k ↦ mul_pos (inv_pos.mpr (hω k)) (hd k)
  have hsol := isP1Solution_optimalPower h1_nn hb hC (fun _ ↦ hσ) hpMax hAssump
  have hpStar_mem : pStar ∈ OrthantMonotone.nonnegOrthant ι ∧ ‖pStar‖ ≤ pMax := by
    have hmem : pStar ∈ feasibleSet (1 : Matrix ι ι ℝ) pMax := hsol.1.1
    rwa [← ulFeasibleSet_eq_feasibleSet_one hpMax] at hmem
  have hp₀_feas : p₀ ∈ feasibleSet (1 : Matrix ι ι ℝ) pMax := by
    rw [← ulFeasibleSet_eq_feasibleSet_one hpMax]
    exact ⟨hp₀_nn, hp₀_norm⟩
  have hmin_p₀ : minUtility b C (fun _ ↦ σ) p₀ = 1 := by
    rw [minUtility_def]
    have hconst : userUtility b C (fun _ ↦ σ) p₀ = fun _ ↦ (1 : ℝ) := by
      funext k
      rw [← weighted_sinrUL_eq_userUtility hInt hInt2 ω σ p₀ k]
      exact inv_mul_cancel₀ (hω k).ne'
    rw [hconst, Finset.inf'_const]
  have htStar_ge : 1 ≤ tStar := by
    calc (1 : ℝ) = minUtility b C (fun _ ↦ σ) p₀ := hmin_p₀.symm
      _ ≤ minUtility b C (fun _ ↦ σ) pStar := hsol.1.2 p₀ hp₀_feas
      _ = tStar := hsol.2.1
  have hutil_star : ∀ k : ι, (ω k)⁻¹ * sinrUL μ h v σ pStar k = tStar := fun k ↦ by
    rw [weighted_sinrUL_eq_userUtility hInt hInt2 ω σ pStar k]
    exact hsol.2.2 k
  have htStar_le : tStar ≤ 1 := by
    by_contra hgt
    push Not at hgt
    refine hbdry pStar hpStar_mem.1 hpStar_mem.2 fun k ↦ ?_
    have hsinr_lt : ω k < sinrUL μ h v σ pStar k := by
      have hk := hutil_star k
      have hmul : ω k * tStar = sinrUL μ h v σ pStar k := by
        rw [← hk, ← mul_assoc, mul_inv_cancel₀ (hω k).ne', one_mul]
      nlinarith [hω k]
    rw [rateUL_def, rateUL_def, logb_two_lt_iff (by linarith [hω k]) (by linarith [hω k])]
    linarith [hsinr_lt]
  have htStar_eq : tStar = 1 := le_antisymm htStar_le htStar_ge
  have hsinr_eq : ∀ k : ι, sinrUL μ h v σ pStar k = sinrUL μ h v σ p₀ k := fun k ↦ by
    have hk := hutil_star k
    rw [htStar_eq] at hk
    calc sinrUL μ h v σ pStar k
        = ω k * ((ω k)⁻¹ * sinrUL μ h v σ pStar k) := by
            rw [← mul_assoc, mul_inv_cancel₀ (hω k).ne', one_mul]
      _ = ω k * 1 := by rw [hk]
      _ = sinrUL μ h v σ p₀ k := mul_one _
  refine ⟨hω, htStar_eq, hpStar_mem.1, hpStar_mem.2, hsinr_eq, fun k ↦ ?_⟩
  rw [rateUL_def, rateUL_def, hsinr_eq k]

/-- Unit-weight equivalence between uplink rate and SINR fairness: for unit weights `ω = 1`, the
max-min rate problem and max-min SINR problem on `{p ≥ 0 | ‖p‖ ≤ pMax}` have the exact same
optimal power allocations. -/
theorem ul_rate_maxMin_iff_sinr_maxMin_of_unitWeights [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    {σ pMax : ℝ} (hσ : 0 < σ) {pStar : ι → ℝ}
    (hpStar_nn : pStar ∈ OrthantMonotone.nonnegOrthant ι) :
    (∀ p ∈ OrthantMonotone.nonnegOrthant ι, ‖p‖ ≤ pMax →
        Finset.univ.inf' Finset.univ_nonempty (rateUL μ h v σ p) ≤
          Finset.univ.inf' Finset.univ_nonempty (rateUL μ h v σ pStar)) ↔
      (∀ p ∈ OrthantMonotone.nonnegOrthant ι, ‖p‖ ≤ pMax →
        Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ p) ≤
          Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ pStar)) := by
  have hsinr_nn : ∀ p ∈ OrthantMonotone.nonnegOrthant ι, ∀ k : ι, 0 ≤ sinrUL μ h v σ p k := by
    intro p hp k
    have h1 := weighted_sinrUL_eq_userUtility hInt hInt2 (fun _ ↦ 1) σ p k
    simp only [inv_one, one_mul, userUtility_apply, weightedDesiredSignal_apply] at h1
    rw [h1]
    have hC := ulInterferenceMatrix_nonneg hInt hInt2
    have hCp : 0 ≤ ((ulInterferenceMatrix μ h v)ᵀ *ᵥ p) k :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j k) (hp j)
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hp k)) (by linarith)
  have hinf_rate : ∀ p ∈ OrthantMonotone.nonnegOrthant ι,
      Finset.univ.inf' Finset.univ_nonempty (rateUL μ h v σ p) =
        Real.logb 2 (1 + Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ p)) := by
    intro p hp
    have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ p) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ hsinr_nn p hp k
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, _, hk₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (sinrUL μ h v σ p)
      rw [hk₀]
      exact Finset.inf'_le (rateUL μ h v σ p) (Finset.mem_univ k₀)
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
      rw [rateUL_def, logb_two_le_iff (by linarith) (by linarith [hsinr_nn p hp k])]
      exact add_le_add le_rfl (Finset.inf'_le (sinrUL μ h v σ p) (Finset.mem_univ k))
  have hinf_star_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ pStar) :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ hsinr_nn pStar hpStar_nn k
  constructor
  · intro hrate p hp hnorm
    have hinf_p_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ p) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ hsinr_nn p hp k
    have h := hrate p hp hnorm
    rw [hinf_rate p hp, hinf_rate pStar hpStar_nn,
      logb_two_le_iff (by linarith) (by linarith)] at h
    linarith
  · intro hsinr p hp hnorm
    have hinf_p_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (sinrUL μ h v σ p) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ hsinr_nn p hp k
    rw [hinf_rate p hp, hinf_rate pStar hpStar_nn,
      logb_two_le_iff (by linarith) (by linarith)]
    linarith [hsinr p hp hnorm]

/-- Non-uniform weight separation between uplink rate and SINR max-min problems: for non-uniform
weights `ω = ![1, 2]` on a 2-user uplink network, the maximizer `pStar = ![2, 3]` of the weighted
max-min SINR objective does not maximize the weighted max-min rate objective. -/
theorem exists_distinct_rate_and_sinr_maximizers_finTwo :
    let μ : Measure Unit := Measure.dirac ()
    let e₀ : EuclideanSpace ℂ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ ↦ 1)
    let h : Fin 2 → Unit → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ e₀
    let v : Fin 2 → Unit → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ e₀
    let ω : Fin 2 → ℝ := ![1, 2]
    let pStar : Fin 2 → ℝ := ![2, 3]
    let pAlt : Fin 2 → ℝ := ![(7 : ℝ) / 4, 3]
    pStar ∈ OrthantMonotone.nonnegOrthant (Fin 2) ∧ ‖pStar‖ ≤ 3 ∧
      (∀ p ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖p‖ ≤ 3 →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v 1 p k) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v 1 pStar k)) ∧
      pAlt ∈ OrthantMonotone.nonnegOrthant (Fin 2) ∧ ‖pAlt‖ ≤ 3 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 pStar k) <
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 pAlt k) := by
  intro μ e₀ h v ω pStar pAlt
  have hω0 : ω 0 = 1 := rfl
  have hω1 : ω 1 = 2 := rfl
  have hinner : ∀ j k : Fin 2, ∀ u : Unit, channelInner (h j) (v k) u = 1 := fun j k u ↦ by
    rw [channelInner_eq_sum]
    simp [h, v, e₀]
  have hexp : ∀ k : Fin 2, complexExpectation μ (channelInner (h k) (v k)) = 1 := fun k ↦ by
    simp [complexExpectation_def, μ, hinner]
  have hvar : ∀ k : Fin 2, complexVariance μ (channelInner (h k) (v k)) = 0 := fun k ↦ by
    simp [complexVariance_def, hexp, μ, hinner]
  have hgain : ∀ j k : Fin 2, (∫ u, ‖channelInner (h j) (v k) u‖ ^ 2 ∂μ) = 1 := fun j k ↦ by
    simp [μ, hinner]
  have hsinr0 : ∀ p : Fin 2 → ℝ, sinrUL μ h v 1 p 0 = p 0 / (p 1 + 1) := fun p ↦ by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [sinrUL_def, hexp 0, hvar 0, herase, Finset.sum_singleton, hgain 1 0]
    simp
  have hsinr1 : ∀ p : Fin 2 → ℝ, sinrUL μ h v 1 p 1 = p 1 / (p 0 + 1) := fun p ↦ by
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [sinrUL_def, hexp 1, hvar 1, herase, Finset.sum_singleton, hgain 0 1]
    simp
  have hinf2 : ∀ f : Fin 2 → ℝ,
      Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := fun f ↦ by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
  have hpStar_nn : pStar ∈ OrthantMonotone.nonnegOrthant (Fin 2) := fun k ↦ by
    fin_cases k <;> norm_num [pStar]
  have hpStar_norm : ‖pStar‖ ≤ 3 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k; fin_cases k <;> norm_num [pStar]
  have hpAlt_nn : pAlt ∈ OrthantMonotone.nonnegOrthant (Fin 2) := fun k ↦ by
    fin_cases k <;> norm_num [pAlt]
  have hpAlt_norm : ‖pAlt‖ ≤ 3 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k; fin_cases k <;> norm_num [pAlt]
  refine ⟨hpStar_nn, hpStar_norm, ?_, hpAlt_nn, hpAlt_norm, ?_⟩
  · intro p hp hnorm
    have hp0_nn : 0 ≤ p 0 := hp 0
    have hp1_nn : 0 ≤ p 1 := hp 1
    have hp_le : ∀ k : Fin 2, p k ≤ 3 := fun k ↦ by
      have h1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mp hnorm k
      rwa [Real.norm_of_nonneg (hp k)] at h1
    have hp0_le : p 0 ≤ 3 := hp_le 0
    have hp1_le : p 1 ≤ 3 := hp_le 1
    rw [hinf2, hinf2, hsinr0, hsinr1, hsinr0, hsinr1]
    have hstar_val : min ((ω 0)⁻¹ * (pStar 0 / (pStar 1 + 1)))
        ((ω 1)⁻¹ * (pStar 1 / (pStar 0 + 1))) = 1 / 2 := by
      rw [hω0, hω1]; norm_num [pStar]
    rw [hstar_val, hω0, hω1]
    have hden0 : 0 < p 0 + 1 := by linarith
    have hden1 : 0 < p 1 + 1 := by linarith
    rcases le_or_gt (p 0) 2 with hp0 | hp0
    · by_cases h1 : (1 : ℝ)⁻¹ * (p 0 / (p 1 + 1)) ≤ 1 / 2
      · exact (min_le_left _ _).trans h1
      · push Not at h1
        refine (min_le_right _ _).trans ?_
        rw [inv_one, one_mul, lt_div_iff₀ hden1] at h1
        have hstep : (2 : ℝ)⁻¹ * (p 1 / (p 0 + 1)) = p 1 / (2 * (p 0 + 1)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        rw [hstep, div_le_iff₀ (by positivity)]
        nlinarith
    · refine (min_le_right _ _).trans ?_
      have hstep : (2 : ℝ)⁻¹ * (p 1 / (p 0 + 1)) = p 1 / (2 * (p 0 + 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [hstep, div_le_iff₀ (by positivity)]
      nlinarith
  · rw [hinf2, hinf2]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hstar1 : (ω 1)⁻¹ * rateUL μ h v 1 pStar 1 = 1 / 2 := by
      rw [hω1, rateUL_def, hsinr1]
      have hval : (1 : ℝ) + pStar 1 / (pStar 0 + 1) = 2 := by norm_num [pStar]
      rw [hval, Real.logb, div_self hlog2_pos.ne']
      norm_num
    have hstar_le : min ((ω 0)⁻¹ * rateUL μ h v 1 pStar 0)
        ((ω 1)⁻¹ * rateUL μ h v 1 pStar 1) ≤ 1 / 2 :=
      (min_le_right _ _).trans_eq hstar1
    have halt0 : 1 / 2 < (ω 0)⁻¹ * rateUL μ h v 1 pAlt 0 := by
      rw [hω0, rateUL_def, hsinr0]
      have hval : (1 : ℝ) + pAlt 0 / (pAlt 1 + 1) = 23 / 16 := by norm_num [pAlt]
      rw [hval, inv_one, one_mul, Real.logb, div_lt_div_iff₀ (by norm_num) hlog2_pos, one_mul]
      have hsq : Real.log 2 < Real.log ((23 / 16 : ℝ) ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hsq
      push_cast at hsq
      linarith
    have halt1 : 1 / 2 < (ω 1)⁻¹ * rateUL μ h v 1 pAlt 1 := by
      rw [hω1, rateUL_def, hsinr1]
      have hval : (1 : ℝ) + pAlt 1 / (pAlt 0 + 1) = 23 / 11 := by norm_num [pAlt]
      rw [hval, Real.logb]
      have hlt : Real.log 2 < Real.log (23 / 11 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have hstep : (2 : ℝ)⁻¹ * (Real.log (23 / 11) / Real.log 2) =
          Real.log (23 / 11) / (2 * Real.log 2) := by ring
      rw [hstep, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact lt_of_le_of_lt hstar_le (lt_min halt0 halt1)

/-- Uniqueness of the weighted SINR maximizer and strict rate-region boundary separation for
non-uniform weights `ω = ![1, 2]` on the 2-user uplink network: `pStar = ![2, 3]` is the unique
feasible maximizer of the weighted max-min SINR problem, a feasible maximizer of the weighted
max-min rate problem exists, and every feasible maximizer `pRate` of the weighted max-min rate
problem satisfies `pRate ≠ pStar` and achieves a strictly different rate vector
`rateUL μ h v 1 pRate ≠ rateUL μ h v 1 pStar`. -/
theorem ul_sinr_maximizer_unique_and_distinct_rate_finTwo :
    let μ : Measure Unit := Measure.dirac ()
    let e₀ : EuclideanSpace ℂ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ ↦ 1)
    let h : Fin 2 → Unit → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ e₀
    let v : Fin 2 → Unit → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ e₀
    let ω : Fin 2 → ℝ := ![1, 2]
    let pStar : Fin 2 → ℝ := ![2, 3]
    (∀ p ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖p‖ ≤ 3 →
      (∀ q ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖q‖ ≤ 3 →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v 1 q k) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrUL μ h v 1 p k)) →
      p = pStar) ∧
    (∃ pRate ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖pRate‖ ≤ 3 ∧
      ∀ q ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖q‖ ≤ 3 →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 q k) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 pRate k)) ∧
    (∀ pRate ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖pRate‖ ≤ 3 →
      (∀ q ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖q‖ ≤ 3 →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 q k) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 pRate k)) →
      pRate ≠ pStar ∧ rateUL μ h v 1 pRate ≠ rateUL μ h v 1 pStar) := by
  intro μ e₀ h v ω pStar
  have hsep := exists_distinct_rate_and_sinr_maximizers_finTwo
  dsimp only at hsep
  rcases hsep with ⟨hpStar_nn, hpStar_norm, _, hpAlt_nn, hpAlt_norm, hrate_lt⟩
  have hω0 : ω 0 = 1 := rfl
  have hω1 : ω 1 = 2 := rfl
  have hinner : ∀ j k : Fin 2, ∀ u : Unit, channelInner (h j) (v k) u = 1 := fun j k u ↦ by
    rw [channelInner_eq_sum]
    simp [h, v, e₀]
  have hexp : ∀ k : Fin 2, complexExpectation μ (channelInner (h k) (v k)) = 1 := fun k ↦ by
    simp [complexExpectation_def, μ, hinner]
  have hvar : ∀ k : Fin 2, complexVariance μ (channelInner (h k) (v k)) = 0 := fun k ↦ by
    simp [complexVariance_def, hexp, μ, hinner]
  have hgain : ∀ j k : Fin 2, (∫ u, ‖channelInner (h j) (v k) u‖ ^ 2 ∂μ) = 1 := fun j k ↦ by
    simp [μ, hinner]
  have hsinr0 : ∀ p : Fin 2 → ℝ, sinrUL μ h v 1 p 0 = p 0 / (p 1 + 1) := fun p ↦ by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [sinrUL_def, hexp 0, hvar 0, herase, Finset.sum_singleton, hgain 1 0]
    simp
  have hsinr1 : ∀ p : Fin 2 → ℝ, sinrUL μ h v 1 p 1 = p 1 / (p 0 + 1) := fun p ↦ by
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [sinrUL_def, hexp 1, hvar 1, herase, Finset.sum_singleton, hgain 0 1]
    simp
  have hinf2 : ∀ f : Fin 2 → ℝ,
      Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := fun f ↦ by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hnorm hmax
    have hp0_nn : 0 ≤ p 0 := hp 0
    have hp1_nn : 0 ≤ p 1 := hp 1
    have hp_le : ∀ k : Fin 2, p k ≤ 3 := fun k ↦ by
      have h1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mp hnorm k
      rwa [Real.norm_of_nonneg (hp k)] at h1
    have hp1_le : p 1 ≤ 3 := hp_le 1
    have hge := hmax pStar hpStar_nn hpStar_norm
    rw [hinf2, hinf2, hsinr0, hsinr1, hsinr0, hsinr1] at hge
    have hstar_val : min ((ω 0)⁻¹ * (pStar 0 / (pStar 1 + 1)))
        ((ω 1)⁻¹ * (pStar 1 / (pStar 0 + 1))) = 1 / 2 := by
      rw [hω0, hω1]; norm_num [pStar]
    rw [hstar_val, hω0, hω1] at hge
    have h0 : (1 : ℝ) / 2 ≤ (1 : ℝ)⁻¹ * (p 0 / (p 1 + 1)) := hge.trans (min_le_left _ _)
    have h1 : (1 : ℝ) / 2 ≤ (2 : ℝ)⁻¹ * (p 1 / (p 0 + 1)) := hge.trans (min_le_right _ _)
    have hden0 : 0 < p 0 + 1 := by linarith
    have hden1 : 0 < p 1 + 1 := by linarith
    rw [inv_one, one_mul, le_div_iff₀ hden1] at h0
    have hstep : (2 : ℝ)⁻¹ * (p 1 / (p 0 + 1)) = p 1 / (2 * (p 0 + 1)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hstep, le_div_iff₀ (by positivity)] at h1
    have hp0_eq : p 0 = 2 := by linarith
    have hp1_eq : p 1 = 3 := by linarith
    ext k
    fin_cases k
    · simpa [pStar] using hp0_eq
    · simpa [pStar] using hp1_eq
  · set S : Set (Fin 2 → ℝ) := {p | p ∈ OrthantMonotone.nonnegOrthant (Fin 2) ∧ ‖p‖ ≤ 3}
    have hS_eq : S = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 3) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, OrthantMonotone.nonnegOrthant]
      constructor
      · rintro ⟨hp, hnorm⟩ k
        have h1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mp hnorm k
        rw [Real.norm_of_nonneg (hp k)] at h1
        exact ⟨hp k, h1⟩
      · intro hIcc
        refine ⟨fun k ↦ (hIcc k).1, (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
          fun k ↦ ?_⟩
        rw [Real.norm_of_nonneg (hIcc k).1]
        exact (hIcc k).2
    have hS_compact : IsCompact S := hS_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hS_nonempty : S.Nonempty := ⟨pStar, hpStar_nn, hpStar_norm⟩
    set f : (Fin 2 → ℝ) → ℝ := fun p ↦
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 p k)
    have hf_eq : ∀ p : Fin 2 → ℝ,
        f p = min (Real.log (1 + p 0 / (p 1 + 1)) / Real.log 2)
          ((2 : ℝ)⁻¹ * (Real.log (1 + p 1 / (p 0 + 1)) / Real.log 2)) := fun p ↦ by
      simp only [f, hinf2, hω0, hω1, inv_one, one_mul, rateUL_def, hsinr0, hsinr1, Real.logb]
    have h0_cont : ContinuousOn (fun p : Fin 2 → ℝ ↦
        Real.log (1 + p 0 / (p 1 + 1)) / Real.log 2) S := by
      refine (ContinuousOn.log ?_ ?_).div_const _
      · refine continuousOn_const.add ((continuous_apply 0).continuousOn.div
          ((continuous_apply 1).continuousOn.add continuousOn_const) fun p hp ↦ ?_)
        have hp1 : 0 ≤ p 1 := hp.1 1
        linarith
      · intro p hp
        have hp0 : 0 ≤ p 0 := hp.1 0
        have hp1 : 0 ≤ p 1 := hp.1 1
        have hdiv : 0 ≤ p 0 / (p 1 + 1) := div_nonneg hp0 (by linarith)
        linarith
    have h1_cont : ContinuousOn (fun p : Fin 2 → ℝ ↦
        (2 : ℝ)⁻¹ * (Real.log (1 + p 1 / (p 0 + 1)) / Real.log 2)) S := by
      refine continuousOn_const.mul ((ContinuousOn.log ?_ ?_).div_const _)
      · refine continuousOn_const.add ((continuous_apply 1).continuousOn.div
          ((continuous_apply 0).continuousOn.add continuousOn_const) fun p hp ↦ ?_)
        have hp0 : 0 ≤ p 0 := hp.1 0
        linarith
      · intro p hp
        have hp0 : 0 ≤ p 0 := hp.1 0
        have hp1 : 0 ≤ p 1 := hp.1 1
        have hdiv : 0 ≤ p 1 / (p 0 + 1) := div_nonneg hp1 (by linarith)
        linarith
    have hf_cont : ContinuousOn f S :=
      (continuous_min.comp_continuousOn (h0_cont.prodMk h1_cont)).congr fun p _ ↦ hf_eq p
    obtain ⟨pRate, hpRate_mem, hpRate_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hf_cont
    exact ⟨pRate, hpRate_mem.1, hpRate_mem.2, fun q hq hq_norm ↦
      isMaxOn_iff.mp hpRate_max q ⟨hq, hq_norm⟩⟩
  · intro pRate _ _ hmax
    have hlt : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 pStar k) <
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * rateUL μ h v 1 pRate k) :=
      lt_of_lt_of_le hrate_lt (hmax ![(7 : ℝ) / 4, 3] hpAlt_nn hpAlt_norm)
    have hrate_ne : rateUL μ h v 1 pRate ≠ rateUL μ h v 1 pStar := by
      intro heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    exact ⟨fun hp ↦ hrate_ne (by rw [hp]), hrate_ne⟩

end UplinkPowerControl

/-! ### 3. Downlink power control with sum and per-AP constraints (Section III-C) -/

section DownlinkMatrix

variable {Ω ι α : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype α]

/-- Downlink interference matrix `C^{DL} := Gᵀ - D`. -/
noncomputable def dlInterferenceMatrix (μ : Measure Ω)
    (h v : ι → Ω → EuclideanSpace ℂ α) : Matrix ι ι ℝ :=
  (channelGainMatrix μ h v)ᵀ - desiredSignalDiag μ h v

/-- Definitional expansion of `dlInterferenceMatrix`. -/
theorem dlInterferenceMatrix_def (μ : Measure Ω) (h v : ι → Ω → EuclideanSpace ℂ α) :
    dlInterferenceMatrix μ h v = (channelGainMatrix μ h v)ᵀ - desiredSignalDiag μ h v := rfl

/-- Entrywise nonnegativity of `C^{DL} = Gᵀ - D`. -/
theorem dlInterferenceMatrix_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (j k : ι) : 0 ≤ dlInterferenceMatrix μ h v j k := by
  rw [dlInterferenceMatrix_def, Matrix.sub_apply, Matrix.transpose_apply, channelGainMatrix_apply,
    desiredSignalDiag_def]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq, desiredSignalVec_apply,
      ← complexVariance_eq_sub (hInt j) (hInt2 j j)]
    exact complexVariance_nonneg μ _
  · rw [Matrix.diagonal_apply_ne _ hjk, sub_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _

end DownlinkMatrix

section DownlinkConstraints

variable {ι : Type*}

/-- Single all-ones column matrix `1_{K × 1}` encoding the total downlink sum power constraint. -/
def dlConstraintMatrix (ι : Type*) : Matrix ι (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `dlConstraintMatrix`. -/
theorem dlConstraintMatrix_def (ι : Type*) :
    dlConstraintMatrix ι = Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem dlConstraintMatrix_apply (ι : Type*) (k : ι) (n : Fin 1) :
    dlConstraintMatrix ι k n = 1 := rfl

/-- Downlink sum power constraint `{p ≥ 0 | ∑ k, p k ≤ pMax}` equals
`feasibleSet (dlConstraintMatrix ι) pMax`. -/
theorem dlFeasibleSet_eq_feasibleSet_allOnes [Fintype ι] (pMax : ℝ) :
    {p : ι → ℝ | p ∈ OrthantMonotone.nonnegOrthant ι ∧ ∑ k : ι, p k ≤ pMax} =
      feasibleSet (dlConstraintMatrix ι) pMax := by
  ext p
  simp only [Set.mem_ofPred_eq, mem_feasibleSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hcol : ∀ n : Fin 1, ((dlConstraintMatrix ι)ᵀ *ᵥ p) n = ∑ k : ι, p k := fun n ↦ by
    simp [Matrix.mulVec, dotProduct, dlConstraintMatrix_apply]
  simp [hcol]

/-- Cellular per-AP constraint matrix: for an assignment `ap : ι → β` mapping each UE to its
serving AP, column `l` is the indicator vector of UEs served by AP `l`. -/
def cellularConstraintMatrix {β : Type*} [DecidableEq β] (ap : ι → β) : Matrix ι β ℝ :=
  Matrix.of fun k l ↦ if ap k = l then 1 else 0

/-- Definitional expansion of `cellularConstraintMatrix`. -/
theorem cellularConstraintMatrix_def {β : Type*} [DecidableEq β] (ap : ι → β) :
    cellularConstraintMatrix ap = Matrix.of fun k l ↦ if ap k = l then 1 else 0 := rfl

@[simp, grind =]
theorem cellularConstraintMatrix_apply {β : Type*} [DecidableEq β] (ap : ι → β) (k : ι) (l : β) :
    cellularConstraintMatrix ap k l = if ap k = l then 1 else 0 := rfl

/-- The polyhedral constraint `feasibleSet (cellularConstraintMatrix ap) pMax` is equivalent to
imposing a per-AP sum power budget `∑_{k : ap k = l} p k ≤ pMax` at every AP `l : β`. -/
theorem feasibleSet_cellularConstraintMatrix [Fintype ι] {β : Type*} [DecidableEq β]
    (ap : ι → β) (pMax : ℝ) :
    feasibleSet (cellularConstraintMatrix ap) pMax =
      {p : ι → ℝ | p ∈ OrthantMonotone.nonnegOrthant ι ∧
        ∀ l : β, ∑ k ∈ Finset.univ.filter (fun k ↦ ap k = l), p k ≤ pMax} := by
  ext p
  simp only [mem_feasibleSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun l ↦ ?_
  have hsum : ((cellularConstraintMatrix ap)ᵀ *ᵥ p) l =
      ∑ k ∈ Finset.univ.filter (fun k ↦ ap k = l), p k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cellularConstraintMatrix_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hsum]

end DownlinkConstraints

section DownlinkPowerControl

variable {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Exact equivalence between weighted downlink SINR `ω_k⁻¹ SINR_k^{DL}(p)` and `userUtility` for
`b = diag(ω)⁻¹ d`, `C = Gᵀ - D`, and `σ_k = σ`. -/
theorem weighted_sinrDL_eq_userUtility {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (ω : ι → ℝ) (σ : ℝ) (p : ι → ℝ) (k : ι) :
    (ω k)⁻¹ * sinrDL μ h v σ p k =
      userUtility (weightedDesiredSignal ω (desiredSignalVec μ h v))
        (dlInterferenceMatrix μ h v) (fun _ ↦ σ) p k := by
  have hden : ((dlInterferenceMatrix μ h v)ᵀ *ᵥ p) k =
      p k * complexVariance μ (channelInner (h k) (v k)) +
        ∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖channelInner (h k) (v j) ω‖ ^ 2 ∂μ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · rw [dlInterferenceMatrix_def, Matrix.sub_apply, Matrix.transpose_apply,
        channelGainMatrix_apply, desiredSignalDiag_def, Matrix.diagonal_apply_eq,
        desiredSignalVec_apply, ← complexVariance_eq_sub (hInt k) (hInt2 k k), mul_comm]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [dlInterferenceMatrix_def, Matrix.sub_apply, Matrix.transpose_apply,
        channelGainMatrix_apply, desiredSignalDiag_def, Matrix.diagonal_apply_ne _ hjk,
        sub_zero, mul_comm]
  rw [sinrDL_def, userUtility_apply, weightedDesiredSignal_apply, desiredSignalVec_apply, hden]
  ring

/-- Closed-form solution to downlink max-min weighted SINR power control with sum power constraint:
setting `A = 1_{K × 1}`, `b = diag(ω)⁻¹ d`, `C = Gᵀ - D`, and `σ_k = σ`, the optimal utility
simplifies to the single spectral radius `(ρ(M + pMax⁻¹ u 1ᵀ))⁻¹` with no `max` operator, and
`optimalPower` maximizes `min_k ω_k⁻¹ SINR_k^{DL}(p)` over `{p ≥ 0 | ∑_k p_k ≤ pMax}`. -/
theorem dl_maxMin_closedForm [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (hd : ∀ k, 0 < desiredSignalVec μ h v k)
    {ω : ι → ℝ} (hω : ∀ k, 0 < ω k) {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax) :
    let b := weightedDesiredSignal ω (desiredSignalVec μ h v)
    let C := dlInterferenceMatrix μ h v
    let pStar := optimalPower (dlConstraintMatrix ι) b C (fun _ ↦ σ) pMax
    let tStar := optimalUtility (dlConstraintMatrix ι) b C (fun _ ↦ σ) pMax
    tStar = ((augmentedMatrix (dlConstraintMatrix ι) b C (fun _ ↦ σ) pMax 0).perronRoot)⁻¹ ∧
      pStar ∈ OrthantMonotone.nonnegOrthant ι ∧ ∑ k : ι, pStar k ≤ pMax ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrDL μ h v σ pStar k) = tStar ∧
      ∀ p ∈ OrthantMonotone.nonnegOrthant ι, ∑ k : ι, p k ≤ pMax →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrDL μ h v σ p k) ≤ tStar := by
  have hA_nn : ∀ i j, 0 ≤ dlConstraintMatrix ι i j := fun _ _ ↦ zero_le_one
  have hAssump : PowerConstraintAssumption (dlConstraintMatrix ι) pMax :=
    (powerConstraintAssumption_iff_exists_pos_entry hA_nn hpMax).mpr fun _ ↦ ⟨0, zero_lt_one⟩
  have hb : ∀ k, 0 < weightedDesiredSignal ω (desiredSignalVec μ h v) k := fun k ↦
    mul_pos (inv_pos.mpr (hω k)) (hd k)
  have hC : ∀ i j, 0 ≤ dlInterferenceMatrix μ h v i j :=
    dlInterferenceMatrix_nonneg hInt hInt2
  have hsol := isP1Solution_optimalPower hA_nn hb hC (fun _ ↦ hσ) hpMax hAssump
  have hobj : ∀ p : ι → ℝ,
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrDL μ h v σ p k) =
        minUtility (weightedDesiredSignal ω (desiredSignalVec μ h v))
          (dlInterferenceMatrix μ h v) (fun _ ↦ σ) p := fun p ↦ by
    rw [minUtility_def]
    exact congrArg (Finset.univ.inf' Finset.univ_nonempty)
      (funext fun k ↦ weighted_sinrDL_eq_userUtility hInt hInt2 ω σ p k)
  have ht_single :
      optimalUtility (dlConstraintMatrix ι) (weightedDesiredSignal ω (desiredSignalVec μ h v))
        (dlInterferenceMatrix μ h v) (fun _ ↦ σ) pMax =
      ((augmentedMatrix (dlConstraintMatrix ι) (weightedDesiredSignal ω (desiredSignalVec μ h v))
        (dlInterferenceMatrix μ h v) (fun _ ↦ σ) pMax 0).perronRoot)⁻¹ := by
    rw [optimalUtility_def]
    simp
  have hmem := hsol.1.1
  rw [← dlFeasibleSet_eq_feasibleSet_allOnes pMax] at hmem
  refine ⟨ht_single, hmem.1, hmem.2, ?_, fun p hp hsum ↦ ?_⟩
  · rw [hobj]; exact hsol.2.1
  · rw [hobj, ← hsol.2.1]
    have hpS : p ∈ feasibleSet (dlConstraintMatrix ι) pMax := by
      rw [← dlFeasibleSet_eq_feasibleSet_allOnes pMax]; exact ⟨hp, hsum⟩
    exact hsol.1.2 p hpS

/-- Every strictly positive weak-Pareto-boundary point of the downlink rate region achieved by
power control with sum power constraint is attained by the closed-form solution of Problem
`\eqref{prob.DL}` with weights `ω_k := SINR_k^{DL}(p₀)`. -/
theorem dl_boundary_point_of_maxMin_closedForm [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax)
    {p₀ : ι → ℝ} (hp₀_nn : p₀ ∈ OrthantMonotone.nonnegOrthant ι) (hp₀_sum : ∑ k : ι, p₀ k ≤ pMax)
    (hpos : ∀ k : ι, 0 < rateDL μ h v σ p₀ k)
    (hbdry : ∀ p ∈ OrthantMonotone.nonnegOrthant ι, ∑ k : ι, p k ≤ pMax →
      ¬ ∀ k : ι, rateDL μ h v σ p₀ k < rateDL μ h v σ p k) :
    let ω : ι → ℝ := fun k ↦ sinrDL μ h v σ p₀ k
    let b := weightedDesiredSignal ω (desiredSignalVec μ h v)
    let C := dlInterferenceMatrix μ h v
    let pStar := optimalPower (dlConstraintMatrix ι) b C (fun _ ↦ σ) pMax
    let tStar := optimalUtility (dlConstraintMatrix ι) b C (fun _ ↦ σ) pMax
    (∀ k : ι, 0 < ω k) ∧ tStar = 1 ∧
      pStar ∈ OrthantMonotone.nonnegOrthant ι ∧ ∑ k : ι, pStar k ≤ pMax ∧
      (∀ k : ι, sinrDL μ h v σ pStar k = sinrDL μ h v σ p₀ k) ∧
      (∀ k : ι, rateDL μ h v σ pStar k = rateDL μ h v σ p₀ k) := by
  intro ω b C pStar tStar
  have hC : ∀ i j, 0 ≤ C i j := dlInterferenceMatrix_nonneg hInt hInt2
  have hsinr_nn : ∀ k : ι, 0 ≤ ω k := fun k ↦ by
    have h1 := weighted_sinrDL_eq_userUtility hInt hInt2 (fun _ ↦ 1) σ p₀ k
    simp only [inv_one, one_mul, userUtility_apply, weightedDesiredSignal_apply] at h1
    change 0 ≤ sinrDL μ h v σ p₀ k
    rw [h1]
    have hCp : 0 ≤ (Cᵀ *ᵥ p₀) k := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j k) (hp₀_nn j)
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hp₀_nn k)) (by linarith)
  have hω : ∀ k : ι, 0 < ω k := fun k ↦
    pos_of_logb_two_one_add_pos (hsinr_nn k) (by simpa [rateDL_def] using hpos k)
  have hd : ∀ k : ι, 0 < desiredSignalVec μ h v k := fun k ↦ by
    have h1 := weighted_sinrDL_eq_userUtility hInt hInt2 (fun _ ↦ 1) σ p₀ k
    simp only [inv_one, one_mul, userUtility_apply, weightedDesiredSignal_apply] at h1
    by_contra hle
    push Not at hle
    have hd0 : desiredSignalVec μ h v k = 0 := le_antisymm hle (sq_nonneg _)
    have h0 : ω k = 0 := by
      change sinrDL μ h v σ p₀ k = 0
      rw [h1, hd0, zero_mul, zero_div]
    exact (hω k).ne' h0
  have hA_nn : ∀ i j, 0 ≤ dlConstraintMatrix ι i j := fun _ _ ↦ zero_le_one
  have hAssump : PowerConstraintAssumption (dlConstraintMatrix ι) pMax :=
    (powerConstraintAssumption_iff_exists_pos_entry hA_nn hpMax).mpr fun _ ↦ ⟨0, zero_lt_one⟩
  have hb : ∀ k : ι, 0 < b k := fun k ↦ mul_pos (inv_pos.mpr (hω k)) (hd k)
  have hsol := isP1Solution_optimalPower hA_nn hb hC (fun _ ↦ hσ) hpMax hAssump
  have hpStar_mem : pStar ∈ OrthantMonotone.nonnegOrthant ι ∧ ∑ k : ι, pStar k ≤ pMax := by
    have hmem : pStar ∈ feasibleSet (dlConstraintMatrix ι) pMax := hsol.1.1
    rwa [← dlFeasibleSet_eq_feasibleSet_allOnes pMax] at hmem
  have hp₀_feas : p₀ ∈ feasibleSet (dlConstraintMatrix ι) pMax := by
    rw [← dlFeasibleSet_eq_feasibleSet_allOnes pMax]
    exact ⟨hp₀_nn, hp₀_sum⟩
  have hmin_p₀ : minUtility b C (fun _ ↦ σ) p₀ = 1 := by
    rw [minUtility_def]
    have hconst : userUtility b C (fun _ ↦ σ) p₀ = fun _ ↦ (1 : ℝ) := by
      funext k
      rw [← weighted_sinrDL_eq_userUtility hInt hInt2 ω σ p₀ k]
      exact inv_mul_cancel₀ (hω k).ne'
    rw [hconst, Finset.inf'_const]
  have htStar_ge : 1 ≤ tStar := by
    calc (1 : ℝ) = minUtility b C (fun _ ↦ σ) p₀ := hmin_p₀.symm
      _ ≤ minUtility b C (fun _ ↦ σ) pStar := hsol.1.2 p₀ hp₀_feas
      _ = tStar := hsol.2.1
  have hutil_star : ∀ k : ι, (ω k)⁻¹ * sinrDL μ h v σ pStar k = tStar := fun k ↦ by
    rw [weighted_sinrDL_eq_userUtility hInt hInt2 ω σ pStar k]
    exact hsol.2.2 k
  have htStar_le : tStar ≤ 1 := by
    by_contra hgt
    push Not at hgt
    refine hbdry pStar hpStar_mem.1 hpStar_mem.2 fun k ↦ ?_
    have hsinr_lt : ω k < sinrDL μ h v σ pStar k := by
      have hk := hutil_star k
      have hmul : ω k * tStar = sinrDL μ h v σ pStar k := by
        rw [← hk, ← mul_assoc, mul_inv_cancel₀ (hω k).ne', one_mul]
      nlinarith [hω k]
    rw [rateDL_def, rateDL_def, logb_two_lt_iff (by linarith [hω k]) (by linarith [hω k])]
    linarith [hsinr_lt]
  have htStar_eq : tStar = 1 := le_antisymm htStar_le htStar_ge
  have hsinr_eq : ∀ k : ι, sinrDL μ h v σ pStar k = sinrDL μ h v σ p₀ k := fun k ↦ by
    have hk := hutil_star k
    rw [htStar_eq] at hk
    calc sinrDL μ h v σ pStar k
        = ω k * ((ω k)⁻¹ * sinrDL μ h v σ pStar k) := by
            rw [← mul_assoc, mul_inv_cancel₀ (hω k).ne', one_mul]
      _ = ω k * 1 := by rw [hk]
      _ = sinrDL μ h v σ p₀ k := mul_one _
  refine ⟨hω, htStar_eq, hpStar_mem.1, hpStar_mem.2, hsinr_eq, fun k ↦ ?_⟩
  rw [rateDL_def, rateDL_def, hsinr_eq k]

/-- Closed-form downlink max-min weighted SINR power control for a cellular network with per-AP
sum power constraints. -/
theorem cellular_dl_maxMin_closedForm {β : Type*} [Nonempty ι] [Fintype β] [Nonempty β]
    [DecidableEq β] (ap : ι → β) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h v : ι → Ω → EuclideanSpace ℂ α}
    (hInt : ∀ k, Integrable (channelInner (h k) (v k)) μ)
    (hInt2 : ∀ j k, Integrable (fun ω ↦ ‖channelInner (h j) (v k) ω‖ ^ 2) μ)
    (hd : ∀ k, 0 < desiredSignalVec μ h v k)
    {ω : ι → ℝ} (hω : ∀ k, 0 < ω k) {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax) :
    let A := cellularConstraintMatrix ap
    let b := weightedDesiredSignal ω (desiredSignalVec μ h v)
    let C := dlInterferenceMatrix μ h v
    let pStar := optimalPower A b C (fun _ ↦ σ) pMax
    let tStar := optimalUtility A b C (fun _ ↦ σ) pMax
    pStar ∈ OrthantMonotone.nonnegOrthant ι ∧
      (∀ l : β, ∑ k ∈ Finset.univ.filter (fun k ↦ ap k = l), pStar k ≤ pMax) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrDL μ h v σ pStar k) = tStar ∧
      ∀ p ∈ OrthantMonotone.nonnegOrthant ι,
        (∀ l : β, ∑ k ∈ Finset.univ.filter (fun k ↦ ap k = l), p k ≤ pMax) →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrDL μ h v σ p k) ≤ tStar := by
  have hA_nn : ∀ k l, 0 ≤ cellularConstraintMatrix ap k l := fun k l ↦ by
    rw [cellularConstraintMatrix_apply]; split_ifs <;> norm_num
  have hAssump : PowerConstraintAssumption (cellularConstraintMatrix ap) pMax :=
    (powerConstraintAssumption_iff_exists_pos_entry hA_nn hpMax).mpr fun k ↦
      ⟨ap k, by simp [cellularConstraintMatrix_apply]⟩
  have hb : ∀ k, 0 < weightedDesiredSignal ω (desiredSignalVec μ h v) k := fun k ↦
    mul_pos (inv_pos.mpr (hω k)) (hd k)
  have hC : ∀ i j, 0 ≤ dlInterferenceMatrix μ h v i j :=
    dlInterferenceMatrix_nonneg hInt hInt2
  have hsol := isP1Solution_optimalPower hA_nn hb hC (fun _ ↦ hσ) hpMax hAssump
  have hobj : ∀ p : ι → ℝ,
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (ω k)⁻¹ * sinrDL μ h v σ p k) =
        minUtility (weightedDesiredSignal ω (desiredSignalVec μ h v))
          (dlInterferenceMatrix μ h v) (fun _ ↦ σ) p := fun p ↦ by
    rw [minUtility_def]
    exact congrArg (Finset.univ.inf' Finset.univ_nonempty)
      (funext fun k ↦ weighted_sinrDL_eq_userUtility hInt hInt2 ω σ p k)
  have hmem := hsol.1.1
  rw [feasibleSet_cellularConstraintMatrix] at hmem
  refine ⟨hmem.1, hmem.2, ?_, fun p hp hperAP ↦ ?_⟩
  · rw [hobj]; exact hsol.2.1
  · rw [hobj, ← hsol.2.1]
    have hpS : p ∈ feasibleSet (cellularConstraintMatrix ap) pMax := by
      rw [feasibleSet_cellularConstraintMatrix]; exact ⟨hp, hperAP⟩
    exact hsol.1.2 p hpS

end DownlinkPowerControl

/-! ### 4. MMSE combiner Gram matrix invertibility and joint intended-domain witness -/

section MMSEAndWitnesses

/-- Positive definiteness of the regularized MMSE Gram matrix `H * Hᴴ + S + (σ / pMax) • I`
for a complex matrix `H`, positive semidefinite covariance `S`, and positive scalars `σ`, `pMax`.
-/
theorem posDef_mmseGram {α ι : Type*} [Finite α] [DecidableEq α] [Fintype ι]
    (H : Matrix α ι ℂ) {S : Matrix α α ℂ} (hS : S.PosSemidef)
    {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax) :
    (H * Hᴴ + S + ((σ / pMax : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosDef := by
  have hH_psd : (H * Hᴴ).PosSemidef := by
    have heq : H * Hᴴ = (Hᴴ)ᴴ * Hᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self Hᴴ
  have hdiag_pd : (((σ / pMax : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosDef := by
    have heq : ((σ / pMax : ℝ) : ℂ) • (1 : Matrix α α ℂ) =
        Matrix.diagonal (fun _ : α ↦ ((σ / pMax : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    exact Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr (div_pos hσ hpMax)
  exact Matrix.PosDef.posSemidef_add (hH_psd.add hS) hdiag_pd

/-- Invertibility of the regularized MMSE Gram matrix `H * Hᴴ + S + (σ / pMax) • I`. -/
theorem isUnit_mmseGram {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (H : Matrix α ι ℂ) {S : Matrix α α ℂ} (hS : S.PosSemidef)
    {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax) :
    IsUnit (H * Hᴴ + S + ((σ / pMax : ℝ) : ℂ) • (1 : Matrix α α ℂ)) :=
  (posDef_mmseGram H hS hσ hpMax).isUnit

/-- Joint intended-domain non-vacuity witness: a genuine 2-user, 2-antenna random-fading
cell-free MIMO probability space (`Bool` equipped with uniform probability measure
`(1 / 2) • Measure.count`) satisfying full second-moment integrability, strictly positive fading
variance (`Var = 1`), strictly positive cross-user interference (`G_{0,1} = G_{1,0} = 1`), and
strictly positive spectral radius `ρ(M) = 2 / 9 > 0`, jointly witnessing the uplink, downlink,
cellular downlink, MMSE Gram invertibility, and utility upper-bound/asymptotic theorems. -/
theorem exists_cellFree_fading_joint_witness_finTwo :
    let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let h : Fin 2 → Bool → EuclideanSpace ℂ (Fin 2) := fun k b ↦
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm (match k, b with
        | ⟨0, _⟩, false => ![2, 1]
        | ⟨0, _⟩, true => ![4, 1]
        | ⟨1, _⟩, false => ![1, 2]
        | ⟨1, _⟩, true => ![1, 4])
    let v : Fin 2 → Bool → EuclideanSpace ℂ (Fin 2) := fun k _ ↦
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm (match k with
        | ⟨0, _⟩ => ![1, 0]
        | ⟨1, _⟩ => ![0, 1])
    let bVec := weightedDesiredSignal (fun _ : Fin 2 ↦ (1 : ℝ)) (desiredSignalVec μ h v)
    let C := ulInterferenceMatrix μ h v
    let C_dl := dlInterferenceMatrix μ h v
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a k ↦ h k false a
    IsProbabilityMeasure μ ∧
      (∀ k, Integrable (channelInner (h k) (v k)) μ) ∧
      (∀ j k, Integrable (fun b ↦ ‖channelInner (h j) (v k) b‖ ^ 2) μ) ∧
      (∀ k, complexVariance μ (channelInner (h k) (v k)) = 1) ∧
      (∀ k, desiredSignalVec μ h v k = 9) ∧
      channelGainMatrix μ h v 0 1 = 1 ∧
      channelGainMatrix μ h v 1 0 = 1 ∧
      (scaledMatrix bVec C).perronRoot = 2 / 9 ∧
      (scaledMatrix bVec C_dl).perronRoot = 2 / 9 ∧
      (∀ pMax : ℝ, 0 < pMax →
        (let pUL := optimalPower (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax
         let tUL := optimalUtility (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax
         pUL ∈ OrthantMonotone.nonnegOrthant (Fin 2) ∧ ‖pUL‖ ≤ pMax ∧
           Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (1 : ℝ)⁻¹ * sinrUL μ h v 1 pUL k) =
             tUL ∧
           ∀ p ∈ OrthantMonotone.nonnegOrthant (Fin 2), ‖p‖ ≤ pMax →
             Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (1 : ℝ)⁻¹ * sinrUL μ h v 1 p k) ≤
               tUL) ∧
        (let pDL := optimalPower (dlConstraintMatrix (Fin 2)) bVec C_dl (fun _ ↦ 1) pMax
         let tDL := optimalUtility (dlConstraintMatrix (Fin 2)) bVec C_dl (fun _ ↦ 1) pMax
         tDL = ((augmentedMatrix (dlConstraintMatrix (Fin 2)) bVec C_dl
           (fun _ ↦ 1) pMax 0).perronRoot)⁻¹ ∧
           pDL ∈ OrthantMonotone.nonnegOrthant (Fin 2) ∧ ∑ k : Fin 2, pDL k ≤ pMax ∧
           Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (1 : ℝ)⁻¹ * sinrDL μ h v 1 pDL k) =
             tDL ∧
           ∀ p ∈ OrthantMonotone.nonnegOrthant (Fin 2), ∑ k : Fin 2, p k ≤ pMax →
             Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (1 : ℝ)⁻¹ * sinrDL μ h v 1 p k) ≤
               tDL) ∧
        (let pCell := optimalPower (cellularConstraintMatrix (id : Fin 2 → Fin 2))
           bVec C_dl (fun _ ↦ 1) pMax
         let tCell := optimalUtility (cellularConstraintMatrix (id : Fin 2 → Fin 2))
           bVec C_dl (fun _ ↦ 1) pMax
         pCell ∈ OrthantMonotone.nonnegOrthant (Fin 2) ∧
           (∀ l : Fin 2, ∑ k ∈ Finset.univ.filter (fun k ↦ id k = l), pCell k ≤ pMax) ∧
           Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (1 : ℝ)⁻¹ * sinrDL μ h v 1 pCell k) =
             tCell ∧
           ∀ p ∈ OrthantMonotone.nonnegOrthant (Fin 2),
             (∀ l : Fin 2, ∑ k ∈ Finset.univ.filter (fun k ↦ id k = l), p k ≤ pMax) →
             Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (1 : ℝ)⁻¹ * sinrDL μ h v 1 p k) ≤
               tCell) ∧
        IsUnit (H₀ * H₀ᴴ + (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((1 / pMax : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (let h1_nn : ∀ i j : Fin 2, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦ by
         by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
       (∀ pMax : ℝ, 0 < pMax →
         optimalUtility (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax ≤
           utilityUpperBound (1 : Matrix (Fin 2) (Fin 2) ℝ) h1_nn bVec C (fun _ ↦ 1) pMax) ∧
       Filter.Tendsto
         (fun pMax ↦ optimalUtility (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax /
           utilityUpperBound (1 : Matrix (Fin 2) (Fin 2) ℝ) h1_nn bVec C (fun _ ↦ 1) pMax)
         (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) ∧
       Filter.Tendsto
         (fun pMax ↦
           utilityUpperBound (1 : Matrix (Fin 2) (Fin 2) ℝ) h1_nn bVec C (fun _ ↦ 1) pMax -
             optimalUtility (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax)
         (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
       Filter.Tendsto
         (fun pMax ↦ optimalUtility (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax)
         Filter.atTop (nhds ((scaledMatrix bVec C).perronRoot)⁻¹) ∧
       Filter.Tendsto
         (fun pMax ↦ optimalUtility (1 : Matrix (Fin 2) (Fin 2) ℝ) bVec C (fun _ ↦ 1) pMax /
           utilityUpperBound (1 : Matrix (Fin 2) (Fin 2) ℝ) h1_nn bVec C (fun _ ↦ 1) pMax)
         Filter.atTop (nhds 1)) := by
  intro μ h v bVec C C_dl H₀
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hcard : Measure.count (Set.univ : Set Bool) = 2 := by
      rw [Measure.count_apply_finite _ (Set.toFinite _)]
      simp
    simp only [μ, smul_apply, smul_eq_mul, hcard]
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have hInt : ∀ k : Fin 2, Integrable (channelInner (h k) (v k)) μ := fun k ↦
    (Integrable.of_finite (μ := Measure.count)).smul_measure (by norm_num)
  have hInt2 : ∀ j k : Fin 2, Integrable (fun b ↦ ‖channelInner (h j) (v k) b‖ ^ 2) μ :=
    fun j k ↦ (Integrable.of_finite (μ := Measure.count)).smul_measure (by norm_num)
  have hint_C : ∀ f : Bool → ℂ, ∫ b, f b ∂μ = (1 / 2 : ℝ) • (f false + f true) := fun f ↦ by
    simp only [μ]
    rw [integral_smul_measure, integral_fintype Integrable.of_finite]
    simp [add_comm]
  have hint_R : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 / 2 : ℝ) * (f false + f true) := fun f ↦ by
    simp only [μ]
    rw [integral_smul_measure, integral_fintype Integrable.of_finite]
    simp [add_comm]
  have hinner00 : ∀ b : Bool, channelInner (h 0) (v 0) b = if b then 4 else 2 := fun b ↦ by
    cases b <;> rw [channelInner_eq_sum, Fin.sum_univ_two] <;> simp [h, v, map_ofNat]
  have hinner11 : ∀ b : Bool, channelInner (h 1) (v 1) b = if b then 4 else 2 := fun b ↦ by
    cases b <;> rw [channelInner_eq_sum, Fin.sum_univ_two] <;> simp [h, v, map_ofNat]
  have hinner01 : ∀ b : Bool, channelInner (h 0) (v 1) b = 1 := fun b ↦ by
    cases b <;> rw [channelInner_eq_sum, Fin.sum_univ_two] <;> simp [h, v]
  have hinner10 : ∀ b : Bool, channelInner (h 1) (v 0) b = 1 := fun b ↦ by
    cases b <;> rw [channelInner_eq_sum, Fin.sum_univ_two] <;> simp [h, v]
  have hexp0 : complexExpectation μ (channelInner (h 0) (v 0)) = 3 := by
    rw [complexExpectation_def, hint_C]
    simp [hinner00]; norm_num
  have hexp1 : complexExpectation μ (channelInner (h 1) (v 1)) = 3 := by
    rw [complexExpectation_def, hint_C]
    simp [hinner11]; norm_num
  have hexp : ∀ k : Fin 2, complexExpectation μ (channelInner (h k) (v k)) = 3 := fun k ↦ by
    fin_cases k
    · exact hexp0
    · exact hexp1
  have hd_eq : ∀ k : Fin 2, desiredSignalVec μ h v k = 9 := fun k ↦ by
    rw [desiredSignalVec_apply, hexp k]
    norm_num
  have hvar0 : complexVariance μ (channelInner (h 0) (v 0)) = 1 := by
    rw [complexVariance_def, hexp0, hint_R]
    simp [hinner00]; norm_num
  have hvar1 : complexVariance μ (channelInner (h 1) (v 1)) = 1 := by
    rw [complexVariance_def, hexp1, hint_R]
    simp [hinner11]; norm_num
  have hvar_eq : ∀ k : Fin 2, complexVariance μ (channelInner (h k) (v k)) = 1 := fun k ↦ by
    fin_cases k
    · exact hvar0
    · exact hvar1
  have hG00 : channelGainMatrix μ h v 0 0 = 10 := by
    rw [channelGainMatrix_apply, hint_R]; simp [hinner00]; norm_num
  have hG01 : channelGainMatrix μ h v 0 1 = 1 := by
    rw [channelGainMatrix_apply, hint_R]; simp [hinner01]; norm_num
  have hG10 : channelGainMatrix μ h v 1 0 = 1 := by
    rw [channelGainMatrix_apply, hint_R]; simp [hinner10]; norm_num
  have hG11 : channelGainMatrix μ h v 1 1 = 10 := by
    rw [channelGainMatrix_apply, hint_R]; simp [hinner11]; norm_num
  have hG_eq : ∀ j k : Fin 2, channelGainMatrix μ h v j k = if j = k then 10 else 1 := by
    intro j k
    fin_cases j <;> fin_cases k
    · exact hG00
    · exact hG01
    · exact hG10
    · exact hG11
  have hC_eq : ∀ j k : Fin 2, C j k = 1 := fun j k ↦ by
    dsimp [C]
    rw [ulInterferenceMatrix_def, Matrix.sub_apply, hG_eq j k, desiredSignalDiag_def]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.diagonal_apply_eq, hd_eq j]
      norm_num
    · simp [hjk]
  have hCdl_eq_C : C_dl = C := by
    ext j k
    dsimp [C_dl, C]
    rw [dlInterferenceMatrix_def, ulInterferenceMatrix_def, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.transpose_apply, hG_eq k j, hG_eq j k]
    simp [eq_comm]
  have hb_eq : ∀ k : Fin 2, bVec k = 9 := fun k ↦ by
    change weightedDesiredSignal (fun _ : Fin 2 ↦ (1 : ℝ)) (desiredSignalVec μ h v) k = 9
    rw [weightedDesiredSignal_apply, hd_eq k]
    norm_num
  have hM_eq : ∀ i j : Fin 2, scaledMatrix bVec C i j = 1 / 9 := fun i j ↦ by
    rw [scaledMatrix_apply, hb_eq i, hC_eq j i]
    norm_num
  have hM_nn : ∀ i j : Fin 2, 0 ≤ scaledMatrix bVec C i j := fun i j ↦ by
    rw [hM_eq i j]; norm_num
  have hMeig : scaledMatrix bVec C *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (2 / 9 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_eq, mul_one, Pi.smul_apply,
      smul_eq_mul]
    norm_num
  have hρ_eq : (scaledMatrix bVec C).perronRoot = 2 / 9 :=
    perronRoot_eq_of_mulVec_eq hM_nn (fun _ ↦ zero_lt_one) hMeig
  have hρdl_eq : (scaledMatrix bVec C_dl).perronRoot = 2 / 9 := by
    rw [hCdl_eq_C, hρ_eq]
  have h1_nn : ∀ i j : Fin 2, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hAssump : PowerConstraintAssumption (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
    (powerConstraintAssumption_iff_exists_pos_entry h1_nn zero_lt_one).mpr fun k ↦ ⟨k, by simp⟩
  have hd_pos : ∀ k : Fin 2, 0 < desiredSignalVec μ h v k := fun k ↦ by rw [hd_eq k]; norm_num
  have hb_pos : ∀ k : Fin 2, 0 < bVec k := fun k ↦ by rw [hb_eq k]; norm_num
  have hC_nn : ∀ i j : Fin 2, 0 ≤ C i j := fun i j ↦ by rw [hC_eq i j]; norm_num
  have hω_pos : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hS_psd : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := Matrix.PosSemidef.one
  let _ : IsProbabilityMeasure μ := hprob
  refine ⟨hprob, hInt, hInt2, hvar_eq, hd_eq, hG01, hG10, hρ_eq, hρdl_eq, ?_, ?_⟩
  · intro pMax hpMax
    exact ⟨ul_maxMin_closedForm hInt hInt2 hd_pos (ω := fun _ ↦ 1) hω_pos zero_lt_one hpMax,
      dl_maxMin_closedForm hInt hInt2 hd_pos (ω := fun _ ↦ 1) hω_pos zero_lt_one hpMax,
      cellular_dl_maxMin_closedForm (id : Fin 2 → Fin 2) hInt hInt2 hd_pos
        (ω := fun _ ↦ 1) hω_pos zero_lt_one hpMax,
      isUnit_mmseGram H₀ hS_psd zero_lt_one hpMax⟩
  · exact corollary_maxminbound h1_nn hAssump hb_pos hC_nn (fun _ ↦ zero_lt_one)
      (by rw [hρ_eq]; norm_num)

end MMSEAndWitnesses

end Papers.arxiv_2205_00429
