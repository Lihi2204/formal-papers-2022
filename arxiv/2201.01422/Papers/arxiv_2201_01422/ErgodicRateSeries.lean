module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.SystemModel
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.Probability.Density.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Ergodic Communication Rate Definitions, Closed-Form Expressions, and Series Expansions

Formalization in Lean 4 under standard Lean axioms of the ergodic communication rate (ECR)
definitions, integrability, nonnegativity, closed-form cell-edge ergodic rate, combined NOMA group
channel-gain density and power-series expansion, and convergent infinite-series representations for
the group and near-user ergodic communication rates from Ouyang, Liu, and Yang, "On the Performance
of Uplink ISAC Systems" (`arXiv:2201.01422v2`).

## Main declarations
- **Ergodic communication rates**: `ergodicRateNear`, `ergodicRateEdge`, `ergodicRateGroup`,
  `ergodicSumRate`, integrability (`integrable_rateNear`, `integrable_rateEdge`,
  `integrable_rateGroup`), nonnegativity (`ergodicRateNear_nonneg`, `ergodicRateEdge_nonneg`,
  `ergodicRateGroup_nonneg`), and sum-rate additivity (`ergodicRateGroup_eq_add`).
- **Combined group channel-gain law**: `groupGainPDF`, `groupGainTerm`, `groupGainLaw`,
  `hasLaw_groupGain`, `integral_groupGainLaw_eq_Ioi`, `hasSum_integral_groupGainTerm_mul`.
- **Closed-form and series expressions**: `ergodicRateEdgeFormula`, `ergodicRateEdge_eq`,
  `ergodicRateGroupSeriesTerm`, `ergodicRateGroupApprox`, `hasSum_ergodicRateGroup`,
  `tendsto_ergodicRateGroupApprox_atTop`, `ergodicRateGroup_eq_tsum`, `ergodicRateNearApprox`,
  `tendsto_ergodicRateNearApprox_atTop`.

## Source correspondence
- Section III-C (`\label{Theorem_CR_ER}`): exact cell-edge rate (repaired eq. (7a)) and group and
  near-user series expansions (eq. (7b)–(7c)).

## Formalization notes
- Eq. (7a): `Manuscript.tex` prints $-e^{1/(\beta_k \rho)} \mathrm{Ei}(-1/(\alpha_{k'} \rho))
  \log_2 e$ with an undefined $\beta_k$ in place of $\alpha_{k'}$; repaired in `ergodicRateEdge_eq`
  (see `counterexample_eq_7a_beta` in `Papers.arxiv-2201.01422.ErgodicRate`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. Measurability, Integrability, and Ergodic Rate Definitions -/

section ErgodicRateDefinitions

open TauCeti.Probability

private lemma measurable_matrix_inv_er {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun A : Matrix n n ℂ ↦ A⁻¹) := by
  rw [show (fun A : Matrix n n ℂ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate from
    funext fun A ↦ by ext i j; rw [Matrix.inv_def]; by_cases h : A.det = 0 <;> simp [h]]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private lemma measurable_matrix_mul_er {m n k : Type*} [Fintype n] {α : Type*} [MeasurableSpace α]
    {f : α → Matrix m n ℂ} {g : α → Matrix n k ℂ}
    (hf : ∀ i j, Measurable fun a ↦ f a i j) (hg : ∀ i j, Measurable fun a ↦ g a i j) :
    ∀ i j, Measurable fun a ↦ (f a * g a) i j := fun i j ↦ by
  simp only [Matrix.mul_apply]; exact Finset.measurable_sum _ fun r _ ↦ (hf i r).mul (hg r j)

private lemma measurable_vecNorm_er {N : ℕ} : Measurable (vecNorm (N := N)) := by
  rw [show (vecNorm (N := N)) = fun v ↦ Real.sqrt (star v ⬝ᵥ v).re from funext vecNorm_def]
  exact (Real.continuous_sqrt.comp (Complex.continuous_re.comp
    (by simp only [dotProduct]; fun_prop))).measurable

private lemma measurable_zfCombiner_er {N K : ℕ} (k : Fin K) :
    Measurable (fun H : ChannelSpace N K ↦ zfCombiner (channelMat H) k) := by
  have hsub : ∀ n j,
      Measurable (fun H : ChannelSpace N K ↦ subChannelMatrix (channelMat H) k n j) := fun n j ↦ by
    simp only [subChannelMatrix_def, Matrix.submatrix_apply, id_eq, channelMat_apply]
    exact (measurable_pi_apply n).comp (measurable_pi_apply (subChannelCol k j))
  have hgram : Measurable (fun H : ChannelSpace N K ↦
      (subChannelMatrix (channelMat H) k)ᴴ * subChannelMatrix (channelMat H) k) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_matrix_mul_er (fun r s ↦ continuous_star.measurable.comp (hsub s r)) hsub i j
  have hinv : ∀ i j, Measurable (fun H : ChannelSpace N K ↦
      ((subChannelMatrix (channelMat H) k)ᴴ * subChannelMatrix (channelMat H) k)⁻¹ i j) :=
    fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_matrix_inv_er.comp hgram))
  have hraw : Measurable (fun H : ChannelSpace N K ↦ zfRawVector (channelMat H) k) := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    simp only [zfRawVector_def, zfPseudoInv_def]
    exact measurable_matrix_mul_er hsub hinv n (nearSubIdx k)
  refine measurable_pi_iff.mpr fun n ↦ ?_
  simp only [zfCombiner_def, Pi.smul_apply, smul_eq_mul]
  exact continuous_mul.measurable.comp
    ((measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      (measurable_vecNorm_er.comp hraw))).prodMk ((measurable_pi_apply n).comp hraw))

private lemma measurable_gain_col_er {N K : ℕ} (k : Fin K) (m : Fin (2 * K)) :
    Measurable (fun H : ChannelSpace N K ↦
      ‖star (zfCombiner (channelMat H) k) ⬝ᵥ (fun n ↦ H m n)‖ ^ 2) :=
  (continuous_norm.measurable.comp (by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun n _ ↦ (continuous_star.measurable.comp
      ((measurable_pi_apply n).comp (measurable_zfCombiner_er k))).mul
      ((measurable_pi_apply n).comp (measurable_pi_apply m)))).pow_const 2

/-- Measurability of the near-user post-combining channel gain `nearGain (channelMat H) k` on
`ChannelSpace N K`. -/
theorem measurable_nearGain_channel {N K : ℕ} (k : Fin K) :
    Measurable (fun H : ChannelSpace N K ↦ nearGain (channelMat H) k) := by
  simp only [nearGain_def, nearChannel_def, channelMat_apply]
  exact measurable_gain_col_er k (nearIdx k)

/-- Measurability of the cell-edge post-combining channel gain `edgeGain (channelMat H) k` on
`ChannelSpace N K`. -/
theorem measurable_edgeGain_channel {N K : ℕ} (k : Fin K) :
    Measurable (fun H : ChannelSpace N K ↦ edgeGain (channelMat H) k) := by
  simp only [edgeGain_def, edgeChannel_def, channelMat_apply]
  exact measurable_gain_col_er k (edgeIdx k)

private lemma vecNorm_zfCombiner_sq_le_one_er {N K : ℕ}
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : vecNorm (zfCombiner H k) ^ 2 ≤ 1 := by
  rw [vecNorm_sq, zfCombiner_def]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vecNorm_nonneg _), mul_pow, ← Finset.mul_sum, ← vecNorm_sq]
  by_cases h0 : vecNorm (zfRawVector H k) = 0
  · simp [h0]
  · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]

private lemma norm_dotProduct_zfCombiner_sq_le_er {N K : ℕ}
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) (v : Fin N → ℂ) :
    ‖star (zfCombiner H k) ⬝ᵥ v‖ ^ 2 ≤ ∑ n : Fin N, ‖v n‖ ^ 2 := by
  have h1 : ‖star (zfCombiner H k) ⬝ᵥ v‖ ≤ ∑ n : Fin N, ‖zfCombiner H k n‖ * ‖v n‖ :=
    (norm_sum_le Finset.univ (fun n ↦ star (zfCombiner H k) n * v n)).trans_eq
      (Finset.sum_congr rfl fun n _ ↦ by rw [Pi.star_apply, norm_mul, norm_star])
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖zfCombiner H k n‖) (fun n ↦ ‖v n‖))
  rw [← vecNorm_sq] at hcs
  exact hcs.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (vecNorm_zfCombiner_sq_le_one_er H k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma integrable_sum_norm_sq_isac {N M L K : ℕ} (pc : ℝ) (m : Fin (2 * K)) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦ ∑ n : Fin N, ‖ω.1 m n‖ ^ 2)
      (isacMeasure N M L K pc) := by
  let μvec := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
  have hmp : MeasurePreserving (fun ω : ISACSampleSpace N M L K ↦ ω.1 m)
      (isacMeasure N M L K pc) μvec := by
    have h1 : MeasurePreserving (Prod.fst : ISACSampleSpace N M L K → ChannelSpace N K)
        (isacMeasure N M L K pc) (channelMeasure N K) := by
      rw [isacMeasure_def]; exact MeasureTheory.measurePreserving_fst
    have h2 : MeasurePreserving (fun H : ChannelSpace N K ↦ H m) (channelMeasure N K) μvec := by
      rw [channelMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin (2 * K) ↦ μvec) m
    exact h2.comp h1
  have hm_sum : Measurable (fun z : Fin N → ℂ ↦ ∑ n : Fin N, ‖z n‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun n _ ↦
      (continuous_norm.measurable.comp (measurable_pi_apply n)).pow_const 2
  have hint : Integrable (fun z : Fin N → ℂ ↦ ∑ n : Fin N, ‖z n‖ ^ 2) μvec :=
    integrable_finsetSum Finset.univ fun n _ ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
          (1 : Matrix (Fin N) (Fin N) ℂ) n
  exact (integrable_map_measure hm_sum.aestronglyMeasurable hmp.measurable.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)

/-- Bochner integrability of `nearGain (channelMat ω.1) k` under `isacMeasure N M L K pc`. -/
theorem integrable_nearGain_isac {N M L K : ℕ} (pc : ℝ) (k : Fin K) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦ nearGain (channelMat ω.1) k)
      (isacMeasure N M L K pc) :=
  (integrable_sum_norm_sq_isac pc (nearIdx k)).mono'
    ((measurable_nearGain_channel k).comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (nearGain_nonneg _ _), nearGain_def]
      simpa only [nearChannel_def, channelMat_apply] using
        norm_dotProduct_zfCombiner_sq_le_er (channelMat ω.1) k (nearChannel (channelMat ω.1) k))

/-- Bochner integrability of `edgeGain (channelMat ω.1) k` under `isacMeasure N M L K pc`. -/
theorem integrable_edgeGain_isac {N M L K : ℕ} (pc : ℝ) (k : Fin K) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦ edgeGain (channelMat ω.1) k)
      (isacMeasure N M L K pc) :=
  (integrable_sum_norm_sq_isac pc (edgeIdx k)).mono'
    ((measurable_edgeGain_channel k).comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (edgeGain_nonneg _ _), edgeGain_def]
      simpa only [edgeChannel_def, channelMat_apply] using
        norm_dotProduct_zfCombiner_sq_le_er (channelMat ω.1) k (edgeChannel (channelMat ω.1) k))

private lemma logb_two_one_add_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.logb 2 (1 + u) :=
  Real.logb_nonneg one_lt_two (by linarith)

private lemma logb_two_one_add_le_div_log {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (1 + u) ≤ u / Real.log 2 := by
  rw [← Real.log_div_log]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)])
    (Real.log_pos one_lt_two).le

/-- Ergodic communication rate `𝔼[R_{k,i}]` of the `k`-th near user at symbol `i`. -/
def ergodicRateNear (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L) : ℝ :=
  ∫ ω, rateNear α α' R_T S pc (channelMat ω.1) k i ∂isacMeasure N M L K pc

/-- Unfolding lemma for `ergodicRateNear`. -/
theorem ergodicRateNear_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K)
    (i : Fin L) :
    ergodicRateNear N α α' R_T S pc k i =
      ∫ ω, rateNear α α' R_T S pc (channelMat ω.1) k i ∂isacMeasure N M L K pc := by rfl

/-- Ergodic communication rate `𝔼[R_{k',i}]` of the `k`-th cell-edge user at symbol `i`. -/
def ergodicRateEdge (N : ℕ) {M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L) : ℝ :=
  ∫ ω, rateEdge α' R_T S pc (channelMat ω.1) k i ∂isacMeasure N M L K pc

/-- Unfolding lemma for `ergodicRateEdge`. -/
theorem ergodicRateEdge_def (N : ℕ) {M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L) :
    ergodicRateEdge N α' R_T S pc k i =
      ∫ ω, rateEdge α' R_T S pc (channelMat ω.1) k i ∂isacMeasure N M L K pc := by rfl

/-- Ergodic group communication rate `𝔼[R_{g,k,i}]` of the `k`-th NOMA user pair at symbol `i`. -/
def ergodicRateGroup (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L) : ℝ :=
  ∫ ω, rateGroup α α' R_T S pc (channelMat ω.1) k i ∂isacMeasure N M L K pc

/-- Unfolding lemma for `ergodicRateGroup`. -/
theorem ergodicRateGroup_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K)
    (i : Fin L) :
    ergodicRateGroup N α α' R_T S pc k i =
      ∫ ω, rateGroup α α' R_T S pc (channelMat ω.1) k i ∂isacMeasure N M L K pc := by rfl

/-- Ergodic sum communication rate `∑_k R̄_{g,k,i}` across all `K` user groups at symbol `i`. -/
def ergodicSumRate (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (i : Fin L) : ℝ :=
  ∑ k : Fin K, ergodicRateGroup N α α' R_T S pc k i

/-- Unfolding lemma for `ergodicSumRate`. -/
theorem ergodicSumRate_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (i : Fin L) :
    ergodicSumRate N α α' R_T S pc i = ∑ k : Fin K, ergodicRateGroup N α α' R_T S pc k i := by rfl

/-- Bochner integrability of the near-user rate `rateNear` under `isacMeasure N M L K pc`. -/
theorem integrable_rateNear {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      rateNear α α' R_T S pc (channelMat ω.1) k i) (isacMeasure N M L K pc) := by
  have hmeas : Measurable (fun ω : ISACSampleSpace N M L K ↦
      rateNear α α' R_T S pc (channelMat ω.1) k i) := by
    simp_rw [rateNear_def, sinrNear_def, ← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add
      ((measurable_const.mul ((measurable_nearGain_channel k).comp measurable_fst)).div
        ((measurable_const.mul ((measurable_edgeGain_channel k).comp measurable_fst)).add
          measurable_const)))).div_const _
  refine ((integrable_nearGain_isac pc k).const_mul (α k * pc / Real.log 2)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hden : 1 ≤ α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R_T S i := by
    linarith [one_le_sigmaSq R_T S i,
      mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg (channelMat ω.1) k)]
  have hsinr_nn : 0 ≤ sinrNear α α' R_T S pc (channelMat ω.1) k i := by
    rw [sinrNear_def]
    exact div_nonneg (mul_nonneg (mul_nonneg hα hpc) (nearGain_nonneg _ _))
      (zero_le_one.trans hden)
  have hsinr_le : sinrNear α α' R_T S pc (channelMat ω.1) k i ≤
      α k * pc * nearGain (channelMat ω.1) k := by
    rw [sinrNear_def]
    exact div_le_self (mul_nonneg (mul_nonneg hα hpc) (nearGain_nonneg _ _)) hden
  rw [rateNear_def, Real.norm_of_nonneg (logb_two_one_add_nonneg hsinr_nn)]
  calc Real.logb 2 (1 + sinrNear α α' R_T S pc (channelMat ω.1) k i)
      ≤ sinrNear α α' R_T S pc (channelMat ω.1) k i / Real.log 2 :=
        logb_two_one_add_le_div_log hsinr_nn
    _ ≤ (α k * pc * nearGain (channelMat ω.1) k) / Real.log 2 :=
        div_le_div_of_nonneg_right hsinr_le (Real.log_pos one_lt_two).le
    _ = α k * pc / Real.log 2 * nearGain (channelMat ω.1) k := by ring

/-- Bochner integrability of the cell-edge user rate `rateEdge` under `isacMeasure N M L K pc`. -/
theorem integrable_rateEdge {N M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      rateEdge α' R_T S pc (channelMat ω.1) k i) (isacMeasure N M L K pc) := by
  have hmeas : Measurable (fun ω : ISACSampleSpace N M L K ↦
      rateEdge α' R_T S pc (channelMat ω.1) k i) := by
    simp_rw [rateEdge_def, sinrEdge_def, ← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add
      ((measurable_const.mul ((measurable_edgeGain_channel k).comp measurable_fst)).div_const
        _))).div_const _
  refine ((integrable_edgeGain_isac pc k).const_mul (α' k * pc / Real.log 2)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hsinr_nn : 0 ≤ sinrEdge α' R_T S pc (channelMat ω.1) k i := by
    rw [sinrEdge_def]
    exact div_nonneg (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg _ _))
      (sigmaSq_pos R_T S i).le
  have hsinr_le : sinrEdge α' R_T S pc (channelMat ω.1) k i ≤
      α' k * pc * edgeGain (channelMat ω.1) k := by
    rw [sinrEdge_def]
    exact div_le_self (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg _ _))
      (one_le_sigmaSq R_T S i)
  rw [rateEdge_def, Real.norm_of_nonneg (logb_two_one_add_nonneg hsinr_nn)]
  calc Real.logb 2 (1 + sinrEdge α' R_T S pc (channelMat ω.1) k i)
      ≤ sinrEdge α' R_T S pc (channelMat ω.1) k i / Real.log 2 :=
        logb_two_one_add_le_div_log hsinr_nn
    _ ≤ (α' k * pc * edgeGain (channelMat ω.1) k) / Real.log 2 :=
        div_le_div_of_nonneg_right hsinr_le (Real.log_pos one_lt_two).le
    _ = α' k * pc / Real.log 2 * edgeGain (channelMat ω.1) k := by ring

/-- Bochner integrability of the group rate `rateGroup` under `isacMeasure N M L K pc`. -/
theorem integrable_rateGroup {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      rateGroup α α' R_T S pc (channelMat ω.1) k i) (isacMeasure N M L K pc) := by
  have heq : (fun ω : ISACSampleSpace N M L K ↦ rateGroup α α' R_T S pc (channelMat ω.1) k i) =
      fun ω ↦ rateNear α α' R_T S pc (channelMat ω.1) k i +
        rateEdge α' R_T S pc (channelMat ω.1) k i :=
    funext fun ω ↦ rateGroup_eq_rateNear_add_rateEdge α α' R_T S pc (channelMat ω.1) k i hα hα' hpc
  rw [heq]
  exact (integrable_rateNear α α' R_T S pc k i hα hα' hpc).add
    (integrable_rateEdge α' R_T S pc k i hα' hpc)

/-- Nonnegativity of `ergodicRateNear` for nonnegative power and SNR parameters. -/
theorem ergodicRateNear_nonneg {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    0 ≤ ergodicRateNear N α α' R_T S pc k i := by
  rw [ergodicRateNear_def]
  refine integral_nonneg fun ω ↦ ?_
  rw [rateNear_def]
  refine logb_two_one_add_nonneg ?_
  rw [sinrNear_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hα hpc) (nearGain_nonneg _ _))
    (add_nonneg (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg _ _))
      (sigmaSq_pos R_T S i).le)

/-- Nonnegativity of `ergodicRateEdge` for nonnegative power and SNR parameters. -/
theorem ergodicRateEdge_nonneg {N M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    0 ≤ ergodicRateEdge N α' R_T S pc k i := by
  rw [ergodicRateEdge_def]
  refine integral_nonneg fun ω ↦ ?_
  rw [rateEdge_def]
  refine logb_two_one_add_nonneg ?_
  rw [sinrEdge_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg _ _))
    (sigmaSq_pos R_T S i).le

/-- Additivity of the ergodic group communication rate: `R̄_{g,k,i} = R̄_{k,i} + R̄_{k',i}`. -/
theorem ergodicRateGroup_eq_add {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    ergodicRateGroup N α α' R_T S pc k i =
      ergodicRateNear N α α' R_T S pc k i + ergodicRateEdge N α' R_T S pc k i := by
  rw [ergodicRateGroup_def, ergodicRateNear_def, ergodicRateEdge_def,
    ← integral_add (integrable_rateNear α α' R_T S pc k i hα hα' hpc)
      (integrable_rateEdge α' R_T S pc k i hα' hpc)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    rateGroup_eq_rateNear_add_rateEdge α α' R_T S pc (channelMat ω.1) k i hα hα' hpc)

/-- Nonnegativity of `ergodicRateGroup` for nonnegative power and SNR parameters. -/
theorem ergodicRateGroup_nonneg {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    0 ≤ ergodicRateGroup N α α' R_T S pc k i := by
  rw [ergodicRateGroup_eq_add α α' R_T S pc k i hα hα' hpc]
  exact add_nonneg (ergodicRateNear_nonneg α α' R_T S pc k i hα hα' hpc)
    (ergodicRateEdge_nonneg α' R_T S pc k i hα' hpc)

end ErgodicRateDefinitions

/-! ### 2. Closed-Form and Series Expressions for Ergodic Rates -/

section ClosedFormAndSeries

open TauCeti.Probability

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Ioi 0) := by
  have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (s := (k : ℝ) + 1) (c := 1) (a := 0) (by positivity) zero_lt_one le_rfl
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]

private lemma integral_Ioi_pow_mul_exp_neg (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (k.factorial : ℝ) := by
  have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul
    (s := (k : ℝ) + 1) (c := 1) (by positivity) zero_lt_one
  rw [one_rpow, one_mul, Real.Gamma_nat_eq_factorial] at h
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans h
  rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]

/-- Integrability of `t ^ k * Real.exp (-(c * t))` on `Set.Ioi 0` for `0 < c`. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-(c * t))) (Ioi 0) := by
  have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (s := (k : ℝ) + 1) (c := c) (a := 0) (by positivity) hc le_rfl
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma tendsto_exp_mul_expIntegralE1_add_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun y : ℝ ↦ a * Real.exp (-y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_atTop_nhds_zero.const_mul a
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have hy_inv : 0 < y + 1 / a := by positivity
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.expIntegralE1_pos hy_inv).le]
  calc Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)
      ≤ Real.exp (1 / a) * (Real.exp (-(y + 1 / a)) / (y + 1 / a)) :=
        mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div hy_inv) (Real.exp_nonneg _)
    _ = Real.exp (-y) / (y + 1 / a) := by
        rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-y) / (1 / a) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (one_div_pos.mpr ha) (by linarith)
    _ = a * Real.exp (-y) := by field_simp [ha.ne']

private lemma integral_Ioi_exp_neg_mul_log_one_add {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y) * Real.log (1 + a * y) =
      Real.exp (1 / a) * Real.expIntegralE1 (1 / a) := by
  let F : ℝ → ℝ := fun y ↦
    -Real.exp (-y) * Real.log (1 + a * y) - Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-y) * Real.log (1 + a * y)) y := by
    intro y (hy : 0 ≤ y)
    have h1ay : 0 < 1 + a * y := by positivity
    have hy_inv : 0 < y + 1 / a := by positivity
    have hd_exp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-y)) y := by
      convert ((hasDerivAt_neg y).exp).neg using 1; ring
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * y)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a y :=
        ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).const_mul a)).congr_deriv (by ring)
      simpa [div_eq_mul_inv] using hlin.log h1ay.ne'
    have hd_e1 : HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 (t + 1 / a))
        (-Real.exp (-(y + 1 / a)) / (y + 1 / a)) y := by
      have h1 := (Real.hasDerivAt_expIntegralE1 hy_inv).comp y
        ((hasDerivAt_id y).add (hasDerivAt_const y (1 / a)))
      rw [add_zero, mul_one] at h1
      exact h1
    refine ((hd_exp.mul hd_log).sub (hd_e1.const_mul (Real.exp (1 / a)))).congr_deriv ?_
    have hexp_split : Real.exp (1 / a) * Real.exp (-(y + 1 / a)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiv_eq : a / (1 + a * y) = 1 / (y + 1 / a) := by
      rw [div_eq_div_iff h1ay.ne' hy_inv.ne']; field_simp [ha.ne']; ring
    calc Real.exp (-y) * Real.log (1 + a * y) + -Real.exp (-y) * (a / (1 + a * y)) -
          Real.exp (1 / a) * (-Real.exp (-(y + 1 / a)) / (y + 1 / a))
        = Real.exp (-y) * Real.log (1 + a * y) - Real.exp (-y) * (a / (1 + a * y)) +
            (Real.exp (1 / a) * Real.exp (-(y + 1 / a))) / (y + 1 / a) := by ring
      _ = Real.exp (-y) * Real.log (1 + a * y) := by rw [hexp_split, hdiv_eq]; ring
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-y) * Real.log (1 + a * y) :=
    fun y (hy : 0 < y) ↦
      mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg (by linarith [mul_pos ha hy]))
  have htend1 : Tendsto (fun y : ℝ ↦ -Real.exp (-y) * Real.log (1 + a * y)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun y : ℝ ↦ a * (y ^ 1 * Real.exp (-y))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul a
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have h1ay : 0 < 1 + a * y := by positivity
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [mul_nonneg ha.le hy])), pow_one]
    calc Real.exp (-y) * Real.log (1 + a * y)
        ≤ Real.exp (-y) * (a * y) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h1ay])
            (Real.exp_nonneg _)
      _ = a * (y * Real.exp (-y)) := by ring
  have htendF : Tendsto F atTop (𝓝 0) := by
    simpa [F] using htend1.sub (tendsto_exp_mul_expIntegralE1_add_atTop ha)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendF, zero_sub]
  simp [F]

private lemma integral_Ioi_exp_neg_div_one_add {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y) / (1 + a * y) =
      (1 / a) * Real.exp (1 / a) * Real.expIntegralE1 (1 / a) := by
  let G : ℝ → ℝ := fun y ↦ -(1 / a) * Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt G (Real.exp (-y) / (1 + a * y)) y := by
    intro y (hy : 0 ≤ y)
    have h1ay : 0 < 1 + a * y := by positivity
    have hy_inv : 0 < y + 1 / a := by positivity
    have hd_e1 : HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 (t + 1 / a))
        (-Real.exp (-(y + 1 / a)) / (y + 1 / a)) y := by
      have h1 := (Real.hasDerivAt_expIntegralE1 hy_inv).comp y
        ((hasDerivAt_id y).add (hasDerivAt_const y (1 / a)))
      rw [add_zero, mul_one] at h1
      exact h1
    refine (hd_e1.const_mul (-(1 / a) * Real.exp (1 / a))).congr_deriv ?_
    have hexp_split : Real.exp (1 / a) * Real.exp (-(y + 1 / a)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiv_eq : (1 / a) / (y + 1 / a) = 1 / (1 + a * y) := by
      rw [div_eq_div_iff hy_inv.ne' h1ay.ne']; field_simp [ha.ne']; ring
    calc -(1 / a) * Real.exp (1 / a) * (-Real.exp (-(y + 1 / a)) / (y + 1 / a))
        = (1 / a) / (y + 1 / a) * (Real.exp (1 / a) * Real.exp (-(y + 1 / a))) := by ring
      _ = Real.exp (-y) / (1 + a * y) := by rw [hexp_split, hdiv_eq]; ring
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-y) / (1 + a * y) :=
    fun y (hy : 0 < y) ↦ div_nonneg (Real.exp_nonneg _) (by positivity)
  have htendG : Tendsto G atTop (𝓝 0) := by
    have h1 := (tendsto_exp_mul_expIntegralE1_add_atTop ha).const_mul (-(1 / a))
    rw [mul_zero] at h1
    refine h1.congr fun y ↦ ?_
    dsimp only [G]; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendG, zero_sub]
  simp [G]

private def polyExpSum (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), z ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_polyExpSum_mul_exp_neg (m : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polyExpSum m t * Real.exp (-t))
      (-(z ^ m / (m.factorial : ℝ)) * Real.exp (-z)) z := by
  induction m with
  | zero =>
    have heq : (fun t : ℝ ↦ polyExpSum 0 t * Real.exp (-t)) = fun t ↦ Real.exp (-t) := by
      ext t; simp [polyExpSum]
    rw [heq]
    simpa using (hasDerivAt_neg z).exp
  | succ m ih =>
    have heq : (fun t : ℝ ↦ polyExpSum (m + 1) t * Real.exp (-t)) =
        fun t ↦ polyExpSum m t * Real.exp (-t) +
          (t ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp (-t) := by
      ext t; simp [polyExpSum, Finset.sum_range_succ, add_mul]
    rw [heq]
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m + 1).factorial : ℝ))
        (z ^ m / (m.factorial : ℝ)) z := by
      refine ((hasDerivAt_pow (m + 1) z).div_const (((m + 1).factorial : ℝ))).congr_deriv ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      rw [hfac, Nat.add_sub_cancel]
      field_simp [Nat.cast_add_one_ne_zero m, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    refine (ih.add (hd_pow.mul (hasDerivAt_neg z).exp)).congr_deriv ?_
    ring

private lemma tendsto_pow_mul_exp_neg_mul_log_one_add (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ ↦ z ^ k * Real.exp (-z) * Real.log (1 + a * z)) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun z : ℝ ↦ a * (z ^ (k + 1) * Real.exp (-z))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).const_mul a
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  have h1az : 0 < 1 + a * z := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz k) (Real.exp_nonneg _))
    (Real.log_nonneg (by linarith [mul_nonneg ha.le hz])))]
  calc z ^ k * Real.exp (-z) * Real.log (1 + a * z)
      ≤ z ^ k * Real.exp (-z) * (a * z) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h1az]) (by positivity)
    _ = a * (z ^ (k + 1) * Real.exp (-z)) := by rw [pow_succ]; ring

private lemma poly_div_one_add_identity (k : ℕ) (a z : ℝ) :
    a + (1 + a * z) * ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * z ^ (j - 1) = (-a) ^ k * (a * z ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ← add_assoc, ih,
      Nat.add_sub_cancel]
    ring

private lemma integral_Ioi_pow_mul_exp_neg_mul_log_one_add {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : 0 < a) :
    (Real.Gamma (m : ℝ) / (m.factorial : ℝ)) *
        ∫ z in Ioi (0 : ℝ), z ^ m * Real.exp (-z) * Real.log (1 + a * z) =
      Real.Gamma (m : ℝ) * ∑ n ∈ Finset.range (m + 1),
        (1 / (((m - n).factorial : ℝ) * (-a) ^ (m - n))) *
          (-Real.exp (1 / a) * Real.cauchyExpIntegral (-1 / a) +
            ∑ j ∈ Finset.Icc 1 (m - n), ((j - 1).factorial : ℝ) * (-1 / a) ^ (-(j : ℤ))) := by
  have hm_pos : 0 < m := by omega
  have hGamma_div : Real.Gamma (m : ℝ) / (m.factorial : ℝ) = 1 / (m : ℝ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
    push_cast
    have hfac : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')
    have hm1 : (m' : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hm1]
  have hint_log : IntegrableOn
      (fun z : ℝ ↦ (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z)) (Ioi 0) := by
    refine ((integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul (a / (m.factorial : ℝ))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    have h1az : 0 < 1 + a * z := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))
      (Real.log_nonneg (by linarith [mul_pos ha hz])))]
    calc (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z)
        ≤ (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * (a * z) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h1az]) (by positivity)
      _ = a / (m.factorial : ℝ) * (z ^ (m + 1) * Real.exp (-z)) := by rw [pow_succ]; ring
  have hint_rat : IntegrableOn
      (fun z : ℝ ↦ polyExpSum m z * Real.exp (-z) * (a / (1 + a * z))) (Ioi 0) := by
    have heq : (fun z : ℝ ↦ polyExpSum m z * Real.exp (-z) * (a / (1 + a * z))) =
        fun z ↦ ∑ k ∈ Finset.range (m + 1),
          (a / (k.factorial : ℝ)) * (z ^ k * Real.exp (-z) / (1 + a * z)) := by
      ext z; simp only [polyExpSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    refine integrable_finsetSum _ fun k _ ↦ ?_
    refine ((integrableOn_pow_mul_exp_neg_Ioi k).const_mul (a / (k.factorial : ℝ))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (mul_nonneg (pow_nonneg hz.le k) (Real.exp_nonneg _))
        (by linarith [mul_pos ha hz])) (by positivity)
  have hIBP : ∫ z in Ioi (0 : ℝ),
      (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z) =
      ∫ z in Ioi (0 : ℝ), polyExpSum m z * Real.exp (-z) * (a / (1 + a * z)) := by
    let F : ℝ → ℝ := fun z ↦ -(polyExpSum m z * Real.exp (-z)) * Real.log (1 + a * z)
    have hderiv : ∀ z ∈ Ici (0 : ℝ),
        HasDerivAt F ((z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z) -
          polyExpSum m z * Real.exp (-z) * (a / (1 + a * z))) z := by
      intro z (hz : 0 ≤ z)
      have h1az : 0 < 1 + a * z := by positivity
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * z)) z := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a z :=
          ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul a)).congr_deriv (by ring)
        simpa [div_eq_mul_inv] using hlin.log h1az.ne'
      refine ((hasDerivAt_polyExpSum_mul_exp_neg m z).neg.mul hd_log).congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    have htend_poly : ∀ n : ℕ,
        Tendsto (fun z : ℝ ↦ polyExpSum n z * Real.exp (-z) * Real.log (1 + a * z))
          atTop (𝓝 0) := by
      intro n
      induction n with
      | zero => simpa [polyExpSum] using tendsto_pow_mul_exp_neg_mul_log_one_add 0 ha
      | succ k ih =>
        have heq_s : (fun z : ℝ ↦ polyExpSum (k + 1) z * Real.exp (-z) * Real.log (1 + a * z)) =
            fun z ↦ polyExpSum k z * Real.exp (-z) * Real.log (1 + a * z) +
              (1 / ((k + 1).factorial : ℝ)) *
                (z ^ (k + 1) * Real.exp (-z) * Real.log (1 + a * z)) := by
          ext z; simp only [polyExpSum, Finset.sum_range_succ]; ring
        rw [heq_s]
        simpa using ih.add ((tendsto_pow_mul_exp_neg_mul_log_one_add (k + 1) ha).const_mul _)
    have htendF : Tendsto F atTop (𝓝 0) := by simpa [F] using (htend_poly m).neg
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_log.sub hint_rat) htendF
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub hint_log hint_rat] at hftc
    linarith
  have hdecomp : ∀ z ∈ Ioi (0 : ℝ),
      polyExpSum m z * Real.exp (-z) * (a / (1 + a * z)) =
        ∑ k ∈ Finset.range (m + 1),
          (1 / ((k.factorial : ℝ) * (-a) ^ k)) *
            (a * (Real.exp (-z) / (1 + a * z)) +
              ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z))) := by
    intro z (hz : 0 < z)
    have h1az : 1 + a * z ≠ 0 := by positivity
    simp only [polyExpSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnak : (-a) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr ha.ne')
    have hid := poly_div_one_add_identity k a z
    have hmul_sum : Real.exp (-z) * (a + (1 + a * z) *
        ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * z ^ (j - 1)) =
        Real.exp (-z) * a + (1 + a * z) *
          ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc z ^ k / (k.factorial : ℝ) * Real.exp (-z) * (a / (1 + a * z))
        = (Real.exp (-z) * ((-a) ^ k * (a * z ^ k))) /
            ((k.factorial : ℝ) * (-a) ^ k * (1 + a * z)) := by
            field_simp [hk_fac, hnak, h1az]
      _ = (Real.exp (-z) * (a + (1 + a * z) *
            ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * z ^ (j - 1))) /
            ((k.factorial : ℝ) * (-a) ^ k * (1 + a * z)) := by rw [← hid]
      _ = 1 / ((k.factorial : ℝ) * (-a) ^ k) *
            (a * (Real.exp (-z) / (1 + a * z)) +
              ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z))) := by
            rw [hmul_sum]; field_simp [hk_fac, hnak, h1az]
  have hint_e1 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) / (1 + a * z)) (Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg_Ioi 0).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
    exact div_le_self (Real.exp_nonneg _) (by linarith [mul_pos ha hz])
  have hint_k : ∀ k ∈ Finset.range (m + 1), IntegrableOn (fun z : ℝ ↦
      (1 / ((k.factorial : ℝ) * (-a) ^ k)) *
        (a * (Real.exp (-z) / (1 + a * z)) +
          ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z)))) (Ioi 0) := by
    intro k _
    refine Integrable.const_mul ((hint_e1.const_mul a).add ?_) _
    exact integrable_finsetSum _ fun j _ ↦ (integrableOn_pow_mul_exp_neg_Ioi (j - 1)).const_mul _
  have h1m_eq : (Real.Gamma (m : ℝ) / (m.factorial : ℝ)) *
      ∫ z in Ioi (0 : ℝ), z ^ m * Real.exp (-z) * Real.log (1 + a * z) =
      Real.Gamma (m : ℝ) *
        ∫ z in Ioi (0 : ℝ), (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  rw [h1m_eq, hIBP]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioi hdecomp,
    integral_finsetSum _ hint_k, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_add (hint_e1.const_mul a)
    (integrable_finsetSum _ fun j _ ↦ (integrableOn_pow_mul_exp_neg_Ioi (j - 1)).const_mul _),
    integral_const_mul, integral_Ioi_exp_neg_div_one_add ha,
    integral_finsetSum _ fun j _ ↦ (integrableOn_pow_mul_exp_neg_Ioi (j - 1)).const_mul _]
  have h1a_pos : 0 < 1 / a := one_div_pos.mpr ha
  have he1_eq : a * ((1 / a) * Real.exp (1 / a) * Real.expIntegralE1 (1 / a)) =
      -Real.exp (1 / a) * Real.cauchyExpIntegral (-1 / a) := by
    have hneg : (-1 : ℝ) / a = -(1 / a) := by ring
    rw [hneg, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 h1a_pos]
    field_simp [ha.ne']
  rw [he1_eq, Nat.add_sub_cancel]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg (j - 1), mul_comm]
  congr 1
  have hinv_a : (-1 : ℝ) / a = (-a)⁻¹ := by ring
  rw [hinv_a, zpow_neg, zpow_natCast, inv_pow, inv_inv]

/-- Probability density function of the combined NOMA group channel gain
`(α_k / α'_k) * |h_k^H w_k|^2 + |h_{k'}^H w_k|^2` on `(0, ∞)`. -/
def groupGainPDF (N K : ℕ) (ε z : ℝ) : ℝ :=
  if 0 < z then
    (ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) *
      Real.exp (-z) * ∫ u in (0 : ℝ)..z, u ^ antennaExcess N K * Real.exp ((1 - ε) * u)
  else 0

/-- Evaluation of `groupGainPDF` on `(0, ∞)`. -/
theorem groupGainPDF_of_pos {N K : ℕ} (ε : ℝ) {z : ℝ} (hz : 0 < z) :
    groupGainPDF N K ε z =
      (ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) *
        Real.exp (-z) * ∫ u in (0 : ℝ)..z, u ^ antennaExcess N K * Real.exp ((1 - ε) * u) := by
  rw [groupGainPDF, ite_eq_left hz]

/-- Vanishing of `groupGainPDF` on `(-∞, 0]`. -/
theorem groupGainPDF_of_nonpos {N K : ℕ} (ε : ℝ) {z : ℝ} (hz : ¬ 0 < z) :
    groupGainPDF N K ε z = 0 := by
  rw [groupGainPDF, ite_eq_right hz]

/-- `l`-th power-series summand in the analytic expansion of `groupGainPDF N K ε z`. -/
def groupGainTerm (N K : ℕ) (ε : ℝ) (l : ℕ) (z : ℝ) : ℝ :=
  if 0 < z then
    ((1 - ε) ^ l * ε ^ antennaExcessSucc N K) /
      ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
        ((l + antennaExcessSucc N K : ℕ) : ℝ)) *
      z ^ (l + antennaExcessSucc N K) * Real.exp (-z)
  else 0

/-- Evaluation of `groupGainTerm` on `(0, ∞)`. -/
theorem groupGainTerm_of_pos {N K : ℕ} (ε : ℝ) (l : ℕ) {z : ℝ} (hz : 0 < z) :
    groupGainTerm N K ε l z =
      ((1 - ε) ^ l * ε ^ antennaExcessSucc N K) /
        ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
          ((l + antennaExcessSucc N K : ℕ) : ℝ)) *
        z ^ (l + antennaExcessSucc N K) * Real.exp (-z) := by
  rw [groupGainTerm, ite_eq_left hz]

/-- Vanishing of `groupGainTerm` on `(-∞, 0]`. -/
theorem groupGainTerm_of_nonpos {N K : ℕ} (ε : ℝ) (l : ℕ) {z : ℝ} (hz : ¬ 0 < z) :
    groupGainTerm N K ε l z = 0 := by
  rw [groupGainTerm, ite_eq_right hz]

/-- Measurability of `groupGainPDF N K ε`. -/
theorem measurable_groupGainPDF (N K : ℕ) (ε : ℝ) :
    Measurable (groupGainPDF N K ε) := by
  have hcont : Continuous (fun z : ℝ ↦
      ∫ u in (0 : ℝ)..z, u ^ antennaExcess N K * Real.exp ((1 - ε) * u)) :=
    intervalIntegral.continuous_primitive (f := fun u : ℝ ↦
      u ^ antennaExcess N K * Real.exp ((1 - ε) * u))
      ((by fun_prop : Continuous fun u : ℝ ↦
        u ^ antennaExcess N K * Real.exp ((1 - ε) * u)).intervalIntegrable) 0
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (Real.continuous_exp.comp continuous_neg).measurable).mul
    hcont.measurable)

/-- Nonnegativity of `groupGainPDF N K ε z` for `0 < ε`. -/
theorem groupGainPDF_nonneg (N K : ℕ) {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ groupGainPDF N K ε z := by
  dsimp only [groupGainPDF]
  split_ifs with hz
  · refine mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) ?_
    refine intervalIntegral.integral_nonneg hz.le fun u hu ↦ ?_
    exact mul_nonneg (pow_nonneg hu.1 _) (Real.exp_nonneg _)
  · exact le_rfl

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have heq : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [congr_fun Real.exp_eq_exp_ℝ x, congr_fun (NormedSpace.exp_eq_tsum ℝ) x]
    exact tsum_congr fun n ↦ by simp [div_eq_inv_mul]
  rw [heq]
  exact (summable_pow_div_factorial x).hasSum

private lemma hasSum_pow_mul_exp_intervalIntegral (k : ℕ) (δ z : ℝ) (hz : 0 < z) :
    HasSum (fun l : ℕ ↦ δ ^ l / (l.factorial : ℝ) * (z ^ (l + k + 1) / ((l + k + 1 : ℕ) : ℝ)))
      (∫ u in (0 : ℝ)..z, u ^ k * Real.exp (δ * u)) := by
  let F : ℕ → ℝ → ℝ := fun l u ↦ δ ^ l / (l.factorial : ℝ) * u ^ (l + k)
  let bound : ℕ → ℝ → ℝ := fun l _ ↦ |δ| ^ l / (l.factorial : ℝ) * z ^ (l + k)
  have hF_meas : ∀ l, AEStronglyMeasurable (F l) (volume.restrict (uIoc 0 z)) :=
    fun l ↦ (by fun_prop : Continuous (F l)).aestronglyMeasurable
  have h_bound : ∀ l, ∀ᵐ u ∂volume, u ∈ uIoc 0 z → ‖F l u‖ ≤ bound l u := by
    intro l
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le hz.le] at hu
    simp only [F, bound, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos hu.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2 _) (by positivity)
  have hsum_b : ∀ u : ℝ, HasSum (fun l : ℕ ↦ bound l u) (z ^ k * Real.exp (|δ| * z)) := by
    intro _
    refine ((hasSum_exp_real (|δ| * z)).mul_left (z ^ k)).congr_fun fun l ↦ ?_
    simp only [bound, mul_pow, pow_add]; ring
  have bound_integrable : IntervalIntegrable (fun u ↦ ∑' l, bound l u) volume 0 z := by
    have hconst : (fun u : ℝ ↦ ∑' l, bound l u) = fun _ ↦ z ^ k * Real.exp (|δ| * z) :=
      funext fun u ↦ (hsum_b u).tsum_eq
    rw [hconst]; exact intervalIntegrable_const
  have h_lim : ∀ᵐ u ∂volume, u ∈ uIoc 0 z →
      HasSum (fun l ↦ F l u) (u ^ k * Real.exp (δ * u)) := by
    refine Eventually.of_forall fun u _ ↦ ?_
    refine ((hasSum_exp_real (δ * u)).mul_left (u ^ k)).congr_fun fun l ↦ ?_
    simp only [F, mul_pow, pow_add]; ring
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound (Eventually.of_forall fun u _ ↦ (hsum_b u).summable)
    bound_integrable h_lim).congr_fun fun l ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [zero_pow (Nat.succ_ne_zero (l + k))]

/-- Pointwise power-series expansion `∑' l, groupGainTerm N K ε l z = groupGainPDF N K ε z`. -/
theorem hasSum_groupGainTerm (N K : ℕ) (ε z : ℝ) :
    HasSum (fun l : ℕ ↦ groupGainTerm N K ε l z) (groupGainPDF N K ε z) := by
  by_cases hz : 0 < z
  · have hsum := (hasSum_pow_mul_exp_intervalIntegral (antennaExcess N K) (1 - ε) z hz).mul_left
      ((ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) * Real.exp (-z))
    have heq_rhs : (ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) *
        Real.exp (-z) * ∫ u in (0 : ℝ)..z, u ^ antennaExcess N K * Real.exp ((1 - ε) * u) =
        groupGainPDF N K ε z := by simp [groupGainPDF, hz]
    rw [heq_rhs] at hsum
    refine hsum.congr_fun fun l ↦ ?_
    have hsucc : l + antennaExcess N K + 1 = l + antennaExcessSucc N K := by
      rw [antennaExcessSucc_eq_antennaExcess_add_one]; omega
    simp only [groupGainTerm, hz, ↓reduceIte, hsucc]; ring
  · simp [groupGainTerm, groupGainPDF, hz]

/-- Exponential majorant on `∑' l, ‖groupGainTerm N K ε l z‖` for `0 < ε` and `0 < z`. -/
theorem groupGainPDF_le_pow_mul_exp (N K : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    {z : ℝ} (hz : 0 < z) :
    ∑' l : ℕ, ‖groupGainTerm N K ε l z‖ ≤
      (ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) *
        z ^ antennaExcessSucc N K * Real.exp (-((1 - |1 - ε|) * z)) := by
  let N_K := antennaExcess N K
  let Nbar := antennaExcessSucc N K
  have hscale := (hasSum_pow_mul_exp_intervalIntegral N_K |1 - ε| z hz).mul_left
    ((ε ^ Nbar / (N_K.factorial : ℝ)) * Real.exp (-z))
  have hterm_eq : ∀ l : ℕ,
      (ε ^ Nbar / (N_K.factorial : ℝ)) * Real.exp (-z) *
        (|1 - ε| ^ l / (l.factorial : ℝ) * (z ^ (l + N_K + 1) / ((l + N_K + 1 : ℕ) : ℝ))) =
      ‖groupGainTerm N K ε l z‖ := by
    intro l
    have hsucc : l + N_K + 1 = l + Nbar := by
      dsimp only [N_K, Nbar]; rw [antennaExcessSucc_eq_antennaExcess_add_one]; omega
    simp only [groupGainTerm, hz, ↓reduceIte, N_K, Nbar, hsucc, norm_mul, norm_div, norm_pow,
      Real.norm_eq_abs, Nat.abs_cast, abs_of_pos hε0, abs_of_pos hz, abs_of_pos (Real.exp_pos _)]
    ring
  rw [← tsum_congr hterm_eq, hscale.tsum_eq]
  have hint_le : ∫ u in (0 : ℝ)..z, u ^ N_K * Real.exp (|1 - ε| * u) ≤
      z ^ Nbar * Real.exp (|1 - ε| * z) := by
    have hmono := intervalIntegral.integral_mono_on hz.le
      ((by fun_prop : Continuous fun u : ℝ ↦
        u ^ N_K * Real.exp (|1 - ε| * u)).intervalIntegrable 0 z)
      (intervalIntegrable_const (μ := volume))
      (fun u hu ↦ mul_le_mul (pow_le_pow_left₀ hu.1 hu.2 _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)))
        (Real.exp_nonneg _) (pow_nonneg hz.le _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    dsimp only [N_K, Nbar]; rw [antennaExcessSucc_eq_antennaExcess_add_one, pow_succ]; ring
  calc (ε ^ Nbar / (N_K.factorial : ℝ)) * Real.exp (-z) *
        ∫ u in (0 : ℝ)..z, u ^ N_K * Real.exp (|1 - ε| * u)
      ≤ (ε ^ Nbar / (N_K.factorial : ℝ)) * Real.exp (-z) * (z ^ Nbar * Real.exp (|1 - ε| * z)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (ε ^ Nbar / (N_K.factorial : ℝ)) * z ^ Nbar * Real.exp (-((1 - |1 - ε|) * z)) := by
        have hexp : Real.exp (-z) * Real.exp (|1 - ε| * z) = Real.exp (-((1 - |1 - ε|) * z)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (ε ^ Nbar / (N_K.factorial : ℝ)) * Real.exp (-z) *
              (z ^ Nbar * Real.exp (|1 - ε| * z))
            = (ε ^ Nbar / (N_K.factorial : ℝ)) * z ^ Nbar *
                (Real.exp (-z) * Real.exp (|1 - ε| * z)) := by ring
          _ = _ := by rw [hexp]

/-- Probability measure of the combined NOMA group channel gain
`(α_k / α'_k) * nearGain + edgeGain` on `ℝ`. -/
def groupGainLaw (N K : ℕ) (ε : ℝ) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (groupGainPDF N K ε z))

/-- Unfolding lemma for `groupGainLaw`. -/
theorem groupGainLaw_def (N K : ℕ) (ε : ℝ) :
    groupGainLaw N K ε = volume.withDensity (fun z ↦ ENNReal.ofReal (groupGainPDF N K ε z)) := by
  rfl

/-- Marginal distribution of the combined NOMA group channel gain
`(α_k / α'_k) * nearGain (channelMat ω.1) k + edgeGain (channelMat ω.1) k` under
`isacMeasure N M L K pc`. -/
theorem hasLaw_groupGain {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    {α_k α'_k : ℝ} (hα : 0 < α_k) (hα' : 0 < α'_k) (pc : ℝ) (k : Fin K) :
    HasLaw (fun ω : ISACSampleSpace N M L K ↦
        (α_k / α'_k) * nearGain (channelMat ω.1) k + edgeGain (channelMat ω.1) k)
      (groupGainLaw N K (α'_k / α_k)) (isacMeasure N M L K pc) := by
  let ε := α'_k / α_k
  have hε : 0 < ε := div_pos hα' hα
  have hε_inv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hNbar_pos : 0 < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ : SigmaFinite (expMeasure (1 : ℝ)) := by rw [expMeasure]; infer_instance
  have hscale_law : HasLaw (fun x : ℝ ↦ ε⁻¹ * x)
      (gammaMeasure (antennaExcessSucc N K : ℝ) ε)
      (gammaMeasure (antennaExcessSucc N K : ℝ) 1) := by
    refine ⟨(measurable_const_mul ε⁻¹).aemeasurable, ?_⟩
    simpa using gammaMeasure_map_const_mul (a := (antennaExcessSucc N K : ℝ)) (r := 1) hε_inv
  have hconv := ((indepFun_nearGain_edgeGain (N := N) (M := M) (L := L) hK hN pc k).comp
    (measurable_const_mul ε⁻¹) measurable_id).hasLaw_add
    (hscale_law.fun_comp (hasLaw_nearGain (N := N) (M := M) (L := L) hK hN pc k))
    (hasLaw_edgeGain (N := N) (M := M) (L := L) hK hN pc k)
  have hconv_eq : (gammaMeasure (antennaExcessSucc N K : ℝ) ε) ∗ (expMeasure 1) =
      groupGainLaw N K ε := by
    rw [expMeasure, gammaMeasure_eq_withDensity_ofReal _ _, gammaMeasure_eq_withDensity_ofReal 1 1]
    have hzero1 : ∀ᵐ x ∂volume.restrict (Iic (0 : ℝ)),
        gammaPDFReal (antennaExcessSucc N K : ℝ) ε x = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0 : ℝ))] with x hx hx0
      rw [gammaPDFReal, ite_eq_right (not_le.mpr (lt_of_le_of_ne hx hx0))]
    have hzero2 : ∀ᵐ x ∂volume.restrict (Iic (0 : ℝ)), gammaPDFReal 1 1 x = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0 : ℝ))] with x hx hx0
      rw [gammaPDFReal, ite_eq_right (not_le.mpr (lt_of_le_of_ne hx hx0))]
    rw [conv_withDensity_ofReal_Ioi_eq
      (measurable_gammaPDFReal _ _).aemeasurable (measurable_gammaPDFReal _ _).aemeasurable
      (gammaPDFReal_nonneg hNbar_pos hε) (gammaPDFReal_nonneg zero_lt_one zero_lt_one)
      (integrable_gammaPDFReal hNbar_pos hε) (integrable_gammaPDFReal zero_lt_one zero_lt_one)
      hzero1 hzero2, groupGainLaw_def]
    refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : 0 < z
    · simp only [hz, ↓reduceIte, groupGainPDF]
      have hfac : Real.Gamma (antennaExcessSucc N K : ℝ) = ((antennaExcess N K).factorial : ℝ) := by
        rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
      have hpow : (antennaExcessSucc N K : ℝ) - 1 = (antennaExcess N K : ℝ) := by
        rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, add_sub_cancel_right]
      have hint_eq : ∫ y in (0 : ℝ)..z,
          gammaPDFReal (antennaExcessSucc N K : ℝ) ε (z - y) * gammaPDFReal 1 1 y =
          ∫ y in (0 : ℝ)..z,
            (ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) *
              Real.exp (-z) * ((z - y) ^ antennaExcess N K * Real.exp ((1 - ε) * (z - y))) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hz.le] at hy
        rw [gammaPDFReal_of_nonneg (sub_nonneg.mpr hy.2), gammaPDFReal_of_nonneg hy.1,
          hfac, hpow, Real.rpow_natCast, Real.rpow_natCast]
        simp only [sub_self, Real.rpow_zero, Real.one_rpow, Real.Gamma_one, div_one, one_mul]
        have hexp : Real.exp (-(ε * (z - y))) * Real.exp (-y) =
            Real.exp (-z) * Real.exp ((1 - ε) * (z - y)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ) *
              (z - y) ^ antennaExcess N K * Real.exp (-(ε * (z - y))) * Real.exp (-y)
            = (ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)) *
                (z - y) ^ antennaExcess N K * (Real.exp (-(ε * (z - y))) * Real.exp (-y)) := by ring
          _ = _ := by rw [hexp]; ring
      rw [hint_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ u ^ antennaExcess N K * Real.exp ((1 - ε) * u)) z]
      simp
    · simp [hz, groupGainPDF]
  have hε_inv_eq : ε⁻¹ = α_k / α'_k := inv_div α'_k α_k
  rw [← hε_inv_eq]
  rwa [hconv_eq] at hconv

/-- Expectation under `groupGainLaw N K ε` expressed as a Lebesgue integral over `Set.Ioi 0`. -/
theorem integral_groupGainLaw_eq_Ioi {N K : ℕ} {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) :
    ∫ z, g z ∂groupGainLaw N K ε = ∫ z in Ioi (0 : ℝ), groupGainPDF N K ε z * g z := by
  rw [groupGainLaw_def, integral_withDensity_ofReal
    (measurable_groupGainPDF N K ε).aemeasurable
    (Eventually.of_forall (groupGainPDF_nonneg N K hε))]
  simp only [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  have hz_le : ¬ 0 < z := by simpa [Set.mem_Ioi] using hz
  simp [groupGainPDF, hz_le]

/-- Termwise integration of the power-series expansion of `groupGainPDF N K ε` against a
measurable function `g` with polynomial-logarithmic growth bound on `(0, ∞)`. -/
theorem hasSum_integral_groupGainTerm_mul (N K : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {A B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z : ℝ, 0 < z → z ^ antennaExcessSucc N K * |g z| ≤
      A * z ^ (antennaExcessSucc N K + 1) + B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) :
    HasSum (fun l : ℕ ↦ ∫ z in Ioi (0 : ℝ), groupGainTerm N K ε l z * g z)
      (∫ z in Ioi (0 : ℝ), groupGainPDF N K ε z * g z) := by
  have hr : 0 < 1 - |1 - ε| := by rw [sub_pos, abs_lt]; constructor <;> linarith
  let C := ε ^ antennaExcessSucc N K / ((antennaExcess N K).factorial : ℝ)
  let F : ℕ → ℝ → ℝ := fun l z ↦ groupGainTerm N K ε l z * g z
  let bound : ℕ → ℝ → ℝ := fun l z ↦ ‖groupGainTerm N K ε l z‖ * |g z|
  have hF_meas : ∀ l, AEStronglyMeasurable (F l) (volume.restrict (Ioi 0)) := by
    intro l
    have hm : Measurable (F l) :=
      (Measurable.ite measurableSet_Ioi
        ((measurable_const.mul (measurable_id.pow_const _)).mul
          (Real.continuous_exp.comp continuous_neg).measurable)
        measurable_const).mul hg_meas
    exact hm.aestronglyMeasurable
  have h_bound : ∀ l, ∀ᵐ z ∂volume.restrict (Ioi 0), ‖F l z‖ ≤ bound l z := fun l ↦
    Eventually.of_forall fun z ↦ by simp [F, bound, norm_mul]
  have bound_summable : ∀ᵐ z ∂volume.restrict (Ioi 0), Summable fun l ↦ bound l z :=
    Eventually.of_forall fun z ↦ (hasSum_groupGainTerm N K ε z).summable.norm.mul_right _
  have bound_integrable : Integrable (fun z ↦ ∑' l, bound l z) (volume.restrict (Ioi 0)) := by
    have hdom_int : Integrable (fun z : ℝ ↦
        C * (A * (z ^ (antennaExcessSucc N K + 1) * Real.exp (-((1 - |1 - ε|) * z))) +
          B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z)) (volume.restrict (Ioi 0)) := by
      have hind_int : IntegrableOn (fun z : ℝ ↦
          (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) (Ioi 0) := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const (hs := by
          rw [Measure.restrict_apply measurableSet_Ioc]
          exact ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne)
      exact (((integrableOn_pow_mul_exp_neg_mul_Ioi (antennaExcessSucc N K + 1) hr).const_mul A).add
        (hind_int.const_mul B)).const_mul C
    refine hdom_int.mono' ?_ ?_
    · have hm_b : Measurable (fun z : ℝ ↦ ∑' l, bound l z) := by
        refine Measurable.tsum fun l ↦ ?_
        exact ((Measurable.ite measurableSet_Ioi
          ((measurable_const.mul (measurable_id.pow_const _)).mul
            (Real.continuous_exp.comp continuous_neg).measurable)
          measurable_const).norm).mul hg_meas.norm
      exact hm_b.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have htsum_nn : 0 ≤ ∑' l, bound l z :=
        tsum_nonneg fun l ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
      rw [Real.norm_of_nonneg htsum_nn, tsum_mul_right]
      have hexp_le_one : Real.exp (-((1 - |1 - ε|) * z)) *
          (B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) ≤
          B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z := by
        by_cases hmem : z ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem hmem]
          exact mul_le_of_le_one_left (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [hmem.1]))
        · simp [indicator_of_notMem hmem]
      calc (∑' l, ‖groupGainTerm N K ε l z‖) * |g z|
          ≤ (C * z ^ antennaExcessSucc N K * Real.exp (-((1 - |1 - ε|) * z))) * |g z| :=
            mul_le_mul_of_nonneg_right (groupGainPDF_le_pow_mul_exp N K hε0 hz) (abs_nonneg _)
        _ = C * Real.exp (-((1 - |1 - ε|) * z)) * (z ^ antennaExcessSucc N K * |g z|) := by ring
        _ ≤ C * Real.exp (-((1 - |1 - ε|) * z)) *
              (A * z ^ (antennaExcessSucc N K + 1) +
                B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) :=
            mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)
        _ = C * (A * (z ^ (antennaExcessSucc N K + 1) * Real.exp (-((1 - |1 - ε|) * z))) +
              Real.exp (-((1 - |1 - ε|) * z)) *
                (B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z)) := by ring
        _ ≤ C * (A * (z ^ (antennaExcessSucc N K + 1) * Real.exp (-((1 - |1 - ε|) * z))) +
              B * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hexp_le_one _) (by positivity)
  exact MeasureTheory.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound bound_summable bound_integrable
    (Eventually.of_forall fun z ↦ (hasSum_groupGainTerm N K ε z).mul_right _)

/-- Closed-form expression `-exp(1/(α'_k * ρ)) * Ei(-1/(α'_k * ρ)) * log₂(e)` for the cell-edge
user ergodic rate. -/
def ergodicRateEdgeFormula (α'_k ρ : ℝ) : ℝ :=
  -Real.exp (1 / (α'_k * ρ)) * Real.cauchyExpIntegral (-1 / (α'_k * ρ)) *
    Real.logb 2 (Real.exp 1)

/-- Unfolding lemma for `ergodicRateEdgeFormula`. -/
theorem ergodicRateEdgeFormula_def (α'_k ρ : ℝ) :
    ergodicRateEdgeFormula α'_k ρ =
      -Real.exp (1 / (α'_k * ρ)) * Real.cauchyExpIntegral (-1 / (α'_k * ρ)) *
        Real.logb 2 (Real.exp 1) := by rfl

/-- Evaluation of `ergodicRateEdgeFormula` in terms of `Real.expIntegralE1` for positive
parameters. -/
theorem ergodicRateEdgeFormula_eq_expIntegralE1 {α'_k ρ : ℝ} (hα' : 0 < α'_k) (hρ : 0 < ρ) :
    ergodicRateEdgeFormula α'_k ρ =
      Real.exp (1 / (α'_k * ρ)) * Real.expIntegralE1 (1 / (α'_k * ρ)) / Real.log 2 := by
  have ha : 0 < α'_k * ρ := mul_pos hα' hρ
  have h1a : 0 < 1 / (α'_k * ρ) := one_div_pos.mpr ha
  rw [ergodicRateEdgeFormula_def,
    show -1 / (α'_k * ρ) = -(1 / (α'_k * ρ)) by ring,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 h1a,
    ← Real.log_div_log, Real.log_exp]
  ring

/-- Exact closed-form expression for the cell-edge user ergodic communication rate `R̄_{k',i}`. -/
theorem ergodicRateEdge_eq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) (hα' : 0 < α' k) (hpc : 0 < pc) :
    ergodicRateEdge N α' R_T S pc k i = ergodicRateEdgeFormula (α' k) (effSNR R_T S pc i) := by
  have hσ : 0 < sigmaSq R_T S i := sigmaSq_pos R_T S i
  have hρ : 0 < effSNR R_T S pc i := by rw [effSNR_def]; exact div_pos hpc hσ
  have ha : 0 < α' k * effSNR R_T S pc i := mul_pos hα' hρ
  have hlaw := hasLaw_edgeGain (N := N) (M := M) (L := L) hK hN pc k
  have hf_meas : Measurable (fun y : ℝ ↦ Real.logb 2 (1 + (α' k * effSNR R_T S pc i) * y)) := by
    simp_rw [← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
  have hcomp : (fun ω : ISACSampleSpace N M L K ↦
      rateEdge α' R_T S pc (channelMat ω.1) k i) =
      (fun y : ℝ ↦ Real.logb 2 (1 + (α' k * effSNR R_T S pc i) * y)) ∘
        (fun ω ↦ edgeGain (channelMat ω.1) k) := by
    ext ω
    simp only [Function.comp_apply, rateEdge_def, sinrEdge_def, effSNR_def]
    congr 2; ring
  have hdiv_int : ∫ x in Ioi (0 : ℝ),
      Real.exp (-x) * (Real.log (1 + α' k * effSNR R_T S pc i * x) / Real.log 2) =
      (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.log (1 + α' k * effSNR R_T S pc i * x)) /
        Real.log 2 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [ergodicRateEdge_def, hcomp, hlaw.integral_comp hf_meas.aestronglyMeasurable,
    integral_expMeasure_eq_integral_Ioi zero_lt_one]
  simp only [one_mul, smul_eq_mul, ← Real.log_div_log]
  rw [hdiv_int, ergodicRateEdgeFormula_eq_expIntegralE1 hα' hρ,
    integral_Ioi_exp_neg_mul_log_one_add ha]

/-- `l`-th series term in the expansion of the ergodic group communication rate `R̄_{g,k,i}`. -/
def ergodicRateGroupSeriesTerm (N K : ℕ) (α_k α'_k ρ : ℝ) (l : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (l + antennaExcessSucc N K + 1),
    (((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (antennaExcessSucc N K) *
        Real.Gamma ((l + antennaExcessSucc N K : ℕ) : ℝ) * Real.logb 2 (Real.exp 1)) /
      ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
        ((l + antennaExcessSucc N K - n).factorial : ℝ) *
        (-(ρ * α'_k)) ^ (antennaExcessSucc N K + l - n))) *
    (-Real.exp (1 / (ρ * α'_k)) * Real.cauchyExpIntegral (-1 / (ρ * α'_k)) +
      ∑ j ∈ Finset.Icc 1 (antennaExcessSucc N K + l - n),
        ((j - 1).factorial : ℝ) * (-1 / (ρ * α'_k)) ^ (-(j : ℤ)))

/-- Unfolding lemma for `ergodicRateGroupSeriesTerm`. -/
theorem ergodicRateGroupSeriesTerm_def (N K : ℕ) (α_k α'_k ρ : ℝ) (l : ℕ) :
    ergodicRateGroupSeriesTerm N K α_k α'_k ρ l =
      ∑ n ∈ Finset.range (l + antennaExcessSucc N K + 1),
        (((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (antennaExcessSucc N K) *
            Real.Gamma ((l + antennaExcessSucc N K : ℕ) : ℝ) * Real.logb 2 (Real.exp 1)) /
          ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
            ((l + antennaExcessSucc N K - n).factorial : ℝ) *
            (-(ρ * α'_k)) ^ (antennaExcessSucc N K + l - n))) *
        (-Real.exp (1 / (ρ * α'_k)) * Real.cauchyExpIntegral (-1 / (ρ * α'_k)) +
          ∑ j ∈ Finset.Icc 1 (antennaExcessSucc N K + l - n),
            ((j - 1).factorial : ℝ) * (-1 / (ρ * α'_k)) ^ (-(j : ℤ))) := by rfl

/-- `T`-term partial sum approximation `f_{g,k,i}^T` to the ergodic group rate `R̄_{g,k,i}`. -/
def ergodicRateGroupApprox (N K : ℕ) (α_k α'_k ρ : ℝ) (T : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (T + 1), ergodicRateGroupSeriesTerm N K α_k α'_k ρ l

/-- Unfolding lemma for `ergodicRateGroupApprox`. -/
theorem ergodicRateGroupApprox_def (N K : ℕ) (α_k α'_k ρ : ℝ) (T : ℕ) :
    ergodicRateGroupApprox N K α_k α'_k ρ T =
      ∑ l ∈ Finset.range (T + 1), ergodicRateGroupSeriesTerm N K α_k α'_k ρ l := by rfl

private lemma integral_Ioi_groupGainTerm_mul_logb (N K : ℕ) {α_k α'_k ρ : ℝ}
    (hα' : 0 < α'_k) (hρ : 0 < ρ) (l : ℕ) :
    ∫ z in Ioi (0 : ℝ),
        groupGainTerm N K (α'_k / α_k) l z * Real.logb 2 (1 + (ρ * α'_k) * z) =
      ergodicRateGroupSeriesTerm N K α_k α'_k ρ l := by
  let ε := α'_k / α_k
  let m := l + antennaExcessSucc N K
  let a := ρ * α'_k
  have hm_pos : 0 < m := by dsimp only [m]; rw [antennaExcessSucc_def]; positivity
  have hm : 1 ≤ m := hm_pos
  have ha : 0 < a := mul_pos hρ hα'
  have hcongr : ∫ z in Ioi (0 : ℝ),
      groupGainTerm N K ε l z * Real.logb 2 (1 + a * z) =
      (((1 - ε) ^ l * ε ^ antennaExcessSucc N K) /
        ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * (m : ℝ) * Real.log 2)) *
        ∫ z in Ioi (0 : ℝ), z ^ m * Real.exp (-z) * Real.log (1 + a * z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    simp only [groupGainTerm, hz, ↓reduceIte, ← Real.log_div_log, m]; ring
  rw [hcongr]
  have hgr := integral_Ioi_pow_mul_exp_neg_mul_log_one_add hm ha
  have hGamma_div : Real.Gamma (m : ℝ) / (m.factorial : ℝ) = 1 / (m : ℝ) := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [hm', Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
    push_cast
    have hfac : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')
    have hm1 : (m' : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hm1]
  have hcoeff : ((1 - ε) ^ l * ε ^ antennaExcessSucc N K) /
      ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * (m : ℝ) * Real.log 2) =
      (((1 - ε) ^ l * ε ^ antennaExcessSucc N K * Real.logb 2 (Real.exp 1)) /
        ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ))) *
      (Real.Gamma (m : ℝ) / (m.factorial : ℝ)) := by
    rw [hGamma_div, ← Real.log_div_log, Real.log_exp]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hfac_l : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hfac_n : ((antennaExcess N K).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hlog2, hfac_l, hfac_n, hm_ne]
  rw [hcoeff, mul_assoc, hgr, ← mul_assoc, Finset.mul_sum, ergodicRateGroupSeriesTerm_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcomm : l + antennaExcessSucc N K = antennaExcessSucc N K + l :=
    Nat.add_comm l (antennaExcessSucc N K)
  dsimp only [m, ε, a]
  rw [hcomm]
  ring

/-- Infinite series expansion for the ergodic group communication rate `R̄_{g,k,i}`. -/
theorem hasSum_ergodicRateGroup {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) (hpc : 0 < pc) :
    HasSum (ergodicRateGroupSeriesTerm N K (α k) (α' k) (effSNR R_T S pc i))
      (ergodicRateGroup N α α' R_T S pc k i) := by
  let ε := α' k / α k
  let ρ := effSNR R_T S pc i
  let a := ρ * α' k
  have hε0 : 0 < ε := div_pos hα' hα
  have hε2 : ε < 2 := (div_lt_iff₀ hα).mpr (by linarith)
  have hσ : 0 < sigmaSq R_T S i := sigmaSq_pos R_T S i
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc hσ
  have ha : 0 < a := mul_pos hρ hα'
  have hlaw := hasLaw_groupGain (N := N) (M := M) (L := L) hK hN hα hα' pc k
  have hf_meas : Measurable (fun z : ℝ ↦ Real.logb 2 (1 + a * z)) := by
    simp_rw [← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
  have hcomp : (fun ω : ISACSampleSpace N M L K ↦
      rateGroup α α' R_T S pc (channelMat ω.1) k i) =
      (fun z : ℝ ↦ Real.logb 2 (1 + a * z)) ∘
        (fun ω ↦ (α k / α' k) * nearGain (channelMat ω.1) k + edgeGain (channelMat ω.1) k) := by
    ext ω
    simp only [Function.comp_apply, rateGroup_def, sinrGroup_def]
    congr 2
    have hpc_ne : pc ≠ 0 := hpc.ne'
    have hσ_ne : sigmaSq R_T S i ≠ 0 := hσ.ne'
    have hα'_ne : α' k ≠ 0 := hα'.ne'
    dsimp only [a, ρ]
    rw [effSNR_def]
    field_simp [hpc_ne, hσ_ne, hα'_ne]
  rw [ergodicRateGroup_def, hcomp, hlaw.integral_comp hf_meas.aestronglyMeasurable,
    integral_groupGainLaw_eq_Ioi hε0]
  refine (hasSum_integral_groupGainTerm_mul N K hε0 hε2 hf_meas
    (A := a / Real.log 2) le_rfl ?_).congr_fun
    (fun l ↦ (integral_Ioi_groupGainTerm_mul_logb N K hα' hρ l).symm)
  intro z hz
  rw [zero_mul, add_zero, abs_of_nonneg (logb_two_one_add_nonneg (mul_pos ha hz).le)]
  calc z ^ antennaExcessSucc N K * Real.logb 2 (1 + a * z)
      ≤ z ^ antennaExcessSucc N K * ((a * z) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (logb_two_one_add_le_div_log (mul_pos ha hz).le) (by positivity)
    _ = a / Real.log 2 * z ^ (antennaExcessSucc N K + 1) := by rw [pow_succ]; ring

/-- Convergence of the `T`-term partial sum `ergodicRateGroupApprox` to `ergodicRateGroup`. -/
theorem tendsto_ergodicRateGroupApprox_atTop {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) (hpc : 0 < pc) :
    Tendsto (ergodicRateGroupApprox N K (α k) (α' k) (effSNR R_T S pc i))
      atTop (𝓝 (ergodicRateGroup N α α' R_T S pc k i)) := by
  have hsum := hasSum_ergodicRateGroup (N := N) (M := M) (L := L) hK hN α α' R_T S pc k i
    hα hα' hε hpc
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Exact infinite-series identity `R̄_{g,k,i} = ∑' l, ergodicRateGroupSeriesTerm ... l`. -/
theorem ergodicRateGroup_eq_tsum {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) (hpc : 0 < pc) :
    ergodicRateGroup N α α' R_T S pc k i =
      ∑' l, ergodicRateGroupSeriesTerm N K (α k) (α' k) (effSNR R_T S pc i) l :=
  (hasSum_ergodicRateGroup hK hN α α' R_T S pc k i hα hα' hε hpc).tsum_eq.symm

/-- `T`-term series approximation to the near-user ergodic rate `R̄_{k,i}`. -/
def ergodicRateNearApprox (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) (T : ℕ) : ℝ :=
  ergodicRateGroupApprox N K (α k) (α' k) (effSNR R_T S pc i) T -
    ergodicRateEdge N α' R_T S pc k i

/-- Unfolding lemma for `ergodicRateNearApprox`. -/
theorem ergodicRateNearApprox_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) (T : ℕ) :
    ergodicRateNearApprox N α α' R_T S pc k i T =
      ergodicRateGroupApprox N K (α k) (α' k) (effSNR R_T S pc i) T -
        ergodicRateEdge N α' R_T S pc k i := by rfl

/-- Convergence of `ergodicRateNearApprox` to the near-user ergodic rate `R̄_{k,i}`. -/
theorem tendsto_ergodicRateNearApprox_atTop {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L)
    (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) (hpc : 0 < pc) :
    Tendsto (ergodicRateNearApprox N α α' R_T S pc k i)
      atTop (𝓝 (ergodicRateNear N α α' R_T S pc k i)) := by
  have hgrp := tendsto_ergodicRateGroupApprox_atTop (N := N) (M := M) (L := L) hK hN
    α α' R_T S pc k i hα hα' hε hpc
  have heq : ergodicRateNear N α α' R_T S pc k i =
      ergodicRateGroup N α α' R_T S pc k i - ergodicRateEdge N α' R_T S pc k i := by
    linarith [ergodicRateGroup_eq_add (N := N) α α' R_T S pc k i hα.le hα'.le hpc.le]
  rw [heq]
  exact hgrp.sub_const _

end ClosedFormAndSeries

end Papers.arxiv_2201_01422
