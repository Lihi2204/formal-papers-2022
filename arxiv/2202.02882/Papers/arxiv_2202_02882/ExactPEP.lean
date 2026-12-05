module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Seifi, Amir K. Khandani, "Diversity
   Multiplexing Trade-off and Selection Gain in Media-Based Modulation", arXiv:2202.02882 (v1),
   https://arxiv.org/abs/2202.02882. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02882.Defs
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Exact Ensemble Pairwise Error Probability for Rayleigh-Fading SIMO-MBM

This module formalizes Section 3 of Seifi and Khandani on the exact
ensemble-averaged pairwise error probability (PEP) of a $1 \times N_r$ SIMO Media-Based
Modulation (MBM) system over static Rayleigh fading:

1. Under the i.i.d. Gaussian MBM ensemble $\mathbf{h}_0, \dots, \mathbf{h}_{M-1} \sim
   \mathcal{N}(0, \mathsf{snr}\, I_n)$ with $\mathsf{snr} > 0$, the normalized squared Euclidean
   distance $\lVert \mathbf{h}_{m_0} - \mathbf{h}_{m_1} \rVert^2 / (2 \mathsf{snr})$ for
   $m_0 \ne m_1$ follows a chi-squared distribution with $n$ degrees of freedom, and the ensemble
   expectation of the conditional pairwise error probability $Q(\lVert \mathbf{h}_{m_0} -
   \mathbf{h}_{m_1} \rVert / 2)$ equals `exactPEPIntegral n snr`.
2. For $n = 2 N_r$ real dimensions ($N_r \ge 1$) and $c = \mathsf{snr} / 2 > 0$, evaluating the
   chi-squared $Q$-function integral yields the Alouini–Goldsmith closed-form finite sum
   $$\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} = [P(c)]^{N_r} \sum_{k=0}^{N_r - 1}
   \binom{N_r - 1 + k}{k} [1 - P(c)]^k, \qquad P(c) := \frac{1}{2}\left(1 -
   \sqrt{\frac{c}{1 + c}}\right).$$

## Main declarations

- `Papers.arxiv_2202_02882.hasLaw_norm_sub_sq_div_two_mul_snr`: chi-squared law of
  $\lVert \mathbf{h}_{m_0} - \mathbf{h}_{m_1} \rVert^2 / (2\mathsf{snr})$ under the MBM ensemble.
- `Papers.arxiv_2202_02882.ensemble_pairwiseError_integral_eq` and
  `Papers.arxiv_2202_02882.ensemble_pairwiseError_integral_finTwo_eq`: ensemble expectation
  identity $\mathbb{E}[Q(\lVert \mathbf{h}_0 - \mathbf{h}_1 \rVert / 2)] =
  \mathrm{exactPEPIntegral}(n, \mathsf{snr})$.
- `Papers.arxiv_2202_02882.alouiniGoldsmithP` and
  `Papers.arxiv_2202_02882.exactPEPClosedSum`: Alouini–Goldsmith parameter $P(c)$ and finite-sum
  closed form.
- `Papers.arxiv_2202_02882.exactPEPIntegral_two_mul_eq_closedSum`: equality between
  `exactPEPIntegral (realDim Nr) snr` and `exactPEPClosedSum Nr (halfSnr snr)` for $N_r \ge 1$
  and $\mathsf{snr} > 0$.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 3 (, lines 108–130):
    - Ensemble chi-squared reduction and `\eqref{integral_exact}` (lines 119–124):
      `hasLaw_norm_sub_sq_div_two_mul_snr`, `ensemble_pairwiseError_integral_eq`,
      `ensemble_pairwiseError_integral_finTwo_eq`.
    - Alouini–Goldsmith closed-form PEP (equations `(127)`–`(129)`, lines 125–130):
      `alouiniGoldsmithP`, `exactPEPClosedSum`, `exactPEPIntegral_two_mul_eq_closedSum`.

## Formalization Notes

See `README.md#formalization-notes`. In Section 5.2 (lines 296–299), replacing the PEP
integral via `(142)` omits a factor of `2` bounding `1 + (n*i + 1) / ((n*i + 2) * c) ≤ 2`, which
causes eq. `(299)` to fail even when `(n + 1) / ((n + 2) * c) ≤ 1`
(`errata_eq299_pep_step_counterexample`).
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Ensemble Pairwise Error Probability Expectation Identity -/

private def sigmaFinSwap (M n : ℕ) : (_ : Fin n) × Fin M ≃ (_ : Fin M) × Fin n where
  toFun p := ⟨p.2, p.1⟩
  invFun p := ⟨p.2, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def swapEnsembleMeasEquiv (M n : ℕ) :
    (Fin M → Fin n → ℝ) ≃ᵐ (Fin n → Fin M → ℝ) :=
  (MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin n) ↦ ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin M ↦ ℝ)
      (sigmaFinSwap M n).symm).trans
      (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin M) ↦ ℝ)))

private lemma swapEnsembleMeasEquiv_apply (M n : ℕ) (h : Fin M → Fin n → ℝ) (d : Fin n)
    (m : Fin M) :
    swapEnsembleMeasEquiv M n h d m = h m d :=
  rfl

private lemma measurePreserving_swapEnsembleMeasEquiv (M n : ℕ) (snr : ℝ≥0) :
    MeasurePreserving (swapEnsembleMeasEquiv M n) (mbmEnsembleMeasure M n snr)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin M ↦ gaussianReal 0 snr) := by
  rw [mbmEnsembleMeasure_def]
  simp_rw [mbmPointMeasure_def]
  unfold swapEnsembleMeasEquiv
  have h1 := (TauCeti.measurePreserving_piCurry
    (fun (_ : Fin M) (_ : Fin n) ↦ gaussianReal 0 snr)).symm
  have h2 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : (_ : Fin n) × Fin M ↦ gaussianReal 0 snr) (sigmaFinSwap M n).symm
  have h3 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin n) (_ : Fin M) ↦ gaussianReal 0 snr)
  exact h3.comp (h2.comp h1)

private lemma hasLaw_coord_diff_div_sqrt {M : ℕ} (snr : ℝ≥0) (hsnr : 0 < snr)
    {m₀ m₁ : Fin M} (hne : m₀ ≠ m₁) :
    HasLaw (fun v : Fin M → ℝ ↦ (v m₀ - v m₁) / Real.sqrt (2 * (snr : ℝ)))
      (gaussianReal 0 1) (Measure.pi fun _ : Fin M ↦ gaussianReal 0 snr) := by
  let μ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 snr
  have h0 : HasLaw (fun v : Fin M → ℝ ↦ v m₀) (gaussianReal 0 snr) μ :=
    (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 snr) m₀).hasLaw
  have h1 : HasLaw (fun v : Fin M → ℝ ↦ v m₁) (gaussianReal 0 snr) μ :=
    (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 snr) m₁).hasLaw
  have hindep : IndepFun (fun v : Fin M → ℝ ↦ v m₀) (fun v : Fin M → ℝ ↦ v m₁) μ :=
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hneg1 : HasLaw (fun v : Fin M → ℝ ↦ -v m₁) (gaussianReal 0 snr) μ := by
    refine ⟨h1.aemeasurable.neg, ?_⟩
    have hcomp : (fun v : Fin M → ℝ ↦ -v m₁) = (fun x : ℝ ↦ (-1 : ℝ) * x) ∘ (fun v ↦ v m₁) := by
      ext v
      simp
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (-1 : ℝ)).aemeasurable
      h1.aemeasurable, h1.map_eq, ProbabilityTheory.gaussianReal_map_const_mul]
    simp
  have hindep_neg : IndepFun (fun v : Fin M → ℝ ↦ v m₀) (fun v : Fin M → ℝ ↦ -v m₁) μ :=
    hindep.comp measurable_id measurable_neg
  have hsub : HasLaw (fun v : Fin M → ℝ ↦ v m₀ - v m₁) (gaussianReal 0 (snr + snr)) μ := by
    refine ⟨h0.aemeasurable.sub h1.aemeasurable, ?_⟩
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hindep_neg h0 hneg1
    have hfn : ((fun v : Fin M → ℝ ↦ v m₀) + fun v : Fin M → ℝ ↦ -v m₁) =
        fun v : Fin M → ℝ ↦ v m₀ - v m₁ := by
      ext v
      simp [sub_eq_add_neg]
    rw [← hfn, hadd, add_zero]
  let a : ℝ := (Real.sqrt (2 * (snr : ℝ)))⁻¹
  have h2snr_pos : 0 < 2 * (snr : ℝ) := by positivity
  have ha_sq : a ^ 2 * (2 * (snr : ℝ)) = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt h2snr_pos.le, inv_mul_cancel₀ h2snr_pos.ne']
  have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * (snr + snr) = 1 := by
    ext
    push_cast
    linarith [ha_sq]
  refine ⟨(hsub.aemeasurable.div_const _), ?_⟩
  have hcomp : (fun v : Fin M → ℝ ↦ (v m₀ - v m₁) / Real.sqrt (2 * (snr : ℝ))) =
      (fun x : ℝ ↦ a * x) ∘ (fun v ↦ v m₀ - v m₁) := by
    ext v
    simp [a, div_eq_mul_inv, mul_comm]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
    hsub.aemeasurable, hsub.map_eq, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, hvar]

/-- For distinct constellation indices $m_0 \ne m_1$ under the Rayleigh-fading MBM ensemble
$(\mathbf{h}_0, \dots, \mathbf{h}_{M-1}) \sim \mathcal{N}(0, \mathsf{snr}\, I_n)^{\otimes M}$
with $\mathsf{snr} > 0$, the normalized squared Euclidean distance
$\lVert \mathbf{h}_{m_0} - \mathbf{h}_{m_1} \rVert^2 / (2\mathsf{snr})$ follows a chi-squared
distribution with $n$ degrees of freedom. -/
theorem hasLaw_norm_sub_sq_div_two_mul_snr {M n : ℕ} {snr : ℝ≥0} (hsnr : 0 < snr)
    {m₀ m₁ : Fin M} (hne : m₀ ≠ m₁) :
    HasLaw (fun h : Fin M → Fin n → ℝ ↦
      ‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ ^ 2 / (2 * (snr : ℝ)))
      (TauCeti.Probability.chiSquaredMeasure n) (mbmEnsembleMeasure M n snr) := by
  let f : (Fin M → ℝ) → ℝ := fun v ↦ (v m₀ - v m₁) / Real.sqrt (2 * (snr : ℝ))
  have hf_meas : Measurable f :=
    ((measurable_pi_apply m₀).sub (measurable_pi_apply m₁)).div_const _
  have hf_mp : MeasurePreserving f (Measure.pi fun _ : Fin M ↦ gaussianReal 0 snr)
      (gaussianReal 0 1) :=
    ⟨hf_meas, (hasLaw_coord_diff_div_sqrt snr hsnr hne).map_eq⟩
  have hpi_mp : MeasurePreserving (fun g : Fin n → Fin M → ℝ ↦ fun d : Fin n ↦ f (g d))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin M ↦ gaussianReal 0 snr)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hf_mp
  have hcomp_mp := hpi_mp.comp (measurePreserving_swapEnsembleMeasEquiv M n snr)
  have hsum_meas : Measurable (fun y : Fin n → ℝ ↦ ∑ d : Fin n, y d ^ 2) :=
    Finset.measurable_sum Finset.univ fun d _ ↦ (measurable_pi_apply d).pow_const 2
  have h2snr_pos : 0 < 2 * (snr : ℝ) := by positivity
  have hfn_eq : (fun h : Fin M → Fin n → ℝ ↦
      ‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ ^ 2 / (2 * (snr : ℝ))) =
      (fun y : Fin n → ℝ ↦ ∑ d : Fin n, y d ^ 2) ∘
        ((fun g : Fin n → Fin M → ℝ ↦ fun d : Fin n ↦ f (g d)) ∘ swapEnsembleMeasEquiv M n) := by
    ext h
    simp only [Function.comp_apply, swapEnsembleMeasEquiv_apply, f, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_pow, Real.sq_sqrt h2snr_pos.le]
  refine ⟨?_, ?_⟩
  · rw [hfn_eq]
    exact (hsum_meas.comp hcomp_mp.measurable).aemeasurable
  · rw [hfn_eq, ← Measure.map_map hsum_meas hcomp_mp.measurable, hcomp_mp.map_eq,
      TauCeti.Probability.map_sum_sq_pi_gaussianReal (1 : ℝ≥0)]
    simp

/-- Integrability of the conditional pairwise error probability $Q(\lVert \mathbf{h}_{m_0} -
\mathbf{h}_{m_1} \rVert / 2)$ under the MBM ensemble measure. -/
theorem integrable_gaussianQ_norm_sub_div_two (M n : ℕ) (snr : ℝ≥0) (m₀ m₁ : Fin M) :
    Integrable (fun h : Fin M → Fin n → ℝ ↦
      gaussianQ (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ / 2))
      (mbmEnsembleMeasure M n snr) := by
  have hcont : Continuous (fun h : Fin M → Fin n → ℝ ↦
      gaussianQ (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ / 2)) := by
    refine continuous_gaussianQ.comp (Continuous.div_const ?_ 2)
    have h0 : Continuous (fun h : Fin M → Fin n → ℝ ↦ WithLp.toLp 2 (h m₀)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_apply m₀)
    have h1 : Continuous (fun h : Fin M → Fin n → ℝ ↦ WithLp.toLp 2 (h m₁)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_apply m₁)
    exact (h0.sub h1).norm
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]
  exact (gaussianQ_lt_one _).le

/-- Ensemble expectation identity (`\eqref{integral_exact}`): for $n \ge 1$, $\mathsf{snr} > 0$,
and distinct constellation indices $m_0 \ne m_1$,
$$\mathbb{E}\!\left[Q\!\left(\frac{\lVert \mathbf{h}_{m_0} - \mathbf{h}_{m_1}
  \rVert}{2}\right)\right]
  = \int_0^\infty Q\!\left(\sqrt{\frac{\mathsf{snr}\, x}{2}}\right) f(x; n)\, \mathrm{d}x.$$ -/
theorem ensemble_pairwiseError_integral_eq {M n : ℕ} (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr)
    {m₀ m₁ : Fin M} (hne : m₀ ≠ m₁) :
    ∫ h : Fin M → Fin n → ℝ,
        gaussianQ (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ / 2)
      ∂mbmEnsembleMeasure M n snr = exactPEPIntegral n snr := by
  have hsnr_pos : (0 : ℝ) < snr := NNReal.coe_pos.mpr hsnr
  have hlaw := hasLaw_norm_sub_sq_div_two_mul_snr (M := M) (n := n) hsnr hne
  have hcont : Continuous (fun x : ℝ ↦ gaussianQ (Real.sqrt ((snr : ℝ) * x / 2))) :=
    continuous_gaussianQ.comp
      (Real.continuous_sqrt.comp ((continuous_id.const_mul (snr : ℝ)).div_const 2))
  have hcomp_eq : (fun h : Fin M → Fin n → ℝ ↦
      gaussianQ (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ / 2)) =
      (fun x : ℝ ↦ gaussianQ (Real.sqrt ((snr : ℝ) * x / 2))) ∘
        (fun h : Fin M → Fin n → ℝ ↦
          ‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ ^ 2 / (2 * (snr : ℝ))) := by
    ext h
    simp only [Function.comp_apply]
    congr 1
    have harg : (snr : ℝ) *
        (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ ^ 2 / (2 * (snr : ℝ))) / 2 =
        (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h m₁)‖ / 2) ^ 2 := by
      field_simp [hsnr_pos.ne']
    rw [harg, Real.sqrt_sq (div_nonneg (norm_nonneg _) zero_le_two)]
  rw [exactPEPIntegral_eq_integral_chiSquaredMeasure hn (snr : ℝ),
    ← hlaw.integral_comp hcont.aestronglyMeasurable, hcomp_eq]

/-- Two-codeword specialization of `ensemble_pairwiseError_integral_eq` for
$\mathbf{h}_0, \mathbf{h}_1 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \mathsf{snr}\, I_n)$. -/
theorem ensemble_pairwiseError_integral_finTwo_eq {n : ℕ} (hn : 1 ≤ n)
    {snr : ℝ≥0} (hsnr : 0 < snr) :
    ∫ h : Fin 2 → Fin n → ℝ,
        gaussianQ (‖WithLp.toLp 2 (h 0) - WithLp.toLp 2 (h 1)‖ / 2)
      ∂mbmEnsembleMeasure 2 n snr = exactPEPIntegral n snr :=
  ensemble_pairwiseError_integral_eq hn hsnr Fin.zero_ne_one

/-! ### Alouini–Goldsmith Closed-Form Finite-Sum PEP -/

/-- Alouini–Goldsmith auxiliary parameter (equation `(129)`):
$$P(c) := \frac{1}{2}\left(1 - \sqrt{\frac{c}{1 + c}}\right).$$ -/
noncomputable def alouiniGoldsmithP (c : ℝ) : ℝ :=
  (1 - Real.sqrt (c / (1 + c))) / 2

theorem alouiniGoldsmithP_def (c : ℝ) :
    alouiniGoldsmithP c = (1 - Real.sqrt (c / (1 + c))) / 2 := by
  unfold alouiniGoldsmithP; rfl

theorem alouiniGoldsmithP_pos {c : ℝ} (hc : 0 < c) : 0 < alouiniGoldsmithP c := by
  rw [alouiniGoldsmithP_def]
  have h1 : c / (1 + c) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h2 : Real.sqrt (c / (1 + c)) < 1 := by
    calc Real.sqrt (c / (1 + c)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) h1
      _ = 1 := Real.sqrt_one
  linarith

theorem alouiniGoldsmithP_lt_half {c : ℝ} (hc : 0 < c) : alouiniGoldsmithP c < 1 / 2 := by
  rw [alouiniGoldsmithP_def]
  have h1 : 0 < Real.sqrt (c / (1 + c)) := Real.sqrt_pos.mpr (by positivity)
  linarith

theorem alouiniGoldsmithP_lt_one {c : ℝ} (hc : 0 < c) : alouiniGoldsmithP c < 1 :=
  lt_trans (alouiniGoldsmithP_lt_half hc) (by norm_num)

theorem one_sub_two_mul_alouiniGoldsmithP (c : ℝ) :
    1 - 2 * alouiniGoldsmithP c = Real.sqrt (c / (1 + c)) := by
  rw [alouiniGoldsmithP_def]
  ring

theorem alouiniGoldsmithP_mul_one_sub {c : ℝ} (hc : 0 ≤ c) :
    alouiniGoldsmithP c * (1 - alouiniGoldsmithP c) = 1 / (4 * (1 + c)) := by
  rw [alouiniGoldsmithP_def]
  have hsq : Real.sqrt (c / (1 + c)) ^ 2 = c / (1 + c) := Real.sq_sqrt (by positivity)
  have h1c : (1 + c) ≠ 0 := by linarith
  calc ((1 - Real.sqrt (c / (1 + c))) / 2) * (1 - (1 - Real.sqrt (c / (1 + c))) / 2)
      = (1 - Real.sqrt (c / (1 + c)) ^ 2) / 4 := by ring
    _ = (1 - c / (1 + c)) / 4 := by rw [hsq]
    _ = 1 / (4 * (1 + c)) := by field_simp [h1c]; ring

/-- Alouini–Goldsmith closed-form finite sum (equation `(127)`) for $n = 2 N_r$ real dimensions:
$$[P(c)]^{N_r} \sum_{k=0}^{N_r - 1} \binom{N_r - 1 + k}{k} [1 - P(c)]^k.$$ -/
noncomputable def exactPEPClosedSum (Nr : ℕ) (c : ℝ) : ℝ :=
  alouiniGoldsmithP c ^ Nr *
    ∑ k ∈ Finset.range Nr, ((Nr - 1 + k).choose k : ℝ) * (1 - alouiniGoldsmithP c) ^ k

theorem exactPEPClosedSum_def (Nr : ℕ) (c : ℝ) :
    exactPEPClosedSum Nr c = alouiniGoldsmithP c ^ Nr *
      ∑ k ∈ Finset.range Nr, ((Nr - 1 + k).choose k : ℝ) * (1 - alouiniGoldsmithP c) ^ k := by
  unfold exactPEPClosedSum; rfl

@[simp]
theorem exactPEPClosedSum_one (c : ℝ) : exactPEPClosedSum 1 c = alouiniGoldsmithP c := by
  simp [exactPEPClosedSum_def]

private lemma two_mul_choose_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose m = (2 * m).choose m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have h1 : 2 * (k + 1) - 1 = k + (k + 1) := by omega
  have h2 : 2 * (k + 1) = (k + (k + 1)) + 1 := by omega
  rw [h1, h2, Nat.choose_succ_succ (k + (k + 1)) k, Nat.choose_symm_add]
  ring

private lemma closedSum_step_recurrence {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    p * (p ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), ((m + k).choose k : ℝ) * (1 - p) ^ k) =
      p * (p ^ m * ∑ k ∈ Finset.range m, ((m - 1 + k).choose k : ℝ) * (1 - p) ^ k -
        (1 - 2 * p) * ((2 * m).choose m : ℝ) * (p * (1 - p)) ^ m / 2) := by
  set q : ℝ := 1 - p
  have hpq : p = 1 - q := by dsimp only [q]; ring
  set A : ℝ := ∑ k ∈ Finset.range (m + 1), ((m + k).choose k : ℝ) * q ^ k
  set B : ℝ := ∑ k ∈ Finset.range m, ((m - 1 + k).choose k : ℝ) * q ^ k
  have hpascal : A = B + ((2 * m - 1).choose m : ℝ) * q ^ m +
      q * (A - ((2 * m).choose m : ℝ) * q ^ m) := by
    have hsplit_A : A = ((m + 0).choose 0 : ℝ) * q ^ 0 +
        ∑ k ∈ Finset.range m, ((m + (k + 1)).choose (k + 1) : ℝ) * q ^ (k + 1) := by
      dsimp only [A]
      rw [Finset.sum_range_succ']
      ring
    have hsplit_B : ∑ k ∈ Finset.range (m + 1), ((m - 1 + k).choose k : ℝ) * q ^ k =
        B + ((m - 1 + m).choose m : ℝ) * q ^ m := by
      dsimp only [B]
      rw [Finset.sum_range_succ]
    have hsplit_B' : ∑ k ∈ Finset.range (m + 1), ((m - 1 + k).choose k : ℝ) * q ^ k =
        ((m - 1 + 0).choose 0 : ℝ) * q ^ 0 +
          ∑ k ∈ Finset.range m, ((m - 1 + (k + 1)).choose (k + 1) : ℝ) * q ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hsum_eq : ∑ k ∈ Finset.range m, ((m + (k + 1)).choose (k + 1) : ℝ) * q ^ (k + 1) =
        (∑ k ∈ Finset.range m, ((m - 1 + (k + 1)).choose (k + 1) : ℝ) * q ^ (k + 1)) +
          q * ∑ k ∈ Finset.range m, ((m + k).choose k : ℝ) * q ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx : m + (k + 1) = (m - 1 + (k + 1)) + 1 := by omega
      have hidx2 : m - 1 + (k + 1) = m + k := by omega
      rw [hidx, Nat.choose_succ_succ, Nat.cast_add, hidx2]
      ring
    have hA_tail : ∑ k ∈ Finset.range m, ((m + k).choose k : ℝ) * q ^ k =
        A - ((2 * m).choose m : ℝ) * q ^ m := by
      have hA_succ : A = (∑ k ∈ Finset.range m, ((m + k).choose k : ℝ) * q ^ k) +
          ((m + m).choose m : ℝ) * q ^ m := by
        dsimp only [A]
        rw [Finset.sum_range_succ]
      have hmm : m + m = 2 * m := by omega
      rw [hmm] at hA_succ
      linarith
    have hm_sub : m - 1 + m = 2 * m - 1 := by omega
    rw [hm_sub] at hsplit_B
    rw [hA_tail] at hsum_eq
    have h0_eq : ((m + 0).choose 0 : ℝ) * q ^ 0 = ((m - 1 + 0).choose 0 : ℝ) * q ^ 0 := by simp
    linarith [hsplit_A, hsplit_B, hsplit_B', hsum_eq, h0_eq]
  have hchoose : ((2 * m - 1).choose m : ℝ) = ((2 * m).choose m : ℝ) / 2 := by
    have hnat : (2 * ((2 * m - 1).choose m : ℝ)) = ((2 * m).choose m : ℝ) := by
      exact_mod_cast two_mul_choose_two_mul_sub_one hm
    linarith
  have hrel : p * A = B + (p - 1 / 2) * ((2 * m).choose m : ℝ) * q ^ m := by
    calc p * A = (1 - q) * A := by rw [hpq]
      _ = A - q * A := by ring
      _ = B + (((2 * m - 1).choose m : ℝ) - q * ((2 * m).choose m : ℝ)) * q ^ m := by
          linarith [hpascal]
      _ = B + (p - 1 / 2) * ((2 * m).choose m : ℝ) * q ^ m := by
          rw [hchoose]
          dsimp only [q]
          ring
  calc p * (p ^ (m + 1) * A)
      = p ^ (m + 1) * (p * A) := by ring
    _ = p ^ (m + 1) * (B + (p - 1 / 2) * ((2 * m).choose m : ℝ) * q ^ m) := by rw [hrel]
    _ = p * (p ^ m * B - (1 - 2 * p) * ((2 * m).choose m : ℝ) * (p * q) ^ m / 2) := by
        rw [pow_succ, mul_pow]
        ring

/-- Algebraic binomial identity linking the Alouini–Goldsmith finite sum and the central binomial
partial sum for every $N_r \ge 1$ and $p \in \mathbb{R}$:
$$p^{N_r} \sum_{k=0}^{N_r - 1} \binom{N_r - 1 + k}{k} (1 - p)^k =
\frac{1}{2}\left(1 - (1 - 2p) \sum_{j=0}^{N_r - 1} \binom{2j}{j} [p(1 - p)]^j\right).$$ -/
theorem closedSum_binomial_identity {Nr : ℕ} (hNr : 1 ≤ Nr) (p : ℝ) :
    p ^ Nr * ∑ k ∈ Finset.range Nr, ((Nr - 1 + k).choose k : ℝ) * (1 - p) ^ k =
      (1 - (1 - 2 * p) *
        ∑ j ∈ Finset.range Nr, ((2 * j).choose j : ℝ) * (p * (1 - p)) ^ j) / 2 := by
  induction Nr, hNr using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    by_cases hp : p = 0
    · subst hp
      have hsum0 :
          ∑ j ∈ Finset.range (m + 1), ((2 * j).choose j : ℝ) * (0 * (1 - 0)) ^ j = 1 := by
        rw [Finset.sum_range_succ']
        simp [zero_pow]
      rw [hsum0]
      simp
    · refine mul_left_cancel₀ hp ?_
      simp only [Nat.add_sub_cancel]
      rw [closedSum_step_recurrence hm p, ih, Finset.sum_range_succ]
      ring

private lemma integral_Ioi_pow_two_mul_exp_neg_mul_sq (j : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * j) * Real.exp (-(α * t ^ 2)) =
      (1 / 2 : ℝ) * α ^ (-((j : ℝ) + 1 / 2)) *
        (((2 * j).factorial : ℝ) * Real.sqrt Real.pi / (4 ^ j * (j.factorial : ℝ))) := by
  let g : ℝ → ℝ := fun s ↦ s ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-(α * s))
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) zero_lt_two
  have hcongr : ∫ t in Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • g (t ^ (2 : ℝ)) =
      ∫ t in Ioi (0 : ℝ), 2 * (t ^ (2 * j) * Real.exp (-(α * t ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g, smul_eq_mul]
    have hpow2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
    have hpow_comb : t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ (((j : ℝ) + 1 / 2) - 1) =
        t ^ (2 * j : ℕ) := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_natCast t (2 * j)]
      congr 1
      push_cast
      ring
    calc 2 * t ^ ((2 : ℝ) - 1) * ((t ^ (2 : ℝ)) ^ (((j : ℝ) + 1 / 2) - 1) *
          Real.exp (-(α * t ^ (2 : ℝ))))
        = 2 * ((t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ (((j : ℝ) + 1 / 2) - 1)) *
            Real.exp (-(α * t ^ (2 : ℝ)))) := by ring
      _ = 2 * (t ^ (2 * j) * Real.exp (-(α * t ^ 2))) := by rw [hpow_comb, hpow2]
  rw [hcongr, integral_const_mul] at hcomp
  have hs_pos : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
  have hlaplace := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hs_pos hα
  rw [hlaplace, Real.Gamma_nat_add_half_eq_factorial j] at hcomp
  linarith

private lemma integrableOn_Ioi_pow_two_mul_exp_neg_mul_sq (j : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * j) * Real.exp (-(α * t ^ 2))) (Ioi 0) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-(α * u))
  have hint_u : IntegrableOn φ (Ioi 0) := by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
    exact Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hpos hα le_rfl
  have hcomp_int := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff' (f := φ) two_ne_zero).mpr hint_u
  refine hcomp_int.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only [φ, smul_eq_mul]
  have hpow2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
  have hpow_comb : t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ (((j : ℝ) + 1 / 2) - 1) =
      t ^ (2 * j : ℕ) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_natCast t (2 * j)]
    congr 1
    push_cast
    ring
  calc t ^ ((2 : ℝ) - 1) * ((t ^ (2 : ℝ)) ^ (((j : ℝ) + 1 / 2) - 1) *
        Real.exp (-(α * t ^ (2 : ℝ))))
      = (t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ (((j : ℝ) + 1 / 2) - 1)) *
          Real.exp (-(α * t ^ (2 : ℝ))) := by ring
    _ = t ^ (2 * j) * Real.exp (-(α * t ^ 2)) := by rw [hpow_comb, hpow2]

private lemma integrableOn_Ioi_exp_neg_sq_div_two :
    IntegrableOn (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) (Ioi 0) := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      volume := by
    refine (h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring_nf
  exact h2.integrableOn

private lemma exactPEPIntegral_two_mul_eq_integral_u {Nr : ℕ} (hNr : 1 ≤ Nr) {c : ℝ} :
    exactPEPIntegral (realDim Nr) (2 * c) =
      ∫ u in Ioi (0 : ℝ), gaussianQ (Real.sqrt (2 * c * u)) *
        (u ^ (Nr - 1) * Real.exp (-u) / ((Nr - 1).factorial : ℝ)) := by
  rw [exactPEPIntegral_def, realDim_eq]
  have hgamma : Real.Gamma (Nr : ℝ) = ((Nr - 1).factorial : ℝ) := by
    have hNr_eq : (Nr : ℝ) = ((Nr - 1 : ℕ) : ℝ) + 1 := by
      have : Nr = (Nr - 1) + 1 := by omega
      exact_mod_cast this
    rw [hNr_eq, Real.Gamma_nat_eq_factorial]
  have hpdf : ∀ x : ℝ, 0 < x →
      TauCeti.Probability.chiSquaredPDFReal ((2 * Nr : ℕ) : ℝ) x =
        (2 ^ Nr * ((Nr - 1).factorial : ℝ))⁻¹ * x ^ (Nr - 1) * Real.exp (-x / 2) := by
    intro x hx
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
    have hdim : ((2 * Nr : ℕ) : ℝ) / 2 = (Nr : ℝ) := by push_cast; ring
    have hexp : (Nr : ℝ) - 1 = ((Nr - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hNr, Nat.cast_one]
    rw [hdim, Real.rpow_natCast, hgamma, hexp, Real.rpow_natCast, div_eq_inv_mul]
    ring
  have hcongr : ∫ x in Ioi (0 : ℝ),
      gaussianQ (Real.sqrt (2 * c * x / 2)) *
        TauCeti.Probability.chiSquaredPDFReal ((2 * Nr : ℕ) : ℝ) x =
      ∫ x in Ioi (0 : ℝ),
        gaussianQ (Real.sqrt (c * x)) *
          ((2 ^ Nr * ((Nr - 1).factorial : ℝ))⁻¹ * x ^ (Nr - 1) * Real.exp (-x / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [hpdf x hx, show 2 * c * x / 2 = c * x by ring]
  rw [hcongr]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ gaussianQ (Real.sqrt (c * x)) *
      ((2 ^ Nr * ((Nr - 1).factorial : ℝ))⁻¹ * x ^ (Nr - 1) * Real.exp (-x / 2)))
    (0 : ℝ) (two_pos : (0 : ℝ) < 2)
  rw [mul_zero, smul_eq_mul] at hscale
  have hfact_ne : ((Nr - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : (2 : ℝ) ^ Nr ≠ 0 := pow_ne_zero Nr two_ne_zero
  have hsimp : ∫ u in Ioi (0 : ℝ),
      gaussianQ (Real.sqrt (c * (2 * u))) *
        ((2 ^ Nr * ((Nr - 1).factorial : ℝ))⁻¹ * (2 * u) ^ (Nr - 1) * Real.exp (-(2 * u) / 2)) =
      (2 : ℝ)⁻¹ * ∫ u in Ioi (0 : ℝ), gaussianQ (Real.sqrt (2 * c * u)) *
        (u ^ (Nr - 1) * Real.exp (-u) / ((Nr - 1).factorial : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hpow_split : (2 : ℝ) ^ Nr = 2 * 2 ^ (Nr - 1) := by
      have : Nr = (Nr - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have harg : c * (2 * u) = 2 * c * u := by ring
    rw [harg, mul_pow, hpow_split]
    field_simp [hfact_ne, hpow_ne]
  rw [hsimp] at hscale
  linarith

private lemma inner_gamma_integral_Iio {Nr : ℕ} (hNr : 1 ≤ Nr) {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), (Iio a).indicator
      (fun u : ℝ ↦ u ^ (Nr - 1) * Real.exp (-u) / ((Nr - 1).factorial : ℝ)) u =
      1 - Real.exp (-a) * ∑ j ∈ Finset.range Nr, a ^ j / (j.factorial : ℝ) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (Nr - 1) * Real.exp (-u) / ((Nr - 1).factorial : ℝ)
  have hfact_ne : ((Nr - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hgamma : Real.Gamma (Nr : ℝ) = ((Nr - 1).factorial : ℝ) := by
    have hNr_eq : (Nr : ℝ) = ((Nr - 1 : ℕ) : ℝ) + 1 := by
      have : Nr = (Nr - 1) + 1 := by omega
      exact_mod_cast this
    rw [hNr_eq, Real.Gamma_nat_eq_factorial]
  have hφ_eq : ∀ u : ℝ, 0 < u → φ u = (((Nr - 1).factorial : ℝ))⁻¹ *
      (u ^ ((Nr : ℝ) - 1) * Real.exp (-(1 * u))) := by
    intro u _
    dsimp only [φ]
    have hexp : (Nr : ℝ) - 1 = ((Nr - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hNr, Nat.cast_one]
    rw [hexp, Real.rpow_natCast, one_mul]
    ring
  have hint_all : IntegrableOn φ (Ioi 0) := by
    have h0 : IntegrableOn
        (fun u : ℝ ↦ (((Nr - 1).factorial : ℝ))⁻¹ * (u ^ ((Nr : ℝ) - 1) * Real.exp (-(1 * u))))
        (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (Nr : ℝ)) (c := 1)
        (a := 0) (Nat.cast_pos.mpr hNr) zero_lt_one le_rfl).const_mul (((Nr - 1).factorial : ℝ))⁻¹
    exact h0.congr_fun (fun u (hu : 0 < u) ↦ (hφ_eq u hu).symm) measurableSet_Ioi
  have htot : ∫ u in Ioi (0 : ℝ), φ u = 1 := by
    have hcongr : ∫ u in Ioi (0 : ℝ), φ u =
        (((Nr - 1).factorial : ℝ))⁻¹ *
          ∫ u in Ioi (0 : ℝ), u ^ ((Nr : ℝ) - 1) * Real.exp (-(1 * u)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ hφ_eq u hu
    rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (Nat.cast_pos.mpr hNr) zero_lt_one,
      hgamma, Real.one_rpow, one_mul, inv_mul_cancel₀ hfact_ne]
  have htail : ∫ u in Ioi a, φ u = Real.regularizedUpperGamma Nr a := by
    have hcongr : ∫ u in Ioi a, φ u =
        (((Nr - 1).factorial : ℝ))⁻¹ *
          ∫ u in Ioi a, u ^ ((Nr : ℝ) - 1) * Real.exp (-(1 * u)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : a < u) ↦ hφ_eq u (ha.trans hu)
    rw [hcongr, Real.integral_Ioi_rpow_mul_exp_neg_mul (Nr : ℝ) zero_lt_one ha.le,
      Real.one_rpow, one_mul, one_mul,
      Real.regularizedUpperGamma_of_pos_left (Nat.cast_pos.mpr hNr), hgamma, div_eq_inv_mul]
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ici a) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  have hunion : Ioo (0 : ℝ) a ∪ Ici a = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
    constructor
    · rintro (⟨hx0, _⟩ | hxa)
      · exact hx0
      · exact ha.trans_le hxa
    · intro hx0
      rcases lt_or_ge x a with hlt | hge
      · exact Or.inl ⟨hx0, hlt⟩
      · exact Or.inr hge
  have hsplit : ∫ u in Ioi (0 : ℝ), φ u =
      (∫ u in Ioo 0 a, φ u) + (∫ u in Ici a, φ u) := by
    rw [← setIntegral_union hdisj measurableSet_Ici
      (hint_all.mono_set Ioo_subset_Ioi_self)
      (hint_all.mono_set (Ici_subset_Ioi.mpr ha)), hunion]
  have hici_eq : ∫ u in Ici a, φ u = ∫ u in Ioi a, φ u :=
    MeasureTheory.integral_Ici_eq_integral_Ioi
  have hioo_eq : ∫ u in Ioi (0 : ℝ), (Iio a).indicator φ u = ∫ u in Ioo 0 a, φ u := by
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
  rw [hioo_eq, ← Real.regularizedUpperGamma_natCast (by omega : Nr ≠ 0) ha.le]
  linarith [htot, htail, hsplit, hici_eq]

/-- Series expansion of the exact ensemble PEP integral for $n = 2 N_r$ real dimensions
($N_r \ge 1$) at half-SNR $c > 0$:
$$\mathrm{exactPEPIntegral}(2 N_r, 2c) =
\frac{1}{2}\left(1 - \sqrt{\frac{c}{1 + c}} \sum_{j=0}^{N_r - 1} \binom{2j}{j}
\left(\frac{1}{4(1 + c)}\right)^j\right).$$ -/
theorem exactPEPIntegral_two_mul_eq_series {Nr : ℕ} (hNr : 1 ≤ Nr) {c : ℝ} (hc : 0 < c) :
    exactPEPIntegral (realDim Nr) (2 * c) =
      (1 - Real.sqrt (c / (1 + c)) *
        ∑ j ∈ Finset.range Nr, ((2 * j).choose j : ℝ) * (1 / (4 * (1 + c))) ^ j) / 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ (Nr - 1) * Real.exp (-u) / ((Nr - 1).factorial : ℝ)
  let h : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
  let F : ℝ → ℝ → ℝ := fun u t ↦
    if u < t ^ 2 / (2 * c) then g u * h t else 0
  have h2c_pos : 0 < 2 * c := by positivity
  have hg_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ g u := fun u hu ↦ by dsimp only [g]; positivity
  have hh_nonneg : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by dsimp only [h]; positivity
  have hg_int : IntegrableOn g (Ioi 0) := by
    have h0 : IntegrableOn
        (fun u : ℝ ↦ (((Nr - 1).factorial : ℝ))⁻¹ * (u ^ ((Nr : ℝ) - 1) * Real.exp (-(1 * u))))
        (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (Nr : ℝ)) (c := 1)
        (a := 0) (Nat.cast_pos.mpr hNr) zero_lt_one le_rfl).const_mul (((Nr - 1).factorial : ℝ))⁻¹
    refine h0.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    have hexp : (Nr : ℝ) - 1 = ((Nr - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hNr, Nat.cast_one]
    rw [hexp, Real.rpow_natCast, one_mul]
    ring
  have hh_int : IntegrableOn h (Ioi 0) := integrableOn_Ioi_exp_neg_sq_div_two
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcond : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ^ 2 / (2 * c)} :=
      measurableSet_lt measurable_fst ((measurable_snd.pow_const 2).div_const _)
    have hg_meas : Measurable g :=
      ((measurable_id.pow_const (Nr - 1)).mul (Real.measurable_exp.comp measurable_neg)).div_const _
    have hh_meas : Measurable h :=
      ((Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const 2)).const_mul _)
    exact ((hg_meas.comp measurable_fst).mul (hh_meas.comp measurable_snd)).ite hcond
      measurable_const
  have hF_prod_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Integrable.mono' (hg_int.mul_prod hh_int) hF_meas.aestronglyMeasurable ?_
    rw [MeasureTheory.Measure.prod_restrict,
      ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine ae_of_all _ fun ⟨u, t⟩ ⟨hu, _⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    split_ifs with hlt
    · rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg u hu) (hh_nonneg t))]
    · rw [norm_zero]
      exact mul_nonneg (hg_nonneg u hu) (hh_nonneg t)
  have hstep1 : exactPEPIntegral (realDim Nr) (2 * c) =
      ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F u t := by
    rw [exactPEPIntegral_two_mul_eq_integral_u hNr]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [gaussianQ_def]
    have hsplit_t : ∫ t in Ioi (Real.sqrt (2 * c * u)), h t =
        ∫ t in Ioi (0 : ℝ), (Ioi (Real.sqrt (2 * c * u))).indicator h t := by
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi (Real.sqrt_nonneg _))]
    calc (Real.sqrt (2 * Real.pi))⁻¹ *
          (∫ t in Ioi (Real.sqrt (2 * c * u)), Real.exp (-t ^ 2 / 2)) * g u
        = (∫ t in Ioi (Real.sqrt (2 * c * u)), h t) * g u := by
          dsimp only [h]
          rw [integral_const_mul]
      _ = (∫ t in Ioi (0 : ℝ), (Ioi (Real.sqrt (2 * c * u))).indicator h t) * g u := by
          rw [hsplit_t]
      _ = ∫ t in Ioi (0 : ℝ), F u t := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          dsimp only [F]
          have hsq_eq : Real.sqrt (2 * c * u) ^ 2 = 2 * c * u :=
            Real.sq_sqrt (by positivity)
          have hiff : Real.sqrt (2 * c * u) < t ↔ u < t ^ 2 / (2 * c) := by
            constructor
            · intro hlt
              rw [lt_div_iff₀ h2c_pos]
              nlinarith [Real.sqrt_nonneg (2 * c * u)]
            · intro hlt
              rw [lt_div_iff₀ h2c_pos] at hlt
              calc Real.sqrt (2 * c * u) < Real.sqrt (t ^ 2) :=
                    Real.sqrt_lt_sqrt (by positivity) (by linarith)
                _ = t := Real.sqrt_sq ht.le
          by_cases hcond : Real.sqrt (2 * c * u) < t
          · rw [indicator_of_mem (mem_Ioi.2 hcond),
              ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hiff.mp hcond)), mul_comm]
          · rw [indicator_of_notMem (show t ∉ Ioi (Real.sqrt (2 * c * u)) from hcond),
              ite_eq_right_iff.mpr fun hlt ↦ False.elim (hcond (hiff.mpr hlt)), zero_mul]
  have hstep2 : ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F u t =
      ∫ t in Ioi (0 : ℝ),
        (1 - Real.exp (-(t ^ 2 / (2 * c))) *
          ∑ j ∈ Finset.range Nr, (t ^ 2 / (2 * c)) ^ j / (j.factorial : ℝ)) * h t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have ha_pos : 0 < t ^ 2 / (2 * c) := div_pos (sq_pos_of_pos ht) h2c_pos
    have hinner : ∫ u in Ioi (0 : ℝ), F u t =
        (∫ u in Ioi (0 : ℝ), (Iio (t ^ 2 / (2 * c))).indicator g u) * h t := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [F]
      split_ifs with hlt
      · rw [indicator_of_mem (mem_Iio.2 hlt)]
      · rw [indicator_of_notMem (show u ∉ Iio (t ^ 2 / (2 * c)) from hlt), zero_mul]
    rw [hinner, inner_gamma_integral_Iio hNr ha_pos]
  let α : ℝ := (1 + c) / (2 * c)
  have hα : 0 < α := by dsimp only [α]; positivity
  let ψ : ℕ → ℝ → ℝ := fun j t ↦
    ((Real.sqrt (2 * Real.pi))⁻¹ / ((2 * c) ^ j * (j.factorial : ℝ))) *
      (t ^ (2 * j) * Real.exp (-(α * t ^ 2)))
  have hψ_int : ∀ j ∈ Finset.range Nr, IntegrableOn (ψ j) (Ioi 0) := fun j _ ↦
    (integrableOn_Ioi_pow_two_mul_exp_neg_mul_sq j hα).const_mul _
  have hdecomp : ∀ t : ℝ,
      (1 - Real.exp (-(t ^ 2 / (2 * c))) *
        ∑ j ∈ Finset.range Nr, (t ^ 2 / (2 * c)) ^ j / (j.factorial : ℝ)) * h t =
      h t - ∑ j ∈ Finset.range Nr, ψ j t := by
    intro t
    dsimp only [h, ψ, α]
    rw [sub_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_mul : Real.exp (-(t ^ 2 / (2 * c))) * Real.exp (-t ^ 2 / 2) =
        Real.exp (-((1 + c) / (2 * c) * t ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [h2c_pos.ne']
      ring
    have hpow_t : (t ^ 2 / (2 * c)) ^ j = t ^ (2 * j) / (2 * c) ^ j := by
      rw [div_pow, ← pow_mul]
    rw [hpow_t]
    calc Real.exp (-(t ^ 2 / (2 * c))) * (t ^ (2 * j) / (2 * c) ^ j / (j.factorial : ℝ)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ / ((2 * c) ^ j * (j.factorial : ℝ))) *
            (t ^ (2 * j) * (Real.exp (-(t ^ 2 / (2 * c))) * Real.exp (-t ^ 2 / 2))) := by ring
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ / ((2 * c) ^ j * (j.factorial : ℝ))) *
            (t ^ (2 * j) * Real.exp (-((1 + c) / (2 * c) * t ^ 2))) := by rw [hexp_mul]
  have hh_half : ∫ t in Ioi (0 : ℝ), h t = 1 / 2 := by
    dsimp only [h]
    rw [integral_const_mul, ← gaussianQ_def 0, gaussianQ_zero]
  have hterm_eval : ∀ j : ℕ, ∫ t in Ioi (0 : ℝ), ψ j t =
      (1 / 2 : ℝ) * Real.sqrt (c / (1 + c)) *
        (((2 * j).choose j : ℝ) * (1 / (4 * (1 + c))) ^ j) := by
    intro j
    dsimp only [ψ]
    rw [integral_const_mul, integral_Ioi_pow_two_mul_exp_neg_mul_sq j hα]
    have hα_inv : α⁻¹ = 2 * c / (1 + c) := by dsimp only [α]; field_simp [h2c_pos.ne']
    have hα_rpow : α ^ (-((j : ℝ) + 1 / 2)) =
        (2 * c) ^ j / (1 + c) ^ j * (Real.sqrt 2 * Real.sqrt (c / (1 + c))) := by
      rw [Real.rpow_neg hα.le, Real.rpow_add hα, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        mul_inv, ← inv_pow, ← Real.sqrt_inv, hα_inv, div_pow,
        show 2 * c / (1 + c) = 2 * (c / (1 + c)) by ring, Real.sqrt_mul two_pos.le]
    have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul two_pos.le Real.pi
    have hchoose : ((2 * j).choose j : ℝ) =
        ((2 * j).factorial : ℝ) / ((j.factorial : ℝ) * (j.factorial : ℝ)) := by
      have hdiv : ((2 * j).choose j : ℝ) * ((j.factorial : ℝ) * (j.factorial : ℝ)) =
          ((2 * j).factorial : ℝ) := by
        have hnat : (2 * j).choose j * j.factorial * (2 * j - j).factorial = (2 * j).factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
        have hsub : 2 * j - j = j := by omega
        rw [hsub] at hnat
        have hnat' : (2 * j).choose j * (j.factorial * j.factorial) = (2 * j).factorial := by
          linarith [Nat.mul_assoc ((2 * j).choose j) j.factorial j.factorial]
        exact_mod_cast hnat'
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [eq_div_iff (mul_ne_zero hj_ne hj_ne)]
      exact hdiv
    have h1c_ne : (1 + c) ≠ 0 := by linarith
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h4 : (4 * (1 + c)) ^ j = 4 ^ j * (1 + c) ^ j := mul_pow 4 (1 + c) j
    rw [hα_rpow, hsqrt_2pi, hchoose, one_div_pow, h4]
    field_simp [h2c_pos.ne', h1c_ne, hj_ne, hsqrt2_ne, hsqrtpi_ne]
  rw [hstep1, MeasureTheory.integral_integral_swap hF_prod_int, hstep2]
  simp_rw [hdecomp]
  rw [integral_sub hh_int (MeasureTheory.integrable_finsetSum (Finset.range Nr) hψ_int),
    MeasureTheory.integral_finsetSum (Finset.range Nr) hψ_int, hh_half]
  simp_rw [hterm_eval, ← Finset.mul_sum]
  ring

/-- Exact closed-form finite-sum expression for the ensemble pairwise error probability in
$n = 2 N_r$ real dimensions ($N_r \ge 1$) at positive SNR ($\mathsf{snr} > 0$,
$c = \mathsf{snr} / 2$):
$$\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} = [P(c)]^{N_r} \sum_{k=0}^{N_r - 1}
\binom{N_r - 1 + k}{k} [1 - P(c)]^k.$$ -/
theorem exactPEPIntegral_two_mul_eq_closedSum {Nr : ℕ} (hNr : 1 ≤ Nr)
    {snr : ℝ} (hsnr : 0 < snr) :
    exactPEPIntegral (realDim Nr) snr = exactPEPClosedSum Nr (halfSnr snr) := by
  set c : ℝ := halfSnr snr
  have hc : 0 < c := by
    dsimp only [c]
    rw [halfSnr_def]
    positivity
  have hsnr_eq : snr = 2 * c := by
    dsimp only [c]
    rw [halfSnr_def]
    ring
  rw [hsnr_eq, exactPEPIntegral_two_mul_eq_series hNr hc, exactPEPClosedSum_def,
    closedSum_binomial_identity hNr (alouiniGoldsmithP c),
    one_sub_two_mul_alouiniGoldsmithP c, alouiniGoldsmithP_mul_one_sub hc.le]

theorem exactPEPClosedSum_pos {Nr : ℕ} (hNr : 1 ≤ Nr) {c : ℝ} (hc : 0 < c) :
    0 < exactPEPClosedSum Nr c := by
  have h2c : 0 < 2 * c := by positivity
  have hc_eq : c = halfSnr (2 * c) := by
    rw [halfSnr_def]
    ring
  rw [hc_eq, ← exactPEPIntegral_two_mul_eq_closedSum hNr h2c]
  refine exactPEPIntegral_pos ?_ (2 * c)
  rw [realDim_eq]
  omega

theorem exactPEPClosedSum_le_one {Nr : ℕ} (hNr : 1 ≤ Nr) {c : ℝ} (hc : 0 < c) :
    exactPEPClosedSum Nr c ≤ 1 := by
  have h2c : 0 < 2 * c := by positivity
  have hc_eq : c = halfSnr (2 * c) := by
    rw [halfSnr_def]
    ring
  rw [hc_eq, ← exactPEPIntegral_two_mul_eq_closedSum hNr h2c]
  refine exactPEPIntegral_le_one ?_ (2 * c)
  rw [realDim_eq]
  omega

/-- **Counterexample to the omitted factor of 2 in Section 5.2, lines 296–299**:
1. At $n = 2$ ($N_r = 1$) and $c = 2$ ($\mathsf{snr} = 4$), the side condition
   $(n+1)/((n+2)c) = 3/8 \le 1$ holds, yet the exact PEP integral
   `(1 - √(2/3)) / 2 ≈ 0.09175` strictly exceeds the factor-1 bound
   `Γ(3/2) / (2 √π Γ(2)) * (1 + c)^{-1} = 1/12 ≈ 0.08333` written in eq. `(299)`.
2. Likewise, at $n = 4$ ($N_r = 2$), $c = 2$ ($\mathsf{snr} = 4$), $i = 2$, and $q = 7 < 3^2$,
   we have $(n+1)/((n+2)c) = 5/12 \le 1$, yet `(q - 1) * exactPEPIntegral (2 * 4) 4` strictly
   exceeds `q * Γ(9/2) / (2 √π Γ(5)) * (1 + c)^{-4} = 245 / 20736`. -/
theorem errata_eq299_pep_step_counterexample :
    ((2 : ℝ) + 1) / (((2 : ℝ) + 2) * halfSnr 4) ≤ 1 ∧
      (Real.Gamma (((2 : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((2 : ℝ) + 2) / 2))) *
          (1 + halfSnr 4) ^ (-(2 : ℝ) / 2) = 1 / 12 ∧
      (1 / 12 : ℝ) < exactPEPIntegral (realDim 1) 4 ∧
      ((4 : ℝ) + 1) / (((4 : ℝ) + 2) * halfSnr 4) ≤ 1 ∧
      (Real.Gamma (((8 : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((8 : ℝ) + 2) / 2))) *
          (1 + halfSnr 4) ^ (-(8 : ℝ) / 2) = 35 / 20736 ∧
      (7 : ℝ) * (35 / 20736) < (6 : ℝ) * exactPEPIntegral (realDim 4) 4 := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc_val : halfSnr 4 = 2 := by rw [halfSnr_def]; norm_num
  have hg32 : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (((2 : ℝ) + 1) / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hg2 : Real.Gamma (((2 : ℝ) + 2) / 2) = 1 := by
    rw [show (((2 : ℝ) + 2) / 2 : ℝ) = 2 by norm_num, Real.Gamma_two]
  have hg92 : Real.Gamma (((8 : ℝ) + 1) / 2) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
    have h4 := Real.Gamma_nat_add_half_eq_factorial 4
    norm_num at h4
    rw [show (((8 : ℝ) + 1) / 2 : ℝ) = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num]
    linarith
  have hg5 : Real.Gamma (((8 : ℝ) + 2) / 2) = 24 := by
    rw [show (((8 : ℝ) + 2) / 2 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  have hsqrt_lt1 : Real.sqrt (2 / 3) < 5 / 6 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 6)).mpr (by norm_num)
  have hsqrt_lt2 : Real.sqrt (2 / 3) < 61963 / 20736 / (527 / 144) :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 61963 / 20736 / (527 / 144))).mpr (by norm_num)
  have hpep1 : exactPEPIntegral (realDim 1) 4 = (1 - Real.sqrt (2 / 3)) / 2 := by
    rw [exactPEPIntegral_two_mul_eq_closedSum (by norm_num : 1 ≤ 1) (by norm_num : (0 : ℝ) < 4),
      hc_val, exactPEPClosedSum_one, alouiniGoldsmithP_def]
    norm_num
  have hpep4 : exactPEPIntegral (realDim 4) 4 = (1 - Real.sqrt (2 / 3) * (527 / 432)) / 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      exactPEPIntegral_two_mul_eq_series (by norm_num : 1 ≤ 4) (by norm_num : (0 : ℝ) < 2)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have hc63 : Nat.choose 6 3 = 20 := by decide
    norm_num [hc42, hc63]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc_val]; norm_num
  · rw [hc_val, hg32, hg2, show -(2 : ℝ) / 2 = (-1 : ℤ) by norm_num]
    field_simp [hpi]
    norm_num
  · rw [hpep1]; linarith
  · rw [hc_val]; norm_num
  · rw [hc_val, hg92, hg5, show -(8 : ℝ) / 2 = (-4 : ℤ) by norm_num]
    field_simp [hpi]
    norm_num
  · rw [hpep4]
    have hprod : Real.sqrt (2 / 3) * (527 / 144) < 61963 / 20736 :=
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 527 / 144)).mp hsqrt_lt2
    linarith

end Papers.arxiv_2202_02882

end
