module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Discriminative Formulation of the Mutual Information Neural Decoder (MIND)

Formalization under standard Lean axioms of the discriminative density-ratio formulation and global
optimality theorem for the unsupervised discriminator of the Mutual Information Neural Decoder
(MIND), following Andrea M. Tonello and Nunzio A. Letizia, *MIND: Maximum Mutual Information Based
Neural Decoder* (`arXiv:2205.07061v2`).

## Main declarations

* **Pointwise variational calculus & binary KL gap**: `mindPointwiseObj`,
  `optimalDiscriminatorRatio`, `optimalDiscriminatorRatio_mem_Icc`,
  `optimalDiscriminatorRatio_mem_Ioo`, `one_sub_optimalDiscriminatorRatio`,
  `hasDerivAt_mindPointwiseObj`, `firstDeriv_mindPointwiseObj_eq_zero_iff`,
  `hasDerivAt_firstDeriv_mindPointwiseObj`, `secondDeriv_mindPointwiseObj_neg`,
  `mindPointwiseObj_optimal_sub_eq`, `mindPointwiseObj_le_optimal`,
  `mindPointwiseObj_eq_optimal_iff`, `mindPointwiseObj_eq_optimal_iff_of_pos`.
* **Value functional & integrals**: `mindValueFunction`, `mindValueFunction_eq_prod_integral`,
  `mindValueFunction_eq_integral`.
* **Global optimality, uniqueness & recovery**: `optimalUnsupervisedDiscriminator`,
  `optimalUnsupervisedDiscriminator_mem_Icc`, `optimalUnsupervisedDiscriminator_mem_Ioo`,
  `integrable_optimalUnsupervisedDiscriminator_log`, `mindValueFunction_le_optimal`,
  `mindValueFunction_eq_optimal_iff`, `densityRatio_eq_of_optimalUnsupervisedDiscriminator`,
  `posteriorInfo_eq_optimalUnsupervisedDiscriminator`.
* **Uniform support measure**: `uniformSupportDensity`, `uniformSupportMeasure`,
  `isProbabilityMeasure_uniformSupportMeasure`, `mindValueFunction_le_optimal_of_uniformMeasure`,
  `mindValueFunction_eq_optimal_iff_of_uniformMeasure`.

## Source correspondence

* `MIND.tex` (`arXiv:2205.07061v2`), Section 3:
  Eq. `\eqref{eq:discriminator_function}` (`mindValueFunction`), Lemma 1 &
  Eq. `\eqref{eq:optimal_discriminator_1}` (`optimalUnsupervisedDiscriminator`,
  `mindValueFunction_le_optimal`, `mindValueFunction_eq_optimal_iff`), Eqs. (9) &
  `\eqref{eq:i-DMIE}` (`densityRatio_eq_of_optimalUnsupervisedDiscriminator`,
  `posteriorInfo_eq_optimalUnsupervisedDiscriminator`), Eqs. `\eqref{eq:Lebesgue1}` & (8)
  (`mindValueFunction_eq_integral`, `hasDerivAt_mindPointwiseObj`,
  `firstDeriv_mindPointwiseObj_eq_zero_iff`, `hasDerivAt_firstDeriv_mindPointwiseObj`,
  `secondDeriv_mindPointwiseObj_neg`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07061

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Pointwise Variational Calculus and Binary Kullback–Leibler Gap -/

section PointwiseCalculus

/-- Pointwise discriminator objective $d \mapsto a \log d + b \log(1 - d)$ for weights `a, b`. -/
noncomputable def mindPointwiseObj (a b d : ℝ) : ℝ := a * Real.log d + b * Real.log (1 - d)

/-- Definitional unfolding of `mindPointwiseObj`. -/
theorem mindPointwiseObj_def (a b d : ℝ) :
    mindPointwiseObj a b d = a * Real.log d + b * Real.log (1 - d) := rfl

/-- Pointwise evaluation formula for `mindPointwiseObj`. -/
@[simp, grind =] theorem mindPointwiseObj_apply (a b d : ℝ) :
    mindPointwiseObj a b d = a * Real.log d + b * Real.log (1 - d) := rfl

/-- Closed-form maximizer $a / (a + b)$ of `mindPointwiseObj a b`. -/
noncomputable def optimalDiscriminatorRatio (a b : ℝ) : ℝ := a / (a + b)

/-- Definitional unfolding of `optimalDiscriminatorRatio`. -/
theorem optimalDiscriminatorRatio_def (a b : ℝ) : optimalDiscriminatorRatio a b = a / (a + b) := rfl

/-- Pointwise evaluation formula for `optimalDiscriminatorRatio`. -/
@[simp, grind =] theorem optimalDiscriminatorRatio_apply (a b : ℝ) :
    optimalDiscriminatorRatio a b = a / (a + b) := rfl

/-- For `0 ≤ a` and `0 ≤ b`, `optimalDiscriminatorRatio a b` lies in `[0, 1]`. -/
theorem optimalDiscriminatorRatio_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    optimalDiscriminatorRatio a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ha (add_nonneg ha hb),
    div_le_one_of_le₀ (le_add_of_nonneg_right hb) (add_nonneg ha hb)⟩

/-- For `0 < a` and `0 < b`, `optimalDiscriminatorRatio a b` lies in `(0, 1)`. -/
theorem optimalDiscriminatorRatio_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalDiscriminatorRatio a b ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Complementary ratio `1 - optimalDiscriminatorRatio a b = b / (a + b)` when `a + b ≠ 0`. -/
theorem one_sub_optimalDiscriminatorRatio {a b : ℝ} (hab : a + b ≠ 0) :
    1 - optimalDiscriminatorRatio a b = b / (a + b) := by
  rw [optimalDiscriminatorRatio_def]; field_simp; ring

/-- First derivative of `mindPointwiseObj a b` on `(0, 1)`: `a / d - b / (1 - d)`. -/
theorem hasDerivAt_mindPointwiseObj (a b : ℝ) {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (mindPointwiseObj a b) (a / d - b / (1 - d)) d := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a * Real.log x) (a * (1 / d)) d := by
    simpa only [one_div] using ((Real.hasDerivAt_log hd.1.ne').const_mul a)
  have h2 : HasDerivAt (fun x : ℝ ↦ b * Real.log (1 - x)) (b * ((0 - 1) / (1 - d))) d :=
    (((hasDerivAt_const d (1 : ℝ)).sub (hasDerivAt_id d)).log
      (sub_ne_zero.mpr hd.2.ne')).const_mul b
  convert h1.add h2 using 1
  · ext x; simp [mindPointwiseObj]
  · ring

/-- Stationarity on `(0, 1)`: when `a + b ≠ 0`, `a / d - b / (1 - d) = 0` iff
`d = optimalDiscriminatorRatio a b`. -/
theorem firstDeriv_mindPointwiseObj_eq_zero_iff {a b d : ℝ} (hab : a + b ≠ 0)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    a / d - b / (1 - d) = 0 ↔ d = optimalDiscriminatorRatio a b := by
  rw [optimalDiscriminatorRatio_def, sub_eq_zero,
    div_eq_div_iff hd.1.ne' (sub_ne_zero.mpr hd.2.ne')]
  constructor
  · intro h; exact eq_div_of_mul_eq hab (by rw [mul_comm]; linarith)
  · rintro rfl; field_simp; ring

/-- Second derivative of `mindPointwiseObj a b` on `(0, 1)`: `-a / d^2 - b / (1 - d)^2`. -/
theorem hasDerivAt_firstDeriv_mindPointwiseObj (a b : ℝ) {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ a / t - b / (1 - t)) (-a / d ^ 2 - b / (1 - d) ^ 2) d := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a / t) ((0 * d - a * 1) / d ^ 2) d :=
    (hasDerivAt_const d a).div (hasDerivAt_id d) hd.1.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ b / (1 - t))
      ((0 * (1 - d) - b * (0 - 1)) / (1 - d) ^ 2) d :=
    (hasDerivAt_const d b).div
      ((hasDerivAt_const d (1 : ℝ)).sub (hasDerivAt_id d)) (sub_ne_zero.mpr hd.2.ne')
  convert h1.sub h2 using 1; ring

/-- Strict concavity on `(0, 1)` for `a > 0`, `b ≥ 0`. -/
theorem secondDeriv_mindPointwiseObj_neg {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) : -a / d ^ 2 - b / (1 - d) ^ 2 < 0 := by
  have h1 : 0 < a / d ^ 2 := div_pos ha (sq_pos_of_pos hd.1)
  have h2 : 0 ≤ b / (1 - d) ^ 2 := div_nonneg hb (sq_nonneg _)
  linarith [show -a / d ^ 2 - b / (1 - d) ^ 2 = -(a / d ^ 2 + b / (1 - d) ^ 2) by ring]

/-- Exact binary KL gap identity for `mindPointwiseObj` on `a ≥ 0`, `b ≥ 0`, `d ∈ (0, 1)`. -/
theorem mindPointwiseObj_optimal_sub_eq {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    mindPointwiseObj a b (optimalDiscriminatorRatio a b) - mindPointwiseObj a b d =
      (a + b) * InformationTheory.binaryKLDiv (optimalDiscriminatorRatio a b) d := by
  rcases ha.eq_or_lt with rfl | ha_pos <;> rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  · have hopt : optimalDiscriminatorRatio 0 b = 0 := by simp
    rw [hopt, InformationTheory.binaryKLDiv_zero_left]; simp
  · have hopt : optimalDiscriminatorRatio a 0 = 1 := by simp [ha_pos.ne']
    rw [hopt, InformationTheory.binaryKLDiv_one_left]; simp
  · have hab : 0 < a + b := add_pos ha_pos hb_pos
    have hd_opt := optimalDiscriminatorRatio_mem_Ioo ha_pos hb_pos
    have ha_eq : a = (a + b) * optimalDiscriminatorRatio a b := by
      rw [optimalDiscriminatorRatio_def]; field_simp [hab.ne']
    have hb_eq : b = (a + b) * (1 - optimalDiscriminatorRatio a b) := by
      rw [one_sub_optimalDiscriminatorRatio hab.ne']; field_simp [hab.ne']
    rw [mindPointwiseObj_def, mindPointwiseObj_def, InformationTheory.binaryKLDiv_def,
      Real.log_div hd_opt.1.ne' hd.1.ne',
      Real.log_div (sub_ne_zero.mpr hd_opt.2.ne') (sub_ne_zero.mpr hd.2.ne')]
    have hsum : (a * Real.log (optimalDiscriminatorRatio a b) +
          b * Real.log (1 - optimalDiscriminatorRatio a b)) -
        (a * Real.log d + b * Real.log (1 - d)) =
        ((a + b) * optimalDiscriminatorRatio a b) *
          (Real.log (optimalDiscriminatorRatio a b) - Real.log d) +
        ((a + b) * (1 - optimalDiscriminatorRatio a b)) *
          (Real.log (1 - optimalDiscriminatorRatio a b) - Real.log (1 - d)) := by
      rw [← ha_eq, ← hb_eq]; ring
    rw [hsum]; ring

/-- Global pointwise optimality on `(0, 1)` for nonnegative weights `a ≥ 0` and `b ≥ 0`. -/
theorem mindPointwiseObj_le_optimal {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    mindPointwiseObj a b d ≤ mindPointwiseObj a b (optimalDiscriminatorRatio a b) := by
  have hnonneg : 0 ≤ mindPointwiseObj a b (optimalDiscriminatorRatio a b) -
      mindPointwiseObj a b d := by
    rw [mindPointwiseObj_optimal_sub_eq ha hb hd]
    exact mul_nonneg (add_nonneg ha hb)
      (InformationTheory.binaryKLDiv_nonneg (optimalDiscriminatorRatio_mem_Icc ha hb) hd)
  exact sub_nonneg.mp hnonneg

/-- Strict global pointwise optimality on `(0, 1)` for `a ≥ 0`, `b ≥ 0` with `0 < a + b`. -/
theorem mindPointwiseObj_eq_optimal_iff {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    mindPointwiseObj a b d = mindPointwiseObj a b (optimalDiscriminatorRatio a b) ↔
      d = optimalDiscriminatorRatio a b := by
  rw [eq_comm, ← sub_eq_zero, mindPointwiseObj_optimal_sub_eq ha hb hd, mul_eq_zero]
  simp only [hab.ne', false_or]
  rw [InformationTheory.binaryKLDiv_eq_zero_iff (optimalDiscriminatorRatio_mem_Icc ha hb) hd,
    eq_comm]

/-- Strict global pointwise optimality for strictly positive weights `a > 0` and `b > 0`. -/
theorem mindPointwiseObj_eq_optimal_iff_of_pos {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    mindPointwiseObj a b d = mindPointwiseObj a b (optimalDiscriminatorRatio a b) ↔
      d = optimalDiscriminatorRatio a b :=
  mindPointwiseObj_eq_optimal_iff ha.le hb.le (add_pos ha hb) hd

end PointwiseCalculus

/-! ### Measure-Theoretic Value Functional and Iterated Integral Identity -/

section ValueFunctional
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Measure-theoretic value functional $\mathcal{J}_{\mathrm{MIND}}(D)$. -/
noncomputable def mindValueFunction (volTx : ℝ) (P_U : Measure α) (P_Y : Measure β)
    (P_XY : Measure (α × β)) (D : α × β → ℝ) : ℝ :=
  (∫ z : α × β, volTx * Real.log (D z) ∂(P_U.prod P_Y)) + ∫ z : α × β, Real.log (1 - D z) ∂P_XY

/-- Definitional unfolding of `mindValueFunction`. -/
theorem mindValueFunction_def (volTx : ℝ) (P_U : Measure α) (P_Y : Measure β)
    (P_XY : Measure (α × β)) (D : α × β → ℝ) : mindValueFunction volTx P_U P_Y P_XY D =
      (∫ z : α × β, volTx * Real.log (D z) ∂(P_U.prod P_Y)) +
        ∫ z : α × β, Real.log (1 - D z) ∂P_XY := rfl

private noncomputable def mindIntegrand (volTx : ℝ) (p_U : α → ℝ) (p_Y : β → ℝ)
    (p_XY : α × β → ℝ) (D : α × β → ℝ) (z : α × β) : ℝ :=
  volTx * p_U z.1 * p_Y z.2 * Real.log (D z) + p_XY z * Real.log (1 - D z)

private lemma prod_withDensity_ofReal {μ_X : Measure α} {μ_Y : Measure β} [SigmaFinite μ_Y]
    {p_U : α → ℝ} {p_Y : β → ℝ} (hpU_meas : Measurable p_U) (hpU_nn : ∀ x : α, 0 ≤ p_U x)
    (hpY_meas : Measurable p_Y) :
    (μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x))).prod
        (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y))) =
      (μ_X.prod μ_Y).withDensity (fun z : α × β ↦ ENNReal.ofReal (p_U z.1 * p_Y z.2)) := by
  rw [prod_withDensity hpU_meas.ennreal_ofReal hpY_meas.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun z ↦ (ENNReal.ofReal_mul (hpU_nn z.1)).symm)

private lemma integrable_withDensity_prod_ofReal {μ_X : Measure α} {μ_Y : Measure β}
    [SigmaFinite μ_Y] {P_U : Measure α} {P_Y : Measure β} {p_U : α → ℝ} {p_Y : β → ℝ}
    (hpU_meas : Measurable p_U) (hpU_nn : ∀ x : α, 0 ≤ p_U x)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_nn : ∀ y : β, 0 ≤ p_Y y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    {f : α × β → ℝ} (hf : Integrable f (P_U.prod P_Y)) :
    Integrable (fun z : α × β ↦ (p_U z.1 * p_Y z.2) • f z) (μ_X.prod μ_Y) := by
  have hprod_meas : Measurable (fun z : α × β ↦ p_U z.1 * p_Y z.2) :=
    (hpU_meas.comp measurable_fst).mul (hpY_meas.comp measurable_snd)
  have hprod_nn : 0 ≤ᵐ[μ_X.prod μ_Y] fun z : α × β ↦ p_U z.1 * p_Y z.2 :=
    ae_of_all _ fun z ↦ mul_nonneg (hpU_nn z.1) (hpY_nn z.2)
  rw [hPU, hPY, prod_withDensity_ofReal hpU_meas hpU_nn hpY_meas] at hf
  exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
    hprod_meas.aemeasurable hprod_nn).mp hf

private lemma integrable_mindIntegrand_prod {μ_X : Measure α} {μ_Y : Measure β} [SigmaFinite μ_Y]
    (volTx : ℝ) {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ}
    (hpU_meas : Measurable p_U) (hpU_nn : ∀ x : α, 0 ≤ p_U x)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_nn : ∀ y : β, 0 ≤ p_Y y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z))) (D : α × β → ℝ)
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    Integrable (mindIntegrand volTx p_U p_Y p_XY D) (μ_X.prod μ_Y) := by
  have h1 := integrable_withDensity_prod_ofReal hpU_meas hpU_nn hPU hpY_meas hpY_nn hPY hint1
  rw [hPXY, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hpXY_meas.aemeasurable (ae_of_all _ hpXY_nn)] at hint2
  refine (h1.add hint2).congr (ae_of_all _ fun z ↦ ?_)
  simp only [mindIntegrand, Pi.add_apply, smul_eq_mul]; ring

/-- Product-measure integral representation of `mindValueFunction` against `μ_X.prod μ_Y`. -/
theorem mindValueFunction_eq_prod_integral {μ_X : Measure α} {μ_Y : Measure β} [SigmaFinite μ_Y]
    (volTx : ℝ) {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ}
    (hpU_meas : Measurable p_U) (hpU_nonneg : ∀ x : α, 0 ≤ p_U x)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_nonneg : ∀ y : β, 0 ≤ p_Y y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nonneg : ∀ z : α × β, 0 ≤ p_XY z)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z))) (D : α × β → ℝ)
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    mindValueFunction volTx P_U P_Y P_XY D = ∫ z : α × β,
      (volTx * p_U z.1 * p_Y z.2 * Real.log (D z) + p_XY z * Real.log (1 - D z))
      ∂(μ_X.prod μ_Y) := by
  have hprod_meas : Measurable (fun z : α × β ↦ p_U z.1 * p_Y z.2) :=
    (hpU_meas.comp measurable_fst).mul (hpY_meas.comp measurable_snd)
  have hprod_nn : 0 ≤ᵐ[μ_X.prod μ_Y] fun z : α × β ↦ p_U z.1 * p_Y z.2 :=
    ae_of_all _ fun z ↦ mul_nonneg (hpU_nonneg z.1) (hpY_nonneg z.2)
  have h1 := integrable_withDensity_prod_ofReal
    hpU_meas hpU_nonneg hPU hpY_meas hpY_nonneg hPY hint1
  have h2 := (TauCeti.Probability.integrable_withDensity_ofReal_iff
    hpXY_meas.aemeasurable (ae_of_all _ hpXY_nonneg)).mp (hPXY ▸ hint2)
  rw [mindValueFunction_def, hPU, hPY, prod_withDensity_ofReal hpU_meas hpU_nonneg hpY_meas,
    TauCeti.Probability.integral_withDensity_ofReal hprod_meas.aemeasurable hprod_nn, hPXY,
    TauCeti.Probability.integral_withDensity_ofReal hpXY_meas.aemeasurable
      (ae_of_all _ hpXY_nonneg), ← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); simp only [smul_eq_mul]; ring

/-- Iterated integral representation of `mindValueFunction` against `μ_X` and `μ_Y`. -/
theorem mindValueFunction_eq_integral {μ_X : Measure α} {μ_Y : Measure β}
    [SigmaFinite μ_X] [SigmaFinite μ_Y] (volTx : ℝ)
    {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ}
    (hpU_meas : Measurable p_U) (hpU_nonneg : ∀ x : α, 0 ≤ p_U x)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_nonneg : ∀ y : β, 0 ≤ p_Y y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nonneg : ∀ z : α × β, 0 ≤ p_XY z)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z))) (D : α × β → ℝ)
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    mindValueFunction volTx P_U P_Y P_XY D = ∫ x : α, ∫ y : β,
      (volTx * p_U x * p_Y y * Real.log (D (x, y)) + p_XY (x, y) * Real.log (1 - D (x, y)))
      ∂μ_Y ∂μ_X := by
  rw [mindValueFunction_eq_prod_integral volTx hpU_meas hpU_nonneg hPU
    hpY_meas hpY_nonneg hPY hpXY_meas hpXY_nonneg hPXY D hint1 hint2]
  exact integral_prod _ (integrable_mindIntegrand_prod volTx hpU_meas hpU_nonneg hPU
    hpY_meas hpY_nonneg hPY hpXY_meas hpXY_nonneg hPXY D hint1 hint2)

end ValueFunctional

/-! ### Global Optimality, A.E. Uniqueness, and Posterior Information Recovery -/

section GlobalOptimality

/-- Optimal unsupervised MIND discriminator $D^*(x, y) = p_Y(y) / (p_Y(y) + p_{XY}(x, y))$. -/
noncomputable def optimalUnsupervisedDiscriminator {α β : Type*}
    (p_Y : β → ℝ) (p_XY : α × β → ℝ) (z : α × β) : ℝ := p_Y z.2 / (p_Y z.2 + p_XY z)

/-- Function-level definitional formula for `optimalUnsupervisedDiscriminator`. -/
theorem optimalUnsupervisedDiscriminator_def {α β : Type*} (p_Y : β → ℝ) (p_XY : α × β → ℝ) :
    optimalUnsupervisedDiscriminator p_Y p_XY = fun z ↦ p_Y z.2 / (p_Y z.2 + p_XY z) := rfl

/-- Pointwise evaluation formula for `optimalUnsupervisedDiscriminator`. -/
@[simp, grind =] theorem optimalUnsupervisedDiscriminator_apply {α β : Type*}
    (p_Y : β → ℝ) (p_XY : α × β → ℝ) (z : α × β) :
    optimalUnsupervisedDiscriminator p_Y p_XY z = p_Y z.2 / (p_Y z.2 + p_XY z) := rfl

/-- When `0 ≤ p_Y y` and `0 ≤ p_XY (x, y)`, `optimalUnsupervisedDiscriminator` lies in `[0, 1]`. -/
theorem optimalUnsupervisedDiscriminator_mem_Icc {α β : Type*}
    {p_Y : β → ℝ} {p_XY : α × β → ℝ} {x : α} {y : β} (hy : 0 ≤ p_Y y) (hxy : 0 ≤ p_XY (x, y)) :
    optimalUnsupervisedDiscriminator p_Y p_XY (x, y) ∈ Set.Icc (0 : ℝ) 1 :=
  optimalDiscriminatorRatio_mem_Icc hy hxy

/-- When `0 < p_Y y` and `0 < p_XY (x, y)`, `optimalUnsupervisedDiscriminator` lies in `(0, 1)`. -/
theorem optimalUnsupervisedDiscriminator_mem_Ioo {α β : Type*}
    {p_Y : β → ℝ} {p_XY : α × β → ℝ} {x : α} {y : β} (hy : 0 < p_Y y) (hxy : 0 < p_XY (x, y)) :
    optimalUnsupervisedDiscriminator p_Y p_XY (x, y) ∈ Set.Ioo (0 : ℝ) 1 :=
  optimalDiscriminatorRatio_mem_Ioo hy hxy

private lemma nonneg_of_pos_on_zero_off {γ : Type*} {S : Set γ} {f : γ → ℝ}
    (h_on : ∀ x ∈ S, 0 < f x) (h_off : ∀ x ∉ S, f x = 0) (x : γ) : 0 ≤ f x := by
  by_cases hx : x ∈ S
  · exact (h_on x hx).le
  · rw [h_off x hx]

private lemma norm_mul_log_div_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖u * Real.log (u / (u + v))‖ ≤ v := by
  rcases hu.eq_or_lt with rfl | hu_pos; · simpa using hv
  rcases hv.eq_or_lt with rfl | hv_pos; · simp [div_self hu_pos.ne']
  have hmem : u / (u + v) ∈ Set.Ioo (0 : ℝ) 1 := optimalDiscriminatorRatio_mem_Ioo hu_pos hv_pos
  rw [Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu_pos.le
    (Real.log_neg hmem.1 hmem.2).le), ← mul_neg]
  rw [show -Real.log (u / (u + v)) = Real.log ((u + v) / u) by
    rw [Real.log_div hu_pos.ne' (add_pos hu_pos hv_pos).ne',
      Real.log_div (add_pos hu_pos hv_pos).ne' hu_pos.ne', neg_sub]]
  calc u * Real.log ((u + v) / u) ≤ u * ((u + v) / u - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (add_pos hu_pos hv_pos) hu_pos)) hu_pos.le
    _ = v := by field_simp [hu_pos.ne']; ring

private lemma mindIntegrand_pointwise_le {α β : Type*}
    {Tx : Set α} {Ty : Set β} {volTx : ℝ} {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ}
    (hvol : 0 < volTx) (hpU_on : ∀ x ∈ Tx, p_U x = volTx⁻¹) (hpU_off : ∀ x ∉ Tx, p_U x = 0)
    (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z) (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    {D : α × β → ℝ} (hD_Ioo : ∀ z ∈ Tx ×ˢ Ty, D z ∈ Set.Ioo (0 : ℝ) 1) (z : α × β) :
    mindIntegrand volTx p_U p_Y p_XY D z ≤
      mindIntegrand volTx p_U p_Y p_XY (optimalUnsupervisedDiscriminator p_Y p_XY) z := by
  simp only [mindIntegrand]
  by_cases hz : z ∈ Tx ×ˢ Ty
  · have hcoef : volTx * p_U z.1 * p_Y z.2 = p_Y z.2 := by
      rw [hpU_on z.1 hz.1]; field_simp [hvol.ne']
    rw [hcoef]; exact mindPointwiseObj_le_optimal (hpY_on z.2 hz.2).le (hpXY_nn z) (hD_Ioo z hz)
  · have hprod0 : volTx * p_U z.1 * p_Y z.2 = 0 := by
      by_cases hx : z.1 ∈ Tx
      · rw [hpY_off z.2 (fun hy ↦ hz ⟨hx, hy⟩), mul_zero]
      · rw [hpU_off z.1 hx, mul_zero, zero_mul]
    simp [hprod0, hpXY_off z hz]

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Integrability of the two logarithmic terms of `optimalUnsupervisedDiscriminator p_Y p_XY`. -/
theorem integrable_optimalUnsupervisedDiscriminator_log {μ_X : Measure α} {μ_Y : Measure β}
    [SigmaFinite μ_Y] {Tx : Set α} {Ty : Set β} {volTx : ℝ}
    {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    [IsFiniteMeasure P_U] [IsFiniteMeasure P_Y] [IsFiniteMeasure P_XY]
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ} (hvol : 0 < volTx)
    (hpU_meas : Measurable p_U) (hpU_on : ∀ x ∈ Tx, p_U x = volTx⁻¹) (hpU_off : ∀ x ∉ Tx, p_U x = 0)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z))) :
    Integrable (fun z : α × β ↦
      volTx * Real.log (optimalUnsupervisedDiscriminator p_Y p_XY z)) (P_U.prod P_Y) ∧
    Integrable (fun z : α × β ↦
      Real.log (1 - optimalUnsupervisedDiscriminator p_Y p_XY z)) P_XY := by
  have hpU_nn : ∀ x : α, 0 ≤ p_U x :=
    nonneg_of_pos_on_zero_off (fun x hx ↦ by rw [hpU_on x hx]; positivity) hpU_off
  have hpY_nn : ∀ y : β, 0 ≤ p_Y y := nonneg_of_pos_on_zero_off hpY_on hpY_off
  have hpXY_int := TauCeti.Probability.integrable_of_eq_withDensity hPXY
    hpXY_meas.aemeasurable (ae_of_all _ hpXY_nn)
  let Dstar := optimalUnsupervisedDiscriminator p_Y p_XY
  have hDstar_meas : Measurable Dstar :=
    (hpY_meas.comp measurable_snd).div ((hpY_meas.comp measurable_snd).add hpXY_meas)
  have hprod_meas : Measurable (fun z : α × β ↦ p_U z.1 * p_Y z.2) :=
    (hpU_meas.comp measurable_fst).mul (hpY_meas.comp measurable_snd)
  have hprod_nn : 0 ≤ᵐ[μ_X.prod μ_Y] fun z : α × β ↦ p_U z.1 * p_Y z.2 :=
    ae_of_all _ fun z ↦ mul_nonneg (hpU_nn z.1) (hpY_nn z.2)
  refine ⟨?_, ?_⟩
  · rw [hPU, hPY, prod_withDensity_ofReal hpU_meas hpU_nn hpY_meas,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hprod_meas.aemeasurable hprod_nn]
    simp only [smul_eq_mul]
    have hg1_meas : Measurable (fun z : α × β ↦
        p_U z.1 * p_Y z.2 * (volTx * Real.log (Dstar z))) :=
      hprod_meas.mul (measurable_const.mul (Real.measurable_log.comp hDstar_meas))
    refine hpXY_int.mono' hg1_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Tx ×ˢ Ty
    · have hcoef : p_U z.1 * p_Y z.2 * volTx = p_Y z.2 := by
        rw [hpU_on z.1 hz.1]; field_simp [hvol.ne']
      rw [show p_U z.1 * p_Y z.2 * (volTx * Real.log (Dstar z)) =
        p_Y z.2 * Real.log (p_Y z.2 / (p_Y z.2 + p_XY z)) by rw [← mul_assoc, hcoef]; rfl]
      exact norm_mul_log_div_add_le (hpY_on z.2 hz.2).le (hpXY_nn z)
    · have hzero : p_U z.1 * p_Y z.2 = 0 := by
        by_cases hx : z.1 ∈ Tx
        · rw [hpY_off z.2 (fun hy ↦ hz ⟨hx, hy⟩), mul_zero]
        · rw [hpU_off z.1 hx, zero_mul]
      simp [hzero, hpXY_nn z]
  · rw [hPXY, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hpXY_meas.aemeasurable (ae_of_all _ hpXY_nn)]
    simp only [smul_eq_mul]
    have hdom_int := ((TauCeti.Probability.integrable_of_eq_withDensity hPU
      hpU_meas.aemeasurable (ae_of_all _ hpU_nn)).const_mul volTx).mul_prod
      (TauCeti.Probability.integrable_of_eq_withDensity hPY
        hpY_meas.aemeasurable (ae_of_all _ hpY_nn))
    have hg2_meas : Measurable (fun z : α × β ↦ p_XY z * Real.log (1 - Dstar z)) :=
      hpXY_meas.mul (Real.measurable_log.comp (measurable_const.sub hDstar_meas))
    refine hdom_int.mono' hg2_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Tx ×ˢ Ty
    · have hu := hpY_on z.2 hz.2
      have h1sub : 1 - Dstar z = p_XY z / (p_XY z + p_Y z.2) := by
        dsimp [Dstar]
        rw [add_comm (p_XY z), one_sub_div (add_pos_of_pos_of_nonneg hu (hpXY_nn z)).ne',
          add_sub_cancel_left]
      have hdom_eq : (volTx * p_U z.1) * p_Y z.2 = p_Y z.2 := by
        rw [hpU_on z.1 hz.1]; field_simp [hvol.ne']
      rw [h1sub, hdom_eq]; exact norm_mul_log_div_add_le (hpXY_nn z) hu.le
    · rw [hpXY_off z hz, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hvol.le (hpU_nn z.1)) (hpY_nn z.2)

private lemma mindValueFunction_optimal_sub_eq {μ_X : Measure α} {μ_Y : Measure β} [SigmaFinite μ_Y]
    {Tx : Set α} {Ty : Set β} {volTx : ℝ}
    {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    [IsFiniteMeasure P_U] [IsFiniteMeasure P_Y] [IsFiniteMeasure P_XY]
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ} (hvol : 0 < volTx)
    (hpU_meas : Measurable p_U) (hpU_on : ∀ x ∈ Tx, p_U x = volTx⁻¹) (hpU_off : ∀ x ∉ Tx, p_U x = 0)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z))) {D : α × β → ℝ}
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    Integrable (fun z : α × β ↦
      mindIntegrand volTx p_U p_Y p_XY (optimalUnsupervisedDiscriminator p_Y p_XY) z -
      mindIntegrand volTx p_U p_Y p_XY D z) (μ_X.prod μ_Y) ∧
    mindValueFunction volTx P_U P_Y P_XY (optimalUnsupervisedDiscriminator p_Y p_XY) -
        mindValueFunction volTx P_U P_Y P_XY D =
      ∫ z : α × β, mindIntegrand volTx p_U p_Y p_XY (optimalUnsupervisedDiscriminator p_Y p_XY) z
        - mindIntegrand volTx p_U p_Y p_XY D z ∂(μ_X.prod μ_Y) := by
  have hpU_nn := nonneg_of_pos_on_zero_off (fun x hx ↦ by rw [hpU_on x hx]; positivity) hpU_off
  have hpY_nn := nonneg_of_pos_on_zero_off hpY_on hpY_off
  obtain ⟨hopt1, hopt2⟩ := integrable_optimalUnsupervisedDiscriminator_log hvol hpU_meas
    hpU_on hpU_off hPU hpY_meas hpY_on hpY_off hPY hpXY_meas hpXY_nn hpXY_off hPXY
  have hint_D := integrable_mindIntegrand_prod volTx hpU_meas hpU_nn hPU
    hpY_meas hpY_nn hPY hpXY_meas hpXY_nn hPXY D hint1 hint2
  have hint_opt := integrable_mindIntegrand_prod volTx hpU_meas hpU_nn hPU
    hpY_meas hpY_nn hPY hpXY_meas hpXY_nn hPXY
    (optimalUnsupervisedDiscriminator p_Y p_XY) hopt1 hopt2
  rw [mindValueFunction_eq_prod_integral volTx hpU_meas hpU_nn hPU hpY_meas hpY_nn hPY
      hpXY_meas hpXY_nn hPXY (optimalUnsupervisedDiscriminator p_Y p_XY) hopt1 hopt2,
    mindValueFunction_eq_prod_integral volTx hpU_meas hpU_nn hPU hpY_meas hpY_nn hPY
      hpXY_meas hpXY_nn hPXY D hint1 hint2]
  exact ⟨hint_opt.sub hint_D, (integral_sub hint_opt hint_D).symm⟩

/-- Global optimality of `optimalUnsupervisedDiscriminator` on `Tx ×ˢ Ty`. -/
theorem mindValueFunction_le_optimal {μ_X : Measure α} {μ_Y : Measure β} [SigmaFinite μ_Y]
    {Tx : Set α} {Ty : Set β} {volTx : ℝ}
    {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    [IsFiniteMeasure P_U] [IsFiniteMeasure P_Y] [IsFiniteMeasure P_XY]
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ} (hvol : 0 < volTx)
    (hpU_meas : Measurable p_U) (hpU_on : ∀ x ∈ Tx, p_U x = volTx⁻¹) (hpU_off : ∀ x ∉ Tx, p_U x = 0)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z)))
    {D : α × β → ℝ} (hD_Ioo : ∀ z ∈ Tx ×ˢ Ty, D z ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    mindValueFunction volTx P_U P_Y P_XY D ≤
      mindValueFunction volTx P_U P_Y P_XY (optimalUnsupervisedDiscriminator p_Y p_XY) := by
  obtain ⟨_, hsub⟩ := mindValueFunction_optimal_sub_eq hvol hpU_meas hpU_on hpU_off hPU
    hpY_meas hpY_on hpY_off hPY hpXY_meas hpXY_nn hpXY_off hPXY hint1 hint2
  rw [← sub_nonneg, hsub]
  exact integral_nonneg fun z ↦ sub_nonneg.mpr
    (mindIntegrand_pointwise_le hvol hpU_on hpU_off hpY_on hpY_off hpXY_nn hpXY_off hD_Ioo z)

private lemma measurableSet_of_pos_on_zero_off {γ : Type*} [MeasurableSpace γ]
    {S : Set γ} {f : γ → ℝ} (hf : Measurable f) (h_on : ∀ x ∈ S, 0 < f x)
    (h_off : ∀ x ∉ S, f x = 0) : MeasurableSet S := by
  have hS : S = f ⁻¹' Set.Ioi (0 : ℝ) := by ext x; by_cases hx : x ∈ S <;> simp [hx, h_on, h_off]
  rw [hS]; exact hf measurableSet_Ioi

/-- Almost-everywhere uniqueness of `optimalUnsupervisedDiscriminator` on `Tx ×ˢ Ty`. -/
theorem mindValueFunction_eq_optimal_iff {μ_X : Measure α} {μ_Y : Measure β}
    [SigmaFinite μ_X] [SigmaFinite μ_Y] {Tx : Set α} {Ty : Set β} {volTx : ℝ}
    {P_U : Measure α} {P_Y : Measure β} {P_XY : Measure (α × β)}
    [IsFiniteMeasure P_U] [IsFiniteMeasure P_Y] [IsFiniteMeasure P_XY]
    {p_U : α → ℝ} {p_Y : β → ℝ} {p_XY : α × β → ℝ} (hvol : 0 < volTx)
    (hpU_meas : Measurable p_U) (hpU_on : ∀ x ∈ Tx, p_U x = volTx⁻¹) (hpU_off : ∀ x ∉ Tx, p_U x = 0)
    (hPU : P_U = μ_X.withDensity (fun x ↦ ENNReal.ofReal (p_U x)))
    (hpY_meas : Measurable p_Y) (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z)))
    {D : α × β → ℝ} (hD_Ioo : ∀ z ∈ Tx ×ˢ Ty, D z ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    mindValueFunction volTx P_U P_Y P_XY D =
        mindValueFunction volTx P_U P_Y P_XY (optimalUnsupervisedDiscriminator p_Y p_XY) ↔
      ∀ᵐ z ∂(μ_X.restrict Tx).prod (μ_Y.restrict Ty),
        D z = optimalUnsupervisedDiscriminator p_Y p_XY z := by
  have hTx_meas := measurableSet_of_pos_on_zero_off hpU_meas
    (fun x hx ↦ by rw [hpU_on x hx]; positivity) hpU_off
  have hTy_meas := measurableSet_of_pos_on_zero_off hpY_meas hpY_on hpY_off
  obtain ⟨hint_sub, hsub⟩ := mindValueFunction_optimal_sub_eq hvol hpU_meas hpU_on hpU_off hPU
    hpY_meas hpY_on hpY_off hPY hpXY_meas hpXY_nn hpXY_off hPXY hint1 hint2
  rw [eq_comm, ← sub_eq_zero, hsub, integral_eq_zero_iff_of_nonneg (fun z ↦ sub_nonneg.mpr
      (mindIntegrand_pointwise_le hvol hpU_on hpU_off hpY_on hpY_off hpXY_nn hpXY_off hD_Ioo z))
      hint_sub, Measure.prod_restrict, ae_restrict_iff' (hTx_meas.prod hTy_meas)]
  refine Filter.eventually_congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.zero_apply, mindIntegrand]; conv_lhs => rw [sub_eq_zero, eq_comm]
  by_cases hz : z ∈ Tx ×ˢ Ty
  · rw [show volTx * p_U z.1 * p_Y z.2 = p_Y z.2 by rw [hpU_on z.1 hz.1]; field_simp [hvol.ne']]
    simp only [hz, true_implies]
    exact mindPointwiseObj_eq_optimal_iff (hpY_on z.2 hz.2).le (hpXY_nn z)
      (add_pos_of_pos_of_nonneg (hpY_on z.2 hz.2) (hpXY_nn z)) (hD_Ioo z hz)
  · have hprod0 : volTx * p_U z.1 * p_Y z.2 = 0 := by
      by_cases hx : z.1 ∈ Tx
      · rw [hpY_off z.2 (fun hy ↦ hz ⟨hx, hy⟩), mul_zero]
      · rw [hpU_off z.1 hx, mul_zero, zero_mul]
    simp [hz, hprod0, hpXY_off z hz]

end

/-- Probability density ratio identity at equilibrium for `0 < p_Y y` and `0 ≤ p_XY (x, y)`. -/
theorem densityRatio_eq_of_optimalUnsupervisedDiscriminator {α β : Type*}
    {p_Y : β → ℝ} {p_XY : α × β → ℝ} {x : α} {y : β} (hy : 0 < p_Y y) (hxy : 0 ≤ p_XY (x, y)) :
    p_XY (x, y) / p_Y y = (1 - optimalUnsupervisedDiscriminator p_Y p_XY (x, y)) /
      optimalUnsupervisedDiscriminator p_Y p_XY (x, y) := by
  have hsum : 0 < p_Y y + p_XY (x, y) := add_pos_of_pos_of_nonneg hy hxy
  rw [optimalUnsupervisedDiscriminator_apply]; field_simp [hy.ne', hsum.ne']; ring

/-- A-posteriori information identity at equilibrium for `0 < p_Y y` and `0 ≤ p_XY (x, y)`. -/
theorem posteriorInfo_eq_optimalUnsupervisedDiscriminator {α β : Type*}
    {p_Y : β → ℝ} {p_XY : α × β → ℝ} {x : α} {y : β} (hy : 0 < p_Y y) (hxy : 0 ≤ p_XY (x, y)) :
    -Real.logb 2 (p_XY (x, y) / p_Y y) = -Real.logb 2
      ((1 - optimalUnsupervisedDiscriminator p_Y p_XY (x, y)) /
        optimalUnsupervisedDiscriminator p_Y p_XY (x, y)) := by
  rw [densityRatio_eq_of_optimalUnsupervisedDiscriminator hy hxy]

end GlobalOptimality

/-! ### Canonical Uniform Support Measure Specialization -/

section UniformSupportMeasure
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Canonical uniform density on `Tx` with respect to `μ_X`. -/
noncomputable def uniformSupportDensity (μ_X : Measure α) (Tx : Set α) : α → ℝ :=
  Set.indicator Tx (fun _ ↦ (μ_X.real Tx)⁻¹)

/-- Definitional unfolding of `uniformSupportDensity`. -/
theorem uniformSupportDensity_def (μ_X : Measure α) (Tx : Set α) :
    uniformSupportDensity μ_X Tx = Set.indicator Tx (fun _ ↦ (μ_X.real Tx)⁻¹) := rfl

/-- Pointwise evaluation formula for `uniformSupportDensity`. -/
@[simp, grind =] theorem uniformSupportDensity_apply (μ_X : Measure α) (Tx : Set α) (x : α) :
    uniformSupportDensity μ_X Tx x = Set.indicator Tx (fun _ ↦ (μ_X.real Tx)⁻¹) x := rfl

/-- Evaluation of `uniformSupportDensity` on `x ∈ Tx`. -/
theorem uniformSupportDensity_of_mem (μ_X : Measure α) {Tx : Set α} {x : α} (hx : x ∈ Tx) :
    uniformSupportDensity μ_X Tx x = (μ_X.real Tx)⁻¹ := Set.indicator_of_mem hx _

/-- Evaluation of `uniformSupportDensity` on `x ∉ Tx`. -/
theorem uniformSupportDensity_of_notMem (μ_X : Measure α) {Tx : Set α} {x : α} (hx : x ∉ Tx) :
    uniformSupportDensity μ_X Tx x = 0 := Set.indicator_of_notMem hx _

/-- Canonical uniform probability measure on `Tx` against `μ_X`. -/
noncomputable def uniformSupportMeasure (μ_X : Measure α) (Tx : Set α) : Measure α :=
  μ_X.withDensity (fun x ↦ ENNReal.ofReal (uniformSupportDensity μ_X Tx x))

/-- Definitional unfolding of `uniformSupportMeasure`. -/
theorem uniformSupportMeasure_def (μ_X : Measure α) (Tx : Set α) : uniformSupportMeasure μ_X Tx =
    μ_X.withDensity (fun x ↦ ENNReal.ofReal (uniformSupportDensity μ_X Tx x)) := rfl

/-- `uniformSupportMeasure μ_X Tx` is a probability measure whenever `0 < μ_X Tx < ⊤`. -/
theorem isProbabilityMeasure_uniformSupportMeasure {μ_X : Measure α} {Tx : Set α}
    (hTx : MeasurableSet Tx) (hpos : 0 < μ_X Tx) (htop : μ_X Tx ≠ ⊤) :
    IsProbabilityMeasure (uniformSupportMeasure μ_X Tx) where
  measure_univ := by
    rw [uniformSupportMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcomp : (fun x : α ↦ ENNReal.ofReal (uniformSupportDensity μ_X Tx x)) =
        Tx.indicator (fun _ ↦ ENNReal.ofReal (μ_X.real Tx)⁻¹) := by
      ext x; by_cases hx : x ∈ Tx <;> simp [hx, uniformSupportDensity]
    rw [hcomp, lintegral_indicator hTx, setLIntegral_const, Measure.real_def]
    nth_rw 2 [← ENNReal.ofReal_toReal htop]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      inv_mul_cancel₀ (ENNReal.toReal_pos hpos.ne' htop).ne', ENNReal.ofReal_one]

/-- Specialization of `mindValueFunction_le_optimal` to `uniformSupportMeasure μ_X Tx`. -/
theorem mindValueFunction_le_optimal_of_uniformMeasure {μ_X : Measure α} {μ_Y : Measure β}
    [SigmaFinite μ_Y] {Tx : Set α} {Ty : Set β} {P_Y : Measure β} {P_XY : Measure (α × β)}
    [IsFiniteMeasure P_Y] [IsFiniteMeasure P_XY] {p_Y : β → ℝ} {p_XY : α × β → ℝ}
    (hTx : MeasurableSet Tx) (hpos : 0 < μ_X Tx) (htop : μ_X Tx ≠ ⊤)
    (hpY_meas : Measurable p_Y) (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z)))
    {D : α × β → ℝ} (hD_Ioo : ∀ z ∈ Tx ×ˢ Ty, D z ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : Integrable (fun z : α × β ↦ μ_X.real Tx * Real.log (D z))
      ((uniformSupportMeasure μ_X Tx).prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    mindValueFunction (μ_X.real Tx) (uniformSupportMeasure μ_X Tx) P_Y P_XY D ≤
      mindValueFunction (μ_X.real Tx) (uniformSupportMeasure μ_X Tx) P_Y P_XY
        (optimalUnsupervisedDiscriminator p_Y p_XY) :=
  let _ := isProbabilityMeasure_uniformSupportMeasure hTx hpos htop
  mindValueFunction_le_optimal (ENNReal.toReal_pos hpos.ne' htop) (measurable_const.indicator hTx)
    (fun _ hx ↦ uniformSupportDensity_of_mem μ_X hx)
    (fun _ hx ↦ uniformSupportDensity_of_notMem μ_X hx) (uniformSupportMeasure_def μ_X Tx)
    hpY_meas hpY_on hpY_off hPY hpXY_meas hpXY_nn hpXY_off hPXY hD_Ioo hint1 hint2

/-- Specialization of `mindValueFunction_eq_optimal_iff` to `uniformSupportMeasure μ_X Tx`. -/
theorem mindValueFunction_eq_optimal_iff_of_uniformMeasure {μ_X : Measure α} {μ_Y : Measure β}
    [SigmaFinite μ_X] [SigmaFinite μ_Y] {Tx : Set α} {Ty : Set β} {P_Y : Measure β}
    {P_XY : Measure (α × β)} [IsFiniteMeasure P_Y] [IsFiniteMeasure P_XY]
    {p_Y : β → ℝ} {p_XY : α × β → ℝ}
    (hTx : MeasurableSet Tx) (hpos : 0 < μ_X Tx) (htop : μ_X Tx ≠ ⊤)
    (hpY_meas : Measurable p_Y) (hpY_on : ∀ y ∈ Ty, 0 < p_Y y) (hpY_off : ∀ y ∉ Ty, p_Y y = 0)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)))
    (hpXY_meas : Measurable p_XY) (hpXY_nn : ∀ z : α × β, 0 ≤ p_XY z)
    (hpXY_off : ∀ z ∉ Tx ×ˢ Ty, p_XY z = 0)
    (hPXY : P_XY = (μ_X.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (p_XY z)))
    {D : α × β → ℝ} (hD_Ioo : ∀ z ∈ Tx ×ˢ Ty, D z ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : Integrable (fun z : α × β ↦ μ_X.real Tx * Real.log (D z))
      ((uniformSupportMeasure μ_X Tx).prod P_Y))
    (hint2 : Integrable (fun z : α × β ↦ Real.log (1 - D z)) P_XY) :
    mindValueFunction (μ_X.real Tx) (uniformSupportMeasure μ_X Tx) P_Y P_XY D =
        mindValueFunction (μ_X.real Tx) (uniformSupportMeasure μ_X Tx) P_Y P_XY
          (optimalUnsupervisedDiscriminator p_Y p_XY) ↔
      ∀ᵐ z ∂(μ_X.restrict Tx).prod (μ_Y.restrict Ty),
        D z = optimalUnsupervisedDiscriminator p_Y p_XY z :=
  let _ := isProbabilityMeasure_uniformSupportMeasure hTx hpos htop
  mindValueFunction_eq_optimal_iff (ENNReal.toReal_pos hpos.ne' htop)
    (measurable_const.indicator hTx) (fun _ hx ↦ uniformSupportDensity_of_mem μ_X hx)
    (fun _ hx ↦ uniformSupportDensity_of_notMem μ_X hx) (uniformSupportMeasure_def μ_X Tx)
    hpY_meas hpY_on hpY_off hPY hpXY_meas hpXY_nn hpXY_off hPXY hD_Ioo hint1 hint2

end UniformSupportMeasure

end Papers.arxiv_2205_07061
