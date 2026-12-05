module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.OuterBoundLemma

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Correlated GBC Channel and Sato First- and Second-Order Optimization

This module formalizes the correlated Gaussian broadcast channel
$V_\rho \in \mathcal{W}_{\mathrm{SM}}(W)$ with noise correlation $\rho \in [-1, 1]$,
verifies that $V_\rho$ shares the conditional marginal distributions of `hbgbcSingleKernel h₁ h₂`,
defines the Sato first- and second-order outer bound quantities
$\mathsf{C}_{\rho,1}, \mathsf{C}_{\rho,2}, \mathsf{V}_{\rho,1}, \mathsf{V}_{\rho,2}$
and their optimized counterparts $\mathsf{C}_{\mathrm{s}}^*, \mathsf{V}_{\mathrm{s}}^*,
\mathsf{V}_{\mathrm{s,a}}^*$, and proves that $\rho_1 = \sqrt{h_1 / h_2}$ minimizes the
first-order rate bound and that
$\mathsf{C}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P}) < \mathsf{C}(h_2 \mathsf{P})$
for $0 \le h_1 < h_2$ and $p < 1$.

## Main declarations

- **Correlated GBC kernel**: `correlatedNoiseCov`, `correlatedHbgbcKernel`,
  `sameMarginals_correlatedHbgbcKernel`.
- **Sato rate & dispersion functions**: `hRho`, `cRho1`, `cRho2`, `vRho1`, `vRho2`, `rhoOpt`,
  `satoCOpt`, `satoVAddOpt`, `satoVOpt`.
- **Minimization & comparison theorems**: `hRho_rhoOpt_le`, `hRho_rhoOpt`,
  `exists_rho_hRho_lt`, `satoCOpt_le_cRho1`, `cRho1_and_vRho_at_rhoOpt`,
  `sato_homogeneous_eq`, `satoCOpt_lt_gaussianCap`, `satoVOpt_pos`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 3.2 (`\eqref{eq:converse_sato_fo_term_opt}`–`\eqref{eq:sato_additional_variance_opt}`,
  `\eqref{eq:sum_rate_ub_hom}`, lines 188–218): `satoCOpt`, `satoVOpt`, `satoVAddOpt`,
  `sato_homogeneous_eq`, `satoCOpt_lt_gaussianCap`.
- Appendix B (`\eqref{eq:fo_term}`–`\eqref{eq:third_summand_sato}`, lines 391–485):
  `correlatedHbgbcKernel`, `sameMarginals_correlatedHbgbcKernel`, `hRho`, `cRho1`, `cRho2`,
  `vRho1`, `vRho2`, `hRho_rhoOpt_le`, `hRho_rhoOpt`, `satoCOpt_le_cRho1`,
  `cRho1_and_vRho_at_rhoOpt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Correlated two-user Gaussian broadcast channel $V_\rho \in \mathcal{W}_{\mathrm{SM}}(W)$ -/

/-- $2 \times 2$ unit-variance noise covariance matrix with correlation `ρ`. -/
@[expose] def correlatedNoiseCov (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ

/-- Symmetry of `correlatedNoiseCov ρ`. -/
theorem isSymm_correlatedNoiseCov (ρ : ℝ) : (correlatedNoiseCov ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, correlatedNoiseCov, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · rfl

/-- Positive semidefiniteness of `correlatedNoiseCov ρ` for `|ρ| ≤ 1`. -/
theorem posSemidef_correlatedNoiseCov {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (correlatedNoiseCov ρ).PosSemidef := by
  refine ⟨isSymm_correlatedNoiseCov ρ, fun v ↦ ?_⟩
  simp only [star_trivial]
  dsimp only [correlatedNoiseCov, Matrix.of_apply]
  rw [Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.sum_univ_two,
    Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ mul_zero _),
    Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ mul_zero _),
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have h1 : -1 ≤ ρ ∧ ρ ≤ 1 := abs_le.mp hρ
  have hsq : 0 ≤ (v 0 + ρ * v 1) ^ 2 + (1 - ρ ^ 2) * v 1 ^ 2 := by
    have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    positivity
  linarith

/-- Positive definiteness of `correlatedNoiseCov ρ` for `|ρ| < 1`. -/
theorem posDef_correlatedNoiseCov {ρ : ℝ} (hρ : |ρ| < 1) :
    (correlatedNoiseCov ρ).PosDef := by
  refine ⟨isSymm_correlatedNoiseCov ρ, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  dsimp only [correlatedNoiseCov, Matrix.of_apply]
  rw [Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.sum_univ_two,
    Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ mul_zero _),
    Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ mul_zero _),
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have h1 : -1 < ρ ∧ ρ < 1 := abs_lt.mp hρ
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have heq : (v 0 * 1) * v 0 + (v 0 * ρ) * v 1 + ((v 1 * ρ) * v 0 + (v 1 * 1) * v 1) =
      (v 0 + ρ * v 1) ^ 2 + (1 - ρ ^ 2) * v 1 ^ 2 := by ring
  rw [heq]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
    simp [hv1, sq_pos_of_ne_zero hv0]
  · have hpos2 : 0 < (1 - ρ ^ 2) * v 1 ^ 2 := mul_pos h1m (sq_pos_of_ne_zero hv1)
    have hnonneg1 : 0 ≤ (v 0 + ρ * v 1) ^ 2 := sq_nonneg _
    linarith

/-- Single-letter correlated HB-GBC Markov kernel `correlatedHbgbcKernel h₁ h₂ ρ` realized via
correlated Gaussian innovations $Y_1 = \sqrt{h_1} x + Z_1$ and
$Y_2 = \sqrt{h_2} x + \rho Z_1 + \sqrt{1 - \rho^2} Z_2$ with independent
$Z_1, Z_2 \sim \mathcal{N}(0, 1)$ (`main.tex:391`). -/
@[expose] def correlatedHbgbcKernel (h₁ h₂ ρ : ℝ) : Kernel ℝ (ℝ × ℝ) where
  toFun x :=
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ ↦
        (Real.sqrt h₁ * x + z.1,
         Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmap : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
        (Real.sqrt h₁ * p.1 + p.2.1,
         Real.sqrt h₂ * p.1 + ρ * p.2.1 + Real.sqrt (1 - ρ ^ 2) * p.2.2)) :=
      ((measurable_const.mul measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_const.mul measurable_fst).add
          (measurable_const.mul (measurable_fst.comp measurable_snd))).add
          (measurable_const.mul (measurable_snd.comp measurable_snd)))
    have hmeas_x : ∀ x : ℝ, Measurable (fun z : ℝ × ℝ ↦
        (Real.sqrt h₁ * x + z.1,
         Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) := fun x ↦
      hmap.comp (measurable_const.prodMk measurable_id)
    simp_rw [Measure.map_apply (hmeas_x _) hs]
    let Q₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    exact (Kernel.const ℝ Q₂).measurable_kernel_prodMk_left (hs.preimage hmap)

/-- Defining formula for `correlatedHbgbcKernel h₁ h₂ ρ x`. -/
theorem correlatedHbgbcKernel_apply (h₁ h₂ ρ x : ℝ) :
    correlatedHbgbcKernel h₁ h₂ ρ x =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun z : ℝ × ℝ ↦
          (Real.sqrt h₁ * x + z.1,
           Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) := rfl

/-- `correlatedHbgbcKernel h₁ h₂ ρ` is a Markov kernel. -/
instance instIsMarkovKernelCorrelatedHbgbcKernel (h₁ h₂ ρ : ℝ) :
    IsMarkovKernel (correlatedHbgbcKernel h₁ h₂ ρ) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map _)
    have : AEMeasurable (fun z : ℝ × ℝ ↦
        (Real.sqrt h₁ * x + z.1,
         Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by fun_prop
    infer_instance

/-- For `|ρ| ≤ 1`, `correlatedHbgbcKernel h₁ h₂ ρ` has the exact same conditional marginals as
`hbgbcSingleKernel h₁ h₂` ($V_\rho \in \mathcal{W}_{\mathrm{SM}}(W)$, `main.tex:391, 446`). -/
theorem sameMarginals_correlatedHbgbcKernel {h₁ h₂ ρ : ℝ} (hρ : |ρ| ≤ 1) :
    SameMarginals (correlatedHbgbcKernel h₁ h₂ ρ) (hbgbcSingleKernel h₁ h₂) := by
  have h1 : -1 ≤ ρ ∧ ρ ≤ 1 := abs_le.mp hρ
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  rw [sameMarginals_def, hbgbcSingleKernel_map_fst, hbgbcSingleKernel_map_snd]
  constructor
  · ext x s hs
    have hmap_x : Measurable (fun z : ℝ × ℝ ↦
        (Real.sqrt h₁ * x + z.1,
         Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) := by fun_prop
    rw [Kernel.map_apply' _ measurable_fst _ hs, awgnSingleKernel_apply]
    change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map _) (Prod.fst ⁻¹' s) = _
    rw [Measure.map_apply hmap_x (measurable_fst hs),
      show (fun z : ℝ × ℝ ↦ (Real.sqrt h₁ * x + z.1,
        Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) ⁻¹' (Prod.fst ⁻¹' s) =
        ((fun z₁ : ℝ ↦ Real.sqrt h₁ * x + z₁) ∘ Prod.fst) ⁻¹' s by ext z; rfl,
      ← Measure.map_apply (by fun_prop) hs,
      ← Measure.map_map (measurable_const_add _) measurable_fst]
    have hfst : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = gaussianReal 0 1 :=
      Measure.fst_prod
    rw [hfst, gaussianReal_map_const_add, zero_add]
  · ext x s hs
    have hmap_x : Measurable (fun z : ℝ × ℝ ↦
        (Real.sqrt h₁ * x + z.1,
         Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) := by fun_prop
    rw [Kernel.map_apply' _ measurable_snd _ hs, awgnSingleKernel_apply]
    change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map _) (Prod.snd ⁻¹' s) = _
    rw [Measure.map_apply hmap_x (measurable_snd hs)]
    let φ : ℝ × ℝ → ℝ := fun z ↦ ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2
    have hpre : (fun z : ℝ × ℝ ↦ (Real.sqrt h₁ * x + z.1,
        Real.sqrt h₂ * x + ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) ⁻¹' (Prod.snd ⁻¹' s) =
        ((fun u : ℝ ↦ Real.sqrt h₂ * x + u) ∘ φ) ⁻¹' s := by
      ext z; simp [φ, add_assoc]
    have hφ_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map φ = gaussianReal 0 1 := by
      have hprod_eq : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map φ =
          ((gaussianReal 0 1).map (fun z₁ ↦ ρ * z₁)) ∗
          ((gaussianReal 0 1).map (fun z₂ ↦ Real.sqrt (1 - ρ ^ 2) * z₂)) := by
        rw [Measure.conv,
          Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
            (f := fun z₁ ↦ ρ * z₁) (g := fun z₂ ↦ Real.sqrt (1 - ρ ^ 2) * z₂)
            (by fun_prop) (by fun_prop),
          Measure.map_map measurable_add (by fun_prop)]
        rfl
      rw [hprod_eq, gaussianReal_map_const_mul, gaussianReal_map_const_mul,
        gaussianReal_conv_gaussianReal]
      congr 1
      · ring
      · apply NNReal.eq
        simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, mul_one]
        rw [Real.sq_sqrt h1m]
        ring
    rw [hpre, ← Measure.map_apply (by fun_prop) hs,
      ← Measure.map_map (measurable_const_add _) (by fun_prop),
      hφ_law, gaussianReal_map_const_add, zero_add]

/-! ### Sato first- and second-order outer bound parameters (`main.tex:188–194, 401–485`) -/

/-- Effective cooperative SNR gain $h_\rho := \frac{h_1 + h_2 - 2\rho\sqrt{h_1 h_2}}{1 - \rho^2}$
(`main.tex:408`). -/
@[expose] def hRho (h₁ h₂ ρ : ℝ) : ℝ :=
  (h₁ + h₂ - 2 * ρ * Real.sqrt (h₁ * h₂)) / (1 - ρ ^ 2)

/-- Defining formula for `hRho`. -/
theorem hRho_def (h₁ h₂ ρ : ℝ) :
    hRho h₁ h₂ ρ = (h₁ + h₂ - 2 * ρ * Real.sqrt (h₁ * h₂)) / (1 - ρ ^ 2) := rfl

/-- Exact excess identity $h_\rho - h_2 = \frac{(\sqrt{h_1} - \rho\sqrt{h_2})^2}{1 - \rho^2}$
for $0 \le h_1$, $0 \le h_2$, and $\rho^2 \ne 1$. -/
theorem hRho_sub_eq {h₁ h₂ ρ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hρ : 1 - ρ ^ 2 ≠ 0) :
    hRho h₁ h₂ ρ - h₂ = (Real.sqrt h₁ - ρ * Real.sqrt h₂) ^ 2 / (1 - ρ ^ 2) := by
  rw [hRho_def, div_sub' hρ, Real.sqrt_mul hh₁]
  congr 1
  calc h₁ + h₂ - 2 * ρ * (Real.sqrt h₁ * Real.sqrt h₂) - (1 - ρ ^ 2) * h₂
      = Real.sqrt h₁ ^ 2 - 2 * ρ * (Real.sqrt h₁ * Real.sqrt h₂) + ρ ^ 2 * Real.sqrt h₂ ^ 2 := by
        rw [Real.sq_sqrt hh₁, Real.sq_sqrt hh₂]; ring
    _ = (Real.sqrt h₁ - ρ * Real.sqrt h₂) ^ 2 := by ring

/-- Global lower bound $h_2 \le h_\rho$ for all $0 \le h_1 \le h_2$ and $|\rho| < 1$
(`main.tex:451–465`). -/
theorem hRho_rhoOpt_le {h₁ h₂ ρ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hρ : |ρ| < 1) :
    h₂ ≤ hRho h₁ h₂ ρ := by
  have h1m : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ; nlinarith
  rw [← sub_nonneg, hRho_sub_eq hh₁ hh₂ h1m.ne']
  positivity

/-- Optimal correlation $\rho_1 = \sqrt{h_1 / h_2}$ (`main.tex:459`). -/
@[expose] def rhoOpt (h₁ h₂ : ℝ) : ℝ := Real.sqrt (h₁ / h₂)

/-- Defining formula for `rhoOpt`. -/
theorem rhoOpt_def (h₁ h₂ : ℝ) : rhoOpt h₁ h₂ = Real.sqrt (h₁ / h₂) := rfl

/-- For $0 \le h_1 < h_2$, $\rho_1 = \sqrt{h_1 / h_2}$ lies in $[0, 1)$ and achieves
$h_{\rho_1} = h_2$ (`main.tex:461`). -/
theorem hRho_rhoOpt {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (h12 : h₁ < h₂) :
    0 ≤ rhoOpt h₁ h₂ ∧ rhoOpt h₁ h₂ < 1 ∧ hRho h₁ h₂ (rhoOpt h₁ h₂) = h₂ := by
  have hdiv0 : 0 ≤ h₁ / h₂ := div_nonneg hh₁ hh₂.le
  have hdiv1 : h₁ / h₂ < 1 := (div_lt_one hh₂).mpr h12
  have hopt0 : 0 ≤ rhoOpt h₁ h₂ := Real.sqrt_nonneg _
  have hopt1 : rhoOpt h₁ h₂ < 1 := by
    dsimp only [rhoOpt]; nlinarith [Real.sq_sqrt hdiv0, Real.sqrt_nonneg (h₁ / h₂)]
  have h1m : 1 - (rhoOpt h₁ h₂) ^ 2 ≠ 0 := by nlinarith
  refine ⟨hopt0, hopt1, ?_⟩
  rw [← sub_eq_zero, hRho_sub_eq hh₁ hh₂.le h1m]
  have hzero : Real.sqrt h₁ - rhoOpt h₁ h₂ * Real.sqrt h₂ = 0 := by
    dsimp only [rhoOpt]
    rw [Real.sqrt_div hh₁, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hh₂).ne', sub_self]
  rw [hzero]; simp

/-- When $h_1 = h_2 > 0$, $h_\rho = \frac{2 h_2}{1 + \rho}$ approaches $h_2$ arbitrarily closely
as $\rho \to 1^-$ (`\rho \in [0, 1)`). -/
theorem exists_rho_hRho_lt {h₂ δ : ℝ} (hh₂ : 0 < h₂) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ h₂ ≤ hRho h₂ h₂ ρ ∧ hRho h₂ h₂ ρ < h₂ + δ := by
  let t : ℝ := max 0 (1 - 2 * δ / (h₂ + δ))
  let ρ : ℝ := (1 + t) / 2
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < 1 := by
    refine max_lt zero_lt_one ?_
    have : 0 < 2 * δ / (h₂ + δ) := by positivity
    linarith
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ_gt : 1 - 2 * δ / (h₂ + δ) < ρ := by
    have : t < ρ := by dsimp only [ρ]; linarith
    exact (le_max_right _ _).trans_lt this
  refine ⟨ρ, hρ0, hρ1, hRho_rhoOpt_le hh₂.le hh₂.le (abs_lt.mpr ⟨by linarith, hρ1⟩), ?_⟩
  have heq : hRho h₂ h₂ ρ = 2 * h₂ / (1 + ρ) := by
    rw [hRho_def, Real.sqrt_mul_self hh₂.le]
    have h1n : 1 - ρ ≠ 0 := by linarith
    calc (h₂ + h₂ - 2 * ρ * h₂) / (1 - ρ ^ 2)
        = (2 * h₂ * (1 - ρ)) / ((1 + ρ) * (1 - ρ)) := by ring
      _ = 2 * h₂ / (1 + ρ) := mul_div_mul_right _ _ h1n
  rw [heq, div_lt_iff₀ (by linarith)]
  have hmul : (h₂ + δ) * (1 - 2 * δ / (h₂ + δ)) = h₂ - δ := by
    field_simp [(by linarith : h₂ + δ ≠ 0)]; ring
  nlinarith

/-- Normalized mean constant $\mathsf{C}_{\rho,1}$ (`\eqref{eq:fo_term}`, `main.tex:402`). -/
@[expose] def cRho1 (h₁ h₂ p P ρ : ℝ) : ℝ :=
  p * gaussianCap (hRho h₁ h₂ ρ * P) + (1 - p) * gaussianCap (h₁ * P) +
    Real.logb 2 (Real.exp 1) * ((1 - p) / 2) *
      (hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P) - h₁ / (1 + h₁ * P)) * P

/-- Defining formula for `cRho1`. -/
theorem cRho1_def (h₁ h₂ p P ρ : ℝ) :
    cRho1 h₁ h₂ p P ρ =
      p * gaussianCap (hRho h₁ h₂ ρ * P) + (1 - p) * gaussianCap (h₁ * P) +
        Real.logb 2 (Real.exp 1) * ((1 - p) / 2) *
          (hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P) - h₁ / (1 + h₁ * P)) * P := rfl

/-- Power-excess mean coefficient $\mathsf{C}_{\rho,2}$ (`\eqref{eq:c_rho_2}`, `main.tex:406`). -/
@[expose] def cRho2 (h₁ h₂ P ρ : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1) / 2) *
    (h₁ / (1 + h₁ * P) - hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P))

/-- Defining formula for `cRho2`. -/
theorem cRho2_def (h₁ h₂ P ρ : ℝ) :
    cRho2 h₁ h₂ P ρ =
      (Real.logb 2 (Real.exp 1) / 2) *
        (h₁ / (1 + h₁ * P) - hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P)) := rfl

/-- Baseline variance constant $\mathsf{V}_{\rho,1}$ (`main.tex:414`). -/
@[expose] def vRho1 (h₁ h₂ p P ρ : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 / 4 *
    ((p * 2 * (hRho h₁ h₂ ρ) ^ 2 * P ^ 2 + 4 * hRho h₁ h₂ ρ * P) /
      (1 + hRho h₁ h₂ ρ * P) ^ 2 +
     (1 - p) * (2 * h₁ ^ 2 * P ^ 2 / (1 + h₁ * P) ^ 2))

/-- Defining formula for `vRho1`. -/
theorem vRho1_def (h₁ h₂ p P ρ : ℝ) :
    vRho1 h₁ h₂ p P ρ =
      (Real.logb 2 (Real.exp 1)) ^ 2 / 4 *
        ((p * 2 * (hRho h₁ h₂ ρ) ^ 2 * P ^ 2 + 4 * hRho h₁ h₂ ρ * P) /
          (1 + hRho h₁ h₂ ρ * P) ^ 2 +
         (1 - p) * (2 * h₁ ^ 2 * P ^ 2 / (1 + h₁ * P) ^ 2)) := rfl

/-- Power-excess variance coefficient $\mathsf{V}_{\rho,2}$ (`main.tex:418`). -/
@[expose] def vRho2 (h₁ h₂ P ρ : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 / 4 *
    (4 * h₁ / (1 + h₁ * P) ^ 2 - 4 * hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P) ^ 2)

/-- Defining formula for `vRho2`. -/
theorem vRho2_def (h₁ h₂ P ρ : ℝ) :
    vRho2 h₁ h₂ P ρ =
      (Real.logb 2 (Real.exp 1)) ^ 2 / 4 *
        (4 * h₁ / (1 + h₁ * P) ^ 2 - 4 * hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P) ^ 2) := rfl

/-- Optimal Sato first-order sum-rate bound $\mathsf{C}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P})$
(`\eqref{eq:converse_sato_fo_term_opt}`, `main.tex:188`). -/
@[expose] def satoCOpt (h₁ h₂ p P : ℝ) : ℝ :=
  p * gaussianCap (h₂ * P) + (1 - p) * gaussianCap (h₁ * P) +
    Real.logb 2 (Real.exp 1) * ((1 - p) / 2) *
      (h₂ / (1 + h₂ * P) - h₁ / (1 + h₁ * P)) * P

/-- Defining formula for `satoCOpt`. -/
theorem satoCOpt_def (h₁ h₂ p P : ℝ) :
    satoCOpt h₁ h₂ p P =
      p * gaussianCap (h₂ * P) + (1 - p) * gaussianCap (h₁ * P) +
        Real.logb 2 (Real.exp 1) * ((1 - p) / 2) *
          (h₂ / (1 + h₂ * P) - h₁ / (1 + h₁ * P)) * P := rfl

/-- Additional Sato dispersion term $\mathsf{V}_{\mathrm{s,a}}^*(h_1, h_2, \mathsf{P})$
(`\eqref{eq:sato_additional_variance_opt}`, `main.tex:190–193`). -/
@[expose] def satoVAddOpt (h₁ h₂ P : ℝ) : ℝ :=
  if P ^ 2 < 1 / (h₁ * h₂) then
    4 * h₁ * P / (1 + h₁ * P) ^ 2 - 4 * h₂ * P / (1 + h₂ * P) ^ 2
  else 0

/-- Defining formula for `satoVAddOpt`. -/
theorem satoVAddOpt_def (h₁ h₂ P : ℝ) :
    satoVAddOpt h₁ h₂ P =
      if P ^ 2 < 1 / (h₁ * h₂) then
        4 * h₁ * P / (1 + h₁ * P) ^ 2 - 4 * h₂ * P / (1 + h₂ * P) ^ 2
      else 0 := rfl

/-- Optimal Sato second-order sum-rate dispersion
$\mathsf{V}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P})$
(`\eqref{eq:converse_sato_variance_opt}`, `main.tex:189`). -/
@[expose] def satoVOpt (h₁ h₂ p P : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 / 4 *
    ((p * 2 * h₂ ^ 2 * P ^ 2 + 4 * h₂ * P) / (1 + h₂ * P) ^ 2 +
     (1 - p) * (2 * h₁ ^ 2 * P ^ 2 / (1 + h₁ * P) ^ 2) +
     (1 - p) * satoVAddOpt h₁ h₂ P)

/-- Defining formula for `satoVOpt`. -/
theorem satoVOpt_def (h₁ h₂ p P : ℝ) :
    satoVOpt h₁ h₂ p P =
      (Real.logb 2 (Real.exp 1)) ^ 2 / 4 *
        ((p * 2 * h₂ ^ 2 * P ^ 2 + 4 * h₂ * P) / (1 + h₂ * P) ^ 2 +
         (1 - p) * (2 * h₁ ^ 2 * P ^ 2 / (1 + h₁ * P) ^ 2) +
         (1 - p) * satoVAddOpt h₁ h₂ P) := rfl

/-- Global optimality of $\rho_1 = \sqrt{h_1 / h_2}$: for all $0 \le h_1 \le h_2$, $0 \le P$,
$p \in [0, 1]$, and $|\rho| < 1$,
$\mathsf{C}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P}) \le
\mathsf{C}_{\rho,1}(h_1, h_2, p, \mathsf{P}, \rho)$ (`main.tex:448–485`). -/
theorem satoCOpt_le_cRho1 {h₁ h₂ p P ρ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP : 0 ≤ P) (hρ : |ρ| < 1) :
    satoCOpt h₁ h₂ p P ≤ cRho1 h₁ h₂ p P ρ := by
  have hhρ : h₂ ≤ hRho h₁ h₂ ρ := hRho_rhoOpt_le hh₁ hh₂ hρ
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hcap : gaussianCap (h₂ * P) ≤ gaussianCap (hRho h₁ h₂ ρ * P) :=
    monotoneOn_gaussianCap (mul_nonneg hh₂ hP) (mul_nonneg (hh₂.trans hhρ) hP)
      (mul_le_mul_of_nonneg_right hhρ hP)
  have hfrac : h₂ / (1 + h₂ * P) ≤ hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P) := by
    have hd1 : 0 < 1 + h₂ * P := by positivity
    have hd2 : 0 < 1 + hRho h₁ h₂ ρ * P := by
      have : 0 ≤ hRho h₁ h₂ ρ := hh₂.trans hhρ
      positivity
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  dsimp only [satoCOpt, cRho1]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have ht1 : p * gaussianCap (h₂ * P) ≤ p * gaussianCap (hRho h₁ h₂ ρ * P) :=
    mul_le_mul_of_nonneg_left hcap hp₀
  have ht2 : Real.logb 2 (Real.exp 1) * ((1 - p) / 2) *
      (h₂ / (1 + h₂ * P) - h₁ / (1 + h₁ * P)) * P ≤
      Real.logb 2 (Real.exp 1) * ((1 - p) / 2) *
      (hRho h₁ h₂ ρ / (1 + hRho h₁ h₂ ρ * P) - h₁ / (1 + h₁ * P)) * P := by
    refine mul_le_mul_of_nonneg_right ?_ hP
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- At $\rho_1 = \sqrt{h_1 / h_2}$ ($0 \le h_1 < h_2$),
$\mathsf{C}_{\rho_1, 1} = \mathsf{C}_{\mathrm{s}}^*$ and
$\mathsf{V}_{\rho_1, 1} + \mathsf{V}_{\rho_1, 2}(1 - p)\mathsf{P}
\mathbbm{1}(\mathsf{P}^2 < 1/(h_1 h_2)) = \mathsf{V}_{\mathrm{s}}^*$ (`main.tex:485`). -/
theorem cRho1_and_vRho_at_rhoOpt {h₁ h₂ p P : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (h12 : h₁ < h₂) :
    cRho1 h₁ h₂ p P (rhoOpt h₁ h₂) = satoCOpt h₁ h₂ p P ∧
    vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) +
      (if P ^ 2 < 1 / (h₁ * h₂) then vRho2 h₁ h₂ P (rhoOpt h₁ h₂) * ((1 - p) * P) else 0) =
      satoVOpt h₁ h₂ p P := by
  have hopt := (hRho_rhoOpt hh₁ hh₂ h12).2.2
  refine ⟨by simp [cRho1, satoCOpt, hopt], ?_⟩
  dsimp only [vRho1, vRho2, satoVOpt, satoVAddOpt]
  rw [hopt]
  split_ifs <;> ring

/-- Homogeneous blocklength specialization ($p = 1$, `main.tex:200–206`):
$\mathsf{C}_{\mathrm{s}}^*(h_1, h_2, 1, \mathsf{P}) = \mathsf{C}(h_2 \mathsf{P})$ and
$\mathsf{V}_{\mathrm{s}}^*(h_1, h_2, 1, \mathsf{P}) = \mathsf{V}(h_2 \mathsf{P})$. -/
theorem sato_homogeneous_eq (h₁ h₂ P : ℝ) :
    satoCOpt h₁ h₂ 1 P = gaussianCap (h₂ * P) ∧
    satoVOpt h₁ h₂ 1 P = shellDisp (h₂ * P) := by
  refine ⟨by simp [satoCOpt], ?_⟩
  simp only [satoVOpt, sub_self, zero_mul, add_zero, one_mul, shellDisp_def]
  ring

/-- **Strict First-Order Improvement (`main.tex:212–218`)**: for $0 \le h_1 < h_2$,
$0 < \mathsf{P}$, and $0 \le p < 1$, the heterogeneous Sato first-order bound is strictly tighter
than $\mathsf{C}(h_2 \mathsf{P})$. -/
theorem satoCOpt_lt_gaussianCap {h₁ h₂ p P : ℝ} (hh₁ : 0 ≤ h₁) (h12 : h₁ < h₂)
    (hp₁ : p < 1) (hP : 0 < P) :
    satoCOpt h₁ h₂ p P < gaussianCap (h₂ * P) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  let f : ℝ → ℝ := fun x ↦ gaussianCap x - (Real.logb 2 (Real.exp 1) / 2) * (x / (1 + x))
  have hf_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((Real.logb 2 (Real.exp 1) / 2) * (x / (1 + x) ^ 2)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hcap_d : HasDerivAt gaussianCap ((Real.logb 2 (Real.exp 1) / 2) * (1 + x)⁻¹) x := by
      have hlog_eq : gaussianCap = fun u ↦ (Real.log (1 + u) / Real.log 2) / 2 := by
        ext u; simp [gaussianCap_def, Real.logb]
      rw [hlog_eq]
      have hd1 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + x)) x :=
        ((hasDerivAt_id' x).const_add 1).log h1x
      have hd2 : HasDerivAt (fun u ↦ (Real.log (1 + u) / Real.log 2) / 2)
          ((1 / (1 + x) / Real.log 2) / 2) x :=
        (hd1.div_const _).div_const _
      convert hd2 using 1
      rw [Real.logb, Real.log_exp]
      ring
    have hrat_d : HasDerivAt (fun u ↦ u / (1 + u)) ((1 + x) ^ 2)⁻¹ x := by
      have hd := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) h1x
      convert hd using 1; field_simp; ring
    have hsub := hcap_d.sub (hrat_d.const_mul (Real.logb 2 (Real.exp 1) / 2))
    convert hsub using 1
    field_simp
    ring
  have hf_lt : f (h₁ * P) < f (h₂ * P) := by
    have hxy : h₁ * P < h₂ * P := mul_lt_mul_of_pos_right h12 hP
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun x ↦ (Real.logb 2 (Real.exp 1) / 2) * (x / (1 + x) ^ 2)) hxy
      (by
        refine ContinuousOn.sub ?_ ?_
        · intro x hx
          have h1x : 1 + x ≠ 0 := by have : 0 ≤ x := (mul_nonneg hh₁ hP.le).trans hx.1; linarith
          have hlog_eq : gaussianCap = fun u ↦ (Real.log (1 + u) / Real.log 2) / 2 := by
            ext u; simp [gaussianCap_def, Real.logb]
          rw [hlog_eq]
          have hcont := ((continuous_const.add continuous_id).continuousAt.log h1x).div_const
            (Real.log 2)
          exact (hcont.div_const 2).continuousWithinAt
        · intro x hx
          have h1x : 1 + x ≠ 0 := by have : 0 ≤ x := (mul_nonneg hh₁ hP.le).trans hx.1; linarith
          have hcont := continuous_id.continuousAt.div
            (continuous_const.add continuous_id).continuousAt h1x
          exact (hcont.const_mul _).continuousWithinAt)
      (fun x hx ↦ hf_deriv x ((mul_nonneg hh₁ hP.le).trans_lt hx.1))
    have hc_pos : 0 < c := (mul_nonneg hh₁ hP.le).trans_lt hc.1
    have hderiv_pos : 0 < (Real.logb 2 (Real.exp 1) / 2) * (c / (1 + c) ^ 2) := by positivity
    have hdiff : f (h₂ * P) - f (h₁ * P) =
        ((Real.logb 2 (Real.exp 1) / 2) * (c / (1 + c) ^ 2)) * (h₂ * P - h₁ * P) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    linarith [mul_pos hderiv_pos (sub_pos.mpr hxy)]
  have hdiff_eq : gaussianCap (h₂ * P) - satoCOpt h₁ h₂ p P =
      (1 - p) * (f (h₂ * P) - f (h₁ * P)) := by
    dsimp only [satoCOpt, f]
    ring
  linarith [mul_pos h1p (sub_pos.mpr hf_lt)]

/-- Strict positivity $\mathsf{V}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P}) > 0$ for all
$0 < h_1 \le h_2$, $0 < \mathsf{P}$, and $p \in [0, 1]$. -/
theorem satoVOpt_pos {h₁ h₂ p P : ℝ} (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP : 0 < P) :
    0 < satoVOpt h₁ h₂ p P := by
  have hh₂ : 0 < h₂ := hh₁.trans_le h12
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  dsimp only [satoVOpt, satoVAddOpt]
  refine mul_pos (by positivity) ?_
  split_ifs with hlt
  · have hsimp : (p * 2 * h₂ ^ 2 * P ^ 2 + 4 * h₂ * P) / (1 + h₂ * P) ^ 2 +
        (1 - p) * (2 * h₁ ^ 2 * P ^ 2 / (1 + h₁ * P) ^ 2) +
        (1 - p) * (4 * h₁ * P / (1 + h₁ * P) ^ 2 - 4 * h₂ * P / (1 + h₂ * P) ^ 2) =
        p * (2 * (h₂ * P * (h₂ * P + 2)) / (1 + h₂ * P) ^ 2) +
          (1 - p) * (2 * (h₁ * P * (h₁ * P + 2)) / (1 + h₁ * P) ^ 2) := by
      have hd1 : (1 + h₁ * P) ^ 2 ≠ 0 := by positivity
      have hd2 : (1 + h₂ * P) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hsimp]
    rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · simp only [zero_mul, zero_add, sub_zero, one_mul]; positivity
    · have ht1 : 0 < p * (2 * (h₂ * P * (h₂ * P + 2)) / (1 + h₂ * P) ^ 2) := by positivity
      have ht2 : 0 ≤ (1 - p) * (2 * (h₁ * P * (h₁ * P + 2)) / (1 + h₁ * P) ^ 2) := by positivity
      linarith
  · have ht1 : 0 < (p * 2 * h₂ ^ 2 * P ^ 2 + 4 * h₂ * P) / (1 + h₂ * P) ^ 2 := by positivity
    have ht2 : 0 ≤ (1 - p) * (2 * h₁ ^ 2 * P ^ 2 / (1 + h₁ * P) ^ 2) := by positivity
    have ht3 : (1 - p) * 0 = 0 := mul_zero _
    linarith

end Papers.arxiv_2202_02110
