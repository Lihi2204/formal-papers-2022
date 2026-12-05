module

public import Papers.arxiv_2211_12685.EntropyLearning

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, Yusen He, Yaohua Wang, "Mutual Information Learned Regressor: an
   Information-theoretic Viewpoint of Training Regression Systems", arXiv:2211.12685 (v1),
   https://arxiv.org/abs/2211.12685. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Formalization Notes and Gaussian Witnesses for Section 2

Concrete Gaussian counterexamples and non-degenerate witnesses accompanying Section 2 of
Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao, Yusen He, and Yaohua Wang,
*Mutual Information Learned Regressor: an Information-theoretic Viewpoint of Training Regression
Systems* (`arXiv:2211.12685v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12685.not_diffEntropy_le_literal_swapped_crossDiffEntropy`:
  counterexample on `(ℝ, volume)` showing that the literal swapped definitions
  `q^g_Y = \hat{p}_Y R_Y` and `p^g_Y = q_Y / R_Y` in Theorem 2.2 / Theorem A.2
  (`00AISTAT_main.tex` L214, L626) violate `h(Y) ≤ H(p^g_Y, q^g_Y)`.
- `Papers.arxiv_2211_12685.not_condDiffEntropy_le_literal_unhatted_condCrossDiffEntropy`:
  counterexample on `(ℝ × ℝ, volume.prod volume)` showing that the literal unhatted definitions
  `p^g_X = R_X p_X` and `p^g_{Y|X} = R_{Y|X} p_{Y|X}` in Theorem 2.1 / Theorem A.1
  (`00AISTAT_main.tex` L193-194, L571-572) violate `h(Y|X) ≤ H(p^g_{Y|X}, q^g_{Y|X})`.
- `Papers.arxiv_2211_12685.condDiffEntropy_eq_empirical_of_ne_pX`:
  Gaussian witness demonstrating that equality `h(Y|X) = H(p^g_{Y|X}, q^g_{Y|X})` holds without
  requiring `p_X = \hat{p}_X` (`00AISTAT_main.tex` L606, L610).
- `Papers.arxiv_2211_12685.not_condDiffEntropy_eq_empirical_of_marginal_eq`:
  counterexample on `(Bool × ℝ, Measure.count.prod volume)` showing that the literal marginal
  equality `p_Y = \hat{p}_Y = q_Y` in Theorem 2.1 / Theorem A.1
  (`00AISTAT_main.tex` L197, L575) does not imply `h(Y|X) = H(p^g_{Y|X}, q^g_{Y|X})`.
- `Papers.arxiv_2211_12685.witness_marginal_and_cond_entropy_learning`:
  non-degenerate Gaussian witnesses simultaneously inhabiting all hypotheses of
  `diffEntropy_le_empirical_crossDiffEntropy` and
  `condDiffEntropy_le_empirical_condCrossDiffEntropy`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_12685

/-! ### 1. Gaussian Cross-Entropy and Integrability Helpers -/

section GaussianHelpers

private lemma neg_log_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    -Real.log (gaussianPDFReal 0 v x) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) + x ^ 2 / (2 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero]
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

private lemma integrable_sq_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 v x) volume := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := hmem.integrable_sq
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
    integrable_withDensity_iff
      (ProbabilityTheory.measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hsq
  refine hsq.congr (ae_of_all _ fun x ↦ ?_)
  simp only [ProbabilityTheory.toReal_gaussianPDF]

private lemma integral_sq_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, x ^ 2 * gaussianPDFReal 0 v x = (v : ℝ) := by
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 v] = (v : ℝ) :=
    ProbabilityTheory.variance_fun_id_gaussianReal
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 v) = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  have hveq : Var[fun x : ℝ ↦ x; gaussianReal 0 v] =
      ∫ x : ℝ, (x - ∫ y, y ∂(gaussianReal 0 v)) ^ 2 ∂(gaussianReal 0 v) :=
    ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable
  rw [hmean] at hveq
  simp only [sub_zero] at hveq
  have hsmul : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) =
      ∫ x : ℝ, gaussianPDFReal 0 v x * x ^ 2 := by
    simpa [smul_eq_mul] using
      (ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := 0) (f :=
        fun x : ℝ ↦ x ^ 2) hv)
  have hcomm : ∫ x : ℝ, x ^ 2 * gaussianPDFReal 0 v x =
      ∫ x : ℝ, gaussianPDFReal 0 v x * x ^ 2 := by
    congr 1; ext x; ring
  linarith

private lemma gaussianPDFReal_mul_log_inv_eq {v₁ v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v₁ x * Real.log (1 / gaussianPDFReal 0 v₂ x) =
      ((1 / 2 : ℝ) * Real.log (2 * Real.pi * v₂)) * gaussianPDFReal 0 v₁ x +
        (1 / (2 * (v₂ : ℝ))) * (x ^ 2 * gaussianPDFReal 0 v₁ x) := by
  rw [one_div, Real.log_inv, neg_log_gaussianPDFReal hv₂ x]
  ring

private lemma integrable_gaussianPDFReal_mul_log_inv {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v₁ x * Real.log (1 / gaussianPDFReal 0 v₂ x))
      volume := by
  have h1 : Integrable (fun x : ℝ ↦ ((1 / 2 : ℝ) * Real.log (2 * Real.pi * v₂)) *
      gaussianPDFReal 0 v₁ x) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 v₁).const_mul _
  have h2 : Integrable (fun x : ℝ ↦ (1 / (2 * (v₂ : ℝ))) *
      (x ^ 2 * gaussianPDFReal 0 v₁ x)) volume :=
    (integrable_sq_mul_gaussianPDFReal hv₁).const_mul _
  exact (h1.add h2).congr (ae_of_all _ fun x ↦ (gaussianPDFReal_mul_log_inv_eq hv₂ x).symm)

private lemma integrable_gaussianPDFReal_mul_log {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x * Real.log (gaussianPDFReal 0 v x)) volume := by
  refine (integrable_gaussianPDFReal_mul_log_inv hv hv).neg.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.neg_apply, one_div, Real.log_inv]
  ring

private lemma integrable_gaussianPDFReal_mul_log_div {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v₁ x *
      Real.log (gaussianPDFReal 0 v₁ x / gaussianPDFReal 0 v₂ x)) volume := by
  refine ((integrable_gaussianPDFReal_mul_log_inv hv₁ hv₂).sub
    (integrable_gaussianPDFReal_mul_log_inv hv₁ hv₁)).congr (ae_of_all _ fun x ↦ ?_)
  have hp1 := ProbabilityTheory.gaussianPDFReal_pos 0 v₁ x hv₁
  have hp2 := ProbabilityTheory.gaussianPDFReal_pos 0 v₂ x hv₂
  simp only [Pi.sub_apply, one_div, Real.log_inv, Real.log_div hp1.ne' hp2.ne']
  ring

private lemma crossDiffEntropyDensity_gaussianPDFReal {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    crossDiffEntropyDensity volume (gaussianPDFReal 0 v₁) (gaussianPDFReal 0 v₂) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * v₂) + (v₁ : ℝ) / (2 * (v₂ : ℝ)) := by
  rw [crossDiffEntropyDensity_def]
  simp_rw [gaussianPDFReal_mul_log_inv_eq hv₂]
  rw [integral_add ((ProbabilityTheory.integrable_gaussianPDFReal 0 v₁).const_mul _)
      ((integrable_sq_mul_gaussianPDFReal hv₁).const_mul _),
    integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv₁,
    integral_sq_mul_gaussianPDFReal hv₁]
  ring

private lemma diffEntropyDensity_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    diffEntropyDensity volume (gaussianPDFReal 0 v) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) + 1 / 2 := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have heq : diffEntropyDensity volume (gaussianPDFReal 0 v) =
      crossDiffEntropyDensity volume (gaussianPDFReal 0 v) (gaussianPDFReal 0 v) := by
    rw [diffEntropyDensity_def, crossDiffEntropyDensity_def, ← integral_neg]
    congr 1; ext x; rw [one_div, Real.log_inv]; ring
  rw [heq, crossDiffEntropyDensity_gaussianPDFReal hv hv]
  field_simp [hv_pos.ne']

private lemma not_ae_eq_gaussianPDFReal {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hne : v₁ ≠ v₂) :
    ¬ (gaussianPDFReal 0 v₁ =ᵐ[volume] gaussianPDFReal 0 v₂) := by
  intro hae
  have hcont : ∀ v : ℝ≥0, Continuous (gaussianPDFReal 0 v) := fun v ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  have heq : gaussianPDFReal 0 v₁ = gaussianPDFReal 0 v₂ :=
    Measure.eq_of_ae_eq hae (hcont v₁) (hcont v₂)
  have h0 := congrFun heq 0
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def] at h0
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one, inv_inj] at h0
  have h1 : (0 : ℝ) ≤ 2 * Real.pi * v₁ := by positivity
  have h2 : (0 : ℝ) ≤ 2 * Real.pi * v₂ := by positivity
  have hsq : 2 * Real.pi * v₁ = 2 * Real.pi * v₂ := by
    have := congrArg (fun t ↦ t ^ 2) h0
    rwa [Real.sq_sqrt h1, Real.sq_sqrt h2] at this
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hval : (v₁ : ℝ) = (v₂ : ℝ) := mul_left_cancel₀ hpi hsq
  exact hne (Subtype.ext hval)

end GaussianHelpers

/-! ### 2. Counterexamples for Literal Reweighted Statements -/

section Counterexamples

/-- Counterexample for literal swapped Theorem 2.2 Part 2 (`00AISTAT_main.tex` L214, L626):
taking `p_Y = \hat{p}_Y = N(0, 1)` and `q_Y = N(0, 1/2)` gives `R_Y = 1`, `q^g_Y = p_Y`,
`p^g_Y = q_Y`, and `H(p^g_Y, q^g_Y) = h(Y) - 1/4 < h(Y)`. -/
theorem not_diffEntropy_le_literal_swapped_crossDiffEntropy :
    ∃ p pHat q : ℝ → ℝ,
      (∀ y, 0 < p y) ∧ (∀ y, 0 < pHat y) ∧ (∀ y, 0 < q y) ∧
      Integrable p volume ∧ Integrable pHat volume ∧ Integrable q volume ∧
      Integrable (fun y ↦ q y / (p y / pHat y)) volume ∧
      Integrable (fun y ↦ pHat y * (p y / pHat y)) volume ∧
      Integrable (fun y ↦ p y * Real.log (p y)) volume ∧
      Integrable (fun y ↦ (q y / (p y / pHat y)) *
        Real.log (1 / (pHat y * (p y / pHat y)))) volume ∧
      (∫ y, p y = 1) ∧ (∫ y, pHat y = 1) ∧ (∫ y, q y = 1) ∧
      crossDiffEntropyDensity volume
        (fun y ↦ q y / (p y / pHat y)) (fun y ↦ pHat y * (p y / pHat y)) <
        diffEntropyDensity volume p := by
  let v1 : ℝ≥0 := 1
  let vq : ℝ≥0 := (2 : ℝ≥0)⁻¹
  have hv1 : v1 ≠ 0 := one_ne_zero
  have hvq : vq ≠ 0 := inv_ne_zero two_ne_zero
  have hpg : (fun y ↦ gaussianPDFReal 0 vq y /
      (gaussianPDFReal 0 v1 y / gaussianPDFReal 0 v1 y)) = gaussianPDFReal 0 vq := by
    ext y
    rw [div_self (ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1).ne', div_one]
  have hqg : (fun y ↦ gaussianPDFReal 0 v1 y *
      (gaussianPDFReal 0 v1 y / gaussianPDFReal 0 v1 y)) = gaussianPDFReal 0 v1 := by
    ext y
    rw [div_self (ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1).ne', mul_one]
  have hpg_int : Integrable (fun y ↦ gaussianPDFReal 0 vq y /
      (gaussianPDFReal 0 v1 y / gaussianPDFReal 0 v1 y)) volume := by
    rw [hpg]
    exact ProbabilityTheory.integrable_gaussianPDFReal 0 vq
  have hqg_int : Integrable (fun y ↦ gaussianPDFReal 0 v1 y *
      (gaussianPDFReal 0 v1 y / gaussianPDFReal 0 v1 y)) volume := by
    rw [hqg]
    exact ProbabilityTheory.integrable_gaussianPDFReal 0 v1
  have hce_int : Integrable (fun y ↦
      (gaussianPDFReal 0 vq y / (gaussianPDFReal 0 v1 y / gaussianPDFReal 0 v1 y)) *
        Real.log (1 / (gaussianPDFReal 0 v1 y *
          (gaussianPDFReal 0 v1 y / gaussianPDFReal 0 v1 y)))) volume := by
    refine (integrable_gaussianPDFReal_mul_log_inv hvq hv1).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [div_self (ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1).ne', div_one, mul_one]
  refine ⟨gaussianPDFReal 0 v1, gaussianPDFReal 0 v1, gaussianPDFReal 0 vq,
    fun y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1,
    fun y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1,
    fun y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 vq y hvq,
    ProbabilityTheory.integrable_gaussianPDFReal 0 v1,
    ProbabilityTheory.integrable_gaussianPDFReal 0 v1,
    ProbabilityTheory.integrable_gaussianPDFReal 0 vq,
    hpg_int, hqg_int, integrable_gaussianPDFReal_mul_log hv1, hce_int,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hvq, ?_⟩
  rw [hpg, hqg, crossDiffEntropyDensity_gaussianPDFReal hvq hv1,
    diffEntropyDensity_gaussianPDFReal hv1]
  have hv1_val : (v1 : ℝ) = 1 := rfl
  have hvq_val : (vq : ℝ) = 1 / 2 := by simp [vq]
  rw [hv1_val, hvq_val]
  linarith

/-- Counterexample for literal unhatted Theorem 2.1 Part 2 (`00AISTAT_main.tex` L193-194,
L571-572): taking `p_X = N(0, 1)`, `\hat{p}_X = N(0, 2)`, and
`p_{Y|X} = \hat{p}_{Y|X} = q_{Y|X} = N(0, (4πe)⁻¹)` yields `∫ p^g_X = 2 / √3 > 1` and
`h(Y|X) = -(1/2) log 2 < 0`, whence `H(p^g_{Y|X}, q^g_{Y|X}) = (2 / √3) h(Y|X) < h(Y|X)`. -/
theorem not_condDiffEntropy_le_literal_unhatted_condCrossDiffEntropy :
    ∃ (pX pHatX : ℝ → ℝ) (pXY : ℝ × ℝ → ℝ)
      (pYGivenX pHatYGivenX qYGivenX : ℝ → ℝ → ℝ),
      (∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2) ∧
      (∀ x, 0 < pX x) ∧ (∀ x, 0 < pHatX x) ∧
      (∀ x y, 0 < pYGivenX x y) ∧ (∀ x y, 0 < pHatYGivenX x y) ∧
      (∀ x y, 0 < qYGivenX x y) ∧
      Integrable pX volume ∧ Integrable pHatX volume ∧
      Integrable pXY (volume.prod volume) ∧
      (∀ x, Integrable (pYGivenX x) volume) ∧
      (∀ x, Integrable (pHatYGivenX x) volume) ∧
      (∀ x, Integrable (qYGivenX x) volume) ∧
      Integrable (fun z ↦ ((pX z.1 / pHatX z.1) * pX z.1) *
        ((pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2) * pYGivenX z.1 z.2))
        (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (volume.prod volume) ∧
      Integrable (fun z ↦
        ((pX z.1 / pHatX z.1) * pX z.1) *
          ((pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2) * pYGivenX z.1 z.2) *
          Real.log (1 / (qYGivenX z.1 z.2 / (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))))
        (volume.prod volume) ∧
      (∫ x, pX x = 1) ∧ (∫ x, pHatX x = 1) ∧
      (∀ x, ∫ y, pYGivenX x y = 1) ∧ (∀ x, ∫ y, pHatYGivenX x y = 1) ∧
      (∀ x, ∫ y, qYGivenX x y = 1) ∧
      condCrossDiffEntropyDensity volume volume
        (fun z ↦ ((pX z.1 / pHatX z.1) * pX z.1) *
          ((pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2) * pYGivenX z.1 z.2))
        (fun x y ↦ qYGivenX x y / (pYGivenX x y / pHatYGivenX x y)) <
        condDiffEntropyDensity volume volume pXY pYGivenX := by
  let v1 : ℝ≥0 := 1
  let v2 : ℝ≥0 := 2
  let vY : ℝ≥0 := ⟨(4 * Real.pi * Real.exp 1)⁻¹, by positivity⟩
  have hv1 : v1 ≠ 0 := one_ne_zero
  have hv2 : v2 ≠ 0 := two_ne_zero
  have hvY : vY ≠ 0 := by
    intro h
    have hval : (4 * Real.pi * Real.exp 1)⁻¹ = 0 := congrArg NNReal.toReal h
    exact (inv_ne_zero (by positivity)) hval
  let pX : ℝ → ℝ := gaussianPDFReal 0 v1
  let pHatX : ℝ → ℝ := gaussianPDFReal 0 v2
  let pY : ℝ → ℝ := gaussianPDFReal 0 vY
  have hratio : ∀ x : ℝ, (pX x / pHatX x) * pX x =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(3 / 4 : ℝ) * x ^ 2) := by
    intro x
    simp only [pX, pHatX, ProbabilityTheory.gaussianPDFReal_def, sub_zero, v1, v2,
      NNReal.coe_one, NNReal.coe_ofNat]
    have hsqrt4 : Real.sqrt (2 * Real.pi * 2) = 2 * Real.sqrt Real.pi := by
      rw [show (2 * Real.pi * 2 : ℝ) = 2 ^ 2 * Real.pi by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsq2 : Real.sqrt (2 * Real.pi * 1) ^ 2 = 2 * Real.pi := by
      rw [mul_one]; exact Real.sq_sqrt (by positivity)
    have hsqrt_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp : Real.exp (-x ^ 2 / (2 * 1)) / Real.exp (-x ^ 2 / (2 * 2)) *
        Real.exp (-x ^ 2 / (2 * 1)) = Real.exp (-(3 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1; ring
    calc ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1)) /
          ((Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-x ^ 2 / (2 * 2)))) *
          ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1)))
        = ((Real.sqrt (2 * Real.pi * 2)) / (Real.sqrt (2 * Real.pi * 1)) ^ 2) *
            (Real.exp (-x ^ 2 / (2 * 1)) / Real.exp (-x ^ 2 / (2 * 2)) *
              Real.exp (-x ^ 2 / (2 * 1))) := by
            simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      _ = ((2 * Real.sqrt Real.pi) / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * x ^ 2) := by
            rw [hsqrt4, hsq2, hexp]
      _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(3 / 4 : ℝ) * x ^ 2) := by
            have hfrac : (2 * Real.sqrt Real.pi) / (2 * Real.pi) = (Real.sqrt Real.pi)⁻¹ := by
              rw [div_eq_iff (by positivity)]
              symm
              rw [inv_mul_eq_iff_eq_mul₀ hpi_ne]
              nlinarith [hsqrt_pi]
            rw [hfrac]
  have hpX_int : Integrable pX volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v1
  have hpHatX_int : Integrable pHatX volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v2
  have hpY_int : Integrable pY volume := ProbabilityTheory.integrable_gaussianPDFReal 0 vY
  have hpXY_int : Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pY z.2) (volume.prod volume) :=
    hpX_int.mul_prod hpY_int
  have hratio_int : Integrable (fun x : ℝ ↦ (pX x / pHatX x) * pX x) volume := by
    have hgauss : Integrable (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(3 / 4 : ℝ) * x ^ 2))
        volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 4)).const_mul _
    exact hgauss.congr (ae_of_all _ fun x ↦ (hratio x).symm)
  have hlit_prod_int : Integrable (fun z : ℝ × ℝ ↦
      ((pX z.1 / pHatX z.1) * pX z.1) * ((pY z.2 / pY z.2) * pY z.2)) (volume.prod volume) := by
    refine (hratio_int.mul_prod hpY_int).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [div_self (ProbabilityTheory.gaussianPDFReal_pos 0 vY z.2 hvY).ne', one_mul]
  have hh_int : Integrable (fun z : ℝ × ℝ ↦ (pX z.1 * pY z.2) * Real.log (1 / pY z.2))
      (volume.prod volume) := by
    simpa [mul_assoc] using hpX_int.mul_prod (integrable_gaussianPDFReal_mul_log_inv hvY hvY)
  have hlit_log_int : Integrable (fun z : ℝ × ℝ ↦
      ((pX z.1 / pHatX z.1) * pX z.1) * ((pY z.2 / pY z.2) * pY z.2) *
        Real.log (1 / (pY z.2 / (pY z.2 / pY z.2)))) (volume.prod volume) := by
    refine (hratio_int.mul_prod (integrable_gaussianPDFReal_mul_log_inv hvY hvY)).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [div_self (ProbabilityTheory.gaussianPDFReal_pos 0 vY z.2 hvY).ne', one_mul, div_one]
    change pX z.1 / pHatX z.1 * pX z.1 * (pY z.2 * Real.log (1 / pY z.2)) =
      pX z.1 / pHatX z.1 * pX z.1 * pY z.2 * Real.log (1 / pY z.2)
    ring
  refine ⟨pX, pHatX, fun z ↦ pX z.1 * pY z.2, fun _ ↦ pY, fun _ ↦ pY, fun _ ↦ pY,
    fun _ ↦ rfl,
    fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 x hv1,
    fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v2 x hv2,
    fun _ y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 vY y hvY,
    fun _ y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 vY y hvY,
    fun _ y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 vY y hvY,
    hpX_int, hpHatX_int, hpXY_int,
    fun _ ↦ hpY_int, fun _ ↦ hpY_int, fun _ ↦ hpY_int,
    hlit_prod_int, hh_int, hlit_log_int,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2,
    fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hvY,
    fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hvY,
    fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hvY, ?_⟩
  have hint_ratio : ∫ x : ℝ, (pX x / pHatX x) * pX x = 2 / Real.sqrt 3 := by
    simp_rw [hratio]
    rw [integral_const_mul, integral_gaussian (3 / 4 : ℝ)]
    have hsqrt_div : Real.sqrt (Real.pi / (3 / 4 : ℝ)) =
        2 * Real.sqrt Real.pi / Real.sqrt 3 := by
      rw [show Real.pi / (3 / 4 : ℝ) = (2 ^ 2 * Real.pi) / 3 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt_div]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi_ne]
  have hgt1 : (1 : ℝ) < 2 / Real.sqrt 3 := by
    rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
    calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hhY_neg : diffEntropyDensity volume pY < 0 := by
    rw [diffEntropyDensity_gaussianPDFReal hvY]
    have hprod_eq : 2 * Real.pi * (vY : ℝ) = (2 * Real.exp 1)⁻¹ := by
      change 2 * Real.pi * (4 * Real.pi * Real.exp 1)⁻¹ = (2 * Real.exp 1)⁻¹
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hpi, hexp]
      ring
    rw [hprod_eq, Real.log_inv, Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hcond_eq : condDiffEntropyDensity volume volume (fun z ↦ pX z.1 * pY z.2) (fun _ ↦ pY) =
      diffEntropyDensity volume pY := by
    rw [condDiffEntropyDensity_def]
    have hprod : ∫ z : ℝ × ℝ, pX z.1 * pY z.2 * Real.log (1 / pY z.2) ∂(volume.prod volume) =
        (∫ x : ℝ, pX x) * ∫ y : ℝ, pY y * Real.log (1 / pY y) := by
      simpa [mul_assoc] using integral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ)) pX (fun y ↦ pY y * Real.log (1 / pY y))
    rw [hprod, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1, one_mul,
      diffEntropyDensity_def, ← integral_neg]
    congr 1; ext y; rw [one_div, Real.log_inv]; ring
  have hlit_eq : condCrossDiffEntropyDensity volume volume
        (fun z ↦ ((pX z.1 / pHatX z.1) * pX z.1) * ((pY z.2 / pY z.2) * pY z.2))
        (fun _ y ↦ pY y / (pY y / pY y)) =
      (2 / Real.sqrt 3) * diffEntropyDensity volume pY := by
    rw [condCrossDiffEntropyDensity_def]
    have hsimp : (fun z : ℝ × ℝ ↦
        ((pX z.1 / pHatX z.1) * pX z.1) * ((pY z.2 / pY z.2) * pY z.2) *
          Real.log (1 / (pY z.2 / (pY z.2 / pY z.2)))) =
        fun z ↦ ((pX z.1 / pHatX z.1) * pX z.1) * (pY z.2 * Real.log (1 / pY z.2)) := by
      ext z
      have hpY : pY z.2 ≠ 0 := (ProbabilityTheory.gaussianPDFReal_pos 0 vY z.2 hvY).ne'
      rw [div_self hpY, one_mul, div_one, mul_assoc]
    rw [hsimp, integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun x ↦ (pX x / pHatX x) * pX x) (fun y ↦ pY y * Real.log (1 / pY y)),
      hint_ratio]
    have hhy : ∫ y : ℝ, pY y * Real.log (1 / pY y) = diffEntropyDensity volume pY := by
      rw [diffEntropyDensity_def, ← integral_neg]
      congr 1; ext y; rw [one_div, Real.log_inv]; ring
    rw [hhy]
  rw [hcond_eq, hlit_eq]
  nlinarith

/-- Disproof of the extra `p_X = \hat{p}_X` necessity claimed in the appendix proof of
`\label{Thm:CndtDiffEtrpLnViaCrsDiffEtrpMin}` (`00AISTAT_main.tex` L606, L610): taking
`p_X = N(0, 1)`, `\hat{p}_X = N(0, 2)`, and `p_{Y|X} = \hat{p}_{Y|X} = q_{Y|X} = N(0, 1)`
satisfies every hypothesis of `condDiffEntropy_eq_empirical_condCrossDiffEntropy_iff` and achieves
exact equality even though `¬ (p_X =ᵐ[volume] \hat{p}_X)`. -/
theorem condDiffEntropy_eq_empirical_of_ne_pX :
    ∃ (pX pHatX : ℝ → ℝ) (pXY : ℝ × ℝ → ℝ)
      (pYGivenX pHatYGivenX qYGivenX : ℝ → ℝ → ℝ),
      (∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2) ∧
      (∀ x, 0 < pX x) ∧ (∀ x, 0 < pHatX x) ∧
      (∀ x y, 0 < pYGivenX x y) ∧ (∀ x y, 0 < pHatYGivenX x y) ∧
      (∀ x y, 0 < qYGivenX x y) ∧
      Integrable pX volume ∧ Integrable pHatX volume ∧
      Integrable pXY (volume.prod volume) ∧
      Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pHatYGivenX z.1 z.2) (volume.prod volume) ∧
      Integrable (fun z : ℝ × ℝ ↦ pX z.1 * qYGivenX z.1 z.2) (volume.prod volume) ∧
      (∀ x, Integrable (pYGivenX x) volume) ∧
      (∀ x, Integrable (pHatYGivenX x) volume) ∧
      (∀ x, Integrable (qYGivenX x) volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / qYGivenX z.1 z.2)) (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
        (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
        (volume.prod volume) ∧
      Integrable (fun z ↦
        ((pX z.1 / pHatX z.1) * pHatX z.1) *
          ((pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2) * pHatYGivenX z.1 z.2) *
          Real.log (1 / (qYGivenX z.1 z.2 / (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))))
        (volume.prod volume) ∧
      (∫ x, pX x = 1) ∧ (∫ x, pHatX x = 1) ∧
      (∀ x, ∫ y, pYGivenX x y = 1) ∧ (∀ x, ∫ y, pHatYGivenX x y = 1) ∧
      (∀ x, ∫ y, qYGivenX x y = 1) ∧
      ¬ (pX =ᵐ[volume] pHatX) ∧
      condDiffEntropyDensity volume volume pXY pYGivenX =
        empiricalReweightedCondCrossDiffEntropy volume volume
          pX pHatX pYGivenX pHatYGivenX qYGivenX := by
  let v1 : ℝ≥0 := 1
  let v2 : ℝ≥0 := 2
  have hv1 : v1 ≠ 0 := one_ne_zero
  have hv2 : v2 ≠ 0 := two_ne_zero
  have h12 : v1 ≠ v2 := by norm_num [v1, v2]
  let pX : ℝ → ℝ := gaussianPDFReal 0 v1
  let pHatX : ℝ → ℝ := gaussianPDFReal 0 v2
  let pY : ℝ → ℝ := gaussianPDFReal 0 v1
  have hpX_int : Integrable pX volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v1
  have hpHatX_int : Integrable pHatX volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v2
  have hpY_int : Integrable pY volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v1
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pY z.2) (volume.prod volume) :=
    hpX_int.mul_prod hpY_int
  have hlog_int : Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pY z.2 * Real.log (1 / pY z.2))
      (volume.prod volume) := by
    simpa [mul_assoc] using hpX_int.mul_prod (integrable_gaussianPDFReal_mul_log_inv hv1 hv1)
  have hkl_int : Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pY z.2 * Real.log (pY z.2 / pY z.2))
      (volume.prod volume) := by
    have hzero : (fun z : ℝ × ℝ ↦ pX z.1 * pY z.2 * Real.log (pY z.2 / pY z.2)) = fun _ ↦ 0 := by
      ext z
      rw [div_self (ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1).ne', Real.log_one, mul_zero]
    rw [hzero]
    exact integrable_zero (ℝ × ℝ) ℝ (volume.prod volume)
  have hemp_int : Integrable (fun z : ℝ × ℝ ↦
      ((pX z.1 / pHatX z.1) * pHatX z.1) * ((pY z.2 / pY z.2) * pY z.2) *
        Real.log (1 / (pY z.2 / (pY z.2 / pY z.2)))) (volume.prod volume) := by
    refine hlog_int.congr (ae_of_all _ fun z ↦ ?_)
    have hhx : pHatX z.1 ≠ 0 := (ProbabilityTheory.gaussianPDFReal_pos 0 v2 z.1 hv2).ne'
    have hhy : pY z.2 ≠ 0 := (ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1).ne'
    dsimp only
    rw [div_mul_cancel₀ _ hhx, div_self hhy, one_mul, div_one]
  refine ⟨pX, pHatX, fun z ↦ pX z.1 * pY z.2, fun _ ↦ pY, fun _ ↦ pY, fun _ ↦ pY,
    fun _ ↦ rfl,
    fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 x hv1,
    fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v2 x hv2,
    fun _ y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1,
    fun _ y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1,
    fun _ y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1,
    hpX_int, hpHatX_int, hprod_int, hprod_int, hprod_int,
    fun _ ↦ hpY_int, fun _ ↦ hpY_int, fun _ ↦ hpY_int,
    hlog_int, hlog_int, hkl_int, hkl_int, hemp_int,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2,
    fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    not_ae_eq_gaussianPDFReal hv1 hv2 h12, ?_⟩
  exact (condDiffEntropy_eq_empirical_condCrossDiffEntropy_iff
    (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 x hv1)
    (ae_of_all _ fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v2 x hv2)
    (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1)
    (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1)
    (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1)
    hprod_int hprod_int hprod_int
    (fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1)
    (fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1)
    (fun _ ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1)
    hlog_int hlog_int hkl_int hkl_int).mpr
    ⟨ae_of_all _ fun _ ↦ rfl, ae_of_all _ fun _ ↦ rfl⟩

/-- Counterexample to the literal marginal equality condition `p_Y = \hat{p}_Y = q_Y` printed in
Theorem 2.1 (`00AISTAT_main.tex` L197, L575): taking `α := Bool` (`Measure.count`), `β := ℝ`
(`volume`), `p_X = \hat{p}_X = 1/2`, `p_{Y|X}(·|true) = \hat{p}_{Y|X}(·|true) = N(0, 1)`,
`p_{Y|X}(·|false) = \hat{p}_{Y|X}(·|false) = N(0, 2)`, and swapping `q_{Y|X}(·|true) = N(0, 2)`,
`q_{Y|X}(·|false) = N(0, 1)` yields identical marginals
`p_Y = \hat{p}_Y = q_Y = (N(0,1) + N(0,2))/2` and `p_X = \hat{p}_X` with all densities strictly
positive, normalized, and integrable, yet `h(Y | X) < H(p^g_{Y|X}, q^g_{Y|X})`. -/
theorem not_condDiffEntropy_eq_empirical_of_marginal_eq :
    ∃ (pX pHatX : Bool → ℝ) (pXY : Bool × ℝ → ℝ)
      (pYGivenX pHatYGivenX qYGivenX : Bool → ℝ → ℝ) (pY pHatY qY : ℝ → ℝ),
      (∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2) ∧
      (∀ x, 0 < pX x) ∧ (∀ x, 0 < pHatX x) ∧
      (∀ x y, 0 < pYGivenX x y) ∧ (∀ x y, 0 < pHatYGivenX x y) ∧
      (∀ x y, 0 < qYGivenX x y) ∧
      Integrable pX Measure.count ∧ Integrable pHatX Measure.count ∧
      Integrable pXY (Measure.count.prod volume) ∧
      Integrable (fun z : Bool × ℝ ↦ pX z.1 * pHatYGivenX z.1 z.2) (Measure.count.prod volume) ∧
      Integrable (fun z : Bool × ℝ ↦ pX z.1 * qYGivenX z.1 z.2) (Measure.count.prod volume) ∧
      (∀ x, Integrable (pYGivenX x) volume) ∧
      (∀ x, Integrable (pHatYGivenX x) volume) ∧
      (∀ x, Integrable (qYGivenX x) volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2))
        (Measure.count.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / qYGivenX z.1 z.2))
        (Measure.count.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
        (Measure.count.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
        (Measure.count.prod volume) ∧
      Integrable (fun z ↦
        ((pX z.1 / pHatX z.1) * pHatX z.1) *
          ((pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2) * pHatYGivenX z.1 z.2) *
          Real.log (1 / (qYGivenX z.1 z.2 / (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))))
        (Measure.count.prod volume) ∧
      (∫ x, pX x ∂Measure.count = 1) ∧ (∫ x, pHatX x ∂Measure.count = 1) ∧
      (∀ x, ∫ y, pYGivenX x y = 1) ∧ (∀ x, ∫ y, pHatYGivenX x y = 1) ∧
      (∀ x, ∫ y, qYGivenX x y = 1) ∧
      pX = pHatX ∧
      (∀ y, pY y = ∫ x, pX x * pYGivenX x y ∂Measure.count) ∧
      (∀ y, pHatY y = ∫ x, pHatX x * pHatYGivenX x y ∂Measure.count) ∧
      (∀ y, qY y = ∫ x, pX x * qYGivenX x y ∂Measure.count) ∧
      Integrable pY volume ∧ (∫ y, pY y = 1) ∧
      pY = pHatY ∧ pY = qY ∧
      condDiffEntropyDensity Measure.count volume pXY pYGivenX <
        empiricalReweightedCondCrossDiffEntropy Measure.count volume
          pX pHatX pYGivenX pHatYGivenX qYGivenX := by
  let v1 : ℝ≥0 := 1
  let v2 : ℝ≥0 := 2
  have hv1 : v1 ≠ 0 := one_ne_zero
  have hv2 : v2 ≠ 0 := two_ne_zero
  have h12 : v1 ≠ v2 := by norm_num [v1, v2]
  let pX : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let pYX : Bool → ℝ → ℝ := fun b ↦ if b then gaussianPDFReal 0 v1 else gaussianPDFReal 0 v2
  let qYX : Bool → ℝ → ℝ := fun b ↦ if b then gaussianPDFReal 0 v2 else gaussianPDFReal 0 v1
  let pXY : Bool × ℝ → ℝ := fun z ↦ pX z.1 * pYX z.1 z.2
  let pY : ℝ → ℝ := fun y ↦ ∫ x, pX x * pYX x y ∂Measure.count
  let qY : ℝ → ℝ := fun y ↦ ∫ x, pX x * qYX x y ∂Measure.count
  have hpX_int : Integrable pX Measure.count := Integrable.of_finite
  have hpX_one : ∫ x, pX x ∂Measure.count = 1 := by
    rw [MeasureTheory.integral_count, Fintype.sum_bool]
    norm_num [pX]
  have hpYX_int : ∀ x, Integrable (pYX x) volume := fun x ↦ by
    cases x
    · exact ProbabilityTheory.integrable_gaussianPDFReal 0 v2
    · exact ProbabilityTheory.integrable_gaussianPDFReal 0 v1
  have hqYX_int : ∀ x, Integrable (qYX x) volume := fun x ↦ by
    cases x
    · exact ProbabilityTheory.integrable_gaussianPDFReal 0 v1
    · exact ProbabilityTheory.integrable_gaussianPDFReal 0 v2
  have hpYX_one : ∀ x, ∫ y, pYX x y = 1 := fun x ↦ by
    cases x
    · exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2
    · exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1
  have hqYX_one : ∀ x, ∫ y, qYX x y = 1 := fun x ↦ by
    cases x
    · exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1
    · exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2
  have hpY_eq : ∀ y, pY y =
      (1 / 2 : ℝ) * gaussianPDFReal 0 v1 y + (1 / 2 : ℝ) * gaussianPDFReal 0 v2 y := fun y ↦ by
    dsimp only [pY]
    rw [MeasureTheory.integral_count, Fintype.sum_bool]
    simp [pX, pYX]
  have hqY_eq : ∀ y, qY y =
      (1 / 2 : ℝ) * gaussianPDFReal 0 v1 y + (1 / 2 : ℝ) * gaussianPDFReal 0 v2 y := fun y ↦ by
    dsimp only [qY]
    rw [MeasureTheory.integral_count, Fintype.sum_bool]
    simp [pX, qYX]
    ring
  have hpY_int : Integrable pY volume := by
    have heq : pY = fun y ↦
        (1 / 2 : ℝ) * gaussianPDFReal 0 v1 y + (1 / 2 : ℝ) * gaussianPDFReal 0 v2 y :=
      funext hpY_eq
    rw [heq]
    exact ((ProbabilityTheory.integrable_gaussianPDFReal 0 v1).const_mul _).add
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 v2).const_mul _)
  have hpY_one : ∫ y, pY y = 1 := by
    simp_rw [hpY_eq]
    rw [integral_add ((ProbabilityTheory.integrable_gaussianPDFReal 0 v1).const_mul _)
        ((ProbabilityTheory.integrable_gaussianPDFReal 0 v2).const_mul _),
      integral_const_mul, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2]
    norm_num
  have hprod_int : ∀ (g : Bool → ℝ → ℝ),
      Integrable (g true) volume → Integrable (g false) volume →
        Integrable (fun z : Bool × ℝ ↦ g z.1 z.2) (Measure.count.prod volume) := by
    intro g ht hf
    let indT : Bool → ℝ := fun b ↦ if b then 1 else 0
    let indF : Bool → ℝ := fun b ↦ if b then 0 else 1
    have hsum : Integrable (fun z : Bool × ℝ ↦ indT z.1 * g true z.2 + indF z.1 * g false z.2)
        (Measure.count.prod volume) :=
      ((Integrable.of_finite : Integrable indT Measure.count).mul_prod ht).add
        ((Integrable.of_finite : Integrable indF Measure.count).mul_prod hf)
    refine hsum.congr (ae_of_all _ fun z ↦ ?_)
    rcases z with ⟨_ | _, y⟩ <;> simp [indT, indF]
  have hpXY_int : Integrable pXY (Measure.count.prod volume) :=
    hprod_int (fun x y ↦ pX x * pYX x y)
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 v1).const_mul _)
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 v2).const_mul _)
  have hqXY_int : Integrable (fun z : Bool × ℝ ↦ pX z.1 * qYX z.1 z.2)
      (Measure.count.prod volume) :=
    hprod_int (fun x y ↦ pX x * qYX x y)
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 v2).const_mul _)
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 v1).const_mul _)
  have hh_int : Integrable (fun z : Bool × ℝ ↦ pXY z * Real.log (1 / pYX z.1 z.2))
      (Measure.count.prod volume) := by
    refine hprod_int (fun x y ↦ pX x * pYX x y * Real.log (1 / pYX x y)) ?_ ?_
    · simpa [pX, pYX, mul_assoc] using
        (integrable_gaussianPDFReal_mul_log_inv hv1 hv1).const_mul (1 / 2 : ℝ)
    · simpa [pX, pYX, mul_assoc] using
        (integrable_gaussianPDFReal_mul_log_inv hv2 hv2).const_mul (1 / 2 : ℝ)
  have hce_int : Integrable (fun z : Bool × ℝ ↦ pXY z * Real.log (1 / qYX z.1 z.2))
      (Measure.count.prod volume) := by
    refine hprod_int (fun x y ↦ pX x * pYX x y * Real.log (1 / qYX x y)) ?_ ?_
    · simpa [pX, pYX, qYX, mul_assoc] using
        (integrable_gaussianPDFReal_mul_log_inv hv1 hv2).const_mul (1 / 2 : ℝ)
    · simpa [pX, pYX, qYX, mul_assoc] using
        (integrable_gaussianPDFReal_mul_log_inv hv2 hv1).const_mul (1 / 2 : ℝ)
  have hkl_q_int : Integrable (fun z : Bool × ℝ ↦ pXY z * Real.log (pYX z.1 z.2 / qYX z.1 z.2))
      (Measure.count.prod volume) := by
    refine hprod_int (fun x y ↦ pX x * pYX x y * Real.log (pYX x y / qYX x y)) ?_ ?_
    · simpa [pX, pYX, qYX, mul_assoc] using
        (integrable_gaussianPDFReal_mul_log_div hv1 hv2).const_mul (1 / 2 : ℝ)
    · simpa [pX, pYX, qYX, mul_assoc] using
        (integrable_gaussianPDFReal_mul_log_div hv2 hv1).const_mul (1 / 2 : ℝ)
  have hkl_hat_int : Integrable
      (fun z : Bool × ℝ ↦ pXY z * Real.log (pYX z.1 z.2 / pYX z.1 z.2))
      (Measure.count.prod volume) := by
    have hzero : (fun z : Bool × ℝ ↦ pXY z * Real.log (pYX z.1 z.2 / pYX z.1 z.2)) =
        fun _ ↦ 0 := by
      ext z
      have hpz : pYX z.1 z.2 ≠ 0 := by
        cases z.1
        · exact (ProbabilityTheory.gaussianPDFReal_pos 0 v2 z.2 hv2).ne'
        · exact (ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1).ne'
      rw [div_self hpz, Real.log_one, mul_zero]
    rw [hzero]
    exact integrable_zero (Bool × ℝ) ℝ (Measure.count.prod volume)
  have hpX_pos : ∀ x, 0 < pX x := fun _ ↦ by norm_num [pX]
  have hpYX_pos : ∀ x y, 0 < pYX x y := fun x y ↦ by
    cases x
    · exact ProbabilityTheory.gaussianPDFReal_pos 0 v2 y hv2
    · exact ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1
  have hqYX_pos : ∀ x y, 0 < qYX x y := fun x y ↦ by
    cases x
    · exact ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1
    · exact ProbabilityTheory.gaussianPDFReal_pos 0 v2 y hv2
  have hemp_int : Integrable (fun z : Bool × ℝ ↦
      ((pX z.1 / pX z.1) * pX z.1) * ((pYX z.1 z.2 / pYX z.1 z.2) * pYX z.1 z.2) *
        Real.log (1 / (qYX z.1 z.2 / (pYX z.1 z.2 / pYX z.1 z.2))))
      (Measure.count.prod volume) := by
    refine hce_int.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [div_self (hpX_pos z.1).ne', div_self (hpYX_pos z.1 z.2).ne', one_mul, one_mul, div_one]
  refine ⟨pX, pX, pXY, pYX, pYX, qYX, pY, pY, qY,
    fun _ ↦ rfl, hpX_pos, hpX_pos, hpYX_pos, hpYX_pos, hqYX_pos,
    hpX_int, hpX_int, hpXY_int, hpXY_int, hqXY_int, hpYX_int, hpYX_int, hqYX_int,
    hh_int, hce_int, hkl_q_int, hkl_hat_int, hemp_int,
    hpX_one, hpX_one, hpYX_one, hpYX_one, hqYX_one, rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hpY_int, hpY_one, rfl,
    funext fun y ↦ (hpY_eq y).trans (hqY_eq y).symm, ?_⟩
  have hle : condDiffEntropyDensity Measure.count volume pXY pYX ≤
      empiricalReweightedCondCrossDiffEntropy Measure.count volume pX pX pYX pYX qYX :=
    condDiffEntropy_le_empirical_condCrossDiffEntropy
      (ae_of_all _ fun _ ↦ rfl)
      (ae_of_all _ fun x ↦ (hpX_pos x).le)
      (ae_of_all _ fun x ↦ hpX_pos x)
      (ae_of_all _ fun z ↦ hpYX_pos z.1 z.2)
      (ae_of_all _ fun z ↦ hpYX_pos z.1 z.2)
      (ae_of_all _ fun z ↦ hqYX_pos z.1 z.2)
      hpXY_int hpXY_int hqXY_int
      hpYX_one hpYX_one hqYX_one
      hh_int hce_int hkl_q_int hkl_hat_int
  have hne : condDiffEntropyDensity Measure.count volume pXY pYX ≠
      empiricalReweightedCondCrossDiffEntropy Measure.count volume pX pX pYX pYX qYX := by
    intro heq
    have hiff := (condDiffEntropy_eq_empirical_condCrossDiffEntropy_iff (pXY := pXY)
      (ae_of_all _ fun _ ↦ rfl)
      (ae_of_all _ fun x ↦ hpX_pos x)
      (ae_of_all _ fun x ↦ hpX_pos x)
      (ae_of_all _ fun z ↦ hpYX_pos z.1 z.2)
      (ae_of_all _ fun z ↦ hpYX_pos z.1 z.2)
      (ae_of_all _ fun z ↦ hqYX_pos z.1 z.2)
      hpXY_int hpXY_int hqXY_int
      hpYX_one hpYX_one hqYX_one
      hh_int hce_int hkl_q_int hkl_hat_int).mp heq
    have hae_true : gaussianPDFReal 0 v1 =ᵐ[volume] gaussianPDFReal 0 v2 :=
      ((Measure.ae_count_iff).mp (Measure.ae_ae_of_ae_prod hiff.2) true).mono fun _ h ↦ by
        simpa [pYX, qYX] using h
    exact not_ae_eq_gaussianPDFReal hv1 hv2 h12 hae_true
  exact lt_of_le_of_ne hle hne

end Counterexamples

/-! ### 3. Non-Degenerate Gaussian Witnesses -/

section Witnesses

/-- Non-degenerate Gaussian witnesses simultaneously inhabiting all hypotheses of
`diffEntropy_le_empirical_crossDiffEntropy` on `(ℝ, volume)` and
`condDiffEntropy_le_empirical_condCrossDiffEntropy` on `(ℝ × ℝ, volume.prod volume)` with
pairwise distinct positive normalized densities. -/
theorem witness_marginal_and_cond_entropy_learning :
    (∃ p pHat q : ℝ → ℝ,
      (∀ᵐ y ∂volume, 0 < p y) ∧ (∀ᵐ y ∂volume, 0 < pHat y) ∧ (∀ᵐ y ∂volume, 0 < q y) ∧
      Integrable p volume ∧ Integrable pHat volume ∧ Integrable q volume ∧
      (∫ y, p y = 1) ∧ (∫ y, pHat y = 1) ∧ (∫ y, q y = 1) ∧
      Integrable (fun y ↦ p y * Real.log (p y)) volume ∧
      Integrable (fun y ↦ p y * Real.log (1 / q y)) volume ∧
      Integrable (fun y ↦ p y * Real.log (p y / q y)) volume ∧
      Integrable (fun y ↦ p y * Real.log (p y / pHat y)) volume ∧
      ¬ (p =ᵐ[volume] pHat) ∧ ¬ (p =ᵐ[volume] q) ∧
      diffEntropyDensity volume p ≤ empiricalReweightedCrossDiffEntropy volume p pHat q) ∧
    (∃ (pX pHatX : ℝ → ℝ) (pXY : ℝ × ℝ → ℝ)
      (pYGivenX pHatYGivenX qYGivenX : ℝ → ℝ → ℝ),
      (∀ᵐ z ∂(volume.prod volume), pXY z = pX z.1 * pYGivenX z.1 z.2) ∧
      (∀ᵐ x ∂volume, 0 ≤ pX x) ∧ (∀ᵐ x ∂volume, 0 < pX x) ∧
      (∀ᵐ x ∂volume, 0 < pHatX x) ∧
      (∀ᵐ z ∂(volume.prod volume), 0 < pYGivenX z.1 z.2) ∧
      (∀ᵐ z ∂(volume.prod volume), 0 < pHatYGivenX z.1 z.2) ∧
      (∀ᵐ z ∂(volume.prod volume), 0 < qYGivenX z.1 z.2) ∧
      Integrable pX volume ∧ Integrable pHatX volume ∧
      (∫ x, pX x = 1) ∧ (∫ x, pHatX x = 1) ∧
      Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pYGivenX z.1 z.2) (volume.prod volume) ∧
      Integrable (fun z : ℝ × ℝ ↦ pX z.1 * pHatYGivenX z.1 z.2) (volume.prod volume) ∧
      Integrable (fun z : ℝ × ℝ ↦ pX z.1 * qYGivenX z.1 z.2) (volume.prod volume) ∧
      (∀ x, ∫ y, pYGivenX x y = 1) ∧
      (∀ x, ∫ y, pHatYGivenX x y = 1) ∧
      (∀ x, ∫ y, qYGivenX x y = 1) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / qYGivenX z.1 z.2)) (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
        (volume.prod volume) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
        (volume.prod volume) ∧
      ¬ (pX =ᵐ[volume] pHatX) ∧
      ¬ (∀ᵐ z ∂(volume.prod volume), pYGivenX z.1 z.2 = pHatYGivenX z.1 z.2) ∧
      ¬ (∀ᵐ z ∂(volume.prod volume), pYGivenX z.1 z.2 = qYGivenX z.1 z.2) ∧
      condDiffEntropyDensity volume volume pXY pYGivenX ≤
        empiricalReweightedCondCrossDiffEntropy volume volume
          pX pHatX pYGivenX pHatYGivenX qYGivenX) := by
  let v1 : ℝ≥0 := 1
  let v2 : ℝ≥0 := 2
  let v3 : ℝ≥0 := 3
  have hv1 : v1 ≠ 0 := one_ne_zero
  have hv2 : v2 ≠ 0 := two_ne_zero
  have hv3 : v3 ≠ 0 := by norm_num [v3]
  have h12 : v1 ≠ v2 := by norm_num [v1, v2]
  have h13 : v1 ≠ v3 := by norm_num [v1, v3]
  let p1 : ℝ → ℝ := gaussianPDFReal 0 v1
  let p2 : ℝ → ℝ := gaussianPDFReal 0 v2
  let p3 : ℝ → ℝ := gaussianPDFReal 0 v3
  have hp1_pos : ∀ᵐ y ∂volume, 0 < p1 y :=
    ae_of_all _ fun y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 y hv1
  have hp2_pos : ∀ᵐ y ∂volume, 0 < p2 y :=
    ae_of_all _ fun y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v2 y hv2
  have hp3_pos : ∀ᵐ y ∂volume, 0 < p3 y :=
    ae_of_all _ fun y ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v3 y hv3
  have hp1_int : Integrable p1 volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v1
  have hp2_int : Integrable p2 volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v2
  have hp3_int : Integrable p3 volume := ProbabilityTheory.integrable_gaussianPDFReal 0 v3
  have hp1_one : ∫ y, p1 y = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1
  have hp2_one : ∫ y, p2 y = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2
  have hp3_one : ∫ y, p3 y = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv3
  have hh1_int : Integrable (fun y ↦ p1 y * Real.log (p1 y)) volume :=
    integrable_gaussianPDFReal_mul_log hv1
  have hce13_int : Integrable (fun y ↦ p1 y * Real.log (1 / p3 y)) volume :=
    integrable_gaussianPDFReal_mul_log_inv hv1 hv3
  have hkl13_int : Integrable (fun y ↦ p1 y * Real.log (p1 y / p3 y)) volume :=
    integrable_gaussianPDFReal_mul_log_div hv1 hv3
  have hkl12_int : Integrable (fun y ↦ p1 y * Real.log (p1 y / p2 y)) volume :=
    integrable_gaussianPDFReal_mul_log_div hv1 hv2
  have hcond_hh_int :
      Integrable (fun z : ℝ × ℝ ↦ (p1 z.1 * p1 z.2) * Real.log (1 / p1 z.2))
        (volume.prod volume) := by
    simpa [mul_assoc] using hp1_int.mul_prod (integrable_gaussianPDFReal_mul_log_inv hv1 hv1)
  have hcond_ce_int :
      Integrable (fun z : ℝ × ℝ ↦ (p1 z.1 * p1 z.2) * Real.log (1 / p3 z.2))
        (volume.prod volume) := by
    simpa [mul_assoc] using hp1_int.mul_prod hce13_int
  have hcond_klq_int :
      Integrable (fun z : ℝ × ℝ ↦ (p1 z.1 * p1 z.2) * Real.log (p1 z.2 / p3 z.2))
        (volume.prod volume) := by
    simpa [mul_assoc] using hp1_int.mul_prod hkl13_int
  have hcond_klhat_int :
      Integrable (fun z : ℝ × ℝ ↦ (p1 z.1 * p1 z.2) * Real.log (p1 z.2 / p2 z.2))
        (volume.prod volume) := by
    simpa [mul_assoc] using hp1_int.mul_prod hkl12_int
  have hnot_prod_12 :
      ¬ (∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p1 z.2 = p2 z.2) := by
    intro h
    obtain ⟨_, hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
    exact not_ae_eq_gaussianPDFReal hv1 hv2 h12 hx
  have hnot_prod_13 :
      ¬ (∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p1 z.2 = p3 z.2) := by
    intro h
    obtain ⟨_, hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
    exact not_ae_eq_gaussianPDFReal hv1 hv3 h13 hx
  refine ⟨⟨p1, p2, p3, hp1_pos, hp2_pos, hp3_pos, hp1_int, hp2_int, hp3_int,
      hp1_one, hp2_one, hp3_one, hh1_int, hce13_int, hkl13_int, hkl12_int,
      not_ae_eq_gaussianPDFReal hv1 hv2 h12,
      not_ae_eq_gaussianPDFReal hv1 hv3 h13, ?_⟩,
    ⟨p1, p2, fun z ↦ p1 z.1 * p1 z.2, fun _ ↦ p1, fun _ ↦ p2, fun _ ↦ p3,
      ae_of_all _ fun _ ↦ rfl,
      hp1_pos.mono fun _ h ↦ h.le, hp1_pos, hp2_pos,
      ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1,
      ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v2 z.2 hv2,
      ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v3 z.2 hv3,
      hp1_int, hp2_int, hp1_one, hp2_one,
      hp1_int.mul_prod hp1_int, hp1_int.mul_prod hp2_int, hp1_int.mul_prod hp3_int,
      fun _ ↦ hp1_one, fun _ ↦ hp2_one, fun _ ↦ hp3_one,
      hcond_hh_int, hcond_ce_int, hcond_klq_int, hcond_klhat_int,
      not_ae_eq_gaussianPDFReal hv1 hv2 h12, hnot_prod_12, hnot_prod_13, ?_⟩⟩
  · exact diffEntropy_le_empirical_crossDiffEntropy
      hp1_pos hp2_pos hp3_pos hp1_int hp2_int hp3_int
      hp1_one hp2_one hp3_one hh1_int hce13_int hkl13_int hkl12_int
  · exact condDiffEntropy_le_empirical_condCrossDiffEntropy
      (ae_of_all _ fun _ ↦ rfl)
      (hp1_pos.mono fun _ h ↦ h.le) hp2_pos
      (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v1 z.2 hv1)
      (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v2 z.2 hv2)
      (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_pos 0 v3 z.2 hv3)
      (hp1_int.mul_prod hp1_int) (hp1_int.mul_prod hp2_int) (hp1_int.mul_prod hp3_int)
      (fun _ ↦ hp1_one) (fun _ ↦ hp2_one) (fun _ ↦ hp3_one)
      hcond_hh_int hcond_ce_int hcond_klq_int hcond_klhat_int

end Witnesses

end Papers.arxiv_2211_12685
