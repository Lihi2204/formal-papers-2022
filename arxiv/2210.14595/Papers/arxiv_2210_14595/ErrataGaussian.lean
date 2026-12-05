module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_14595.GapBound

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples for Gaussian-Noise Source Discrepancies

This module constructs concrete, fully verified counterexamples to three Gaussian-noise source
errata in `theory.tex` and `proof_opt.tex` (with the 2D small-$\rho$
performance-gap counterexample split into `Papers.arxiv-2210.14595.ErrataGaussianGap`):

1. `Papers.«arxiv-2210.14595».counterexample_lemma_escape_prob` (`proof_opt.tex` Lemma 4):
   failure of $\mathbb{P}(\|\tilde{x}_j\| \ge a) \le \mathcal{E}(a)$ when $\rho < 1/4$ due to
   dropping $\min\{\rho^{-1/2} - 1, 1\}$ in the prefactor of $\mathcal{E}(a)$.
2. `Papers.«arxiv-2210.14595».counterexample_thm_moment_prob_part2` (`theory.tex` Theorem 3(2)):
   failure of $\mathbb{P}(u_k \neq K_1 x_k) \le t \mathcal{E}(M / \mathcal{K})$ when $\rho < 1/4$.
3. `Papers.«arxiv-2210.14595».counterexample_thm_gap_C2` (`theory.tex` Theorem 4):
   strict failure of the $C_2$ factor $\|\Delta_1\| \|Q_1\|_{P_0}$ to dominate
   $\|\Delta_1\|_{Q_1, \mathrm{op}} \|Q_1\|_{P_0}^{1/2}$.

It also provides shared elementary Gaussian interval probability bounds and diagonal/scalar matrix
norm identities reused by `Papers.arxiv-2210.14595.ErrataGaussianGap` and
`Papers.arxiv-2210.14595.ErrataHeavyTail`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section SharedErrataHelpers

/-- Any system `(A, 1)` with identity input matrix `B = 1` is controllable. -/
theorem isControllable_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsControllable A (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  simpa only [Matrix.one_mulVec] using Matrix.mulVec_mem_reachableSubmodule A 1 x

/-- Positive definiteness of a positive scalar multiple `c • 1` of the identity matrix. -/
theorem posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hsymm : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hdot : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hc hdot

/-- Operator norm of `c • (1 : Matrix (Fin n) (Fin n) ℝ)` when `NeZero n`. -/
theorem l2_opNorm_smul_one {n : ℕ} [NeZero n] (c : ℝ) :
    ‖c • (1 : Matrix (Fin n) (Fin n) ℝ)‖ = |c| := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rw [Finset.sup_const hne, coe_nnNorm, Real.norm_eq_abs]

/-- Weighted norm `posDefMatNorm P (c • 1) = |c| * ‖P⁻¹‖` for positive definite `P`. -/
theorem posDefMatNorm_smul_one_right {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (c : ℝ) :
    posDefMatNorm P (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = |c| * ‖P⁻¹‖ := by
  have hinv_sq : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  rw [posDefMatNorm_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv_sq]
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [norm_smul, Real.norm_eq_abs]

/-- Weighted norm `posDefMatNorm 1 Q = ‖Q‖`. -/
theorem posDefMatNorm_one_left {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    posDefMatNorm (1 : Matrix (Fin n) (Fin n) ℝ) Q = ‖Q‖ := by
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := CFC.sqrt_one
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [posDefMatNorm_def, hsqrt1, hinv1, Matrix.one_mul, Matrix.mul_one]

/-- Induced matrix norm `inducedMatNorm 1 M = ‖M‖`. -/
theorem inducedMatNorm_one_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatNorm (1 : Matrix (Fin n) (Fin n) ℝ) M = ‖M‖ := by
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := CFC.sqrt_one
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [inducedMatNorm_def, hsqrt1, hinv1, Matrix.one_mul, Matrix.mul_one]

/-- Induced matrix norm `inducedMatNorm Q 1 = 1` for positive definite `Q` and `NeZero n`. -/
theorem inducedMatNorm_one_eq_one {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    inducedMatNorm Q (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hunit : IsUnit (CFC.sqrt Q).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  rw [inducedMatNorm_def, Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit]
  simp

/-- Induced matrix norm of `0` vanishes. -/
theorem inducedMatNorm_zero_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatNorm Q (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [inducedMatNorm_def]

/-- Closed-form Stein series `steinSeries (a • 1) (w • 1) = (w / (1 - a ^ 2)) • 1` when
`|a| < 1`. -/
theorem steinSeries_smul_one_smul_one {n : ℕ} (a w : ℝ) (ha : |a| < 1) :
    Matrix.steinSeries (a • (1 : Matrix (Fin n) (Fin n) ℝ)) (w • 1) =
      (w / (1 - a ^ 2)) • 1 := by
  have hstab : (a • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSchurStable :=
    Matrix.isSchurStable_smul_one ha
  have hsol : Matrix.steinLinearMap (a • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((w / (1 - a ^ 2)) • 1) = w • 1 := by
    have hne : 1 - a ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ha]
    rw [Matrix.steinLinearMap_apply]
    ext i j
    by_cases hij : i = j <;> simp [hij, smul_smul]
    field_simp [hne]
  exact (hstab.eq_steinSeries_of_steinLinearMap_eq hsol).symm

/-- Elementary lower bound on `(gaussianReal 0 1).real (Set.Icc a b)` from a uniform pointwise
lower bound on `gaussianPDFReal 0 1` over `[a, b]`. -/
theorem gaussianReal_zero_one_Icc_ge {a b : ℝ} (hab : a ≤ b) {c : ℝ} (_hc : 0 ≤ c)
    (hpdf : ∀ x ∈ Set.Icc a b, c ≤ gaussianPDFReal 0 1 x) :
    (b - a) * c ≤ (gaussianReal 0 1).real (Set.Icc a b) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b)]
  have hint_pos : 0 ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
  rw [ENNReal.toReal_ofReal hint_pos]
  have hint_c : (∫ _ in Set.Icc a b, c) = (b - a) * c := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
  calc (b - a) * c = ∫ _ in Set.Icc a b, c := hint_c.symm
    _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
      setIntegral_mono_on (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne))
        (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpdf

/-- Pointwise lower bound `1 / (3 * 3 ^ k) ≤ gaussianPDFReal 0 1 x` on `[a, b]` when
`b ^ 2 ≤ 2 * k` (using `Real.pi_lt_four` and `Real.exp_one_lt_d9`). -/
theorem gaussianPDFReal_zero_one_ge_of_sq_le {x : ℝ} {k : ℕ} (hx : x ^ 2 ≤ 2 * (k : ℝ)) :
    1 / (3 * (3 : ℝ) ^ k) ≤ gaussianPDFReal 0 1 x := by
  have hpi : 2 * Real.pi < 9 := by linarith [Real.pi_lt_four]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv_gt : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
    (one_div (3 : ℝ) ▸ inv_anti₀ hsqrt_pos hsqrt_lt.le)
  have hexp_ge : -(k : ℝ) ≤ -x ^ 2 / 2 := by linarith
  have hexp_one_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg : (1 : ℝ) / 3 ^ k ≤ Real.exp (-x ^ 2 / 2) := by
    have h1 : Real.exp (-(k : ℝ)) ≤ Real.exp (-x ^ 2 / 2) := Real.exp_le_exp.mpr hexp_ge
    have h2 : Real.exp (-(k : ℝ)) = ((Real.exp 1)⁻¹) ^ k := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg_one]
    have h3 : (1 : ℝ) / 3 ^ k ≤ ((Real.exp 1)⁻¹) ^ k := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by norm_num)
        (inv_anti₀ (Real.exp_pos 1) hexp_one_lt.le) k
    exact h3.trans (h2 ▸ h1)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc 1 / (3 * (3 : ℝ) ^ k) = (1 / 3) * (1 / 3 ^ k) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
      mul_le_mul hinv_gt hexp_neg (by positivity) (by positivity)

/-- Upper bound `(gaussianReal 0 1).real {x : ℝ | |x| < δ} ≤ δ` for `0 < δ`, hence
`1 - δ ≤ (gaussianReal 0 1).real {x : ℝ | δ ≤ |x|}` via `Real.pi_gt_three`. -/
theorem gaussianReal_zero_one_abs_ge_ge {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (gaussianReal 0 1).real {x : ℝ | δ ≤ |x|} := by
  have hpi : 4 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt_gt : 2 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 / 2 := fun x ↦ by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 :=
      (one_div (2 : ℝ) ▸ inv_anti₀ (by norm_num) hsqrt_gt.le)
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (1 / 2) * 1 := mul_le_mul hinv hexp (Real.exp_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hsub : {x : ℝ | |x| < δ} ⊆ Set.Icc (-δ) δ := fun x hx ↦
    ⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩
  have hlt_le : (gaussianReal 0 1).real {x : ℝ | |x| < δ} ≤ δ := by
    calc (gaussianReal 0 1).real {x : ℝ | |x| < δ}
        ≤ (gaussianReal 0 1).real (Set.Icc (-δ) δ) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = ∫ x in Set.Icc (-δ) δ, gaussianPDFReal 0 1 x := by
          rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-δ) δ),
            ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
              fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
      _ ≤ ∫ _ in Set.Icc (-δ) δ, (1 / 2 : ℝ) :=
          setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
            (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun x _ ↦ hpdf_le x
      _ = (δ - -δ) * (1 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      _ = δ := by ring
  have hcompl : {x : ℝ | δ ≤ |x|} = {x : ℝ | |x| < δ}ᶜ := by
    ext x; simp [not_lt]
  have hmeas : MeasurableSet {x : ℝ | |x| < δ} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith

/-- Coordinate marginal of `infinitePi (fun _ ↦ multivariateGaussian 0 1)` is `gaussianReal 0 1`. -/
theorem hasLaw_coord_infinitePi_gaussian {n : ℕ} (k : ℕ) (i : Fin n) :
    HasLaw (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω k i) (gaussianReal 0 1)
      (Measure.infinitePi fun _ ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hk : HasLaw (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω k)
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
      (Measure.infinitePi fun _ ↦ multivariateGaussian 0 1) :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hev := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := (1 : Matrix (Fin n) (Fin n) ℝ))
    Matrix.PosSemidef.one (i := i)
  simpa using hev.hasLaw.fun_comp hk

/-- Standard moment properties (`∫ w = 0`, `covMatrix = W`, `MemLp 4`) for `HasLaw w N(0, W)`. -/
theorem gaussian_noise_moments {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    (∀ k, ∫ ω, w k ω ∂μ = 0) ∧
    (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
    (∀ k, MemLp (w k) 4 μ) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (hw_law k)
  · rw [(hw_law k).map_eq]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 hW.posSemidef
  · exact (hw_law k).memLp (ProbabilityTheory.IsGaussian.memLp_id _ 4 (by simp))

end SharedErrataHelpers

section Group1GaussianEscapeAndMomentProb

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private abbrev g1A : Matrix (Fin 1) (Fin 1) ℝ := 0
private abbrev g1B : Matrix (Fin 1) (Fin 1) ℝ := 1
private abbrev g1K₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
private noncomputable abbrev g1K₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 20000 : ℝ) • 1
private abbrev g1Q : Matrix (Fin 1) (Fin 1) ℝ := 1
private abbrev g1R : Matrix (Fin 1) (Fin 1) ℝ := 1
private abbrev g1W : Matrix (Fin 1) (Fin 1) ℝ := 1
private abbrev g1P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
private abbrev g1P : Matrix (Fin 1) (Fin 1) ℝ := 1
private noncomputable abbrev g1ρ₀ : ℝ := 1 / 2
private noncomputable abbrev g1ρ : ℝ := 1 / 10 ^ 8
private abbrev g1t : ℕ := 1

private lemma group1_system_hyps :
    g1Q.PosDef ∧ g1R.PosDef ∧ g1W.PosDef ∧ g1P₀.PosDef ∧ g1P.PosDef ∧
    0 < g1ρ₀ ∧ g1ρ₀ < 1 ∧ 0 < g1ρ ∧ g1ρ < 1 ∧ 1 ≤ g1t ∧
    (g1A + g1B * g1K₀).IsSchurStable ∧ (g1A + g1B * g1K₁).IsSchurStable ∧
    (g1A + g1B * g1K₀)ᵀ * g1P₀ * (g1A + g1B * g1K₀) - g1P₀ + g1Q + g1K₀ᵀ * g1R * g1K₀ = 0 ∧
    (g1ρ₀ • g1P₀ - (g1A + g1B * g1K₀)ᵀ * g1P₀ * (g1A + g1B * g1K₀)).PosDef ∧
    (g1ρ • g1P - (g1A + g1B * g1K₁)ᵀ * g1P * (g1A + g1B * g1K₁)).PosDef ∧
    (g1ρ • g1P - ((g1A + g1B * g1K₀) ^ g1t)ᵀ * g1P * (g1A + g1B * g1K₀) ^ g1t).PosDef := by
  have hK₀_eq : g1A + g1B * g1K₀ = 0 := by simp
  have hK₁_eq : g1A + g1B * g1K₁ = (1 / 20000 : ℝ) • 1 := by simp
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosDef.one, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hK₀_eq]; exact Matrix.isSchurStable_zero
  · rw [hK₁_eq]; exact Matrix.isSchurStable_smul_one (by norm_num)
  · rw [hK₀_eq]; simp
  · rw [hK₀_eq, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    exact posDef_smul_one (n := 1) (by norm_num)
  · have hmat : g1ρ • g1P - (g1A + g1B * g1K₁)ᵀ * g1P * (g1A + g1B * g1K₁) =
        (1 / 10 ^ 8 - (1 / 20000) ^ 2 : ℝ) • 1 := by
      rw [hK₁_eq]
      simp only [Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.mul_smul, smul_smul, ← sub_smul]
      norm_num
    rw [hmat]
    exact posDef_smul_one (n := 1) (by norm_num)
  · rw [hK₀_eq, zero_pow (by norm_num), Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      sub_zero]
    exact posDef_smul_one (n := 1) (by norm_num)

private lemma steadyStateNoiseCov_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    steadyStateNoiseCov A B K₀ W = Matrix.steinSeries (A + B * K₀)ᵀ W := rfl

private lemma group1_bounds :
    let W_tilde := steadyStateNoiseCov g1A g1B g1K₀ g1W
    let K_norm := ‖g1K₁ - g1K₀‖
    let a₀ := Real.sqrt (8 * (1 : ℝ) * ‖W_tilde‖ * ‖g1P‖ * ‖g1P⁻¹‖) * (1 - g1ρ ^ (1 / 4 : ℝ))⁻¹
    let E : ℝ → ℝ := fun a ↦
      (4 * (1 : ℝ) / (g1ρ ^ (-(1 / 2 : ℝ)) - 1)) *
        Real.exp (-((1 - g1ρ ^ (1 / 4 : ℝ)) ^ 2 /
          (2 * (1 : ℝ) * ‖W_tilde‖ * ‖g1P‖ * ‖g1P⁻¹‖)) * a ^ 2)
    K_norm = 1 / 20000 ∧ W_tilde = 1 ∧ 0 < a₀ ∧ a₀ < 3 ∧ E a₀ < 1 / 100000 := by
  intro W_tilde K_norm a₀ E
  have hK : K_norm = 1 / 20000 := by
    dsimp [K_norm]
    rw [sub_zero, l2_opNorm_smul_one]
    norm_num
  have hW : W_tilde = 1 := by
    dsimp [W_tilde]
    rw [steadyStateNoiseCov_eq]
    have h0 : (g1A + g1B * g1K₀)ᵀ = (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp
    have h1 : g1W = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp
    rw [h0, h1, steinSeries_smul_one_smul_one 0 1 (by norm_num)]
    norm_num
  have hW_norm : ‖W_tilde‖ = 1 := by rw [hW]; simp
  have hP_norm : ‖g1P‖ = 1 := by simp
  have hPinv_norm : ‖g1P⁻¹‖ = 1 := by
    rw [Matrix.inv_eq_right_inv (Matrix.one_mul 1)]; exact hP_norm
  have hρ4 : g1ρ ^ (1 / 4 : ℝ) = 1 / 100 := by
    have hpow : g1ρ = (1 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hρm2 : g1ρ ^ (-(1 / 2 : ℝ)) = 10000 := by
    have hpow : g1ρ = (1 / 10000 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha₀_eq : a₀ = Real.sqrt 8 * (100 / 99) := by
    dsimp [a₀]
    rw [hW_norm, hP_norm, hPinv_norm, hρ4]
    norm_num
  have ha₀_pos : 0 < a₀ := by rw [ha₀_eq]; positivity
  have ha₀_lt3 : a₀ < 3 := by
    rw [ha₀_eq]
    have hsq : (Real.sqrt 8 * (100 / 99)) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hE_eq : E a₀ = (4 / 9999 : ℝ) * Real.exp (-4) := by
    dsimp [E]
    rw [hW_norm, hP_norm, hPinv_norm, hρm2, ha₀_eq, hρ4]
    have heq : -((1 - (1 / 100 : ℝ)) ^ 2 / (2 * 1 * 1 * 1 * 1)) *
        (Real.sqrt 8 * (100 / 99)) ^ 2 = -4 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [heq]
    norm_num
  have hE_lt : E a₀ < 1 / 100000 := by
    rw [hE_eq]
    have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp4 : Real.exp (-4) < (10 / 27 : ℝ) ^ 4 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul,
        ← inv_pow]
      exact pow_lt_pow_left₀ ((inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith))
        (by positivity) (by norm_num)
    calc (4 / 9999 : ℝ) * Real.exp (-4)
        < (4 / 9999 : ℝ) * (10 / 27) ^ 4 := mul_lt_mul_of_pos_left hexp4 (by norm_num)
      _ < 1 / 100000 := by norm_num
  exact ⟨hK, hW, ha₀_pos, ha₀_lt3, hE_lt⟩

private lemma group1_prob_ge :
    let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) :=
      Measure.infinitePi fun _ ↦ multivariateGaussian 0 1
    let w : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ ω k
    1 / 7290 ≤ μ.real {ω | 3 ≤ ‖w 0 ω‖} := by
  intro μ w
  have hw0 : HasLaw (fun ω ↦ w 0 ω 0) (gaussianReal 0 1) μ :=
    hasLaw_coord_infinitePi_gaussian (n := 1) 0 0
  have hIcc : 1 / 7290 ≤ (gaussianReal 0 1).real (Set.Icc 3 (31 / 10)) := by
    have hlow := gaussianReal_zero_one_Icc_ge (a := 3) (b := 31 / 10) (by norm_num)
      (by positivity) fun x hx ↦ gaussianPDFReal_zero_one_ge_of_sq_le (k := 5) (by
        have hx1 : 0 ≤ x := by linarith [hx.1]
        push_cast
        nlinarith [hx.1, hx.2])
    linarith
  have hsub : {ω | w 0 ω 0 ∈ Set.Icc 3 (31 / 10)} ⊆ {ω | 3 ≤ ‖w 0 ω‖} := by
    intro ω hω
    change 3 ≤ ‖w 0 ω‖
    rw [norm_fin1_eq_abs]
    exact hω.1.trans (le_abs_self _)
  have heq_map : (gaussianReal 0 1).real (Set.Icc 3 (31 / 10)) =
      μ.real {ω | w 0 ω 0 ∈ Set.Icc 3 (31 / 10)} := by
    rw [← hw0.map_eq, map_measureReal_apply_of_aemeasurable hw0.aemeasurable measurableSet_Icc]
    rfl
  calc 1 / 7290 ≤ (gaussianReal 0 1).real (Set.Icc 3 (31 / 10)) := hIcc
    _ = μ.real {ω | w 0 ω 0 ∈ Set.Icc 3 (31 / 10)} := heq_map
    _ ≤ μ.real {ω | 3 ≤ ‖w 0 ω‖} := measureReal_mono hsub (measure_ne_top μ _)

/-- **Counterexample to `lemma:escape_prob` (`proof_opt.tex`, lines 94–101)** when $\rho < 1/4$:
on a 1D controllable plant satisfying all standing and local Lyapunov/Gaussian hypotheses with
$\rho = 10^{-8}$, $\mathbb{P}(\|\tilde{x}_1\| \ge a_0) \ge 1/7290 > 10^{-5} > \mathcal{E}(a_0)$. -/
theorem counterexample_lemma_escape_prob :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ ρ M : ℝ) (t : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < ‖K₁ - K₀‖ ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧
      (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
      let W_tilde := steadyStateNoiseCov A B K₀ W
      let K_norm := ‖K₁ - K₀‖
      let a₀ := Real.sqrt (8 * (1 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹
      let E : ℝ → ℝ := fun a ↦
        (4 * (1 : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
          Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
            (2 * (1 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) * a ^ 2)
      a₀ * K_norm ≤ M ∧
      ∃ (a : ℝ) (j : ℕ), a₀ ≤ a ∧
        ¬ (μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ≤ E a) := by
  let Ω := ℕ → EuclideanSpace ℝ (Fin 1)
  let μ : Measure Ω := Measure.infinitePi fun _ ↦ multivariateGaussian 0 1
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ ω k
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 20000 : ℝ) • 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ρ₀ : ℝ := 1 / 2
  let ρ : ℝ := 1 / 10 ^ 8
  let t : ℕ := 1
  let W_tilde := steadyStateNoiseCov A B K₀ W
  let K_norm := ‖K₁ - K₀‖
  let a₀ := Real.sqrt (8 * (1 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹
  let M : ℝ := a₀ * K_norm
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hS₀, hS₁, hlyap₀, hdec₀, hdec₁,
    hdec₀t⟩ := group1_system_hyps
  obtain ⟨hK_eq, _, ha₀_pos, ha₀_lt3, hE_lt⟩ := group1_bounds
  change K_norm = 1 / 20000 at hK_eq
  change 0 < a₀ at ha₀_pos
  change a₀ < 3 at ha₀_lt3
  have hM_pos : 0 < M := by dsimp [M]; rw [hK_eq]; positivity
  have hK_pos : 0 < K_norm := by rw [hK_eq]; norm_num
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun w μ := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨hw_mean, hw_cov, _⟩ := gaussian_noise_moments hW hw_law
  refine ⟨Ω, inferInstance, μ, inferInstance, A, B, K₁, K₀, Q, R, W, P₀, P, ρ₀, ρ, M, t, w,
    hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM_pos, hK_pos, isControllable_one A, hS₀, hS₁,
    hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_law, hw_mean, hw_cov, le_rfl, a₀, 1,
    le_rfl, ?_⟩
  have hx1_eq : ∀ ω, transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 1 = w 0 ω := fun ω ↦ by
    have h0 : ‖Matrix.toEuclideanLin (K₁ - K₀)
        (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 0)‖ < M := by
      simpa using hM_pos
    rw [transformedState_succ, transformedMat_def, transformedNoise_def,
      ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
      transformedState_zero, map_zero, zero_add, renewalIndex_zero]
  have hsub : {ω | 3 ≤ ‖w 0 ω‖} ⊆
      {ω | a₀ ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 1‖} := by
    intro ω hω
    change a₀ ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 1‖
    rw [hx1_eq ω]
    linarith [ha₀_lt3, show (3 : ℝ) ≤ ‖w 0 ω‖ from hω]
  have hp_ge : 1 / 7290 ≤
      μ.real {ω | a₀ ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 1‖} :=
    group1_prob_ge.trans (measureReal_mono hsub (measure_ne_top μ _))
  intro hle
  have hE_lt' : (4 * (1 : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (2 * (1 : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * a₀ ^ 2) <
      1 / 100000 := hE_lt
  linarith

/-- **Counterexample to `thm:moment_prob(2)` (`theory.tex`, line 117)** when $\rho < 1/4$:
for the same 1D Gaussian system at $k = 1$, $\mathbb{P}(u_1 \neq K_1 x_1) \ge 1/7290 > 10^{-5} >
t \mathcal{E}(M / \mathcal{K})$. -/
theorem counterexample_thm_moment_prob_part2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ ρ M : ℝ) (t : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < ‖K₁ - K₀‖ ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧
      (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
      let W_tilde := steadyStateNoiseCov A B K₀ W
      let K_norm := ‖K₁ - K₀‖
      let a₀ := Real.sqrt (8 * (1 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹
      let E : ℝ → ℝ := fun a ↦
        (4 * (1 : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
          Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
            (2 * (1 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) * a ^ 2)
      a₀ * K_norm ≤ M ∧
      ∃ k : ℕ, ¬ (μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
          Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤
        (t : ℝ) * E (M / K_norm)) := by
  let Ω := ℕ → EuclideanSpace ℝ (Fin 1)
  let μ : Measure Ω := Measure.infinitePi fun _ ↦ multivariateGaussian 0 1
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ ω k
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 20000 : ℝ) • 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ρ₀ : ℝ := 1 / 2
  let ρ : ℝ := 1 / 10 ^ 8
  let t : ℕ := 1
  let W_tilde := steadyStateNoiseCov A B K₀ W
  let K_norm := ‖K₁ - K₀‖
  let a₀ := Real.sqrt (8 * (1 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹
  let M : ℝ := a₀ * K_norm
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hS₀, hS₁, hlyap₀, hdec₀, hdec₁,
    hdec₀t⟩ := group1_system_hyps
  obtain ⟨hK_eq, _, ha₀_pos, ha₀_lt3, hE_lt⟩ := group1_bounds
  change K_norm = 1 / 20000 at hK_eq
  change 0 < a₀ at ha₀_pos
  change a₀ < 3 at ha₀_lt3
  have hM_pos : 0 < M := by dsimp [M]; rw [hK_eq]; positivity
  have hK_pos : 0 < K_norm := by rw [hK_eq]; norm_num
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun w μ := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨hw_mean, hw_cov, _⟩ := gaussian_noise_moments hW hw_law
  refine ⟨Ω, inferInstance, μ, inferInstance, A, B, K₁, K₀, Q, R, W, P₀, P, ρ₀, ρ, M, t, w,
    hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM_pos, hK_pos, isControllable_one A, hS₀, hS₁,
    hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_law, hw_mean, hw_cov, le_rfl, 1, ?_⟩
  have hx1_eq : ∀ ω, switchedState A B K₁ K₀ M t (fun s ↦ w s ω) 1 = w 0 ω := fun ω ↦ by
    have h0 : ‖Matrix.toEuclideanLin (K₁ - K₀) 0‖ < M := by simpa using hM_pos
    rw [switchedState_succ, switchedInput_def, switchedState_zero, switchedCounter_zero,
      switchStep_of_zero_lt K₁ K₀ M t h0]
    simp
  have hξ1_eq : ∀ ω, switchedCounter A B K₁ K₀ M t (fun s ↦ w s ω) 1 = 0 := fun ω ↦ by
    have h0 : ‖Matrix.toEuclideanLin (K₁ - K₀) 0‖ < M := by simpa using hM_pos
    rw [switchedCounter_succ, switchedState_zero, switchedCounter_zero,
      switchStep_of_zero_lt K₁ K₀ M t h0]
  have hsub : {ω | 3 ≤ ‖w 0 ω‖} ⊆
      {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) 1 ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) 1)} := by
    intro ω hω
    have hw3 : (3 : ℝ) ≤ ‖w 0 ω‖ := hω
    have htrig : M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) 1)‖ := by
      rw [hx1_eq ω]
      have hlin : Matrix.toEuclideanLin (K₁ - K₀) (w 0 ω) = (1 / 20000 : ℝ) • w 0 ω := by
        ext i; simp [K₁, K₀]
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      dsimp [M]
      rw [hK_eq]
      linarith [ha₀_lt3]
    change switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) 1 ≠
      Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) 1)
    rw [switchedInput_def, hξ1_eq ω, switchStep_of_zero_ge K₁ K₀ M t htrig]
    intro heq
    dsimp only at heq
    have hdiff : Matrix.toEuclideanLin (K₁ - K₀)
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) 1) = 0 := by
      rw [map_sub, LinearMap.sub_apply, heq, sub_self]
    rw [hdiff, norm_zero] at htrig
    linarith [hM_pos]
  have hp_ge : 1 / 7290 ≤ μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) 1 ≠
      Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) 1)} :=
    group1_prob_ge.trans (measureReal_mono hsub (measure_ne_top μ _))
  have hm_eq : M / K_norm = a₀ := by
    dsimp [M]; rw [mul_div_cancel_right₀ _ hK_pos.ne']
  rw [hm_eq]
  simp only [t, Nat.cast_one, one_mul]
  intro hle
  have hE_lt' : (4 * (1 : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (2 * (1 : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * a₀ ^ 2) <
      1 / 100000 := hE_lt
  linarith

end Group1GaussianEscapeAndMomentProb

section Group2GapC2AndSmallRho

/-- **Counterexample to the $C_2$ constant in `thm:gap` (`theory.tex`, line 139)**:
for $Q_1 = 1$, $P_0 = 100 \cdot 1$, $\Delta_1 = 1$ in $1 \times 1$ matrices,
$\|\Delta_1\| \|Q_1\|_{P_0} = 1/100 < 1/10 =
  \|\Delta_1\|_{Q_1, \mathrm{op}} \|Q_1\|_{P_0}^{1/2}$. -/
theorem counterexample_thm_gap_C2 :
    ∃ (Q₁ P₀ Δ₁ : Matrix (Fin 1) (Fin 1) ℝ),
      Q₁.PosDef ∧ P₀.PosDef ∧
      ‖Δ₁‖ * posDefMatNorm P₀ Q₁ <
        inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) := by
  refine ⟨1, (100 : ℝ) • 1, 1, Matrix.PosDef.one, posDef_smul_one (by norm_num), ?_⟩
  have hP₀ : ((100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    posDef_smul_one (by norm_num)
  have hP₀_inv : ((100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 100 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j; simp
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by simp
  have h2 : posDefMatNorm ((100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 1 / 100 := by
    have heq := posDefMatNorm_smul_one_right hP₀ 1
    simp only [one_smul, abs_one, one_mul, hP₀_inv] at heq
    rw [heq, l2_opNorm_smul_one]
    norm_num
  have h3 : inducedMatNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 :=
    inducedMatNorm_one_eq_one Matrix.PosDef.one
  rw [h1, h2, h3]
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

end Group2GapC2AndSmallRho

end Papers.arxiv_2210_14595
