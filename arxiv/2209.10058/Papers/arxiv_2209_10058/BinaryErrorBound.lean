module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems", arXiv:2209.10058 (v1), https://arxiv.org/abs/2209.10058.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_10058.ErrorBounds
public import Papers.arxiv_2209_10058.GaussianModel

/-!
# Classification Error Probability Lower Bound for the Binary Gaussian Model (Corollary 1)

This module formalizes Corollary 1 (`\label{Corola:ErrorProbabilityBound}`) from Section 5
(lines 523–533) and Appendix G (lines 1129–1142) of Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
Liu, and Wei Shao, *"Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
Training Deep Learning Classification Systems"* (`arXiv:2209.10058v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2209.10058».binaryGaussianErrorLowerBound_le_markovChain_error`: Corollary 1
  literal formula
  $$\max\left(0, \frac{2 + H(Y) - 4 q(1 - q)\mu^\top \Sigma^{-1} \mu - a}{4}\right) \le
  P_{\mathrm{error}}$$
  with $a = \sqrt{(H(Y) - I(X; Y) - 2)^2 + 4}$ for any Markov classifier kernel
  `κ : Kernel (EuclideanSpace ℝ (Fin n)) Bool`.
- `Papers.«arxiv-2209.10058».miErrorLowerBound_four_mul_le_binaryGaussian_markovChain_error`:
  Corollary 1 with $I(X; Y)$ replaced by its Theorem 5 upper bound
  $4 q(1 - q) \mu^\top \Sigma^{-1} \mu$ inside both the numerator and the radical $a$.
- `Papers.«arxiv-2209.10058».miErrorLowerBound_two_mul_min_le_binaryGaussian_markovChain_error`:
  sharper Corollary 1 bound using $2 \min(q, 1 - q) \mu^\top \Sigma^{-1} \mu$.
- `Papers.«arxiv-2209.10058».binaryGaussianErrorLowerBound_le_deterministic_error`,
  `Papers.«arxiv-2209.10058».miErrorLowerBound_four_mul_le_binaryGaussian_deterministic_error`:
  specializations to deterministic measurable classifiers `M : EuclideanSpace ℝ (Fin n) → Bool`.
- `Papers.«arxiv-2209.10058».antitone_miErrorLowerBound_four_mul`: monotonicity of the Corollary 1
  error probability lower bound with respect to the quadratic SNR $\mu^\top \Sigma^{-1} \mu$
  (Section 5, lines 532–533).
- `Papers.«arxiv-2209.10058».exists_binaryGaussian_errorProb_strictly_positive_lower_bound`:
  unconditional non-degenerate witness on `EuclideanSpace ℝ (Fin n) × Bool` (`0 < n`) with
  strictly positive error probability lower bound.

## Source correspondence

In `main_AAAI2023_V2.tex`:
- Section 5 (`\label{Corola:ErrorProbabilityBound}`, lines 523–533) and Appendix G
  (lines 1129–1142): all declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

section BinaryGaussianErrorBounds

variable {n : ℕ}

/-- **Corollary 1 (`\label{Corola:ErrorProbabilityBound}`, lines 526 and 1132, literal printed
formula)**: for the binary Gaussian classification data model `binaryGaussianJointMeasure q μ S`
(`q ∈ [0, 1]`, `S.PosDef`) and any Markov classifier kernel
`κ : Kernel (EuclideanSpace ℝ (Fin n)) Bool`, letting $H(Y) = \mathrm{binEntropy}\,q$,
$I(X; Y) = \mathrm{binaryGaussianMutualInfo}\,q\,\mu\,S$, and
$a = \sqrt{(H(Y) - I(X; Y) - 2)^2 + 4}$, the classification error probability satisfies
$$\max\left(0, \frac{2 + H(Y) - 4 q(1 - q) \mu^\top S^{-1} \mu - a}{4}\right) \le
P(Y \neq \hat{Y}).$$ -/
private lemma miErrorLowerBound_binaryGaussian_le_markovChain_error {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) Bool) [IsMarkovKernel κ] :
    miErrorLowerBound (Real.binEntropy q) (binaryGaussianMutualInfo q μ S) ≤
      (markovChainLaw (binaryGaussianJointMeasure q μ S) κ).real
        {p : Bool × Bool | p.1 ≠ p.2} := by
  have hprob := isProbabilityMeasure_binaryGaussianJointMeasure hq0 hq1 μ hS
  have hfin := mutualInfo_binaryGaussianJointMeasure_ne_top hq0 hq1 μ hS
  have hthm4 := miErrorLowerBound_le_markovChain_error_of_card_two Fintype.card_bool
    (binaryGaussianJointMeasure q μ S) hfin κ
  rwa [shannonEntropyReal_binaryGaussianJointMeasure_fst hq0 hq1 μ hS,
    toReal_mutualInfo_binaryGaussianJointMeasure hq0 hq1 μ hS] at hthm4

theorem binaryGaussianErrorLowerBound_le_markovChain_error {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) Bool) [IsMarkovKernel κ] :
    let HY := Real.binEntropy q
    let IXY := binaryGaussianMutualInfo q μ S
    let a := Real.sqrt ((HY - IXY - 2) ^ 2 + 4)
    max 0 ((2 + HY - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - a) / 4) ≤
      (markovChainLaw (binaryGaussianJointMeasure q μ S) κ).real
        {p : Bool × Bool | p.1 ≠ p.2} := by
  intro HY IXY a
  have hthm4 := miErrorLowerBound_binaryGaussian_le_markovChain_error hq0 hq1 μ hS κ
  rw [miErrorLowerBound_def] at hthm4
  have hmi_ub := binaryGaussianMutualInfo_le_four_mul hq0 hq1 μ hS
  have hnum : (2 + HY - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - a) / 4 ≤
      (2 + HY - IXY - a) / 4 := by
    dsimp only [HY, IXY, a]; linarith
  exact (max_le_max_left 0 hnum).trans hthm4

/-- **Corollary 1 with $I(X; Y)$ substituted by its Theorem 5 upper bound inside $a$**:
$$\mathrm{miErrorLowerBound}(\mathrm{binEntropy}\,q,\, 4 q(1 - q) \mu^\top S^{-1} \mu) \le
P(Y \neq \hat{Y}).$$ -/
theorem miErrorLowerBound_four_mul_le_binaryGaussian_markovChain_error {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) Bool) [IsMarkovKernel κ] :
    miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) ≤
      (markovChainLaw (binaryGaussianJointMeasure q μ S) κ).real
        {p : Bool × Bool | p.1 ≠ p.2} :=
  (antitone_miErrorLowerBound_right (Real.binEntropy q)
    (binaryGaussianMutualInfo_le_four_mul hq0 hq1 μ hS)).trans
    (miErrorLowerBound_binaryGaussian_le_markovChain_error hq0 hq1 μ hS κ)

/-- **Sharper Corollary 1 bound via Theorem 5's $2 \min(q, 1 - q) \mu^\top S^{-1} \mu$ upper
bound**:
$$\mathrm{miErrorLowerBound}(\mathrm{binEntropy}\,q,\, 2 \min(q, 1 - q) \mu^\top S^{-1} \mu) \le
P(Y \neq \hat{Y}).$$ -/
theorem miErrorLowerBound_two_mul_min_le_binaryGaussian_markovChain_error {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) Bool) [IsMarkovKernel κ] :
    miErrorLowerBound (Real.binEntropy q) (2 * min q (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) ≤
      (markovChainLaw (binaryGaussianJointMeasure q μ S) κ).real
        {p : Bool × Bool | p.1 ≠ p.2} :=
  (antitone_miErrorLowerBound_right (Real.binEntropy q)
    (binaryGaussianMutualInfo_le_two_mul_min hq0 hq1 μ hS)).trans
    (miErrorLowerBound_binaryGaussian_le_markovChain_error hq0 hq1 μ hS κ)

/-- **Corollary 1 (literal formula) for deterministic measurable classifiers**
`M : EuclideanSpace ℝ (Fin n) → Bool`. -/
theorem binaryGaussianErrorLowerBound_le_deterministic_error {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {M : EuclideanSpace ℝ (Fin n) → Bool} (hM : Measurable M) :
    let HY := Real.binEntropy q
    let IXY := binaryGaussianMutualInfo q μ S
    let a := Real.sqrt ((HY - IXY - 2) ^ 2 + 4)
    max 0 ((2 + HY - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - a) / 4) ≤
      (binaryGaussianJointMeasure q μ S).real {z : Bool × EuclideanSpace ℝ (Fin n) | z.1 ≠
        M z.2} := by
  have h := binaryGaussianErrorLowerBound_le_markovChain_error hq0 hq1 μ hS
    (Kernel.deterministic M hM)
  dsimp only at h ⊢
  rwa [markovChainLaw_deterministic_error_real (binaryGaussianJointMeasure q μ S) hM
    MeasurableSet.of_discrete] at h

/-- **Corollary 1 (`miErrorLowerBound` form) for deterministic measurable classifiers**
`M : EuclideanSpace ℝ (Fin n) → Bool`. -/
theorem miErrorLowerBound_four_mul_le_binaryGaussian_deterministic_error {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {M : EuclideanSpace ℝ (Fin n) → Bool} (hM : Measurable M) :
    miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) ≤
      (binaryGaussianJointMeasure q μ S).real {z : Bool × EuclideanSpace ℝ (Fin n) | z.1 ≠
        M z.2} := by
  have h := miErrorLowerBound_four_mul_le_binaryGaussian_markovChain_error hq0 hq1 μ hS
    (Kernel.deterministic M hM)
  rwa [markovChainLaw_deterministic_error_real (binaryGaussianJointMeasure q μ S) hM
    MeasurableSet.of_discrete] at h

/-- **Monotonicity of the Corollary 1 lower bound in the SNR quadratic form**
(Section 5, lines 532–533): for `q ∈ [0, 1]`, larger $\gamma = \mu^\top \Sigma^{-1} \mu$
(larger class separation $|\mu|$ or smaller variance $\sigma^2$) decreases the error probability
lower bound. -/
theorem antitone_miErrorLowerBound_four_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * γ₂) ≤
      miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * γ₁) := by
  have hcoef : 0 ≤ 4 * q * (1 - q) := by
    have : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    positivity
  exact antitone_miErrorLowerBound_right (Real.binEntropy q)
    (mul_le_mul_of_nonneg_left hγ hcoef)

/-- **Unconditional non-degenerate intended-domain witness for Corollary 1**: for every feature
dimension `0 < n`, taking $q = 1/2$, nonzero mean $\mu = (1 / 5) e_0$, positive definite covariance
$S = I_n$, and the half-space threshold classifier $M(x) = \mathrm{decide}(x_0 < 0)$, all
hypotheses of Corollary 1 hold and both the `miErrorLowerBound` and literal Corollary 1 error
probability lower bounds are strictly positive. -/
theorem exists_binaryGaussian_errorProb_strictly_positive_lower_bound (hn : 0 < n) :
    let q : ℝ := 2⁻¹
    let μ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 / 5 : ℝ)
    let S : Matrix (Fin n) (Fin n) ℝ := 1
    let M : EuclideanSpace ℝ (Fin n) → Bool := fun x ↦ decide (x.ofLp ⟨0, hn⟩ < 0)
    (0 ≤ q ∧ q ≤ 1) ∧ S.PosDef ∧ μ ≠ 0 ∧ Measurable M ∧
    0 < miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) ∧
    miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) ≤
      (binaryGaussianJointMeasure q μ S).real
        {z : Bool × EuclideanSpace ℝ (Fin n) | z.1 ≠ M z.2} := by
  intro q μ S M
  have hS : S.PosDef := Matrix.PosDef.one
  have hμ_sq : ⟪μ, S⁻¹.toEuclideanLin μ⟫ = 1 / 25 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin μ = μ := by ext i; simp
    dsimp only [S]; rw [inv_one, h1]; dsimp only [μ]; simp; norm_num
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hμ_sq; norm_num at hμ_sq
  have hM : Measurable M := by
    have hite : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        if x.ofLp ⟨0, hn⟩ < 0 then true else false) :=
      Measurable.ite
        ((isOpen_Iio : IsOpen (Set.Iio (0 : ℝ))).preimage
          (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous).measurableSet
        measurable_const measurable_const
    convert hite
    dsimp [M]; split_ifs with h <;> simp [h]
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)
    rw [show (8 / 9 : ℝ) = (9 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have hlog2 : (5 / 9 : ℝ) ≤ Real.log 2 := by
    have hle := Real.log_le_log (by positivity) (by norm_num : (9 / 8 : ℝ) ^ 5 ≤ 2)
    rw [Real.log_pow] at hle; linarith
  have hsnr : 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ = 1 / 25 := by
    rw [hμ_sq]; dsimp only [q]; norm_num
  set u : ℝ := Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫
  have hu_gt : (1 / 2 : ℝ) < u := by
    dsimp only [u, q]; rw [Real.binEntropy_two_inv, hsnr]; linarith
  have hsq : (u - 2) ^ 2 + 4 < (2 + u) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt ((u - 2) ^ 2 + 4) < 2 + u := by
    calc Real.sqrt ((u - 2) ^ 2 + 4)
        < Real.sqrt ((2 + u) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 2 + u := Real.sqrt_sq (by linarith)
  have hpos_lb :
      0 < miErrorLowerBound (Real.binEntropy q) (4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) := by
    rw [miErrorLowerBound_def]
    exact lt_max_of_lt_right (by dsimp only [u] at hsqrt_lt; linarith)
  exact ⟨⟨by norm_num, by norm_num⟩, hS, hμ_ne, hM, hpos_lb,
    miErrorLowerBound_four_mul_le_binaryGaussian_deterministic_error
      (by norm_num) (by norm_num) μ hS hM⟩

end BinaryGaussianErrorBounds

end Papers.arxiv_2209_10058

end
