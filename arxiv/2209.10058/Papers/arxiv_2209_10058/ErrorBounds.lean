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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_10058.HybridMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Binary Entropy Quadratic Upper Bound and Mutual-Information Error Probability Lower Bounds

This module formalizes Lemma 6, Theorem 4 (with genuine Markov-chain data processing derived from
`HybridMeasure.lean`, deterministic and hybrid-density specializations, and general-$C$ Fano
repair), and the continuous-$X$ multi-class counterexample from `arXiv:2209.10058v1` (Section 5.1,
Figure 2, Appendix F, and Appendix H Figure 11) under standard Lean axioms.

## Main declarations

- **Quadratic binary entropy upper bound** (`\label{Lem:ErrorEntropyUB}`, `Figure 7`,
  `Appendix F`):
  `binEntropy_eq_add_mul_log_one_div`, `binEntropy_le_log_two_sub_two_mul_sq`,
  `binEntropy_le_one_sub_two_mul_sq`, `mul_log_one_div_add_le_one_sub_two_mul_sq`,
  `binEntropy_div_log_two_le_one_sub_two_mul_sq`,
  `mul_logb_two_one_div_add_le_one_sub_two_mul_sq`.
- **Mutual-information classification error lower bounds**
  (`\label{Thm:ErrorProbabilityMI_Bounds}`, `Section 5.1`, `Appendix F`):
  `miErrorRoot`, `miErrorLowerBound`, `miErrorLowerBound_eq_max_miErrorRoot`,
  `miErrorLowerBound_nonneg`, `strictMono_miErrorRoot`, `monotone_miErrorRoot`,
  `monotone_miErrorLowerBound_left`, `antitone_miErrorLowerBound_right`,
  `quadratic_le_zero_of_one_sub_mul_le_binEntropy`,
  `miErrorLowerBound_le_of_one_sub_mul_le_binEntropy`,
  `miErrorLowerBound_le_markovChain_error_of_card_two`,
  `miErrorLowerBound_le_deterministic_error_of_card_two`,
  `miErrorLowerBound_le_hybrid_error_of_card_two`,
  `fanoQuadraticDiscriminant`, `fanoQuadraticErrorLowerBound`,
  `fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card`,
  `fanoQuadraticErrorLowerBound_le_deterministic_error_of_two_le_card`,
  `fanoQuadraticErrorLowerBound_le_hybrid_error_of_two_le_card`.
- **Continuous-$X$ multi-class counterexample** (`Appendix H Figure 11`):
  `imbalancedFin16PMF`, `imbalancedFin16PMF_toReal_apply`,
  `exists_fin_16_hybrid_gaussian_error_lt_miErrorLowerBound`.

## Source correspondence

In `main_AAAI2023_V2.tex`:
- `\label{Lem:ErrorEntropyUB}` (Appendix F lines 806–811) and Figure 7:
  `binEntropy_eq_add_mul_log_one_div`, `binEntropy_le_log_two_sub_two_mul_sq`,
  `binEntropy_le_one_sub_two_mul_sq`, `mul_log_one_div_add_le_one_sub_two_mul_sq`,
  `binEntropy_div_log_two_le_one_sub_two_mul_sq`,
  `mul_logb_two_one_div_add_le_one_sub_two_mul_sq`.
- `\label{Thm:ErrorProbabilityMI_Bounds}` (lines 464–469 and Appendix F lines 827–914,
  `\label{Eq:ErrorProbabilityBounds}`, `\label{Eq:UpperBound}`, `\label{Eq:HYcYhat}`,
  `\label{Eq:relaxed}`, `\label{Eq:DataProcessingIneq}`, `\label{Eq:IntermediateBound}`):
  `miErrorRoot`, `miErrorLowerBound`, `miErrorLowerBound_le_markovChain_error_of_card_two`,
  `miErrorLowerBound_le_deterministic_error_of_card_two`,
  `miErrorLowerBound_le_hybrid_error_of_card_two`,
  `fanoQuadraticDiscriminant`, `fanoQuadraticErrorLowerBound`,
  `fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card`,
  `fanoQuadraticErrorLowerBound_le_deterministic_error_of_two_le_card`,
  `fanoQuadraticErrorLowerBound_le_hybrid_error_of_two_le_card`.
- Appendix H Figure 11 (line 1202): `imbalancedFin16PMF`,
  `exists_fin_16_hybrid_gaussian_error_lt_miErrorLowerBound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Lemma 6: Quadratic Upper Bound on Binary Entropy (Natural and Base-2) -/

section BinaryEntropyBound

/-- `Real.binEntropy x` equals $x \log(1 / x) + (1 - x) \log(1 / (1 - x))$ for all
$x \in \mathbb{R}$. -/
theorem binEntropy_eq_add_mul_log_one_div (x : ℝ) :
    Real.binEntropy x = x * Real.log (1 / x) + (1 - x) * Real.log (1 / (1 - x)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    one_div, one_div, Real.log_inv, Real.log_inv]; ring

private lemma hasDerivAt_quad_sub_binEntropy {x : ℝ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log 2 - 2 * (t - 1 / 2) ^ 2 - Real.binEntropy t)
      (2 - 4 * x + Real.log x - Real.log (1 - x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
    convert h1.pow 2 using 1; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.log 2 - 2 * (t - 1 / 2) ^ 2)
      (0 - 2 * (2 * (x - 1 / 2))) x :=
    (hasDerivAt_const x (Real.log 2)).sub (h2.const_mul 2)
  convert h3.sub (Real.hasDerivAt_binEntropy hx₀ hx₁) using 1; ring

private lemma deriv_quad_sub_binEntropy_nonpos_on_left {x : ℝ} (hx₀ : 0 < x)
    (hx_half : x ≤ 1 / 2) :
    2 - 4 * x + Real.log x - Real.log (1 - x) ≤ 0 := by
  let h : ℝ → ℝ := fun t ↦ 2 - 4 * t + Real.log t - Real.log (1 - t)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h (-4 + t⁻¹ + (1 - t)⁻¹) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ 2 - 4 * z) (0 - 4 * 1) t :=
      (hasDerivAt_const t 2).sub ((hasDerivAt_id t).const_mul 4)
    have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.1.ne'
    have hd3 : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) ((1 - t)⁻¹ * (0 - 1)) t :=
      (Real.hasDerivAt_log (sub_pos.2 ht.2).ne').comp t
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
    convert (hd1.add hd2).sub hd3 using 1; ring
  have hdiff : DifferentiableOn ℝ h (interior (Ioo (0 : ℝ) 1)) := fun t ht ↦ by
    rw [interior_Ioo] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn h (Ioo (0 : ℝ) 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := ht.1; have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    have hsq : 0 ≤ (2 * t - 1) ^ 2 / (t * (1 - t)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg ht0.le ht1.le)
    have hid : -4 + t⁻¹ + (1 - t)⁻¹ = (2 * t - 1) ^ 2 / (t * (1 - t)) := by
      have := ht0.ne'; have := ht1.ne'; field_simp; ring
    linarith
  have hle := hmono ⟨hx₀, by linarith⟩ (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    hx_half
  have hhalf_zero : h (1 / 2) = 0 := by dsimp [h]; norm_num
  linarith

/-- **Pinsker-type binary entropy quadratic upper bound**: for all $x \in [0, 1]$,
$h_{\mathrm{bin}}(x) \le \log 2 - 2(x - 1/2)^2$. -/
theorem binEntropy_le_log_two_sub_two_mul_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.binEntropy x ≤ Real.log 2 - 2 * (x - 1 / 2) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.log 2 - 2 * (t - 1 / 2) ^ 2 - Real.binEntropy t
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_left : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ f t := by
    have hdiff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) (1 / 2))) := fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hasDerivAt_quad_sub_binEntropy ht.1.ne' (by linarith [ht.2])).differentiableAt
        |>.differentiableWithinAt
    have hanti : AntitoneOn f (Icc (0 : ℝ) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hf_cont.continuousOn hdiff
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_quad_sub_binEntropy ht.1.ne' (by linarith [ht.2])).deriv]
      exact deriv_quad_sub_binEntropy_nonpos_on_left ht.1 ht.2.le
    intro t ht
    have hle := hanti ht (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2)) ht.2
    have hf_half : f (1 / 2) = 0 := by
      dsimp [f]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]; ring
    linarith
  suffices 0 ≤ f x by dsimp [f] at this; linarith
  rcases le_total x (1 / 2) with hle | hge
  · exact hf_left x ⟨hx₀, hle⟩
  · have hsymm : f (1 - x) = f x := by dsimp [f]; rw [Real.binEntropy_one_sub]; ring
    rw [← hsymm]; exact hf_left (1 - x) ⟨by linarith, by linarith⟩

/-- **Lemma 6 (`\ref{Lem:ErrorEntropyUB}`)**: for all $x \in [0, 1]$,
$h_{\mathrm{bin}}(x) \le 1 - 2(x - 1/2)^2$. -/
theorem binEntropy_le_one_sub_two_mul_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.binEntropy x ≤ 1 - 2 * (x - 1 / 2) ^ 2 := by
  have h1 := binEntropy_le_log_two_sub_two_mul_sq hx₀ hx₁
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- Expanded natural-log form of Lemma 6 (`\ref{Lem:ErrorEntropyUB}`): for all $x \in [0, 1]$,
$x \log(1 / x) + (1 - x) \log(1 / (1 - x)) \le 1 - 2(x - 1/2)^2$. -/
theorem mul_log_one_div_add_le_one_sub_two_mul_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x * Real.log (1 / x) + (1 - x) * Real.log (1 / (1 - x)) ≤ 1 - 2 * (x - 1 / 2) ^ 2 := by
  rw [← binEntropy_eq_add_mul_log_one_div]; exact binEntropy_le_one_sub_two_mul_sq hx₀ hx₁

/-- **Base-2 form of Lemma 6 (`\ref{Lem:ErrorEntropyUB}`, Figure 7)**: for all $x \in [0, 1]$,
$h_{\mathrm{bin}}(x) / \log 2 \le 1 - 2(x - 1/2)^2$. -/
theorem binEntropy_div_log_two_le_one_sub_two_mul_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.binEntropy x / Real.log 2 ≤ 1 - 2 * (x - 1 / 2) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := binEntropy_le_log_two_sub_two_mul_sq hx₀ hx₁
  rw [div_le_iff₀ hlog2_pos]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- **Expanded base-2 form of Lemma 6 (`\ref{Lem:ErrorEntropyUB}`, Figure 7)**: for all
$x \in [0, 1]$, $x \log_2(1 / x) + (1 - x) \log_2(1 / (1 - x)) \le 1 - 2(x - 1/2)^2$. -/
theorem mul_logb_two_one_div_add_le_one_sub_two_mul_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x * Real.logb 2 (1 / x) + (1 - x) * Real.logb 2 (1 / (1 - x)) ≤ 1 - 2 * (x - 1 / 2) ^ 2 := by
  have heq : x * Real.logb 2 (1 / x) + (1 - x) * Real.logb 2 (1 / (1 - x)) =
      Real.binEntropy x / Real.log 2 := by
    rw [Real.logb, Real.logb, binEntropy_eq_add_mul_log_one_div]; ring
  rw [heq]
  exact binEntropy_div_log_two_le_one_sub_two_mul_sq hx₀ hx₁

end BinaryEntropyBound

/-! ### 2. Theorem 4: Mutual-Information Error Probability Lower Bounds -/

section ErrorProbabilityBounds

/-- Unclipped lower root
$u \mapsto \frac{2 + u - \sqrt{(u - 2)^2 + 4}}{4}$ of the quadratic error probability bound in
Theorem 4 (`\ref{Thm:ErrorProbabilityMI_Bounds}`). -/
def miErrorRoot (u : ℝ) : ℝ :=
  (2 + u - Real.sqrt ((u - 2) ^ 2 + 4)) / 4

/-- Definitional unfolding of `miErrorRoot`. -/
theorem miErrorRoot_def (u : ℝ) :
    miErrorRoot u = (2 + u - Real.sqrt ((u - 2) ^ 2 + 4)) / 4 := by rfl

/-- Mutual-information classification error probability lower bound expression from Theorem 4
(`\ref{Thm:ErrorProbabilityMI_Bounds}`):
$\max\left(0, \frac{2 + H(Y) - I(X; Y) - \sqrt{(H(Y) - I(X; Y) - 2)^2 + 4}}{4}\right)$. -/
def miErrorLowerBound (HY IXY : ℝ) : ℝ :=
  max 0 ((2 + HY - IXY - Real.sqrt ((HY - IXY - 2) ^ 2 + 4)) / 4)

/-- Definitional unfolding of `miErrorLowerBound`. -/
theorem miErrorLowerBound_def (HY IXY : ℝ) :
    miErrorLowerBound HY IXY =
      max 0 ((2 + HY - IXY - Real.sqrt ((HY - IXY - 2) ^ 2 + 4)) / 4) := by rfl

/-- `miErrorLowerBound HY IXY` equals `max 0 (miErrorRoot (HY - IXY))`. -/
theorem miErrorLowerBound_eq_max_miErrorRoot (HY IXY : ℝ) :
    miErrorLowerBound HY IXY = max 0 (miErrorRoot (HY - IXY)) := by
  rw [miErrorLowerBound_def, miErrorRoot_def]; ring_nf

/-- `miErrorLowerBound HY IXY` is always nonnegative. -/
theorem miErrorLowerBound_nonneg (HY IXY : ℝ) : 0 ≤ miErrorLowerBound HY IXY :=
  le_max_left 0 _

/-- The unclipped root function `miErrorRoot` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_miErrorRoot : StrictMono miErrorRoot := by
  intro u₁ u₂ hu; rw [miErrorRoot_def, miErrorRoot_def]
  set a : ℝ := u₁ - 2; set b : ℝ := u₂ - 2
  have hab : 0 < b - a := by dsimp [a, b]; linarith
  have ha_lt : a < Real.sqrt (a ^ 2 + 4) := by
    rcases le_or_gt a 0 with ha0 | ha_pos
    · exact ha0.trans_lt (Real.sqrt_pos.2 (by positivity))
    · calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
        _ < Real.sqrt (a ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  have hsq : b ^ 2 + 4 < (b - a + Real.sqrt (a ^ 2 + 4)) ^ 2 := by
    have h1 : (b - a + Real.sqrt (a ^ 2 + 4)) ^ 2 - (b ^ 2 + 4) =
        2 * (b - a) * (Real.sqrt (a ^ 2 + 4) - a) := by
      calc (b - a + Real.sqrt (a ^ 2 + 4)) ^ 2 - (b ^ 2 + 4)
          = (b - a) ^ 2 + 2 * (b - a) * Real.sqrt (a ^ 2 + 4) +
              Real.sqrt (a ^ 2 + 4) ^ 2 - (b ^ 2 + 4) := by ring
        _ = (b - a) ^ 2 + 2 * (b - a) * Real.sqrt (a ^ 2 + 4) + (a ^ 2 + 4) - (b ^ 2 + 4) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = 2 * (b - a) * (Real.sqrt (a ^ 2 + 4) - a) := by ring
    linarith [mul_pos (mul_pos zero_lt_two hab) (sub_pos.2 ha_lt)]
  have hrhs_pos : 0 ≤ b - a + Real.sqrt (a ^ 2 + 4) := add_nonneg hab.le (Real.sqrt_nonneg _)
  have hsqrt_lt : Real.sqrt (b ^ 2 + 4) < b - a + Real.sqrt (a ^ 2 + 4) := by
    calc Real.sqrt (b ^ 2 + 4)
        < Real.sqrt ((b - a + Real.sqrt (a ^ 2 + 4)) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = b - a + Real.sqrt (a ^ 2 + 4) := Real.sqrt_sq hrhs_pos
  have hba : u₂ - u₁ = b - a := by dsimp [a, b]; ring
  linarith

/-- The unclipped root function `miErrorRoot` is monotone increasing on $\mathbb{R}$. -/
theorem monotone_miErrorRoot : Monotone miErrorRoot :=
  strictMono_miErrorRoot.monotone

/-- `miErrorLowerBound HY IXY` is monotone increasing in the label entropy `HY`. -/
theorem monotone_miErrorLowerBound_left (IXY : ℝ) :
    Monotone (fun HY ↦ miErrorLowerBound HY IXY) := by
  intro HY₁ HY₂ hle; dsimp only
  rw [miErrorLowerBound_eq_max_miErrorRoot, miErrorLowerBound_eq_max_miErrorRoot]
  exact max_le_max_left 0 (monotone_miErrorRoot (by linarith))

/-- `miErrorLowerBound HY IXY` is antitone (decreasing) in the mutual information `IXY`. -/
theorem antitone_miErrorLowerBound_right (HY : ℝ) :
    Antitone (fun IXY ↦ miErrorLowerBound HY IXY) := by
  intro IXY₁ IXY₂ hle; dsimp only
  rw [miErrorLowerBound_eq_max_miErrorRoot, miErrorLowerBound_eq_max_miErrorRoot]
  exact max_le_max_left 0 (monotone_miErrorRoot (by linarith))

/-- **Quadratic inequality derivation in Appendix F** (lines 884–902): if $p_e \in [0, 1]$
satisfies $(1 - p_e)(H_Y - I_{X;Y}) \le h_{\mathrm{bin}}(p_e)$ (`\eqref{Eq:IntermediateBound}`),
then $2 p_e^2 - (2 + H_Y - I_{X;Y}) p_e + (H_Y - I_{X;Y} - 1/2) \le 0$. -/
theorem quadratic_le_zero_of_one_sub_mul_le_binEntropy {pe HY IXY : ℝ}
    (hpe₀ : 0 ≤ pe) (hpe₁ : pe ≤ 1)
    (hinter : (1 - pe) * (HY - IXY) ≤ Real.binEntropy pe) :
    2 * pe ^ 2 - (2 + HY - IXY) * pe + (HY - IXY - 1 / 2) ≤ 0 := by
  linarith [binEntropy_le_one_sub_two_mul_sq hpe₀ hpe₁]

/-- **Appendix F root bound from the intermediate binary-entropy inequality**: for any
$p_e \in [0, 1]$ and $H_Y, I_{X;Y} \in \mathbb{R}$ satisfying
$(1 - p_e)(H_Y - I_{X;Y}) \le h_{\mathrm{bin}}(p_e)$ (`\eqref{Eq:IntermediateBound}`), one has
$\mathrm{miErrorLowerBound}(H_Y, I_{X;Y}) \le p_e$. -/
theorem miErrorLowerBound_le_of_one_sub_mul_le_binEntropy {pe HY IXY : ℝ}
    (hpe₀ : 0 ≤ pe) (hpe₁ : pe ≤ 1)
    (hinter : (1 - pe) * (HY - IXY) ≤ Real.binEntropy pe) :
    miErrorLowerBound HY IXY ≤ pe := by
  have hquad := quadratic_le_zero_of_one_sub_mul_le_binEntropy hpe₀ hpe₁ hinter
  set u : ℝ := HY - IXY
  have hsq : (2 + u - 4 * pe) ^ 2 ≤ (u - 2) ^ 2 + 4 := by
    have hid : (2 + u - 4 * pe) ^ 2 - ((u - 2) ^ 2 + 4) =
        8 * (2 * pe ^ 2 - (2 + u) * pe + (u - 1 / 2)) := by ring
    linarith
  have hle_sqrt : 2 + u - 4 * pe ≤ Real.sqrt ((u - 2) ^ 2 + 4) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))
  rw [miErrorLowerBound_def]; refine max_le hpe₀ ?_; dsimp [u] at hle_sqrt; linarith

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma markovChainLaw_mutualInfo_eq_sub_condEntropy {𝒳 Y : Type*}
    [MeasurableSpace 𝒳] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝒳 Y) [IsMarkovKernel κ] :
    (mutualInfo (markovChainLaw ρ κ)).toReal =
      shannonEntropyReal ρ.fst - condEntropyReal (markovChainLaw ρ κ) := by
  let ν := markovChainLaw ρ κ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_markovChainLaw ρ κ
  have hEq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (P := ν) (U := Prod.fst) (V := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hmap_id : ν.map (fun p : Y × Y ↦ (p.1, p.2)) = ν := Measure.map_id
  rw [mutualInfoRV_def, shannonEntropyRVReal_def, condEntropyRVReal_def, hmap_id,
    ← Measure.fst, markovChainLaw_fst ρ κ] at hEq
  exact hEq

/-- **Theorem 4 (`\ref{Thm:ErrorProbabilityMI_Bounds}`) for binary classification Markov chains**:
for any joint probability law `ρ : Measure (Y × 𝒳)` with `Fintype.card Y = 2` and
`mutualInfo ρ ≠ ∞`, and any Markov classifier kernel `κ : Kernel 𝒳 Y`, deriving the data-processing
inequality $I(Y; \hat{Y}) \le I(Y; X)$ internally via `mutualInfo_markovChainLaw_le`:
$$\mathrm{miErrorLowerBound}(H(Y), I(Y; X)) \le P(Y \neq \hat{Y}).$$ -/
theorem miErrorLowerBound_le_markovChain_error_of_card_two {𝒳 Y : Type*}
    [MeasurableSpace 𝒳] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (hcard : Fintype.card Y = 2) (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (hfin : mutualInfo ρ ≠ ∞) (κ : Kernel 𝒳 Y) [IsMarkovKernel κ] :
    miErrorLowerBound (shannonEntropyReal ρ.fst) (mutualInfo ρ).toReal ≤
      (markovChainLaw ρ κ).real {p : Y × Y | p.1 ≠ p.2} := by
  let ν := markovChainLaw ρ κ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_markovChainLaw ρ κ
  have hDPI : (mutualInfo ν).toReal ≤ (mutualInfo ρ).toReal :=
    ENNReal.toReal_mono hfin (mutualInfo_markovChainLaw_le ρ κ)
  have hfano := condEntropyRVReal_le_binEntropy_of_card_two hcard
    (P := ν) (U := Prod.fst) (V := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable measurable_id
  have hmap_id : ν.map (fun p : Y × Y ↦ (p.1, p.2)) = ν := Measure.map_id
  rw [condEntropyRVReal_def, hmap_id] at hfano
  have herr_eq : ν.real {p : Y × Y | id p.2 ≠ p.1} = ν.real {p : Y × Y | p.1 ≠ p.2} := by
    congr 1; ext p; simp [ne_comm]
  rw [herr_eq] at hfano
  set pe : ℝ := ν.real {p : Y × Y | p.1 ≠ p.2}
  have hpe₀ : 0 ≤ pe := measureReal_nonneg
  have hpe₁ : pe ≤ 1 := measureReal_le_one ν _
  have hcond_eq := markovChainLaw_mutualInfo_eq_sub_condEntropy ρ κ
  have hcond_nn : 0 ≤ condEntropyReal ν := condEntropyReal_nonneg ν
  have hinter : (1 - pe) * (shannonEntropyReal ρ.fst - (mutualInfo ρ).toReal) ≤
      Real.binEntropy pe := by
    have h1 : shannonEntropyReal ρ.fst - (mutualInfo ρ).toReal ≤ condEntropyReal ν := by
      change (mutualInfo ν).toReal = shannonEntropyReal ρ.fst - condEntropyReal ν at hcond_eq
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hpe₁)
    have h3 : (1 - pe) * condEntropyReal ν ≤ condEntropyReal ν := by nlinarith
    exact h2.trans (h3.trans hfano)
  exact miErrorLowerBound_le_of_one_sub_mul_le_binEntropy hpe₀ hpe₁ hinter

/-- **Theorem 4 for deterministic measurable classifiers `M : 𝒳 → Y`** in binary classification
(`Fintype.card Y = 2`). -/
theorem miErrorLowerBound_le_deterministic_error_of_card_two {𝒳 Y : Type*}
    [MeasurableSpace 𝒳] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (hcard : Fintype.card Y = 2) (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (hfin : mutualInfo ρ ≠ ∞) {M : 𝒳 → Y} (hM : Measurable M) :
    miErrorLowerBound (shannonEntropyReal ρ.fst) (mutualInfo ρ).toReal ≤
      ρ.real {z : Y × 𝒳 | z.1 ≠ M z.2} := by
  have h := miErrorLowerBound_le_markovChain_error_of_card_two hcard ρ hfin
    (Kernel.deterministic M hM)
  rwa [markovChainLaw_deterministic_error_real ρ hM MeasurableSet.of_discrete] at h

private lemma isProbabilityMeasure_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map Prod.swap) :=
  ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩

/-- **Theorem 4 for hybrid continuous-discrete joint densities** (`EuclideanSpace ℝ (Fin n) × Y`,
`Fintype.card Y = 2`): finiteness of mutual information and DPI hold automatically from
`IsHybridJointPDF p`. -/
theorem miErrorLowerBound_le_hybrid_error_of_card_two {n : ℕ} {Y : Type*}
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (hcard : Fintype.card Y = 2) {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) (κ : Kernel (EuclideanSpace ℝ (Fin n)) Y) [IsMarkovKernel κ] :
    miErrorLowerBound (discreteEntropy (hybridMarginalY p)) (hybridMutualInfo p) ≤
      (markovChainLaw ((hybridJointMeasure p).map Prod.swap) κ).real {q : Y × Y | q.1 ≠ q.2} := by
  have hprob : IsProbabilityMeasure (hybridJointMeasure p) :=
    isProbabilityMeasure_hybridJointMeasure hp
  have hprob_swap : IsProbabilityMeasure ((hybridJointMeasure p).map Prod.swap) :=
    isProbabilityMeasure_map_swap (hybridJointMeasure p)
  have hswap_mi : mutualInfo ((hybridJointMeasure p).map Prod.swap) =
      mutualInfo (hybridJointMeasure p) := mutualInfo_swap (hybridJointMeasure p)
  have hfin : mutualInfo ((hybridJointMeasure p).map Prod.swap) ≠ ∞ := by
    rw [hswap_mi]; exact mutualInfo_hybridJointMeasure_ne_top hp
  have hfst : ((hybridJointMeasure p).map Prod.swap).fst = (hybridJointMeasure p).snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have hbound := miErrorLowerBound_le_markovChain_error_of_card_two hcard
    ((hybridJointMeasure p).map Prod.swap) hfin κ
  rw [hfst, shannonEntropyReal_hybridJointMeasure_snd hp, hswap_mi,
    toReal_mutualInfo_hybridJointMeasure hp] at hbound
  exact hbound

/-- Discriminant
$\Delta_C(H_Y, I_{X;Y}) := (2 + \log(C - 1))^2 - 8(H_Y - I_{X;Y} - 1/2)$ of the Fano-repaired
multi-class quadratic error probability bound for $C \ge 2$ classes. -/
def fanoQuadraticDiscriminant (C : ℕ) (HY IXY : ℝ) : ℝ :=
  (2 + Real.log ((C : ℝ) - 1)) ^ 2 - 8 * (HY - IXY - 1 / 2)

/-- Definitional unfolding of `fanoQuadraticDiscriminant`. -/
theorem fanoQuadraticDiscriminant_def (C : ℕ) (HY IXY : ℝ) :
    fanoQuadraticDiscriminant C HY IXY =
      (2 + Real.log ((C : ℝ) - 1)) ^ 2 - 8 * (HY - IXY - 1 / 2) := by rfl

/-- Fano-repaired multi-class error probability lower bound for $C \ge 2$ classes:
$\max\left(0, \frac{2 + \log(C - 1) -
\sqrt{(2 + \log(C - 1))^2 - 8(H_Y - I_{X;Y} - 1/2)}}{4}\right)$. -/
def fanoQuadraticErrorLowerBound (C : ℕ) (HY IXY : ℝ) : ℝ :=
  max 0 ((2 + Real.log ((C : ℝ) - 1) - Real.sqrt (fanoQuadraticDiscriminant C HY IXY)) / 4)

/-- Definitional unfolding of `fanoQuadraticErrorLowerBound`. -/
theorem fanoQuadraticErrorLowerBound_def (C : ℕ) (HY IXY : ℝ) :
    fanoQuadraticErrorLowerBound C HY IXY =
      max 0 ((2 + Real.log ((C : ℝ) - 1) - Real.sqrt (fanoQuadraticDiscriminant C HY IXY)) / 4) :=
  by rfl

/-- **General-$C$ Fano-repaired error probability lower bound for Markov chains
(`2 ≤ Fintype.card Y`)**: deriving $I(Y; \hat{Y}) \le I(Y; X)$ internally via
`mutualInfo_markovChainLaw_le`, the classification error probability
$p_e = P(Y \neq \hat{Y})$ satisfies the Fano quadratic inequality, discriminant nonnegativity,
and `fanoQuadraticErrorLowerBound (Fintype.card Y) HY IXY ≤ pe`. -/
theorem fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card {𝒳 Y : Type*}
    [MeasurableSpace 𝒳] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card Y) (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (hfin : mutualInfo ρ ≠ ∞) (κ : Kernel 𝒳 Y) [IsMarkovKernel κ] :
    let pe := (markovChainLaw ρ κ).real {p : Y × Y | p.1 ≠ p.2}
    let HY := shannonEntropyReal ρ.fst
    let IXY := (mutualInfo ρ).toReal
    2 * pe ^ 2 - (2 + Real.log ((Fintype.card Y : ℝ) - 1)) * pe + (HY - IXY - 1 / 2) ≤ 0 ∧
    0 ≤ fanoQuadraticDiscriminant (Fintype.card Y) HY IXY ∧
    fanoQuadraticErrorLowerBound (Fintype.card Y) HY IXY ≤ pe := by
  intro pe HY IXY
  let ν := markovChainLaw ρ κ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_markovChainLaw ρ κ
  have hDPI : (mutualInfo ν).toReal ≤ IXY :=
    ENNReal.toReal_mono hfin (mutualInfo_markovChainLaw_le ρ κ)
  have hfano := condEntropyRVReal_le_binEntropy_add_mul_log hcard
    (P := ν) (U := Prod.fst) (V := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable measurable_id
  have hmap_id : ν.map (fun p : Y × Y ↦ (p.1, p.2)) = ν := Measure.map_id
  rw [condEntropyRVReal_def, hmap_id] at hfano
  have herr_eq : ν.real {p : Y × Y | id p.2 ≠ p.1} = pe := by
    dsimp [pe, ν]; congr 1; ext p; simp [ne_comm]
  rw [herr_eq] at hfano
  have hpe₀ : 0 ≤ pe := measureReal_nonneg
  have hpe₁ : pe ≤ 1 := measureReal_le_one ν _
  have hub := binEntropy_le_one_sub_two_mul_sq hpe₀ hpe₁
  have hcond_eq := markovChainLaw_mutualInfo_eq_sub_condEntropy ρ κ
  have hquad :
      2 * pe ^ 2 - (2 + Real.log ((Fintype.card Y : ℝ) - 1)) * pe + (HY - IXY - 1 / 2) ≤ 0 := by
    change (mutualInfo ν).toReal = HY - condEntropyReal ν at hcond_eq
    linarith
  set L : ℝ := Real.log ((Fintype.card Y : ℝ) - 1)
  have hsq : (2 + L - 4 * pe) ^ 2 ≤ fanoQuadraticDiscriminant (Fintype.card Y) HY IXY := by
    rw [fanoQuadraticDiscriminant_def]
    have hid : (2 + L - 4 * pe) ^ 2 - ((2 + L) ^ 2 - 8 * (HY - IXY - 1 / 2)) =
        8 * (2 * pe ^ 2 - (2 + L) * pe + (HY - IXY - 1 / 2)) := by ring
    dsimp [L] at hid ⊢; linarith
  have hdisc_nn : 0 ≤ fanoQuadraticDiscriminant (Fintype.card Y) HY IXY :=
    (sq_nonneg (2 + L - 4 * pe)).trans hsq
  have hle_sqrt : 2 + L - 4 * pe ≤
      Real.sqrt (fanoQuadraticDiscriminant (Fintype.card Y) HY IXY) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))
  refine ⟨hquad, hdisc_nn, ?_⟩
  rw [fanoQuadraticErrorLowerBound_def]; refine max_le hpe₀ ?_; dsimp [L] at hle_sqrt; linarith

/-- **General-$C$ Fano-repaired error probability lower bound for deterministic classifiers
`M : 𝒳 → Y`** (`2 ≤ Fintype.card Y`). -/
theorem fanoQuadraticErrorLowerBound_le_deterministic_error_of_two_le_card {𝒳 Y : Type*}
    [MeasurableSpace 𝒳] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card Y) (ρ : Measure (Y × 𝒳)) [IsProbabilityMeasure ρ]
    (hfin : mutualInfo ρ ≠ ∞) {M : 𝒳 → Y} (hM : Measurable M) :
    let pe := ρ.real {z : Y × 𝒳 | z.1 ≠ M z.2}
    let HY := shannonEntropyReal ρ.fst
    let IXY := (mutualInfo ρ).toReal
    2 * pe ^ 2 - (2 + Real.log ((Fintype.card Y : ℝ) - 1)) * pe + (HY - IXY - 1 / 2) ≤ 0 ∧
    0 ≤ fanoQuadraticDiscriminant (Fintype.card Y) HY IXY ∧
    fanoQuadraticErrorLowerBound (Fintype.card Y) HY IXY ≤ pe := by
  have h := fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card hcard ρ hfin
    (Kernel.deterministic M hM)
  dsimp only at h ⊢
  rwa [markovChainLaw_deterministic_error_real ρ hM MeasurableSet.of_discrete] at h

/-- **General-$C$ Fano-repaired error probability lower bound for hybrid continuous-discrete joint
densities** (`EuclideanSpace ℝ (Fin n) × Y`, `2 ≤ Fintype.card Y`). -/
theorem fanoQuadraticErrorLowerBound_le_hybrid_error_of_two_le_card {n : ℕ} {Y : Type*}
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card Y) {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) (κ : Kernel (EuclideanSpace ℝ (Fin n)) Y) [IsMarkovKernel κ] :
    let pe := (markovChainLaw ((hybridJointMeasure p).map Prod.swap) κ).real
      {q : Y × Y | q.1 ≠ q.2}
    let HY := discreteEntropy (hybridMarginalY p)
    let IXY := hybridMutualInfo p
    2 * pe ^ 2 - (2 + Real.log ((Fintype.card Y : ℝ) - 1)) * pe + (HY - IXY - 1 / 2) ≤ 0 ∧
    0 ≤ fanoQuadraticDiscriminant (Fintype.card Y) HY IXY ∧
    fanoQuadraticErrorLowerBound (Fintype.card Y) HY IXY ≤ pe := by
  have hprob : IsProbabilityMeasure (hybridJointMeasure p) :=
    isProbabilityMeasure_hybridJointMeasure hp
  have hprob_swap : IsProbabilityMeasure ((hybridJointMeasure p).map Prod.swap) :=
    isProbabilityMeasure_map_swap (hybridJointMeasure p)
  have hswap_mi : mutualInfo ((hybridJointMeasure p).map Prod.swap) =
      mutualInfo (hybridJointMeasure p) := mutualInfo_swap (hybridJointMeasure p)
  have hfin : mutualInfo ((hybridJointMeasure p).map Prod.swap) ≠ ∞ := by
    rw [hswap_mi]; exact mutualInfo_hybridJointMeasure_ne_top hp
  have hfst : ((hybridJointMeasure p).map Prod.swap).fst = (hybridJointMeasure p).snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have h := fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card hcard
    ((hybridJointMeasure p).map Prod.swap) hfin κ
  dsimp only at h ⊢
  rw [hfst, shannonEntropyReal_hybridJointMeasure_snd hp, hswap_mi,
    toReal_mutualInfo_hybridJointMeasure hp] at h
  exact h

end ErrorProbabilityBounds

/-! ### 3. Continuous-Feature Multi-Class Counterexample (Appendix H Figure 11) -/

section ContinuousCounterexample

private lemma sum_fin16_ite_zero {α : Type*} [AddCommMonoid α] (a b : α) :
    (∑ i : Fin 16, if i = 0 then a else b) = a + 15 • b := by
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin 16 ↦ if i = 0 then a else b)
    (Finset.mem_univ 0), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  congr 1
  have hcongr : ∑ i ∈ Finset.univ.erase (0 : Fin 16), (if i = 0 then a else b) =
      ∑ _i ∈ Finset.univ.erase (0 : Fin 16), b :=
    Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin]

/-- The Appendix H Figure 11 (`main_AAAI2023_V2.tex` line 1202) imbalanced 16-class probability
mass function on `Fin 16`, assigning probability $7/10 = 0.7$ to class $0$ and sharing the
remaining $3/10 = 0.3$ evenly as $1/50 = 0.02$ across each of the $15$ classes $i \neq 0$. -/
def imbalancedFin16PMF : PMF (Fin 16) :=
  PMF.ofFintype (fun i : Fin 16 ↦
      if i = 0 then ENNReal.ofReal (7 / 10) else ENNReal.ofReal (1 / 50))
    (by
      have hnn : ∀ i : Fin 16, 0 ≤ (if i = 0 then (7 / 10 : ℝ) else 1 / 50) := fun i ↦ by
        split_ifs <;> positivity
      have hconv : (∑ i : Fin 16,
          (if i = 0 then ENNReal.ofReal (7 / 10) else ENNReal.ofReal (1 / 50))) =
          ENNReal.ofReal (∑ i : Fin 16, if i = 0 then (7 / 10 : ℝ) else 1 / 50) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
      rw [hconv, sum_fin16_ite_zero, nsmul_eq_mul]; norm_num)

/-- Pointwise real probability mass of `imbalancedFin16PMF`. -/
@[simp] theorem imbalancedFin16PMF_toReal_apply (i : Fin 16) :
    (imbalancedFin16PMF i).toReal = if i = 0 then (7 / 10 : ℝ) else 1 / 50 := by
  dsimp [imbalancedFin16PMF]
  split_ifs <;> [exact ENNReal.toReal_ofReal (by positivity);
    exact ENNReal.toReal_ofReal (by positivity)]

/-- **Continuous-$X$ multi-class ($C = 16$) counterexample to Theorem 4 under the paper's Figure 11
imbalanced label distribution**: for every feature dimension $n : \mathbb{N}$, on
`EuclideanSpace ℝ (Fin n) × Fin 16` equipped with the isotropic Gaussian mixture hybrid density
$p(x, y) = w(y) M_1(x)$ (all 16 class centers at $0$, so $X$ and $Y$ are independent and
$I(X; Y) = 0$) and the deterministic majority-class predictor $M \equiv 0$, the true error
probability is $3 / 10 = 0.3$, which is strictly smaller than
`miErrorLowerBound (discreteEntropy (hybridMarginalY p)) (hybridMutualInfo p)`. -/
theorem exists_fin_16_hybrid_gaussian_error_lt_miErrorLowerBound (n : ℕ) :
    let w : Fin 16 → ℝ := fun y ↦ (imbalancedFin16PMF y).toReal
    let p : EuclideanSpace ℝ (Fin n) → Fin 16 → ℝ :=
      gaussianMixtureHybridPDF w (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) 1
    let M : EuclideanSpace ℝ (Fin n) → Fin 16 := fun _ ↦ 0
    let κ : Kernel (EuclideanSpace ℝ (Fin n)) (Fin 16) :=
      Kernel.deterministic M measurable_const
    IsHybridJointPDF p ∧
    hybridMutualInfo p = 0 ∧
    mutualInfo (hybridJointMeasure p) = 0 ∧
    (markovChainLaw ((hybridJointMeasure p).map Prod.swap) κ).real
      {q : Fin 16 × Fin 16 | q.1 ≠ q.2} = 3 / 10 ∧
    (3 / 10 : ℝ) <
      miErrorLowerBound (discreteEntropy (hybridMarginalY p)) (hybridMutualInfo p) := by
  intro w p M κ
  have hw_nn : ∀ y : Fin 16, 0 ≤ w y := fun y ↦ ENNReal.toReal_nonneg
  have hw_pos : ∀ y : Fin 16, 0 < w y := fun y ↦ by
    dsimp [w]; rw [imbalancedFin16PMF_toReal_apply]; split_ifs <;> norm_num
  have hw_sum : ∑ y : Fin 16, w y = 1 := by
    have hterm : ∑ y : Fin 16, w y = ∑ y : Fin 16, if y = 0 then (7 / 10 : ℝ) else 1 / 50 :=
      Finset.sum_congr rfl fun y _ ↦ imbalancedFin16PMF_toReal_apply y
    rw [hterm, sum_fin16_ite_zero, nsmul_eq_mul]; norm_num
  have hp : IsHybridJointPDF p :=
    isHybridJointPDF_gaussianMixtureHybridPDF hw_nn hw_sum _ zero_lt_one
  have hmargY : ∀ y : Fin 16, hybridMarginalY p y = w y := fun y ↦
    hybridMarginalY_gaussianMixtureHybridPDF w _ zero_lt_one y
  have hmargX : ∀ x : EuclideanSpace ℝ (Fin n),
      hybridMarginalX p x = isotropicGaussianPDF 1 x := fun x ↦ by
    rw [hybridMarginalX_def]
    simp_rw [p, gaussianMixtureHybridPDF_def, sub_zero]
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hmi : hybridMutualInfo p = 0 := by
    rw [hybridMutualInfo_def]
    have hzero : ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ y : Fin 16, p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) = 0 :=
      fun x ↦ Finset.sum_eq_zero fun y _ ↦ by
        rw [hmargX x, hmargY y]
        have hpxy : p x y = w y * isotropicGaussianPDF 1 x := by
          dsimp [p]; rw [gaussianMixtureHybridPDF_def, sub_zero]
        have hpos : 0 < w y * isotropicGaussianPDF 1 x :=
          mul_pos (hw_pos y) (isotropicGaussianPDF_pos zero_lt_one x)
        rw [hpxy, mul_comm (isotropicGaussianPDF 1 x) (w y), div_self hpos.ne', Real.log_one,
          mul_zero]
    simp_rw [hzero]; exact integral_zero _ _
  have hmi_meas : mutualInfo (hybridJointMeasure p) = 0 := by
    rw [mutualInfo_hybridJointMeasure hp, hmi, ENNReal.ofReal_zero]
  have hprob : IsProbabilityMeasure (hybridJointMeasure p) :=
    isProbabilityMeasure_hybridJointMeasure hp
  have hprob_swap : IsProbabilityMeasure ((hybridJointMeasure p).map Prod.swap) :=
    isProbabilityMeasure_map_swap (hybridJointMeasure p)
  have hfst : ((hybridJointMeasure p).map Prod.swap).fst = (hybridJointMeasure p).snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have herr : (markovChainLaw ((hybridJointMeasure p).map Prod.swap) κ).real
      {q : Fin 16 × Fin 16 | q.1 ≠ q.2} = 3 / 10 := by
    rw [markovChainLaw_deterministic_error_real ((hybridJointMeasure p).map Prod.swap)
      measurable_const MeasurableSet.of_discrete]
    have hset : {z : Fin 16 × EuclideanSpace ℝ (Fin n) | z.1 ≠ M z.2} =
        Prod.fst ⁻¹' ({0} : Set (Fin 16))ᶜ := by
      ext ⟨y, x⟩; simp [M]
    rw [hset, Measure.real,
      ← Measure.fst_apply (MeasurableSet.of_discrete (s := ({0} : Set (Fin 16))ᶜ)),
      hfst, ← Measure.real,
      measureReal_compl (measurableSet_singleton (0 : Fin 16)), probReal_univ,
      Measure.real, hybridJointMeasure_snd_singleton hp 0,
      ENNReal.toReal_ofReal (hp.hybridMarginalY_nonneg 0), hmargY 0]
    dsimp [w]; rw [imbalancedFin16PMF_toReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    norm_num
  have hent_eq : discreteEntropy (hybridMarginalY p) =
      (7 / 10 : ℝ) * Real.log (10 / 7) + (3 / 10 : ℝ) * Real.log 50 := by
    rw [discreteEntropy_eq_sum_negMulLog]
    have hterm : (∑ i : Fin 16, Real.negMulLog (hybridMarginalY p i)) =
        ∑ i : Fin 16, if i = 0 then Real.negMulLog (7 / 10 : ℝ)
          else Real.negMulLog (1 / 50 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hmargY i]; dsimp [w]; rw [imbalancedFin16PMF_toReal_apply]; split_ifs <;> rfl
    rw [hterm, sum_fin16_ite_zero, nsmul_eq_mul, Real.negMulLog, Real.negMulLog]
    rw [show -(7 / 10 : ℝ) * Real.log (7 / 10) = (7 / 10 : ℝ) * Real.log (10 / 7) by
      rw [show (7 / 10 : ℝ) = (10 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring,
      show -(1 / 50 : ℝ) * Real.log (1 / 50) = (1 / 50 : ℝ) * Real.log 50 by
      rw [show (1 / 50 : ℝ) = (50 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring]; ring
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)
    rw [show (8 / 9 : ℝ) = (9 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have hlog107 : (1 / 3 : ℝ) ≤ Real.log (10 / 7) := by
    have hle := Real.log_le_log (by positivity) (by norm_num : (9 / 8 : ℝ) ^ 3 ≤ 10 / 7)
    rw [Real.log_pow] at hle; linarith
  have hlog50 : (11 / 3 : ℝ) ≤ Real.log 50 := by
    have hle := Real.log_le_log (by positivity) (by norm_num : (9 / 8 : ℝ) ^ 33 ≤ 50)
    rw [Real.log_pow] at hle; linarith
  have hent_gt : (46 / 35 : ℝ) < discreteEntropy (hybridMarginalY p) := by rw [hent_eq]; linarith
  have hbound_gt : (3 / 10 : ℝ) <
      miErrorLowerBound (discreteEntropy (hybridMarginalY p)) (hybridMutualInfo p) := by
    rw [hmi, miErrorLowerBound_def]; simp only [sub_zero]
    set u := discreteEntropy (hybridMarginalY p)
    have hsq : (u - 2) ^ 2 + 4 < (u + 4 / 5) ^ 2 := by
      have hid : (u + 4 / 5) ^ 2 - ((u - 2) ^ 2 + 4) = (28 / 5 : ℝ) * (u - 46 / 35) := by ring
      linarith
    have hu_pos : 0 ≤ u + 4 / 5 := by linarith
    have hsqrt_lt : Real.sqrt ((u - 2) ^ 2 + 4) < u + 4 / 5 := by
      calc Real.sqrt ((u - 2) ^ 2 + 4)
          < Real.sqrt ((u + 4 / 5) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = u + 4 / 5 := Real.sqrt_sq hu_pos
    exact lt_max_of_lt_right (by linarith)
  exact ⟨hp, hmi, hmi_meas, herr, hbound_gt⟩

end ContinuousCounterexample

end Papers.arxiv_2209_10058

end
