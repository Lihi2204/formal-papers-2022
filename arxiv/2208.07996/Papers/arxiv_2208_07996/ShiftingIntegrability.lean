module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.EmpiricalMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Integrability and Variance Decomposition

This module formalizes the polynomial growth bounds, degree-preserving moment bounds,
integrability criteria under `HasFiniteMomentsUpTo8 μ`, and the exact MSE difference
decomposition for the shifting debiasing estimator under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.integrable_F_sampleAvg_sub_xStar_sq_upTo8`,
  `Papers.arxiv_2208_07996.integrable_expectedShiftC_sq`,
  `Papers.arxiv_2208_07996.integrable_expectedShiftC_mul_sub`,
  `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_shiftDelta_sq`:
  integrability under `sampleLaw μ n` of the squared plug-in error, expected shift, cross product,
  and $K$-resample fluctuation variance under `HasFiniteMomentsUpTo8 μ`.
- `Papers.arxiv_2208_07996.jointExpect_shiftDebiasedEstimate_sub_sq`:
  exact MSE difference decomposition into expected shift squared, bootstrap fluctuation variance,
  and cross-covariance with the plug-in error.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:thm_shifting:pf:1}` (§6.2): `integrable_F_sampleAvg_sub_xStar_sq_upTo8`,
  `integrable_expectedShiftC_sq`, `integrable_expectedShiftC_mul_sub`,
  `integrable_bootstrapMultiExpect_shiftDelta_sq`, `jointExpect_shiftDebiasedEstimate_sub_sq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Algebraic Inequalities, Taylor Bounds, and Degree-Preserving Moments -/

/-- Pointwise sum of two integrable real-valued functions is integrable. -/
lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν := hf.add hg

/-- Pointwise difference of two integrable real-valued functions is integrable. -/
lemma integrable_sub_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x - g x) ν := hf.sub hg

/-- Linearity of the Bochner integral for sums. -/
lemma integral_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ x, (f x + g x) ∂ν = (∫ x, f x ∂ν) + ∫ x, g x ∂ν :=
  integral_add hf hg

/-- Linearity of the Bochner integral for differences. -/
lemma integral_sub_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ x, (f x - g x) ∂ν = (∫ x, f x ∂ν) - ∫ x, g x ∂ν :=
  integral_sub hf hg

private lemma abs_coord_le_norm_shift {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

/-- Monomial product bound $u^a v^b \le u^{a+b} + v^{a+b}$ for $u, v \ge 0$. -/
lemma pow_mul_pow_le_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℕ) :
    u ^ a * v ^ b ≤ u ^ (a + b) + v ^ (a + b) := by
  rcases le_total u v with huv | hvu
  · have h1 : u ^ a * v ^ b ≤ v ^ a * v ^ b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv a) (pow_nonneg hv b)
    rw [← pow_add] at h1
    linarith [pow_nonneg hu (a + b)]
  · have h1 : u ^ a * v ^ b ≤ u ^ a * u ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu b) (pow_nonneg hu a)
    rw [← pow_add] at h1
    linarith [pow_nonneg hv (a + b)]

/-- Intermediate power bound $u^j \le u^a + u^b$ for $u \ge 0$ and $a \le j \le b$. -/
lemma pow_le_pow_add_pow {u : ℝ} (hu : 0 ≤ u) {j a b : ℕ} (hja : a ≤ j) (hjb : j ≤ b) :
    u ^ j ≤ u ^ a + u ^ b := by
  rcases le_total u 1 with h1 | h1
  · have ha : u ^ j ≤ u ^ a := pow_le_pow_of_le_one hu h1 hja
    linarith [pow_nonneg hu b]
  · have hb : u ^ j ≤ u ^ b := pow_le_pow_right₀ h1 hjb
    linarith [pow_nonneg hu a]

/-- Weighted AM-GM square bound $(a + b)^2 \le (1 + \varepsilon) a^2 + (1 + \varepsilon^{-1}) b^2$.
-/
lemma sq_add_le_weighted {a b ε : ℝ} (hε : 0 < ε) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 := by
  have h0 : 0 ≤ ε⁻¹ * (ε * a - b) ^ 2 := by positivity
  have heq : (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 - (a + b) ^ 2 = ε⁻¹ * (ε * a - b) ^ 2 := by
    field_simp [hε.ne']
    ring
  linarith

/-- Cauchy–Schwarz inequality for finite sums: $(\sum_i f_i)^2 \le |s| \sum_i f_i^2$. -/
lemma sq_sum_finset_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using h

/-- Five-term Cauchy–Schwarz square bound:
$(a + b + c + d + e)^2 \le 5 (a^2 + b^2 + c^2 + d^2 + e^2)$. -/
lemma sum_five_sq_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

/-- Monotonicity of $C / n^q$ in the exponent $q \ge p$ for $C \ge 0$ and $n \ge 1$. -/
lemma div_rpow_le_div_rpow_of_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hpq : p ≤ q) :
    C / (n : ℝ) ^ q ≤ C / (n : ℝ) ^ p := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hn_pos p)
    (Real.rpow_le_rpow_of_exponent_le hn1 hpq)

/-- Monotonicity comparing integer-power decay $C / n^k$ against $C / n^p$ for $p \le k$. -/
lemma div_pow_le_div_rpow_of_le {C : ℝ} (hC : 0 ≤ C) {n k : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hpk : p ≤ (k : ℝ)) :
    C / (n : ℝ) ^ k ≤ C / (n : ℝ) ^ p := by
  rw [← Real.rpow_natCast]
  exact div_rpow_le_div_rpow_of_le hC hn hpk

private lemma continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by fun_prop

private lemma abs_F_sub_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d),
      |F y - F x₀| ≤ C * (‖y - x₀‖ + ‖y - x₀‖ ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := taylor_F_bound hF
  let CH : ℝ := ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F x₀ a b|
  let CT : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|
  have hCH : 0 ≤ CH := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCT : 0 ≤ CT := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := ‖gradVec F x₀‖ + (1 / 2 : ℝ) * CH + (1 / 6 : ℝ) * CT + M
  refine ⟨C, by dsimp [C]; positivity, fun y ↦ ?_⟩
  have hrem := hM x₀ y
  have htri : |F y - F x₀| ≤
      |⟪gradVec F x₀, y - x₀⟫_ℝ| +
        (1 / 2 : ℝ) * |quadForm (hessianMatrix F x₀) (y - x₀)| +
        (1 / 6 : ℝ) * |thirdForm (thirdDerivTensor F x₀) (y - x₀) (y - x₀) (y - x₀)| +
        M * ‖y - x₀‖ ^ 4 := by
    let P : ℝ := ⟪gradVec F x₀, y - x₀⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (hessianMatrix F x₀) (y - x₀) +
      (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F x₀) (y - x₀) (y - x₀) (y - x₀)
    have hrem' : |F y - F x₀ - P| ≤ M * ‖y - x₀‖ ^ 4 := by
      simpa only [P, sub_add_eq_sub_sub, add_assoc] using hrem
    have htri1 : |F y - F x₀| ≤ |P| + M * ‖y - x₀‖ ^ 4 := by
      have hsub := abs_sub_abs_le_abs_sub (F y - F x₀) P
      linarith
    have h3 := abs_add_le
      (⟪gradVec F x₀, y - x₀⟫_ℝ + (1 / 2 : ℝ) * quadForm (hessianMatrix F x₀) (y - x₀))
      ((1 / 6 : ℝ) * thirdForm (thirdDerivTensor F x₀) (y - x₀) (y - x₀) (y - x₀))
    have h4 := abs_add_le
      (⟪gradVec F x₀, y - x₀⟫_ℝ)
      ((1 / 2 : ℝ) * quadForm (hessianMatrix F x₀) (y - x₀))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h4
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at h3
    change |F y - F x₀| ≤ _ at htri1
    dsimp [P] at htri1
    linarith
  have hlin : |⟪gradVec F x₀, y - x₀⟫_ℝ| ≤ ‖gradVec F x₀‖ * ‖y - x₀‖ :=
    abs_real_inner_le_norm (gradVec F x₀) (y - x₀)
  have hquad : |quadForm (hessianMatrix F x₀) (y - x₀)| ≤ CH * ‖y - x₀‖ ^ 2 :=
    abs_quadForm_le_sum_abs_mul_norm_sq (hessianMatrix F x₀) (y - x₀)
  have hcub : |thirdForm (thirdDerivTensor F x₀) (y - x₀) (y - x₀) (y - x₀)| ≤
      CT * ‖y - x₀‖ ^ 3 := by
    have h := abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F x₀) (y - x₀) (y - x₀) (y - x₀)
    exact h.trans_eq (by ring)
  have hp2 : ‖y - x₀‖ ^ 2 ≤ ‖y - x₀‖ + ‖y - x₀‖ ^ 4 := by
    simpa only [pow_one] using
      pow_le_pow_add_pow (norm_nonneg (y - x₀)) (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
  have hp3 : ‖y - x₀‖ ^ 3 ≤ ‖y - x₀‖ + ‖y - x₀‖ ^ 4 := by
    simpa only [pow_one] using
      pow_le_pow_add_pow (norm_nonneg (y - x₀)) (by omega : 1 ≤ 3) (by omega : 3 ≤ 4)
  have hp1 : ‖y - x₀‖ ≤ ‖y - x₀‖ + ‖y - x₀‖ ^ 4 := by linarith [pow_nonneg (norm_nonneg (y - x₀)) 4]
  have hp4 : ‖y - x₀‖ ^ 4 ≤ ‖y - x₀‖ + ‖y - x₀‖ ^ 4 := by linarith [norm_nonneg (y - x₀)]
  calc |F y - F x₀|
      ≤ ‖gradVec F x₀‖ * ‖y - x₀‖ + (1 / 2 : ℝ) * (CH * ‖y - x₀‖ ^ 2) +
          (1 / 6 : ℝ) * (CT * ‖y - x₀‖ ^ 3) + M * ‖y - x₀‖ ^ 4 := by
        nlinarith [hlin, hquad, hcub]
    _ ≤ ‖gradVec F x₀‖ * (‖y - x₀‖ + ‖y - x₀‖ ^ 4) +
          (1 / 2 : ℝ) * (CH * (‖y - x₀‖ + ‖y - x₀‖ ^ 4)) +
          (1 / 6 : ℝ) * (CT * (‖y - x₀‖ + ‖y - x₀‖ ^ 4)) +
          M * (‖y - x₀‖ + ‖y - x₀‖ ^ 4) := by
        gcongr
    _ = C * (‖y - x₀‖ + ‖y - x₀‖ ^ 4) := by dsimp [C]; ring

/-- Quartic polynomial growth bound $|F(y) - F(\mathbf{x}^*)| \le A + B \|y - \mathbf{x}^*\|^4$. -/
lemma abs_F_sub_xStar_poly4 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y : EuclideanSpace ℝ (Fin d),
      |F y - F (xStar μ)| ≤ A + B * ‖y - xStar μ‖ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := abs_F_sub_le hF (xStar μ)
  refine ⟨C, 2 * C, hC0, by positivity, fun y ↦ ?_⟩
  have hp1 : ‖y - xStar μ‖ ≤ 1 + ‖y - xStar μ‖ ^ 4 := by
    simpa only [pow_zero, pow_one] using
      pow_le_pow_add_pow (norm_nonneg (y - xStar μ)) (by omega : 0 ≤ 1) (by omega : 1 ≤ 4)
  have h1 := hC y
  calc |F y - F (xStar μ)|
      ≤ C * (‖y - xStar μ‖ + ‖y - xStar μ‖ ^ 4) := h1
    _ ≤ C * (1 + 2 * ‖y - xStar μ‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
    _ = C + 2 * C * ‖y - xStar μ‖ ^ 4 := by ring

/-- Integrability under `sampleLaw μ n` from polynomial sum-norm domination up to degree 8. -/
lemma integrable_of_abs_le_const_add_sum_pow {d n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8)
    {Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Continuous Φ) {A B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Φ x| ≤ A + B * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ k) :
    Integrable Φ (sampleLaw μ n) := by
  let g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ B * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ k
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_int : Integrable g (sampleLaw μ n) := by
    refine integrable_sampleLaw_of_sum_norm_pow hμ hk hg_cont (C := B) fun x ↦ ?_
    dsimp [g]
    rw [abs_of_nonneg (mul_nonneg hB (pow_nonneg (by positivity) k))]
  refine ((integrable_const A).add hg_int).mono' hΦ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound x

/-- Moment bound for empirical $a$-th norm average times $b$-th sample-average error
($a + b \le 8$). -/
lemma integral_empirical_pow_mul_sampleAvg_pow_le {d a b : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hab1 : 1 ≤ a + b) (hab8 : a + b ≤ 8) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
          ‖sampleAvg x - xStar μ‖ ^ b) (sampleLaw μ n) ∧
      ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
          ‖sampleAvg x - xStar μ‖ ^ b ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ ((b : ℝ) / 2) := by
  obtain ⟨Ck, hCk0, hCk⟩ := moments_bound_upTo8 (k := a + b) hab1 hab8 μ hμ
  refine ⟨2 * Ck, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_term : ∀ i : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b) (sampleLaw μ n) := fun i ↦ by
    have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b) :=
      (((continuous_apply i).sub continuous_sampleAvg).norm.pow a).mul
        ((continuous_sampleAvg.sub continuous_const).norm.pow b)
    refine integrable_sampleLaw_of_sum_norm_pow hμ hab8 hcont (C := (2 : ℝ) ^ a) fun x ↦ ?_
    let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
    have hi : ‖x i - sampleAvg x‖ ≤ 2 * S := by
      have htri : ‖x i - sampleAvg x‖ ≤ ‖x i - xStar μ‖ + ‖sampleAvg x - xStar μ‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          norm_sub_le (x i - xStar μ) (sampleAvg x - xStar μ)
      have hsingle := Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ))
        (Finset.mem_univ i)
      have havg := norm_sampleAvg_sub_xStar_le_sum μ x
      dsimp [S]
      linarith [norm_nonneg (xStar μ)]
    have ha : ‖x i - sampleAvg x‖ ^ a ≤ (2 : ℝ) ^ a * S ^ a := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi a
    have hb : ‖sampleAvg x - xStar μ‖ ^ b ≤ S ^ b :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) b
    rw [abs_of_nonneg (by positivity)]
    calc ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b
        ≤ ((2 : ℝ) ^ a * S ^ a) * S ^ b := mul_le_mul ha hb (by positivity) (by positivity)
      _ = (2 : ℝ) ^ a * S ^ (a + b) := by rw [pow_add]; ring
  have hint_all : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
        ‖sampleAvg x - xStar μ‖ ^ b) (sampleLaw μ n) := by
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
          ‖sampleAvg x - xStar μ‖ ^ b) =
        fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b := by
      funext x
      rw [mul_assoc, Finset.sum_mul]
    rw [hrew]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hint_term i).const_mul _
  refine ⟨hint_all, ?_⟩
  have hterm_le : ∀ i : Fin n,
      ∫ x, ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b ∂sampleLaw μ n ≤
        2 * Ck / (n : ℝ) ^ ((b : ℝ) / 2) := fun i ↦ by
    have hint_i_ab : Integrable
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - sampleAvg x‖ ^ (a + b))
        (sampleLaw μ n) :=
      integrable_norm_eval_sub_sampleAvg_pow (hμ.integrable_norm_sub_xStar_pow hab8) i le_rfl
    have hint_avg_ab : Integrable
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖sampleAvg x - xStar μ‖ ^ (a + b))
        (sampleLaw μ n) :=
      integrable_norm_sampleAvg_sub_xStar_pow (hμ.integrable_norm_sub_xStar_pow hab8) le_rfl
    have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b ≤
          (n : ℝ) ^ (-(b : ℝ) / 2) *
            (‖x i - sampleAvg x‖ ^ (a + b) +
              (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) * ‖sampleAvg x - xStar μ‖ ^ (a + b)) := fun x ↦ by
      let u : ℝ := ‖x i - sampleAvg x‖
      let w : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2) * ‖sampleAvg x - xStar μ‖
      have hu0 : 0 ≤ u := norm_nonneg _
      have hw0 : 0 ≤ w := by positivity
      have hwb : w ^ b = (n : ℝ) ^ ((b : ℝ) / 2) * ‖sampleAvg x - xStar μ‖ ^ b := by
        dsimp [w]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) b, ← Real.rpow_mul hn_pos.le]
        congr 2
        ring
      have hwab : w ^ (a + b) =
          (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) * ‖sampleAvg x - xStar μ‖ ^ (a + b) := by
        dsimp [w]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) (a + b),
          ← Real.rpow_mul hn_pos.le]
        congr 2
        ring
      have hprod := pow_mul_pow_le_add_pow hu0 hw0 a b
      rw [hwb, hwab] at hprod
      have hneg : (n : ℝ) ^ (-(b : ℝ) / 2) = ((n : ℝ) ^ ((b : ℝ) / 2))⁻¹ := by
        rw [neg_div, Real.rpow_neg hn_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (n : ℝ) ^ (-(b : ℝ) / 2))
      have hcancel : (n : ℝ) ^ (-(b : ℝ) / 2) *
          (u ^ a * ((n : ℝ) ^ ((b : ℝ) / 2) * ‖sampleAvg x - xStar μ‖ ^ b)) =
          u ^ a * ‖sampleAvg x - xStar μ‖ ^ b := by
        rw [hneg]
        have hpos : (0 : ℝ) < (n : ℝ) ^ ((b : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
        field_simp [hpos.ne']
      linarith
    have hmono := integral_mono (hint_term i)
      ((integrable_add_fn hint_i_ab
        (hint_avg_ab.const_mul ((n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2)))).const_mul
        ((n : ℝ) ^ (-(b : ℝ) / 2))) hpt
    rw [integral_const_mul, integral_add_fn hint_i_ab (hint_avg_ab.const_mul _),
      integral_const_mul] at hmono
    have hi_le := (hCk n hn i).2.1
    have havg_le := (hCk n hn i).2.2
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) :=
      Real.rpow_pos_of_pos hn_pos _
    have havg_mul : (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) *
        ∫ x, ‖sampleAvg x - xStar μ‖ ^ (a + b) ∂sampleLaw μ n ≤ Ck := by
      rw [mul_comm, ← le_div_iff₀ hrpow_pos]
      exact havg_le
    have hneg : (n : ℝ) ^ (-(b : ℝ) / 2) = ((n : ℝ) ^ ((b : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hn_pos.le]
    calc ∫ x, ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b ∂sampleLaw μ n
        ≤ (n : ℝ) ^ (-(b : ℝ) / 2) * (Ck + Ck) := by
          refine hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 2 * Ck / (n : ℝ) ^ ((b : ℝ) / 2) := by
          rw [hneg, inv_mul_eq_div]
          ring
  have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
        ‖sampleAvg x - xStar μ‖ ^ b) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b := by
    funext x
    rw [mul_assoc, Finset.sum_mul]
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ x, ‖x i - sampleAvg x‖ ^ a * ‖sampleAvg x - xStar μ‖ ^ b ∂sampleLaw μ n
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * Ck / (n : ℝ) ^ ((b : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)
    _ = 2 * Ck / (n : ℝ) ^ ((b : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Moment bound for $a$-th sample-average error times $b$-th bootstrap error ($a + b \le 8$). -/
lemma integral_sampleAvg_pow_mul_bootstrap_pow_le {d a b : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hab1 : 1 ≤ a + b) (hab8 : a + b ≤ 8) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖sampleAvg x - xStar μ‖ ^ a *
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b))
        (sampleLaw μ n) ∧
      ∫ x, ‖sampleAvg x - xStar μ‖ ^ a *
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b)
          ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := moments_bound_upTo8 (k := a + b) hab1 hab8 μ hμ
  obtain ⟨C₂, hC₂0, hC₂⟩ := bootstrap_diff_moments_bound_upTo8 (k := a + b) hab1 hab8 μ hμ
  refine ⟨C₁ + C₂, by positivity, fun n hn ↦ ?_⟩
  have hint : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖sampleAvg x - xStar μ‖ ^ a *
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b))
      (sampleLaw μ n) := by
    have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖sampleAvg x - xStar μ‖ ^ a *
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b)) :=
      ((continuous_sampleAvg.sub continuous_const).norm.pow a).mul
        (continuous_bootstrapSingleExpect fun k₀ ↦
          ((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm.pow b)
    refine integrable_sampleLaw_of_sum_norm_pow hμ hab8 hcont (C := (2 : ℝ) ^ b) fun x ↦ ?_
    let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
    have hS0 : 0 ≤ S := by positivity
    have ha : ‖sampleAvg x - xStar μ‖ ^ a ≤ S ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) a
    have hb_k : ∀ k₀ : Fin n → Fin n, ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b ≤ (2 * S) ^ b :=
      fun k₀ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((norm_bootstrapMean_sub_sampleAvg_le_sum μ x k₀).trans_eq (by dsimp [S]; ring)) b
    have hb : bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b) ≤ (2 * S) ^ b :=
      (bootstrapSingleExpect_mono hb_k).trans_eq (bootstrapSingleExpect_const hn ((2 * S) ^ b))
    have hb0 : 0 ≤ bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b) :=
      (bootstrapSingleExpect_const hn 0).symm.le.trans
        (bootstrapSingleExpect_mono fun _ ↦ pow_nonneg (norm_nonneg _) b)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) a) hb0)]
    calc ‖sampleAvg x - xStar μ‖ ^ a *
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b)
        ≤ S ^ a * (2 * S) ^ b := mul_le_mul ha hb hb0 (pow_nonneg hS0 a)
      _ = (2 : ℝ) ^ b * S ^ (a + b) := by rw [mul_pow, pow_add]; ring
  refine ⟨hint, ?_⟩
  have hint_avg : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖sampleAvg x - xStar μ‖ ^ (a + b))
      (sampleLaw μ n) :=
    integrable_norm_sampleAvg_sub_xStar_pow (hμ.integrable_norm_sub_xStar_pow hab8) le_rfl
  have hint_bs : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (a + b)))
      (sampleLaw μ n) :=
    integrable_bootstrapSingleExpect_norm_sub_pow (hμ.integrable_norm_sub_xStar_pow hab8) le_rfl
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ‖sampleAvg x - xStar μ‖ ^ a *
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b) ≤
        ‖sampleAvg x - xStar μ‖ ^ (a + b) +
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (a + b)) := fun x ↦ by
    have heq : ‖sampleAvg x - xStar μ‖ ^ a *
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b) =
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ‖sampleAvg x - xStar μ‖ ^ a * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ b) :=
      (bootstrapSingleExpect_const_mul _ _).symm
    rw [heq]
    have hmono := bootstrapSingleExpect_mono fun k₀ : Fin n → Fin n ↦
      pow_mul_pow_le_add_pow (norm_nonneg (sampleAvg x - xStar μ))
        (norm_nonneg (bootstrapMean x k₀ - sampleAvg x)) a b
    rwa [bootstrapSingleExpect_add, bootstrapSingleExpect_const hn] at hmono
  have hmono := integral_mono hint (integrable_add_fn hint_avg hint_bs) hpt
  rw [integral_add_fn hint_avg hint_bs] at hmono
  have havg_le : ∫ x, ‖sampleAvg x - xStar μ‖ ^ (a + b) ∂sampleLaw μ n ≤
      C₁ / (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) := by
    simpa only [Nat.cast_ofNat] using (hC₁ n hn ⟨0, hn⟩).2.2
  have hbs_le := hC₂ n hn
  rw [add_div]
  linarith

/-! ### Section 2: Integrability and Exact Shifting MSE Decomposition -/

/-- Under `HasFiniteMomentsUpTo8 μ`, the squared plug-in estimation error
$(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2$ is integrable under `sampleLaw μ n`. -/
theorem integrable_F_sampleAvg_sub_xStar_sq_upTo8 {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (F (sampleAvg x) - F (xStar μ)) ^ 2) (sampleLaw μ n) := by
  have hFcont : ContDiff ℝ 4 F := ((hasBoundedFourthDeriv_iff F).mp hF).1
  obtain ⟨A, B, hA, hB, hAB⟩ := abs_F_sub_xStar_poly4 μ hF
  refine integrable_of_abs_le_const_add_sum_pow hμ (by omega : 8 ≤ 8)
    (((hFcont.continuous.comp continuous_sampleAvg).sub continuous_const).pow 2)
    (A := 2 * A ^ 2) (B := 2 * B ^ 2) (by positivity) fun x ↦ ?_
  let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
  have h1 : |F (sampleAvg x) - F (xStar μ)| ≤ A + B * S ^ 4 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 4
    exact (hAB (sampleAvg x)).trans (by dsimp [S]; gcongr)
  rw [abs_pow]
  have h2 : |F (sampleAvg x) - F (xStar μ)| ^ 2 ≤ (A + B * S ^ 4) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (A + B * S ^ 4) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * S ^ 8 := by
    nlinarith [sq_nonneg (A - B * S ^ 4), show (S ^ 4) ^ 2 = S ^ 8 by ring]
  exact h2.trans h3

/-- Under `HasFiniteMomentsUpTo8 μ` and $n \ge 1$, the squared conditional expected shift
$\bar{c}^2$ is integrable under `sampleLaw μ n`. -/
theorem integrable_expectedShiftC_sq {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (expectedShiftC F x) ^ 2) (sampleLaw μ n) := by
  have hFcont : ContDiff ℝ 4 F := ((hasBoundedFourthDeriv_iff F).mp hF).1
  obtain ⟨A, B, hA, hB, hAB⟩ := abs_F_sub_xStar_poly4 μ hF
  have hcont :
      Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (expectedShiftC F x) ^ 2) := by
    have h1 : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ expectedShiftC F x) := by
      simp_rw [expectedShiftC_def]
      exact (hFcont.continuous.comp continuous_sampleAvg).sub
        (continuous_bootstrapSingleExpect fun k₀ ↦
          hFcont.continuous.comp (continuous_bootstrapMean k₀))
    exact h1.pow 2
  refine integrable_of_abs_le_const_add_sum_pow hμ (by omega : 8 ≤ 8) hcont
    (A := 8 * A ^ 2) (B := 8 * B ^ 2) (by positivity) fun x ↦ ?_
  let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
  have hS0 : 0 ≤ S := by positivity
  have hbm_le : ∀ k₀ : Fin n → Fin n, ‖bootstrapMean x k₀ - xStar μ‖ ≤ S := fun k₀ ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : bootstrapMean x k₀ - xStar μ =
        (n : ℝ)⁻¹ • ∑ j : Fin n, (x (k₀ j) - xStar μ) := by
      rw [bootstrapMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hn0, one_smul]
    have heach : ∀ j : Fin n, ‖x (k₀ j) - xStar μ‖ ≤ ∑ r : Fin n, ‖x r - xStar μ‖ := fun j ↦
      Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ)) (Finset.mem_univ (k₀ j))
    have hle : ‖bootstrapMean x k₀ - xStar μ‖ ≤ ∑ r : Fin n, ‖x r - xStar μ‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (x (k₀ j) - xStar μ)‖
          ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, ∑ r : Fin n, ‖x r - xStar μ‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans
              (Finset.sum_le_sum fun j _ ↦ heach j)) (by positivity)
        _ = ∑ r : Fin n, ‖x r - xStar μ‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn0]
    dsimp [S]
    linarith [norm_nonneg (xStar μ)]
  have hdiff_k : ∀ k₀ : Fin n → Fin n,
      |F (sampleAvg x) - F (bootstrapMean x k₀)| ≤ 2 * A + 2 * B * S ^ 4 := fun k₀ ↦ by
    have h1 := (hAB (sampleAvg x)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 4) hB) A)
    have h2 := (hAB (bootstrapMean x k₀)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hbm_le k₀) 4) hB) A)
    have htri : |F (sampleAvg x) - F (bootstrapMean x k₀)| ≤
        |F (sampleAvg x) - F (xStar μ)| + |F (bootstrapMean x k₀) - F (xStar μ)| := by
      simpa only [sub_sub_sub_cancel_right] using
        abs_sub (F (sampleAvg x) - F (xStar μ)) (F (bootstrapMean x k₀) - F (xStar μ))
    dsimp [S] at h1 h2 ⊢
    linarith
  have hc_abs : |expectedShiftC F x| ≤ 2 * A + 2 * B * S ^ 4 := by
    have heq : expectedShiftC F x = bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ F (sampleAvg x) - F (bootstrapMean x k₀)) := by
      rw [expectedShiftC_def, bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn]
    rw [heq]
    have hpos := (bootstrapSingleExpect_mono fun k₀ ↦ (abs_le.mp (hdiff_k k₀)).2).trans_eq
      (bootstrapSingleExpect_const hn (2 * A + 2 * B * S ^ 4))
    have hneg := (bootstrapSingleExpect_const hn (-(2 * A + 2 * B * S ^ 4))).symm.le.trans
      (bootstrapSingleExpect_mono fun k₀ ↦ (abs_le.mp (hdiff_k k₀)).1)
    exact abs_le.mpr ⟨hneg, hpos⟩
  rw [abs_pow]
  have hsq : |expectedShiftC F x| ^ 2 ≤ (2 * A + 2 * B * S ^ 4) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
  have h3 : (2 * A + 2 * B * S ^ 4) ^ 2 ≤ 8 * A ^ 2 + 8 * B ^ 2 * S ^ 8 := by
    nlinarith [sq_nonneg (2 * A - 2 * B * S ^ 4), show (S ^ 4) ^ 2 = S ^ 8 by ring]
  exact hsq.trans h3

/-- Under `HasFiniteMomentsUpTo8 μ` and $n \ge 1$, the cross product
$\bar{c} (F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))$ is integrable under `sampleLaw μ n`. -/
theorem integrable_expectedShiftC_mul_sub {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      expectedShiftC F x * (F (sampleAvg x) - F (xStar μ))) (sampleLaw μ n) := by
  have hFcont : ContDiff ℝ 4 F := ((hasBoundedFourthDeriv_iff F).mp hF).1
  have hc_cont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ expectedShiftC F x) := by
    simp_rw [expectedShiftC_def]
    exact (hFcont.continuous.comp continuous_sampleAvg).sub
      (continuous_bootstrapSingleExpect fun k₀ ↦
        hFcont.continuous.comp (continuous_bootstrapMean k₀))
  have hd_cont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      F (sampleAvg x) - F (xStar μ)) :=
    (hFcont.continuous.comp continuous_sampleAvg).sub continuous_const
  have hc_sq := integrable_expectedShiftC_sq (n := n) hn μ hμ hF
  have hd_sq := integrable_F_sampleAvg_sub_xStar_sq_upTo8 (n := n) μ hμ hF
  refine (integrable_add_fn hc_sq hd_sq).mono' (hc_cont.mul hd_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hnn : 0 ≤ |expectedShiftC F x| * |F (sampleAvg x) - F (xStar μ)| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith [sq_nonneg (|expectedShiftC F x| - |F (sampleAvg x) - F (xStar μ)|),
    sq_abs (expectedShiftC F x), sq_abs (F (sampleAvg x) - F (xStar μ))]

/-- Under `HasFiniteMomentsUpTo8 μ`, $n \ge 1$, and $K \ge 1$, the conditional $K$-resample
bootstrap fluctuation variance $\mathbb{E}_{\tilde{\mathbf{x}}}[\delta^2]$ is integrable under
`sampleLaw μ n`. -/
theorem integrable_bootstrapMultiExpect_shiftDelta_sq {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2))
      (sampleLaw μ n) := by
  have hFcont : ContDiff ℝ 4 F := ((hasBoundedFourthDeriv_iff F).mp hF).1
  obtain ⟨A, B, hA, hB, hAB⟩ := abs_F_sub_xStar_poly4 μ hF
  have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2)) := by
    refine continuous_bootstrapMultiExpect fun k ↦ ?_
    simp_rw [shiftDelta_def]
    exact ((continuous_bootstrapSingleExpect fun k₀ ↦
        hFcont.continuous.comp (continuous_bootstrapMean k₀)).sub
      (continuous_const.mul (continuous_finset_sum_fn Finset.univ fun r _ ↦
        hFcont.continuous.comp (continuous_bootstrapMean (k r))))).pow 2
  refine integrable_of_abs_le_const_add_sum_pow hμ (by omega : 8 ≤ 8) hcont
    (A := (K : ℝ)⁻¹ * (8 * A ^ 2)) (B := (K : ℝ)⁻¹ * (8 * B ^ 2)) (by positivity) fun x ↦ ?_
  let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
  have hbm_le : ∀ k₀ : Fin n → Fin n, ‖bootstrapMean x k₀ - xStar μ‖ ≤ S := fun k₀ ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : bootstrapMean x k₀ - xStar μ =
        (n : ℝ)⁻¹ • ∑ j : Fin n, (x (k₀ j) - xStar μ) := by
      rw [bootstrapMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hn0, one_smul]
    have heach : ∀ j : Fin n, ‖x (k₀ j) - xStar μ‖ ≤ ∑ r : Fin n, ‖x r - xStar μ‖ := fun j ↦
      Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ)) (Finset.mem_univ (k₀ j))
    have hle : ‖bootstrapMean x k₀ - xStar μ‖ ≤ ∑ r : Fin n, ‖x r - xStar μ‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (x (k₀ j) - xStar μ)‖
          ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, ∑ r : Fin n, ‖x r - xStar μ‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans
              (Finset.sum_le_sum fun j _ ↦ heach j)) (by positivity)
        _ = ∑ r : Fin n, ‖x r - xStar μ‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn0]
    dsimp [S]
    linarith [norm_nonneg (xStar μ)]
  have hsq_k : ∀ k₀ : Fin n → Fin n,
      (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2 ≤ 8 * A ^ 2 + 8 * B ^ 2 * S ^ 8 := fun k₀ ↦ by
    have h1 := (hAB (sampleAvg x)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 4) hB) A)
    have h2 := (hAB (bootstrapMean x k₀)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hbm_le k₀) 4) hB) A)
    have htri : |F (bootstrapMean x k₀) - F (sampleAvg x)| ≤
        |F (bootstrapMean x k₀) - F (xStar μ)| + |F (sampleAvg x) - F (xStar μ)| := by
      simpa only [sub_sub_sub_cancel_right] using
        abs_sub (F (bootstrapMean x k₀) - F (xStar μ)) (F (sampleAvg x) - F (xStar μ))
    have habs : |F (bootstrapMean x k₀) - F (sampleAvg x)| ≤ 2 * A + 2 * B * S ^ 4 := by
      dsimp [S] at h1 h2 ⊢
      linarith
    rw [← sq_abs]
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (2 * A - 2 * B * S ^ 4), show (S ^ 4) ^ 2 = S ^ 8 by ring]
  have hnonneg : 0 ≤ bootstrapMultiExpect
      (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2) :=
    (bootstrapMultiExpect_const 0).symm.le.trans
      (bootstrapMultiExpect_mono fun _ ↦ sq_nonneg _)
  have hle_bs := bootstrapMultiExpect_shiftDelta_sq_le hn hK F x
  have hbs_bound : bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2) ≤
      8 * A ^ 2 + 8 * B ^ 2 * S ^ 8 :=
    (bootstrapSingleExpect_mono hsq_k).trans_eq
      (bootstrapSingleExpect_const hn (8 * A ^ 2 + 8 * B ^ 2 * S ^ 8))
  rw [abs_of_nonneg hnonneg]
  calc bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2)
      ≤ (K : ℝ)⁻¹ * bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2) := hle_bs
    _ ≤ (K : ℝ)⁻¹ * (8 * A ^ 2 + 8 * B ^ 2 * S ^ 8) :=
        mul_le_mul_of_nonneg_left hbs_bound (by positivity)
    _ = (K : ℝ)⁻¹ * (8 * A ^ 2) + (K : ℝ)⁻¹ * (8 * B ^ 2) * S ^ 8 := by ring

/-- Exact MSE difference identity for the shifting debiasing estimator for $n \ge 1$ and $K \ge 1$:
$\mathbb{E}[(F(\bar{\mathbf{x}}) + \hat{c} - F(\mathbf{x}^*))^2] -
\mathbb{E}[(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2] =
\mathbb{E}[\bar{c}^2] + \mathbb{E}[\delta^2] +
2 \mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$. -/
theorem jointExpect_shiftDebiasedEstimate_sub_sq {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    jointExpect μ
        (fun x (k : Fin K → Fin n → Fin n) ↦
          (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) -
      (∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n) =
    (∫ x, (expectedShiftC F x) ^ 2 ∂sampleLaw μ n) +
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (shiftDelta F x k) ^ 2) +
      2 * (∫ x, expectedShiftC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n) := by
  have hcond : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦
            (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) =
        (F (sampleAvg x) - F (xStar μ)) ^ 2 + (expectedShiftC F x) ^ 2 +
          2 * (expectedShiftC F x * (F (sampleAvg x) - F (xStar μ))) +
          bootstrapMultiExpect
            (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2) := fun x ↦ by
    let D : ℝ := F (sampleAvg x) - F (xStar μ)
    let c : ℝ := expectedShiftC F x
    have hexp : (fun k : Fin K → Fin n → Fin n ↦
        (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) =
        fun k ↦ (D ^ 2 + c ^ 2 + 2 * (c * D)) +
          ((shiftDelta F x k) ^ 2 + 2 * (D + c) * shiftDelta F x k) := by
      funext k
      rw [shiftDebiasedEstimate_def, empiricalShiftC_eq_expectedShiftC_add_shiftDelta]
      dsimp only [D, c]
      ring
    rw [hexp, bootstrapMultiExpect_add, bootstrapMultiExpect_const, bootstrapMultiExpect_add,
      bootstrapMultiExpect_const_mul, bootstrapMultiExpect_shiftDelta_eq_zero hK, mul_zero,
      add_zero]
  have h1 := integrable_F_sampleAvg_sub_xStar_sq_upTo8 (n := n) μ hμ hF
  have h2 := integrable_expectedShiftC_sq (n := n) hn μ hμ hF
  have h3 := (integrable_expectedShiftC_mul_sub (n := n) hn μ hμ hF).const_mul 2
  have h4 := integrable_bootstrapMultiExpect_shiftDelta_sq hn hK μ hμ hF
  rw [jointExpect_def, jointExpect_def]
  simp_rw [hcond]
  rw [integral_add_fn (integrable_add_fn (integrable_add_fn h1 h2) h3) h4,
    integral_add_fn (integrable_add_fn h1 h2) h3, integral_add_fn h1 h2, integral_const_mul]
  ring


end Papers.arxiv_2208_07996
