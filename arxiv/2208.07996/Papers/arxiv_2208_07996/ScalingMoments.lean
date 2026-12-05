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

public import Papers.arxiv_2208_07996.SampleMoments

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scaling Fluctuations and Functional Moment Bounds

This module formalizes the scaling bootstrap resampling fluctuations $s_1$ and $s_2$, their
conditional unbiasedness, polynomial growth and integrability properties of plug-in and bootstrap
functional values $F(\bar{\mathbf{x}})$ and $F(\tilde{\mathbf{x}})$, and moment bounds of all
orders for $F(\bar{\mathbf{x}})$, $F(\tilde{\mathbf{x}})$, $s_1$, and $s_2$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scalingS1`, `Papers.arxiv_2208_07996.scalingS2`,
  `Papers.arxiv_2208_07996.bootstrapMultiExpect_scalingS1_eq_zero`,
  `Papers.arxiv_2208_07996.bootstrapMultiExpect_scalingS2_eq_zero`:
  scaling bootstrap resampling fluctuations $s_1, s_2$ and their conditional unbiasedness.
- `Papers.arxiv_2208_07996.integrable_F_sampleAvg_pow`,
  `Papers.arxiv_2208_07996.integrable_bootstrapSingleExpect_F_pow`,
  `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_abs_scalingS1_pow`,
  `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_abs_scalingS2_pow`:
  integrability under `sampleLaw μ n` of powers of $F(\bar{\mathbf{x}})$, conditional bootstrap
  moments of $F(\tilde{\mathbf{x}})$, and conditional bootstrap moments of $s_1, s_2$.
- `Papers.arxiv_2208_07996.sample_and_bootstrap_F_moments_bound`:
  $O(1)$ moment bounds for $F(\bar{\mathbf{x}})$ and $F(\tilde{\mathbf{x}})$.
- `Papers.arxiv_2208_07996.bootstrap_s1_s2_moments_bound`:
  $O((Kn)^{-l/2})$ joint moment bounds for $s_1$ and $s_2$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:s_def}` (§7.2): `scalingS1`, `scalingS1_def`, `scalingS2`, `scalingS2_def`,
  `bootstrapMultiExpect_scalingS1_eq_zero`, `bootstrapMultiExpect_scalingS2_eq_zero`.
- `\label{lm:s}` (§7.3, Lemma 10): `bootstrap_s1_s2_moments_bound`.
- `\label{lm:F_moments}` (§7.3, Lemma 11): `sample_and_bootstrap_F_moments_bound`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Elementary Polynomial Inequalities -/

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma norm_le_add_norm_sub {E : Type*} [SeminormedAddCommGroup E] (z x₀ : E) :
    ‖z‖ ≤ ‖x₀‖ + ‖z - x₀‖ := by
  have h := norm_add_le (z - x₀) x₀; rw [sub_add_cancel, add_comm] at h; exact h

private lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hab : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by linarith) hab k
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hle]; linarith [pow_nonneg hb k]
  rw [mul_pow] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma add_three_pow_le_four_pow_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (k : ℕ) : (a + b + c) ^ k ≤ (4 : ℝ) ^ k * (a ^ k + b ^ k + c ^ k) := by
  have h1 := add_pow_le_two_pow_mul_add_pow (add_nonneg ha hb) hc k
  have h2 := add_pow_le_two_pow_mul_add_pow ha hb k
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h4k : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hc0 : 0 ≤ c ^ k := pow_nonneg hc k
  have h3 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (a ^ k + b ^ k) + c ^ k) ≤
      (4 : ℝ) ^ k * (a ^ k + b ^ k + c ^ k) := by
    calc (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (a ^ k + b ^ k) + c ^ k)
        ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (a ^ k + b ^ k) + (2 : ℝ) ^ k * c ^ k) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (4 : ℝ) ^ k * (a ^ k + b ^ k + c ^ k) := by
          linear_combination (a ^ k + b ^ k + c ^ k) * h4k
  exact (h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).trans h3

private lemma pow_le_one_add_pow_of_le {u : ℝ} (hu : 0 ≤ u) {j m : ℕ} (hjm : j ≤ m) :
    u ^ j ≤ 1 + u ^ m := by
  rcases le_total u 1 with h1 | h1
  · have hj := pow_le_pow_left₀ hu h1 j; rw [one_pow] at hj; linarith [pow_nonneg hu m]
  · linarith [pow_le_pow_right₀ h1 hjm]

private lemma pow_mul_pow_le_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℕ) :
    u ^ a * v ^ b ≤ u ^ (a + b) + v ^ (a + b) := by
  rcases le_total u v with hle | hle
  · have h : u ^ a * v ^ b ≤ v ^ a * v ^ b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hle a) (pow_nonneg hv b)
    rw [← pow_add] at h; linarith [pow_nonneg hu (a + b)]
  · have h : u ^ a * v ^ b ≤ u ^ a * u ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hle b) (pow_nonneg hu a)
    rw [← pow_add] at h; linarith [pow_nonneg hv (a + b)]

private lemma rpow_div_two_mul_pow_le_one_add {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    {l k : ℕ} (hl : l ≤ 2 * k) :
    a ^ ((l : ℝ) / 2) * y ^ l ≤ 1 + a ^ k * y ^ (2 * k) := by
  have hle := pow_le_one_add_pow_of_le (mul_nonneg (Real.sqrt_nonneg a) hy) hl
  have h1 : (Real.sqrt a) ^ l = a ^ ((l : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_eq_div]
  have h2 : (Real.sqrt a) ^ (2 * k) = a ^ k := by rw [pow_mul, Real.sq_sqrt ha]
  rw [mul_pow, mul_pow, h1, h2] at hle; exact hle

private lemma le_mul_of_forall_pos_le_mul_add {A B M : ℝ} (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → A ≤ B * (M + ε)) : A ≤ B * M := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hB1 : 0 < B + 1 := by linarith
  have hε : 0 < δ / (B + 1) := div_pos hδ hB1
  have hlt : B * (δ / (B + 1)) < (B + 1) * (δ / (B + 1)) :=
    mul_lt_mul_of_pos_right (by linarith) hε
  rw [mul_div_cancel₀ _ hB1.ne'] at hlt; linarith [h (δ / (B + 1)) hε]

/-! ### Section 2: Scaling Fluctuations $s_1, s_2$ and Conditional Unbiasedness -/

/-- First scaling bootstrap resampling fluctuation
$s_1 = \frac{1}{K} \sum_{r=1}^K F(\tilde{\mathbf{x}}_r) -
\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})]$. -/
noncomputable def scalingS1 {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)) -
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))

/-- Defining formula for `scalingS1`. -/
lemma scalingS1_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scalingS1 F x k =
      (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)) -
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)) :=
  by rfl

/-- Continuity of `x ↦ scalingS1 F x k` for a continuous function $F$ and fixed $K$-resample
selection $k$. -/
theorem continuous_scalingS1 {d n K : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (k : Fin K → Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scalingS1 F x k) := by
  simp_rw [scalingS1_def]
  have hbm : ∀ r : Fin K,
      Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ bootstrapMean x (k r)) :=
    fun r ↦ continuous_bootstrapMean (k r)
  have h1 : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r))) := by fun_prop
  have h2 : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) :=
    continuous_bootstrapSingleExpect fun k₀ ↦ hF.comp (continuous_bootstrapMean k₀)
  exact h1.sub h2

/-- Second scaling bootstrap resampling fluctuation
$s_2 = \frac{1}{K} \sum_{r=1}^K F(\tilde{\mathbf{x}}_r)^2 -
\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2]$. -/
noncomputable def scalingS2 {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  (K : ℝ)⁻¹ * ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 -
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)

/-- Defining formula for `scalingS2`. -/
lemma scalingS2_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scalingS2 F x k =
      (K : ℝ)⁻¹ * ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 -
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) :=
  by rfl

/-- Continuity of `x ↦ scalingS2 F x k` for a continuous function $F$ and fixed $K$-resample
selection $k$. -/
theorem continuous_scalingS2 {d n K : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (k : Fin K → Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scalingS2 F x k) :=
  continuous_scalingS1 (F := fun z ↦ (F z) ^ 2) (hF.pow 2) k

/-- For $K \ge 1$, the conditional bootstrap expectation of `scalingS1` is zero:
$\mathbb{E}_{\tilde{\mathbf{x}}}[s_1] = 0$. -/
theorem bootstrapMultiExpect_scalingS1_eq_zero {d n K : ℕ} (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapMultiExpect (scalingS1 (K := K) F x) = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change bootstrapMultiExpect (fun k ↦ scalingS1 F x k) = 0
  simp_rw [scalingS1_def]
  rw [bootstrapMultiExpect_sub, bootstrapMultiExpect_const_mul, bootstrapMultiExpect_sum,
    bootstrapMultiExpect_const]
  simp_rw [bootstrapMultiExpect_eval (g := fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hK0, one_mul, sub_self]

/-- For $K \ge 1$, the conditional bootstrap expectation of `scalingS2` is zero:
$\mathbb{E}_{\tilde{\mathbf{x}}}[s_2] = 0$. -/
theorem bootstrapMultiExpect_scalingS2_eq_zero {d n K : ℕ} (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapMultiExpect (scalingS2 (K := K) F x) = 0 :=
  bootstrapMultiExpect_scalingS1_eq_zero hK (fun z ↦ (F z) ^ 2) x

/-! ### Section 3: Polynomial Growth and Integrability Bounds for $F$ and $s_1, s_2$ -/

/-- Polynomial Lipschitz increment bound under `HasBoundedFourthDeriv`: for any anchor
$\mathbf{x}_0 \in \mathbb{R}^d$, there exists $C \ge 0$ such that
$|F(\mathbf{y}) - F(\mathbf{x})| \le C (1 + \|\mathbf{x} - \mathbf{x}_0\|^3 +
\|\mathbf{y} - \mathbf{x}\|^3)\|\mathbf{y} - \mathbf{x}\|$ for all
$\mathbf{x}, \mathbf{y} \in \mathbb{R}^d$. -/
theorem exists_abs_sub_le_of_hasBoundedFourthDeriv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ x y : EuclideanSpace ℝ (Fin d),
      |F y - F x| ≤ C * (1 + ‖x - x₀‖ ^ 3 + ‖y - x‖ ^ 3) * ‖y - x‖ := by
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hF_diff, M, hM0, hM⟩
  let D1 : ℝ := ‖iteratedFDeriv ℝ 1 F x₀‖
  let D2 : ℝ := ‖iteratedFDeriv ℝ 2 F x₀‖
  let D3 : ℝ := ‖iteratedFDeriv ℝ 3 F x₀‖
  let C₀ : ℝ := D1 + D2 + D3 + M + 1
  have hC0_pos : 0 ≤ C₀ := by dsimp [C₀, D1, D2, D3]; positivity
  refine ⟨72 * C₀, by positivity, fun x y ↦ ?_⟩
  let R : ℝ := ‖x - x₀‖ + ‖y - x₀‖
  have hR0 : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x₀ R
  have hconv : Convex ℝ B := convex_closedBall x₀ R
  have hx₀B : x₀ ∈ B := Metric.mem_closedBall_self hR0
  have hxB : x ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]; dsimp [R]; linarith [norm_nonneg (y - x₀)]
  have hyB : y ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]; dsimp [R]; linarith [norm_nonneg (x - x₀)]
  have hdiff3 : Differentiable ℝ (iteratedFDeriv ℝ 3 F) :=
    hF_diff.differentiable_iteratedFDeriv (by norm_num)
  have hdiff2 : Differentiable ℝ (iteratedFDeriv ℝ 2 F) :=
    hF_diff.differentiable_iteratedFDeriv (by norm_num)
  have hdiff1 : Differentiable ℝ (iteratedFDeriv ℝ 1 F) :=
    hF_diff.differentiable_iteratedFDeriv (by norm_num)
  have hdiff0 : Differentiable ℝ F := hF_diff.differentiable (by norm_num)
  have hD3_bound : ∀ z ∈ B, ‖iteratedFDeriv ℝ 3 F z‖ ≤ D3 + M * R := by
    intro z hz
    have hnorm_z : ‖z - x₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsub := hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff3 w)
      (fun w _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM w) hx₀B hz
    have htri := norm_le_add_norm_sub (iteratedFDeriv ℝ 3 F z) (iteratedFDeriv ℝ 3 F x₀)
    dsimp [D3]; exact htri.trans (by nlinarith)
  have hD2_bound : ∀ z ∈ B, ‖iteratedFDeriv ℝ 2 F z‖ ≤ D2 + (D3 + M * R) * R := by
    intro z hz
    have hnorm_z : ‖z - x₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsub := hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff2 w)
      (fun w hw ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hD3_bound w hw) hx₀B hz
    have htri := norm_le_add_norm_sub (iteratedFDeriv ℝ 2 F z) (iteratedFDeriv ℝ 2 F x₀)
    have hD3R : 0 ≤ D3 + M * R := by dsimp [D3]; positivity
    dsimp [D2]; exact htri.trans (by nlinarith)
  have hD1_bound : ∀ z ∈ B, ‖fderiv ℝ F z‖ ≤ D1 + (D2 + (D3 + M * R) * R) * R := by
    intro z hz
    have hnorm_z : ‖z - x₀‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsub := hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff1 w)
      (fun w hw ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hD2_bound w hw) hx₀B hz
    have htri := norm_le_add_norm_sub (iteratedFDeriv ℝ 1 F z) (iteratedFDeriv ℝ 1 F x₀)
    have hD2R : 0 ≤ D2 + (D3 + M * R) * R := by dsimp [D2, D3]; positivity
    rw [← norm_iteratedFDeriv_one]; dsimp [D1]; exact htri.trans (by nlinarith)
  have hF_sub := hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff0 w)
    hD1_bound hxB hyB
  rw [Real.norm_eq_abs] at hF_sub
  have hR1 : R ≤ 1 + R ^ 3 := by
    simpa only [pow_one] using pow_le_one_add_pow_of_le hR0 (by omega : 1 ≤ 3)
  have hR2 : R ^ 2 ≤ 1 + R ^ 3 := pow_le_one_add_pow_of_le hR0 (by omega : 2 ≤ 3)
  have hpoly : D1 + (D2 + (D3 + M * R) * R) * R ≤ C₀ * (1 + R ^ 3) := by
    have hD1 : 0 ≤ D1 := norm_nonneg _
    have hD2 : 0 ≤ D2 := norm_nonneg _
    have hD3 : 0 ≤ D3 := norm_nonneg _
    have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR0 3
    dsimp [C₀]; nlinarith
  have hR_le : R ≤ 2 * ‖x - x₀‖ + ‖y - x‖ := by
    have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - x₀)
    dsimp [R]; linarith
  have hR3_le : 1 + R ^ 3 ≤ 72 * (1 + ‖x - x₀‖ ^ 3 + ‖y - x‖ ^ 3) := by
    have h1 : R ^ 3 ≤ (2 * ‖x - x₀‖ + ‖y - x‖) ^ 3 := pow_le_pow_left₀ hR0 hR_le 3
    have h2 := add_pow_le_two_pow_mul_add_pow (by positivity : 0 ≤ 2 * ‖x - x₀‖)
      (norm_nonneg (y - x)) 3
    rw [mul_pow] at h2
    linarith [pow_nonneg (norm_nonneg (x - x₀)) 3, pow_nonneg (norm_nonneg (y - x)) 3]
  have hcoeff_le : D1 + (D2 + (D3 + M * R) * R) * R ≤
      72 * C₀ * (1 + ‖x - x₀‖ ^ 3 + ‖y - x‖ ^ 3) := by
    calc D1 + (D2 + (D3 + M * R) * R) * R ≤ C₀ * (1 + R ^ 3) := hpoly
      _ ≤ C₀ * (72 * (1 + ‖x - x₀‖ ^ 3 + ‖y - x‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left hR3_le hC0_pos
      _ = 72 * C₀ * (1 + ‖x - x₀‖ ^ 3 + ‖y - x‖ ^ 3) := by ring
  exact hF_sub.trans (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))

/-- Quartic growth bound under `HasBoundedFourthDeriv`: for any anchor
$\mathbf{x}_0 \in \mathbb{R}^d$, there exists $C \ge 0$ such that
$|F(\mathbf{y})| \le C (1 + \|\mathbf{y} - \mathbf{x}_0\|^4)$ for all
$\mathbf{y} \in \mathbb{R}^d$. -/
theorem exists_abs_le_of_hasBoundedFourthDeriv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d),
      |F y| ≤ C * (1 + ‖y - x₀‖ ^ 4) := by
  obtain ⟨C₁, hC1_nonneg, hC1⟩ := exists_abs_sub_le_of_hasBoundedFourthDeriv hF x₀
  let C : ℝ := |F x₀| + 2 * C₁
  refine ⟨C, by dsimp [C]; positivity, fun y ↦ ?_⟩
  have hsub := hC1 x₀ y
  rw [sub_self, norm_zero, zero_pow (by omega : 3 ≠ 0), add_zero] at hsub
  have hu1 : ‖y - x₀‖ ≤ 1 + ‖y - x₀‖ ^ 4 := by
    simpa only [pow_one] using pow_le_one_add_pow_of_le (norm_nonneg _) (by omega : 1 ≤ 4)
  have hexp : C₁ * (1 + ‖y - x₀‖ ^ 3) * ‖y - x₀‖ = C₁ * ‖y - x₀‖ + C₁ * ‖y - x₀‖ ^ 4 := by
    ring
  have htri : |F y| ≤ |F x₀| + |F y - F x₀| := by
    simpa only [Real.norm_eq_abs] using norm_le_add_norm_sub (F y) (F x₀)
  have h40 : 0 ≤ ‖y - x₀‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
  have hFx0 : 0 ≤ |F x₀| := abs_nonneg _
  dsimp [C]; nlinarith

/-- Polynomial Lipschitz increment bound for $F^2$ under `HasBoundedFourthDeriv`: for any
anchor $\mathbf{x}_0 \in \mathbb{R}^d$, there exists $C \ge 0$ such that
$|F(\mathbf{y})^2 - F(\mathbf{x})^2| \le C (1 + \|\mathbf{x} - \mathbf{x}_0\|^7 +
\|\mathbf{y} - \mathbf{x}\|^7)\|\mathbf{y} - \mathbf{x}\|$ for all
$\mathbf{x}, \mathbf{y} \in \mathbb{R}^d$. -/
theorem exists_sq_sub_sq_le_of_hasBoundedFourthDeriv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ x y : EuclideanSpace ℝ (Fin d),
      |(F y) ^ 2 - (F x) ^ 2| ≤ C * (1 + ‖x - x₀‖ ^ 7 + ‖y - x‖ ^ 7) * ‖y - x‖ := by
  obtain ⟨C₁, hC1_nonneg, hC1⟩ := exists_abs_sub_le_of_hasBoundedFourthDeriv hF x₀
  obtain ⟨C₂, hC2_nonneg, hC2⟩ := exists_abs_le_of_hasBoundedFourthDeriv hF x₀
  let C : ℝ := 15 * (C₂ + C₁) * C₁
  refine ⟨C, by dsimp [C]; positivity, fun x y ↦ ?_⟩
  let u : ℝ := ‖x - x₀‖
  let v : ℝ := ‖y - x‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have hdiff : |F y - F x| ≤ C₁ * (1 + u ^ 3 + v ^ 3) * v := hC1 x y
  have hsum : |F y + F x| ≤ 3 * (C₂ + C₁) * (1 + u ^ 4 + v ^ 4) := by
    have htri : |F y + F x| ≤ 2 * |F x| + |F y - F x| := by
      have : F y + F x = 2 * F x + (F y - F x) := by ring
      rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos zero_lt_two]
    have hFx : |F x| ≤ C₂ * (1 + u ^ 4) := hC2 x
    have hv1 : v ≤ 1 + v ^ 4 := by
      simpa only [pow_one] using pow_le_one_add_pow_of_le hv0 (by omega : 1 ≤ 4)
    have huv : u ^ 3 * v ≤ u ^ 4 + v ^ 4 := by
      simpa only [pow_one] using pow_mul_pow_le_add_pow hu0 hv0 3 1
    have hv4 : v ^ 3 * v = v ^ 4 := by ring
    have hu40 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    have hv40 : 0 ≤ v ^ 4 := pow_nonneg hv0 4
    nlinarith
  have hprod_poly : (1 + u ^ 4 + v ^ 4) * (1 + u ^ 3 + v ^ 3) ≤ 5 * (1 + u ^ 7 + v ^ 7) := by
    have hu3 := pow_le_one_add_pow_of_le hu0 (by omega : 3 ≤ 7)
    have hu4 := pow_le_one_add_pow_of_le hu0 (by omega : 4 ≤ 7)
    have hv3 := pow_le_one_add_pow_of_le hv0 (by omega : 3 ≤ 7)
    have hv4 := pow_le_one_add_pow_of_le hv0 (by omega : 4 ≤ 7)
    have hu4v3 : u ^ 4 * v ^ 3 ≤ u ^ 7 + v ^ 7 := pow_mul_pow_le_add_pow hu0 hv0 4 3
    have hv4u3 : v ^ 4 * u ^ 3 ≤ v ^ 7 + u ^ 7 := pow_mul_pow_le_add_pow hv0 hu0 4 3
    have hexp : (1 + u ^ 4 + v ^ 4) * (1 + u ^ 3 + v ^ 3) =
        1 + u ^ 3 + v ^ 3 + u ^ 4 + u ^ 7 + u ^ 4 * v ^ 3 + v ^ 4 + v ^ 4 * u ^ 3 + v ^ 7 := by
      ring
    rw [hexp]; linarith
  have hsq : |(F y) ^ 2 - (F x) ^ 2| = |F y + F x| * |F y - F x| := by
    rw [← abs_mul]; congr 1; ring
  rw [hsq]
  calc |F y + F x| * |F y - F x|
      ≤ (3 * (C₂ + C₁) * (1 + u ^ 4 + v ^ 4)) * (C₁ * (1 + u ^ 3 + v ^ 3) * v) :=
        mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
    _ = 3 * (C₂ + C₁) * C₁ * ((1 + u ^ 4 + v ^ 4) * (1 + u ^ 3 + v ^ 3)) * v := by ring
    _ ≤ 3 * (C₂ + C₁) * C₁ * (5 * (1 + u ^ 7 + v ^ 7)) * v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_poly (by positivity)) hv0
    _ = C * (1 + u ^ 7 + v ^ 7) * v := by dsimp [C]; ring

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ |F (sampleAvg x)| ^ r` is integrable under `sampleLaw μ n` for every $r : \mathbb{N}$. -/
theorem integrable_abs_F_sampleAvg_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |F (sampleAvg x)| ^ r)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_F, hCF_nonneg, hCF⟩ := exists_abs_le_of_hasBoundedFourthDeriv hF (xStar μ)
  have hint_avg :=
    integrable_norm_sampleAvg_sub_xStar_pow (n := n) (hμ.integrable_norm_sub_xStar_pow (4 * r))
      le_rfl
  refine ((integrable_add_fn (integrable_const (1 : ℝ)) hint_avg).const_mul
      ((2 * C_F) ^ r)).mono'
    (((hF_cont.comp continuous_sampleAvg).abs).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r)]
  calc |F (sampleAvg x)| ^ r
      ≤ (C_F * (1 + ‖sampleAvg x - xStar μ‖ ^ 4)) ^ r :=
        pow_le_pow_left₀ (abs_nonneg _) (hCF (sampleAvg x)) r
    _ = C_F ^ r * (1 + ‖sampleAvg x - xStar μ‖ ^ 4) ^ r := mul_pow _ _ _
    _ ≤ C_F ^ r * ((2 : ℝ) ^ r * (1 ^ r + (‖sampleAvg x - xStar μ‖ ^ 4) ^ r)) :=
        mul_le_mul_of_nonneg_left
          (add_pow_le_two_pow_mul_add_pow zero_le_one (pow_nonneg (norm_nonneg _) 4) r)
          (pow_nonneg hCF_nonneg r)
    _ = (2 * C_F) ^ r * (1 + ‖sampleAvg x - xStar μ‖ ^ (4 * r)) := by
        rw [one_pow, ← pow_mul, ← mul_assoc, ← mul_pow, mul_comm 2 C_F]

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ (F (sampleAvg x)) ^ r` is integrable under `sampleLaw μ n` for every $r : \mathbb{N}$. -/
theorem integrable_F_sampleAvg_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (F (sampleAvg x)) ^ r)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  refine (integrable_abs_F_sampleAvg_pow hF hμ r).mono'
    (((hF_cont.comp continuous_sampleAvg)).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ F (sampleAvg x)` is integrable under `sampleLaw μ n`. -/
theorem integrable_F_sampleAvg {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ F (sampleAvg x))
      (sampleLaw μ n) := by
  simpa only [pow_one] using integrable_F_sampleAvg_pow (n := n) hF hμ 1

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`, for every fixed
resample selection $k_0$, `x ↦ |F (bootstrapMean x k₀)| ^ r` is integrable under
`sampleLaw μ n`. -/
theorem integrable_abs_F_bootstrapMean_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (k₀ : Fin n → Fin n) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |F (bootstrapMean x k₀)| ^ r)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_F, hCF_nonneg, hCF⟩ := exists_abs_le_of_hasBoundedFourthDeriv hF (xStar μ)
  have hint_bm : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖bootstrapMean x k₀ - xStar μ‖ ^ (4 * r))
      (sampleLaw μ n) := by
    refine integrable_of_le_const_add_sum_norm (hμ.integrable_norm_sub_xStar_pow (4 * r))
      (((continuous_bootstrapMean k₀).sub continuous_const).norm.pow (4 * r))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg (xStar μ)))
      (by norm_num : (0 : ℝ) ≤ 3) le_rfl fun x ↦ ?_
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) (4 * r))]
    have htri : ‖bootstrapMean x k₀ - xStar μ‖ ≤
        ‖bootstrapMean x k₀ - sampleAvg x‖ + ‖sampleAvg x - xStar μ‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (bootstrapMean x k₀ - sampleAvg x) (sampleAvg x - xStar μ)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by linarith [norm_bootstrapMean_sub_sampleAvg_le_sum μ x k₀,
        norm_sampleAvg_sub_xStar_le_sum μ x]) (4 * r)
  refine ((integrable_add_fn (integrable_const (1 : ℝ)) hint_bm).const_mul
      ((2 * C_F) ^ r)).mono'
    (((hF_cont.comp (continuous_bootstrapMean k₀)).abs).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r)]
  calc |F (bootstrapMean x k₀)| ^ r
      ≤ (C_F * (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 4)) ^ r :=
        pow_le_pow_left₀ (abs_nonneg _) (hCF (bootstrapMean x k₀)) r
    _ = C_F ^ r * (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 4) ^ r := mul_pow _ _ _
    _ ≤ C_F ^ r * ((2 : ℝ) ^ r * (1 ^ r + (‖bootstrapMean x k₀ - xStar μ‖ ^ 4) ^ r)) :=
        mul_le_mul_of_nonneg_left
          (add_pow_le_two_pow_mul_add_pow zero_le_one (pow_nonneg (norm_nonneg _) 4) r)
          (pow_nonneg hCF_nonneg r)
    _ = (2 * C_F) ^ r * (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ (4 * r)) := by
        rw [one_pow, ← pow_mul, ← mul_assoc, ← mul_pow, mul_comm 2 C_F]

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapSingleExpect (fun k₀ ↦ |F (bootstrapMean x k₀)| ^ r)` is integrable under
`sampleLaw μ n` for every $r : \mathbb{N}$. -/
theorem integrable_bootstrapSingleExpect_abs_F_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |F (bootstrapMean x k₀)| ^ r))
      (sampleLaw μ n) := by
  simp_rw [bootstrapSingleExpect_def]
  exact (integrable_finsetSum Finset.univ fun k₀ _ ↦
    integrable_abs_F_bootstrapMean_pow hF hμ k₀ r).const_mul _

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapSingleExpect (fun k₀ ↦ (F (bootstrapMean x k₀)) ^ r)` is integrable under
`sampleLaw μ n` for every $r : \mathbb{N}$. -/
theorem integrable_bootstrapSingleExpect_F_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ r))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  simp_rw [bootstrapSingleExpect_def]
  refine (integrable_finsetSum Finset.univ fun k₀ _ ↦ ?_).const_mul _
  refine (integrable_abs_F_bootstrapMean_pow hF hμ k₀ r).mono'
    (((hF_cont.comp (continuous_bootstrapMean k₀))).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapSingleExpect (fun k₀ ↦ F (bootstrapMean x k₀))` is integrable under
`sampleLaw μ n`. -/
theorem integrable_bootstrapSingleExpect_F {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)))
      (sampleLaw μ n) := by
  simpa only [pow_one] using integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 1

private lemma abs_finsetSum_pow_le_card_pow_mul_sum_abs_pow {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    |∑ i ∈ s, u i| ^ r ≤ (s.card : ℝ) ^ r * ∑ i ∈ s, |u i| ^ r := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [zero_pow (by omega : r ≠ 0)]
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ |u i|) hs
    have hsum_le : |∑ i ∈ s, u i| ≤ (s.card : ℝ) * |u i₀| := by
      calc |∑ i ∈ s, u i| ≤ ∑ i ∈ s, |u i| := Finset.abs_sum_le_sum_abs u s
        _ ≤ ∑ _i ∈ s, |u i₀| := Finset.sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ) * |u i₀| := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_le := pow_le_pow_left₀ (abs_nonneg _) hsum_le r
    have hsingle := Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (u i)) r) hi₀
    rw [mul_pow] at hpow_le
    exact hpow_le.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))

private lemma integrable_abs_scalingS1_pow_of_integrable {d n K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Continuous G) (r : ℕ)
    (hint : ∀ k₀ : Fin n → Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |G (bootstrapMean x k₀)| ^ r)
        (sampleLaw μ n))
    (k : Fin K → Fin n → Fin n) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |scalingS1 G x k| ^ r)
      (sampleLaw μ n) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · let N : ℝ := (Fintype.card (Fin n → Fin n) : ℝ)
    have hint_part1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((K : ℝ)⁻¹) ^ r * ((K : ℝ) ^ r * ∑ j : Fin K, |G (bootstrapMean x (k j))| ^ r))
        (sampleLaw μ n) :=
      ((integrable_finsetSum Finset.univ fun j _ ↦ hint (k j)).const_mul _).const_mul _
    have hint_part2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (N⁻¹) ^ r * (N ^ r * ∑ k₀ : Fin n → Fin n, |G (bootstrapMean x k₀)| ^ r))
        (sampleLaw μ n) :=
      ((integrable_finsetSum Finset.univ fun k₀ _ ↦ hint k₀).const_mul _).const_mul _
    refine ((integrable_add_fn hint_part1 hint_part2).const_mul ((2 : ℝ) ^ r)).mono'
      (((continuous_scalingS1 hG k).abs).pow r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r)]
    let A : ℝ := |(K : ℝ)⁻¹ * ∑ j : Fin K, G (bootstrapMean x (k j))|
    let B : ℝ := |bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ G (bootstrapMean x k₀))|
    have htri : |scalingS1 G x k| ≤ A + B := by rw [scalingS1_def]; exact abs_sub _ _
    have hA_pow : A ^ r ≤
        ((K : ℝ)⁻¹) ^ r * ((K : ℝ) ^ r * ∑ j : Fin K, |G (bootstrapMean x (k j))| ^ r) := by
      dsimp [A]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ)⁻¹), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [Finset.card_univ, Fintype.card_fin] using
        abs_finsetSum_pow_le_card_pow_mul_sum_abs_pow Finset.univ
          (fun j : Fin K ↦ G (bootstrapMean x (k j))) hrpos
    have hB_pow : B ^ r ≤
        (N⁻¹) ^ r * (N ^ r * ∑ k₀ : Fin n → Fin n, |G (bootstrapMean x k₀)| ^ r) := by
      dsimp [B, N]
      rw [bootstrapSingleExpect_def, abs_mul, abs_of_nonneg (by positivity), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [Finset.card_univ] using
        abs_finsetSum_pow_le_card_pow_mul_sum_abs_pow Finset.univ
          (fun k₀ : Fin n → Fin n ↦ G (bootstrapMean x k₀)) hrpos
    have h1 := (pow_le_pow_left₀ (abs_nonneg _) htri r).trans
      (add_pow_le_two_pow_mul_add_pow (abs_nonneg _) (abs_nonneg _) r)
    have : 0 ≤ (2 : ℝ) ^ r := by positivity
    nlinarith

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapMultiExpect (fun k ↦ |scalingS1 F x k| ^ r)` is integrable under `sampleLaw μ n`
for every $r : \mathbb{N}$. -/
theorem integrable_bootstrapMultiExpect_abs_scalingS1_pow {d n K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |scalingS1 F x k| ^ r))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  simp_rw [bootstrapMultiExpect_def]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_abs_scalingS1_pow_of_integrable hF_cont r
      (fun k₀ ↦ integrable_abs_F_bootstrapMean_pow hF hμ k₀ r) k).const_mul _

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapMultiExpect (fun k ↦ (scalingS1 F x k) ^ r)` is integrable under `sampleLaw μ n`
for every $r : \mathbb{N}$. -/
theorem integrable_bootstrapMultiExpect_scalingS1_pow {d n K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ r))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  simp_rw [bootstrapMultiExpect_def]
  refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul _
  refine (integrable_abs_scalingS1_pow_of_integrable hF_cont r
    (fun k₀ ↦ integrable_abs_F_bootstrapMean_pow hF hμ k₀ r) k).mono'
    (((continuous_scalingS1 hF_cont k)).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapMultiExpect (fun k ↦ |scalingS2 F x k| ^ r)` is integrable under `sampleLaw μ n`
for every $r : \mathbb{N}$. -/
theorem integrable_bootstrapMultiExpect_abs_scalingS2_pow {d n K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |scalingS2 F x k| ^ r))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  have hint_sq : ∀ k₀ : Fin n → Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        |(F (bootstrapMean x k₀)) ^ 2| ^ r) (sampleLaw μ n) := fun k₀ ↦ by
    have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |(F (bootstrapMean x k₀)) ^ 2| ^ r) =
        fun x ↦ |F (bootstrapMean x k₀)| ^ (2 * r) := by
      funext x; rw [abs_pow, ← pow_mul]
    rw [heq]; exact integrable_abs_F_bootstrapMean_pow hF hμ k₀ (2 * r)
  simp_rw [bootstrapMultiExpect_def]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_abs_scalingS1_pow_of_integrable (G := fun z ↦ (F z) ^ 2)
      (hF_cont.pow 2) r hint_sq k).const_mul _

/-- Under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
`x ↦ bootstrapMultiExpect (fun k ↦ (scalingS2 F x k) ^ r)` is integrable under `sampleLaw μ n`
for every $r : \mathbb{N}$. -/
theorem integrable_bootstrapMultiExpect_scalingS2_pow {d n K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (r : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ r))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  have hint_sq : ∀ k₀ : Fin n → Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        |(F (bootstrapMean x k₀)) ^ 2| ^ r) (sampleLaw μ n) := fun k₀ ↦ by
    have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |(F (bootstrapMean x k₀)) ^ 2| ^ r) =
        fun x ↦ |F (bootstrapMean x k₀)| ^ (2 * r) := by
      funext x; rw [abs_pow, ← pow_mul]
    rw [heq]; exact integrable_abs_F_bootstrapMean_pow hF hμ k₀ (2 * r)
  simp_rw [bootstrapMultiExpect_def]
  refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul _
  refine (integrable_abs_scalingS1_pow_of_integrable (G := fun z ↦ (F z) ^ 2)
    (hF_cont.pow 2) r hint_sq k).mono'
    (((continuous_scalingS2 hF_cont k)).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact le_rfl

/-- Moment bounds for the plug-in and bootstrap functional values $F(\bar{\mathbf{x}})$ and
$F(\tilde{\mathbf{x}})$: under `HasBoundedFourthDeriv F` and
`HasFiniteMomentsAllOrders μ`, for every $l \ge 1$ there exists $C \ge 0$ independent of $n$ such
that $\mathbb{E}|F(\bar{\mathbf{x}})|^l \le C$ and $\mathbb{E}|F(\tilde{\mathbf{x}})|^l \le C$ for
all $n \ge 1$. -/
theorem sample_and_bootstrap_F_moments_bound {d l : ℕ} (hl : 1 ≤ l)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      (∫ x, |F (sampleAvg x)| ^ l ∂sampleLaw μ n ≤ C) ∧
      (∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ |F (bootstrapMean x k₀)| ^ l) ∂sampleLaw μ n ≤ C) := by
  obtain ⟨C_F, hCF_nonneg, hCF⟩ := exists_abs_le_of_hasBoundedFourthDeriv hF (xStar μ)
  have h4l_pos : 1 ≤ 4 * l := by omega
  obtain ⟨C_avg, hCavg_nonneg, hCavg⟩ := moments_bound_allOrders (k := 4 * l) h4l_pos μ hμ
  obtain ⟨C_bs, hCbs_nonneg, hCbs⟩ :=
    bootstrap_diff_moments_bound_allOrders (k := 4 * l) h4l_pos μ hμ
  let K_F : ℝ := (2 * C_F) ^ l
  let C : ℝ := K_F * (1 + (2 : ℝ) ^ (4 * l) * (C_bs + C_avg))
  have hKF_nonneg : 0 ≤ K_F := by dsimp [K_F]; positivity
  have h1_le_2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * l) := one_le_pow₀ (by norm_num)
  have hpoint_F : ∀ z : EuclideanSpace ℝ (Fin d),
      |F z| ^ l ≤ K_F * (1 + ‖z - xStar μ‖ ^ (4 * l)) := by
    intro z
    calc |F z| ^ l ≤ (C_F * (1 + ‖z - xStar μ‖ ^ 4)) ^ l :=
          pow_le_pow_left₀ (abs_nonneg _) (hCF z) l
      _ = C_F ^ l * (1 + ‖z - xStar μ‖ ^ 4) ^ l := mul_pow _ _ _
      _ ≤ C_F ^ l * ((2 : ℝ) ^ l * (1 ^ l + (‖z - xStar μ‖ ^ 4) ^ l)) :=
          mul_le_mul_of_nonneg_left
            (add_pow_le_two_pow_mul_add_pow zero_le_one (pow_nonneg (norm_nonneg _) 4) l)
            (pow_nonneg hCF_nonneg l)
      _ = K_F * (1 + ‖z - xStar μ‖ ^ (4 * l)) := by
          dsimp [K_F]; rw [one_pow, ← pow_mul, ← mul_assoc, ← mul_pow, mul_comm 2 C_F]
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (((4 * l : ℕ) : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  have havg_4l_le : ∫ x, ‖sampleAvg x - xStar μ‖ ^ (4 * l) ∂sampleLaw μ n ≤ C_avg :=
    ((hCavg n hn ⟨0, by omega⟩).2.2).trans (div_le_self hCavg_nonneg hrpow_ge_one)
  have hbs_4l_le : ∫ x, bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (4 * l)) ∂sampleLaw μ n ≤
      C_bs := (hCbs n hn).trans (div_le_self hCbs_nonneg hrpow_ge_one)
  have hint_avg_4l :=
    integrable_norm_sampleAvg_sub_xStar_pow (n := n) (hμ.integrable_norm_sub_xStar_pow (4 * l))
      le_rfl
  have hint_bs_4l :=
    integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
      (hμ.integrable_norm_sub_xStar_pow (4 * l)) le_rfl
  constructor
  · have hint_dom_avg := (integrable_add_fn (integrable_const (1 : ℝ)) hint_avg_4l).const_mul K_F
    have hint_F_avg := integrable_abs_F_sampleAvg_pow (n := n) hF hμ l
    have hint_le := integral_mono hint_F_avg hint_dom_avg fun x ↦ hpoint_F (sampleAvg x)
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_avg_4l,
      integral_const, probReal_univ, one_smul] at hint_le
    have havg_le_2pow : C_avg ≤ (2 : ℝ) ^ (4 * l) * (C_bs + C_avg) := by nlinarith
    dsimp [C]; nlinarith
  · have hpt_bs : ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n),
        |F (bootstrapMean x k₀)| ^ l ≤
          K_F + K_F * (2 : ℝ) ^ (4 * l) * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (4 * l) +
            K_F * (2 : ℝ) ^ (4 * l) * ‖sampleAvg x - xStar μ‖ ^ (4 * l) := by
      intro x k₀
      have h1 := hpoint_F (bootstrapMean x k₀)
      have htri : ‖bootstrapMean x k₀ - xStar μ‖ ≤
          ‖bootstrapMean x k₀ - sampleAvg x‖ + ‖sampleAvg x - xStar μ‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (bootstrapMean x k₀ - sampleAvg x) (sampleAvg x - xStar μ)
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) htri (4 * l)).trans
        (add_pow_le_two_pow_mul_add_pow (norm_nonneg _) (norm_nonneg _) (4 * l))
      nlinarith
    have hpt_exp : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |F (bootstrapMean x k₀)| ^ l) ≤
          (K_F + K_F * (2 : ℝ) ^ (4 * l) *
            bootstrapSingleExpect
              (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (4 * l))) +
            K_F * (2 : ℝ) ^ (4 * l) * ‖sampleAvg x - xStar μ‖ ^ (4 * l) := by
      intro x
      have hmono := bootstrapSingleExpect_mono (hpt_bs x)
      rw [bootstrapSingleExpect_add, bootstrapSingleExpect_add,
        bootstrapSingleExpect_const hn, bootstrapSingleExpect_const_mul,
        bootstrapSingleExpect_const hn] at hmono
      exact hmono
    have hint_rhs1 := integrable_add_fn (integrable_const K_F)
      (hint_bs_4l.const_mul (K_F * (2 : ℝ) ^ (4 * l)))
    have hint_rhs2 := hint_avg_4l.const_mul (K_F * (2 : ℝ) ^ (4 * l))
    have hint_F_bs := integrable_bootstrapSingleExpect_abs_F_pow (n := n) hF hμ l
    have hint_le := integral_mono hint_F_bs (integrable_add_fn hint_rhs1 hint_rhs2) hpt_exp
    rw [integral_add hint_rhs1 hint_rhs2,
      integral_add (integrable_const K_F) (hint_bs_4l.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hint_le
    have : 0 ≤ K_F * (2 : ℝ) ^ (4 * l) := by positivity
    dsimp [C]; nlinarith

private lemma jointExpect_fluctuation_pow_le {d p l : ℕ} (hl : 1 ≤ l) (hp : 1 ≤ p)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG_cont : Continuous G) {C_G : ℝ} (hCG_nonneg : 0 ≤ C_G)
    (hG_lip : ∀ x y : EuclideanSpace ℝ (Fin d),
      |G y - G x| ≤ C_G * (1 + ‖x - xStar μ‖ ^ p + ‖y - x‖ ^ p) * ‖y - x‖) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → 1 ≤ K →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
        |(K : ℝ)⁻¹ * ∑ r : Fin K, G (bootstrapMean x (k r)) -
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ G (bootstrapMean x k₀))| ^ l) ≤
        C / ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) := by
  obtain ⟨B_avg, hBavg_nonneg, hBavg⟩ :=
    moments_bound_allOrders (k := 4 * l * p) (by nlinarith) μ hμ
  obtain ⟨B_bs1, hBbs1_nonneg, hBbs1⟩ :=
    bootstrap_diff_moments_bound_allOrders (k := 2 * l) (by omega) μ hμ
  obtain ⟨B_bs2, hBbs2_nonneg, hBbs2⟩ :=
    bootstrap_diff_moments_bound_allOrders (k := 4 * l) (by omega) μ hμ
  obtain ⟨B_bs3, hBbs3_nonneg, hBbs3⟩ :=
    bootstrap_diff_moments_bound_allOrders (k := 2 * l * (p + 1)) (by nlinarith) μ hμ
  let α_G : ℝ :=
    (2 : ℝ) ^ (2 * l) * (1 + (2 : ℝ) ^ (2 * l)) * ((4 : ℝ) ^ (2 * l) * C_G ^ (2 * l))
  let C_even : ℝ := sampleMeanMomentConst l * α_G * (B_bs1 + B_avg + B_bs2 + B_bs3)
  let C : ℝ := 1 + C_even
  have hαG_nonneg : 0 ≤ α_G := by dsimp [α_G]; positivity
  have hCeven_nonneg : 0 ≤ C_even := by
    dsimp [C_even]; have := sampleMeanMomentConst_nonneg l; positivity
  refine ⟨C, by dsimp [C]; positivity, fun n K hn hK ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKn0 : (0 : ℝ) < (K : ℝ) * (n : ℝ) := mul_pos hK0 hn0
  have hrpow_pos : (0 : ℝ) < ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) := Real.rpow_pos_of_pos hKn0 _
  let S (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
    (K : ℝ)⁻¹ * ∑ r : Fin K, G (bootstrapMean x (k r)) -
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ G (bootstrapMean x k₀))
  let Y (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
    G (bootstrapMean x k₀) -
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ G (bootstrapMean x k₁))
  let Ebs (r : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ r)
  let Eavg (r : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ := ‖sampleAvg x - xStar μ‖ ^ r
  have hmulti_le : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) *
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ l) ≤
      1 + (n : ℝ) ^ l * sampleMeanMomentConst l *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l)) := by
    intro x
    have hmono := bootstrapMultiExpect_mono fun k : Fin K → Fin n → Fin n ↦
      rpow_div_two_mul_pow_le_one_add hKn0.le (abs_nonneg (S x k)) (l := l) (k := l) (by omega)
    rw [bootstrapMultiExpect_const_mul, bootstrapMultiExpect_add,
      bootstrapMultiExpect_const, bootstrapMultiExpect_const_mul] at hmono
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    have hcard_ne : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hY_sum : ∑ k₀ : Fin n → Fin n, Y x k₀ = 0 := by
      dsimp [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        bootstrapSingleExpect_def, mul_inv_cancel_left₀ hcard_ne, sub_self]
    have hS_eq : ∀ k : Fin K → Fin n → Fin n, S x k = (K : ℝ)⁻¹ * ∑ r : Fin K, Y x (k r) := by
      intro k; dsimp [S, Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hK0.ne']
    have hK_bound : bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ (2 * l)) ≤
        sampleMeanMomentConst l / (K : ℝ) ^ l *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l)) := by
      simp_rw [hS_eq]; rw [bootstrapMultiExpect_def, bootstrapSingleExpect_def]
      exact finite_unif_abs_mean_pow_two_mul_le_const l hK (Y x) hY_sum
    have hKl_pos : (0 : ℝ) < (K : ℝ) ^ l := by positivity
    have hKn_pow : ((K : ℝ) * (n : ℝ)) ^ l *
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ (2 * l)) ≤
        (n : ℝ) ^ l * sampleMeanMomentConst l *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l)) := by
      calc ((K : ℝ) * (n : ℝ)) ^ l *
            bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ (2 * l))
          ≤ ((K : ℝ) * (n : ℝ)) ^ l * (sampleMeanMomentConst l / (K : ℝ) ^ l *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l))) :=
            mul_le_mul_of_nonneg_left hK_bound (by positivity)
        _ = (n : ℝ) ^ l * sampleMeanMomentConst l *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l)) := by
            rw [mul_pow]; field_simp [hKl_pos.ne']
    linarith
  have hcenter_le : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l)) ≤
      (2 : ℝ) ^ (2 * l) * (1 + (2 : ℝ) ^ (2 * l)) *
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ |G (bootstrapMean x k₀) - G (sampleAvg x)| ^ (2 * l)) := by
    intro x
    let h : (Fin n → Fin n) → ℝ := fun k₀ ↦ |G (bootstrapMean x k₀) - G (sampleAvg x)|
    have hh0 : ∀ k₀ : Fin n → Fin n, 0 ≤ h k₀ := fun _ ↦ abs_nonneg _
    have hmean_diff :
        |bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ G (bootstrapMean x k₁)) -
          G (sampleAvg x)| ≤ bootstrapSingleExpect h := by
      have hId : bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ G (bootstrapMean x k₁)) -
          G (sampleAvg x) = bootstrapSingleExpect
            (fun k₁ : Fin n → Fin n ↦ G (bootstrapMean x k₁) - G (sampleAvg x)) := by
        rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn]
      rw [hId, bootstrapSingleExpect_def, bootstrapSingleExpect_def,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hpow_jensen : (bootstrapSingleExpect h) ^ (2 * l) ≤
        (2 : ℝ) ^ (2 * l) * bootstrapSingleExpect (fun k₀ ↦ (h k₀) ^ (2 * l)) := by
      let M_h : ℝ := bootstrapSingleExpect (fun k₀ ↦ (h k₀) ^ (2 * l))
      have hMh0 : 0 ≤ M_h := by
        dsimp [M_h]; rw [bootstrapSingleExpect_def]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k₀ _ ↦ pow_nonneg (hh0 k₀) (2 * l))
      refine le_mul_of_forall_pos_le_mul_add (by positivity) fun ε hε ↦ ?_
      have hMε_pos : 0 < M_h + ε := by linarith
      let σ : ℝ := (M_h + ε) ^ (((2 * l : ℕ) : ℝ)⁻¹)
      have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hMε_pos _
      have hσ_pow : σ ^ (2 * l) = M_h + ε := by
        dsimp [σ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMε_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      have hexp_u := bootstrapSingleExpect_mono fun k₀ : Fin n → Fin n ↦
        show σ⁻¹ * h k₀ ≤ 1 + (M_h + ε)⁻¹ * (h k₀) ^ (2 * l) by
          simpa only [pow_one, mul_pow, inv_pow, hσ_pow] using
            pow_le_one_add_pow_of_le (mul_nonneg (inv_nonneg.mpr hσ_pos.le) (hh0 k₀))
              (by omega : 1 ≤ 2 * l)
      rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add,
        bootstrapSingleExpect_const hn, bootstrapSingleExpect_const_mul] at hexp_u
      have hratio_le : (M_h + ε)⁻¹ * M_h ≤ 1 := by
        rw [inv_mul_le_iff₀ hMε_pos, mul_one]; linarith
      have hexp_le_2 : bootstrapSingleExpect h ≤ 2 * σ := by
        have : σ⁻¹ * bootstrapSingleExpect h ≤ 2 := by dsimp [M_h] at hratio_le; linarith
        rwa [inv_mul_le_iff₀ hσ_pos, mul_comm] at this
      have hexp_nonneg : 0 ≤ bootstrapSingleExpect h := by
        rw [bootstrapSingleExpect_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k₀ _ ↦ hh0 k₀)
      calc (bootstrapSingleExpect h) ^ (2 * l)
          ≤ (2 * σ) ^ (2 * l) := pow_le_pow_left₀ hexp_nonneg hexp_le_2 (2 * l)
        _ = (2 : ℝ) ^ (2 * l) * (M_h + ε) := by rw [mul_pow, hσ_pow]
    have hpt_Y : ∀ k₀ : Fin n → Fin n, |Y x k₀| ^ (2 * l) ≤
        (2 : ℝ) ^ (2 * l) * (h k₀) ^ (2 * l) +
          (2 : ℝ) ^ (2 * l) * (bootstrapSingleExpect h) ^ (2 * l) := by
      intro k₀
      have htri : |Y x k₀| ≤ h k₀ + bootstrapSingleExpect h := by
        have : Y x k₀ = (G (bootstrapMean x k₀) - G (sampleAvg x)) -
            (bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ G (bootstrapMean x k₁)) -
              G (sampleAvg x)) := by dsimp [Y]; ring
        rw [this]; exact (abs_sub _ _).trans (add_le_add_right hmean_diff (h k₀))
      have hexp_nonneg : 0 ≤ bootstrapSingleExpect h := by
        rw [bootstrapSingleExpect_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k₁ _ ↦ hh0 k₁)
      have h1 := (pow_le_pow_left₀ (abs_nonneg _) htri (2 * l)).trans
        (add_pow_le_two_pow_mul_add_pow (hh0 k₀) hexp_nonneg (2 * l))
      linarith
    have hmono := bootstrapSingleExpect_mono hpt_Y
    rw [bootstrapSingleExpect_add, bootstrapSingleExpect_const_mul,
      bootstrapSingleExpect_const hn] at hmono
    have : 0 ≤ (2 : ℝ) ^ (2 * l) := by positivity
    nlinarith
  have hlip_pow : ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n),
      |G (bootstrapMean x k₀) - G (sampleAvg x)| ^ (2 * l) ≤
      (4 : ℝ) ^ (2 * l) * C_G ^ (2 * l) *
        (‖bootstrapMean x k₀ - sampleAvg x‖ ^ (2 * l) +
          (n : ℝ)⁻¹ ^ l * Eavg (4 * l * p) x +
          (n : ℝ) ^ l * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (4 * l) +
          ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (2 * l * (p + 1))) := by
    intro x k₀
    let u : ℝ := ‖sampleAvg x - xStar μ‖
    let v : ℝ := ‖bootstrapMean x k₀ - sampleAvg x‖
    have hu0 : 0 ≤ u := norm_nonneg _
    have hv0 : 0 ≤ v := norm_nonneg _
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (hG_lip (sampleAvg x) (bootstrapMean x k₀)) (2 * l)
    have h2 : (C_G * (1 + u ^ p + v ^ p) * v) ^ (2 * l) ≤
        (4 : ℝ) ^ (2 * l) * C_G ^ (2 * l) *
          (v ^ (2 * l) + u ^ (2 * l * p) * v ^ (2 * l) + v ^ (2 * l * (p + 1))) := by
      have h3 := add_three_pow_le_four_pow_mul zero_le_one (pow_nonneg hu0 p) (pow_nonneg hv0 p)
        (2 * l)
      have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ C_G ^ (2 * l) * v ^ (2 * l))
      have hL : (C_G * (1 + u ^ p + v ^ p) * v) ^ (2 * l) =
          (1 + u ^ p + v ^ p) ^ (2 * l) * (C_G ^ (2 * l) * v ^ (2 * l)) := by
        rw [mul_pow, mul_pow]; ring
      have hR : (4 : ℝ) ^ (2 * l) * (1 ^ (2 * l) + (u ^ p) ^ (2 * l) + (v ^ p) ^ (2 * l)) *
          (C_G ^ (2 * l) * v ^ (2 * l)) =
          (4 : ℝ) ^ (2 * l) * C_G ^ (2 * l) *
            (v ^ (2 * l) + u ^ (2 * l * p) * v ^ (2 * l) + v ^ (2 * l * (p + 1))) := by
        rw [one_pow, ← pow_mul, ← pow_mul, mul_comm p (2 * l)]
        have hvp : v ^ (2 * l * p) * v ^ (2 * l) = v ^ (2 * l * (p + 1)) := by
          rw [← pow_add, ← Nat.mul_add_one]
        linear_combination (4 : ℝ) ^ (2 * l) * C_G ^ (2 * l) * hvp
      rw [hL]; exact hmul.trans (le_of_eq hR)
    have hYoung : u ^ (2 * l * p) * v ^ (2 * l) ≤
        (n : ℝ)⁻¹ ^ l * u ^ (4 * l * p) + (n : ℝ) ^ l * v ^ (4 * l) := by
      let s : ℝ := Real.sqrt ((n : ℝ) ^ l)
      have hs_sq : s ^ 2 = (n : ℝ) ^ l := Real.sq_sqrt (by positivity)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hsinv_sq : (s⁻¹) ^ 2 = (n : ℝ)⁻¹ ^ l := by rw [inv_pow, hs_sq, inv_pow]
      have hsq_nonneg : 0 ≤ (s⁻¹ * u ^ (2 * l * p) - s * v ^ (2 * l)) ^ 2 := sq_nonneg _
      have hu_sq : (u ^ (2 * l * p)) ^ 2 = u ^ (4 * l * p) := by rw [← pow_mul]; congr 1; ring
      have hv_sq : (v ^ (2 * l)) ^ 2 = v ^ (4 * l) := by rw [← pow_mul]; congr 1; ring
      have hexp_sq : (s⁻¹ * u ^ (2 * l * p) - s * v ^ (2 * l)) ^ 2 =
          (n : ℝ)⁻¹ ^ l * u ^ (4 * l * p) + (n : ℝ) ^ l * v ^ (4 * l) -
            2 * (u ^ (2 * l * p) * v ^ (2 * l)) := by
        calc (s⁻¹ * u ^ (2 * l * p) - s * v ^ (2 * l)) ^ 2
            = (s⁻¹) ^ 2 * (u ^ (2 * l * p)) ^ 2 + s ^ 2 * (v ^ (2 * l)) ^ 2 -
                2 * (s⁻¹ * s) * (u ^ (2 * l * p) * v ^ (2 * l)) := by ring
          _ = (n : ℝ)⁻¹ ^ l * u ^ (4 * l * p) + (n : ℝ) ^ l * v ^ (4 * l) -
                2 * (u ^ (2 * l * p) * v ^ (2 * l)) := by
              rw [hsinv_sq, hs_sq, hu_sq, hv_sq, inv_mul_cancel₀ hs_pos.ne', mul_one]
      have hprod_nonneg : 0 ≤ u ^ (2 * l * p) * v ^ (2 * l) := by positivity
      linarith
    have hcoeff0 : 0 ≤ (4 : ℝ) ^ (2 * l) * C_G ^ (2 * l) := by positivity
    dsimp [Eavg]; exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hcoeff0))
  have hpt_all : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) *
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ l) ≤
      (1 + sampleMeanMomentConst l * α_G * (n : ℝ) ^ l * Ebs (2 * l) x) +
      sampleMeanMomentConst l * α_G * Eavg (4 * l * p) x +
      sampleMeanMomentConst l * α_G * (n : ℝ) ^ (2 * l) * Ebs (4 * l) x +
      sampleMeanMomentConst l * α_G * (n : ℝ) ^ l * Ebs (2 * l * (p + 1)) x := by
    intro x
    have hmono_lip := bootstrapSingleExpect_mono (hlip_pow x)
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_add, bootstrapSingleExpect_const hn,
      bootstrapSingleExpect_const_mul] at hmono_lip
    have hcancel_n : (n : ℝ) ^ l * (n : ℝ)⁻¹ ^ l = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hn0.ne', one_pow]
    have hcomb_n : (n : ℝ) ^ l * (n : ℝ) ^ l = (n : ℝ) ^ (2 * l) := by rw [← pow_add, two_mul]
    have h23 : bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ |Y x k₀| ^ (2 * l)) ≤
        α_G * (Ebs (2 * l) x + (n : ℝ)⁻¹ ^ l * Eavg (4 * l * p) x +
          (n : ℝ) ^ l * Ebs (4 * l) x + Ebs (2 * l * (p + 1)) x) := by
      have h2 := hcenter_le x
      dsimp [α_G, Ebs] at hmono_lip ⊢
      have : 0 ≤ (2 : ℝ) ^ (2 * l) * (1 + (2 : ℝ) ^ (2 * l)) := by positivity
      nlinarith
    have hstep2 := mul_le_mul_of_nonneg_left h23
      (by have := sampleMeanMomentConst_nonneg l; positivity :
        0 ≤ (n : ℝ) ^ l * sampleMeanMomentConst l)
    have hexpand : (n : ℝ) ^ l * sampleMeanMomentConst l *
        (α_G * (Ebs (2 * l) x + (n : ℝ)⁻¹ ^ l * Eavg (4 * l * p) x +
          (n : ℝ) ^ l * Ebs (4 * l) x + Ebs (2 * l * (p + 1)) x)) =
        sampleMeanMomentConst l * α_G * (n : ℝ) ^ l * Ebs (2 * l) x +
        sampleMeanMomentConst l * α_G * Eavg (4 * l * p) x +
        sampleMeanMomentConst l * α_G * (n : ℝ) ^ (2 * l) * Ebs (4 * l) x +
        sampleMeanMomentConst l * α_G * (n : ℝ) ^ l * Ebs (2 * l * (p + 1)) x := by
      linear_combination
        sampleMeanMomentConst l * α_G * Eavg (4 * l * p) x * hcancel_n +
        sampleMeanMomentConst l * α_G * Ebs (4 * l) x * hcomb_n
    linarith [hmulti_le x]
  have hint_bs1 : Integrable (fun x ↦ sampleMeanMomentConst l * α_G * (n : ℝ) ^ l * Ebs (2 * l) x)
      (sampleLaw μ n) :=
    (integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
      (hμ.integrable_norm_sub_xStar_pow (2 * l)) le_rfl).const_mul _
  have hint_avg : Integrable (fun x ↦ sampleMeanMomentConst l * α_G * Eavg (4 * l * p) x)
      (sampleLaw μ n) :=
    (integrable_norm_sampleAvg_sub_xStar_pow (n := n)
      (hμ.integrable_norm_sub_xStar_pow (4 * l * p)) le_rfl).const_mul _
  have hint_bs2 : Integrable
      (fun x ↦ sampleMeanMomentConst l * α_G * (n : ℝ) ^ (2 * l) * Ebs (4 * l) x)
      (sampleLaw μ n) :=
    (integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
      (hμ.integrable_norm_sub_xStar_pow (4 * l)) le_rfl).const_mul _
  have hint_bs3 : Integrable
      (fun x ↦ sampleMeanMomentConst l * α_G * (n : ℝ) ^ l * Ebs (2 * l * (p + 1)) x)
      (sampleLaw μ n) :=
    (integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
      (hμ.integrable_norm_sub_xStar_pow (2 * l * (p + 1))) le_rfl).const_mul _
  have hint_s1 := integrable_add_fn (integrable_const (1 : ℝ)) hint_bs1
  have hint_s2 := integrable_add_fn hint_s1 hint_avg
  have hint_s3 := integrable_add_fn hint_s2 hint_bs2
  have hint_rhs := integrable_add_fn hint_s3 hint_bs3
  have hcont_lhs : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) *
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ l)) :=
    continuous_const.mul
      (continuous_bootstrapMultiExpect fun k ↦ ((continuous_scalingS1 hG_cont k).abs).pow l)
  have hint_lhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) *
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ l))
      (sampleLaw μ n) := by
    refine hint_rhs.mono' hcont_lhs.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnonneg : 0 ≤ ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) *
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ |S x k| ^ l) := by
      refine mul_nonneg hrpow_pos.le ?_; rw [bootstrapMultiExpect_def]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ pow_nonneg (abs_nonneg _) l)
    rw [Real.norm_of_nonneg hnonneg]; exact hpt_all x
  have hint_le := integral_mono hint_lhs hint_rhs hpt_all
  rw [integral_const_mul, integral_add hint_s3 hint_bs3, integral_add hint_s2 hint_bs2,
    integral_add hint_s1 hint_avg, integral_add (integrable_const (1 : ℝ)) hint_bs1,
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have hrpow_eq : ∀ r : ℕ, (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2) = (n : ℝ) ^ r := fun r ↦ by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  have hI_bs1 : (n : ℝ) ^ l * ∫ x, Ebs (2 * l) x ∂sampleLaw μ n ≤ B_bs1 := by
    have h := hBbs1 n hn; rw [hrpow_eq l, le_div_iff₀ (by positivity), mul_comm] at h; exact h
  have hI_avg : ∫ x, Eavg (4 * l * p) x ∂sampleLaw μ n ≤ B_avg :=
    ((hBavg n hn ⟨0, by omega⟩).2.2).trans
      (div_le_self hBavg_nonneg (Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)))
  have hI_bs2 : (n : ℝ) ^ (2 * l) * ∫ x, Ebs (4 * l) x ∂sampleLaw μ n ≤ B_bs2 := by
    have h := hBbs2 n hn
    have hrpow_4l : (n : ℝ) ^ (((4 * l : ℕ) : ℝ) / 2) = (n : ℝ) ^ (2 * l) := by
      rw [show (4 * l : ℕ) = 2 * (2 * l) by ring, hrpow_eq (2 * l)]
    rw [hrpow_4l, le_div_iff₀ (by positivity), mul_comm] at h; exact h
  have hI_bs3 : (n : ℝ) ^ l * ∫ x, Ebs (2 * l * (p + 1)) x ∂sampleLaw μ n ≤ B_bs3 := by
    have h := hBbs3 n hn
    have hrpow_2lp1 :
        (n : ℝ) ^ (((2 * l * (p + 1) : ℕ) : ℝ) / 2) = (n : ℝ) ^ (l * (p + 1)) := by
      rw [show (2 * l * (p + 1) : ℕ) = 2 * (l * (p + 1)) by ring, hrpow_eq (l * (p + 1))]
    rw [hrpow_2lp1, le_div_iff₀ (by positivity), mul_comm] at h
    have hpow_le : (n : ℝ) ^ l ≤ (n : ℝ) ^ (l * (p + 1)) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by nlinarith : l ≤ l * (p + 1))
    have hint_nonneg : 0 ≤ ∫ x, Ebs (2 * l * (p + 1)) x ∂sampleLaw μ n := by
      refine integral_nonneg fun x ↦ ?_; dsimp [Ebs]; rw [bootstrapSingleExpect_def]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k₀ _ ↦ pow_nonneg (norm_nonneg _) _)
    exact (mul_le_mul_of_nonneg_right hpow_le hint_nonneg).trans h
  have hC_l_α : 0 ≤ sampleMeanMomentConst l * α_G :=
    mul_nonneg (sampleMeanMomentConst_nonneg l) hαG_nonneg
  have h1_bound : sampleMeanMomentConst l * α_G * (n : ℝ) ^ l *
      ∫ x, Ebs (2 * l) x ∂sampleLaw μ n ≤ sampleMeanMomentConst l * α_G * B_bs1 := by
    rw [mul_assoc (sampleMeanMomentConst l * α_G)]
    exact mul_le_mul_of_nonneg_left hI_bs1 hC_l_α
  have h2_bound := mul_le_mul_of_nonneg_left hI_avg hC_l_α
  have h3_bound : sampleMeanMomentConst l * α_G * (n : ℝ) ^ (2 * l) *
      ∫ x, Ebs (4 * l) x ∂sampleLaw μ n ≤ sampleMeanMomentConst l * α_G * B_bs2 := by
    rw [mul_assoc (sampleMeanMomentConst l * α_G)]
    exact mul_le_mul_of_nonneg_left hI_bs2 hC_l_α
  have h4_bound : sampleMeanMomentConst l * α_G * (n : ℝ) ^ l *
      ∫ x, Ebs (2 * l * (p + 1)) x ∂sampleLaw μ n ≤ sampleMeanMomentConst l * α_G * B_bs3 := by
    rw [mul_assoc (sampleMeanMomentConst l * α_G)]
    exact mul_le_mul_of_nonneg_left hI_bs3 hC_l_α
  rw [jointExpect_def, le_div_iff₀ hrpow_pos, mul_comm]; dsimp [C, C_even]; linarith

/-- Moment bounds for the scaling bootstrap fluctuations $s_1$ and $s_2$: under
`HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`, for every $l \ge 1$ there
exists $C \ge 0$ independent of $n$ and $K$ such that $\mathbb{E}|s_1|^l \le C / (Kn)^{l/2}$ and
$\mathbb{E}|s_2|^l \le C / (Kn)^{l/2}$ for all $n \ge 1$ and $K \ge 1$. -/
theorem bootstrap_s1_s2_moments_bound {d l : ℕ} (hl : 1 ≤ l)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → 1 ≤ K →
      (jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ |scalingS1 F x k| ^ l) ≤
        C / ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2)) ∧
      (jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ |scalingS2 F x k| ^ l) ≤
        C / ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2)) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_F1, hCF1_nonneg, hCF1⟩ :=
    exists_abs_sub_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨C_F2, hCF2_nonneg, hCF2⟩ :=
    exists_sq_sub_sq_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨C₁, hC1_nonneg, hC1⟩ :=
    jointExpect_fluctuation_pow_le (p := 3) hl (by omega) μ hμ hF_cont hCF1_nonneg hCF1
  obtain ⟨C₂, hC2_nonneg, hC2⟩ :=
    jointExpect_fluctuation_pow_le (p := 7) hl (by omega) μ hμ (hF_cont.pow 2) hCF2_nonneg hCF2
  refine ⟨C₁ + C₂, add_nonneg hC1_nonneg hC2_nonneg, fun n K hn hK ↦ ?_⟩
  have hKn0 : (0 : ℝ) < ((K : ℝ) * (n : ℝ)) ^ ((l : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) _
  refine ⟨(hC1 n K hn hK).trans (div_le_div_of_nonneg_right (by linarith) hKn0.le),
    (hC2 n K hn hK).trans (div_le_div_of_nonneg_right (by linarith) hKn0.le)⟩

end Papers.arxiv_2208_07996
