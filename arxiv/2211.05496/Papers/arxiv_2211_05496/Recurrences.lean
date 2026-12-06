module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Technical Inequalities and Double-Recurrence Bounds

This module develops the analytical and combinatorial recurrence infrastructure underlying the
mean-square error analysis of the stochastic parareal (SParareal) algorithm:

1. **Peter–Paul and multi-term squared-norm inequalities**: weighted Young (Peter–Paul) bounds on
   products of seminorms and weighted squared-norm bounds for two-term and three-term sums in any
   seminormed additive commutative group, together with the step-size specialization
   $(\delta_1, \delta_2, \delta_3) = (\Delta T, 1, \Delta T^{-1})$.
2. **Negative binomial power series**: summability, `HasSum`, and `tsum` identities for the
   negative binomial expansion $(1 - x)^{-m} = \sum_{i = 0}^\infty \binom{i + m - 1}{i} x^i$ on
   $|x| < 1$ with explicit positive-exponent guard $1 \le m$.
3. **Two-parameter parareal double recurrence**: the closed-form binomial bound `doubleRecBound`,
   its exact Pascal step identity `doubleRecBound_succ_succ` (holding unconditionally without any
   spectral-radius restriction on $B$), agreement with the paper's `Finset.Iic` summation formula
   on $2 \le k \le n$, finite-horizon comparison theorems `double_rec_le` and
   `double_rec_le_paper_sum`, the generating-function identity `tsum_doubleRecBound_mul_pow` on
   $|x| < 1$ and $|B x| < 1$, and a compiling counterexample
   `exists_counterexample_double_rec_literal` refuting the literal hypothesis range $2 \le k < n$.
4. **Single-step and first-sweep affine recurrences**: finite-horizon upper bounds `affine_rec_le`
   and `first_sweep_rec_le` for one-parameter affine scalar recurrences.
5. **Two-step linear recurrence and characteristic root**: the dominant root `charRoot`, its
   algebraic quadratic identity `charRoot_sq` and positivity properties, sharp comparison bounds
   `two_step_rec_le_pow_charRoot_of_le` and `two_step_rec_le_pow_charRoot` under the initial-step
   condition $e_1 \le e_0 r$, the unconditional maximum-scaled bound
   `two_step_rec_le_max_mul_pow_charRoot`, and a compiling counterexample
   `exists_counterexample_two_step_rec_literal` refuting the literal statement when $e_1 > e_0 r$.

## Main declarations

- `Papers.arxiv_2211_05496.two_mul_norm_mul_le`, `Papers.arxiv_2211_05496.norm_add_sq_le`,
  `Papers.arxiv_2211_05496.norm_add_sq_le_two_mul`,
  `Papers.arxiv_2211_05496.norm_add_three_sq_le`,
  `Papers.arxiv_2211_05496.norm_add_three_sq_le_step`: Peter–Paul and multi-term squared-norm
  inequalities.
- `Papers.arxiv_2211_05496.hasSum_choose_mul_pow`,
  `Papers.arxiv_2211_05496.summable_choose_mul_pow`,
  `Papers.arxiv_2211_05496.inv_one_sub_pow_eq_tsum`: negative binomial series for $1 \le m$
  and $|x| < 1$.
- `Papers.arxiv_2211_05496.doubleRecBound`, `Papers.arxiv_2211_05496.doubleRecBound_succ_succ`,
  `Papers.arxiv_2211_05496.doubleRecBound_eq_paper_sum`,
  `Papers.arxiv_2211_05496.double_rec_le`, `Papers.arxiv_2211_05496.double_rec_le_paper_sum`,
  `Papers.arxiv_2211_05496.tsum_doubleRecBound_mul_pow`,
  `Papers.arxiv_2211_05496.exists_counterexample_double_rec_literal`: two-parameter double
  recurrence closed form, Pascal recurrence, comparison theorems, generating function, and
  index-range counterexample.
- `Papers.arxiv_2211_05496.affine_rec_le`, `Papers.arxiv_2211_05496.first_sweep_rec_le`:
  finite-horizon affine scalar recurrence bounds.
- `Papers.arxiv_2211_05496.charRoot`, `Papers.arxiv_2211_05496.charRoot_sq`,
  `Papers.arxiv_2211_05496.two_step_rec_le_pow_charRoot_of_le`,
  `Papers.arxiv_2211_05496.two_step_rec_le_pow_charRoot`,
  `Papers.arxiv_2211_05496.two_step_rec_le_max_mul_pow_charRoot`,
  `Papers.arxiv_2211_05496.exists_counterexample_two_step_rec_literal`: dominant
  characteristic root, two-step recurrence bounds, and initial-step counterexample.

## Source correspondence

- Lemma A.1 and Eq. (A.1) (`7_Appendix.tex:8–16`), and
  Eq. (4.9) (`4_Convergence.tex:110–126, 266–271`):
  `two_mul_norm_mul_le`, `norm_add_sq_le`, `norm_add_sq_le_two_mul`, `norm_add_three_sq_le`,
  `norm_add_three_sq_le_step`.
- Theorem A.2 and Eq. (A.2) (`7_Appendix.tex:18–23`):
  `hasSum_choose_mul_pow`, `summable_choose_mul_pow`, `inv_one_sub_pow_eq_tsum`.
- Section B and Lemma B.1 (`7_Appendix.tex:25–98`):
  `doubleRecBound`, `doubleRecBound_def`, `doubleRecBound_zero_right`, `doubleRecBound_one_iter`,
  `doubleRecBound_one_succ`, `doubleRecBound_succ_succ`, `doubleRecBound_nonneg`,
  `doubleRecBound_eq_paper_sum`, `double_rec_le`, `double_rec_le_paper_sum`,
  `hasSum_doubleRecBound_mul_pow`, `summable_doubleRecBound_mul_pow`,
  `tsum_doubleRecBound_mul_pow`, `exists_counterexample_double_rec_literal`.
- Eq. (4.14) (`4_Convergence.tex:147–155`) and Eq. (4.15)
  (`4_Convergence.tex:160–163`): `affine_rec_le`, `first_sweep_rec_le`.
- Lemma B.2 and Eq. (B.3) (`7_Appendix.tex:103–139`):
  `charRoot`, `charRoot_def`, `charRoot_zero_right`, `charRoot_zero_zero`, `le_charRoot`,
  `charRoot_nonneg`, `charRoot_pos`, `charRoot_sq`, `two_step_rec_le_pow_charRoot_of_le`,
  `two_step_rec_le_pow_charRoot`, `two_step_rec_le_max_mul_pow_charRoot`,
  `exists_counterexample_two_step_rec_literal`.

## Formalization notes

- **Two-step recurrence (Lemma B.2, `7_Appendix.tex:103–139`)**: the published lemma
  omits the initial-step compatibility condition $\hat{e}^1 \le \lambda_1 \hat{e}^0$ (at line 134,
  replacing $\lambda_2^k$ by $\lambda_1^k$ requires a non-negative coefficient on $\lambda_2^k$,
  and even when non-negative the prefactors do not sum to $\hat{e}^0$ unless $\hat{e}^1 \le
  \lambda_1 \hat{e}^0$). Refuted by `exists_counterexample_two_step_rec_literal` ($a = b = 1$,
  $e_0 = 1$, $e_1 = 3$, $e_2 = 4 > (3 + \sqrt{5}) / 2 = e_0 \lambda_1^2$) and repaired both
  conditionally via `two_step_rec_le_pow_charRoot_of_le` / `two_step_rec_le_pow_charRoot` and
  unconditionally via `two_step_rec_le_max_mul_pow_charRoot`.
- **Double recurrence (Lemma B.1, `7_Appendix.tex:28–37, 51`)**: imposing the
  recurrence inequalities only on $2 \le k < n \le N$ leaves $e^2_n$ (requiring the step from
  $k = 1$) and the sub-diagonal entries $e^k_n$ ($1 \le n \le k$) unconstrained. Refuted by
  `exists_counterexample_double_rec_literal` ($N = 3$, $A = D = 1$, $B = \Lambda = 0$,
  $e^2_3 = 5 > 1$) and repaired in `double_rec_le` by requiring the step recurrence for all
  $1 \le k$ and $0 \le n < N$. In addition, the generating-function expansion at line 51 requires
  $|B x| < 1$ alongside $|x| < 1$, made explicit in `tsum_doubleRecBound_mul_pow` (whereas our
  inductive proof of `double_rec_le` via `doubleRecBound_succ_succ` avoids generating-function
  convergence radii altogether).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_05496

/-! ### 1. Peter–Paul and Multi-Term Norm Inequalities -/

section NormInequalities

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Weighted Peter–Paul (Young) inequality for seminorms: in any seminormed additive commutative
group, $2 \|u\| \|v\| \le \delta \|u\|^2 + \delta^{-1} \|v\|^2$ for every $\delta > 0$. -/
theorem two_mul_norm_mul_le (u v : E) {δ : ℝ} (hδ : 0 < δ) :
    2 * ‖u‖ * ‖v‖ ≤ δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ δ⁻¹ * (δ * ‖u‖ - ‖v‖) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hδ.le) (sq_nonneg _)
  have hid : δ⁻¹ * (δ * ‖u‖ - ‖v‖) ^ 2 =
      δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ := by
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  linarith

/-- Weighted squared-norm inequality for a two-term sum in a seminormed additive commutative group:
$\|w_1 + w_2\|^2 \le (1 + \delta^{-1}) \|w_1\|^2 + (1 + \delta) \|w_2\|^2$ for every
$\delta > 0$. -/
theorem norm_add_sq_le (w₁ w₂ : E) {δ : ℝ} (hδ : 0 < δ) :
    ‖w₁ + w₂‖ ^ 2 ≤ (1 + δ⁻¹) * ‖w₁‖ ^ 2 + (1 + δ) * ‖w₂‖ ^ 2 := by
  have htri : ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le w₁ w₂
  have hsq : ‖w₁ + w₂‖ ^ 2 ≤ (‖w₁‖ + ‖w₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hpp : 2 * ‖w₂‖ * ‖w₁‖ ≤ δ * ‖w₂‖ ^ 2 + δ⁻¹ * ‖w₁‖ ^ 2 :=
    two_mul_norm_mul_le w₂ w₁ hδ
  linarith [show (‖w₁‖ + ‖w₂‖) ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + 2 * ‖w₂‖ * ‖w₁‖ by ring]

/-- Unweighted squared-norm inequality $\|w_1 + w_2\|^2 \le 2 (\|w_1\|^2 + \|w_2\|^2)$ in a
seminormed additive commutative group. -/
theorem norm_add_sq_le_two_mul (w₁ w₂ : E) :
    ‖w₁ + w₂‖ ^ 2 ≤ 2 * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
  have h := norm_add_sq_le w₁ w₂ zero_lt_one
  linarith

/-- Weighted squared-norm inequality for a three-term sum in a seminormed additive commutative
group: for $\delta_1, \delta_2, \delta_3 > 0$,
$\|w_1 + w_2 + w_3\|^2 \le (1 + \delta_1^{-1} + \delta_2^{-1}) \|w_1\|^2
+ (1 + \delta_1 + \delta_3^{-1}) \|w_2\|^2 + (1 + \delta_2 + \delta_3) \|w_3\|^2$. -/
theorem norm_add_three_sq_le (w₁ w₂ w₃ : E) {δ₁ δ₂ δ₃ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    ‖w₁ + w₂ + w₃‖ ^ 2 ≤
      (1 + δ₁⁻¹ + δ₂⁻¹) * ‖w₁‖ ^ 2 + (1 + δ₁ + δ₃⁻¹) * ‖w₂‖ ^ 2 +
        (1 + δ₂ + δ₃) * ‖w₃‖ ^ 2 := by
  have htri : ‖w₁ + w₂ + w₃‖ ≤ ‖w₁‖ + ‖w₂‖ + ‖w₃‖ := norm_add₃_le
  have hsq : ‖w₁ + w₂ + w₃‖ ^ 2 ≤ (‖w₁‖ + ‖w₂‖ + ‖w₃‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h12 : 2 * ‖w₂‖ * ‖w₁‖ ≤ δ₁ * ‖w₂‖ ^ 2 + δ₁⁻¹ * ‖w₁‖ ^ 2 :=
    two_mul_norm_mul_le w₂ w₁ hδ₁
  have h13 : 2 * ‖w₃‖ * ‖w₁‖ ≤ δ₂ * ‖w₃‖ ^ 2 + δ₂⁻¹ * ‖w₁‖ ^ 2 :=
    two_mul_norm_mul_le w₃ w₁ hδ₂
  have h23 : 2 * ‖w₃‖ * ‖w₂‖ ≤ δ₃ * ‖w₃‖ ^ 2 + δ₃⁻¹ * ‖w₂‖ ^ 2 :=
    two_mul_norm_mul_le w₃ w₂ hδ₃
  have hexp : (‖w₁‖ + ‖w₂‖ + ‖w₃‖) ^ 2 =
      ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2 +
        2 * ‖w₂‖ * ‖w₁‖ + 2 * ‖w₃‖ * ‖w₁‖ + 2 * ‖w₃‖ * ‖w₂‖ := by
    ring
  linarith

/-- Step-size specialization of the three-term squared-norm inequality with
$(\delta_1, \delta_2, \delta_3) = (\Delta T, 1, \Delta T^{-1})$ for $\Delta T > 0$:
$\|w_1 + w_2 + w_3\|^2 \le (2 + \Delta T^{-1}) \|w_1\|^2 + (1 + 2 \Delta T) \|w_2\|^2
+ (2 + \Delta T^{-1}) \|w_3\|^2$. -/
theorem norm_add_three_sq_le_step (w₁ w₂ w₃ : E) {ΔT : ℝ} (hΔT : 0 < ΔT) :
    ‖w₁ + w₂ + w₃‖ ^ 2 ≤
      (2 + ΔT⁻¹) * ‖w₁‖ ^ 2 + (1 + 2 * ΔT) * ‖w₂‖ ^ 2 + (2 + ΔT⁻¹) * ‖w₃‖ ^ 2 := by
  have h := norm_add_three_sq_le w₁ w₂ w₃ hΔT zero_lt_one (inv_pos.mpr hΔT)
  rw [inv_one, inv_inv] at h
  linarith

end NormInequalities

/-! ### 2. Negative Binomial Series -/

section NegativeBinomialSeries

/-- Negative binomial `HasSum` expansion: for every integer $m \ge 1$ and real $x$ with $|x| < 1$,
$\sum_{i = 0}^\infty \binom{i + m - 1}{i} x^i = (1 - x)^{-m}$. -/
theorem hasSum_choose_mul_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ (Nat.choose (i + m - 1) i : ℝ) * x ^ i) ((1 - x)⁻¹ ^ m) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have hbase := hasSum_choose_mul_geometric_of_norm_lt_one (m - 1) hnorm
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hm_eq, one_div, ← inv_pow] at hbase
  refine hbase.congr_fun fun i ↦ ?_
  have hchoose : (i + (m - 1)).choose (m - 1) = (i + m - 1).choose i := by
    rw [show i + m - 1 = i + (m - 1) by omega, Nat.choose_symm_add]
  rw [hchoose]

/-- Summability of the negative binomial power series
$i \mapsto \binom{i + m - 1}{i} x^i$ for $1 \le m$ and $|x| < 1$. -/
theorem summable_choose_mul_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < 1) :
    Summable (fun i : ℕ ↦ (Nat.choose (i + m - 1) i : ℝ) * x ^ i) :=
  (hasSum_choose_mul_pow hm hx).summable

/-- Negative binomial `tsum` identity: for $1 \le m$ and $|x| < 1$,
$((1 - x)^m)^{-1} = \sum_{i = 0}^\infty \binom{i + m - 1}{i} x^i$. -/
theorem inv_one_sub_pow_eq_tsum {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < 1) :
    ((1 - x) ^ m)⁻¹ = ∑' i : ℕ, (Nat.choose (i + m - 1) i : ℝ) * x ^ i := by
  rw [← inv_pow]
  exact (hasSum_choose_mul_pow hm hx).tsum_eq.symm

end NegativeBinomialSeries

/-! ### 3. Two-Parameter Parareal Double Recurrence -/

section DoubleRecurrence

/-- Internal partial negative-binomial geometric sum
$\sum_{\ell = 0}^{M - 1} \binom{\ell + m}{\ell} B^\ell$. -/
private def binomGeomSum (B : ℝ) (m M : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range M, (Nat.choose (ℓ + m) ℓ : ℝ) * B ^ ℓ

private lemma binomGeomSum_zero_right (B : ℝ) (m : ℕ) :
    binomGeomSum B m 0 = 0 := by
  simp [binomGeomSum]

private lemma binomGeomSum_zero_left (B : ℝ) (M : ℕ) :
    binomGeomSum B 0 M = ∑ ℓ ∈ Finset.range M, B ^ ℓ := by
  simp [binomGeomSum]

private lemma binomGeomSum_zero_succ (B : ℝ) (n : ℕ) :
    binomGeomSum B 0 (n + 1) = 1 + B * binomGeomSum B 0 n := by
  rw [binomGeomSum_zero_left, binomGeomSum_zero_left, Finset.sum_range_succ', pow_zero,
    Finset.mul_sum]
  have hpow : ∑ k ∈ Finset.range n, B ^ (k + 1) = ∑ k ∈ Finset.range n, B * B ^ k :=
    Finset.sum_congr rfl fun k _ ↦ pow_succ' B k
  linarith

/-- Pascal step identity for `binomGeomSum`, valid unconditionally for all $B \in \mathbb{R}$ and
$m, M \in \mathbb{N}$. -/
private lemma binomGeomSum_succ_left (B : ℝ) (m M : ℕ) :
    binomGeomSum B (m + 1) M = binomGeomSum B m M + B * binomGeomSum B (m + 1) (M - 1) := by
  cases M with
  | zero => simp [binomGeomSum]
  | succ r =>
    simp only [Nat.add_sub_cancel, binomGeomSum]
    rw [Finset.sum_range_succ' _ r, Finset.sum_range_succ' _ r]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Finset.mul_sum]
    have hsplit : ∑ k ∈ Finset.range r, (Nat.choose (k + 1 + (m + 1)) (k + 1) : ℝ) * B ^ (k + 1) =
        (∑ k ∈ Finset.range r, (Nat.choose (k + 1 + m) (k + 1) : ℝ) * B ^ (k + 1)) +
          ∑ k ∈ Finset.range r, B * ((Nat.choose (k + (m + 1)) k : ℝ) * B ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpascal : (k + 1 + (m + 1)).choose (k + 1) =
          (k + (m + 1)).choose k + (k + 1 + m).choose (k + 1) := by
        rw [show k + 1 + (m + 1) = (k + (m + 1)) + 1 by omega, Nat.choose_succ_succ]
        rw [show k + (m + 1) = k + 1 + m by omega]
      rw [hpascal, Nat.cast_add, pow_succ']
      ring
    linarith

/-- Closed-form binomial upper bound for the two-parameter parareal error recurrence
$e^{k + 1}_{n + 1} \le A e^k_n + B e^{k + 1}_n + \Lambda$ with first-sweep bound
$e^1_{n + 1} \le D + B e^1_n$. -/
def doubleRecBound (D A B Λ : ℝ) (k n : ℕ) : ℝ :=
  D * A ^ (k - 1) * (∑ ℓ ∈ Finset.range (n + 1 - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * B ^ ℓ) +
    Λ * ∑ j ∈ Finset.range (k - 1), ∑ ℓ ∈ Finset.range (n - j),
      (Nat.choose (ℓ + j) ℓ : ℝ) * A ^ j * B ^ ℓ

/-- Definitional unfolding of `doubleRecBound`. -/
lemma doubleRecBound_def (D A B Λ : ℝ) (k n : ℕ) :
    doubleRecBound D A B Λ k n =
      D * A ^ (k - 1) *
          (∑ ℓ ∈ Finset.range (n + 1 - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * B ^ ℓ) +
        Λ * ∑ j ∈ Finset.range (k - 1), ∑ ℓ ∈ Finset.range (n - j),
          (Nat.choose (ℓ + j) ℓ : ℝ) * A ^ j * B ^ ℓ :=
  by rfl

private lemma doubleRecBound_eq_binomGeomSum (D A B Λ : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    doubleRecBound D A B Λ k n =
      D * A ^ (k - 1) * binomGeomSum B (k - 1) (n + 1 - k) +
        Λ * ∑ j ∈ Finset.range (k - 1), A ^ j * binomGeomSum B j (n - j) := by
  rw [doubleRecBound_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show ℓ + k - 1 = ℓ + (k - 1) by omega]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [binomGeomSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring

/-- At slice $n = 0$, `doubleRecBound D A B Λ k 0 = 0` for every sweep index $k \ge 1$. -/
@[simp, grind =]
lemma doubleRecBound_zero_right (D A B Λ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    doubleRecBound D A B Λ k 0 = 0 := by
  rw [doubleRecBound_def, show 0 + 1 - k = 0 by omega, Finset.sum_range_zero, mul_zero, zero_add]
  simp

/-- At the first sweep $k = 1$, `doubleRecBound` simplifies to the geometric partial sum
$D \sum_{\ell = 0}^{n - 1} B^\ell$. -/
lemma doubleRecBound_one_iter (D A B Λ : ℝ) (n : ℕ) :
    doubleRecBound D A B Λ 1 n = D * ∑ ℓ ∈ Finset.range n, B ^ ℓ := by
  rw [doubleRecBound_def]
  simp

/-- First-sweep step identity
`doubleRecBound D A B Λ 1 (n + 1) = D + B * doubleRecBound D A B Λ 1 n`
for all $n \in \mathbb{N}$. -/
lemma doubleRecBound_one_succ (D A B Λ : ℝ) (n : ℕ) :
    doubleRecBound D A B Λ 1 (n + 1) = D + B * doubleRecBound D A B Λ 1 n := by
  rw [doubleRecBound_one_iter, doubleRecBound_one_iter, ← binomGeomSum_zero_left,
    ← binomGeomSum_zero_left, binomGeomSum_zero_succ]
  ring

/-- Exact two-parameter recurrence identity for `doubleRecBound`: for every $k \ge 1$ and
$n \in \mathbb{N}$,
$\mathrm{doubleRecBound}(D, A, B, \Lambda, k + 1, n + 1) =
A \cdot \mathrm{doubleRecBound}(D, A, B, \Lambda, k, n) +
B \cdot \mathrm{doubleRecBound}(D, A, B, \Lambda, k + 1, n) + \Lambda$. -/
theorem doubleRecBound_succ_succ (D A B Λ : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    doubleRecBound D A B Λ (k + 1) (n + 1) =
      A * doubleRecBound D A B Λ k n + B * doubleRecBound D A B Λ (k + 1) n + Λ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hm1 : 1 ≤ m + 1 := by omega
  have hm2 : 1 ≤ m + 1 + 1 := by omega
  rw [doubleRecBound_eq_binomGeomSum D A B Λ hm2 (n + 1),
    doubleRecBound_eq_binomGeomSum D A B Λ hm1 n,
    doubleRecBound_eq_binomGeomSum D A B Λ hm2 n]
  simp only [Nat.add_sub_cancel]
  have hd : D * A ^ (m + 1) * binomGeomSum B (m + 1) (n + 1 + 1 - (m + 1 + 1)) =
      A * (D * A ^ m * binomGeomSum B m (n + 1 - (m + 1))) +
        B * (D * A ^ (m + 1) * binomGeomSum B (m + 1) (n + 1 - (m + 1 + 1))) := by
    have hsub1 : n + 1 + 1 - (m + 1 + 1) = n + 1 - (m + 1) := by omega
    have hsub2 : n + 1 - (m + 1) - 1 = n + 1 - (m + 1 + 1) := by omega
    rw [hsub1, binomGeomSum_succ_left, hsub2, pow_succ]
    ring
  have hlam : Λ * ∑ j ∈ Finset.range (m + 1), A ^ j * binomGeomSum B j (n + 1 - j) =
      A * (Λ * ∑ j ∈ Finset.range m, A ^ j * binomGeomSum B j (n - j)) +
        B * (Λ * ∑ j ∈ Finset.range (m + 1), A ^ j * binomGeomSum B j (n - j)) + Λ := by
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m]
    simp only [pow_zero, one_mul, Nat.sub_zero, binomGeomSum_zero_succ]
    have hinner :
        ∑ j ∈ Finset.range m, A ^ (j + 1) * binomGeomSum B (j + 1) (n + 1 - (j + 1)) =
          A * (∑ j ∈ Finset.range m, A ^ j * binomGeomSum B j (n - j)) +
            B * ∑ j ∈ Finset.range m, A ^ (j + 1) * binomGeomSum B (j + 1) (n - (j + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub1 : n + 1 - (j + 1) = n - j := by omega
      have hsub2 : n - j - 1 = n - (j + 1) := by omega
      rw [hsub1, binomGeomSum_succ_left, hsub2, pow_succ]
      ring
    rw [hinner]
    ring
  linarith

/-- Non-negativity of `doubleRecBound` for non-negative constants $D, A, B, \Lambda \ge 0$. -/
lemma doubleRecBound_nonneg {D A B Λ : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (k n : ℕ) :
    0 ≤ doubleRecBound D A B Λ k n := by
  rw [doubleRecBound_def]
  refine add_nonneg (mul_nonneg (mul_nonneg hD (pow_nonneg hA _)) ?_) (mul_nonneg hΛ ?_)
  · exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB _)
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA _)) (pow_nonneg hB _)

/-- On the index range $2 \le k \le n$, `doubleRecBound` agrees identically with the inclusive
`Finset.Iic` summation over $0 \le \ell \le n - k$, $0 \le j \le k - 2$, and
$0 \le \ell \le n - (j + 1)$ without natural-number subtraction clamping. -/
theorem doubleRecBound_eq_paper_sum (D A B Λ : ℝ) {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    doubleRecBound D A B Λ k n =
      D * A ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * B ^ ℓ) +
        Λ * ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
          (Nat.choose (ℓ + j) ℓ : ℝ) * A ^ j * B ^ ℓ := by
  rw [doubleRecBound_def]
  have hr1 : Finset.range (n + 1 - k) = Finset.Iic (n - k) := by
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.range_succ_eq_Iic]
  have hr2 : Finset.range (k - 1) = Finset.Iic (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, Nat.range_succ_eq_Iic]
  rw [hr1, hr2]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Iic] at hj
  have hr3 : Finset.range (n - j) = Finset.Iic (n - (j + 1)) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.range_succ_eq_Iic]
  rw [hr3]

/-- Finite-horizon comparison theorem for the two-parameter double recurrence: if $A, B \ge 0$,
$e^k_0 \le 0$ for all $k \ge 1$, $e^1_{n + 1} \le D + B e^1_n$ for all $n < N$, and
$e^{k + 1}_{n + 1} \le A e^k_n + B e^{k + 1}_n + \Lambda$ for all $k \ge 1$ and $n < N$, then
$e^k_n \le \mathrm{doubleRecBound}(D, A, B, \Lambda, k, n)$ for every $k \ge 1$ and $n \le N$. -/
theorem double_rec_le {e : ℕ → ℕ → ℝ} {D A B Λ : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he0 : ∀ k, 1 ≤ k → e k 0 ≤ 0)
    (he1 : ∀ n < N, e 1 (n + 1) ≤ D + B * e 1 n)
    (hrec : ∀ k, 1 ≤ k → ∀ n < N, e (k + 1) (n + 1) ≤ A * e k n + B * e (k + 1) n + Λ)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ N) :
    e k n ≤ doubleRecBound D A B Λ k n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    induction n with
    | zero =>
      simpa using he0 1 le_rfl
    | succ m ihm =>
      have hm_lt : m < N := Nat.lt_of_succ_le hn
      have hm_le : m ≤ N := hm_lt.le
      calc
        e 1 (m + 1) ≤ D + B * e 1 m := he1 m hm_lt
        _ ≤ D + B * doubleRecBound D A B Λ 1 m := by
          gcongr
          exact ihm hm_le
        _ = doubleRecBound D A B Λ 1 (m + 1) := (doubleRecBound_one_succ D A B Λ m).symm
  | succ j hj ihk =>
    induction n with
    | zero =>
      have hj1 : 1 ≤ j + 1 := by omega
      simpa [doubleRecBound_zero_right D A B Λ hj1] using he0 (j + 1) hj1
    | succ m ihm =>
      have hm_lt : m < N := Nat.lt_of_succ_le hn
      have hm_le : m ≤ N := hm_lt.le
      calc
        e (j + 1) (m + 1) ≤ A * e j m + B * e (j + 1) m + Λ := hrec j hj m hm_lt
        _ ≤ A * doubleRecBound D A B Λ j m + B * doubleRecBound D A B Λ (j + 1) m + Λ := by
          gcongr
          · exact ihk hm_le
          · exact ihm hm_le
        _ = doubleRecBound D A B Λ (j + 1) (m + 1) :=
          (doubleRecBound_succ_succ D A B Λ hj m).symm

/-- Finite-horizon double-recurrence bound in inclusive `Finset.Iic` form on the index range
$2 \le k \le n \le N$. -/
theorem double_rec_le_paper_sum {e : ℕ → ℕ → ℝ} {D A B Λ : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he0 : ∀ k, 1 ≤ k → e k 0 ≤ 0)
    (he1 : ∀ n < N, e 1 (n + 1) ≤ D + B * e 1 n)
    (hrec : ∀ k, 1 ≤ k → ∀ n < N, e (k + 1) (n + 1) ≤ A * e k n + B * e (k + 1) n + Λ)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    e k n ≤
      D * A ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k), (Nat.choose (ℓ + k - 1) ℓ : ℝ) * B ^ ℓ) +
        Λ * ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
          (Nat.choose (ℓ + j) ℓ : ℝ) * A ^ j * B ^ ℓ := by
  rw [← doubleRecBound_eq_paper_sum D A B Λ hk hkn]
  exact double_rec_le hA hB he0 he1 hrec (by omega) hn

/-- Cauchy-product `HasSum` identity for shifted partial negative-binomial geometric sums: for
$|x| < 1$ and $|B x| < 1$,
$\sum_{n = 0}^\infty \mathrm{binomGeomSum}(B, m, n - m) x^n =
x^{m + 1} (1 - B x)^{-(m + 1)} (1 - x)^{-1}$. -/
private lemma hasSum_binomGeomSum_mul_pow (B : ℝ) (m : ℕ) {x : ℝ}
    (hx : |x| < 1) (hBx : |B * x| < 1) :
    HasSum (fun n : ℕ ↦ binomGeomSum B m (n - m) * x ^ n)
      (x ^ (m + 1) * (1 - B * x)⁻¹ ^ (m + 1) * (1 - x)⁻¹) := by
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hA_has : HasSum (fun i : ℕ ↦ (Nat.choose (i + m) i : ℝ) * (B * x) ^ i)
      ((1 - B * x)⁻¹ ^ (m + 1)) := by
    simpa [Nat.add_sub_cancel] using hasSum_choose_mul_pow hm1 hBx
  have hA_norm : Summable (fun i : ℕ ↦ ‖(Nat.choose (i + m) i : ℝ) * (B * x) ^ i‖) := by
    have hBx_abs : |(|B * x|)| < 1 := by rwa [abs_abs]
    refine (summable_choose_mul_pow hm1 hBx_abs).congr fun i ↦ ?_
    have hnn : (0 : ℝ) ≤ ((i + m).choose i : ℝ) := Nat.cast_nonneg _
    simp only [show i + (m + 1) - 1 = i + m by omega, Real.norm_eq_abs,
      abs_mul ((i + m).choose i : ℝ), abs_of_nonneg hnn, abs_pow]
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have hG_has : HasSum (fun i : ℕ ↦ x ^ i) ((1 - x)⁻¹) := by
    simpa using hasSum_geom_series_inverse x hx_norm
  have hG_norm : Summable (fun i : ℕ ↦ ‖x ^ i‖) :=
    summable_norm_geometric_of_norm_lt_one hx_norm
  have hcauchy :=
    hasSum_sum_range_mul_of_summable_norm' hA_norm hA_has.summable hG_norm hG_has.summable
  rw [hA_has.tsum_eq, hG_has.tsum_eq] at hcauchy
  have hshift : HasSum (fun r : ℕ ↦ binomGeomSum B m (r + 1) * x ^ r)
      ((1 - B * x)⁻¹ ^ (m + 1) * (1 - x)⁻¹) := by
    refine hcauchy.congr_fun fun r ↦ ?_
    rw [binomGeomSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    have hxpow : x ^ ℓ * x ^ (r - ℓ) = x ^ r := by
      rw [← pow_add, show ℓ + (r - ℓ) = r by omega]
    rw [mul_pow, show (Nat.choose (ℓ + m) ℓ : ℝ) * (B ^ ℓ * x ^ ℓ) * x ^ (r - ℓ) =
      (Nat.choose (ℓ + m) ℓ : ℝ) * B ^ ℓ * (x ^ ℓ * x ^ (r - ℓ)) by ring, hxpow]
  rw [← hasSum_nat_add_iff' (m + 1)]
  have hzero : ∑ i ∈ Finset.range (m + 1), binomGeomSum B m (i - m) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show i - m = 0 by omega, binomGeomSum_zero_right, zero_mul]
  rw [hzero, sub_zero, mul_assoc]
  refine (hshift.mul_left (x ^ (m + 1))).congr_fun fun r ↦ ?_
  rw [show r + (m + 1) - m = r + 1 by omega, pow_add]
  ring

/-- Generating-function `HasSum` identity for `doubleRecBound`: for $k \ge 1$, $|x| < 1$, and
$|B x| < 1$, the power series
$\sum_{n = 0}^\infty \mathrm{doubleRecBound}(D, A, B, \Lambda, k, n) x^n$ converges to
$\left(\frac{A x}{1 - B x}\right)^{k - 1} \frac{D x}{(1 - x)(1 - B x)} +
\frac{\Lambda x}{(1 - x)(1 - B x)} \sum_{j = 0}^{k - 2} \left(\frac{A x}{1 - B x}\right)^j$. -/
theorem hasSum_doubleRecBound_mul_pow (D A B Λ : ℝ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1) (hBx : |B * x| < 1) :
    HasSum (fun n : ℕ ↦ doubleRecBound D A B Λ k n * x ^ n)
      ((A * x / (1 - B * x)) ^ (k - 1) * (D * x / ((1 - x) * (1 - B * x))) +
        (Λ * x / ((1 - x) * (1 - B * x))) *
          ∑ j ∈ Finset.range (k - 1), (A * x / (1 - B * x)) ^ j) := by
  have h1 := (hasSum_binomGeomSum_mul_pow B (k - 1) hx hBx).mul_left (D * A ^ (k - 1))
  have h2_each : ∀ j ∈ Finset.range (k - 1),
      HasSum (fun n : ℕ ↦ A ^ j * (binomGeomSum B j (n - j) * x ^ n))
        (A ^ j * (x ^ (j + 1) * (1 - B * x)⁻¹ ^ (j + 1) * (1 - x)⁻¹)) :=
    fun j _ ↦ (hasSum_binomGeomSum_mul_pow B j hx hBx).mul_left (A ^ j)
  have h2 := (hasSum_sum h2_each).mul_left Λ
  have hcomb := h1.add h2
  have hval : D * A ^ (k - 1) *
        (x ^ (k - 1 + 1) * (1 - B * x)⁻¹ ^ (k - 1 + 1) * (1 - x)⁻¹) +
      Λ * ∑ j ∈ Finset.range (k - 1),
        A ^ j * (x ^ (j + 1) * (1 - B * x)⁻¹ ^ (j + 1) * (1 - x)⁻¹) =
      (A * x / (1 - B * x)) ^ (k - 1) * (D * x / ((1 - x) * (1 - B * x))) +
        (Λ * x / ((1 - x) * (1 - B * x))) *
          ∑ j ∈ Finset.range (k - 1), (A * x / (1 - B * x)) ^ j := by
    congr 1
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_pow, mul_pow, pow_succ, pow_succ]
      ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_pow, mul_pow, pow_succ, pow_succ]
      ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [doubleRecBound_eq_binomGeomSum D A B Λ hk n, show n + 1 - k = n - (k - 1) by omega, add_mul]
  congr 1
  · ring
  · rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Summability of the generating-function power series
$n \mapsto \mathrm{doubleRecBound}(D, A, B, \Lambda, k, n) x^n$ for $k \ge 1$, $|x| < 1$, and
$|B x| < 1$. -/
theorem summable_doubleRecBound_mul_pow (D A B Λ : ℝ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1) (hBx : |B * x| < 1) :
    Summable (fun n : ℕ ↦ doubleRecBound D A B Λ k n * x ^ n) :=
  (hasSum_doubleRecBound_mul_pow D A B Λ hk hx hBx).summable

/-- Generating-function `tsum` identity for `doubleRecBound` on $|x| < 1$ and $|B x| < 1$ for
every sweep index $k \ge 1$. -/
theorem tsum_doubleRecBound_mul_pow (D A B Λ : ℝ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1) (hBx : |B * x| < 1) :
    ∑' n : ℕ, doubleRecBound D A B Λ k n * x ^ n =
      (A * x / (1 - B * x)) ^ (k - 1) * (D * x / ((1 - x) * (1 - B * x))) +
        (Λ * x / ((1 - x) * (1 - B * x))) *
          ∑ j ∈ Finset.range (k - 1), (A * x / (1 - B * x)) ^ j :=
  (hasSum_doubleRecBound_mul_pow D A B Λ hk hx hBx).tsum_eq

/-- Counterexample refuting the literal hypothesis range $2 \le k < n \le N$ of the double
recurrence lemma: setting $N = 3$, $D = 1$, $A = 1$, $B = 0$, $\Lambda = 0$, and $e^2_3 = 5$ (with
$e^k_n = 0$ elsewhere) satisfies non-negativity, $e^k_0 = 0$ for all $k$, $e^1_{n + 1} \le D +
B e^1_n$ for all $n$, and $e^{k + 1}_{n + 1} \le A e^k_n + B e^{k + 1}_n + \Lambda$ for all
$k \ge 2$ and all $n$, yet $\mathrm{doubleRecBound}(D, A, B, \Lambda, 2, 3) = 1 < 5 = e^2_3$. -/
theorem exists_counterexample_double_rec_literal :
    ∃ (e : ℕ → ℕ → ℝ) (D A B Λ : ℝ) (N k n : ℕ),
      0 ≤ D ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Λ ∧
      2 ≤ k ∧ k < n ∧ n ≤ N ∧
      (∀ i j, 0 ≤ e i j) ∧
      (∀ i, e i 0 = 0) ∧
      (∀ j, e 1 (j + 1) ≤ D + B * e 1 j) ∧
      (∀ i, 2 ≤ i → ∀ j, e (i + 1) (j + 1) ≤ A * e i j + B * e (i + 1) j + Λ) ∧
      doubleRecBound D A B Λ k n < e k n := by
  refine ⟨fun i j ↦ if i = 2 ∧ j = 3 then 5 else 0, 1, 1, 0, 0, 3, 2, 3, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    split_ifs <;> norm_num
  · intro i
    simp
  · intro j
    simp
  · intro i hi j
    dsimp only
    have hi2 : i + 1 ≠ 2 := by omega
    simp only [hi2, false_and, ↓reduceIte, one_mul, zero_mul, add_zero]
    split_ifs <;> norm_num
  · rw [doubleRecBound_def]
    norm_num [Finset.sum_range_succ]

end DoubleRecurrence

/-! ### 4. Single-Step and First-Sweep Affine Recurrences -/

section AffineRecurrences

/-- Finite-horizon comparison bound for a one-step affine scalar recurrence: if $a \ge 0$ and
$e_{k + 1} \le a e_k + c$ for all $1 \le k < K$, then
$e_k \le e_1 a^{k - 1} + c \sum_{j = 0}^{k - 2} a^j$ for every $1 \le k \le K$. -/
theorem affine_rec_le {e : ℕ → ℝ} {a c : ℝ} {K : ℕ}
    (ha : 0 ≤ a)
    (hrec : ∀ k, 1 ≤ k → k < K → e (k + 1) ≤ a * e k + c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    e k ≤ e 1 * a ^ (k - 1) + c * ∑ j ∈ Finset.range (k - 1), a ^ j := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm_lt : m < K := Nat.lt_of_succ_le hkK
    have hm_le : m ≤ K := hm_lt.le
    have hstep := hrec m hm hm_lt
    have hih := ih hm_le
    have hmul : a * e m ≤ a * (e 1 * a ^ (m - 1) + c * ∑ j ∈ Finset.range (m - 1), a ^ j) :=
      mul_le_mul_of_nonneg_left hih ha
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [Nat.add_sub_cancel] at hmul ⊢
    have hsum : a * (e 1 * a ^ r + c * ∑ j ∈ Finset.range r, a ^ j) + c =
        e 1 * a ^ (r + 1) + c * ∑ j ∈ Finset.range (r + 1), a ^ j := by
      rw [Finset.sum_range_succ' _ r, pow_zero, pow_succ]
      have hpow : ∑ j ∈ Finset.range r, a ^ (j + 1) = a * ∑ j ∈ Finset.range r, a ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ pow_succ' a j
      rw [hpow]
      ring
    linarith

/-- Finite-horizon first-sweep bound: if $B \ge 0$, $e_1 \le 0$, and $e_{n + 1} \le D + B e_n$
for all $1 \le n < N$, then $e_n \le D \sum_{i = 0}^{n - 2} B^i$ for every $1 \le n \le N$. -/
theorem first_sweep_rec_le {e : ℕ → ℝ} {D B : ℝ} {N : ℕ}
    (hB : 0 ≤ B) (he1 : e 1 ≤ 0)
    (hrec : ∀ n, 1 ≤ n → n < N → e (n + 1) ≤ D + B * e n)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    e n ≤ D * ∑ i ∈ Finset.range (n - 1), B ^ i := by
  have hrec' : ∀ k, 1 ≤ k → k < N → e (k + 1) ≤ B * e k + D :=
    fun k hk1 hkN ↦ by linarith [hrec k hk1 hkN]
  have haff := affine_rec_le hB hrec' hn1 hnN
  have hnonpos : e 1 * B ^ (n - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he1 (pow_nonneg hB _)
  linarith

end AffineRecurrences

/-! ### 5. Two-Step Linear Recurrence and Characteristic Root -/

section TwoStepRecurrence

/-- Dominant root $\lambda_1(a, b) = \frac{a + \sqrt{a^2 + 4 b}}{2}$ of the characteristic
polynomial $\lambda^2 - a \lambda - b = 0$ associated with a two-step linear recurrence
$e_{k + 1} \le a e_k + b e_{k - 1}$. -/
def charRoot (a b : ℝ) : ℝ :=
  (a + Real.sqrt (a ^ 2 + 4 * b)) / 2

/-- Definitional unfolding of `charRoot`. -/
lemma charRoot_def (a b : ℝ) :
    charRoot a b = (a + Real.sqrt (a ^ 2 + 4 * b)) / 2 :=
  by rfl

/-- When $b = 0$ and $a \ge 0$, the dominant characteristic root reduces to $a$. -/
@[simp, grind =]
lemma charRoot_zero_right {a : ℝ} (ha : 0 ≤ a) :
    charRoot a 0 = a := by
  rw [charRoot_def, mul_zero, add_zero, Real.sqrt_sq ha]
  ring

/-- At $(a, b) = (0, 0)$, the dominant characteristic root vanishes. -/
@[grind =]
lemma charRoot_zero_zero :
    charRoot 0 0 = 0 :=
  charRoot_zero_right le_rfl

/-- Lower bound $a \le \mathrm{charRoot}(a, b)$ whenever $b \ge 0$. -/
lemma le_charRoot {a b : ℝ} (hb : 0 ≤ b) :
    a ≤ charRoot a b := by
  rw [charRoot_def]
  have habs : a ≤ Real.sqrt (a ^ 2 + 4 * b) := by
    calc
      a ≤ |a| := le_abs_self a
      _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
      _ ≤ Real.sqrt (a ^ 2 + 4 * b) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Non-negativity of `charRoot a b` for $a \ge 0$ and $b \ge 0$. -/
lemma charRoot_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ charRoot a b :=
  ha.trans (le_charRoot hb)

/-- Strict positivity of `charRoot a b` when $a \ge 0$, $b \ge 0$, and either $a > 0$ or
$b > 0$. -/
lemma charRoot_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    0 < charRoot a b := by
  rcases hab with ha_pos | hb_pos
  · exact ha_pos.trans_le (le_charRoot hb)
  · rw [charRoot_def]
    have hdisc : 0 < a ^ 2 + 4 * b := by nlinarith [sq_nonneg a]
    have hsqrt : 0 < Real.sqrt (a ^ 2 + 4 * b) := Real.sqrt_pos.mpr hdisc
    linarith

/-- Characteristic quadratic equation $\mathrm{charRoot}(a, b)^2 = a \cdot \mathrm{charRoot}(a, b)
+ b$ for every $a \in \mathbb{R}$ and $b \ge 0$. -/
theorem charRoot_sq {a b : ℝ} (hb : 0 ≤ b) :
    charRoot a b ^ 2 = a * charRoot a b + b := by
  rw [charRoot_def]
  set s := Real.sqrt (a ^ 2 + 4 * b)
  have hdisc : 0 ≤ a ^ 2 + 4 * b := by nlinarith [sq_nonneg a]
  have hsq : s ^ 2 = a ^ 2 + 4 * b := Real.sq_sqrt hdisc
  calc
    ((a + s) / 2) ^ 2 = (a ^ 2 + 2 * a * s + s ^ 2) / 4 := by ring
    _ = (a ^ 2 + 2 * a * s + (a ^ 2 + 4 * b)) / 4 := by rw [hsq]
    _ = a * ((a + s) / 2) + b := by ring

/-- Sharp finite-horizon comparison theorem for a two-step linear recurrence: if $a, b \ge 0$,
$e_1 \le e_0 \cdot \mathrm{charRoot}(a, b)$, and $e_{k + 1} \le a e_k + b e_{k - 1}$ for all
$1 \le k < K$, then $e_k \le e_0 \cdot \mathrm{charRoot}(a, b)^k$ for every $k \le K$. -/
theorem two_step_rec_le_pow_charRoot_of_le {e : ℕ → ℝ} {a b : ℝ} {K : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he1 : e 1 ≤ e 0 * charRoot a b)
    (hrec : ∀ k, 1 ≤ k → k < K → e (k + 1) ≤ a * e k + b * e (k - 1))
    {k : ℕ} (hk : k ≤ K) :
    e k ≤ e 0 * charRoot a b ^ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simpa using he1
    | m + 2 =>
      have hm1_lt : m + 1 < K := Nat.lt_of_succ_le hk
      have hstep := hrec (m + 1) (by omega) hm1_lt
      simp only [Nat.add_sub_cancel] at hstep
      have hih1 : e (m + 1) ≤ e 0 * charRoot a b ^ (m + 1) :=
        ih (m + 1) (by omega) hm1_lt.le
      have hih0 : e m ≤ e 0 * charRoot a b ^ m :=
        ih m (by omega) (by omega)
      calc
        e (m + 2) ≤ a * e (m + 1) + b * e m := hstep
        _ ≤ a * (e 0 * charRoot a b ^ (m + 1)) + b * (e 0 * charRoot a b ^ m) :=
          add_le_add (mul_le_mul_of_nonneg_left hih1 ha) (mul_le_mul_of_nonneg_left hih0 hb)
        _ = e 0 * charRoot a b ^ m * (a * charRoot a b + b) := by
          rw [pow_succ]
          ring
        _ = e 0 * charRoot a b ^ m * charRoot a b ^ 2 := by
          rw [charRoot_sq hb]
        _ = e 0 * charRoot a b ^ (m + 2) := by
          rw [mul_assoc, ← pow_add]

/-- Infinite-horizon comparison theorem for a two-step linear recurrence under the initial-step
condition $e_1 \le e_0 \cdot \mathrm{charRoot}(a, b)$. -/
theorem two_step_rec_le_pow_charRoot {e : ℕ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he1 : e 1 ≤ e 0 * charRoot a b)
    (hrec : ∀ k, 1 ≤ k → e (k + 1) ≤ a * e k + b * e (k - 1))
    (k : ℕ) :
    e k ≤ e 0 * charRoot a b ^ k :=
  two_step_rec_le_pow_charRoot_of_le ha hb he1 (fun j hj _ ↦ hrec j hj) le_rfl

/-- Unconditional finite-horizon bound for a two-step linear recurrence without any constraint on
$e_1$: if $a, b \ge 0$, $\mathrm{charRoot}(a, b) > 0$, and $e_{k + 1} \le a e_k + b e_{k - 1}$ for
all $1 \le k < K$, then
$e_k \le \max(e_0, e_1 / \mathrm{charRoot}(a, b)) \cdot \mathrm{charRoot}(a, b)^k$ for every
$k \le K$. -/
theorem two_step_rec_le_max_mul_pow_charRoot {e : ℕ → ℝ} {a b : ℝ} {K : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < charRoot a b)
    (hrec : ∀ k, 1 ≤ k → k < K → e (k + 1) ≤ a * e k + b * e (k - 1))
    {k : ℕ} (hk : k ≤ K) :
    e k ≤ max (e 0) (e 1 / charRoot a b) * charRoot a b ^ k := by
  let M : ℝ := max (e 0) (e 1 / charRoot a b)
  let e' : ℕ → ℝ
    | 0 => M
    | n + 1 => e (n + 1)
  have he'1 : e' 1 ≤ e' 0 * charRoot a b := by
    change e 1 ≤ M * charRoot a b
    have hdiv : e 1 / charRoot a b ≤ M := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hdiv hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at hmul
  have he'_ge : ∀ n, e n ≤ e' n := by
    intro n
    cases n with
    | zero => exact le_max_left _ _
    | succ _ => exact le_rfl
  have hrec' : ∀ j, 1 ≤ j → j < K → e' (j + 1) ≤ a * e' j + b * e' (j - 1) := by
    intro j hj1 hjK
    calc
      e' (j + 1) = e (j + 1) := by rfl
      _ ≤ a * e j + b * e (j - 1) := hrec j hj1 hjK
      _ ≤ a * e' j + b * e' (j - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (he'_ge j) ha)
          (mul_le_mul_of_nonneg_left (he'_ge (j - 1)) hb)
  exact (he'_ge k).trans (two_step_rec_le_pow_charRoot_of_le ha hb he'1 hrec' hk)

private def erratum2Seq : ℕ → ℝ
  | 0 => 1
  | 1 => 3
  | k + 2 => erratum2Seq (k + 1) + erratum2Seq k

private lemma erratum2Seq_nonneg (k : ℕ) : 0 ≤ erratum2Seq k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [erratum2Seq]
    | 1 => norm_num [erratum2Seq]
    | m + 2 =>
      rw [erratum2Seq]
      exact add_nonneg (ih (m + 1) (by omega)) (ih m (by omega))

/-- Counterexample refuting the literal two-step recurrence bound without the initial-step
hypothesis $e_1 \le e_0 \cdot \mathrm{charRoot}(a, b)$: for $a = b = 1$ and the sequence
$e_0 = 1$, $e_1 = 3$, $e_{k + 2} = e_{k + 1} + e_k$, every $e_k \ge 0$ and
$e_{k + 1} \le a e_k + b e_{k - 1}$ for all $k \ge 1$, yet
$e_0 \cdot \mathrm{charRoot}(1, 1)^2 = \frac{3 + \sqrt{5}}{2} < 4 = e_2$. -/
theorem exists_counterexample_two_step_rec_literal :
    ∃ (e : ℕ → ℝ) (a b : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧
      (∀ k, 0 ≤ e k) ∧
      (∀ k, 1 ≤ k → e (k + 1) ≤ a * e k + b * e (k - 1)) ∧
      e 0 * charRoot a b ^ 2 < e 2 := by
  refine ⟨erratum2Seq, 1, 1, by norm_num, by norm_num, erratum2Seq_nonneg, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp [erratum2Seq]
  · have hsq : charRoot 1 1 ^ 2 = 1 * charRoot 1 1 + 1 :=
      charRoot_sq (by norm_num)
    have hsqrt5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [show erratum2Seq 0 = 1 from rfl, show erratum2Seq 2 = 4 by norm_num [erratum2Seq],
      one_mul, hsq, charRoot_def]
    norm_num at *
    linarith

end TwoStepRecurrence

end Papers.arxiv_2211_05496

end
