module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import PaperLib.Analysis.Asymptotics.GevreyBorel.DirectionalBorel
public import Papers.arxiv_2207_14407.ResurgentPartition

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Borel Transform, Analytic Continuation, and Lateral Borel Resummation

Formalization of Section 2.1 and Section 4 Borel transform, Stokes-ray non-summability, analytic
continuation $\widetilde{B\Phi_{p,np}}$, $1$-summability away from the Stokes cuts, and lateral
Borel resummation $S_\theta$ (Eqs. (5), (6), (7), (8), and (26), `Text-Instanton.tex:100-126,
226-234`) of `arXiv:2207.14407v2`.

## Main declarations

- Normalized Borel coefficients & harmonic lower bound:
  `transseriesCoeff_div_factorial_eq`, `transseriesCoeff_div_factorial_ratio`,
  `one_div_four_mul_le_transseriesCoeff_div_factorial`.
- Open-unit-disk Borel transform (Eq. (5)):
  `summable_borelTransform_transseriesCoeff`, `hasSum_borelTransformℂ_transseriesCoeff`,
  `borelTransformℂ_transseriesCoeff_zero`, `borelTransformℂ_transseriesCoeff_ofReal`,
  `summable_borelTransform_real_transseriesCoeff`, `hasSum_borelTransform_transseriesCoeff`,
  `borelTransform_transseriesCoeff_zero`,
  `summable_borelTransform_alternating_transseriesCoeff`,
  `borelTransformℂ_alternating_transseriesCoeff_eq`,
  `summable_borelTransform_real_alternating_transseriesCoeff`,
  `borelTransform_alternating_transseriesCoeff_eq`.
- Stokes-ray singularities and classical non-Borel-summability ($t = 1$ and $t = -1$, Eq. (6)):
  `not_summable_borelTransform_transseriesCoeff_one`,
  `not_summable_borelTransform_alternating_transseriesCoeff_neg_one`,
  `not_hasBorelSum_transseriesCoeff`, `not_hasAbsBorelSum_transseriesCoeff`.
- Analytic continuations $\widetilde{B\Phi_{p,np}}$ and $1$-summability away from the Stokes cuts:
  `borelCutP`, `borelCutNP`, `borelContP`, `borelContNP`,
  `differentiableOn_borelContP`, `differentiableOn_borelContNP`,
  `borelContP_eq_borelTransformℂ`, `borelContNP_eq_borelTransformℂ`,
  `isOneSummableInDir_transseriesCoeff`, `isOneSummable_transseriesCoeff`,
  `isOneSummableInDir_alternating_transseriesCoeff`,
  `isOneSummable_alternating_transseriesCoeff`.
  (Lateral Borel resummation $S_\theta$, Stokes discontinuity, and Eqs. (7), (8), (26)
  transseries identities live in the companion module `Papers.arxiv_2207_14407.LateralBorel`.)

## Source correspondence

Corresponds to Section 2.1 (`Text-Instanton.tex:100-112`, Eqs. (5)–(6), and analytic continuation
in Eq. (7)) of `Text-Instanton.tex` (`arXiv:2207.14407v2`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2207_14407

/-! ### Local Helpers for `transseriesCoeff` -/

private lemma transseriesCoeff_zero_local : transseriesCoeff 0 = 1 := by
  rw [transseriesCoeff_def]; simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul]
  exact div_self (pow_ne_zero 2 (Real.Gamma_pos_of_pos (by norm_num)).ne')

private lemma transseriesCoeff_pos_local (k : ℕ) : 0 < transseriesCoeff k := by
  rw [transseriesCoeff_def]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) 2)
    (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 2))

private lemma transseriesCoeff_eq_factorial_local (k : ℕ) :
    transseriesCoeff k =
      ((Nat.factorial (2 * k) : ℝ) / (4 ^ k * (Nat.factorial k : ℝ))) ^ 2 /
        (Nat.factorial k : ℝ) := by
  rw [transseriesCoeff_def, Real.Gamma_nat_add_half_eq_factorial k, Real.Gamma_nat_eq_factorial k,
    Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma transseriesCoeff_ratio_local (k : ℕ) :
    transseriesCoeff (k + 1) / transseriesCoeff k = (k + 1 / 2 : ℝ) ^ 2 / (k + 1 : ℝ) := by
  rw [transseriesCoeff_def, transseriesCoeff_def]
  have hG1 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG3 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity),
    show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity)]
  field_simp

/-! ### Borel Transform Coefficients and Disk Summability -/

/-- Normalized Borel coefficient identity
$a_0(k) / k! = \left(\frac{(2k)!}{4^k (k!)^2}\right)^2$. -/
theorem transseriesCoeff_div_factorial_eq (k : ℕ) :
    transseriesCoeff k / (Nat.factorial k : ℝ) =
      ((Nat.factorial (2 * k) : ℝ) / (4 ^ k * (Nat.factorial k : ℝ) ^ 2)) ^ 2 := by
  rw [transseriesCoeff_eq_factorial_local]
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

/-- Ratio identity for Borel transform coefficients:
$(a_0(k+1)/(k+1)!) / (a_0(k)/k!) = (k + 1/2)^2 / (k + 1)^2$. -/
theorem transseriesCoeff_div_factorial_ratio (k : ℕ) :
    (transseriesCoeff (k + 1) / (Nat.factorial (k + 1) : ℝ)) /
        (transseriesCoeff k / (Nat.factorial k : ℝ)) =
      ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have ha : transseriesCoeff k ≠ 0 := (transseriesCoeff_pos_local k).ne'
  have hmul : transseriesCoeff (k + 1) =
      ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) * transseriesCoeff k :=
    (div_eq_iff ha).mp (transseriesCoeff_ratio_local k)
  rw [hmul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hk, hk1, ha]

private lemma transseriesCoeff_div_factorial_succ (k : ℕ) :
    transseriesCoeff (k + 1) / (Nat.factorial (k + 1) : ℝ) =
      (((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2) *
        (transseriesCoeff k / (Nat.factorial k : ℝ)) :=
  (div_eq_iff (div_pos (transseriesCoeff_pos_local k)
    (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne').mp (transseriesCoeff_div_factorial_ratio k)

private lemma transseriesCoeff_div_factorial_le_one (k : ℕ) :
    transseriesCoeff k / (Nat.factorial k : ℝ) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb_nn : 0 ≤ transseriesCoeff k / (Nat.factorial k : ℝ) :=
      div_nonneg (transseriesCoeff_pos_local k).le (Nat.cast_nonneg _)
    have hratio : ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos (by positivity))).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    rw [transseriesCoeff_div_factorial_succ]
    exact (mul_le_of_le_one_left hb_nn hratio).trans ih

/-- Harmonic lower bound $1 / (4k) \le a_0(k) / k!$ for all $k \ge 1$. -/
theorem one_div_four_mul_le_transseriesCoeff_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ)) ≤ transseriesCoeff k / (Nat.factorial k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => rw [transseriesCoeff_div_factorial_eq]; norm_num
  | succ k hk_ge ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hratio : (k : ℝ) / ((k : ℝ) + 1) ≤ ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hk1_pos (sq_pos_of_pos hk1_pos)]; nlinarith
    rw [transseriesCoeff_div_factorial_succ]
    refine le_trans ?_ (mul_le_mul hratio ih (by positivity) (by positivity))
    push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; rfl

/-- On the open unit disk $\|w\| < 1$, the complex Borel transform series
$\sum_{k=0}^\infty \frac{w^k}{k!} a_0(k)$ converges. -/
theorem summable_borelTransform_transseriesCoeff {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ ↦ (w ^ k / (Nat.factorial k : ℂ)) * (transseriesCoeff k : ℂ) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw) fun k ↦ ?_
  have hb_nn : 0 ≤ transseriesCoeff k / (Nat.factorial k : ℝ) :=
    div_nonneg (transseriesCoeff_pos_local k).le (Nat.cast_nonneg _)
  have hrew : (w ^ k / (Nat.factorial k : ℂ)) * (transseriesCoeff k : ℂ) =
      w ^ k * ((transseriesCoeff k / (Nat.factorial k : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrew, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb_nn]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) k)
    (transseriesCoeff_div_factorial_le_one k)

/-- On the open unit disk $\|w\| < 1$, the complex Borel transform series of `transseriesCoeff`
sums to `Asymptotics.borelTransformℂ (fun k ↦ (transseriesCoeff k : ℂ)) w`. -/
theorem hasSum_borelTransformℂ_transseriesCoeff {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) * (transseriesCoeff k : ℂ))
      (Asymptotics.borelTransformℂ (fun k ↦ (transseriesCoeff k : ℂ)) w) := by
  rw [Asymptotics.borelTransformℂ_apply]
  exact (summable_borelTransform_transseriesCoeff hw).hasSum

/-- At $w = 0$, the complex Borel transform of `transseriesCoeff` evaluates to $1$. -/
theorem borelTransformℂ_transseriesCoeff_zero :
    Asymptotics.borelTransformℂ (fun k ↦ (transseriesCoeff k : ℂ)) 0 = 1 := by
  rw [Asymptotics.borelTransformℂ_zero_right, transseriesCoeff_zero_local, Complex.ofReal_one]

/-- On $(-1, 1)$, the real Borel transform series $\sum_{k=0}^\infty \frac{\xi^k}{k!} a_0(k)$
converges. -/
theorem summable_borelTransform_real_transseriesCoeff {ξ : ℝ} (hξ : |ξ| < 1) :
    Summable fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • transseriesCoeff k := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg ξ) hξ) fun k ↦ ?_
  have hb_nn : 0 ≤ transseriesCoeff k / (Nat.factorial k : ℝ) :=
    div_nonneg (transseriesCoeff_pos_local k).le (Nat.cast_nonneg _)
  rw [smul_eq_mul, Real.norm_eq_abs,
    show ξ ^ k / (k.factorial : ℝ) * transseriesCoeff k =
      ξ ^ k * (transseriesCoeff k / (Nat.factorial k : ℝ)) by ring,
    abs_mul, abs_pow, abs_of_nonneg hb_nn]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg ξ) k)
    (transseriesCoeff_div_factorial_le_one k)

/-- On $(-1, 1)$, the real Borel transform series of `transseriesCoeff` sums to
`Asymptotics.borelTransform transseriesCoeff ξ`. -/
theorem hasSum_borelTransform_transseriesCoeff {ξ : ℝ} (hξ : |ξ| < 1) :
    HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • transseriesCoeff k)
      (Asymptotics.borelTransform transseriesCoeff ξ) := by
  rw [Asymptotics.borelTransform_apply]
  exact (summable_borelTransform_real_transseriesCoeff hξ).hasSum

/-- At $\xi = 0$, the real Borel transform of `transseriesCoeff` evaluates to $1$. -/
theorem borelTransform_transseriesCoeff_zero :
    Asymptotics.borelTransform transseriesCoeff 0 = 1 := by
  rw [Asymptotics.borelTransform_zero_right, transseriesCoeff_zero_local]

/-- Compatibility between real `Asymptotics.borelTransform` and complex
`Asymptotics.borelTransformℂ` on `transseriesCoeff`. -/
theorem borelTransformℂ_transseriesCoeff_ofReal (ξ : ℝ) :
    ((Asymptotics.borelTransform transseriesCoeff ξ : ℝ) : ℂ) =
      Asymptotics.borelTransformℂ (fun k ↦ (transseriesCoeff k : ℂ)) (ξ : ℂ) :=
  Asymptotics.borelTransformℂ_ofReal transseriesCoeff ξ

/-- On the open unit disk $\|w\| < 1$, the complex Borel transform series
$\sum_{k=0}^\infty \frac{w^k}{k!} (-1)^k a_0(k)$ of the alternating non-perturbative series
converges. -/
theorem summable_borelTransform_alternating_transseriesCoeff {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ ↦
      (w ^ k / (Nat.factorial k : ℂ)) * (((-1 : ℝ) ^ k * transseriesCoeff k : ℝ) : ℂ) := by
  refine (summable_borelTransform_transseriesCoeff (w := -w) (by rwa [norm_neg])).congr
    fun k ↦ ?_
  push_cast
  rw [neg_pow]
  ring

/-- For every $w \in \mathbb{C}$, the complex Borel transform of the alternating non-perturbative
series $(-1)^k a_0(k)$ at $w$ equals the complex Borel transform of `transseriesCoeff` at $-w$. -/
theorem borelTransformℂ_alternating_transseriesCoeff_eq (w : ℂ) :
    Asymptotics.borelTransformℂ
        (fun k ↦ (((-1 : ℝ) ^ k * transseriesCoeff k : ℝ) : ℂ)) w =
      Asymptotics.borelTransformℂ (fun k ↦ (transseriesCoeff k : ℂ)) (-w) := by
  rw [Asymptotics.borelTransformℂ_apply, Asymptotics.borelTransformℂ_apply]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rw [neg_pow]
  ring

/-- On $(-1, 1)$, the real Borel transform series
$\sum_{k=0}^\infty \frac{\xi^k}{k!} (-1)^k a_0(k)$ converges. -/
theorem summable_borelTransform_real_alternating_transseriesCoeff {ξ : ℝ} (hξ : |ξ| < 1) :
    Summable fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • ((-1 : ℝ) ^ k * transseriesCoeff k) := by
  refine (summable_borelTransform_real_transseriesCoeff (ξ := -ξ) (by rwa [abs_neg])).congr
    fun k ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, neg_pow]
  ring

/-- For every $\xi \in \mathbb{R}$, the real Borel transform of the alternating non-perturbative
series $(-1)^k a_0(k)$ at $\xi$ equals the real Borel transform of `transseriesCoeff` at $-\xi$. -/
theorem borelTransform_alternating_transseriesCoeff_eq (ξ : ℝ) :
    Asymptotics.borelTransform (fun k ↦ (-1 : ℝ) ^ k * transseriesCoeff k) ξ =
      Asymptotics.borelTransform transseriesCoeff (-ξ) := by
  rw [Asymptotics.borelTransform_apply, Asymptotics.borelTransform_apply]
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, neg_pow]
  ring

/-! ### Stokes-Ray Singularities and Non-Borel-Summability -/

private lemma not_summable_one_div_natCast_local : ¬ Summable (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  intro hsum
  have hblock : ∀ m : ℕ,
      (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (k : ℝ)) := by
    intro m
    have hcard : (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
      rw [Nat.card_Ico, pow_succ]; omega
    have hle : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
        (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 1 / (k : ℝ) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr
        ((Nat.pow_pos (by norm_num : 0 < 2)).trans_le (Finset.mem_Ico.mp hk).1)
      have hk_le : (k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_Ico.mp hk).2.le
      exact one_div_le_one_div_of_le hk_pos hk_le
    calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [pow_succ]; push_cast; field_simp
      _ = ∑ _ ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (k : ℝ)) := Finset.sum_le_sum hle
  have hpartial : ∀ M : ℕ, (M : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ M), (1 / (k : ℝ)) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : ∑ k ∈ Finset.range (2 ^ (M + 1)), (1 / (k : ℝ)) =
          (∑ k ∈ Finset.range (2 ^ M), (1 / (k : ℝ))) +
            ∑ k ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), (1 / (k : ℝ)) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive (fun k : ℕ ↦ (1 / (k : ℝ))) (Nat.zero_le (2 ^ M))
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))]
      rw [hsplit]
      push_cast
      linarith [hblock M]
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ∑' k : ℕ, 1 / (k : ℝ))
  have hle_tsum : ∑ k ∈ Finset.range (2 ^ M), (1 / (k : ℝ)) ≤ ∑' k : ℕ, 1 / (k : ℝ) :=
    hsum.sum_le_tsum _ fun _ _ ↦ by positivity
  linarith [hpartial M]

/-- At $t = 1 = S_{\mathrm{np}}$ on the positive real Stokes ray $\theta = 0$, the Borel transform
series $\sum_{k=0}^\infty \frac{1^k}{k!} a_0(k)$ diverges by comparison with $\sum 1/(4k)$. -/
theorem not_summable_borelTransform_transseriesCoeff_one :
    ¬ Summable fun k : ℕ ↦ ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) • transseriesCoeff k := by
  intro hsum
  have hle : ∀ k : ℕ, 1 / (4 * (k : ℝ)) ≤
      ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) • transseriesCoeff k := fun k ↦ by
    rw [smul_eq_mul, one_pow]
    rcases k with _ | k
    · simp
    · rw [show (1 : ℝ) / ((k + 1).factorial : ℝ) * transseriesCoeff (k + 1) =
          transseriesCoeff (k + 1) / ((k + 1).factorial : ℝ) by ring]
      exact one_div_four_mul_le_transseriesCoeff_div_factorial (Nat.succ_pos k)
  have h14 : Summable (fun k : ℕ ↦ 1 / (4 * (k : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
  refine not_summable_one_div_natCast_local ((h14.mul_left 4).congr fun k ↦ ?_)
  rcases eq_or_ne (k : ℝ) 0 with hk0 | hk0 <;> [simp [hk0]; field_simp [hk0]]

/-- At $t = -1 = -S_{\mathrm{np}}$ on the negative real Stokes ray $\theta = \pi$, the Borel
transform series $\sum_{k=0}^\infty \frac{(-1)^k}{k!} (-1)^k a_0(k)$ diverges by reduction to
$t = 1$. -/
theorem not_summable_borelTransform_alternating_transseriesCoeff_neg_one :
    ¬ Summable fun k : ℕ ↦
      ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) • ((-1 : ℝ) ^ k * transseriesCoeff k) := by
  intro hsum
  refine not_summable_borelTransform_transseriesCoeff_one (hsum.congr fun k ↦ ?_)
  rw [smul_eq_mul, smul_eq_mul, one_pow]
  calc
    ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * transseriesCoeff k)
        = (((-1 : ℝ) * (-1 : ℝ)) ^ k / (Nat.factorial k : ℝ)) * transseriesCoeff k := by
          rw [mul_pow]; ring
    _ = (1 / (Nat.factorial k : ℝ)) * transseriesCoeff k := by
          rw [show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]

/-- Due to the Borel singularity at $t = 1 = S_{\mathrm{np}}$ on $\mathbb{R}^+$, the formal
perturbative series $\sum a_0(k) g^{2k}$ admits no classical Borel sum along $\mathbb{R}^+$. -/
theorem not_hasBorelSum_transseriesCoeff (B : ℝ → ℝ) (S : ℝ) :
    ¬ Asymptotics.HasBorelSum transseriesCoeff B S := by
  rintro ⟨⟨ρ, hρ, hs⟩, hB, -, -⟩
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
      (transseriesCoeff k / (Nat.factorial k : ℝ))
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound 1 (r := 1) fun k ↦ ?_
    have hb_nn : 0 ≤ transseriesCoeff k / (Nat.factorial k : ℝ) :=
      div_nonneg (transseriesCoeff_pos_local k).le (Nat.cast_nonneg _)
    simpa [p, ContinuousMultilinearMap.norm_mkPiRing, Real.norm_of_nonneg hb_nn] using
      transseriesCoeff_div_factorial_le_one k
  have hp_sum_at : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ ↦ (x ^ k / (Nat.factorial k : ℝ)) • transseriesCoeff k) (p.sum x) :=
    fun x hx ↦ by
      have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_lt_one.mpr hx).trans_le hrad
      convert (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).hasSum_sub hmem using 1
      ext k; simp [p, ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul]; ring
  have hp_an : AnalyticOnNhd ℝ p.sum (Set.Ico 0 1) := p.analyticOnNhd.mono fun ξ hξ ↦ by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hξ.1]
    exact (ENNReal.ofReal_lt_one.mpr hξ.2).trans_le hrad
  have hev : B =ᶠ[𝓝 (0 : ℝ)] p.sum := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min hρ zero_lt_one))
      fun ξ hξ ↦ ?_
    have hξ' : |ξ| < min ρ 1 := by simpa [Real.dist_eq] using hξ
    exact (hs ξ (hξ'.trans_le (min_le_left _ _))).unique
      (hp_sum_at ξ (hξ'.trans_le (min_le_right _ _)))
  have heq : Set.EqOn B p.sum (Set.Ico 0 1) :=
    (hB.mono Set.Ico_subset_Ici_self).eqOn_of_preconnected_of_eventuallyEq hp_an
      isPreconnected_Ico ⟨le_rfl, zero_lt_one⟩ hev
  obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.mp (hB 1 zero_le_one).continuousAt 1 zero_lt_one
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |B 1| + 2 <
      ∑ k ∈ Finset.range N, transseriesCoeff k / (Nat.factorial k : ℝ) := by
    by_contra! hle
    exact not_summable_borelTransform_transseriesCoeff_one <|
      (summable_of_sum_range_le
        (fun k ↦ div_nonneg (transseriesCoeff_pos_local k).le (Nat.cast_nonneg _))
        hle).congr fun k ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hcont_S : Continuous fun ξ : ℝ ↦
      ∑ k ∈ Finset.range N, (transseriesCoeff k / (Nat.factorial k : ℝ)) * ξ ^ k := by fun_prop
  obtain ⟨η, hη, hηS⟩ := Metric.continuousAt_iff.mp (hcont_S.continuousAt (x := 1)) 1 zero_lt_one
  let ξ : ℝ := max (1 / 2) (1 - min (δ / 2) (η / 2))
  have hξ_lt : ξ < 1 := max_lt (by norm_num) (by linarith [lt_min (half_pos hδ) (half_pos hη)])
  have hξ_Ico : ξ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by norm_num) (le_max_left _ _), hξ_lt⟩
  have hξ_dist : dist ξ 1 ≤ min (δ / 2) (η / 2) := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_lt), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - min (δ / 2) (η / 2))]
  have hB_le : B ξ ≤ |B 1| + 1 := by
    have h1 := hδB (hξ_dist.trans_lt (min_lt_of_left_lt (half_lt_self hδ)))
    rw [Real.dist_eq] at h1; linarith [le_abs_self (B 1), abs_lt.mp h1]
  have hS_gt : |B 1| + 1 <
      ∑ k ∈ Finset.range N, (ξ ^ k / (Nat.factorial k : ℝ)) • transseriesCoeff k := by
    have h1 := hηS (hξ_dist.trans_lt (min_lt_of_right_lt (half_lt_self hη)))
    simp only [Real.dist_eq, one_pow, mul_one] at h1
    rw [show (∑ k ∈ Finset.range N, (ξ ^ k / (Nat.factorial k : ℝ)) • transseriesCoeff k) =
      ∑ k ∈ Finset.range N, (transseriesCoeff k / (Nat.factorial k : ℝ)) * ξ ^ k from
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring]
    linarith [(abs_lt.mp h1).1]
  have hp_sum_ξ := hp_sum_at ξ (by rw [abs_of_nonneg hξ_Ico.1]; exact hξ_lt)
  have hS_le_p : (∑ k ∈ Finset.range N, (ξ ^ k / (Nat.factorial k : ℝ)) • transseriesCoeff k) ≤
      p.sum ξ := by
    rw [← hp_sum_ξ.tsum_eq]
    exact hp_sum_ξ.summable.sum_le_tsum (Finset.range N) fun k _ ↦ by
      rw [smul_eq_mul]; exact mul_nonneg (div_nonneg (pow_nonneg hξ_Ico.1 k) (Nat.cast_nonneg _))
        (transseriesCoeff_pos_local k).le
  rw [← heq hξ_Ico] at hS_le_p; linarith

/-- Due to the Borel singularity at $t = 1 = S_{\mathrm{np}}$ on $\mathbb{R}^+$, the formal
perturbative series $\sum a_0(k) g^{2k}$ is not absolutely Borel-summable along $\mathbb{R}^+$. -/
theorem not_hasAbsBorelSum_transseriesCoeff (B : ℝ → ℝ) (S : ℝ) :
    ¬ Asymptotics.HasAbsBorelSum transseriesCoeff B S :=
  fun h ↦ not_hasBorelSum_transseriesCoeff B S h.hasBorelSum

/-! ### Analytic Continuation and Directional $1$-Summability -/

private noncomputable def betaHalfKernel (u : ℝ) : ℝ :=
  u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)

private lemma betaHalfKernel_nonneg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ betaHalfKernel u :=
  mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)

private lemma betaHalfKernel_continuousOn : ContinuousOn betaHalfKernel (Ioo (0 : ℝ) 1) :=
  ((continuousOn_id : ContinuousOn id (Ioo (0 : ℝ) 1)).rpow_const
      fun _ hu ↦ Or.inl hu.1.ne').mul
    (((continuousOn_const.sub continuousOn_id :
        ContinuousOn (fun u : ℝ ↦ 1 - u) (Ioo (0 : ℝ) 1))).rpow_const fun _ hu ↦
      Or.inl (sub_ne_zero.mpr hu.2.ne'))

private lemma integrableOn_betaHalfKernel : IntegrableOn betaHalfKernel (Ioo (0 : ℝ) 1) volume := by
  have hsqrt4 : (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) = 2 := by
    rw [one_div, Real.inv_rpow (by norm_num),
      show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), inv_inv,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : IntegrableOn betaHalfKernel (Ioo (0 : ℝ) (3 / 4)) volume := by
    have hr : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) (Ioo (0 : ℝ) (3 / 4)) volume :=
      (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 3 / 4)
          (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).1.mono_set Ioo_subset_Ioc_self
    refine (hr.const_mul 2).mono'
      ((betaHalfKernel_continuousOn.mono fun u (hu : u ∈ Ioo (0 : ℝ) (3 / 4)) ↦
          ⟨hu.1, hu.2.trans (by norm_num)⟩).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 3 / 4))] with u hu
    have hsub : (1 / 4 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have hle : (1 - u) ^ (-(1 : ℝ) / 2) ≤ 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hsub (by norm_num)).trans hsqrt4.le
    rw [betaHalfKernel, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (by linarith) _)), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu.1.le _)
  have h2 : IntegrableOn betaHalfKernel (Ioo (1 / 4 : ℝ) 1) volume := by
    have hr : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-(1 : ℝ) / 2)) (Ioo (1 / 4 : ℝ) 1) volume := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 : ℝ) / 2)) volume (1 / 4) 1 := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow'
          (a := (0 : ℝ)) (b := 3 / 4) (r := -(1 : ℝ) / 2) (by norm_num)).symm
        convert h0.comp_sub_left 1 using 1 <;> norm_num
      exact hi.1.mono_set Ioo_subset_Ioc_self
    refine (hr.const_mul 2).mono'
      ((betaHalfKernel_continuousOn.mono fun u (hu : u ∈ Ioo (1 / 4 : ℝ) 1) ↦
          ⟨hu.1.trans' (by norm_num), hu.2⟩).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (1 / 4 : ℝ)) (b := 1))] with u hu
    have hle : u ^ (-(1 : ℝ) / 2) ≤ 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1.le (by norm_num)).trans hsqrt4.le
    rw [betaHalfKernel, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  refine (h1.union h2).mono_set fun u hu ↦ ?_
  rcases lt_or_ge u (3 / 4) with hlt | hge
  · exact Or.inl ⟨hu.1, hlt⟩
  · exact Or.inr ⟨by linarith, hu.2⟩

private lemma choose_half_eq_div_gamma (k : ℕ) :
    Ring.choose ((1 : ℝ) / 2 + k - 1) k =
      transseriesCoeff k * Real.Gamma (1 / 2) / Real.Gamma ((k : ℝ) + 1 / 2) := by
  have h := gamma_mul_choose_div_gamma_eq_transseriesCoeff k
  have hG1 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [← h]; field_simp [hG1, hG2]

private lemma choose_half_succ (k : ℕ) :
    Ring.choose ((1 : ℝ) / 2 + (k + 1 : ℕ) - 1) (k + 1) =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * Ring.choose ((1 : ℝ) / 2 + k - 1) k := by
  rw [choose_half_eq_div_gamma (k + 1), choose_half_eq_div_gamma k]
  have hrat : transseriesCoeff (k + 1) =
      ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) * transseriesCoeff k :=
    (div_eq_iff (transseriesCoeff_pos_local k).ne').mp (transseriesCoeff_ratio_local k)
  have hG : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) =
      ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  have hG0 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  rw [hrat, hG]; field_simp [hG0, hk1, hk2]

private lemma choose_half_nonneg (k : ℕ) :
    0 ≤ Ring.choose ((1 : ℝ) / 2 + k - 1) k := by
  rw [choose_half_eq_div_gamma]
  exact div_nonneg (mul_nonneg (transseriesCoeff_pos_local k).le
    (Real.Gamma_pos_of_pos (by norm_num)).le) (Real.Gamma_pos_of_pos (by positivity)).le

private lemma choose_half_sq_eq (k : ℕ) :
    Ring.choose ((1 : ℝ) / 2 + k - 1) k ^ 2 = transseriesCoeff k / (Nat.factorial k : ℝ) := by
  rw [choose_half_eq_div_gamma, transseriesCoeff_def]
  have hG1 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGk : Real.Gamma ((k : ℝ) + 1) = (Nat.factorial k : ℝ) := Real.Gamma_nat_eq_factorial k
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hGk]; field_simp [hG1, hG2, hk]

private lemma choose_half_le_one (k : ℕ) :
    Ring.choose ((1 : ℝ) / 2 + k - 1) k ≤ 1 := by
  have hsq : Ring.choose ((1 : ℝ) / 2 + k - 1) k ^ 2 ≤ 1 ^ 2 := by
    rw [choose_half_sq_eq, one_pow]; exact transseriesCoeff_div_factorial_le_one k
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

private lemma sin_sq_Ioo_image :
    (fun x : ℝ ↦ Real.sin x ^ 2) '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
  ext s; constructor
  · rintro ⟨x, hx, rfl⟩
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
    have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨hx.1.trans' (by linarith [Real.pi_pos]), hx.2⟩
    exact ⟨sq_pos_of_pos hs, by nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hc]⟩
  · intro hs
    refine ⟨Real.arcsin (Real.sqrt s), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs.1), ?_⟩, ?_⟩
    · exact Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' one_pos).mpr (by norm_num; exact hs.2))
    · dsimp only
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs.2.le),
        Real.sq_sqrt hs.1.le]

private lemma two_mul_integral_sin_pow_even (k : ℕ) :
    2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * k) =
      Real.pi * Ring.choose ((1 : ℝ) / 2 + k - 1) k := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    have hred := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [Real.sin_zero, Real.cos_pi_div_two] at hred
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_self, zero_div,
      zero_add] at hred
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hred, mul_left_comm, ih, choose_half_succ]
    push_cast; ring

private lemma integral_pow_mul_betaHalfKernel (k : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ k * betaHalfKernel u =
      Real.pi * Ring.choose ((1 : ℝ) / 2 + k - 1) k := by
  have hcov : ∫ u in Ioo (0 : ℝ) 1, u ^ k * betaHalfKernel u =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * k) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
      (convex_Ioo (0 : ℝ) (Real.pi / 2))
      (fun x _ ↦ ((Real.hasDerivAt_sin x).pow 2 |>.congr_deriv (by ring)).hasDerivWithinAt)
      (fun x hx ↦ (mul_pos (mul_pos two_pos
        (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))))
        (Real.cos_pos_of_mem_Ioo ⟨hx.1.trans' (by linarith [Real.pi_pos]), hx.2⟩)).ne')
      (fun u ↦ u ^ k * betaHalfKernel u)
    change ∫ x in (fun y : ℝ ↦ Real.sin y ^ 2) '' Ioo 0 (Real.pi / 2),
        x ^ k * betaHalfKernel x = _ at hch
    rw [sin_sq_Ioo_image] at hch
    rw [hch, intervalIntegral.integral_of_le (by positivity),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
    have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨hx.1.trans' (by linarith [Real.pi_pos]), hx.2⟩
    have h1 : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    have hsr : (Real.sin x ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sin x)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
    have hcr : (Real.cos x ^ 2) ^ (-(1 : ℝ) / 2) = (Real.cos x)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
    dsimp only [Pi.pow_apply]
    rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos two_pos hs) hc), betaHalfKernel, h1, hsr, hcr,
      pow_mul]
    field_simp [hs.ne', hc.ne']
  exact hcov.trans (two_mul_integral_sin_pow_even k)

/-- Upper-or-left complex cut domain $\mathbb{C} \setminus [1, \infty)$ for
$\widetilde{B\Phi_p}$. -/
def borelCutP : Set ℂ := {t : ℂ | t.im ≠ 0 ∨ t.re < 1}

/-- Membership characterization for `borelCutP`. -/
theorem mem_borelCutP_iff {t : ℂ} : t ∈ borelCutP ↔ t.im ≠ 0 ∨ t.re < 1 := Iff.rfl

/-- Upper-or-right complex cut domain $\mathbb{C} \setminus (-\infty, -1]$ for
$\widetilde{B\Phi_{np}}$. -/
def borelCutNP : Set ℂ := {t : ℂ | t.im ≠ 0 ∨ -1 < t.re}

/-- Membership characterization for `borelCutNP`. -/
theorem mem_borelCutNP_iff {t : ℂ} : t ∈ borelCutNP ↔ t.im ≠ 0 ∨ -1 < t.re := Iff.rfl

private lemma isOpen_borelCutP : IsOpen borelCutP :=
  (Complex.continuous_im.isOpen_preimage _ isOpen_ne).union
    (Complex.continuous_re.isOpen_preimage _ isOpen_Iio)

private lemma isOpen_borelCutNP : IsOpen borelCutNP :=
  (Complex.continuous_im.isOpen_preimage _ isOpen_ne).union
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)

private lemma neg_mem_borelCutP_iff {t : ℂ} : -t ∈ borelCutP ↔ t ∈ borelCutNP := by
  simp only [borelCutP, borelCutNP, Set.mem_ofPred_eq, Complex.neg_im, Complex.neg_re,
    neg_ne_zero, neg_lt]

private lemma ball_zero_one_subset_borelCutP : Metric.ball (0 : ℂ) 1 ⊆ borelCutP := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact Or.inr ((Complex.re_le_norm t).trans_lt ht)

private lemma ball_zero_one_subset_borelCutNP : Metric.ball (0 : ℂ) 1 ⊆ borelCutNP := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact Or.inr (by linarith [(neg_le_abs t.re).trans (Complex.abs_re_le_norm t)])

private lemma sub_mul_mem_slitPlane_of_mem_cut {t : ℂ} (ht : t ∈ borelCutP)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - t * (u : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases ht with him | hre
  · right; simp [mul_ne_zero him hu.1.ne']
  · left
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [hu.1, hu.2, mul_le_of_le_one_right (le_max_left 0 t.re) hu.2.le]

private lemma norm_sub_mul_lower_bound {t₀ : ℂ} (ht₀ : t₀ ∈ borelCutP) :
    ∃ r > 0, ∃ c > 0, ∀ t ∈ Metric.ball t₀ r, ∀ u ∈ Ioo (0 : ℝ) 1,
      c ≤ ‖1 - t * (u : ℂ)‖ ∧ 1 - t * (u : ℂ) ∈ Complex.slitPlane := by
  rcases ht₀ with him | hre
  · let r := |t₀.im| / 2
    let c₀ := 1 / (2 * (‖t₀‖ + r + 1))
    let c := min (1 / 2) ((|t₀.im| / 2) * c₀)
    have hr : 0 < r := half_pos (abs_pos.mpr him)
    have hc₀ : 0 < c₀ := by positivity
    have hc : 0 < c := lt_min (by norm_num) (mul_pos hr hc₀)
    refine ⟨r, hr, c, hc, fun t ht u hu ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have hnorm : ‖t‖ ≤ ‖t₀‖ + r := by
      have := norm_sub_le t₀ t
      rw [norm_sub_rev] at this
      have htri : ‖t‖ ≤ ‖t₀‖ + ‖t - t₀‖ := by
        calc ‖t‖ = ‖t₀ + (t - t₀)‖ := by ring_nf
          _ ≤ ‖t₀‖ + ‖t - t₀‖ := norm_add_le _ _
      linarith
    have him_t : |t₀.im| / 2 ≤ |t.im| := by
      have h1 : |t₀.im - t.im| ≤ ‖t - t₀‖ := by
        simpa [← Complex.sub_im, norm_sub_rev] using Complex.abs_im_le_norm (t₀ - t)
      have h3 : |t₀.im| - |t.im| ≤ |t₀.im - t.im| := abs_sub_abs_le_abs_sub _ _
      have hr_eq : r = |t₀.im| / 2 := rfl
      linarith
    have him_ne : t.im ≠ 0 := abs_pos.mp (hr.trans_le him_t)
    refine ⟨?_, sub_mul_mem_slitPlane_of_mem_cut (Or.inl him_ne) hu⟩
    rcases le_or_gt u c₀ with hle | hgt
    · have htu : ‖t * (u : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        calc ‖t‖ * u ≤ (‖t₀‖ + r) * c₀ := mul_le_mul hnorm hle hu.1.le (by positivity)
          _ ≤ 1 / 2 := by
            dsimp only [c₀]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [norm_nonneg t₀]
      have htri : ‖(1 : ℂ)‖ - ‖t * (u : ℂ)‖ ≤ ‖1 - t * (u : ℂ)‖ := norm_sub_norm_le _ _
      rw [norm_one] at htri
      exact (min_le_left _ _).trans (by linarith)
    · have him_lb : ‖1 - t * (u : ℂ)‖ ≥ |t.im| * u := by
        have h := Complex.abs_im_le_norm (1 - t * (u : ℂ))
        simpa [abs_mul, abs_of_pos hu.1] using h
      exact (min_le_right _ _).trans
        (le_trans (mul_le_mul him_t hgt.le hc₀.le (abs_nonneg _)) him_lb)
  · let r := (1 - t₀.re) / 2
    let c := min 1 r
    have hr : 0 < r := half_pos (sub_pos.mpr hre)
    have hc : 0 < c := lt_min one_pos hr
    refine ⟨r, hr, c, hc, fun t ht u hu ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have hre_t : t.re < 1 - r := by
      have h1 : t.re - t₀.re ≤ ‖t - t₀‖ := Complex.re_le_norm (t - t₀)
      have hr_eq : r = (1 - t₀.re) / 2 := rfl
      linarith
    have hre_lb : c ≤ (1 - t * (u : ℂ)).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      rcases le_or_gt t.re 0 with hle | hgt
      · have : 0 ≤ -(t.re * u) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hle hu.1.le)
        exact (min_le_left _ _).trans (by linarith)
      · have : t.re * u ≤ 1 - r := by
          calc t.re * u ≤ (1 - r) * 1 := mul_le_mul hre_t.le hu.2.le hu.1.le (by linarith)
            _ = 1 - r := mul_one _
        exact (min_le_right _ _).trans (by linarith)
    exact ⟨hre_lb.trans (Complex.re_le_norm _),
      sub_mul_mem_slitPlane_of_mem_cut (Or.inr (by linarith)) hu⟩

/-- Analytic continuation $\widetilde{B\Phi_p}(t) = \frac{1}{\pi}\int_0^1 u^{-1/2}(1-u)^{-1/2}
(1 - t u)^{-1/2}\,du$ of the perturbative Borel transform to $\mathbb{C} \setminus [1, \infty)$. -/
noncomputable def borelContP (t : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ u in Ioo (0 : ℝ) 1,
      ((betaHalfKernel u : ℝ) : ℂ) * (1 - t * (u : ℂ)) ^ (-(1 : ℂ) / 2)

/-- Evaluation formula for `borelContP`. -/
theorem borelContP_apply (t : ℂ) :
    borelContP t =
      (Real.pi : ℂ)⁻¹ *
        ∫ u in Ioo (0 : ℝ) 1,
          ((u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            (1 - t * (u : ℂ)) ^ (-(1 : ℂ) / 2) := by
  rw [borelContP]
  simp only [betaHalfKernel]

/-- Analytic continuation $\widetilde{B\Phi_{np}}(t) = \widetilde{B\Phi_p}(-t)$ of the
non-perturbative Borel transform to $\mathbb{C} \setminus (-\infty, -1]$. -/
noncomputable def borelContNP (t : ℂ) : ℂ := borelContP (-t)

/-- Evaluation formula for `borelContNP`. -/
theorem borelContNP_apply (t : ℂ) : borelContNP t = borelContP (-t) := by
  rw [borelContNP]

private lemma norm_cpow_neg_half_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : c ≤ ‖z‖) :
    ‖z ^ (-(1 : ℂ) / 2)‖ ≤ c ^ (-(1 : ℝ) / 2) := by
  rw [show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos hc hz (by norm_num)

private lemma norm_cpow_neg_three_halves_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : c ≤ ‖z‖) :
    ‖z ^ (-(3 : ℂ) / 2)‖ ≤ c ^ (-(3 : ℝ) / 2) := by
  rw [show (-(3 : ℂ) / 2) = ((-(3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos hc hz (by norm_num)

private lemma borelContP_integrand_aestronglyMeasurable {t : ℂ} (ht : t ∈ borelCutP) :
    AEStronglyMeasurable
      (fun u : ℝ ↦ ((betaHalfKernel u : ℝ) : ℂ) * (1 - t * (u : ℂ)) ^ (-(1 : ℂ) / 2))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont_w : ContinuousOn (fun u : ℝ ↦ ((betaHalfKernel u : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn betaHalfKernel_continuousOn
  have hcont_c : ContinuousOn (fun u : ℝ ↦ (1 - t * (u : ℂ)) ^ (-(1 : ℂ) / 2))
      (Ioo (0 : ℝ) 1) := by
    intro u hu
    have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - t * z) ^ (-(1 : ℂ) / 2)) (u : ℂ) :=
      ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const t).mul differentiableAt_id)).cpow_const
        (by simpa using sub_mul_mem_slitPlane_of_mem_cut ht hu)
    exact (hdiff.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact (hcont_w.mul hcont_c).aestronglyMeasurable measurableSet_Ioo

private lemma borelContP_integrableOn {t : ℂ} (ht : t ∈ borelCutP) :
    IntegrableOn
      (fun u : ℝ ↦ ((betaHalfKernel u : ℝ) : ℂ) * (1 - t * (u : ℂ)) ^ (-(1 : ℂ) / 2))
      (Ioo (0 : ℝ) 1) volume := by
  obtain ⟨r, hr, c, hc, hbd⟩ := norm_sub_mul_lower_bound ht
  refine (integrableOn_betaHalfKernel.const_mul (c ^ (-(1 : ℝ) / 2))).mono'
    (borelContP_integrand_aestronglyMeasurable ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hzu := hbd t (Metric.mem_ball_self hr) u hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaHalfKernel_nonneg hu),
    mul_comm (c ^ (-(1 : ℝ) / 2))]
  exact mul_le_mul_of_nonneg_left (norm_cpow_neg_half_le hc hzu.1) (betaHalfKernel_nonneg hu)

/-- The analytic continuation $\widetilde{B\Phi_p}$ is complex differentiable on
$\mathbb{C} \setminus [1, \infty)$ (`borelCutP`). -/
theorem differentiableOn_borelContP : DifferentiableOn ℂ borelContP borelCutP := by
  intro t₀ ht₀
  obtain ⟨r, hr, c, hc, hbd⟩ := norm_sub_mul_lower_bound ht₀
  let F : ℂ → ℝ → ℂ := fun t u ↦
    ((betaHalfKernel u : ℝ) : ℂ) * (1 - t * (u : ℂ)) ^ (-(1 : ℂ) / 2)
  let F' : ℂ → ℝ → ℂ := fun t u ↦
    ((betaHalfKernel u : ℝ) : ℂ) * ((1 / 2 : ℂ) * (u : ℂ) *
      (1 - t * (u : ℂ)) ^ (-(3 : ℂ) / 2))
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (F t) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    filter_upwards [isOpen_borelCutP.mem_nhds ht₀] with t ht
    exact borelContP_integrand_aestronglyMeasurable ht
  have hF_int : Integrable (F t₀) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    borelContP_integrableOn ht₀
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (F' t₀) (Ioo (0 : ℝ) 1) := by
      have hw : ContinuousOn (fun u : ℝ ↦ ((betaHalfKernel u : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
        Complex.continuous_ofReal.comp_continuousOn betaHalfKernel_continuousOn
      have hc3 : ContinuousOn (fun u : ℝ ↦ (1 - t₀ * (u : ℂ)) ^ (-(3 : ℂ) / 2))
          (Ioo (0 : ℝ) 1) := by
        intro u hu
        have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - t₀ * z) ^ (-(3 : ℂ) / 2)) (u : ℂ) :=
          ((differentiableAt_const (1 : ℂ)).sub
            ((differentiableAt_const t₀).mul differentiableAt_id)).cpow_const
            (by simpa using sub_mul_mem_slitPlane_of_mem_cut ht₀ hu)
        exact (hdiff.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
      exact hw.mul ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hc3)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ t ∈ Metric.ball t₀ r,
      ‖F' t u‖ ≤ ((1 / 2 : ℝ) * c ^ (-(3 : ℝ) / 2)) * betaHalfKernel u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu t ht
    have hzu := (hbd t ht u hu).1
    have h1 : ‖((1 / 2 : ℂ) * (u : ℂ))‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact mul_le_of_le_one_right (by norm_num) hu.2.le
    calc ‖F' t u‖ = ‖((betaHalfKernel u : ℝ) : ℂ)‖ *
          (‖(1 / 2 : ℂ) * (u : ℂ)‖ * ‖(1 - t * (u : ℂ)) ^ (-(3 : ℂ) / 2)‖) := by
          simp only [F', norm_mul]
      _ ≤ betaHalfKernel u * ((1 / 2 : ℝ) * c ^ (-(3 : ℝ) / 2)) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (betaHalfKernel_nonneg hu)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h1 (norm_cpow_neg_three_halves_le hc hzu) (norm_nonneg _) (by norm_num))
            (betaHalfKernel_nonneg hu)
      _ = ((1 / 2 : ℝ) * c ^ (-(3 : ℝ) / 2)) * betaHalfKernel u := mul_comm _ _
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ t ∈ Metric.ball t₀ r,
      HasDerivAt (F · u) (F' t u) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu t ht
    have hlin : HasDerivAt (fun x : ℂ ↦ 1 - x * (u : ℂ)) (-(u : ℂ)) t := by
      simpa using ((hasDerivAt_id t).mul_const (u : ℂ)).const_sub (1 : ℂ)
    have hcp := (hlin.cpow_const (c := -(1 : ℂ) / 2)
      (hbd t ht u hu).2).const_mul ((betaHalfKernel u : ℝ) : ℂ)
    refine hcp.congr_deriv ?_
    rw [show (-(1 : ℂ) / 2 - 1) = -(3 : ℂ) / 2 by ring]
    simp only [F']; ring
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hr)
    hF_meas hF_int hF'_meas h_bound
    (integrableOn_betaHalfKernel.const_mul ((1 / 2 : ℝ) * c ^ (-(3 : ℝ) / 2))) h_diff).2
  have hd_mul := hder.const_mul ((Real.pi : ℂ)⁻¹)
  exact hd_mul.differentiableAt.differentiableWithinAt

/-- The analytic continuation $\widetilde{B\Phi_{np}}$ is complex differentiable on
$\mathbb{C} \setminus (-\infty, -1]$ (`borelCutNP`). -/
theorem differentiableOn_borelContNP : DifferentiableOn ℂ borelContNP borelCutNP :=
  differentiableOn_borelContP.comp differentiable_neg.differentiableOn
    fun _ hx ↦ neg_mem_borelCutP_iff.mpr hx

/-- On the open unit disk $\|w\| < 1$, $\widetilde{B\Phi_p}(w)$ agrees identically with the
convergent complex Borel transform series $B\Phi_p(w) = \sum_{k=0}^\infty \frac{a_0(k)}{k!} w^k$
(`Asymptotics.borelTransformℂ`). -/
theorem borelContP_eq_borelTransformℂ {w : ℂ} (hw : ‖w‖ < 1) :
    borelContP w = Asymptotics.borelTransformℂ (fun k ↦ (transseriesCoeff k : ℂ)) w := by
  let g : ℕ → ℝ → ℂ := fun k u ↦
    ((betaHalfKernel u : ℝ) : ℂ) * ((Ring.choose ((1 : ℝ) / 2 + k - 1) k : ℝ) : ℂ) *
      (w * (u : ℂ)) ^ k
  have hg_int : ∀ k : ℕ, Integrable (g k) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro k
    refine (integrableOn_betaHalfKernel.const_mul (‖w‖ ^ k)).mono' ?_ ?_
    · have hcont_w : ContinuousOn (fun u : ℝ ↦ ((betaHalfKernel u : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
        Complex.continuous_ofReal.comp_continuousOn betaHalfKernel_continuousOn
      have hcont_g : ContinuousOn (g k) (Ioo (0 : ℝ) 1) :=
        (hcont_w.mul continuousOn_const).mul
          ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).pow k)
      exact hcont_g.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hwu : ‖w * (u : ℂ)‖ ≤ ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        exact mul_le_of_le_one_right (norm_nonneg w) hu.2.le
      calc ‖g k u‖ = betaHalfKernel u *
            (Ring.choose ((1 : ℝ) / 2 + k - 1) k * ‖w * (u : ℂ)‖ ^ k) := by
            simp only [g, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (betaHalfKernel_nonneg hu),
              Real.norm_of_nonneg (choose_half_nonneg k)]; ring
        _ ≤ betaHalfKernel u * (1 * ‖w‖ ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (choose_half_le_one k) (pow_le_pow_left₀ (norm_nonneg _) hwu k)
                (by positivity) (by norm_num)) (betaHalfKernel_nonneg hu)
        _ = ‖w‖ ^ k * betaHalfKernel u := by ring
  have h_sum_norm : Summable fun k : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, ‖g k u‖ := by
    refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left Real.pi)
    have hle : ∫ u in Ioo (0 : ℝ) 1, ‖g k u‖ ≤
        ∫ u in Ioo (0 : ℝ) 1, ‖w‖ ^ k * betaHalfKernel u := by
      refine setIntegral_mono_on (hg_int k).norm
        (integrableOn_betaHalfKernel.const_mul (‖w‖ ^ k)) measurableSet_Ioo fun u hu ↦ ?_
      have hwu : ‖w * (u : ℂ)‖ ≤ ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        exact mul_le_of_le_one_right (norm_nonneg w) hu.2.le
      calc ‖g k u‖ = betaHalfKernel u *
            (Ring.choose ((1 : ℝ) / 2 + k - 1) k * ‖w * (u : ℂ)‖ ^ k) := by
            simp only [g, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (betaHalfKernel_nonneg hu),
              Real.norm_of_nonneg (choose_half_nonneg k)]; ring
        _ ≤ betaHalfKernel u * (1 * ‖w‖ ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (choose_half_le_one k) (pow_le_pow_left₀ (norm_nonneg _) hwu k)
                (by positivity) (by norm_num)) (betaHalfKernel_nonneg hu)
        _ = ‖w‖ ^ k * betaHalfKernel u := by ring
    refine hle.trans_eq ?_
    rw [integral_const_mul, show ∫ u in Ioo (0 : ℝ) 1, betaHalfKernel u =
      ∫ u in Ioo (0 : ℝ) 1, u ^ 0 * betaHalfKernel u by simp, integral_pow_mul_betaHalfKernel 0]
    simp; ring
  have hpoint : ∀ u ∈ Ioo (0 : ℝ) 1,
      ((betaHalfKernel u : ℝ) : ℂ) * (1 - w * (u : ℂ)) ^ (-(1 : ℂ) / 2) = ∑' k : ℕ, g k u := by
    intro u hu
    have hwu : w * (u : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_right (norm_nonneg w) hu.2.le).trans_lt hw
    have hps := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℂ)).hasSum hwu
    simp only [zero_add] at hps
    have hcp : (1 - w * (u : ℂ)) ^ (-(1 : ℂ) / 2) = 1 / (1 - w * (u : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [show (-(1 : ℂ) / 2) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg,
        show (1 / 2 : ℂ) = 2⁻¹ by norm_num, one_div]
    rw [hcp, ← hps.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hch : (((Ring.choose ((1 : ℝ) / 2 + k - 1) k : ℝ) : ℂ)) =
        Ring.choose ((1 / 2 : ℂ) + (k : ℂ) - 1) k := by
      simpa using Ring.map_choose (Complex.ofRealHom) ((1 : ℝ) / 2 + k - 1) k
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, g]
    rw [← hch]
    push_cast
    ring
  have h_ae : (fun u : ℝ ↦ ((betaHalfKernel u : ℝ) : ℂ) * (1 - w * (u : ℂ)) ^ (-(1 : ℂ) / 2)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun u ↦ ∑' k : ℕ, g k u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hpoint u hu
  rw [borelContP, integral_congr_ae h_ae,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int h_sum_norm,
    ← tsum_mul_left, Asymptotics.borelTransformℂ_apply]
  refine tsum_congr fun k ↦ ?_
  have hint_eq : ∫ u in Ioo (0 : ℝ) 1, g k u =
      ((Real.pi * Ring.choose ((1 : ℝ) / 2 + k - 1) k ^ 2 : ℝ) : ℂ) * w ^ k := by
    have hrew : (fun u : ℝ ↦ g k u) = fun u : ℝ ↦
        (((Ring.choose ((1 : ℝ) / 2 + k - 1) k : ℝ) : ℂ) * w ^ k) *
          ((u ^ k * betaHalfKernel u : ℝ) : ℂ) := by
      ext u; simp only [g]; push_cast; ring
    rw [hrew, integral_const_mul, integral_complex_ofReal, integral_pow_mul_betaHalfKernel k]
    push_cast; ring
  rw [hint_eq, choose_half_sq_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [hpi]

/-- On the open unit disk $\|w\| < 1$, $\widetilde{B\Phi_{np}}(w)$ agrees identically with
`Asymptotics.borelTransformℂ` of the alternating non-perturbative series
$(-1)^k a_0(k)$. -/
theorem borelContNP_eq_borelTransformℂ {w : ℂ} (hw : ‖w‖ < 1) :
    borelContNP w =
      Asymptotics.borelTransformℂ (fun k ↦ (((-1 : ℝ) ^ k * transseriesCoeff k : ℝ) : ℂ)) w := by
  rw [borelContNP, borelContP_eq_borelTransformℂ (w := -w) (by rwa [norm_neg]),
    borelTransformℂ_alternating_transseriesCoeff_eq]

private lemma norm_sub_mul_exp_lower_bound {θ : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1) :
    ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ u ∈ Ioo (0 : ℝ) 1,
      c ≤ ‖1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)‖ := by
  have hsq_norm : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hre_eq : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ :=
    Complex.exp_ofReal_mul_I_re θ
  have him_eq : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ :=
    Complex.exp_ofReal_mul_I_im θ
  rcases le_or_gt (Real.cos θ) 0 with hre | hre
  · refine ⟨1, one_pos, fun t ht u hu ↦ ?_⟩
    have h1 : 1 ≤ (1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, hre_eq]
      nlinarith [mul_nonneg ht hu.1.le]
    exact h1.trans (Complex.re_le_norm _)
  · have him_ne : Real.sin θ ≠ 0 := by
      intro him
      apply hθ
      have hre_sq : Real.cos θ ^ 2 = 1 := by
        have := hsq_norm
        rw [him] at this
        linarith
      have hcos1 : Real.cos θ = 1 := by
        rcases sq_eq_one_iff.mp hre_sq with h | h <;> [exact h; linarith]
      apply Complex.ext
      · rw [hre_eq, hcos1, Complex.one_re]
      · rw [him_eq, him, Complex.one_im]
    refine ⟨|Real.sin θ|, abs_pos.mpr him_ne, fun t ht u hu ↦ ?_⟩
    have hnormSq : ‖1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)‖ ^ 2 =
        (t * u - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
        zero_sub, mul_zero, add_zero, hre_eq, him_eq]
      linear_combination ((t * u) ^ 2 - 1) * hsq_norm
    have hle : |Real.sin θ| ^ 2 ≤
        ‖1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)‖ ^ 2 := by
      rw [hnormSq, sq_abs]
      linarith [sq_nonneg (t * u - Real.cos θ)]
    exact le_of_sq_le_sq hle (norm_nonneg _)

private lemma directionalRayAngle_subset_borelCutP {θ : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1) :
    Asymptotics.directionalRayAngle θ ⊆ borelCutP := by
  intro w hw
  rw [Asymptotics.mem_directionalRayAngle_iff] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact Or.inr (by simp)
  · by_cases him : Real.sin θ = 0
    · right
      have hsq : Real.cos θ ^ 2 = 1 := by
        have := Real.cos_sq_add_sin_sq θ
        rw [him] at this
        linarith
      have hre_ne1 : Real.cos θ ≠ 1 := by
        intro h1
        apply hθ
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, h1, Complex.one_re]
        · rw [Complex.exp_ofReal_mul_I_im, him, Complex.one_im]
      have hre_neg1 : Real.cos θ = -1 := by
        rcases sq_eq_one_iff.mp hsq with h | h <;> [exact absurd h hre_ne1; exact h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, hre_neg1]
      linarith
    · left
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_ne_zero ht_pos.ne' him

/-- For every direction $\theta$ avoiding the positive real Stokes ray ($e^{i\theta} \ne 1$), the
formal perturbative series $\sum_{k=0}^\infty a_0(k) z^k$ is directionally $1$-summable. -/
theorem isOneSummableInDir_transseriesCoeff {θ : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1) :
    Asymptotics.IsOneSummableInDir (fun k ↦ (transseriesCoeff k : ℂ)) θ := by
  obtain ⟨c, hc, hbd⟩ := norm_sub_mul_exp_lower_bound hθ
  refine Asymptotics.isOneSummableInDir_of_continuation (r := 1) (U := borelCutP)
    (B := borelContP) (M := c ^ (-(1 : ℝ) / 2)) (σ := 0) one_pos isOpen_borelCutP
    (directionalRayAngle_subset_borelCutP hθ) differentiableOn_borelContP ?_ ?_
  · intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨?_, ?_⟩
    · exact (summable_borelTransform_transseriesCoeff hw1).congr fun k ↦ by ring
    · rw [borelContP_eq_borelTransformℂ hw1, Asymptotics.borelTransformℂ_apply,
        PowerSeries.evalAt_def]
      exact tsum_congr fun k ↦ by
        rw [PowerSeries.coeff_borelTransform_eq_div, PowerSeries.coeff_mk]; ring
  · intro t ht
    rw [zero_mul, Real.exp_zero, mul_one, borelContP, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hint_le : ‖∫ u in Ioo (0 : ℝ) 1, ((betaHalfKernel u : ℝ) : ℂ) *
        (1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ ≤
        Real.pi * c ^ (-(1 : ℝ) / 2) := by
      calc ‖∫ u in Ioo (0 : ℝ) 1, ((betaHalfKernel u : ℝ) : ℂ) *
              (1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖
          ≤ ∫ u in Ioo (0 : ℝ) 1, ‖((betaHalfKernel u : ℝ) : ℂ) *
              (1 - ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioo (0 : ℝ) 1, c ^ (-(1 : ℝ) / 2) * betaHalfKernel u := by
            refine setIntegral_mono_on ?_ (integrableOn_betaHalfKernel.const_mul _)
              measurableSet_Ioo fun u hu ↦ ?_
            · have htmem : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ borelCutP :=
                directionalRayAngle_subset_borelCutP hθ ⟨t, ht, rfl⟩
              exact (borelContP_integrableOn htmem).norm
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaHalfKernel_nonneg hu),
                mul_comm (c ^ (-(1 : ℝ) / 2))]
              exact mul_le_mul_of_nonneg_left (norm_cpow_neg_half_le hc (hbd t ht u hu))
                (betaHalfKernel_nonneg hu)
        _ = Real.pi * c ^ (-(1 : ℝ) / 2) := by
            rw [integral_const_mul, show ∫ u in Ioo (0 : ℝ) 1, betaHalfKernel u =
              ∫ u in Ioo (0 : ℝ) 1, u ^ 0 * betaHalfKernel u by simp,
              integral_pow_mul_betaHalfKernel 0]
            simp; ring
    calc Real.pi⁻¹ * _ ≤ Real.pi⁻¹ * (Real.pi * c ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
      _ = c ^ (-(1 : ℝ) / 2) := by field_simp [Real.pi_pos.ne']

/-- The formal perturbative series $\sum_{k=0}^\infty a_0(k) z^k$ is $1$-summable (with
unique exceptional direction $u = 1 \in S^1$, the positive real Stokes ray $\theta = 0$). -/
theorem isOneSummable_transseriesCoeff :
    Asymptotics.IsOneSummable (fun k ↦ (transseriesCoeff k : ℂ)) := by
  refine Asymptotics.isOneSummable_of_finite_exceptions
    ({⟨1, by simp⟩} : Finset (Metric.sphere (0 : ℂ) 1)) fun u hu ↦ ?_
  have hmem := u.2
  rw [Metric.mem_sphere, dist_zero_right] at hmem
  have him : ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = u := by
    refine ⟨Complex.arg u, ?_⟩
    simpa [hmem] using Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  obtain ⟨θ, hθ⟩ := him
  refine ⟨θ, hθ, isOneSummableInDir_transseriesCoeff ?_⟩
  rw [hθ]
  intro h1
  apply hu
  simp only [Finset.mem_singleton, Subtype.ext_iff]
  exact h1

/-- For every direction $\theta$ avoiding the negative real Stokes ray ($e^{i\theta} \ne -1$),
the formal alternating non-perturbative series $\sum_{k=0}^\infty (-1)^k a_0(k) z^k$ is
directionally $1$-summable. -/
theorem isOneSummableInDir_alternating_transseriesCoeff {θ : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) ≠ -1) :
    Asymptotics.IsOneSummableInDir
      (fun k ↦ (((-1 : ℝ) ^ k * transseriesCoeff k : ℝ) : ℂ)) θ := by
  have hθ_shift : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    exact fun h ↦ hθ (neg_eq_iff_eq_neg.mp h)
  have hexp_neg : -Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  obtain ⟨c, hc, hbd⟩ := norm_sub_mul_exp_lower_bound hθ_shift
  have hray_np : Asymptotics.directionalRayAngle θ ⊆ borelCutNP := by
    intro w hw
    rw [Asymptotics.mem_directionalRayAngle_iff] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    rw [← neg_mem_borelCutP_iff, show -((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (t : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) by rw [← hexp_neg]; ring]
    exact directionalRayAngle_subset_borelCutP hθ_shift ⟨t, ht, rfl⟩
  refine Asymptotics.isOneSummableInDir_of_continuation (r := 1) (U := borelCutNP)
    (B := borelContNP) (M := c ^ (-(1 : ℝ) / 2)) (σ := 0) one_pos isOpen_borelCutNP
    hray_np differentiableOn_borelContNP ?_ ?_
  · intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨?_, ?_⟩
    · exact (summable_borelTransform_alternating_transseriesCoeff hw1).congr fun k ↦ by ring
    · rw [borelContNP_eq_borelTransformℂ hw1, Asymptotics.borelTransformℂ_apply,
        PowerSeries.evalAt_def]
      exact tsum_congr fun k ↦ by
        rw [PowerSeries.coeff_borelTransform_eq_div, PowerSeries.coeff_mk]; ring
  · intro t ht
    rw [zero_mul, Real.exp_zero, mul_one, borelContNP,
      show -((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (t : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) by rw [← hexp_neg]; ring,
      borelContP, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hint_le : ‖∫ u in Ioo (0 : ℝ) 1, ((betaHalfKernel u : ℝ) : ℂ) *
        (1 - ((t : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) * (u : ℂ)) ^
          (-(1 : ℂ) / 2)‖ ≤
        Real.pi * c ^ (-(1 : ℝ) / 2) := by
      calc ‖∫ u in Ioo (0 : ℝ) 1, ((betaHalfKernel u : ℝ) : ℂ) *
              (1 - ((t : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) * (u : ℂ)) ^
                (-(1 : ℂ) / 2)‖
          ≤ ∫ u in Ioo (0 : ℝ) 1, ‖((betaHalfKernel u : ℝ) : ℂ) *
              (1 - ((t : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) * (u : ℂ)) ^
                (-(1 : ℂ) / 2)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioo (0 : ℝ) 1, c ^ (-(1 : ℝ) / 2) * betaHalfKernel u := by
            refine setIntegral_mono_on ?_ (integrableOn_betaHalfKernel.const_mul _)
              measurableSet_Ioo fun u hu ↦ ?_
            · have htmem :
                  (t : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) ∈ borelCutP :=
                directionalRayAngle_subset_borelCutP hθ_shift ⟨t, ht, rfl⟩
              exact (borelContP_integrableOn htmem).norm
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaHalfKernel_nonneg hu),
                mul_comm (c ^ (-(1 : ℝ) / 2))]
              exact mul_le_mul_of_nonneg_left (norm_cpow_neg_half_le hc (hbd t ht u hu))
                (betaHalfKernel_nonneg hu)
        _ = Real.pi * c ^ (-(1 : ℝ) / 2) := by
            rw [integral_const_mul, show ∫ u in Ioo (0 : ℝ) 1, betaHalfKernel u =
              ∫ u in Ioo (0 : ℝ) 1, u ^ 0 * betaHalfKernel u by simp,
              integral_pow_mul_betaHalfKernel 0]
            simp; ring
    calc Real.pi⁻¹ * _ ≤ Real.pi⁻¹ * (Real.pi * c ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
      _ = c ^ (-(1 : ℝ) / 2) := by field_simp [Real.pi_pos.ne']

/-- The formal alternating non-perturbative series $\sum_{k=0}^\infty (-1)^k a_0(k) z^k$ is
$1$-summable (with unique exceptional direction $u = -1 \in S^1$, the negative real Stokes ray
$\theta = \pi$). -/
theorem isOneSummable_alternating_transseriesCoeff :
    Asymptotics.IsOneSummable
      (fun k ↦ (((-1 : ℝ) ^ k * transseriesCoeff k : ℝ) : ℂ)) := by
  refine Asymptotics.isOneSummable_of_finite_exceptions
    ({⟨-1, by simp⟩} : Finset (Metric.sphere (0 : ℂ) 1)) fun u hu ↦ ?_
  have hmem := u.2
  rw [Metric.mem_sphere, dist_zero_right] at hmem
  have harg : Complex.exp (((Complex.arg (u : ℂ) : ℝ) : ℂ) * Complex.I) = u := by
    simpa [hmem] using Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  refine ⟨Complex.arg (u : ℂ), harg, isOneSummableInDir_alternating_transseriesCoeff ?_⟩
  rw [harg]
  intro h1
  apply hu
  simp only [Finset.mem_singleton, Subtype.ext_iff]
  exact h1

end Papers.arxiv_2207_14407

