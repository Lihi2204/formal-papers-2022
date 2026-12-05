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
public import Papers.arxiv_2207_14407.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Borel Transform and Non-Borel-Summability of the Perturbative Series

Formalization of the Section 2.1 Borel transform and Stokes-ray non-summability results of
`arXiv:2207.14407v2` (`Text-Instanton.tex:100-112`), establishing normalized Borel coefficient
identities and harmonic lower bounds, open-unit-disk convergence of the complex Borel transform
`Asymptotics.borelTransformℂ` of `transseriesCoeff` (Eq. (5), `Text-Instanton.tex:102`),
divergence at the non-perturbative instanton action $t = 1 = S_{\mathrm{np}}$ on the positive real
Stokes ray $\theta = 0$, and failure of classical and absolute Borel summability
(`Asymptotics.HasBorelSum` and `Asymptotics.HasAbsBorelSum`). All results are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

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
- Stokes-ray singularities and non-Borel-summability ($t = 1$ and $t = -1$):
  `not_summable_borelTransform_transseriesCoeff_one`,
  `not_summable_borelTransform_alternating_transseriesCoeff_neg_one`,
  `not_hasBorelSum_transseriesCoeff`, `not_hasAbsBorelSum_transseriesCoeff`.

## Source correspondence

Corresponds to Section 2.1 (`Text-Instanton.tex:100-112`, including Eq. (5) at
`Text-Instanton.tex:102` and Eq. (6) at `Text-Instanton.tex:106`) of
`Text-Instanton.tex` (`arXiv:2207.14407v2`).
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
  | zero => simp [transseriesCoeff_zero_local]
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
    · simp [(transseriesCoeff_pos_local 0).le]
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

end Papers.arxiv_2207_14407
