module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.SobolevH2Appendix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Numerically Stable Approximation of the `H²(0, 1)` Eigenbasis

This module formalizes the exponential decay bounds for the `H²(0, 1)` eigenbasis components
and the numerically stable asymptotic approximation `\tilde{η}_k` of `η_k` from Felix Bartel,
*Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
(`arXiv:2204.04436v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.abs_one_sub_etaH2CoeffB_mul_sinh_le`,
  `Papers.arxiv_2204_04436.abs_one_sub_etaH2CoeffB_mul_sin_le`: Lemma `\ref{lemma:orange}` and
  its sine companion.
* `Papers.arxiv_2204_04436.etaH2II_sub_sqrt_two_cos_le`,
  `Papers.arxiv_2204_04436.etaH2I_sub_exp_neg_le`: Lemma `\ref{lemma:small}` error bounds on
  `η_t^{II}` and `η_t^I`.
* `Papers.arxiv_2204_04436.etaH2Approx`, `etaH2Approx_def`, `etaH2Approx_apply`,
  `etaH2Approx_one_sub`: numerically stable approximation `\tilde{η}_k` and its reflection
  symmetry around `1 / 2`.
* `Papers.arxiv_2204_04436.abs_etaH2_sub_etaH2Approx_le`,
  `Papers.arxiv_2204_04436.abs_etaH2_sub_etaH2Approx_le_machine_eps`: Theorem
  `\ref{h2approximation}` for general `ε > 0` and machine precision `10⁻¹⁶` when `k ≥ 27`.

## Source correspondence

* `paper_expand.tex`: Section 4.1 Theorem `\ref{h2approximation}`
  and Appendix `\ref{app:h2}` Lemmas `\ref{lemma:orange}` and `\ref{lemma:small}`.

## Source notes

* In Lemma `\ref{lemma:small}` (`arXiv:2204.04436v1`, Appendix A), Step 1 writes
  `|(1 - B(t)) sin(tx)|` and invokes Lemma `\ref{lemma:orange}` (which bounds the `sinh(tx)`
  product on `[0, 1/2]`); the sine bound follows directly from `|1 - B(t)| ≤ 4 exp(-t / 2)`
  and `|sin(tx)| ≤ 1` for all `x ∈ ℝ`, and Step 2 holds directly from `(k - 1)π < t_k` without
  needing the `k = 2` typo in Lemma `\ref{lemma:coszeros}` noted in `SobolevH2Appendix`.
* Theorem `\ref{h2approximation}` holds as stated for all `k ≥ 2`, `ε > 0`, and `x ∈ [0, 1]`
  with the literal closed indicators on `[0, 1/2]` and `[1/2, 1]` (the overlap term at `x = 1/2`
  has magnitude `exp(-\tilde{t}_k / 2) ≤ ε / 16`, and `n` in the TeX text denotes `k`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04436

open Set
open scoped Real

/-! ### Appendix A Decay Estimates: Lemmas A.4 and A.5 -/

private lemma exp_three_gt_eight : (8 : ℝ) < Real.exp 3 := by
  have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 3 ≠ 0)
  rw [← Real.exp_nat_mul] at h; norm_num at h; exact h

private lemma exp_neg_lt_one_eighth_of_three_pi_div_two_le {t : ℝ}
    (ht : 3 * Real.pi / 2 ≤ t) : Real.exp (-t) < 1 / 8 := by
  have h3 : (3 : ℝ) < t := by linarith [Real.pi_gt_three]
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (exp_three_gt_eight.trans (Real.exp_lt_exp.mpr h3))

private lemma sinh_gt_two_of_three_pi_div_two_le {t : ℝ}
    (ht : 3 * Real.pi / 2 ≤ t) : 2 < Real.sinh t := by
  have hexp_t : (8 : ℝ) < Real.exp t :=
    exp_three_gt_eight.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three]))
  have hexp_neg : Real.exp (-t) < 1 / 8 := exp_neg_lt_one_eighth_of_three_pi_div_two_le ht
  rw [Real.sinh_eq]; linarith

private lemma sinh_sub_sin_ge_half_sinh {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    Real.sinh t / 2 < Real.sinh t - Real.sin t := by
  linarith [sinh_gt_two_of_three_pi_div_two_le ht, Real.sin_le_one t]

private lemma one_lt_sinh_half_of_three_pi_div_two_le {t : ℝ}
    (ht : 3 * Real.pi / 2 ≤ t) : 1 < Real.sinh (t / 2) := by
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
  have hgt : (2 : ℝ) < t / 2 := by linarith [Real.pi_gt_three]
  have hexp1 : (4 : ℝ) < Real.exp (t / 2) := h2.trans (Real.exp_lt_exp.mpr hgt)
  have hexp2 : Real.exp (-(t / 2)) < 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp1
  rw [Real.sinh_eq]; linarith

private lemma cos_sub_sin_eq_sqrt_two_cos (t : ℝ) :
    Real.cos t - Real.sin t = Real.sqrt 2 * Real.cos (t + Real.pi / 4) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(Real.cos t - Real.sin t) / 2 * hsq

private lemma one_sub_etaH2CoeffB_eq {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    1 - etaH2CoeffB t =
      (Real.sqrt 2 * Real.cos (t + Real.pi / 4) - Real.exp (-t)) /
        (Real.sinh t - Real.sin t) := by
  have hden : Real.sinh t - Real.sin t ≠ 0 := by
    have hsh : 0 < Real.sinh t := by linarith [sinh_gt_two_of_three_pi_div_two_le ht]
    linarith [sinh_sub_sin_ge_half_sinh ht]
  rw [etaH2CoeffB_apply, ← cos_sub_sin_eq_sqrt_two_cos t]
  field_simp [hden]
  rw [← Real.cosh_sub_sinh t]
  ring

private lemma abs_num_one_sub_etaH2CoeffB_le_two {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    |Real.sqrt 2 * Real.cos (t + Real.pi / 4) - Real.exp (-t)| ≤ 2 := by
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hcos : |Real.sqrt 2 * Real.cos (t + Real.pi / 4)| ≤ Real.sqrt 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
  have hexp : |Real.exp (-t)| < 1 / 8 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact exp_neg_lt_one_eighth_of_three_pi_div_two_le ht
  exact (abs_sub _ _).trans (by linarith)

private lemma two_div_cosh_le_four_mul_exp_neg (u : ℝ) :
    2 / Real.cosh u ≤ 4 * Real.exp (-u) := by
  have hcosh : Real.exp u / 2 < Real.cosh u := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have hexp : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_le_iff₀ (Real.cosh_pos u)]
  calc (2 : ℝ) = 4 * Real.exp (-u) * (Real.exp u / 2) := by linarith
    _ ≤ 4 * Real.exp (-u) * Real.cosh u :=
      mul_le_mul_of_nonneg_left hcosh.le (by positivity)

private lemma sinh_eq_two_mul_sinh_half_mul_cosh_half (t : ℝ) :
    Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
  have h := Real.sinh_add (t / 2) (t / 2)
  rw [add_halves] at h
  linarith

/-- Uniform exponential decay of `|1 - B(t)|` for `t ≥ 3π / 2`. -/
theorem abs_one_sub_etaH2CoeffB_le_four_mul_exp {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    |1 - etaH2CoeffB t| ≤ 4 * Real.exp (-t / 2) := by
  have hden_gt : Real.sinh t / 2 < Real.sinh t - Real.sin t := sinh_sub_sin_ge_half_sinh ht
  have hsh_pos : 0 < Real.sinh t := by linarith [sinh_gt_two_of_three_pi_div_two_le ht]
  have hden_pos : 0 < Real.sinh t - Real.sin t := by linarith
  have hsh_half_gt : 1 < Real.sinh (t / 2) := one_lt_sinh_half_of_three_pi_div_two_le ht
  rw [one_sub_etaH2CoeffB_eq ht, abs_div, abs_of_pos hden_pos]
  have h1 : |Real.sqrt 2 * Real.cos (t + Real.pi / 4) - Real.exp (-t)| /
      (Real.sinh t - Real.sin t) ≤ 2 / (Real.sinh t / 2) :=
    div_le_div₀ (by positivity) (abs_num_one_sub_etaH2CoeffB_le_two ht) (by positivity) hden_gt.le
  have h2 : 2 / (Real.sinh t / 2) ≤ 2 / Real.cosh (t / 2) := by
    rw [sinh_eq_two_mul_sinh_half_mul_cosh_half]
    have hmul : Real.cosh (t / 2) ≤ Real.sinh (t / 2) * Real.cosh (t / 2) :=
      le_mul_of_one_le_left (Real.cosh_pos _).le hsh_half_gt.le
    rw [show 2 * Real.sinh (t / 2) * Real.cosh (t / 2) / 2 =
      Real.sinh (t / 2) * Real.cosh (t / 2) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.cosh_pos _) hmul
  have h3 : 2 / Real.cosh (t / 2) ≤ 4 * Real.exp (-t / 2) := by
    simpa [neg_div] using two_div_cosh_le_four_mul_exp_neg (t / 2)
  exact h1.trans (h2.trans h3)

/-- Exponential decay of `|(1 - B(t)) sinh(tx)|` on `[0, 1/2]` for `t ≥ 3π / 2`. -/
theorem abs_one_sub_etaH2CoeffB_mul_sinh_le_four_mul_exp {t x : ℝ}
    (ht : 3 * Real.pi / 2 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |(1 - etaH2CoeffB t) * Real.sinh (t * x)| ≤ 4 * Real.exp (-t / 2) := by
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have hden_gt : Real.sinh t / 2 < Real.sinh t - Real.sin t := sinh_sub_sin_ge_half_sinh ht
  have hsh_pos : 0 < Real.sinh t := by linarith [sinh_gt_two_of_three_pi_div_two_le ht]
  have hden_pos : 0 < Real.sinh t - Real.sin t := by linarith
  have hshx_nonneg : 0 ≤ Real.sinh (t * x) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg ht_pos.le hx.1)
  have hshx_le : Real.sinh (t * x) ≤ Real.sinh (t / 2) :=
    Real.sinh_le_sinh.mpr (by nlinarith [hx.2])
  have hsh_half_pos : 0 < Real.sinh (t / 2) :=
    Real.sinh_pos_iff.mpr (div_pos ht_pos two_pos)
  rw [abs_mul, one_sub_etaH2CoeffB_eq ht, abs_div, abs_of_pos hden_pos, abs_of_nonneg hshx_nonneg]
  have h1 : |Real.sqrt 2 * Real.cos (t + Real.pi / 4) - Real.exp (-t)| /
      (Real.sinh t - Real.sin t) * Real.sinh (t * x) ≤
      2 / (Real.sinh t / 2) * Real.sinh (t / 2) :=
    mul_le_mul (div_le_div₀ (by positivity) (abs_num_one_sub_etaH2CoeffB_le_two ht)
      (by positivity) hden_gt.le) hshx_le hshx_nonneg (by positivity)
  have h2 : 2 / (Real.sinh t / 2) * Real.sinh (t / 2) = 2 / Real.cosh (t / 2) := by
    rw [sinh_eq_two_mul_sinh_half_mul_cosh_half]
    field_simp [hsh_half_pos.ne', (Real.cosh_pos (t / 2)).ne']
  have h3 : 2 / Real.cosh (t / 2) ≤ 4 * Real.exp (-t / 2) := by
    simpa [neg_div] using two_div_cosh_le_four_mul_exp_neg (t / 2)
  exact h1.trans (h2.trans_le h3)

private lemma four_mul_exp_neg_half_le {ε t : ℝ} (hε : 0 < ε)
    (ht : 2 * Real.log (4 / ε) ≤ t) : 4 * Real.exp (-t / 2) ≤ ε := by
  have h1 : Real.log (4 / ε) ≤ t / 2 := by linarith
  have h2 : 4 / ε ≤ Real.exp (t / 2) := (Real.log_le_iff_le_exp (div_pos (by norm_num) hε)).mp h1
  have h3 : Real.exp (-t / 2) ≤ ε / 4 := by
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (div_pos (by norm_num) hε) h2).trans_eq (inv_div 4 ε)
  linarith

/-- Lemma A.4: for `t ≥ max (2 log(4 / ε)) (3π / 2)` and
`x ∈ [0, 1 / 2]`, `|(1 - B(t)) sinh(tx)| ≤ ε`. -/
theorem abs_one_sub_etaH2CoeffB_mul_sinh_le {ε : ℝ} (hε : 0 < ε) {t x : ℝ}
    (ht : max (2 * Real.log (4 / ε)) (3 * Real.pi / 2) ≤ t)
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |(1 - etaH2CoeffB t) * Real.sinh (t * x)| ≤ ε :=
  (abs_one_sub_etaH2CoeffB_mul_sinh_le_four_mul_exp (le_of_max_le_right ht) hx).trans
    (four_mul_exp_neg_half_le hε (le_of_max_le_left ht))

/-- Sine companion to Lemma A.4: for `t ≥ max (2 log(4 / ε)) (3π / 2)` and all `x ∈ ℝ`,
`|(1 - B(t)) sin(tx)| ≤ ε`. -/
theorem abs_one_sub_etaH2CoeffB_mul_sin_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (x : ℝ)
    (ht : max (2 * Real.log (4 / ε)) (3 * Real.pi / 2) ≤ t) :
    |(1 - etaH2CoeffB t) * Real.sin (t * x)| ≤ ε := by
  rw [abs_mul]
  have h1 : |1 - etaH2CoeffB t| ≤ ε :=
    (abs_one_sub_etaH2CoeffB_le_four_mul_exp (le_of_max_le_right ht)).trans
      (four_mul_exp_neg_half_le hε (le_of_max_le_left ht))
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one (t * x)) |>.trans h1

private lemma max_log_le_tH2 {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hkε : (2 / Real.pi) * Real.log (4 / ε) + 1 ≤ (k : ℝ)) :
    max (2 * Real.log (4 / ε)) (3 * Real.pi / 2) ≤ tH2 k := by
  refine max_le ?_ (three_mul_pi_div_two_lt_tH2 hk).le
  have h1 : (2 / Real.pi) * Real.log (4 / ε) ≤ (k : ℝ) - 1 := by linarith
  have h2 : 2 * Real.log (4 / ε) ≤ ((k : ℝ) - 1) * Real.pi := by
    have hmul := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
    rwa [show (2 / Real.pi) * Real.log (4 / ε) * Real.pi = 2 * Real.log (4 / ε) by
      field_simp [Real.pi_ne_zero]] at hmul
  exact h2.trans (tH2_mem_Ioo hk).1.le

/-- Lemma A.5, trigonometric part: for `k ≥ 2` and
`k ≥ (2 / π) log(4 / ε) + 1`, `|η_{t_k}^{II}(x) - √2 cos(t_k x + π / 4)| ≤ ε` for all `x ∈ ℝ`
(in particular on `[0, 1]`). -/
theorem etaH2II_sub_sqrt_two_cos_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : (2 / Real.pi) * Real.log (4 / ε) + 1 ≤ (k : ℝ)) (x : ℝ) :
    |etaH2II (tH2 k) x - Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4)| ≤ ε := by
  rw [etaH2II_apply, ← cos_sub_sin_eq_sqrt_two_cos (tH2 k * x)]
  rw [show Real.cos (tH2 k * x) - etaH2CoeffB (tH2 k) * Real.sin (tH2 k * x) -
      (Real.cos (tH2 k * x) - Real.sin (tH2 k * x)) =
      (1 - etaH2CoeffB (tH2 k)) * Real.sin (tH2 k * x) by ring]
  exact abs_one_sub_etaH2CoeffB_mul_sin_le hε x (max_log_le_tH2 hk hkε)

/-- Lemma A.5, hyperbolic part: for `k ≥ 2`, `k ≥ (2 / π) log(4 / ε) + 1`,
and `x ∈ [0, 1 / 2]`, `|η_{t_k}^I(x) - exp(-t_k x)| ≤ ε`. -/
theorem etaH2I_sub_exp_neg_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : (2 / Real.pi) * Real.log (4 / ε) + 1 ≤ (k : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |etaH2I (tH2 k) x - Real.exp (-tH2 k * x)| ≤ ε := by
  rw [etaH2I_apply, show -tH2 k * x = -(tH2 k * x) by ring, Real.exp_neg_eq_cosh_sub_sinh]
  · rw [show Real.cosh (tH2 k * x) - etaH2CoeffB (tH2 k) * Real.sinh (tH2 k * x) -
        (Real.cosh (tH2 k * x) - Real.sinh (tH2 k * x)) =
        (1 - etaH2CoeffB (tH2 k)) * Real.sinh (tH2 k * x) by ring]
    exact abs_one_sub_etaH2CoeffB_mul_sinh_le hε (max_log_le_tH2 hk hkε) hx
  where
    Real.exp_neg_eq_cosh_sub_sinh := fun u : ℝ ↦ (Real.cosh_sub_sinh u).symm

/-! ### Numerically Stable Approximation `\tilde{η}_k` and Theorem 4.3 -/

/-- Numerically stable approximation `\tilde{η}_k` of the `H²(0, 1)` eigenbasis function `η_k`. -/
noncomputable def etaH2Approx (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4) +
    (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun y ↦ Real.exp (-tH2Approx k * y)) x +
    (Set.Icc (1 / 2 : ℝ) 1).indicator
      (fun y ↦ (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - y))) x

theorem etaH2Approx_def :
    etaH2Approx = fun k : ℕ ↦ fun x : ℝ ↦
      Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4) +
        (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun y ↦ Real.exp (-tH2Approx k * y)) x +
        (Set.Icc (1 / 2 : ℝ) 1).indicator
          (fun y ↦ (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - y))) x := by rfl

@[simp]
theorem etaH2Approx_apply (k : ℕ) (x : ℝ) :
    etaH2Approx k x =
      Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4) +
        (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun y ↦ Real.exp (-tH2Approx k * y)) x +
        (Set.Icc (1 / 2 : ℝ) 1).indicator
          (fun y ↦ (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - y))) x := by rfl

theorem etaH2Approx_eq_of_mem_Ico {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    etaH2Approx k x =
      Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4) + Real.exp (-tH2Approx k * x) := by
  have hx1 : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.le⟩
  have hx2 : x ∉ Set.Icc (1 / 2 : ℝ) 1 := fun h ↦ hx.2.not_ge h.1
  rw [etaH2Approx_apply, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, add_zero]

theorem etaH2Approx_eq_of_mem_Ioc {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    etaH2Approx k x =
      Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4) +
        (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - x)) := by
  have hx1 : x ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ hx.1.not_ge h.2
  have hx2 : x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  rw [etaH2Approx_apply, Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, add_zero]

theorem etaH2Approx_one_half (k : ℕ) :
    etaH2Approx k (1 / 2) =
      Real.sqrt 2 * Real.cos (tH2Approx k * (1 / 2) + Real.pi / 4) +
        Real.exp (-tH2Approx k * (1 / 2)) +
        (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 / 2)) := by
  have hx1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hx2 : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [etaH2Approx_apply, Set.indicator_of_mem hx1, Set.indicator_of_mem hx2,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]

/-- Symmetry (or antisymmetry) of `\tilde{η}_k` around `x = 1 / 2`. -/
theorem etaH2Approx_one_sub (k : ℕ) (x : ℝ) :
    etaH2Approx k (1 - x) = (-1 : ℝ) ^ k * etaH2Approx k x := by
  have hcos : Real.cos (tH2Approx k * (1 - x) + Real.pi / 4) =
      (-1 : ℝ) ^ k * Real.cos (tH2Approx k * x + Real.pi / 4) := by
    rw [show tH2Approx k * (1 - x) + Real.pi / 4 =
        (k : ℝ) * Real.pi - (tH2Approx k * x + Real.pi / 4) by
      simp only [tH2Approx_apply]; ring]
    rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
  have hmem1 : (1 - x ∈ Set.Icc (0 : ℝ) (1 / 2)) ↔ (x ∈ Set.Icc (1 / 2 : ℝ) 1) := by
    simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have hmem2 : (1 - x ∈ Set.Icc (1 / 2 : ℝ) 1) ↔ (x ∈ Set.Icc (0 : ℝ) (1 / 2)) := by
    simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hind1 : (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun y ↦ Real.exp (-tH2Approx k * y)) (1 - x) =
      (-1 : ℝ) ^ k * (Set.Icc (1 / 2 : ℝ) 1).indicator
        (fun y ↦ (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - y))) x := by
    by_cases hx : x ∈ Set.Icc (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem (hmem1.mpr hx), Set.indicator_of_mem hx, ← mul_assoc, hpow,
        one_mul]
    · rw [Set.indicator_of_notMem (mt hmem1.mp hx), Set.indicator_of_notMem hx, mul_zero]
  have hind2 : (Set.Icc (1 / 2 : ℝ) 1).indicator
        (fun y ↦ (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - y))) (1 - x) =
      (-1 : ℝ) ^ k *
        (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun y ↦ Real.exp (-tH2Approx k * y)) x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem (hmem2.mpr hx), Set.indicator_of_mem hx, sub_sub_cancel]
    · rw [Set.indicator_of_notMem (mt hmem2.mp hx), Set.indicator_of_notMem hx, mul_zero]
  simp only [etaH2Approx_apply, hcos, hind1, hind2]
  ring

private lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hexp_le : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hexp_le_one : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
  have hsub_nonneg : 0 ≤ 1 - Real.exp (a - b) := by
    linarith [Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab)]
  have hfac : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have hlin : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
  rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub, hfac, abs_of_nonpos (sub_nonpos.mpr hab),
    neg_sub]
  exact (mul_le_of_le_one_left hsub_nonneg hexp_le_one).trans hlin

private lemma abs_etaH2_sub_etaH2Approx_le_on_Icc_half {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : (2 / Real.pi) * Real.log (16 / ε) + 1 ≤ (k : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |etaH2 k x - etaH2Approx k x| ≤ ε := by
  have hkε4 : (2 / Real.pi) * Real.log (4 / (ε / 4)) + 1 ≤ (k : ℝ) := by
    simpa [show (4 : ℝ) / (ε / 4) = 16 / ε by ring] using hkε
  have h1 : |etaH2I (tH2 k) x - Real.exp (-tH2 k * x)| ≤ ε / 4 :=
    etaH2I_sub_exp_neg_le hk (by positivity) hkε4 hx
  have h2 : |etaH2II (tH2 k) x - Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4)| ≤ ε / 4 :=
    etaH2II_sub_sqrt_two_cos_le hk (by positivity) hkε4 x
  have ht_pos : 0 < tH2 k := by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_pos]
  have ht_approx_pos : 0 < tH2Approx k := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [tH2Approx_apply]; nlinarith [Real.pi_pos]
  have h3 : |Real.exp (-tH2 k * x) - Real.exp (-tH2Approx k * x)| ≤
      (1 / 2) * |tH2Approx k - tH2 k| := by
    have ha : -tH2 k * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) hx.1
    have hb : -tH2Approx k * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_approx_pos.le) hx.1
    refine (abs_exp_sub_exp_le_of_nonpos ha hb).trans ?_
    rw [show -tH2 k * x - -tH2Approx k * x = (tH2Approx k - tH2 k) * x by ring,
      abs_mul, abs_of_nonneg hx.1, mul_comm]
    exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
  have h4 : |Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4) -
        Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4)| ≤
      (Real.sqrt 2 / 2) * |tH2Approx k - tH2 k| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hcos := Real.abs_cos_sub_cos_le (tH2 k * x + Real.pi / 4) (tH2Approx k * x + Real.pi / 4)
    have hdiff : |(tH2 k * x + Real.pi / 4) - (tH2Approx k * x + Real.pi / 4)| ≤
        (1 / 2) * |tH2Approx k - tH2 k| := by
      rw [show tH2 k * x + Real.pi / 4 - (tH2Approx k * x + Real.pi / 4) =
          -(tH2Approx k - tH2 k) * x by ring, abs_mul, abs_neg, abs_of_nonneg hx.1, mul_comm]
      exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
    calc Real.sqrt 2 * |Real.cos (tH2 k * x + Real.pi / 4) -
            Real.cos (tH2Approx k * x + Real.pi / 4)|
        ≤ Real.sqrt 2 * ((1 / 2) * |tH2Approx k - tH2 k|) :=
          mul_le_mul_of_nonneg_left (hcos.trans hdiff) (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2 / 2) * |tH2Approx k - tH2 k| := by ring
  have h34 : (1 + Real.sqrt 2) / 2 * |tH2Approx k - tH2 k| ≤ (7 / 16) * ε := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rcases le_or_gt ε 16 with hε16 | hε16
    · have hk1 : 2 * Real.log (16 / ε) ≤ ((k : ℝ) - 1) * Real.pi := by
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith : (2 / Real.pi) * Real.log (16 / ε) ≤ (k : ℝ) - 1) Real.pi_pos.le
        rwa [show (2 / Real.pi) * Real.log (16 / ε) * Real.pi = 2 * Real.log (16 / ε) by
          field_simp [Real.pi_ne_zero]] at hmul
      have hexp_bound : Real.exp (-((k : ℝ) - 1) * Real.pi) ≤ (ε / 16) ^ 2 := by
        rw [show -((k : ℝ) - 1) * Real.pi = -(((k : ℝ) - 1) * Real.pi) by ring, Real.exp_neg]
        have hpos : 0 < (16 / ε) ^ 2 := by positivity
        have hlog : Real.log ((16 / ε) ^ 2) ≤ ((k : ℝ) - 1) * Real.pi := by
          rw [Real.log_pow, Nat.cast_ofNat]; exact hk1
        have hexp := (Real.log_le_iff_le_exp hpos).mp hlog
        refine (inv_anti₀ hpos hexp).trans_eq ?_
        rw [← inv_pow, inv_div]
      have hsq_le : (ε / 16) ^ 2 ≤ ε / 16 := by nlinarith
      have htdiff : |tH2Approx k - tH2 k| ≤ Real.pi * (ε / 16) :=
        (abs_tH2Approx_sub_tH2_le_exp hk).trans
          (mul_le_mul_of_nonneg_left (hexp_bound.trans hsq_le) Real.pi_pos.le)
      have hcoef : (1 + Real.sqrt 2) / 2 * (Real.pi * (ε / 16)) ≤ (7 / 16) * ε := by
        have hm := mul_le_mul (by linarith : (1 + Real.sqrt 2) / 2 ≤ 5 / 4)
          (mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity : 0 ≤ ε / 16))
          (by positivity) (by norm_num)
        linarith
      exact (mul_le_mul_of_nonneg_left htdiff (by positivity)).trans hcoef
    · have htdiff : |tH2Approx k - tH2 k| ≤ Real.pi * Real.exp (-Real.pi) :=
        abs_tH2Approx_sub_tH2_le_two hk
      have hexp_pi : Real.exp (-Real.pi) < 1 / 8 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num)
          (exp_three_gt_eight.trans (Real.exp_lt_exp.mpr Real.pi_gt_three))
      have hbd : (1 + Real.sqrt 2) / 2 * |tH2Approx k - tH2 k| < 5 / 4 * (3.15 * (1 / 8)) :=
        mul_lt_mul' (by linarith : (1 + Real.sqrt 2) / 2 ≤ 5 / 4)
          (htdiff.trans_lt (mul_lt_mul' Real.pi_lt_d2.le hexp_pi (Real.exp_pos _).le
            (by linarith [Real.pi_pos])))
          (abs_nonneg _) (by norm_num)
      linarith
  let tail : ℝ := (Set.Icc (1 / 2 : ℝ) 1).indicator
    (fun y ↦ (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - y))) x
  have htail : |tail| ≤ ε / 16 := by
    by_cases hx_half : x ∈ Set.Icc (1 / 2 : ℝ) 1
    · have hx_eq : x = 1 / 2 := le_antisymm hx.2 hx_half.1
      rw [show tail = (-1 : ℝ) ^ k * Real.exp (-tH2Approx k * (1 - x)) from
        Set.indicator_of_mem hx_half _]
      rw [hx_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _)]
      have hlog : Real.log (16 / ε) ≤ tH2Approx k * (1 - 1 / 2) := by
        have hk1 : Real.log (16 / ε) ≤ ((k : ℝ) - 1) * Real.pi / 2 := by
          have hmul := mul_le_mul_of_nonneg_right
            (by linarith : (2 / Real.pi) * Real.log (16 / ε) ≤ (k : ℝ) - 1)
            (div_pos Real.pi_pos two_pos).le
          linarith [show (2 / Real.pi) * Real.log (16 / ε) * (Real.pi / 2) =
            Real.log (16 / ε) by field_simp [Real.pi_ne_zero]]
        rw [tH2Approx_apply]
        linarith [Real.pi_pos]
      have hexp := (Real.log_le_iff_le_exp (div_pos (by norm_num) hε)).mp hlog
      rw [show -tH2Approx k * (1 - 1 / 2) = -(tH2Approx k * (1 - 1 / 2)) by ring, Real.exp_neg]
      exact (inv_anti₀ (div_pos (by norm_num) hε) hexp).trans_eq (inv_div 16 ε)
    · rw [show tail = 0 from Set.indicator_of_notMem hx_half _, abs_zero]
      positivity
  have hdiff : etaH2 k x - etaH2Approx k x =
      (etaH2I (tH2 k) x - Real.exp (-tH2 k * x)) +
      (etaH2II (tH2 k) x - Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4)) +
      (Real.exp (-tH2 k * x) - Real.exp (-tH2Approx k * x)) +
      (Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4) -
        Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4)) - tail := by
    rw [etaH2_of_two_le hk, etaH2Approx_apply, Set.indicator_of_mem hx]
    change etaH2I (tH2 k) x + etaH2II (tH2 k) x -
      (Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4) +
        Real.exp (-tH2Approx k * x) + tail) = _
    ring
  rw [hdiff]
  have htri :
      |(etaH2I (tH2 k) x - Real.exp (-tH2 k * x)) +
        (etaH2II (tH2 k) x - Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4)) +
        (Real.exp (-tH2 k * x) - Real.exp (-tH2Approx k * x)) +
        (Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4) -
          Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4)) - tail| ≤
      |etaH2I (tH2 k) x - Real.exp (-tH2 k * x)| +
        |etaH2II (tH2 k) x - Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4)| +
        |Real.exp (-tH2 k * x) - Real.exp (-tH2Approx k * x)| +
        |Real.sqrt 2 * Real.cos (tH2 k * x + Real.pi / 4) -
          Real.sqrt 2 * Real.cos (tH2Approx k * x + Real.pi / 4)| + |tail| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Theorem 4.3: for `k ≥ 2`, `ε > 0`,
`k ≥ (2 / π) log(16 / ε) + 1`, and `x ∈ [0, 1]`, `|η_k(x) - \tilde{η}_k(x)| ≤ ε`. -/
theorem abs_etaH2_sub_etaH2Approx_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : (2 / Real.pi) * Real.log (16 / ε) + 1 ≤ (k : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |etaH2 k x - etaH2Approx k x| ≤ ε := by
  rcases le_or_gt x (1 / 2) with hx_le | hx_gt
  · exact abs_etaH2_sub_etaH2Approx_le_on_Icc_half hk hε hkε ⟨hx.1, hx_le⟩
  · have hsym : |etaH2 k x - etaH2Approx k x| = |etaH2 k (1 - x) - etaH2Approx k (1 - x)| := by
      rw [etaH2_one_sub k x, etaH2Approx_one_sub k x, ← mul_sub, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
    rw [hsym]
    exact abs_etaH2_sub_etaH2Approx_le_on_Icc_half hk hε hkε ⟨by linarith [hx.2], by linarith⟩

/-- Machine-precision corollary of Theorem 4.3: for `k ≥ 27` and `x ∈ [0, 1]`,
`|η_k(x) - \tilde{η}_k(x)| ≤ 10⁻¹⁶`. -/
theorem abs_etaH2_sub_etaH2Approx_le_machine_eps {k : ℕ} (hk : 27 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |etaH2 k x - etaH2Approx k x| ≤ (10 : ℝ) ^ (-16 : ℤ) := by
  have hε : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ) := by positivity
  have hexp40 : (16 : ℝ) / (10 : ℝ) ^ (-16 : ℤ) ≤ Real.exp (13 * Real.pi) := by
    have hpi : (40 : ℝ) < 13 * Real.pi := by linarith [Real.pi_gt_d2]
    have h_e4 : (54 : ℝ) < Real.exp 4 := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have h_e40 : (54 : ℝ) ^ 10 < Real.exp 40 := by
      have h2 := pow_lt_pow_left₀ h_e4 (by norm_num) (by norm_num : 10 ≠ 0)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (10 * 4 : ℝ) = 40 by norm_num] at h2
      exact h2
    have hnum : (16 : ℝ) / (10 : ℝ) ^ (-16 : ℤ) ≤ (54 : ℝ) ^ 10 := by norm_num
    exact hnum.trans (h_e40.trans (Real.exp_lt_exp.mpr hpi)).le
  have hkε : (2 / Real.pi) * Real.log (16 / (10 : ℝ) ^ (-16 : ℤ)) + 1 ≤ (k : ℝ) := by
    have hlog : Real.log (16 / (10 : ℝ) ^ (-16 : ℤ)) ≤ 13 * Real.pi :=
      Real.log_le_iff_le_exp (by positivity) |>.mpr hexp40
    have hmul : (2 / Real.pi) * Real.log (16 / (10 : ℝ) ^ (-16 : ℤ)) ≤ 26 := by
      have h := mul_le_mul_of_nonneg_left hlog (div_pos two_pos Real.pi_pos).le
      rwa [show (2 / Real.pi) * (13 * Real.pi) = 26 by field_simp [Real.pi_ne_zero]; norm_num]
        at h
    have hk27 : (27 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact abs_etaH2_sub_etaH2Approx_le (by omega) hε hkε hx

end Papers.arxiv_2204_04436
