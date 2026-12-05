module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ce Xu and Jianqiang Zhao, "A Note on Sun's Conjectures on Apéry-like Sums Involving Lucas
Sequences and Harmonic Numbers", arXiv:2204.08277 (v1), https://arxiv.org/abs/2204.08277. Original
paper copyright (c) 2022 Ce Xu and Jianqiang Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (with an erratum repair in Theorem 1.1); no endorsement
by the original authors is implied. See README.md. -/

public import Papers.arxiv_2204_08277.LucasSequences
public import Papers.arxiv_2204_08277.SpecialAngles

/-!
# Sun's Conjectures on Apéry-like Sums Involving Lucas Sequences and Harmonic Numbers

This module formalizes Theorem `\ref{thm-sun's-conj}` (all four identities) from Xu--Zhao
(`arXiv:2204.08277v1`), establishing absolute summability and exact closed-form evaluations for the
four inverse central binomial harmonic series involving $L_{2n}$, $v_n(5, 5)$, $v_n(4, 1)$, and
$v_n(4, 2)$, together with an explicit disproof of the printed $\log 2$ coefficient in the fourth
identity.

## Main declarations

- `Papers.arxiv_2204_08277.riemannZeta_three_re_eq_tsum_pnat`,
  `Papers.arxiv_2204_08277.riemannZeta_three_eq_ofReal_re`: identification of
  `(riemannZeta 3).re` with the classical Dirichlet series $\sum_{n=1}^\infty n^{-3}$.
- `Papers.arxiv_2204_08277.summable_lucasNumber_two_mul_harmonic_sum`,
  `Papers.arxiv_2204_08277.lucasNumber_two_mul_harmonic_sum_eq`: Identity (1.1) for $L_{2n}$.
- `Papers.arxiv_2204_08277.summable_lucasV_five_five_harmonic_sum`,
  `Papers.arxiv_2204_08277.lucasV_five_five_harmonic_sum_eq`: Identity (1.2) for
  $v_n(5, 5)$.
- `Papers.arxiv_2204_08277.summable_lucasV_four_one_harmonic_sum`,
  `Papers.arxiv_2204_08277.lucasV_four_one_harmonic_sum_eq`: Identity (1.3) for
  $v_n(4, 1)$.
- `Papers.arxiv_2204_08277.summable_lucasV_four_two_harmonic_sum`,
  `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_eq`,
  `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_sub_printed_eq`,
  `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_ne_printed`: repaired Identity
  (1.4) for $v_n(4, 2)$ and disproof of the printed `4 log 2` formula.
- `Papers.arxiv_2204_08277.sun_conjectures`: combined conjunction of all four identities in
  Theorem `\ref{thm-sun's-conj}` (with repaired `\eqref{equ:2022b}`).

## Source correspondence

- `main.tex` (Theorem `\ref{thm-sun's-conj}`, Section 2):
  - Theorem `\ref{thm-sun's-conj}` (combined): `sun_conjectures`
  - `\eqref{equ:10.62}`: `lucasNumber_two_mul_harmonic_sum_eq`
  - `\eqref{equ:10.63}`: `lucasV_five_five_harmonic_sum_eq`
  - `\eqref{equ:2022a}`: `lucasV_four_one_harmonic_sum_eq`
  - `\eqref{equ:2022b}`: `lucasV_four_two_harmonic_sum_eq` (repaired),
    `lucasV_four_two_harmonic_sum_ne_printed` (erratum witness)

## Formalization Notes

In `main.tex`, Theorem `\ref{thm-sun's-conj}` (`\eqref{equ:2022b}`)
and its derivation in Section 2 write `4 \log(2) + 8 \log(1 + \sqrt{2})` in place of
`5 \log(2) + 8 \log(1 + \sqrt{2})`. The printed right-hand side differs from the series sum by
$-\pi^2 \log(2) / 64$, proven nonzero in `lucasV_four_two_harmonic_sum_ne_printed`.
-/

public section

namespace Papers.arxiv_2204_08277

open LinearRecurrence

/-! ### Identification of $\zeta(3)$ -/

section ZetaIdentification

/-- The real part `(riemannZeta 3).re` equals the classical $\zeta(3)$ Dirichlet series
$\sum_{n=1}^\infty 1 / n^3$. -/
theorem riemannZeta_three_re_eq_tsum_pnat :
    (riemannZeta 3).re = ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ 3 := by
  rw [← Real.multipleClausen_three_zero, Real.multipleClausen_singleton (by decide) 0,
    ite_eq_right (by decide), ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval]
  simp only [mul_zero, Real.cos_zero]
  push_cast
  rfl

/-- `riemannZeta 3` is purely real: `riemannZeta 3 = ((riemannZeta 3).re : ℂ)`. -/
theorem riemannZeta_three_eq_ofReal_re :
    riemannZeta 3 = ((riemannZeta 3).re : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)
  have hterm : (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 3)) =
      fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) ^ 3) : ℝ) : ℂ) := by
    ext n; push_cast; rfl
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, hz, hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

end ZetaIdentification

/-! ### Main Theorem: Sun's Four Identities -/

section MainTheorem

private lemma pi_mem_Icc_of_nonneg_of_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨mul_nonneg hc0 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hc1⟩

private lemma summable_lucasSeq_harmonic_of_angles (seq : ℕ → ℤ) {θ₁ θ₂ : ℝ}
    (hseq : ∀ n : ℕ, (seq n : ℝ) =
      (4 * Real.sin (θ₁ / 2) ^ 2) ^ n + (4 * Real.sin (θ₂ / 2) ^ 2) ^ n) :
    Summable (fun n : ℕ+ ↦
      (seq (n : ℕ) : ℝ) / (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) := by
  have hfun : (fun n : ℕ+ ↦
      (seq (n : ℕ) : ℝ) / (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      fun n : ℕ+ ↦
        ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) + (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ)) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ)) := by
    ext n; rw [hseq (n : ℕ)]
  rw [hfun]
  exact summable_pnat_add_pow_harmonic_sub θ₁ θ₂

private lemma tsum_lucasSeq_harmonic_of_angles (seq : ℕ → ℤ) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hseq : ∀ n : ℕ, (seq n : ℝ) =
      (4 * Real.sin (θ₁ / 2) ^ 2) ^ n + (4 * Real.sin (θ₂ / 2) ^ 2) ^ n) :
    (∑' n : ℕ+,
      (seq (n : ℕ) : ℝ) / (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      2 * (riemannZeta 3).re - (Real.multipleClausen [3] θ₁ + Real.multipleClausen [3] θ₂) +
        θ₁ ^ 2 / 2 * Real.log (2 * Real.sin (θ₁ / 2)) +
        θ₂ ^ 2 / 2 * Real.log (2 * Real.sin (θ₂ / 2)) := by
  have hsplit : (∑' n : ℕ+,
      (seq (n : ℕ) : ℝ) / (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      ∑' n : ℕ+,
        ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) + (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ)) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ)) :=
    tsum_congr fun n ↦ by rw [hseq (n : ℕ)]
  rw [hsplit, tsum_pnat_add_pow_harmonic_sub_eq hθ₁ hθ₂]

private lemma lucasNumber_two_mul_eq_angles (n : ℕ) :
    ((lucasV (1 : ℤ) (-1) (2 * n) : ℤ) : ℝ) =
      (4 * Real.sin ((3 * Real.pi / 5) / 2) ^ 2) ^ n +
        (4 * Real.sin ((Real.pi / 5) / 2) ^ 2) ^ n := by
  rw [← lucasV_three_one_eq_lucasNumber_two_mul, lucasV_three_one_eq_goldenRatio,
    four_sin_sq_three_pi_div_five, four_sin_sq_pi_div_five, ← pow_mul, ← pow_mul, mul_comm 2]

private lemma lucasV_five_five_eq_angles (n : ℕ) :
    ((lucasV (5 : ℤ) 5 n : ℤ) : ℝ) =
      (4 * Real.sin ((4 * Real.pi / 5) / 2) ^ 2) ^ n +
        (4 * Real.sin ((2 * Real.pi / 5) / 2) ^ 2) ^ n := by
  rw [lucasV_five_five_eq_real, four_sin_sq_four_pi_div_five, four_sin_sq_two_pi_div_five]

private lemma lucasV_four_one_eq_angles (n : ℕ) :
    ((lucasV (4 : ℤ) 1 n : ℤ) : ℝ) =
      (4 * Real.sin ((Real.pi / 6) / 2) ^ 2) ^ n +
        (4 * Real.sin ((5 * Real.pi / 6) / 2) ^ 2) ^ n := by
  rw [lucasV_four_one_eq_real, four_sin_sq_pi_div_six, four_sin_sq_five_pi_div_six]

private lemma lucasV_four_two_eq_angles (n : ℕ) :
    ((lucasV (4 : ℤ) 2 n : ℤ) : ℝ) =
      (4 * Real.sin ((Real.pi / 4) / 2) ^ 2) ^ n +
        (4 * Real.sin ((3 * Real.pi / 4) / 2) ^ 2) ^ n := by
  rw [lucasV_four_two_eq_real, four_sin_sq_pi_div_four, four_sin_sq_three_pi_div_four]

/-- Absolute summability of the first series $\sum_{n=1}^\infty \frac{L_{2n}}{n^2 \binom{2n}{n}}
(H_{2n} - H_{n-1})$. -/
theorem summable_lucasNumber_two_mul_harmonic_sum :
    Summable (fun n : ℕ+ ↦
      ((lucasV (1 : ℤ) (-1) (2 * (n : ℕ)) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) :=
  summable_lucasSeq_harmonic_of_angles (fun n ↦ lucasV (1 : ℤ) (-1) (2 * n))
    lucasNumber_two_mul_eq_angles

/-- Sun's first conjecture (Theorem `\ref{thm-sun's-conj}`, `\eqref{equ:10.62}`):
$$\sum_{n=1}^\infty \frac{L_{2n}}{n^2 \binom{2n}{n}} (H_{2n} - H_{n-1})
  = \frac{41 \zeta(3) + 4 \pi^2 \log \phi}{25}.$$ -/
theorem lucasNumber_two_mul_harmonic_sum_eq :
    (∑' n : ℕ+,
      ((lucasV (1 : ℤ) (-1) (2 * (n : ℕ)) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      (41 * (riemannZeta 3).re + 4 * Real.pi ^ 2 * Real.log Real.goldenRatio) / 25 := by
  have h1 : 3 * Real.pi / 5 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show 3 * Real.pi / 5 = (3 / 5 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  have h2 : Real.pi / 5 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show Real.pi / 5 = (1 / 5 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  rw [tsum_lucasSeq_harmonic_of_angles (fun n ↦ lucasV (1 : ℤ) (-1) (2 * n))
    h1 h2 lucasNumber_two_mul_eq_angles]
  have hcl := Real.multipleClausen_three_pi_div_five_add
  have hs1 : 2 * Real.sin ((3 * Real.pi / 5) / 2) = Real.goldenRatio := by
    rw [show (3 * Real.pi / 5) / 2 = 3 * Real.pi / 10 by ring, sin_three_pi_div_ten,
      Real.goldenRatio]
    ring
  have hs2 : 2 * Real.sin ((Real.pi / 5) / 2) = Real.goldenRatio⁻¹ := by
    rw [show (Real.pi / 5) / 2 = Real.pi / 10 by ring, sin_pi_div_ten, Real.inv_goldenRatio,
      Real.goldenConj]
    ring
  rw [hs1, hs2, Real.log_inv]
  linarith

/-- Absolute summability of the second series $\sum_{n=1}^\infty \frac{v_n(5, 5)}{n^2 \binom{2n}{n}}
(H_{2n} - H_{n-1})$. -/
theorem summable_lucasV_five_five_harmonic_sum :
    Summable (fun n : ℕ+ ↦
      ((lucasV (5 : ℤ) 5 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) :=
  summable_lucasSeq_harmonic_of_angles (lucasV (5 : ℤ) 5) lucasV_five_five_eq_angles

/-- Sun's second conjecture (Theorem `\ref{thm-sun's-conj}`, `\eqref{equ:10.63}`):
$$\sum_{n=1}^\infty \frac{v_n(5, 5)}{n^2 \binom{2n}{n}} (H_{2n} - H_{n-1})
  = \frac{124 \zeta(3) + \pi^2 \log(5^5 \phi^6)}{50}.$$ -/
theorem lucasV_five_five_harmonic_sum_eq :
    (∑' n : ℕ+,
      ((lucasV (5 : ℤ) 5 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      (124 * (riemannZeta 3).re + Real.pi ^ 2 * Real.log (5 ^ 5 * Real.goldenRatio ^ 6)) / 50 := by
  have h1 : 4 * Real.pi / 5 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show 4 * Real.pi / 5 = (4 / 5 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  have h2 : 2 * Real.pi / 5 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show 2 * Real.pi / 5 = (2 / 5 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  rw [tsum_lucasSeq_harmonic_of_angles (lucasV (5 : ℤ) 5) h1 h2 lucasV_five_five_eq_angles]
  have hcl := Real.multipleClausen_three_two_pi_div_five_add
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφpos : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
  have hs1 : 2 * Real.sin ((4 * Real.pi / 5) / 2) =
      Real.sqrt (Real.sqrt 5 * Real.goldenRatio) := by
    have hsin_nn : 0 ≤ Real.sin ((4 * Real.pi / 5) / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    rw [← Real.sqrt_sq (mul_nonneg (by norm_num) hsin_nn),
      show (2 * Real.sin ((4 * Real.pi / 5) / 2)) ^ 2 =
        4 * Real.sin ((4 * Real.pi / 5) / 2) ^ 2 by ring,
      four_sin_sq_four_pi_div_five]
  have hs2 : 2 * Real.sin ((2 * Real.pi / 5) / 2) =
      Real.sqrt (Real.sqrt 5 * Real.goldenRatio⁻¹) := by
    have hsin_nn : 0 ≤ Real.sin ((2 * Real.pi / 5) / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    rw [← Real.sqrt_sq (mul_nonneg (by norm_num) hsin_nn),
      show (2 * Real.sin ((2 * Real.pi / 5) / 2)) ^ 2 =
        4 * Real.sin ((2 * Real.pi / 5) / 2) ^ 2 by ring,
      four_sin_sq_two_pi_div_five]
  have hlog_s1 : Real.log (Real.sqrt (Real.sqrt 5 * Real.goldenRatio)) =
      1 / 4 * Real.log 5 + 1 / 2 * Real.log Real.goldenRatio := by
    rw [Real.log_sqrt (by positivity), Real.log_mul h5pos.ne' hφpos.ne', Real.sqrt_eq_rpow,
      Real.log_rpow (by norm_num)]
    ring
  have hlog_s2 : Real.log (Real.sqrt (Real.sqrt 5 * Real.goldenRatio⁻¹)) =
      1 / 4 * Real.log 5 - 1 / 2 * Real.log Real.goldenRatio := by
    rw [Real.log_sqrt (by positivity), Real.log_mul h5pos.ne' (inv_ne_zero hφpos.ne'),
      Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    ring
  have hlog_rhs : Real.log (5 ^ 5 * Real.goldenRatio ^ 6) =
      5 * Real.log 5 + 6 * Real.log Real.goldenRatio := by
    rw [Real.log_mul (by positivity) (pow_ne_zero 6 hφpos.ne'), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hs1, hs2, hlog_s1, hlog_s2, hlog_rhs]
  linarith

/-- Absolute summability of the third series $\sum_{n=1}^\infty \frac{v_n(4, 1)}{n^2 \binom{2n}{n}}
(H_{2n} - H_{n-1})$. -/
theorem summable_lucasV_four_one_harmonic_sum :
    Summable (fun n : ℕ+ ↦
      ((lucasV (4 : ℤ) 1 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) :=
  summable_lucasSeq_harmonic_of_angles (lucasV (4 : ℤ) 1) lucasV_four_one_eq_angles

/-- Sun's third conjecture (Theorem `\ref{thm-sun's-conj}`, `\eqref{equ:2022a}`):
$$\sum_{n=1}^\infty \frac{v_n(4, 1)}{n^2 \binom{2n}{n}} (H_{2n} - H_{n-1})
  = \frac{23 \zeta(3) + 2 \pi^2 \log(2 + \sqrt{3})}{12}.$$ -/
theorem lucasV_four_one_harmonic_sum_eq :
    (∑' n : ℕ+,
      ((lucasV (4 : ℤ) 1 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      (23 * (riemannZeta 3).re + 2 * Real.pi ^ 2 * Real.log (2 + Real.sqrt 3)) / 12 := by
  have h1 : Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show Real.pi / 6 = (1 / 6 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  have h2 : 5 * Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show 5 * Real.pi / 6 = (5 / 6 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  rw [tsum_lucasSeq_harmonic_of_angles (lucasV (4 : ℤ) 1) h1 h2 lucasV_four_one_eq_angles]
  have hcl := Real.multipleClausen_three_pi_div_six_add
  have hs1 : 2 * Real.sin ((Real.pi / 6) / 2) = Real.sqrt (2 - Real.sqrt 3) := by
    rw [show (Real.pi / 6) / 2 = Real.pi / 12 by ring, sin_pi_div_twelve]; ring
  have hs2 : 2 * Real.sin ((5 * Real.pi / 6) / 2) = Real.sqrt (2 + Real.sqrt 3) := by
    rw [show (5 * Real.pi / 6) / 2 = 5 * Real.pi / 12 by ring, sin_five_pi_div_twelve]; ring
  have hinv : 2 - Real.sqrt 3 = (2 + Real.sqrt 3)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos : 0 < 2 + Real.sqrt 3 := by positivity
  have hlog1 : Real.log (Real.sqrt (2 - Real.sqrt 3)) = -(1 / 2) * Real.log (2 + Real.sqrt 3) := by
    rw [hinv, Real.log_sqrt (inv_nonneg.mpr hpos.le), Real.log_inv]
    ring
  have hlog2 : Real.log (Real.sqrt (2 + Real.sqrt 3)) = 1 / 2 * Real.log (2 + Real.sqrt 3) := by
    rw [Real.log_sqrt hpos.le]
    ring
  rw [hs1, hs2, hlog1, hlog2]
  linarith

/-- Absolute summability of the fourth series $\sum_{n=1}^\infty \frac{v_n(4, 2)}{n^2 \binom{2n}{n}}
(H_{2n} - H_{n-1})$. -/
theorem summable_lucasV_four_two_harmonic_sum :
    Summable (fun n : ℕ+ ↦
      ((lucasV (4 : ℤ) 2 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) :=
  summable_lucasSeq_harmonic_of_angles (lucasV (4 : ℤ) 2) lucasV_four_two_eq_angles

/-- Repaired evaluation of Sun's fourth conjecture (Theorem `\ref{thm-sun's-conj}`,
`\eqref{equ:2022b}`):
$$\sum_{n=1}^\infty \frac{v_n(4, 2)}{n^2 \binom{2n}{n}} (H_{2n} - H_{n-1})
  = \frac{259 \zeta(3) + 2 \pi^2 (5 \log 2 + 8 \log(1 + \sqrt{2}))}{128}.$$ -/
theorem lucasV_four_two_harmonic_sum_eq :
    (∑' n : ℕ+,
      ((lucasV (4 : ℤ) 2 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      (259 * (riemannZeta 3).re +
        2 * Real.pi ^ 2 * (5 * Real.log 2 + 8 * Real.log (1 + Real.sqrt 2))) / 128 := by
  have h1 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show Real.pi / 4 = (1 / 4 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  have h2 : 3 * Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [show 3 * Real.pi / 4 = (3 / 4 : ℝ) * Real.pi by ring]
    exact pi_mem_Icc_of_nonneg_of_le_one (by norm_num) (by norm_num)
  rw [tsum_lucasSeq_harmonic_of_angles (lucasV (4 : ℤ) 2) h1 h2 lucasV_four_two_eq_angles]
  have hcl := Real.multipleClausen_three_pi_div_four_add
  have hs1 : 2 * Real.sin ((Real.pi / 4) / 2) = Real.sqrt (2 - Real.sqrt 2) := by
    rw [show (Real.pi / 4) / 2 = Real.pi / 8 by ring, sin_pi_div_eight]; ring
  have hs2 : 2 * Real.sin ((3 * Real.pi / 4) / 2) = Real.sqrt (2 + Real.sqrt 2) := by
    rw [show (3 * Real.pi / 4) / 2 = 3 * Real.pi / 8 by ring, sin_three_pi_div_eight]; ring
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1spos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have hfac : 2 + Real.sqrt 2 = Real.sqrt 2 * (1 + Real.sqrt 2) := by nlinarith
  have hprod : (2 - Real.sqrt 2) * (2 + Real.sqrt 2) = 2 := by nlinarith
  have hdiv : 2 - Real.sqrt 2 = 2 / (2 + Real.sqrt 2) := by
    rw [eq_div_iff (by positivity)]; exact hprod
  have hlog2 : Real.log (Real.sqrt (2 + Real.sqrt 2)) =
      1 / 4 * Real.log 2 + 1 / 2 * Real.log (1 + Real.sqrt 2) := by
    rw [hfac, Real.log_sqrt (by positivity), Real.log_mul h2pos.ne' h1spos.ne',
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    ring
  have hlog1 : Real.log (Real.sqrt (2 - Real.sqrt 2)) =
      1 / 4 * Real.log 2 - 1 / 2 * Real.log (1 + Real.sqrt 2) := by
    rw [hdiv, Real.log_sqrt (div_nonneg (by norm_num) (by positivity)),
      Real.log_div (by norm_num) (by positivity), hfac, Real.log_mul h2pos.ne' h1spos.ne',
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    ring
  rw [hs1, hs2, hlog1, hlog2]
  linarith

/-- Exact discrepancy between the true series value in `\eqref{equ:2022b}` and the formula
printed in Xu--Zhao (`arXiv:2204.08277v1`, Theorem `\ref{thm-sun's-conj}`): the difference equals
$\pi^2 \log(2) / 64$. -/
theorem lucasV_four_two_harmonic_sum_sub_printed_eq :
    (∑' n : ℕ+,
      ((lucasV (4 : ℤ) 2 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) -
      (259 * (riemannZeta 3).re +
        2 * Real.pi ^ 2 * (4 * Real.log 2 + 8 * Real.log (1 + Real.sqrt 2))) / 128 =
      Real.pi ^ 2 * Real.log 2 / 64 := by
  rw [lucasV_four_two_harmonic_sum_eq]
  ring

/-- Counterexample refuting the printed `4 log 2` formula for `\eqref{equ:2022b}` in Xu--Zhao
(`arXiv:2204.08277v1`, Theorem `\ref{thm-sun's-conj}`). -/
theorem lucasV_four_two_harmonic_sum_ne_printed :
    (∑' n : ℕ+,
      ((lucasV (4 : ℤ) 2 (n : ℕ) : ℤ) : ℝ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) ≠
      (259 * (riemannZeta 3).re +
        2 * Real.pi ^ 2 * (4 * Real.log 2 + 8 * Real.log (1 + Real.sqrt 2))) / 128 := by
  intro heq
  have hdiff := lucasV_four_two_harmonic_sum_sub_printed_eq
  rw [heq, sub_self] at hdiff
  have hpos : 0 < Real.pi ^ 2 * Real.log 2 / 64 :=
    div_pos (mul_pos (pow_pos Real.pi_pos 2) (Real.log_pos (by norm_num))) (by norm_num)
  linarith

/-- Combined statement of Theorem `\ref{thm-sun's-conj}` (`\eqref{equ:10.62}`, `\eqref{equ:10.63}`,
`\eqref{equ:2022a}`, and the repaired `\eqref{equ:2022b}` with `5 \log 2`): all four Apéry-like
inverse central binomial harmonic sums involving $L_{2n}$, $v_n(5, 5)$, $v_n(4, 1)$, and
$v_n(4, 2)$. -/
theorem sun_conjectures :
    ((∑' n : ℕ+,
        ((lucasV (1 : ℤ) (-1) (2 * (n : ℕ)) : ℤ) : ℝ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
        (41 * (riemannZeta 3).re + 4 * Real.pi ^ 2 * Real.log Real.goldenRatio) / 25) ∧
    ((∑' n : ℕ+,
        ((lucasV (5 : ℤ) 5 (n : ℕ) : ℤ) : ℝ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
        (124 * (riemannZeta 3).re + Real.pi ^ 2 * Real.log (5 ^ 5 * Real.goldenRatio ^ 6)) / 50) ∧
    ((∑' n : ℕ+,
        ((lucasV (4 : ℤ) 1 (n : ℕ) : ℤ) : ℝ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
        (23 * (riemannZeta 3).re + 2 * Real.pi ^ 2 * Real.log (2 + Real.sqrt 3)) / 12) ∧
    ((∑' n : ℕ+,
        ((lucasV (4 : ℤ) 2 (n : ℕ) : ℤ) : ℝ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
        (259 * (riemannZeta 3).re +
          2 * Real.pi ^ 2 * (5 * Real.log 2 + 8 * Real.log (1 + Real.sqrt 2))) / 128) :=
  ⟨lucasNumber_two_mul_harmonic_sum_eq, lucasV_five_five_harmonic_sum_eq,
    lucasV_four_one_harmonic_sum_eq, lucasV_four_two_harmonic_sum_eq⟩

end MainTheorem

end Papers.arxiv_2204_08277
