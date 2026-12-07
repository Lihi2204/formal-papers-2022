# Formalization of *A visual tour via the Definite Integration $\int_{a}^{b}\frac{1}{x}dx$* (`arXiv:2205.09033v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips encountered in the
compiled LaTeX source (`Visual_tour_via_integration.tex`,
`arXiv:2205.09033v3`), together with their compiled Lean 4 counterexample theorems (verified under
standard Lean axioms) and adjusted formulations.

---

### 1. Boundary case `n = 1` for `1 - γ_n > 0` in Section 6 (`Tour-5`, line 172)

- **Source location**: `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`), line 172 (`arXiv:2205.09033v3`).
- **Source statement**: *"It is seen from the figure that $\{1 - \gamma_n\}$ is strictly monotone
  increasing, and $1 - \gamma_n > 0$. That is $\{\gamma_n\}$ is strictly monotone decreasing sequence
  and $\gamma_n$ is bounded above by $1$."*
- **Note**: At $n = 1$, $\gamma_1 = 1 - \ln 1 = 1$, so $1 - \gamma_1 = 0$ rather than
  $1 - \gamma_1 > 0$. Strict positivity $1 - \gamma_n > 0$ (equivalently $\gamma_n < 1$) holds for
  all $n \ge 2$, while $\gamma_n \le 1$ (equivalently $1 - \gamma_n \ge 0$) holds for all $n \ge 1$.
- **Compiled counterexample**:
  - `Papers.arxiv_2205_09033.one_sub_gammaSeq_one_eq_zero` (`1 - gammaSeq 1 = 0`)
  - `Papers.arxiv_2205_09033.not_forall_one_le_zero_lt_one_sub_gammaSeq`
    (`¬ (∀ n : ℕ, 1 ≤ n → 0 < 1 - gammaSeq n)`)
- **Resolution in formalization**: `Papers.arxiv_2205_09033.gammaSeq_le_one` proves
  `gammaSeq n ≤ 1` for all `1 ≤ n`, and `Papers.arxiv_2205_09033.gammaSeq_lt_one` proves
  `gammaSeq n < 1` (equivalently `0 < 1 - gammaSeq n`) for all `2 ≤ n`.

---

### 2. Typographical reciprocal `1 / n` for `1 / (n + 1)` in Section 6 (`Tour-5`, line 187)

- **Source location**: `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`), line 187 (`arXiv:2205.09033v3`).
- **Source statement**: Applying Figure 13 ($\ln b - \ln a > \frac{b - a}{b}$ for $b > a > 0$) with
  $a = n$ and $b = n + 1$, the source writes:
  $$\gamma_n > \ln(n + 1) - \ln n > \frac{1}{n} > 0.$$
- **Note**: For $a = n$ and $b = n + 1$, the lower rectangle bound $\frac{b - a}{b}$ equals
  $\frac{(n + 1) - n}{n + 1} = \frac{1}{n + 1}$, whereas $\frac{1}{n}$ is the upper rectangle bound
  (Figure 14): in fact $\ln(n + 1) - \ln n < \frac{1}{n}$ for every $n \ge 1$, and at $n = 1$ we
  have $\gamma_1 = 1 = \frac{1}{1}$.
- **Compiled counterexample**:
  - `Papers.arxiv_2205_09033.log_succ_sub_log_lt_one_div`
    (`Real.log ((n : ℝ) + 1) - Real.log n < 1 / (n : ℝ)` for every `1 ≤ n`)
  - `Papers.arxiv_2205_09033.not_one_div_lt_log_succ_sub_log`
    (`¬ (1 / (n : ℝ) < Real.log ((n : ℝ) + 1) - Real.log n)` for every `1 ≤ n`)
  - `Papers.arxiv_2205_09033.not_one_div_lt_gammaSeq_one` (`¬ (1 / (1 : ℝ) < gammaSeq 1)`)
- **Resolution in formalization**: `Papers.arxiv_2205_09033.one_div_succ_lt_gammaSeq` and
  `Papers.arxiv_2205_09033.log_succ_sub_log_lt_gammaSeq` prove the corrected chain
  `1 / ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) - Real.log n < gammaSeq n` for all `1 ≤ n`, which
  suffices for `0 < gammaSeq n` and convergence to `Real.eulerMascheroniConstant ∈ Set.Ico 0 1`.

---

### 3. Upper-rectangle bound direction for `Γ_{n+1} - Γ_n` in Section 6 (`Tour-5`, line 198)

- **Source location**: `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`), lines 192–198 (`arXiv:2205.09033v3`).
- **Source statement**: Writing
  $\Gamma_{n+1} - \Gamma_n = \frac{1}{n + 1} - \left(\ln(n + \frac{3}{2}) - \ln(n + \frac{1}{2})\right)$,
  the text cites Figure 14 ($\ln b - \ln a < \frac{b - a}{a}$) to write:
  $$\Gamma_{n+1} - \Gamma_n < \frac{1}{n + 1} - \frac{1}{n + \frac{1}{2}} < 0.$$
- **Note**: Figure 14 gives the *upper* bound
  $\ln(n + \frac{3}{2}) - \ln(n + \frac{1}{2}) < \frac{1}{n + 1/2}$, which bounds
  $-\left(\ln(n + \frac{3}{2}) - \ln(n + \frac{1}{2})\right)$ from *below* rather than above; in
  fact $\frac{1}{n + 1} - \frac{1}{n + 1/2} < \Gamma_{n+1} - \Gamma_n$ holds strictly for every
  $n \ge 1$. To deduce $\Gamma_{n+1} - \Gamma_n < 0$, one instead uses the midpoint-tangent lower
  bound (Figure 2) on $[n + \frac{1}{2}, n + \frac{3}{2}]$, which gives
  $\frac{1}{n + 1} < \ln(n + \frac{3}{2}) - \ln(n + \frac{1}{2})$.
- **Compiled counterexample**:
  - `Papers.arxiv_2205_09033.halfShiftSeq_step_gt_upper_rect_diff`
    (`1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 2) < halfShiftSeq (n + 1) - halfShiftSeq n` for every `1 ≤ n`)
  - `Papers.arxiv_2205_09033.not_halfShiftSeq_step_lt_upper_rect_diff`
    (`¬ (halfShiftSeq (n + 1) - halfShiftSeq n < 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 2))` for every `1 ≤ n`)
- **Resolution in formalization**: `Papers.arxiv_2205_09033.strictAntiOn_halfShiftSeq` uses
  `midpoint_lt_log_sub_log` on `[n + 1 / 2, n + 3 / 2]` to prove
  `1 / ((n : ℝ) + 1) < Real.log ((n : ℝ) + 3 / 2) - Real.log ((n : ℝ) + 1 / 2)` and hence
  `halfShiftSeq (n + 1) < halfShiftSeq n` for all `1 ≤ n`.

## Source & Attribution

- **Title**: *A visual tour via the Definite Integration $\int_{a}^{b}\frac{1}{x}dx$*
- **Author(s)**: Bikash Chakraborty
- **Copyright**: Copyright © 2022 Bikash Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09033 (`arXiv:2205.09033v3`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers every mathematical definition, area comparison, intermediate step,
theorem, remark, and corollary in the compiled LaTeX source
`Visual_tour_via_integration.tex` (`arXiv:2205.09033v3`). All
proofs are complete (`0` `sorry`s) and verified under standard Lean axioms. Minor Section 6
statement discrepancies together with their compiled counterexample theorems and adjusted formulations
are documented in `## Formalization Notes`. In addition, in `Visual_tour_via_integration.tex` line
105, the caption of Figure 6 repeats Figure 7's integral formula while the text and figure depict
$\int_a^b \frac{dx}{x \ln a} < \frac{1}{a}(b - a)$ (both true inequalities are formalized in
`ExpPiAndBounds.lean`), and line 165 announces $\gamma \in (1 / 2, 1)$ whereas the proof in lines
215–218 directly yields $\gamma \in [1 / 2, 1)$ (both enclosures are formalized in
`EulerConstant.lean`).

All declarations live inside `namespace Papers.arxiv_2205_09033` and are re-exported by
[`Papers/arxiv_2205_09033.lean`](Papers/arxiv_2205_09033/).

---

## Module & Theorem Map

| Paper Section (`Visual_tour_via_integration.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2205_09033.*`) |
|:--- |:--- |:--- |
| **Section 1 (`Introduction`, lines 40–55)**: monotonicity, continuity, and integrability of `1 / x`; strict monotonicity of `t ↦ ∫ x in 1..t, 1 / x`; secant-trapezoid upper bound (Fig. 1); midpoint-tangent lower bound (Fig. 2); rectangle bounds (Figs. 13–14) | [`Basic.lean`](Papers/arxiv_2205_09033/Basic.lean) | `strictAntiOn_one_div`, `continuousOn_one_div`, `intervalIntegrable_one_div`, `integral_one_div_eq_log_sub`, `strictMonoOn_integral_one_div`, `secant_bound_one_div`, `integral_one_div_lt_trapezoid`, `log_sub_log_lt_trapezoid`, `tangent_bound_one_div`, `midpoint_lt_integral_one_div`, `midpoint_lt_log_sub_log`, `div_lt_integral_one_div`, `div_lt_log_sub_log`, `integral_one_div_lt_div`, `log_sub_log_lt_div` |
| **Section 2 (`Tour-1`, lines 57–82)**: Farhadian's generalized Euler limit (`Theorem 1`), classical Euler-limit specializations, and `(1 + a_n) ^ (1 / a_n) → e` (`Remark 1`) via area sandwich inequalities | [`EulerLimitAndSeries.lean`](Papers/arxiv_2205_09033/EulerLimitAndSeries.lean) | `midpoint_lt_log_rpow_ratio`, `log_rpow_ratio_lt_trapezoid`, `farhadian_euler_limit_of_tendsto_div`, `farhadian_euler_limit`, `tendsto_succ_div_rpow_self`, `midpoint_lt_log_one_add`, `log_one_add_lt_trapezoid`, `tendsto_one_add_rpow_inv`, `tendsto_one_add_inv_rpow_self` |
| **Section 3 (`Tour-2`, lines 84–95)**: geometric series `1 + 1/r + 1/r^2 + ⋯ = r/(r - 1)` for `r > 1` via equal area integrals, 2D Tonelli region decomposition, and rectangular strip summation | [`EulerLimitAndSeries.lean`](Papers/arxiv_2205_09033/EulerLimitAndSeries.lean) | `integral_one_div_one_to_r_eq_inv_r_to_one`, `rect_upper_left_area_eq_lower_right`, `hasSum_geometric_strip_area`, `tsum_geometric_strip_area_eq`, `hasSum_one_div_pow`, `tsum_one_div_pow_eq` |
| **Section 4 (`Tour-3`, lines 97–137)**: `b^a < a^b` for `e ≤ a < b` (`Visual Proof-1` and `Visual Proof-2`), `b^e < e^b` for `e < b` (`Corollary 1`), and `π^e < e^π` (`Corollary 2`) | [`ExpPiAndBounds.lean`](Papers/arxiv_2205_09033/ExpPiAndBounds.lean) | `integral_one_div_mul_log_lt_div`, `log_div_log_sub_one_lt_div_sub_one_of_proof1`, `mul_log_lt_mul_log_of_exp_one_le`, `rpow_lt_rpow_of_exp_one_le_proof1`, `integral_one_div_mul_log_bounds_lt`, `log_sub_log_lt_log_mul_div_sub_one`, `rpow_lt_rpow_of_exp_one_le`, `integral_one_div_exp_one_lt`, `log_sub_one_lt_div_exp_one_sub_one`, `rpow_exp_one_lt_exp_one_rpow`, `rpow_exp_one_lt_exp`, `pi_rpow_exp_one_lt_exp_one_rpow_pi`, `pi_rpow_exp_one_lt_exp_pi` |
| **Section 5 (`Tour-4`, lines 139–161)**: rational enclosure `2.7 < e < 2.75` via midpoint and trapezoidal partitions of `∫ x in 4..11, 1 / x` and `∫ x in 10..27, 1 / x` | [`ExpPiAndBounds.lean`](Papers/arxiv_2205_09033/ExpPiAndBounds.lean) | `one_lt_integral_one_div_four_eleven`, `integral_one_div_exp_one_lt_eleven_div_four`, `exp_one_lt_two_point_seven_five`, `integral_one_div_ten_twenty_seven_lt_one`, `integral_one_div_twenty_seven_div_ten_lt_exp_one`, `two_point_seven_lt_exp_one`, `exp_one_mem_Ioo_two_point_seven` |
| **Section 6 (`Tour-5`, lines 163–218)**: monotonicity, bounds, monotone convergence of `γ_n`, Mathlib's `Real.eulerMascheroniSeq`, and `Γ_n` to `Real.eulerMascheroniConstant ∈ [1/2, 1)` (and `(1/2, 1)`), plus compiled Section 6 counterexamples | [`EulerConstant.lean`](Papers/arxiv_2205_09033/EulerConstant.lean) | `gammaSeq`, `halfShiftSeq`, `gammaSeq_eq_eulerMascheroniSeq'`, `eulerMascheroniSeq_eq_gammaSeq_sub`, `one_sub_gammaSeq_eq`, `strictMonoOn_one_sub_gammaSeq`, `strictAntiOn_gammaSeq`, `gammaSeq_le_one`, `gammaSeq_lt_one`, `one_sub_gammaSeq_one_eq_zero`, `not_forall_one_le_zero_lt_one_sub_gammaSeq`, `strictMonoOn_eulerMascheroniSeq_Ici`, `eulerMascheroniSeq_pos`, `log_succ_sub_log_lt_gammaSeq`, `one_div_succ_lt_gammaSeq`, `log_succ_sub_log_lt_one_div`, `not_one_div_lt_log_succ_sub_log`, `not_one_div_lt_gammaSeq_one`, `exists_tendsto_gammaSeq_mem_Ico`, `tendsto_gammaSeq_mem_Ico_zero_one`, `strictAntiOn_halfShiftSeq`, `halfShiftSeq_step_gt_upper_rect_diff`, `not_halfShiftSeq_step_lt_upper_rect_diff`, `integral_one_to_nat_lt_trapezoid_sum`, `trapezoid_sum_eq`, `one_half_lt_halfShiftSeq`, `gammaSeq_sub_halfShiftSeq_bounds`, `exists_tendsto_halfShiftSeq_mem_Ico`, `tendsto_gammaSeq_and_halfShiftSeq_mem_Ico`, `eulerMascheroniConstant_mem_Ioo` |
