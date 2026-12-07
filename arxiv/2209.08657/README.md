# Online Regenerative Learning (`arXiv:2209.08657v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v2`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) across `Papers.arxiv_2209_08657` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Online Regenerative Learning*
- **Author(s)**: Owen Shen
- **Copyright**: Copyright © 2022 Owen Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08657 (`arXiv:2209.08657v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 6.1 (`main.tex:1151-1157`, `arXiv:2209.08657v2`) is formalized explicitly as the `Prop` definitions `Papers.arxiv_2209_08657.nonstationaryTrendRegretConjecture` and `Papers.arxiv_2209_08657.nonstationaryTrendRegretConjectureLiteral` on `NonstationaryTrendModel`, not as kernel axioms.

## Scope & Summary

- **Completeness & Verification**: Every compiled definition, assumption, lemma, proposition, theorem, corollary, algorithm, and open conjecture in `main.tex` (`arXiv:2209.08657v2`) is formalized across 21 Lean 4 modules under `Papers.arxiv_2209_08657` with zero `sorry`s and standard Lean axioms only.
- **Repaired Formulations & Proof-Gap Closures (see `## Formalization Notes`)**: Twelve statements in `main.tex` (`arXiv:2209.08657v2`) fail as literally printed under the paper's standing assumptions (Proposition 2.2 variance formula, Theorems 1.1 / 2.4 and Corollary 2.5 Hoeffding constants/sign, Proposition 3.8 `λ` factor, Lemma A.6 Matrix Chernoff exponent, Proposition 3.10 `t`-decoupling, Proposition A.2 missing factor of 2, Proposition 3.11 union-bound sign, Lemmas A.12–A.13 natural-log constants/truncation, Proposition 4.3 missing expectation, and Theorem 4.4 intra-cycle dependency). Each literal failure is witnessed by a verified counterexample theorem under standard Lean axioms, and every downstream result (including Theorems 1.1–1.4, 3.3, 3.7, 3.12, 4.6, and 4.7) is proved on the sharp repaired statements, closing proof gaps in Proposition A.1, dual convergence integration, Algorithm 1 stopping-time coupling, and Algorithm 2 post-cycle regret analysis.
- **Open Conjecture**: Conjecture 6.1 (`main.tex:1151-1157`) is formalized explicitly as `Papers.arxiv_2209_08657.nonstationaryTrendRegretConjecture` (for the `DualBasedPolicy` `alg5TrendAdaptivePolicy`) and `Papers.arxiv_2209_08657.nonstationaryTrendRegretConjectureLiteral` (for the literal warmup-zero execution `alg5WarmupZeroAction` / `alg5WarmupZeroRev`) on `NonstationaryTrendModel`, both solving the Algorithm 5 dual LP over the full nonnegative orthant `p ≥ 0` via `olpDualOptSelectorOrthant` (with non-vacuity witness `nonstationaryTrendModel_nonempty`).
- **Section 5–6 Empirical Figures**: All 23 figure blocks in `main.tex:789-1148` (`re_price*`, `Alg_2_*`, `Alg_3_*`, `Alg_4_Input_*` [present as lowercase `Alg_4_input_*.pdf` in `arXiv:2209.08657`], `Random*`, `Linear*`) are numerical simulation plots illustrating empirical regret and resource depletion trajectories; Algorithms 3, 4, and 5 referenced in those plots are formalized directly from `main.tex` using full-orthant dual LP solving (`olpDualOptSelectorOrthant`), with both `DualBasedPolicy` and literal warmup-zero (`alg3WarmupZeroAction`, `alg5WarmupZeroAction`) variants.

## Formalization Notes

All notes below pertain to Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v2`, `main.tex`). Every counterexample theorem below is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using all standing assumptions of the paper, and every downstream theorem in `Papers.arxiv_2209_08657` is proved on the sharp repaired formulation.

### Literal Source Discrepancies, Counterexamples, and Sharp Repairs

1. **Proposition 2.2 — Uncentered regenerative CLT variance and LHS scaling** (`main.tex:270-281`, `arXiv:2209.08657v2`)
   - *Source note*: The statement writes the uncentered cycle variance `Var[R₀] / E[τ₀]` (and includes an extra `t^{-1}` inside the parentheses on the left-hand side) rather than Smith's (1955) centered variance `Var[R₀ - α τ₀] / E[τ₀]`.
   - *Counterexample*: `Papers.arxiv_2209_08657.not_regen_clt_continuous_verbatim` (`ContinuousRegenerative.lean`) constructs a non-delayed continuous-time regenerative process with constant `f ≡ 1` and i.i.d. coin-flip cycle lengths `τ_k ∈ {1, 2}` (`E[τ₀] = 3/2`, `α = 1`). The centered fluctuation `(1 / √t) ∫₀^t (f(X(s)) - α) ds` is identically `0` and has Smith variance `Var[R₀ - α τ₀] / E[τ₀] = 0`, whereas `Var[R₀] / E[τ₀] = 1 / 6 > 0`, refuting weak convergence to `N(0, Var[R₀] / E[τ₀])`.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.regen_clt_continuous` proves the standard Anscombe–Rényi / Smith CLT `(1 / √t) ∫₀^t (f(X(s)) - α) ds ⇒ N(0, Var[R₀ - α τ₀] / E[τ₀])`.

2. **Theorems 1.1 / 2.4 — Continuous-time regenerative Hoeffding exponential bound** (`main.tex:200-214`, `main.tex:297-309`, `arXiv:2209.08657v2`)
   - *Source note*: Three parameter slips appear in the literal exponent and threshold: (i) denominator `2 M²` instead of `(b - a)² = 4 M²` when `|f(X)| ≤ M`, (ii) conflation of the renewal rate `1 / E[τ₀]` with `E[τ₀]` in the renewal-count deviation term `(λ - δ)² λ²`, and (iii) the threshold `T M K / ε < t` missing a factor of `2` (respectively `(b - a) T K / ε < t`).
   - *Counterexample*: `Papers.arxiv_2209_08657.not_paper_regen_hoeffding_verbatim` (`ContinuousRegenHoeffding.lean`) exhibits a unit-cycle process taking values `±100` equally likely (`M = 100`, `T = 1`, `E[τ₀] = 1`, `α = 0`, `ε = 99`, `t = 100`, `K = 98`, `δ = 47 / 100`) where `T M K / ε < t` holds yet the literal right-hand side is strictly smaller than `(1/2)^100 ≤ ℙ(|(1/t) ∫₀^t (X(s) - α) ds| > ε)`.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.regen_hoeffding_continuous` and `Papers.arxiv_2209_08657.regen_hoeffding_continuous_Icc` prove the corrected two-sided and one-sided bounds using `(b - a)²` (`= 4 M²`), ceiling count `⌈(1 / E[τ₀] + δ) t⌉₊`, and `2 T M K / ε < t` (respectively `(b - a) T K / ε < t`).

3. **Corollary 2.5 — Sign omission in continuous-time lower-tail Hoeffding inequality** (`main.tex:315-332`, `arXiv:2209.08657v2`)
   - *Source note*: The lower-tail event is written `ℙ((1/t) ∫₀^t (f(X(s)) - α) ds < ε)` instead of `< -ε`.
   - *Counterexample*: `Papers.arxiv_2209_08657.not_paper_regen_hoeffding_cor_verbatim` (`ContinuousRegenHoeffding.lean`) sets `f ≡ 0` inside `(-1, 1)` (`a = -1`, `b = 1`, `t = 300`, `K = 4`, `δ = 1 / 10`, `ε = 1 / 2`), giving left-hand side `1` while the literal exponential bound is strictly below `1`.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.regen_hoeffding_continuous_Icc_le` proves the bound on `{ω | (1 / t) * ∫ s in 0..t, (f (X s ω) - α) ≤ -ε}` (and `_ge` for `≥ ε`).

4. **Proposition 3.8 — `λ` vs. `1 / λ` cycle-normalization factor** (`main.tex:506-515`, `main.tex:1253-1266`, `arXiv:2209.08657v2`)
   - *Source note*: The second-order kernel integral in Proposition 3.8 writes `λ ∑_{i=1}^{τ₁}` rather than `(1 / λ) ∑_{i=1}^{τ₁}` where `λ = E[τ₁]`.
   - *Counterexample*: `Papers.arxiv_2209_08657.not_propQ1_with_lambda_factor` (`OLPFormulation.lean`) exhibits a deterministic `m = 2`, `τ ≡ 2` instance (`p* = 0`, `p = e₀`) satisfying all standing constraints where multiplying the kernel term by `λ = 2` violates the identity.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.prop_Q1_cycle_decomp` proves the exact identity with factor `(∫ ω, (τ ω : ℝ) ∂μ)⁻¹`.

5. **Lemma A.6 — Matrix Chernoff exponent** (`main.tex:1738-1744`, `arXiv:2209.08657v2`)
   - *Source note*: The exponent is written `-n λ_min² / (4 ā²)` instead of `-n λ_min / (8 ā²)` (standard Matrix Chernoff lower tail at `δ = 1 / 2`, which is linear in `λ_min / ā²`, not quadratic).
   - *Counterexample*: `Papers.arxiv_2209_08657.not_lemmaA5_verbatim` (`OLPMatrixChernoff.lean`) takes `m = 2`, `n = 3` i.i.d. uniform samples from `{(10, 0), (0, 10)}` (`ā = 10`, `λ_min = 50`), giving failure probability `1 / 4 > 2 exp(-3 · 50² / (4 · 10²))`.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.lemma_A5_matrix_chernoff` and `Papers.arxiv_2209_08657.isRegenerativeOLP_matrixChernoff` prove `ℙ(λ_min(M_n) ≤ λ_min / 2) ≤ m exp(-n λ_min / (8 ā²))`.

6. **Proposition 3.10 — Subgradient concentration exponent and free time parameter `t`** (`main.tex:526-535`, `main.tex:1299-1325`, `arXiv:2209.08657v2`)
   - *Source note*: The literal statement leaves an auxiliary regenerative-Hoeffding parameter `t` decoupled from the sample size `n` in the concentration rate (while also misstating `T` vs. `1 / λ`).
   - *Counterexample*: `Papers.arxiv_2209_08657.not_prop_Q3_verbatim` (`DualConcentrationUniform.lean`) shows on a joint `Uniform[-1, 1]` `IsRegenerativeOLP` witness (`m = 1`, `n = 12`, `ε = 1 / 2`, `δ = 1 / 100`, `t = 200000`) that the literal right-hand side is strictly smaller than the true tail probability.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.prop_Q3_subgrad_conc` (and `prop_Q3_subgrad_conc_threshold`) establish the unconditional `O(m exp(-n ε² / (4 m ā² T²)))` sub-Gaussian bound using `DiscreteRegenerativeProcess.regen_hoeffding_discrete_uncond`.

7. **Proposition A.2 — Missing factor of 2 on two-sided cell-oscillation tail** (`main.tex:1388-1398`, `arXiv:2209.08657v2`)
   - *Source note*: Proposition A.2 omits the factor of `2` in front of `exp(-n ε² / (2 λ T²))` on the two-sided cell-oscillation tail event `|...| ≥ 2 ε ā max_{p ∈ K} ‖p - p_{kl}‖₂` (while also leaving `t` uncoupled in `ε̃(δ, K)` and using non-strict `≥` which degenerates at `ρ = 0`). On a non-degenerate compact cell `K ⊆ Ω_p` with strictly positive radius `ρ > 0`, a bimodal price mixture satisfying Assumptions 1*–3* (including `n > m`) violates the single-exponential bound.
   - *Counterexample*: `Papers.arxiv_2209_08657.not_prop_410_verbatim` (`DualConcentrationUniform.lean`) constructs a three-uniform mixture `IsRegenerativeOLP` witness (`n = 2 > m = 1`, `T = λ = 2`, conditional expectation given `(a₁, ..., aₙ)`) on the non-degenerate compact cell `K = Ω_p = [0, 1]` (`p_rep = 1 / 2`, `ρ = 1 / 2 > 0`, `ε = 23 / 100`, `2 ε ā ρ = 23 / 100 > 0`) whose literal RHS is strictly below the true tail probability (`≥ 998 / 1000`).
   - *Repaired formalization*: `Papers.arxiv_2209_08657.prop_410_cellOsc_conc` (`DualConcentration.lean`) proves the strict one-sided upper-tail bound `e² exp(-4 n ε² / T²)` via `DiscreteRegenerativeProcess.regen_hoeffding_discrete_uncond_ge`.

8. **Proposition 3.11 — Sign slip on union-bound term** (`main.tex:537-552`, `main.tex:1327-1432`, `arXiv:2209.08657v2`)
   - *Source note*: The lower probability bound writes `1 - ... + 2 exp(-n ε² / (2 λ T²)) (2 N)^m - ...`, with `+` instead of `-` on the second-order concentration failure probability, making the lower bound exceed `1`.
   - *Counterexample*: `Papers.arxiv_2209_08657.not_prop_Q4_verbatim` (`DualConcentrationUniform.lean`) evaluates the literal formula at `n = 200`, `ε = 1 / 100` on the `Uniform[-1, 1]` witness and proves it strictly exceeds `1 ≥ ℙ(...)`.
   - *Repaired formalization*: `Papers.arxiv_2209_08657.prop_Q4_uniform_quadratic_lower` proves the stronger bound `1 - 2 e² (2 N)^m exp(-n ε² / T²)` via a tight coordinate-wise geometric onion partition (`DualConcentrationUniform.lean`), while `isRegenerativeOLP_matrixChernoff` bounds the Matrix-Chernoff event by `m exp(-n λ_min / (8 ā²))` (`DualConcentrationUniform.lean`).

9. **Lemma A.12 — Natural log vs. base-2 log at `m = 2`** (`main.tex:1806-1812`, `arXiv:2209.08657v2`)
   - *Source note*: `∫₀^∞ (exp(log m - x log m) ∧ 1) dx = 1 + 1 / log m`, which exceeds `2` at `m = 2` under natural logarithms (`1 + 1 / log 2 ≈ 2.4427`).
   - *Counterexample*: `Papers.arxiv_2209_08657.integral_exp_log_sub_mul_min_one_eq` and `Papers.arxiv_2209_08657.not_lemma_A10_natural_log_at_two` (`TailIntegrals.lean`).
   - *Repaired formalization*: `lemma_A10_natural_log_le_three` (`≤ 3` for all `m ≥ 2`), `lemma_A10_natural_log_le_two_of_three_le` (`≤ 2` for `m ≥ 3`), and `lemma_A10_log2` (`≤ 2` for all `m ≥ 2` under `Real.logb 2`).

10. **Lemma A.13 — Real-log domain beyond `n` and bound `> 2` under natural logs** (`main.tex:1813-1819`, `arXiv:2209.08657v2`)
    - *Source note*: In `1 ∧ exp(-x m log m log log n + m log(√m log(n / x)))`, for `x ≥ n` we have `√m log(n / x) ≤ 0`, placing the inner logarithm outside the real domain `(0, ∞)` (while `1 ∧ ...` remains bounded), and even restricted to `(0, n)` where `√m log(n / x) > 0`, the natural-log integral strictly exceeds `2` near `m = 2, n = 10` (`≈ 2.194 > 2`).
    - *Counterexample*: `Papers.arxiv_2209_08657.not_lemma_A11_natural_log_at_two_ten` (`TailIntegrals.lean`) proves `2 < ∫ x in Ioo 0 10, min 1 (exp (-x · 2 log 2 log(log 10) + 2 log(√2 log(10 / x))))` directly on `(0, 10)` where `√2 log(10 / x) > 0`.
    - *Repaired formalization*: `Papers.arxiv_2209_08657.lemma_A11_integral_le` (`≤ 4` on `Ioo 0 n` under `Real.log` for `m ≥ 2, n ≥ max m 3`) and `Papers.arxiv_2209_08657.lemma_A11_log2_integral_le` (`≤ 2` on `Ioo 0 n` under `Real.logb 2`).

11. **Proposition 4.3 — Missing expectation `\mathbb{E}[\cdot]`** (`main.tex:646-657`, `main.tex:1488-1516`, `arXiv:2209.08657v2`)
    - *Source note*: Line 654 writes `g_i(p*) - g_i(p) ≤ μ ā² ‖p* - p‖²` pathwise without `\mathbb{E}[\cdot]` (whereas line 650 states `g_i(p*) ≥ g_i(p)`, which holds pathwise as `stageLagrangian_le_self`), which fails because `g_i(p*) - g_i(p)` can have first-order jumps proportional to `‖p* - p‖` on positive-probability regions.
    - *Counterexample*: `Papers.arxiv_2209_08657.not_prop_R1_verbatim` (`RegretErrata.lean`) verifies this on an explicit `Uniform(0, 2)` Assumption 1*–3* witness (`T = 2`).
    - *Repaired formalization*: `Papers.arxiv_2209_08657.prop_R1_quad_upper` and `prop_R1_quad_upper_sub` prove the expected bound `𝔼[g_t(p*) - g_t(p)] ≤ μ_dens ā² ‖p* - p‖²` for fixed `p ∈ Ω_p`.

12. **Theorem 4.4 — Arbitrary history-dependent policies inspecting in-cycle rewards** (`main.tex:660-674`, `main.tex:1517-1553`, `arXiv:2209.08657v2`)
    - *Source note*: Theorem 4.4 is stated for an arbitrary `DualBasedPolicy` `π` whose price `p_t` may depend on the immediately preceding rewards inside the same cycle `[T_k, T_{k+1})`. Because the proof conditions on future regenerative cycles, an intra-cycle policy can correlate `p_t` with `r_t` within the same cycle and break the quadratic expectation bound.
    - *Counterexample*: `Papers.arxiv_2209_08657.not_thm_R2_general_policy` (`RegretErrata.lean`) constructs an explicit 2-step deterministic-cycle (`T = 2`) `Uniform(0, 2)` witness satisfying all Assumptions 1*–3* and a policy `π` inspecting `r₀` at `t = 1` that violates Theorem 4.4 for every constant `K : ℝ`.
    - *Repaired formalization*: `Papers.arxiv_2209_08657.thm_R2_const_policy` proves the zero-boundary bound for fixed price policies (covering Algorithm 1), `thm_R2_repaired_epoch` (`RegretFramework.lean`) matches `main.tex:663`'s `τ_ā`-truncated `L²` sum `E[∑_{t < τ_ā} ‖p_t - p*‖²]` with uniform constant `K` (`thm_R2_repaired_epoch_sharp` gives sharper separate component constants over the full horizon), and `cor_45_repaired_stopping` covers any measurable stopping time `τ ≤ τ_ā` a.s. These repaired statements apply to `L`-epoch policies (with prices constant within each epoch and depending only on prior history) and add an explicit `+ K * T * L` cycle-overlap boundary term (covering Algorithm 2, where `L = O(log n)`). Note that this material weakening does not yield sublinear regret when `L = n` (for example, in step-by-step adaptive policies such as Algorithm 4), since `T * L` is then `Ω(n)`.

### Proof-Gap Closures and Minor Edge-Condition Adjustments

- **Proposition A.1 (`main.tex:1348-1359`)**: In `main.tex:1349`, `\overline{p}_{kl} = arg max_{p ∈ Ω_{kl}} ‖p - p*‖₂` (Lemma A.7, `main.tex:1760`) satisfies `‖p* - p_{kl}‖₂ ≤ ‖p* - \overline{p}_{kl}‖₂`, while the proof at `main.tex:1369` applies Theorem 2.4 (`t > T M K / ε`) with an uncoupled free parameter `t` and yields exponent `-2 ε² (K - 2)² / (K² λ T²) n` rather than `-n ε² / (2 λ T²)`. `DualConcentration.lean` (`prop_L1353_secondOrder_conc`) closes this gap unconditionally via `regen_hoeffding_discrete_uncond_le` using strict `<`, `‖p* - p_rep‖`, and rate `e² exp(-n ε² / T²)` (avoiding the `≤` degeneracy at `K = {p*}`).
- **Algorithm 1 stopping-time coupling (`main.tex:1556-1596`)**: The informal proof treats `t > τ₁` by conditioning on `τ₁` without bounding the incomplete cycle crossing `τ₁` (`(a_j)_j` is i.i.d. across steps, whereas `(r_j)_j` depends on the current cycle). `Alg1Regret.lean` closes this unconditionally via coordinate-wise maximal-deviation (`regen_partialSum_max_l1_le`, `DiscreteRegenerative.lean`) applied directly at stopping time `τ_ā` (`thm_Al1_knownDist_regret_explicit`), yielding `thm_Al1_knownDist_regret` for all `m, n : ℕ` (handling `n = 0` via `regret_alg1_zero`).
- **Algorithm 2 martingale/Doob step (`main.tex:1679-1687`)**: The informal proof applies Doob's maximal inequality to `∑_{j=1}^t a_{ji} (I(r_j > a_jᵀ p_j) - d_i)` as if the summands were a martingale difference sequence, whereas `r_j` is regenerative (not i.i.d.) and `p_j` is constant over epochs rather than adapted at each step. `Alg2ConsDepletion.lean` and `Alg2Regret.lean` close this step using post-cycle independence (`DiscreteRegenerativeProcess.postCycle_indep`), the Lipschitz conditional revenue bound (`alg2Epoch_consDiff_postCycle_bound`), and coordinate-wise maximal deviations (`alg2CoordMaxDev`), establishing `O(√n log n)` regret for both `alg2Policy` (`thm_72_dynamicLearning_regret`) and the literal warmup-zero execution `alg2LiteralRegret` (`thm_72_dynamicLearning_regret_literal`) across all dimensions `m : ℕ` (`m = 0` directly, `m = 1` via `dual_convergence_regenerative_one`, `2 ≤ m` via `dual_convergence_regenerative`) and all `T ≥ 1`, `2 ≤ n` (`n = 0` is proved separately in `alg2_regret_zero`, and `2 ≤ n` is required on the literal `C √n log n` bound since `log 1 = 0`).
- **Dual convergence tail integration (`main.tex:1465-1486`, Propositions A.15–A.18 `main.tex:1839-1895`)**: `DualConvergence.lean` integrates the Proposition 3.11 concentration bound over `Ioc 0 (2 r̄ / d_under)²` directly via `TailIntegrals.integral_min_one_mul_exp_div_le` and `integral_min_one_exp_mul_log_pow_le`, avoiding the informal `(n - T)⁺` step at `L1466` and handling small horizons `max m 3 ≤ n` (including `dual_convergence_regenerative_one` for `m = 1, 3 ≤ n`). In `TailIntegrals.lean`, Propositions A.15–A.18 (`prop_B1_integral_le`–`prop_B4_integral_le`) are proved over `Ioc 0 M_lim` (matching `n` in the exponent rather than the decoupled `t` in L1841/L1859).
- **Algorithms 3–5 & Conjecture 6.1 full-orthant dual LP and warmup variants (`main.tex:874-876`, `main.tex:980-983`, `main.tex:1083`, `main.tex:1101-1104`, `main.tex:1151-1157`)**: The empirical dual LPs in Algorithms 3, 4, and 5 optimize over the full nonnegative orthant `p ≥ 0`. `OLPFormulation.lean` provides `olpDualOptSelectorOrthant` (a jointly Borel-measurable minimum-norm selector over `{p | ∀ i, 0 ≤ p i}` via Tikhonov regularization and strong LP duality), and `AdaptivePoliciesAndConjecture.lean` defines `alg3Price`, `alg4Price`, and `alg5Price` directly on this full-orthant solver without compact-box clamping. For Algorithm 5, the `DualBasedPolicy` packaging `alg5TrendAdaptivePolicy` sets `p_t = 0` on the warmup prefix `t < geomEpochStart δ 1` (accepting feasible orders with `r_t > 0`), whereas `alg5WarmupZeroAction` / `alg5WarmupZeroRev` implements `main.tex:1083` literally (`x_t = 0` during warmup); Conjecture 6.1 is provided for both (`nonstationaryTrendRegretConjecture` and `nonstationaryTrendRegretConjectureLiteral`).

## Module Map

All 21 leaf modules live directly under `namespace Papers.arxiv_2209_08657` (there is no umbrella `.lean` file):

| Module | Contents |
| --- | --- |
| `Hoeffding.lean` | Sub-Gaussian bounded-variable Hoeffding bounds (Prop. 2.3) & maximal `L¹`/`L²` inequality |
| `TailIntegrals.lean` | Layer-cake identities, Lemmas A.12–A.13 counterexamples & repairs, Props. A.15–A.18 |
| `OnionPartition.lean` | Logarithmic onion-partition geometry, `gammaBox`, Lemmas A.7, A.8, A.11, A.14 |
| `ContinuousRegenerative.lean` | Continuous-time regenerative processes, Prop. 2.1 LLN, Prop. 2.2 Smith CLT & verbatim disproof |
| `ContinuousRegenHoeffding.lean` | Repaired Thms. 1.1 / 2.4 & Cor. 2.5 plus verbatim counterexample theorems |
| `DiscreteRegenerative.lean` | Discrete-time regenerative processes, `regen_hoeffding_discrete*`, `postCycle_indep`, `ofIID` |
| `OLPMatrixChernoff.lean` | `outerProd`, `sampleSecondMoment`, repaired Lemma A.6 & verbatim counterexample |
| `OLPFormulation.lean` | Primal/dual OLP, LP strong duality, `olpDualOptSelector`, `olpDualOptSelectorOrthant`, Prop. 3.8 & `λ` disproof |
| `OLPLocalConvexity.lean` | Quadratic sandwich uniqueness (Lemma A.4), Prop. 3.9, `cellOsc`, Lemmas A.9–A.10 |
| `DualConcentration.lean` | `IsRegenerativeOLP`, repaired Props. 3.10, A.1, A.2, `activeBox` |
| `DualConcentrationUniform.lean` | Repaired Prop. 3.11, `Uniform[-1, 1]` joint witness, verbatim Props. 3.10 / A.2 / 3.11 disproofs |
| `DualConvergence.lean` | `dual_convergence_regenerative`, `dual_convergence_regenerative_one` (Thms. 1.2 / 3.7 / 3.12), `IsIIDOLP`, `dual_convergence_iid` (Thm. 3.3) |
| `RegretDefinitions.lean` | `offlineOptRev`, `DualBasedPolicy`, `depletionTime`, `regret`, measurability API |
| `StageLagrangian.lean` | `stageLagrangian` and repaired Proposition 4.3 expectation bounds |
| `RegretErrata.lean` | Joint `Uniform(0, 2)` witness & verbatim disproofs for Prop. 4.3 and Thm. 4.4 |
| `RegretFramework.lean` | Pathwise/expected regret decomposition, constant-policy & epoch-repaired Thm. 4.4 / Cor. 4.5 |
| `Alg1Regret.lean` | Algorithm 1 (`alg1KnownDistPolicy`) & unconditional `O(√n)` regret (Thms. 1.3 / 4.6) |
| `Alg2Policy.lean` | Epoch schedule (`alg2EpochStart`), `alg2Policy`, and literal warmup-zero `alg2LiteralAction` |
| `Alg2ConsDepletion.lean` | Post-cycle consumption/Lagrangian bounds, `alg2CoordMaxDev`, pathwise depletion & leftover |
| `Alg2Regret.lean` | `O(√n log n)` regret for both `alg2Policy` and `alg2LiteralRegret` (Thms. 1.4 / 4.7) |
| `AdaptivePoliciesAndConjecture.lean` | Algorithms 3, 4, and 5 (`alg3ConservativePolicy`, `alg4HistoryPolicy`, `alg5TrendAdaptivePolicy`), Conjecture 6.1 |

## Source-to-Lean Correspondence (All 52 Core Items)

| Paper Item | Source Location | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Theorem 1.1 (Regen. Hoeffding) | `main.tex:200-214` | `regen_hoeffding_continuous`, `not_paper_regen_hoeffding_verbatim` | `ContinuousRegenHoeffding.lean` |
| Theorem 1.2 (Regen. Dual Conv.) | `main.tex:219-229` | `dual_convergence_regenerative`, `dual_convergence_regenerative_one` | `DualConvergence.lean` |
| Theorem 1.3 (Alg. 1 Regret) | `main.tex:234-239` | `thm_Al1_knownDist_regret`, `thm_Al1_knownDist_regret_explicit` | `Alg1Regret.lean` |
| Theorem 1.4 (Alg. 2 Regret) | `main.tex:240-245` | `thm_72_dynamicLearning_regret`, `thm_72_dynamicLearning_regret_literal` | `Alg2Regret.lean` |
| Proposition 2.1 (Regen. LLN) | `main.tex:260-268` | `regen_lln_continuous` | `ContinuousRegenerative.lean` |
| Proposition 2.2 (Regen. CLT) | `main.tex:270-281` | `regen_clt_continuous`, `not_regen_clt_continuous_verbatim` | `ContinuousRegenerative.lean` |
| Proposition 2.3 (Hoeffding) | `main.tex:283-293` | `hoeffding_ge_le`, `hoeffding_le_neg_le`, `hoeffding_abs_ge_le`, `hoeffding_sum_*_le` | `Hoeffding.lean` |
| Theorem 2.4 (Regen. Hoeffding) | `main.tex:297-309` | `regen_hoeffding_continuous`, `not_paper_regen_hoeffding_verbatim` | `ContinuousRegenHoeffding.lean` |
| Corollary 2.5 (Interval Tail) | `main.tex:315-332` | `regen_hoeffding_continuous_Icc*`, `not_paper_regen_hoeffding_cor_verbatim` | `ContinuousRegenHoeffding.lean` |
| Assumption 3.1 | `main.tex:397-403` | `IsIIDOLP` | `DualConvergence.lean` |
| Assumption 3.2 | `main.tex:410-419` | `IsIIDOLP`, `exists_isIIDOLP_dimTwo` | `DualConvergence.lean` |
| Theorem 3.3 | `main.tex:422-430` | `dual_convergence_iid`, `IsIIDOLP.to_isRegenerativeOLP` | `DualConvergence.lean` |
| Assumption 3.4 (Assumption 1*) | `main.tex:450-456` | `IsRegenerativeOLP` | `DualConcentration.lean` |
| Assumption 3.5 (Assumption 2*) | `main.tex:458-467` | `IsRegenerativeOLP` | `DualConcentration.lean` |
| Assumption 3.6 (Assumption 3*) | `main.tex:469-473` | `IsRegenerativeOLP`, `exists_isRegenerativeOLP_uniform`, `exists_isRegenerativeOLP_dimTwo` | `DualConcentration.lean`, `DualConcentrationUniform.lean`, `DualConvergence.lean` |
| Theorem 3.7 (Regen. Dual Conv.) | `main.tex:475-485` | `dual_convergence_regenerative`, `dual_convergence_regenerative_one` | `DualConvergence.lean` |
| Proposition 3.8 | `main.tex:506-515` | `prop_Q1_cycle_decomp`, `prop_Q1_marginal_decomp`, `not_propQ1_with_lambda_factor` | `OLPFormulation.lean` |
| Proposition 3.9 | `main.tex:517-522` | `prop_Q2_quadratic_sandwich`, `prop_Q2_unique_opt`, `prop_Q2_sandwich_of_isRegen` | `OLPLocalConvexity.lean`, `DualConcentration.lean` |
| Proposition 3.10 | `main.tex:526-535` | `prop_Q3_subgrad_conc`, `prop_Q3_subgrad_conc_threshold`, `not_prop_Q3_verbatim` | `DualConcentration.lean`, `DualConcentrationUniform.lean` |
| Proposition 3.11 | `main.tex:537-552` | `prop_Q4_uniform_quadratic_lower`, `not_prop_Q4_verbatim` | `DualConcentrationUniform.lean` |
| Theorem 3.12 | `main.tex:564-573` | `dual_convergence_regenerative`, `dual_convergence_regenerative_one` | `DualConvergence.lean` |
| Definition 4.1 (Regret) | `main.tex:599-608` | `offlineOptRev`, `regret` | `RegretDefinitions.lean` |
| Definition 4.2 (Dual Policy) | `main.tex:611-627` | `DualBasedPolicy`, `dualPolicyAction`, `dualPolicyPrice`, `dualPolicyLeftover`, `depletionTime` | `RegretDefinitions.lean` |
| Proposition 4.3 | `main.tex:646-657` | `prop_R1_dual_upper*`, `prop_R1_max`, `prop_R1_quad_upper*`, `not_prop_R1_verbatim` | `StageLagrangian.lean`, `RegretErrata.lean` |
| Theorem 4.4 | `main.tex:660-666` | `thm_R2_const_policy`, `thm_R2_repaired_epoch*`, `not_thm_R2_general_policy` | `RegretFramework.lean`, `RegretErrata.lean` |
| Corollary 4.5 (Stopping Time) | `main.tex:669-674` | `cor_45_repaired_stopping` | `RegretFramework.lean` |
| Algorithm 1 | `main.tex:680-701` | `alg1KnownDistPolicy` | `Alg1Regret.lean` |
| Theorem 4.6 | `main.tex:703-708` | `thm_Al1_knownDist_regret*`, `alg1_*_expectation_le`, `regret_alg1_zero` | `Alg1Regret.lean` |
| Algorithm 2 | `main.tex:714-750` | `alg2Policy`, `alg2EpochPrice`, `alg2LiteralAction`, `alg2LiteralRegret` | `Alg2Policy.lean` |
| Theorem 4.7 | `main.tex:752-757` | `thm_72_dynamicLearning_regret*`, `alg2_regret_and_literal_of_dualConv` | `Alg2Regret.lean` |
| Algorithm 3 | `main.tex:855-891` | `alg3ShrinkageFactor`, `alg3Price`, `alg3ConservativePolicy`, `alg3WarmupZeroAction` | `AdaptivePoliciesAndConjecture.lean` |
| Algorithm 4 | `main.tex:951-987` | `alg4Leftover`, `alg4Price`, `alg4HistoryPolicy`, `alg4HistoryPolicy_rem_eq_leftover` | `AdaptivePoliciesAndConjecture.lean` |
| Algorithm 5 | `main.tex:1077-1119` | `olsSlopeIntercept`, `alg5CompletedSeq`, `alg5Price`, `alg5TrendAdaptivePolicy`, `alg5WarmupZeroAction`, `alg5WarmupZeroRev` | `AdaptivePoliciesAndConjecture.lean` |
| Conjecture 6.1 (Trend Regret) | `main.tex:1151-1157` | `NonstationaryTrendModel`, `nonstationaryTrendRegretConjecture`, `nonstationaryTrendRegretConjectureLiteral`, `nonstationaryTrendModel_nonempty` | `AdaptivePoliciesAndConjecture.lean` |
| Proposition A.1 (2nd Order) | `main.tex:1353-1359` | `prop_L1353_secondOrder_conc` | `DualConcentration.lean` |
| Proposition A.2 (Cell Osc.) | `main.tex:1388-1398` | `prop_410_cellOsc_conc`, `not_prop_410_verbatim` | `DualConcentration.lean`, `DualConcentrationUniform.lean` |
| Lemma A.3 (Dual Id.) | `main.tex:1713-1719` | `prop_Q1_cycle_decomp`, `prop_Q1_marginal_decomp` | `OLPFormulation.lean` |
| Lemma A.4 (Unique Min) | `main.tex:1721-1727` | `unique_minimizer_of_quadratic_sandwich`, `unique_minimizer_of_quadratic_sandwich_of_convexOn` | `OLPLocalConvexity.lean` |
| Lemma A.5 (Sample Id.) | `main.tex:1729-1734` | `olpH_sub_eq_inner_add_secondOrderKernel`, `olpDualObj_sub_eq` | `OLPFormulation.lean` |
| Lemma A.6 (Mat. Chern.) | `main.tex:1738-1744` | `lemma_A5_matrix_chernoff`, `not_lemmaA5_verbatim`, `isRegenerativeOLP_matrixChernoff` | `OLPMatrixChernoff.lean`, `DualConcentrationUniform.lean` |
| Lemma A.7 (Onion Ratio) | `main.tex:1747-1763` | `barOmega`, `onion_cube_dist_ratio`, `logGridBox` | `OnionPartition.lean` |
| Lemma A.8 (Cell Rad.) | `main.tex:1765-1774` | `norm_pStar_sub_le_of_mem_logGridBox`, `norm_sub_logGridCenter_le_of_mem` | `OnionPartition.lean` |
| Lemma A.9 (Cond. Low.) | `main.tex:1775-1780` | `lemma_A7_cond_secondOrder_lower` | `OLPLocalConvexity.lean` |
| Lemma A.10 (Osc. Bd.) | `main.tex:1782-1791` | `cellOsc_measure_upper`, `cellOsc_cycle_upper` | `OLPLocalConvexity.lean` |
| Lemma A.11 (Unif. Quad.) | `main.tex:1794-1804` | `lemma_A9_uniform_quadratic_lower_bound`, `lemma_A9_of_onionGridParams`, `norm_sub_le_kappa_mul_eps` | `OnionPartition.lean` |
| Lemma A.12 (Tail Int.) | `main.tex:1806-1812` | `integral_exp_log_sub_mul_min_one_eq`, `not_lemma_A10_natural_log_at_two`, `lemma_A10_log2` | `TailIntegrals.lean` |
| Lemma A.13 (Log Tail) | `main.tex:1813-1819` | `not_lemma_A11_natural_log_at_two_ten`, `lemma_A11_integral_le`, `lemma_A11_log2_integral_le` | `TailIntegrals.lean` |
| Lemma A.14 (Extr. Box) | `main.tex:1823-1828` | `gammaBox`, `gammaBox_eq_max_endpoints`, `gammaBox_logGridBox_eq_max_endpoints`, `cellOsc_eq_max_extr` | `OnionPartition.lean`, `OLPLocalConvexity.lean` |
| Proposition A.15 (Sub-Exp. `√u`) | `main.tex:1839-1844` | `prop_B1_integral_le` | `TailIntegrals.lean` |
| Proposition A.16 (Sub-Gauss. `u`) | `main.tex:1857-1862` | `prop_B3_integral_le` | `TailIntegrals.lean` |
| Proposition A.17 (Onion Sub-Exp.) | `main.tex:1865-1869` | `prop_B2_integral_le` | `TailIntegrals.lean` |
| Proposition A.18 (Onion Sub-Gau.) | `main.tex:1891-1895` | `prop_B4_integral_le` | `TailIntegrals.lean` |
