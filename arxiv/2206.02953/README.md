# Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Aniket Das, Bernhard Schölkopf, Michael Muehlebach
- **arXiv**: `arXiv:2206.02953v2` (https://arxiv.org/abs/2206.02953, NeurIPS 2022)
- **Namespace**: `Papers.arxiv_2206_02953`
- **Entrypoint**: `Papers/arxiv_2206_02953.lean`

## Scope & Foundations

This directory formalizes the mathematical definitions, algorithms, lemmas, theorems, and
structural remarks of `arXiv:2206.02953v2` (`neurips_2022.tex` and `supplement.tex`) in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or external megatheorems. Numerical benchmark plots in Section 5 and Appendix G and the
narrative literature review in Appendix F contain no formalizable mathematical claims.

Four missing positivity/ratio hypotheses and one factor-of-2 constant in the compiled source are
repaired in the theorem statements and accompanied by compiling counterexamples in
`Papers/arxiv_2206_02953/Counterexamples.lean`; see `## Formalization Notes` for full
details:

1. Explicit log-positivity thresholds `1 < ‖avgOperator ω z₀‖ * √n * K / μ` (RR/SO) and
   `1 < ‖avgOperator ω z₀‖ * K / μ` (AS/IG) in the logarithmically tuned GDA and PPM bounds.
2. Explicit smoothness-ratio bounds `μ₁ ≤ l` and `μ₂ ≤ l` in AGDA-RR and AGDA-AS (which need not
   follow automatically from two-sided PŁ when an inner variable is constant).
3. Explicit initial Lyapunov thresholds `1 ≤ V_λ(z₀)` and `1 < V_λ(z₀) * √n * K` /
   `1 < V_λ(z₀) * K` in the logarithmically tuned AGDA-RR and AGDA-AS bounds.
4. Sharp maximizer-set Lipschitz constant `l / μ₂` (in place of `l / (2 μ₂)`) in Lemma E.6
   (`app-lem:2pl-argmax-lip`), propagating `2 l² / μ₂²` (in place of `l² / (2 μ₂²)`) into Lemma E.7
   (`app-lem:2pl-lyapunov-dist`).

## Module Mapping

| Source section | Module | Main formalized results |
|:--- |:--- |:--- |
| Section 2, Section 3.1, Section 4 (`neurips_2022.tex`) | `Papers/arxiv_2206_02953/Defs.lean` | `IsStronglyMonotone`, `avgOperator`, `gradVarianceAt`, `HasBoundedGradVariance`, `gradOperator`, `IsComponentSmooth`, `avgObj`, `IsSCSC`, `IsTwoSidedPL`, `bestResponse`, `bestResponseMin`, `saddleSet`, `lyapunov` |
| Algorithms 1–4 (`neurips_2022.tex`), Appendix A (`supplement.tex`) | `Papers/arxiv_2206_02953/Algorithms.lean` | `batchGdaIter`, `gdaEpoch`, `gdaWorRun`, `gdaSoIter`, `ppmImplicitStep`, `existsUnique_ppm_update`, `batchPpmIter`, `ppmEpoch`, `ppmWorRun`, `ppmSoIter`, `agdaEpoch`, `agdaWorRun`, `revProd`, `sum_revProd_add_smul_eq`, `unifExpect`, `revPerm` |
| Appendix B (`supplement.tex`), Lemma 1 (`lem:sc-sc-monotone-vi`) | `Papers/arxiv_2206_02953/UsefulLemmas.lean` | `lipschitz_ae_differentiableAt`, `exists_simultaneous_linearization` (`app-lem:lip-operator-property`), `isStronglyMonotone_gradOperator_of_isSCSC`, `scsc_minimax_root_equivalence` (`app-lem:minmax-root-find-equivalence`), `unifExpect_wor_sample_mean_var` (`app-lem:sample-mean-wor`) |
| Appendix E.1 & E.4 (`supplement.tex`) | `Papers/arxiv_2206_02953/TwoSidedPL.lean` | `pl_quadraticGrowth` (`as:pl-quad-growth`), `hasLipschitzGrad_bestResponse`, `isPolyakLojasiewicz_bestResponse` (`app-lem:agda-phi-prop`), `isMinimaxPoint_iff_isSaddlePoint`, `isSaddlePoint_iff_isStationaryPoint` (`app-lem:2pl-eq-optimal`), `isClosed_saddleSet` (`app-lem:2pl-saddle-closed`), `argmaxSet_infDist_le` (`app-lem:2pl-argmax-lip`), `infDist_saddleSet_sq_le_lyapunov` (`app-lem:2pl-lyapunov-dist`), `unbounded2PLObj` |
| Appendix C (`supplement.tex`) | `Papers/arxiv_2206_02953/GDA.lean` | `batchGda_convergence`, `batchGda_lower_bound` (`app-thm:batch-gda-convergence`), `gda_epoch_linearization`, `gda_rr_alpha_convergence`, `gda_so_alpha_convergence`, `gda_rr_convergence`, `gda_so_convergence` (`app-thm:gda-wor-convergence`), `gda_as_convergence`, `gda_as_sup_convergence`, `gda_ig_convergence` (`app-thm:gda-as-convergence`) |
| Appendix D (`supplement.tex`) | `Papers/arxiv_2206_02953/PPM.lean` | `batchPpm_convergence` (`app-thm:batch-ppm-convergence`), `ppm_epoch_contraction_and_residual`, `ppm_rr_alpha_convergence`, `ppm_so_alpha_convergence`, `ppm_rr_convergence`, `ppm_so_convergence` (`app-thm:ppm-wor-convergence`), `ppm_as_convergence`, `ppm_as_sup_convergence`, `ppm_ig_convergence` (`app-thm:ppm-as-convergence`) |
| Appendix E.2–E.3 Steps 1–2 (`supplement.tex`) | `Papers/arxiv_2206_02953/AGDALinearization.lean` | `agdaXEpoch_eq_linearized`, `agdaYEpoch_eq_linearized`, `unifExpect_norm_agdaXResidual_le`, `unifExpect_norm_sq_agdaXResidual_le`, `unifExpect_norm_agdaYResidual_le`, `unifExpect_norm_sq_agdaYResidual_le`, `norm_agdaXResidual_as_le`, `norm_sq_agdaXResidual_as_le`, `norm_agdaYResidual_as_le`, `norm_sq_agdaYResidual_as_le` |
| Appendix E.2–E.4 Step 3 & remarks (`supplement.tex`) | `Papers/arxiv_2206_02953/AGDA.lean` | `agdaRRConst`, `agdaASConst`, `agda_rr_alpha_convergence`, `agda_rr_convergence` (`app-thm:agda-rr-convergence`), `agda_as_alpha_convergence`, `agda_as_convergence`, `agda_as_sup_convergence`, `agda_ig_convergence` (`app-thm:agda-as-convergence`), `agda_rr_bounded_iterates_alpha_convergence`, `agda_as_bounded_iterates_alpha_convergence`, `agda_rr_saddleDist_convergence`, `agda_as_saddleDist_convergence` |
| Sections 3.2, 3.3, 4.1 (`neurips_2022.tex`) | `Papers/arxiv_2206_02953/MainTheorems.lean` | `gda_ppm_wor_convergence` (`thm:gda-wor-convergence`), `gda_ppm_as_convergence` (`thm:gda-as-convergence`), `agda_rr_as_convergence` (`thm:agda-rr`), `scsc_gda_ppm_wor_convergence`, `scsc_gda_ppm_as_convergence`, `witness_gda_ppm_wor_nonvacuous`, `witness_gda_ppm_as_nonvacuous`, `witness_agda_rr_as_nonvacuous` |
| Repaired-statement counterexamples | `Papers/arxiv_2206_02953/Counterexamples.lean` | `ce1_gda_rr_counterexample`, `ce1_ppm_as_counterexample`, `ce2_agda_rr_counterexample`, `ce2_agda_as_counterexample`, `ce3_agda_rr_counterexample`, `ce3_agda_as_counterexample`, `ce3_exp_log_step_fails`, `ce4_argmax_lip_counterexample` |

## Formalization Notes

This document records four places where compiled statements in `arXiv:2206.02953v2`
(`neurips_2022.tex` and `supplement.tex`) omit a regime/ratio hypothesis or carry a factor-of-2
slip. Each item is accompanied by a compiling counterexample on genuine Euclidean carriers in
`Papers/arxiv_2206_02953/Counterexamples.lean` satisfying every standing assumption of the paper,
together with the amended theorem proved in `GDA.lean`, `PPM.lean`, `TwoSidedPL.lean`, `AGDA.lean`,
and `MainTheorems.lean`.

---

### 1. Missing Log-Positivity Threshold in Tuned GDA and PPM Convergence Rates

- **Source locations (`arXiv:2206.02953v2`)**:
  - Theorem 1 (, `neurips_2022.tex:307-313`),
  - Theorem 2 (, `neurips_2022.tex:341-347`),
  - Theorem C.2 (, `supplement.tex:185-197`),
  - Theorem C.3 (, `supplement.tex:478-489`),
  - Theorem D.2 (, `supplement.tex:653-664`),
  - Theorem D.3 (, `supplement.tex:878-889`).
- **Note**:
  The fixed-step-size inequalities (`0 < α ≤ μ / (5 n l²)`) hold unconditionally, but the tuned
  step sizes
  $$\alpha_{\mathrm{RR/SO}} = \min\!\left\{\frac{\mu}{5 n l^2},\; \frac{2 \log(\|\nu(z_0)\| n^{1/2} K / \mu)}{\mu n K}\right\}, \qquad
    \alpha_{\mathrm{AS}} = \min\!\left\{\frac{\mu}{5 n l^2},\; \frac{2 \log(\|\nu(z_0)\| K / \mu)}{\mu n K}\right\}$$
  and the resulting `log³(...)` upper bounds require the logarithm argument to exceed `1`. When
  `0 < ‖ν(z₀)‖ n^{1/2} K / μ ≤ 1` (or `0 < ‖ν(z₀)‖ K / μ ≤ 1` for AS), the logarithm is negative,
  making the tuned step size nonpositive and making the `log³` noise term negative enough that the
  entire right-hand side can become strictly negative, whereas the left-hand side is a squared
  norm.
- **Lean counterexamples (`Counterexamples.lean`)**:
  For `n = 2`, `E = ℝ`, `ω₀(z) = z + 10`, `ω₁(z) = z - 10` (`l = 1`, `μ = 1`, `z* = 0`,
  `σ_*² = 100`), `K = 1`, and `z₀ = 1 / 8`, the paper's right-hand side is strictly negative, so no
  step size `α : ℝ` satisfies the claimed bound:
  `ce1_gda_rr_counterexample`, `ce1_gda_so_counterexample`, `ce1_ppm_rr_counterexample`,
  `ce1_ppm_so_counterexample`, `ce1_gda_as_counterexample`, `ce1_ppm_as_counterexample`.
- **Amended statements**:
  Adding `1 < ‖avgOperator ω z₀‖ * Real.sqrt n * K / μ` (for RR/SO) and
  `1 < ‖avgOperator ω z₀‖ * K / μ` (for AS/IG) makes the tuned step size strictly positive and
  yields the exact stated rates (`gda_rr_convergence`, `gda_so_convergence`, `ppm_rr_convergence`,
  `ppm_so_convergence`, `gda_as_convergence`, `ppm_as_convergence`, `gda_ppm_wor_convergence`,
  `gda_ppm_as_convergence`).

---

### 2. Missing Smoothness-Ratio Hypotheses `μ₁ ≤ l` and `μ₂ ≤ l` in AGDA-RR and AGDA-AS

- **Source locations (`arXiv:2206.02953v2`)**:
  - Theorem 3 (, `neurips_2022.tex:474-483`),
  - Theorem E.1 (, `supplement.tex:1032-1042`, line 1328),
  - Theorem E.2 (, `supplement.tex:1404-1414`).
- **Note**:
  In Step 3 of Theorem E.1 (`supplement.tex:1328`), the proof invokes `l² ≥ μ₁ μ₂` (and
  `κ = max(l / μ₁, l / μ₂) ≥ 1`) as if it followed automatically from `l`-smoothness and
  Assumption 3 (, `IsTwoSidedPL μ₁ μ₂`). Unlike strong convexity, the
  Polyak–Łojasiewicz inequality `‖∇_y F(x, y)‖² ≥ 2 μ₂ (Φ(x) - F(x, y))` holds for arbitrarily
  large `μ₂ > 0` whenever `F(x, y)` is independent of `y` (`0 ≥ 2 μ₂ · 0`). When `μ₂ > l`,
  `η = 73 l² / (2 μ₂²)` becomes small and the step-size cap `α ≤ 1 / (5 η n l)` allows
  `n α l > 2`, causing single-epoch AGDA updates to diverge rather than contract.
- **Lean counterexamples (`Counterexamples.lean`)**:
  On `WithLp 2 (ℝ × ℝ)` with `n = 1`, `f₀(x, y) = x² / 2` (`l = 1`), `μ₁ = 1`, `μ₂ = 100`,
  `σ = 1 / 1000`, `K = 1`, `z₀ = (1, 0)`, `η = 73 / 20000`, and `α = 1 / (5 η n l) = 4000 / 73`,
  the single-epoch contraction displays of Theorem E.1 and Theorem E.2 fail
  (`ce2_agda_rr_counterexample`, `ce2_agda_as_counterexample`).
- **Amended statements**:
  Adding `μ₁ ≤ l` and `μ₂ ≤ l` ensures `κ ≥ 1`, `l² ≥ μ₁ μ₂`, and `n α l ≤ 2 / 365 ≤ 1 / 5`,
  recovering all contraction and rate bounds (`agda_rr_alpha_convergence`,
  `agda_rr_convergence`, `agda_as_alpha_convergence`, `agda_as_convergence`,
  `agda_rr_as_convergence`).

---

### 3. Missing Initial Lyapunov Thresholds in Tuned AGDA-RR and AGDA-AS Rates

- **Source locations (`arXiv:2206.02953v2`)**:
  - Theorem 3 (, `neurips_2022.tex:474-483`),
  - Theorem E.1 (, `supplement.tex:1036-1041`, line 1374),
  - Theorem E.2 (, `supplement.tex:1408-1413`, line 1554).
- **Note**:
  Two conditions on `V₀ = V_λ(z₀)` (`λ = 1 / 10`) are used implicitly in the tuned step-size
  analysis:
  1. `1 < V₀ n^{1/2} K` (for AGDA-RR) and `1 < V₀ K` (for AGDA-AS), so that the logarithmic step
     size `4 log(V₀ n^{1/2} K) / (μ₁ n K)` (resp. `4 log(V₀ K) / (μ₁ n K)`) is strictly positive;
  2. `1 ≤ V₀` in Case 2 (`supplement.tex:1374` and `1554`), where substituting
     `n α μ₁ K / 2 = 2 log(V_0 n^{1/2} K)` into `exp(-n α μ₁ K / 2) V₀` yields
     $$\exp\!\bigl(-2 \log(V_0 n^{1/2} K)\bigr) V_0 = \frac{1}{V_0 n K^2} \le \frac{1}{n K^2},$$
     which holds if and only if `1 ≤ V₀` (`ce3_exp_log_step_fails`).
- **Lean counterexamples (`Counterexamples.lean`)**:
  For `n = 2`, `f₀(x, y) = (x² - y²) / 2 + σ x`, `f₁(x, y) = (x² - y²) / 2 - σ x` (`l = 1`,
  `μ₁ = μ₂ = 1`, `κ = 1`), `K = 50`, and `V₀ = 1 / (50 √2)` (resp. `V₀ = 1 / 50`),
  no step size `α : ℝ` and no constant `c : ℝ` (resp. `cHat : ℝ`) satisfy the claimed AGDA-RR or
  AGDA-AS final inequality (`ce3_agda_rr_zero_stepsize_counterexample` at `σ = 1`, and
  `ce3_agda_rr_counterexample`, `ce3_agda_as_counterexample` at `σ = 10⁹`).
- **Amended statements**:
  Adding `1 ≤ V₀` together with `1 < V₀ * Real.sqrt n * K` (for AGDA-RR) and `1 < V₀ * K` (for
  AGDA-AS) yields the stated rates with explicit universal constants `agdaRRConst = 330000` and
  `agdaASConst = 4700000` (`agda_rr_convergence`, `agda_as_convergence`, `agda_rr_as_convergence`).

---

### 4. Factor-of-2 Constant in Inner-Maximizer Set Lipschitz Continuity (`app-lem:2pl-argmax-lip`)

- **Source locations (`arXiv:2206.02953v2`)**:
  - Lemma E.6 (, `supplement.tex:1587-1596`),
  - Lemma E.7 (, `supplement.tex:1598-1635`) and inline display
    (`supplement.tex:1399`, which additionally omits the square on `μ₂` in `l² / (2 μ₂) + 1`).
- **Note**:
  Lemma E.6 claims that for an `l`-smooth two-sided PŁ function `F`, every `x₁, x₂` and
  `y₁ ∈ Y*(x₁)` admit `y₂ ∈ Y*(x₂)` with `‖y₁ - y₂‖ ≤ (l / (2 μ₂)) ‖x₁ - x₂‖`, citing Lemma A.3
  of Nouiehed et al. (NeurIPS 2019). Combining quadratic growth
  `Φ(x₂) - F(x₂, y₁) ≥ (μ₂ / 2) dist(y₁, Y*(x₂))²` with the PŁ inequality
  `‖∇_y F(x₂, y₁)‖² ≥ 2 μ₂ (Φ(x₂) - F(x₂, y₁))` and `∇_y F(x₁, y₁) = 0` yields
  $$\mu_2^2 \,\mathrm{dist}(y_1, \mathcal{Y}^*(x_2))^2 \le \|\nabla_y F(x_2, y_1) - \nabla_y F(x_1, y_1)\|^2 \le l^2 \|x_1 - x_2\|^2,$$
  giving the sharp constant `l / μ₂` rather than `l / (2 μ₂)`. Squaring `l / μ₂` in Lemma E.7
  (`supplement.tex:1625-1634`) changes `(l² / (2 μ₂²) + 1)` to `(2 l² / μ₂² + 1)`.
- **Lean counterexample (`Counterexamples.lean`)**:
  For `F(x, y) = x² / 2 + 10 x y - y² / 2` on `WithLp 2 (ℝ × ℝ)` (`l = √101`, `μ₁ = μ₂ = 1`),
  `Y*(x) = {10 x}` (`ce4_argmaxSet`), so at `x₁ = 0`, `x₂ = 1` we have `0 ∈ Y*(0)` and unique
  `y₂ = 10 ∈ Y*(1)` with `‖0 - 10‖ = 10 > √101 / 2` (`ce4_argmax_lip_counterexample`).
- **Amended statements**:
  `argmaxSet_infDist_le` and `exists_mem_argmaxSet_dist_le` prove the sharp `l / μ₂` bound, and
  `infDist_saddleSet_sq_le_lyapunov`, `agda_rr_saddleDist_convergence`, and
  `agda_as_saddleDist_convergence` prove the resulting `(2 / μ₁) * (2 * l² / μ₂² + 1)` saddle-set
  distance bound.

## Source & Attribution

- **Title**: *Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax Optimization*
- **Author(s)**: Aniket Das, Bernhard Schölkopf, Michael Muehlebach
- **Copyright**: Copyright © 2022 Aniket Das, Bernhard Schölkopf, Michael Muehlebach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02953 (`arXiv:2206.02953v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
