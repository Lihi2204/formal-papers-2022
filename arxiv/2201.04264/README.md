# Optimization Condition and Algorithm of Optimization with Convertible Nonconvex Function (`arXiv:2201.04264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Min Jiang, Rui Shen, Zhiqing Meng, and Chuangyin Dang, *Optimization Condition and Algorithm of Optimization with Convertible Nonconvex Function*, `arXiv:2201.04264v1` (`CNP2_arXiv.tex`).

## Formalization Notes

All items below refer to compiled text in `CNP2_arXiv.tex` (`arXiv:2201.04264v1`). Each discrepancy is witnessed by a compiling counterexample and accompanied by a amended theorem under standard Lean axioms.

1. **Example 2 (`CNP2_arXiv.tex`, lines 239–245)**: The displayed equality constraints `y₁² - y₃ = 0` and `y₂² - y₄ = 0` represent `(|⟪b₁, x⟫| - |⟪b₂, x⟫|)²` rather than `f(x) = (√|⟪b₁, x⟫| - √|⟪b₂, x⟫|)²` (`ex2PaperForm_isExact_abs` and `ex2PaperForm_not_represents_ex2PaperFun` in `Examples.lean`). Replacing those constraints with `y₁⁴ - y₃ = 0` and `y₂⁴ - y₄ = 0` yields a twice continuously differentiable exact convertible form for `f` (`ex2RepairedForm_isExact` and `ex2RepairedForm_isTwiceDifferentiable` in `Examples.lean`).

2. **Proposition 1 (`CNP2_arXiv.tex`, lines 262–280)**: Closure under operations `(i)` (`α f₁` with `α < 0`), `(ii)` (`α₁ f₁ + α₂ f₂` with negative coefficients), `(iii)` (`f₁ f₂`), `(vi)` (`f₁ / f₂`), and `(vii)` (`-log f₁`) holds for *exact* convertible nonconvex functions (Corollary 1, formalized in `Operations.lean` with the domain hypotheses `∀ x, f₂ x ≠ 0` and `∀ x, 0 < f₁ x`), but fails in general for non-exact convertible nonconvex functions. On `ℝ`, the Dirichlet indicator `dirichletFun` is convertible nonconvex while `-dirichletFun` is not (since sublevel sets of convertible nonconvex functions on `ℝ` are `Fσ`, whereas the irrationals are not `Fσ`), yielding counterexamples `prop1_i_counterexample`, `prop1_ii_counterexample`, `prop1_iii_counterexample`, `prop1_vi_counterexample`, and `prop1_vii_counterexample` in `Operations.lean`. Positive closure holds unconditionally for `(i)` and `(ii)` with nonnegative coefficients, `(iv)` monotone increasing convex composition, `(v)` pointwise `max`, and `(viii)` `exp(a f₁)` (`a ≥ 0`).

3. **Corollary 3 (`CNP2_arXiv.tex`, lines 749–754)**: Assuming only convexity of `L(·; u*, v*)` and complementary slackness (20) (`u*_i g_i(x*, y*) = 0`), without gradient stationarity (19) (`∇ L(x*, y*; u*, v*) = 0`), does not imply `L(x*, y*; u*, v*) = θ(u*, v*)` or `g(x*, y*) = θ(u*, v*)`. On the nonconvex exact differentiable form `doubleWellForm` (`f(x) = (‖x‖² - 1)²`), `(z*, u*, v*) = (0, 0, 0)` satisfies all stated hypotheses while `g(0) = 1 ≠ 0 = θ(0, 0)` (`corollary4_counterexample` in `DualityExamples.lean`). Adding differentiability and `∇ L(z*; u*, v*) = 0` restores both conclusions (`corollary4_i` and `corollary4_ii` in `Duality.lean`).

4. **Proposition 5(i), (iii) (`CNP2_arXiv.tex`, lines 757–759, 763–765)**: Minimizing `L(·; u*, v*)` (respectively `L_+(·; u*, v*)`) at `(x*, y*)` gives only the right-hand saddle-point inequality `L(z*; u*, v*) ≤ L(z; u*, v*)`, whereas the left-hand inequality `L(z*; u, v) ≤ L(z*; u*, v*)` for all dual multipliers requires primal feasibility `(x*, y*) ∈ X(f)` and complementary slackness `u*_i g_i(x*, y*) = 0` (witnessed on `doubleWellForm` at `z* = (2 e₀, 1)`, `u* = 0`, `v* = 0` in `proposition5_i_iii_counterexample` in `DualityExamples.lean`). Including primal feasibility and complementary slackness yields full equivalence (`isSaddlePoint_iff_lagrangian_eq_dualFun` and `isSaddlePointPlus_iff_lagrangianPlus_eq_dualFunPlus` in `Duality.lean`).

5. **Theorem 9(ii) (`CNP2_arXiv.tex`, lines 928–936, 973–978)**: Three statement discrepancies appear in Theorem 9(ii):
   - Dividing by `γ_k = 1 + ∑ ū^k_i + ∑ |v^{k+1}_j|` yields normalized Fritz John multipliers `(η, α, β)` with `η ≥ 0` and `η + ∑ α_i + ∑ |β_j| = 1`, rather than `η > 0` unconditionally when multipliers diverge.
   - Line 932 prints (29) as `α_i ∇ g_i(x*, y*) = 0` instead of complementary slackness `α_i g_i(x*, y*) = 0` (which follows from Lemma 3). On `thm9CounterexampleForm` (`g(x, y) = x₀² - y₀ + y₀²`, `g₁(x, y) = y₀`), the stationary `IsALPFSequence` `z^k = (0, 0)` with `u^k = 1` satisfies the Step 2/Step 4 recurrence and all hypotheses of `alpf_convergent_fritzJohn_and_optimality` yet has `α₀ ∇ g₁(0, 0) = (0, 1/2) ≠ 0` (`theorem9_ii_counterexample` in `Algorithm.lean`). Note that in an actual run of the ALPF algorithm with Step 3 enabled, `z^1 = (0, 0), u^1 = 1` would trigger Step 3 termination at `k = 1` (since `u_0^1 g_1(0, 0) = 0` and `L(·; 1)` is convex).
   - Global optimality of `x*` for `(UOP)` requires `η > 0` in addition to `β_j ≥ 0` (and complementary slackness `α_i g_i(x*, y*) = 0`), as formalized in `alpf_convergent_fritzJohn_and_optimality` in `Algorithm.lean`. Note that `alpf_convergent_fritzJohn_and_optimality` assumes full-sequence convergence (`Tendsto z atTop (𝓝 zStar)`) rather than an arbitrary cluster point (since Lemma 3's vanishing of inactive multipliers uses full-sequence convergence, whereas `alpf_subseq_fritzJohn` handles arbitrary cluster points without complementary slackness).

6. **Example 7 (`CNP2_arXiv.tex`, lines 1028–1029)**: In the displayed convertible form for `(EX7)` on `[-3, 3]²`, line 1028 prints `-x₄ - 3 ≤ 0` for the fourth box inequality instead of `x₂ - 3 ≤ 0` (`x ∈ ℝ²`), and line 1029 prints the second equality constraint as `x₂⁶ - y₂ = 0` instead of `x₁⁶ - y₂ = 0`. Even with the box constraint corrected to `x₂ - 3 ≤ 0`, `x = (1, 0) ∈ [-3, 3]²` and `y = (1, 0, 1)` give lifted objective `19 / 20 ≠ 67 / 60 = f(1, 0)` (`ex7PaperForm_not_exact_on_box` in `NumericalExamples.lean`). Replacing `x₂⁶ - y₂ = 0` with `x₁⁶ - y₂ = 0` restores exact agreement on the box feasible set (`ex7BoxForm_g_eq_ex7Fun`) and global exactness without box constraints (`ex7UnconstrainedForm_isExact`).

## Source & Attribution

- **Title**: *Optimization Condition and Algorithm of Optimization with Convertible Nonconvex Function*
- **Author(s)**: Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang
- **Copyright**: Copyright © 2022 Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04264 (`arXiv:2201.04264v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, lemmas, theorems, corollaries, and examples in `CNP2_arXiv.tex` (`arXiv:2201.04264v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2201_04264` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical MATLAB iteration tables (Tables 1–3) are outside the mathematical theorem scope, while the underlying optimization objectives, convertible nonconvex representations, regularity properties, and optimality characterizations for Examples 7–9 are proved in `NumericalExamples.lean`.

Six statement discrepancies in `arXiv:2201.04264v1` are documented in `## Formalization Notes`, each accompanied by a compiling counterexample and a amended theorem.

## Module Map

- [`Papers/arxiv_2201_04264.lean`](Papers/arxiv_2201_04264/): Root umbrella exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2201_04264/Defs.lean): Definition 1 ((1)–(3)), `ConvertibleForm`, continuity/differentiability/exactness classes, `(UOP)`–`(CNP)` equivalence, convex feasible-set criteria, finite-dimensional `EuclideanSpace` transfer, and nonconvex witnesses.
- [`Examples.lean`](Papers/arxiv_2201_04264/Examples.lean): Section 2 Remark (`ℓ₀` discontinuity) and Examples 1–4, including the Example 2 quartic repair.
- [`Operations.lean`](Papers/arxiv_2201_04264/Operations.lean): Proposition 1 positive closure laws, Dirichlet/Baire-category counterexamples for non-exact functions, and Corollary 1 exact closure across all eight operations.
- [`Optimality.lean`](Papers/arxiv_2201_04264/Optimality.lean): Section 3 linearized problems `(CNP)(x, y)` and `(CNP0)(x, y)`, direction cones `T` and `T₀`, descent cone `K_g`, Theorems 1–6, Corollary 2, Lemmas 1–2, non-sufficiency counterexample, and Example 5.
- [`Duality.lean`](Papers/arxiv_2201_04264/Duality.lean): Section 4 Lagrangians `L` and `L_+`, extended-real dual functions `θ` and `θ_+`, saddle points, augmented Lagrangians `A` and `A_+`, Propositions 2–5, concavity of `θ` and `θ_+`, Theorem 7, amended Corollary 3, and Theorem 8.
- [`DualityExamples.lean`](Papers/arxiv_2201_04264/DualityExamples.lean): Nonconvex counterexamples for Corollary 3 and Proposition 5(i), (iii), and closed-form dual and augmented Lagrangian calculations for Example 6.
- [`Algorithm.lean`](Papers/arxiv_2201_04264/Algorithm.lean): Section 4 Augmented Lagrange Penalty Function (ALPF) algorithm, Lemma 3, amended Theorem 9(i)–(ii) (with counterexample to (29)), constrained `(UOP)` equivalence on `S`, and block coordinate decomposition `(CNP)_j`.
- [`NumericalExamples.lean`](Papers/arxiv_2201_04264/NumericalExamples.lean): Section 4 numerical benchmark problems (Examples 7–9).
- `## Formalization Notes`: Verified source discrepancies, compiling counterexamples, and amended statements.
