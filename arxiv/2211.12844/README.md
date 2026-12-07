# A Class of Fractions adding how Pupils wish (`arXiv:2211.12844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Himmel, *A Class of Fractions adding how Pupils wish* (`arXiv:2211.12844v1`).

## Formalization Notes

The following discrepancies between the compiled LaTeX source (`Fractions.tex`, `arXiv:2211.12844v1`) and exact algebraic identities were identified during formalization. Each entry includes a compiling counterexample on real or complex numbers with nonzero denominators and cites the corresponding repaired Lean theorem.

### 1. Section 1 (`Fractions.tex`, lines 134–145): Commutativity of `⊞` and `⊕`

- **Source statement**: States that `(a / b) ⊞ (α / β) = (α / β) ⊞ (a / b)` iff `a (b - 1) - b = α (β - 1) - β` (deducing that for `b = β = 1`, `⊞` commutes iff `a = α`), and that `(a / b) ⊕ (α / β) = (α / β) ⊕ (a / b)` iff `α + β (α - 1) = a + b (a - 1)` (deducing that for `a = α = 1`, `⊕` commutes iff `b = β`).
- **Note**: By definition, `(a / b) ⊞ (α / β) = ((a + β)(α + b)) / (b + β)` is symmetric in `(a, b)` and `(α, β)`, so `⊞` commutes unconditionally whenever `b + β ≠ 0`. Meanwhile, `(a / b) ⊕ (α / β) = (a + β α + b) / (b + β)` commutes iff `a (b - 1) - b = α (β - 1) - β` (the sign on `a` and `α` in line 137 is reversed), and when `a = α = 1` this holds for all `b, β`.
- **Counterexample**: `(a, b, α, β) = (0, 1, 1, 1) ∈ ℝ⁴` satisfies `(0 / 1) ⊞ (1 / 1) = 1 = (1 / 1) ⊞ (0 / 1)` with `b = β = 1` and `a = 0 ≠ 1 = α` (as `0(1 - 1) - 1 = -1 = 1(1 - 1) - 1`), and also satisfies `(0 / 1) ⊕ (1 / 1) = 1 = (1 / 1) ⊕ (0 / 1)` even though `1 + 1(1 - 1) = 1 ≠ -1 = 0 + 1(0 - 1)`; similarly `(1, 1, 1, 2) ∈ ℝ⁴` satisfies `(1 / 1) ⊕ (1 / 2) = 4 / 3 = (1 / 2) ⊕ (1 / 1)` with `b = 1 ≠ 2 = β`.
- **Lean declarations**: `erratum_sec1_commutativity_counterexample` (`HomogeneityAndWellDefinedness.lean`), `dualAddSecond_comm`, and `dualAddFirst_comm_iff` (`Operations.lean`).

### 2. Section 1 (`Fractions.tex`, lines 147–152): Harmonic Mean Identity for `⊞`

- **Source statement**: Equates `(0 / b) ⊞ (0 / β) = 1 / (1 / b + 1 / β)` with `H(b, β) = 2 b β / (b + β)`.
- **Note**: Evaluating `(0 / b) ⊞ (0 / β)` gives `(b β) / (b + β) = 1 / (1 / b + 1 / β) = (1 / 2) H(b, β)`, missing a factor of `1 / 2` before `H(b, β)`.
- **Counterexample**: At `(b, β) = (1, 1) ∈ ℝ²`, `(0 / 1) ⊞ (0 / 1) = 1 / 2 ≠ 1 = H(1, 1)`.
- **Lean declarations**: `erratum_sec1_harmonic_mean_counterexample` (`HomogeneityAndWellDefinedness.lean`) and `dualAddSecond_zero_num_eq_half_harmonicMean` (`Operations.lean`).

### 3. Section 2.2, Proposition 5 (`Fractions.tex`, lines 386–392): Coincidence `x y = x ⊞ y`

- **Source statement**: States that `(a / b) · (α / β) = (a / b) ⊞ (α / β)` iff `b^2 (a + β) + β^2 (b + α) + α β b + a b β = 0`.
- **Note**: Clearing denominators in `(a α) / (b β) = ((a + β)(α + b)) / (b + β)` gives `a α (b + β) = (a + β)(α + b) b β`, which rearranges to `b^2 β (a + β) + b β^2 α + a α (b β - b - β) = 0`.
- **Counterexample**: `(a, b, α, β) = (1, 1, -2, 1) ∈ ℝ⁴` (with `b β = 1 ≠ 0` and `b + β = 2 ≠ 0`) makes `b^2 (a + β) + β^2 (b + α) + α β b + a b β = 2 - 1 - 2 + 1 = 0`, whereas `(1 / 1) · (-2 / 1) = -2 ≠ -1 = (1 / 1) ⊞ (-2 / 1)`.
- **Lean declarations**: `erratum_sec2_prop5_counterexample` (`HomogeneityAndWellDefinedness.lean`) and `fracMul_eq_dualAddSecond_iff` (`Coincidence.lean`).

### 4. Section 2.2, Proposition 6 (`Fractions.tex`, lines 396–405): Coincidence `x y = x ⊕ y`

- **Source statement**: Prints `(a α) / (b β) = (a + β b + α) / (b + β)` and states that `x y = x ⊕ y` iff `a b (α - β) + α β (a - b) + = (β b)^2`.
- **Note**: By definition of `⊕` (line 121), `(a / b) ⊕ (α / β) = (a + β α + b) / (b + β)`. Clearing denominators in `(a α) / (b β) = (a + β α + b) / (b + β)` yields `a b (α - β) + α β (a - b β) = b^2 β` (matching the `λ = 1` case of Section 4, Theorem 2, item 6 on line 452).
- **Counterexample**: `(a, b, α, β) = (2, 1, 3, 2) ∈ ℝ⁴` (with `b β = 2 ≠ 0` and `b + β = 3 ≠ 0`) satisfies `(2 / 1) · (3 / 2) = 3 = (2 / 1) ⊕ (3 / 2)`, whereas `a b (α - β) + α β (a - b) = 2 + 6 = 8 ≠ 4 = (β b)^2`.
- **Lean declarations**: `erratum_sec2_prop6_counterexample` (`HomogeneityAndWellDefinedness.lean`) and `fracMul_eq_dualAddFirst_iff` (`Coincidence.lean`).

### 5. Section 4, Theorem 2, Item 3 (`Fractions.tex`, line 445): `x + y = λ (x ⊞ y)`

- **Source statement**: States that `x + y = λ x ⊞ y` iff `a b β (1 - λ) + a β^2 + α β b (1 - β) + b^2 (α - λ β)` (with `= 0` omitted).
- **Note**: Cross-multiplying `(a β + α b) / (b β) = λ ((a + β)(α + b)) / (b + β)` yields `a b β + a β^2 + α b^2 + α b β = λ b β (a + β)(α + b)`. Compared with the exact expansion `a b β + a β^2 + α b^2 + α b β - λ a α b β - λ a b^2 β - λ α b β^2 - λ b^2 β^2 = 0`, the source polynomial drops the `-λ a α b β` term, omits factors of `b` and `β` in `-λ a b^2 β` and `-λ b^2 β^2`, and prints `1 - β` instead of `1 - λ β`.
- **Counterexample**: `(a, b, α, β, λ) = (0, 1, 2, 1, 2) ∈ ℂ⁵` (`λ ∈ ℂ \ {0, 1}`, `b β = 1 ≠ 0`, `b + β = 2 ≠ 0`) makes the source polynomial vanish (`0`), whereas `(0 / 1) + (2 / 1) = 2 ≠ 3 = 2 · ((0 / 1) ⊞ (2 / 1))`.
- **Lean declarations**: `erratum_sec4_thm1_item3_counterexample` (`HomogeneityAndWellDefinedness.lean`) and `fracAdd_eq_smul_dualAddSecond_iff` (`LinearDependence.lean`).

### 6. Section 5 (`Fractions.tex`, lines 493–498): Scaling Formula for `⊞`

- **Source statement**: Writes `(s a / b) ⊞ (t α / β) = s ((a + (1 / s) β)((t / s) α + (1 / s) b)) / (b + β)` and, for `s = t`, `t ((a + (1 / t) β)(α + (1 / t) b)) / (b + β)`.
- **Note**: Factoring `1 / s` (resp. `1 / t`) out of both numerator factors `(s a + β)` and `(t α + b)` produces a prefactor `s^2` (resp. `t^2`) rather than `s` (resp. `t`).
- **Counterexample**: At `(a, b, α, β, s, t) = (0, 1, 0, 1, 2, 2) ∈ ℝ⁶`, `(0 / 1) ⊞ (0 / 1) = 1 / 2 ≠ 1 / 4 = 2 · ((0 + 1 / 2)(0 + 1 / 2)) / (1 + 1)`.
- **Lean declarations**: `erratum_sec5_dualAddSecond_scale_counterexample`, `dualAddSecond_scale`, and `dualAddSecond_diag_scale` (`HomogeneityAndWellDefinedness.lean`).

### 7. Section 6.3, Remark (`Fractions.tex`, lines 563–572 and 584–619): Scaling Invariance of `⊕`

- **Source statement**: States that `(s a / (s b)) ⊕ (t α / (t β)) = (a / b) ⊕ (α / β)` iff `s (α b (1 + β) - a (b + β) + b^2) + t (b (β - α) + α β^2) = t^2 α β (1 + β)` for all `s, t ∈ ℝ` with `s t ≠ 0`, and deduces the family `β = -1`, `b = α / (α + 1)`, `a = -α^2 / (α + 1)`.
- **Note**: Cross-multiplying `(s a + t^2 β α + s b) / (s b + t β) = (a + β α + b) / (b + β)` gives `s β (α b - a - b) + t (β (a + b) + α β^2) = t^2 α β (b + β)`. Requiring this identity for all `s, t ≠ 0` with `s b + t β ≠ 0` holds iff `α = 0` and `a = -b` (i.e. `x = -1` and `y = 0`).
- **Counterexample**: `(a, b, α, β, s, t) = (0, 2, 0, 1, 1, 1) ∈ ℝ⁶` satisfies `(1·0 / (1·2)) ⊕ (1·0 / (1·1)) = (0 / 2) ⊕ (0 / 1)` trivially (`s = t = 1`), whereas the source equation evaluates to `4 + 2 = 6 ≠ 0`.
- **Lean declarations**: `erratum_sec6_3_dualAddFirst_wd_counterexample`, `dualAddFirst_scale_invariant_iff`, and `dualAddFirst_wellDefined_forall_iff` (`HomogeneityAndWellDefinedness.lean`).

### 8. Section 6.4, Remark (`Fractions.tex`, lines 637–646): Scaling Invariance of `⊞`

- **Source statement**: States that `(s a / (s b)) ⊞ (t α / (t β)) = (a / b) ⊞ (α / β)` iff `s (a α b + a b β ++ a b^2 + β b^2) + t (a α β + a b β + α b^2 + b β^2) = s t ((a α)(b + β) + b^2 β + b β^2) + s^2 a b (b + β) + t^2 α β (b + β)`.
- **Note**: Expanding `(a + β)(α + b)(s b + t β) = (s a + t β)(t α + s b)(b + β)` gives `α b β` (rather than `a b β`) in the coefficient of `s` and `α β^2` (rather than `α b^2`) in the coefficient of `t`.
- **Counterexample**: `(a, b, α, β, s, t) = (0, 2, 1, 1, 1, 1) ∈ ℝ⁶` satisfies `(1·0 / (1·2)) ⊞ (1·1 / (1·1)) = (0 / 2) ⊞ (1 / 1)` trivially (`s = t = 1`), whereas the source equation evaluates to `10 = 12`.
- **Lean declarations**: `erratum_sec6_4_dualAddSecond_wd_counterexample` and `dualAddSecond_scale_invariant_iff` (`HomogeneityAndWellDefinedness.lean`).

## Source & Attribution

- **Title**: *A Class of Fractions adding how Pupils wish*
- **Author(s)**: Martin Himmel
- **Copyright**: Copyright © 2022 Martin Himmel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12844 (`arXiv:2211.12844v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, remarks, homogeneity laws, and representation-scaling well-definedness characterizations in `Fractions.tex` (`arXiv:2211.12844v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- General algebraic identities and equivalences are established over an arbitrary field `K` (`[Field K]`), with explicit specializations to `ℝ` and `ℂ` matching the domains stated in the preprint.
- Non-vanishing denominator conditions (`b ≠ 0`, `β ≠ 0`, `b + β ≠ 0`, and `s * b + t * β ≠ 0`)—together with `a ≠ 0` where division by `a` appears in Section 4, item 5—are stated explicitly so that all fraction expressions are well-defined without relying on totalized division by zero.
- Eight algebraic and formula discrepancies in the compiled preprint (`arXiv:2211.12844v1`) are documented in `## Formalization Notes`, accompanied by compiling counterexamples over `ℝ` and `ℂ` and sharp repaired equivalences.

## Module Overview

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction & Definitions) | `Papers.arxiv_2211_12844.Operations` | `fracAdd`, `fracMul`, `pupilAdd`, `dualAddFirst`, `dualAddSecond`, `pupilAdd_self`, `dualAddSecond_comm`, `dualAddFirst_comm_iff`, `dualAddSecond_zero_num_eq_half_harmonicMean` |
| Section 2.1 (Addition Coincidences) | `Papers.arxiv_2211_12844.Coincidence` | `pupilAdd_eq_fracAdd_iff`, `pupilAdd_eq_fracAdd_complex_line`, `fracAdd_eq_fracMul_iff`, `add_eq_mul_iff`, `tsum_inv_pow_eq_div_sub_one`, `fracAdd_eq_dualAddSecond_iff` |
| Section 2.2 (Multiplication Coincidences) | `Papers.arxiv_2211_12844.Coincidence` | `fracMul_eq_pupilAdd_iff`, `fracMul_eq_pupilAdd_eq_one_of_eq_den`, `fracMul_eq_pupilAdd_param`, `fracMul_eq_dualAddSecond_iff` (repaired), `fracMul_eq_dualAddFirst_iff` (repaired) |
| Section 3 (`λ = 0`) | `Papers.arxiv_2211_12844.LinearDependence` | `fracAdd_eq_zero_iff`, `fracMul_eq_zero_iff`, `dualAddFirst_eq_zero_iff`, `dualAddFirst_eq_zero_line_iff`, `dualAddSecond_eq_zero_iff` |
| Section 4 (`λ ∉ {0, 1}`, Theorem 2) | `Papers.arxiv_2211_12844.LinearDependence` | `fracAdd_eq_smul_pupilAdd_iff`, `fracAdd_eq_smul_fracMul_iff`, `fracAdd_eq_smul_dualAddSecond_iff` (repaired), `fracMul_eq_smul_pupilAdd_iff`, `fracMul_eq_smul_dualAddSecond_iff`, `fracMul_eq_smul_dualAddFirst_iff`, `linDependence_complex` |
| Section 5 (Homogeneity) | `Papers.arxiv_2211_12844.HomogeneityAndWellDefinedness` | `fracAdd_scale`, `fracAdd_diag_scale`, `fracMul_scale`, `fracMul_diag_scale`, `pupilAdd_scale`, `pupilAdd_diag_scale`, `dualAddFirst_scale`, `dualAddFirst_not_homogeneous`, `dualAddSecond_scale`, `dualAddSecond_not_homogeneous` |
| Section 6 (Well-Definedness & Counterexamples) | `Papers.arxiv_2211_12844.HomogeneityAndWellDefinedness` | `fracAdd_wellDefined`, `fracMul_wellDefined`, `dualAddFirst_sign_example`, `dualAddFirst_scale_invariant_iff` (repaired), `dualAddFirst_wellDefined_forall_iff` (repaired), `dualAddSecond_scale_invariant_iff` (repaired), `pupilAdd_scale_invariant_iff`, `pupilAdd_wellDefined_forall_iff`, `erratum_*` |
| Root Export | `Papers.arxiv_2211_12844` | Re-exports all four modules above |
