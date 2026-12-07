# Formalization of `arxiv-2208.07696`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of S. Kristensen and O. Mathiasen,
*"BBP-type formulas — an elementary approach"* (`main.tex`,
`arXiv:2208.07696v1`, *J. Number Theory* 244, 2023).

## Formalization Notes

Formalized source: `main.tex` (`arXiv:2208.07696v1`, *"BBP-type formulas — an elementary approach"*, S. Kristensen and O. Mathiasen).

Section 1 documents every compiled mathematical statement in `arXiv:2208.07696v1` that is false as printed, giving: (1) the exact source location, (2) the mathematical counterexample/explanation, (3) a public zero-`sorry` Lean disproof under standard Lean axioms, and (4) the sharp amended Lean theorem. Section 2 separately records minor prose and intermediate proof-step slips that do not invalidate the paper's main statements.

---

### 1. Formalization notes (False as Printed)

### Note 1 — Golden-Ratio Null Formula 1 (Missing Parenthesis and Wrong Relative Sign)

1. **Source location**: `main.tex`, lines 401–402 (`arXiv:2208.07696v1`).
2. **Explanation**: The paper prints
   `0 = -(BBP(1, \phi^{60}, 60, CTB_{60}(\phi^{-1}, 18)) + BBP(1, \phi^{60}, 60, CTB_{60}(\phi^{-1}, 24))`
   (omitting a closing parenthesis and writing `+` instead of `-`). Using $\arg(1 + \phi^{-1} e^{3\pi i / 5}) = \arg(1 + \phi^{-1} e^{4\pi i / 5}) = \pi / 5$, both terms evaluate to $\pi / 5$, so the printed sum equals $-(\pi / 5 + \pi / 5) = -2\pi / 5 \neq 0$.
3. **Lean disproof (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_printed_formula1_eq`: proves `-(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 18) + Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 24)) = -(2 * π / 5)`.
   - `Papers.arxiv_2208_07696.phi_printed_formula1_ne_zero`: proves `-(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 18) + Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 24)) ≠ 0`.
4. **Adjusted formulation (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_null_formula1_repaired`: `Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 18) - Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 24) = 0`.
   - `Papers.arxiv_2208_07696.phi_null_formula1_b10`: reduced period-$10$ identity `Real.bbp 1 (φ ^ 10) (Real.ctb 10 φ⁻¹ 3) - Real.bbp 1 (φ ^ 10) (Real.ctb 10 φ⁻¹ 4) = 0`.

### Note 2 — Golden-Ratio Null Formula 2 (Missing Parenthesis and Wrong Relative Sign)

1. **Source location**: `main.tex`, lines 407–408 (`arXiv:2208.07696v1`).
2. **Explanation**: The paper prints
   `0 = -(BBP(1, \phi^{60}, 60, CTB_{60}(\phi^{-1}, 14)) + BBP(1, \phi^{60}, 60, CTB_{60}(\phi^{-1}, 26))`.
   Since $\arg(1 + \phi^{-1} e^{7\pi i / 15}) = \arg(1 + \phi^{-1} e^{13\pi i / 15}) = \pi / 6$, both terms equal $\pi / 6$, so the printed sum evaluates to $-(\pi / 6 + \pi / 6) = -\pi / 3 \neq 0$.
3. **Lean disproof (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_printed_formula2_eq`: evaluates the printed LHS to `-(π / 3)`.
   - `Papers.arxiv_2208_07696.phi_printed_formula2_ne_zero`: proves it is `≠ 0`.
4. **Adjusted formulation (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_null_formula2_repaired`: `Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 14) - Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 26) = 0`.
   - `Papers.arxiv_2208_07696.phi_null_formula2_b30`: reduced period-$30$ identity `Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 7) - Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 13) = 0`.

### Note 3 — Golden-Ratio Null Formula 3 (Missing Parenthesis and Wrong Relative Sign)

1. **Source location**: `main.tex`, lines 413–414 (`arXiv:2208.07696v1`).
2. **Explanation**: The paper prints
   `0 = -(BBP(1, \phi^{60}, 60, CTB_{60}(\phi^{-1}, 8)) + BBP(1, \phi^{60}, 60, CTB_{60}(\phi^{-1}, 28))`.
   Since $\arg(1 + \phi^{-1} e^{4\pi i / 15}) = \arg(1 + \phi^{-1} e^{14\pi i / 15}) = \pi / 10$, both terms equal $\pi / 10$, so the printed sum evaluates to $-(\pi / 10 + \pi / 10) = -\pi / 5 \neq 0$.
3. **Lean disproof (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_printed_formula3_eq`: evaluates the printed LHS to `-(π / 5)`.
   - `Papers.arxiv_2208_07696.phi_printed_formula3_ne_zero`: proves it is `≠ 0`.
4. **Adjusted formulation (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_null_formula3_repaired`: `Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) - Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 28) = 0`.
   - `Papers.arxiv_2208_07696.phi_null_formula3_b30`: reduced period-$30$ identity `Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 4) - Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 14) = 0`.

### Note 4 — Golden-Ratio Null Formula 4 (Sign discrepancy)

1. **Source location**: `main.tex`, lines 420–422 (`arXiv:2208.07696v1`).
2. **Explanation**: The paper prints `0 = -(B_8 - B_9 + B_{21})` where $B_a := \mathrm{BBP}(1, \phi^{60}, 60, \mathrm{CTB}_{60}(\phi^{-1}, a))$. Writing the three complex points explicitly shows $B_8 + B_9 = B_{21}$ while $B_8 = \pi / 10$, so $-(B_8 - B_9 + B_{21}) = -2 B_8 = -\pi / 5 \neq 0$.
3. **Lean disproof (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_printed_formula4_eq`: evaluates `-(bbp 8 - bbp 9 + bbp 21)` to `-(π / 5)`.
   - `Papers.arxiv_2208_07696.phi_printed_formula4_ne_zero`: proves `-(bbp 8 - bbp 9 + bbp 21) ≠ 0`.
4. **Adjusted formulation (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_null_formula4_repaired`: proves `Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) + Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 9) - Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 21) = 0`.

### Note 5 — Golden-Ratio $\pi$ Formula at Odd Period $b = 15$

1. **Source location**: `main.tex`, line 427 (`arXiv:2208.07696v1`; also omits the subscript `15` on `\CTB`).
2. **Explanation**: The paper prints `\pi = 10 \BBP(1, \phi^{15}, 15, \CTB(\phi^{-1}, 2))`. Theorem 1 requires $2 \mid b$ so that $(-1)^b = 1$. At odd period $b = 15$, $(-1)^{15} = -1$, so the logarithmic series yields base $-\phi^{15}$ rather than $+\phi^{15}$; comparing the two series at $k = 1$ versus the geometric tail shows $10\,\mathrm{BBP}(1, \phi^{15}, \mathrm{CTB}_{15}(\phi^{-1}, 2)) \neq \pi$.
3. **Lean disproof (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - `Papers.arxiv_2208_07696.phi_pi_printed_ne`: proves `π ≠ 10 * Real.bbp 1 (φ ^ 15) (Real.ctb 15 φ⁻¹ 2)`.
   - (General odd-base sharpness is also witnessed in `Papers.arxiv_2208_07696.odd_base_sharpness` in `Basic.lean`.)
4. **Adjusted formulation (`Papers/arxiv_2208_07696/PisotBases.lean`)**:
   - Signed odd-period formula `Papers.arxiv_2208_07696.phi_pi_formula_neg`: `π = 10 * Real.bbp 1 (-(φ ^ 15)) (Real.ctb 15 φ⁻¹ 2)`.
   - Even-period positive-base formulas `Papers.arxiv_2208_07696.phi_pi_formula_b30` (`π = 10 * Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 4)`) and `Papers.arxiv_2208_07696.phi_pi_formula_b60` (`π = 10 * Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8)`).

### Note 6 — Adegoke Null Formula Leading Coefficient (`386√3` vs `486√3`)

1. **Source location**: `main.tex`, lines 344–354 (Eq. (3), specifically line 347, `arXiv:2208.07696v1`).
2. **Explanation**: Line 347 writes the leading factor `386\sqrt{3}` and lines 351–354 assert that expanding and regrouping its terms gives the pure integer-coefficient formula `0 = \BBP(1, 729, 12, (243, -243, -324, -81, 27, 0, -9, 9, 12, 3, -1, 0))`. While the scalar identity `0 = 386\sqrt{3}(\dots)` holds trivially in $\mathbb{R}$ because both BBP terms equal $\pi/6$, scaling `ctb 12 (1 / √3) 3 - ctb 12 (1 / √3) 5` by `386√3` produces $193 \neq 243$ in coordinate `0` and fails to yield `adegokeVec`. The true integer-clearing factor is $2 \cdot 3^5 \sqrt{3} = 486\sqrt{3}$.
3. **Lean disproof (`Papers/arxiv_2208_07696/IntegerBases.lean`)**:
   - `Papers.arxiv_2208_07696.adegoke_printed_coeff_counterexample`: proves `((386 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5)) ≠ adegokeVec` with `0`-th entries `193` vs `243` (and `adegoke_null_formula_printed` captures the degenerate `0 = 386√3 * 0` scalar identity).
4. **Adjusted formulation (`Papers/arxiv_2208_07696/IntegerBases.lean`)**:
   - `Papers.arxiv_2208_07696.adegoke_ctb_repaired_eq`: `(486 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5) = adegokeVec`.
   - `Papers.arxiv_2208_07696.adegoke_null_formula_repaired`: `0 = (486 * √3 : ℝ) * (Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 3) - Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 5))`.
   - `Papers.arxiv_2208_07696.adegoke_null_formula_integer`: `0 = Real.bbp 1 729 adegokeVec`.

*(Note also a minor missing closing `)` in line 435 of `main.tex` for the `\psi` null formula `0 = (\BBP(...,2) - \BBP(...,5).` — the mathematical terms themselves are exact and proved in `Papers.arxiv_2208_07696.psi_null_formula`.)*

---

### 2. Prose and Proof-Step Clarifications

1. **Line 179 (angle at `B = 1` in Section 2 geometric interpretation, `arXiv:2208.07696v1`)**: The prose states the angle at `B = 1` of the triangle `(0, 1, 1 + r e^{i\theta})` is `\pi - 2\theta\pi` (conflating $\theta = \frac{a}{b} 2\pi$ with $\frac{a}{b}$). The true unoriented angle at `B` for $\theta \in (0, \pi)$ is `\pi - \theta` (`Papers.arxiv_2208_07696.triangle_circle_geometry` in `Basic.lean`).
2. **Line 233 (Algorithm Step 6 Gram matrix check, `arXiv:2208.07696v1`)**: The text writes "checking whether the Gram matrix of any selection of vectors is zero." The Gram matrix `Vᵀ * V` of linearly dependent nonzero vectors is singular (`det = 0`), not the zero matrix (`Papers.arxiv_2208_07696.gram_matrix_ne_zero_of_dependent` in `Algorithm.lean`); linear independence is equivalent to `(Vᵀ * V).det ≠ 0` (`Papers.arxiv_2208_07696.linearIndependent_iff_gram_det_ne_zero`).
3. **Lines 245–246, 268, and 272 (Section 3 intermediate proof steps, `arXiv:2208.07696v1`)**:
   - Lines 245–246 pull `Nε` and `1/2` outside as `|∑ a_i|` instead of `∑ |a_i|`, which fails at `a = ![1, -1]` (`Papers.arxiv_2208_07696.lll_step245_sum_abs_counterexample` in `Algorithm.lean`); the final target bound at line 254 (`≤ s / N + |s| * ε`) holds unconditionally for integer vectors via `|z| ≤ z ^ 2` (`Papers.arxiv_2208_07696.lll_relation_abs_sum_le`).
   - Line 268 writes `∑ a_i arg(c_i) = ∑ arg(c_i ^ a_i) = arg(∏ c_i ^ a_i)`, which fails modulo $2\pi$ across the branch cut (`Papers.arxiv_2208_07696.arg_sum_branch_cut_counterexample`). Moreover, the conjugate product identity at line 272 alone only implies `∑ a_i arg(c_i) ∈ πℤ` (`Papers.arxiv_2208_07696.alg_verify_localization_necessary`); concluding equality with a specific `k * π` requires strict `< π` localization (`Papers.arxiv_2208_07696.alg_verify_sound_of_bound`, `Papers.arxiv_2208_07696.bbp_alg_verify_sound_of_lll_bound`).

## Source & Attribution

- **Title**: *BBP-type formulas -- an elementary approach*
- **Author(s)**: Simon Kristensen, Oskar Mathiasen
- **Copyright**: Copyright © 2022 Simon Kristensen, Oskar Mathiasen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07696 (`arXiv:2208.07696v1`); arXiv math.NT (2022); DOI: https://doi.org/10.1016/j.jnt.2022.09.001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Scope |
|:--- |:--- |
| `PaperLib.Analysis.SpecialFunctions.BBPFormula` | Shared foundation: `Real.bbp`, summability (`1 < |b|`) & divergence at `b = 1`, linearity (`Real.bbpLinearMap`), `Real.ctb`/`Real.ctbCos` symmetries, `log`/`arg` Taylor regrouping, branch-cut-free unit-phase conjugate criterion, and integral proof of the classical base-$16$ BBP $\pi$ formula. |
| `Papers.arxiv_2208_07696.Basic` | Sections 1–2: Eq. (1), Definition 1, Theorem 1, odd-period sharpness, L171 logarithm remark & $\log 2$ formula, Ferguson–Bailey–Arno example & Figure 1 Euclidean triangle geometry (`InnerProductGeometry.angle`, `Metric.sphere`), Lemma 2, `CTB` Def, periodicity & Lemma 3, and joint non-vacuity. |
| `Papers.arxiv_2208_07696.Algorithm` | Section 3 + L447 parameter sensitivity: LLL lattice `Λ`, unimodular Lovász-reduced relation existence (via `PaperLib.NumberTheory.GeometryOfNumbers.LLLApprox`), L254 rounding error bound + L245–246 step counterexample, algebraicity of circle points and products (`L266`, `L274`), exact algebraic conjugate verification + `< π` localization & branch-cut counterexample, Step 6 Gram-matrix determinant criterion, L447 scaling sensitivity, and joint non-vacuity. |
| `Papers.arxiv_2208_07696.IntegerBases` | Sections 3–4 integer bases: Lafont Eq. (2) & Figure 2 collinearity, Table 1 parameter consistency, Bailey base-$2^{20}$ length-$40$ null formula, Adegoke Eq. (3) (`386√3` vs `486√3` disproof, repaired vector identity, and integer form), new $\sqrt{3}\pi$ formulas, and joint non-vacuity. |
| `Papers.arxiv_2208_07696.PisotTable` | Table 2: all eight polynomials, dominant real roots, rational irreducibility, minimal polynomials over `ℤ`, decimal bounds, and `TauCeti.IsPisot` proofs. |
| `Papers.arxiv_2208_07696.PisotBases` | Section 4 Pisot bases: golden-ratio `φ` Formalization notes 1–5 disproofs and adjusted formulations (`b = 10, 30, 60`, and signed `-φ^{15}`), `ψ = √3 + 1` null and `π` formulas, and joint non-vacuity. |
| `Papers.arxiv_2208_07696` | Umbrella `module` exporting all five paper submodules (`Papers/arxiv_2208_07696.lean`). |

All paper declarations live strictly inside `namespace Papers.arxiv_2208_07696`.

## Scope Notes

- **Formalization notes**: Six formalization notes in the printed paper (Formalization notes 1–4 sign/parenthesis slips in golden-ratio null formulas, Note 5 positive-base $\phi^{15}$ $\pi$ formula at odd period $b = 15$, and Note 6 Adegoke prefactor `386√3` vs `486√3`) along with three proof-step/prose clarifications are documented with Lean disproofs and adjusted formulations in `## Formalization Notes`.
- **Table 1 & Table 2 empirical search counts**: All mathematical identities, parameter consistency checks, Pisot minimal polynomials, irreducibility, and decimal intervals (note: printed Table 2 decimals are floor-truncated prefixes inside the open intervals proved in `table2Root1_bounds` .. `table2Root8_bounds`) are formally proved. The empirical `# recovered formulas` / `# formulas obtained` columns (and cited `# known formulas` counts) depend on the Sage heuristic search cutoff `N` (`main.tex` line 447), whose mathematical scaling mechanism is formalized in `lll_param_sensitivity_exact_bound` and `lll_param_sensitivity_witness`.
- **Section 5 (`Concluding remarks`, lines 449–457)**: Contains purely informal open problems/questions and no formalizable mathematical statements.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2208_07696
```
