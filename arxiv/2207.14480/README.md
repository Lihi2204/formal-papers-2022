# Convergence Analysis of Critical Point Regularization (`arXiv:2207.14480v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms of Daniel Obmann and Markus Haltmeier, *Convergence analysis of critical point
regularization with non-convex regularizers* (`main.tex`,
`arXiv:2207.14480v2`). All declarations live strictly in `namespace Papers.arxiv_2207_14480`
and are built over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`StrongDual ℝ X`,
`WeakDual ℝ X`, `WeakSpace ℝ X`, `EuclideanSpace ℝ (Fin N)`, `lp E p`, `MeasureTheory.Lp ℝ p μ`,
`TauCeti.subdifferential`, `PaperLib.Analysis.Variational.DirectMethod`, and
`PaperLib.Optimization.VariationalAnalysis.NormalCone`).

## Formalization Notes

Formalization notes and source repairs for Daniel Obmann and Markus Haltmeier, *Convergence analysis of
critical point regularization with non-convex regularizers* (`main.tex`,
`arXiv:2207.14480v2`). Every item below is a compiled claim false under all standing hypotheses of
the source preprint, accompanied by both a compiling standard-Lean-axioms counterexample in
`Papers/arxiv_2207_14480/Errata.lean` or `Papers/arxiv_2207_14480/ErrataL2.lean` and a sharp
amended theorem in `namespace Papers.arxiv_2207_14480`.

---

## Source & Attribution

- **Title**: *Convergence analysis of critical point regularization with non-convex regularizers*
- **Author(s)**: Daniel Obmann, Markus Haltmeier
- **Copyright**: Copyright © 2022 Daniel Obmann, Markus Haltmeier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14480 (`arXiv:2207.14480v2`); DOI: https://doi.org/10.1088/1361-6420/acdd8d; arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2207_14480.Defs` | Definitions & carriers (Definition 2.1, Definition 2.3, Algorithm 1, Condition 3.1, Section 4.4 quasi-homogeneity, Theorem 4.4) | `relSubdiff`, `IsRelSubdiff`, `IsRelCritPoint`, `relCritPoints`, `relSubgradientIterate`, `IsRelSubgradientDescent`, `CriticalPointRegCond`, `tikhonovObj`, `solSet`, `convexNormalCone`, `HasQuasiDeriv`, `IsQuasiHomogeneous`, `QuasiNet`, `diagMulLpCLM`, `doubleWellAtom`, `doubleWellDeriv`, `doubleWellConvexEnvelope`, `quarticDoubleWell`, `cumsumOp`, `inpaintingOp` |
| `Papers.arxiv_2207_14480.RelativeSubdiff` | Section 2 (Remarks 2.4–2.5, Lemma 2.6, Theorem 2.7) | Calculus rules (1)–(8), norm & weak* closedness, weak* compactness, weak/strong sequential closure, quartic potential witness, `cos t + |t|` counterexample, coercivity sublevel bound, repaired 0-based & `lam`-scaled descent convergence bounds |
| `Papers.arxiv_2207_14480.Regularization` | Sections 3.1–3.2 (Theorems 3.2, 3.3, 3.5, 3.6, Remark 3.7) | Weighted norm-power similarity verification, existence, stability, convergence & unique-solution weak convergence, norm-cluster normality, iterative stopping criterion & variable `ε_k → 0` convergence to `R`-minimizing solutions |
| `Papers.arxiv_2207_14480.DifferentiableReg` | Section 3.3 (Proposition 3.8, Lemma 3.9) | Repaired differentiable existence/stability/convergence/normality + finite-dim / weak-to-norm / monotone / convex corollaries, unconditional `ker(K)^⊥` lemma, and infinite-dimensional non-convex `ℓ²(ℕ)` joint witness |
| `Papers.arxiv_2207_14480.Examples` | Sections 4.1–4.3 (dependence on `φ`, double-well critical points, non-equivalence) | Ellipsoid characterizations for constant and general `φ`, `ℓ²(ℕ)` positive/negative-part collapse and non-singleton ball theorems, double-well `ℓ²` gradient bound, repaired critical-point `iff`, greatest convex minorant proof of `doubleWellConvexEnvelope`, `q = 1/2` vs `q > 1/2` separation, and `max {R, R(x_φ) + φ(x_φ)}` limiting-problem characterization |
| `Papers.arxiv_2207_14480.ReLUNetworks` | Section 4.4 (Lemma 4.3, Theorem 4.4, Example 4.5) | Quasi-derivative calculus (1)–(5), `QuasiNet` backpropagation & relative subdifferentiability, `ReLU` and `PReLU` quasi-homogeneity on `lp`, `EuclideanSpace`, `Lp`, and `ℓ^r(Λ, L^p(Ω, μ))`, and non-convex multi-layer ReLU witnesses |
| `Papers.arxiv_2207_14480.Numerics` | Section 5 | Scalar and `EuclideanSpace` quartic double-well analysis, 3 distinct critical points, `cumsumOp` bijectivity & norm convergence, `inpaintingOp` kernel/`ker(K)^⊥` normality, non-`R`-minimizing stationary-limit witness, and `N = 512` concrete test-signal witness |
| `Papers.arxiv_2207_14480.Errata` | Compiling disproofs (Theorem 2.7, Section 4.2, Proposition 3.8 necessity) | Standard-Lean-axioms refutations for Theorem 2.7 (1-based & missing `λ`), Section 4.2 (`w ≡ 1`, second-branch inequality, unmodified `r_i^{conv}`), plus necessity witness for `R' ∈ ∂_φ R` |
| `Papers.arxiv_2207_14480.ErrataL2` | Infinite-dimensional `ℓ²(ℕ)` counterexamples (Proposition 3.8(3)(b), Theorem 3.6 sharpness) | Standard-Lean-axioms refutation of Proposition 3.8, Part (3)(b) under weak sequential continuity alone, plus sharpness counterexample showing norm cluster points in Theorem 3.6 cannot be weakened to weak/weak* cluster points |

Section 5's empirical Newton/Nesterov simulation plots (`figs/*.pdf`) are numerical experiments
outside formal proof scope; all underlying mathematical models, operators, theoretical guarantees,
and `N = 512` concrete witnesses are formally proved in `Papers.arxiv_2207_14480.Numerics`.

## Formalization Context

Five mathematical adjustments relative to literal statements in `main.tex` (`arXiv:2207.14480v2`)
are documented with compiling standard-Lean-axioms counterexamples and adjusted formulations in
`## Formalization Notes`:
1. Theorem 2.7: 1-based minimum index vs. 0-based Algorithm 1 and omitted `λ_j` weights in the denominator.
2. Proposition 3.8, Part (3)(b): `-R'(x_+) ∈ N_{L(y)}(x_+)` fails under weak sequential continuity of `S'` and `R'` alone in infinite dimensions.
3. Section 4.2 Remark: global double-well gradient bound on `ℓ²(ℕ)` requires `w ∈ ℓ²(ℕ)`.
4. Section 4.2 (critical-point formula): incomplete inequality `k_i y_i / (k_i^2 + α) > q w_i` on the right branch.
5. Section 4.2 `r_i^{conv}(t)`: missing factor `w_i` in the middle linear branch.

In addition, two sharpness/necessity witnesses are proved under standard Lean axioms:
- `Papers.arxiv_2207_14480.thmNormality_weakCluster_counterexample` (`ErrataL2.lean`) demonstrates that the norm cluster-point hypothesis in Theorem 3.6 cannot be weakened to weak or weak* cluster points.
- `Papers.arxiv_2207_14480.propConvergence_missing_relSubdiff_counterexample` (`Errata.lean`) demonstrates that the standing subsection hypothesis `R'(x) ∈ ∂_φ R(x)` (`main.tex:658`) cannot be omitted from Proposition 3.8.

## 1. Theorem 2.7: 1-Based Indexing & Omitted Rescaling Weights

- **Source location**: `main.tex`, lines 447–458 (Algorithm 1)
  and lines 464–483 (Theorem 2.7, `arXiv:2207.14480v2`).
- **Counterexamples**:
  1. **1-based minimum index (`i = 1, ..., N`)**: Algorithm 1 starts at `n = 0` (`x_{n+1} = x_n - η_n g_n`)
     using subgradients `g_n^* ∈ ∂_φ F(x_n)`. Taking `X = ℝ`, `F(t) = t^2 / 2`, `φ = 0`, `x_0 = 1`,
     `g_n^* = x_n`, `λ_0 = 1` and `λ_n = 1 / (20 * (|x_n| + 1))` for `n ≥ 1`, `g_n = λ_n g_n^*`
     (so `g_0 = 1` and `‖g_n‖ ≤ 1 = C` for all `n ∈ ℕ`), `η_n = 10`, `C = 1`, `u = 1`, and `N = 1`,
     we have `x_1 = -9`, so `min_{i=1..1} F(x_i) = 81/2`, exceeding
     `F(1) + 0 + (0 + 1^2 * 10^2) / 20 = 11/2`.
  2. **Missing `λ_n` factor in denominator**: In the proof (line 473), rescaling `g_n^*` to `g_n = λ_n g_n^*`
     scales the step size `η_n` by `λ_n` in the inner-product cross term while keeping `‖g_n‖ ≤ C`.
     Omitting `λ_i` in the denominator fails on `X = ℝ`, `F(t) = t^2 / 2`, `φ = 0`, `x_0 = 1`,
     `g_n^* = x_n`, `λ_n = 1/1000`, `g_n = (1/1000) x_n`, `η_n = 10`, `C = 1/1000`, `u = 0`, `N = 1`:
     `F(x_0) = 1/2 > (1 + (1/1000)^2 * 10^2) / 20 = 10001 / 200000`.
- **Compiling Lean disproofs**:
  - `Papers.arxiv_2207_14480.descent_oneBased_false` (`Papers/arxiv_2207_14480/Errata.lean`)
  - `Papers.arxiv_2207_14480.descent_missing_lam_false` (`Papers/arxiv_2207_14480/Errata.lean`)
- **Sharp amended theorems**:
  - `Papers.arxiv_2207_14480.relSubgradientDescent_eval_bound_scaled` (`RelativeSubdiff.lean`)
    uses `Finset.range N` (`0 ≤ i < N`) and denominator `2 * ∑ j ∈ Finset.range N, η j * lam j`.
  - `Papers.arxiv_2207_14480.relSubgradientDescent_eval_bound` (`RelativeSubdiff.lean`)
    specializes to `lam ≡ 1`.

---

## 2. Proposition 3.8, Part (3)(b): Normal-Cone Closure in Infinite Dimensions

- **Source location**: `main.tex`, lines 658–678
  (Proposition 3.8, `arXiv:2207.14480v2`).
- **Counterexample**:
  Even under all standing hypotheses of Condition 3.1, the standing subsection assumption
  `∀ x, R'(x) ∈ ∂_φ R(x)` (line 658), and weak sequential continuity of both `S'` and `R'`,
  Part (3)(b) (`-R'(x_+) ∈ N_{L(y)}(x_+)`) does not hold in infinite dimensions. On `X = ℓ²(ℕ)`,
  `Y = ℝ`, with a `C^1` locally finite bump regularizer `R` and
  `S(x, y) = (∑_{k=0}^∞ (1 / (2(k+4)^4)) max(0, 8 x_{k+4} - 2 x_0 - 7)^2) + y^2`, all hypotheses of
  Condition 3.1, line 658, and Proposition 3.8 hold, `x_k = e_{k+4} ⇀ 0`, `α_k = 1/(k+4)^4`,
  `S'(x_k, 0) + α_k R'(x_k) = 0`, yet `-e_0 ∈ L(0)` satisfies `⟨-R'(0), -e_0 - 0⟩ = 2 > 0`.
- **Compiling Lean disproof**:
  - `Papers.arxiv_2207_14480.propConvergence_weakSeqCont_normalCone_counterexample`
    (`Papers/arxiv_2207_14480/ErrataL2.lean`)
- **Sharp amended theorems**:
  - `Papers.arxiv_2207_14480.classicalCrit_existence`,
    `Papers.arxiv_2207_14480.classicalCrit_stability`,
    `Papers.arxiv_2207_14480.classicalCrit_convergence`,
    `Papers.arxiv_2207_14480.classicalCrit_normality`, and
    `Papers.arxiv_2207_14480.prop_convergence` (`DifferentiableReg.lean`) add the sharp
    condition `0 ≤ liminf (fun k ↦ (R' (xseq (σ k)) (xseq (σ k) - xPlus) : EReal)) atTop`
    for Part (3)(b), together with automatic corollaries for finite-dimensional spaces,
    weak-to-norm continuous `R'`, monotone `R'`, and convex `R`.
  - `Papers.arxiv_2207_14480.lemma_convergence` (`DifferentiableReg.lean`) proves that
    Lemma 3.9 (`-R'(x_+) ∈ ker(K)^⊥`) holds unconditionally without the extra
    `liminf ≥ 0` hypothesis.

---

## 3. Section 4.2 Remark (Lines 762–764): Missing `w ∈ ℓ²(ℕ)` Hypothesis for Double-Well Relative Bound

- **Source location**: `main.tex`, lines 737 and 762–764
  (`arXiv:2207.14480v2`).
- **Counterexample**:
  For `R(x) = ∑_i r_i(x_i)` with `q = 3/4` and constant weights `w_i = 1` (`w ∉ ℓ²(ℕ)`), no
  global nonnegative function `φ : ℓ²(ℕ) → [0, ∞)` can satisfy `∇R(x) ∈ ∂_φ R(x)` for all `x ∈ ℓ²(ℕ)`:
  taking `x_N = ∑_{i=0}^{N-1} (3/4 + 1/(N+1)) e_i ∈ ℓ²(ℕ)` and `u = 0` yields
  `R(x_N) + ⟨∇R(x_N), 0 - x_N⟩ - R(0) ≥ N / 4` for all `N ≥ 3`, tending to `∞`.
- **Compiling Lean disproof**:
  - `Papers.arxiv_2207_14480.not_exists_bound_doubleWellGrad_const_one`
    (`Papers/arxiv_2207_14480/Errata.lean`)
- **Sharp amended theorem**:
  - `Papers.arxiv_2207_14480.exists_bound_doubleWellGrad_mem_relSubdiff` (`Examples.lean`) adds
    `Memℓp w 2` and realizes the bound `φ ≡ ∑' i, w i ^ 2`.

---

## 4. Section 4.2 (Critical-Point Formula, Lines 766–779): Incomplete Second-Branch Condition

- **Source location**: `main.tex`, lines 766–779
  (`arXiv:2207.14480v2`).
- **Counterexample**:
  For `k_i ≠ 0`, the right-branch solution `x_i = (α w_i + k_i y_i) / (k_i^2 + α)` requires
  `(α w_i + k_i y_i) / (k_i^2 + α) > q w_i`, not `k_i y_i / (k_i^2 + α) > q w_i`. On
  `q = 3/4`, `w_i = 1`, `k_i = 1`, `α = 1`, `y_i = 7/5`, both `7/10` and `t = 6/5` solve
  `k_i (k_i t - y_i) + α r_i'(t) = 0`, even though `k_i y_i / (k_i^2 + α) = 7/10 ≤ 3/4 = q w_i`.
- **Compiling Lean disproof**:
  - `Papers.arxiv_2207_14480.exists_doubleWell_critPoint_missed_by_source_branch`
    (`Papers/arxiv_2207_14480/Errata.lean`)
- **Sharp amended theorem**:
  - `Papers.arxiv_2207_14480.doubleWell_critPoint_iff` (`Examples.lean`) gives the exact `iff`
    characterization with `q * w i < (α * w i + k i * y i) / (k i ^ 2 + α)`.

---

## 5. Section 4.2 (Line 791): Missing Weight Factor `w_i` in Double-Well Convex Envelope

- **Source location**: `main.tex`, lines 785–794
  (`arXiv:2207.14480v2`).
- **Counterexample**:
  The middle linear branch of `r_i^{conv}(t)` is written `t(q - 1/2) - (q - 1/2)^2 w_i^2 / 2`,
  omitting `w_i` on the linear term `t(q - 1/2)`. For `q = 3/4` and `w = 2`, the unmodified
  formula `doubleWellConvexEnvelopeSource` fails both convexity (at `x = 0, y = 1`, midpoint `1/2`
  has value `1/8 > 1/16`) and continuity (at `t = 1/2`, limit from the right is `0 ≠ 1/8`).
- **Compiling Lean disproofs**:
  - `Papers.arxiv_2207_14480.not_convexOn_doubleWellConvexEnvelopeSource`
    (`Papers/arxiv_2207_14480/Errata.lean`)
  - `Papers.arxiv_2207_14480.not_continuous_doubleWellConvexEnvelopeSource`
    (`Papers/arxiv_2207_14480/Errata.lean`)
- **Sharp amended definition and theorems**:
  - `Papers.arxiv_2207_14480.doubleWellConvexEnvelope` (`Defs.lean`) uses
    `t * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2`, restoring the missing weight factor `w`
    in the middle linear branch of `doubleWellConvexEnvelopeSource`.
  - `Papers.arxiv_2207_14480.convexOn_doubleWellConvexEnvelope`,
    `Papers.arxiv_2207_14480.doubleWellConvexEnvelope_le_doubleWellAtom`, and
    `Papers.arxiv_2207_14480.le_doubleWellConvexEnvelope_of_convexOn` (`Examples.lean`) prove
    it is globally `C^1`, convex, and the greatest convex minorant of `doubleWellAtom q w`.
