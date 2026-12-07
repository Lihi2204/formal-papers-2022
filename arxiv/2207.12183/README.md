# Formalization of `arXiv:2207.12183`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source preprint**: Amin Ghodousian (listed as `Amin Ghodousiana` in source metadata) and Sara Zal,
*Comparison of solutions resulted from direct problems formulated as FRE*, `arXiv:2207.12183v1`
(`main.tex`).

The notes below record the mathematical statement discrepancies identified during formalization of
Sections 1–3 in `main.tex`, together with compiling Lean 4
counterexamples (built on `unitInterval`, `SNorm`, `TNorm`, and `Matrix` satisfying every standing
assumption of the paper) and sharp amended definitions and theorems.

---

### Note 1: Third Component of $\ddot{b}$ (Section 3, line 170)

1. **Source location**:
   `main.tex`, Section 3, line 170 (`\ddot{b}`).
2. **Statement discrepancy and mathematical evaluation**:
   For the test vector $\ddot{x} = [0, 0.001, 0.004]$ and column $3$ (Banana) of Table 1,
   $a_{\cdot, 3} = [0.98, 0.1, 0.3]^\top$, evaluating Equation (4) yields
   $$\max_{i=1}^3 \{1 - |\ddot{x}_i - a_{i,3}|\} = \max\{1 - |0 - 0.98|,\, 1 - |0.001 - 0.1|,\, 1 - |0.004 - 0.3|\} = \max\{0.02,\, 0.901,\, 0.704\} = 0.901,$$
   whereas line 170 displays $\ddot{b} = [1, 0.991, 0.974, 0.3]$, printing `0.974` in the third
   entry in place of `0.901`. Note that the qualitative ordering $\ddot{b}_1 \ge \ddot{b}_2 \ge
   \ddot{b}_3 \ge \ddot{b}_4$ remains valid ($1 \ge 0.991 \ge 0.901 \ge 0.3$).
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_ne_printed` (`Papers/arxiv_2207_12183/PeaMelonExample.lean`):
     proves `(diffMaxCol xDDot peaMelonMatrix 2 : ℝ) ≠ 974 / 1000`.
   - `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_ne_printed_val` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`):
     proves `diffMaxCol xDDot peaMelonMatrix 2 ≠ ⟨974 / 1000, ...⟩`.
4. **Sharp amended statement**:
   `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_eq` and `Papers.arxiv_2207_12183.diffMaxSolve_xDDot`
   (`Papers/arxiv_2207_12183/PeaMelonExample.lean`) establish the exact vector
   `[1, 0.991, 0.901, 0.3]` and strict antitone ordering `Papers.arxiv_2207_12183.strictAnti_diffMaxCol_xDDot`.

---

### Note 2: Non-Associativity and Formula of $S_{a,b}$ in Theorem 2 (Section 3, lines 239 and 247)

1. **Source location**:
   `main.tex`, Section 3, line 239 and Theorem 2 (line 247).
2. **Statement discrepancy and mathematical counterexample**:
   - Lines 239 and 247 define $S_{a,b}(a, b) = \lambda \max\{\min(a, b)\} + (1 - \lambda) S_D(a, b)$
     (writing `\max\{\min(a, b)\}` where `\max\{a, b\}` is intended from the surrounding $n$-ary
     expressions) and assert that $S_{a,b}$ is a triangular conorm.
   - Taken literally with $\min(a, b)$, the operation violates the neutral-element axiom $S(0, y) = y$
     for every $\lambda > 0$: at $(0, 1/2)$, $\lambda \min(0, 1/2) + (1 - \lambda) S_D(0, 1/2) =
     (1 - \lambda)/2 < 1/2$.
   - Even with the intended operator $S_\lambda(a, b) = \lambda \max(a, b) + (1 - \lambda) S_D(a, b)$,
     for *every* interior weight $\lambda \in (0, 1)$, $S_\lambda$ fails associativity and is therefore
     not a triangular conorm (`IsSNorm`): at $a = 0.2$, $b = 0.3$, $c = 0.4$ (or $(1/4, 1/4, 1/2)$),
     $S_\lambda(a, b) = 1 - 0.7\lambda$ and $S_\lambda(b, c) = 1 - 0.6\lambda$ are both nonzero, so
     $S_D(S_\lambda(a, b), c) = S_D(a, S_\lambda(b, c)) = 1$, while
     $\max(1 - 0.7\lambda, 0.4) < 1 - 0.6\lambda = \max(0.2, 1 - 0.6\lambda)$, giving
     $S_\lambda(S_\lambda(0.2, 0.3), 0.4) < S_\lambda(0.2, S_\lambda(0.3, 0.4))$.
   - Consequently, the $n$-ary convex combination $S_{M,\lambda}(v):= \lambda \max_{i=1}^n v_i +
     (1 - \lambda) \mathop{S_D}_{i=1}^n v_i$ (line 240) is an $n$-ary aggregation operator
     (`IsAggregation`) rather than an $n$-fold iteration of $S_\lambda$: for $\lambda = 1/2$ and
     $v = (0.2, 0.3, 0.4)$, $S_{M,1/2}(v) = 0.7$, whereas the left- and right-associated binary
     applications evaluate to $0.825$ and $0.85$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2207_12183.not_isSNorm_convexMaxDrastic` (`Papers/arxiv_2207_12183/ComparisonBounds.lean`):
     proves `¬ IsSNorm (convexMaxDrastic lam)` for all `0 < lam < 1`.
   - `Papers.arxiv_2207_12183.not_assoc_convexMaxDrastic` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`):
     proves failure of associativity at $(0.2, 0.3, 0.4)$ for all `0 < lam < 1`.
   - `Papers.arxiv_2207_12183.not_isSNorm_literalConvexMinDrastic` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`):
     proves `¬ IsSNorm` for the literal $\min(a, b)$ formula for all `0 < lam`.
   - `Papers.arxiv_2207_12183.convexMaxDrasticAgg_ne_iterated_convexMaxDrastic` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`):
     separates the $3$-ary convex combination from both binary association orders at $\lambda = 1/2$.
4. **Sharp amended definitions and theorems**:
   `Papers.arxiv_2207_12183.convexMaxDrastic`, `Papers.arxiv_2207_12183.isDualSemiCopula_convexMaxDrastic`,
   `Papers.arxiv_2207_12183.isDisjunctiveAggregation_convexMaxDrastic`, `Papers.arxiv_2207_12183.convexMaxDrasticAgg`,
   and `Papers.arxiv_2207_12183.isAggregation_convexMaxDrasticAgg` (`Papers/arxiv_2207_12183/ComparisonBounds.lean`)
   characterize the binary operator as a commutative dual semi-copula / disjunctive binary aggregation
   bounded between $\max$ and $S_D$, and the $n$-ary operator directly as a symmetric aggregation
   function.

---

### Note 3: Inverted Numerator in the Weight Formulas $(*)$ and $(**)$ (Section 3, lines 238, 242, 248, 250)

1. **Source location**:
   `main.tex`, Section 3, lines 238, 242, and Theorem 2 (lines 248, 250).
2. **Statement discrepancy and mathematical counterexample**:
   Let $a_j := \max_{i=1}^n \min(x_i, a_{ij})$, $b_j := \max_{i=1}^n (1 - |x_i - a_{ij}|)$, and
   $c_j := \mathop{S_D}_{i=1}^n \min(x_i, a_{ij})$. Solving $\lambda a_j + (1 - \lambda) c_j = b_j$
   for $\lambda$ when $a_j < c_j$ yields
   $$\lambda = \frac{c_j - b_j}{c_j - a_j}.$$
   However, $(*)$ and $(**)$ print $\lambda_{\mathrm{print}} = \frac{b_j - a_j}{c_j - a_j} = 1 - \frac{c_j - b_j}{c_j - a_j}$,
   swapping $\lambda$ and $1 - \lambda$. Evaluating $\lambda_{\mathrm{print}} a_j + (1 - \lambda_{\mathrm{print}}) c_j$
   produces $a_j + c_j - b_j$, which differs from $b_j$ whenever $b_j \ne (a_j + c_j)/2$.
   For $n = 2$, $m = 1$ with $x = [1/5, 1/5]$ and $A = [4/5, 4/5]^\top$, both rows have
   $\min(1/5, 4/5) = 1/5 \ne 0$, $a_0 = 1/5 < 1 = c_0$, and $b_0 = 2/5$; the printed formula gives
   $\lambda_{\mathrm{print}} = 1/4$, yielding $(1/4)(1/5) + (3/4)(1) = 4/5 \ne 2/5 = b_0$, whereas
   $\lambda = (1 - 2/5)/(1 - 1/5) = 3/4$ recovers $2/5$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2207_12183.printedLambda_eq_symm_interpWeight` and `Papers.arxiv_2207_12183.printedLambdaCol_ne_diffMaxCol`
     (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`).
   - `Papers.arxiv_2207_12183.witness_theorem2_weight_swap_fin2_fin1` (`Papers/arxiv_2207_12183/ComparisonBounds.lean`).
4. **Sharp amended definitions and theorems**:
   `Papers.arxiv_2207_12183.interpWeight`, `Papers.arxiv_2207_12183.interpWeightCol`, and
   `Papers.arxiv_2207_12183.repaired_theorem2_exact_interpolation` (`Papers/arxiv_2207_12183/ComparisonBounds.lean`).

---

### Note 4: Column-Dependence of $\lambda_j$, Two-Index $(*)$ vs Full-Column $(**)$ Mismatch, and Zero Denominator in Theorem 2 (Section 3, lines 236–250)

1. **Source location**:
   `main.tex`, Section 3, lines 236–250 (Theorem 2).
2. **Statement discrepancy and mathematical counterexamples**:
   - **Column-dependence**: Theorem 2 defines one operator $S_{a,b}$ using $(*)$ while asserting
     equality for all $j \in J$ with $\lambda$ computed per column in $(**)$. When $m \ge 2$, the
     unique interpolating weight $\lambda_j$ generally varies with $j$. In the paper's applied example
     (`peaMelonMatrix` with $\dot{x} = [0.004, 0.002, 0.003]$), every column satisfies Theorem 2's
     hypothesis, yet $\lambda_0 = 1/997$ for Pea ($j = 0$) and $\lambda_3 = 58/83$ for Melon
     ($j = 3$); no uniform $\lambda \in [0, 1]$ matches `diffMaxCol xDot peaMelonMatrix j` across all
     four columns.
   - **Two-index $(*)$ vs full-column $(**)$**: Even for $m = 1$, evaluating the weight on a
     two-element index set $\{i_1, i_2\}$ (or range $i_1 \dots i_2$) does not in general match the
     full-column ratio over $\{1, \dots, n\}$ when $n \ge 3$: for $x = [0.2, 0.2, 0.5]$ and
     $A = [0.3, 0.3, 0.6]^\top$ with $i_1 = 0, i_2 = 1$, the $\{0, 1\}$-weight is $1/8$ (yielding
     $15/16 \ne 9/10$ on the full column), whereas the full-column weight is $1/5$.
   - **Zero denominator**: When $\max_{i=1}^n \min(x_i, a_{ij}) = 1$ (e.g., $x = [1, 1/2]$,
     $A = [1, 1/2]^\top$), Theorem 2's two-nonzero-entry hypothesis still holds while the denominator
     $c_j - a_j = 1 - 1 = 0$ vanishes (both $a_j = b_j = c_j = 1$, so any $\lambda \in [0, 1]$
     interpolates trivially).
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2207_12183.interpWeightCol_xDot_pea_ne_melon` and
     `Papers.arxiv_2207_12183.not_exists_uniform_lam_peaMelon_xDot` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`).
   - `Papers.arxiv_2207_12183.twoIndex_interpWeight_ne_fullCol` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`).
   - `Papers.arxiv_2207_12183.theorem2_denom_zero_witness` (`Papers/arxiv_2207_12183/ErrataDisproofs.lean`).
4. **Sharp amended definitions and theorems**:
   `Papers.arxiv_2207_12183.interpWeightCol` (guarded at $c_j - a_j = 0$ by defaulting $\lambda_j = 0$),
   `Papers.arxiv_2207_12183.repaired_theorem2_exact_interpolation`,
   `Papers.arxiv_2207_12183.exists_convexMaxDrasticAgg_eq_diffMaxCol`, and
   `Papers.arxiv_2207_12183.eq_interpWeightCol_of_convexMaxDrasticAgg_eq` (`Papers/arxiv_2207_12183/ComparisonBounds.lean`).

## Source & Attribution

- **Title**: *Comparison of solutions resulted from direct problems formulated as FRE*
- **Authors / Creators**: Amin Ghodousian (listed as `Amin Ghodousiana` in source metadata) and Sara Zal
- **Copyright**: Copyright © 2022 Amin Ghodousian and Sara Zal (retained under the license)
- **Source Preprint**: `arXiv:2207.12183` ([https://arxiv.org/abs/2207.12183](https://arxiv.org/abs/2207.12183)), staged at `main.tex`
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legalcode [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, this adapted formalization is provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2207_12183.lean` and `Papers/arxiv_2207_12183/**/*.lean`), [`README.md`](README.md) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Neither the original authors/creators nor the licensor endorse this adapted formalization or any statements made herein.

## Scope

- **Umbrella**: `Papers.arxiv_2207_12183` ([`Papers/arxiv_2207_12183.lean`](Papers/arxiv_2207_12183/))
- **Mathematical coverage**: Formalizes all definitions, applied examples, lemmas, corollaries, and theorems in Sections 1–3 of `main.tex`. Four verified statement discrepancies (the third entry of $\ddot{b}$ in Section 3 line 170 and Theorem 2's convex-combination operator, numerator sign, and parameter scope in lines 236–250) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Architecture

| Module | Lines | Source Scope (`main.tex`) |
|:--- | ---: |:--- |
| [`DirectProblem.lean`](Papers/arxiv_2207_12183/DirectProblem.lean) | 561 | Section 1 (`(1)`, `(2)`) & Section 3 (`(3)`–`(5)`): `snormFold` API over `Finset`, generalized `(S, T)` and $\max$-$T$ direct FRE compositions (`freCol`, `freSolve`, `freMaxCol`, `freMaxSolve`), monotonicity and dominance inequalities, `lukasiewiczBiResid` order bridge (`min ≤ 1 - \|u - v\|`), similarity-difference composition (`diffMaxCol`, `diffMaxSolve`), and equivalence of $1 - \min_i \|x_i - a_{ij}\|$ with $\max_i (1 - \|x_i - a_{ij}\|)$. |
| [`PeaMelonExample.lean`](Papers/arxiv_2207_12183/PeaMelonExample.lean) | 575 | Section 2 (lines 85–149) & Section 3 numerical check (lines 168–170): the $3 \times 4$ matrix `peaMelonMatrix`, vectors `xDot` and `xDDot`, exact `max`-$T$ FRE solutions across `TNorm.{godel,product,lukasiewicz,drastic}`, the universal `Pea ≤ Melon` ordering for all `x`, `T`, and `S`, exact `diffMaxSolve` vectors, strict antitone ordering, and column-hypothesis verifications. |
| [`ComparisonBounds.lean`](Papers/arxiv_2207_12183/ComparisonBounds.lean) | 1175 | Section 3 (lines 173–302): Lemma 1, Corollary 1, Lemma 2(a)–(b), Lemma 3(a)–(b), Theorem 1, `convexMaxDrastic` (`IsDualSemiCopula`, `IsDisjunctiveAggregation`, non-associativity `not_isSNorm_convexMaxDrastic`), `convexMaxDrasticAgg` (`IsAggregation`), amended Theorem 2 (`interpWeightCol`, `repaired_theorem2_exact_interpolation`, uniqueness), Theorem 3 and optimality of $(S_D, \min)$, Corollary 2, Section 3 summary regimes, and `Fin 2 × Fin 1` intended-domain witnesses. |
| [`ErrataDisproofs.lean`](Papers/arxiv_2207_12183/ErrataDisproofs.lean) | 586 | Section 3 (lines 170, 236–250): compiling counterexamples on `unitInterval`, `SNorm`, `TNorm`, and `Matrix` for the printed value `0.974` of $\ddot{b}_3$, non-associativity and literal $\max\{\min(a,b)\}$ failure in $S_{a,b}$, inverted numerator $(b - a)/(c - a)$ in $(*)$ and $(**)$, column-dependence on `xDot` / `peaMelonMatrix`, $(*)$ vs $(**)$ discrepancy, and zero-denominator boundary $\max_i \min = 1$. |

## Reused Mathematical Infrastructure

All foundational types and operations are imported directly from `Mathlib` and `PaperLib`:
- `unitInterval`, `Set.Icc.convexComb` (`Mathlib.Topology.UnitInterval`) and `Matrix` (`Mathlib.Data.Matrix.Basic`).
- `TNorm`, `SNorm`, `TNorm.{godel,product,lukasiewicz,drastic}`, `SNorm.{godel,drastic}`, `TNorm.le_godel`, `SNorm.le_drastic` (`PaperLib.Order.Lattice.TriangularNorm`, `PaperLib.Order.Lattice.TriangularNormDuality`).
- `IsAggregation`, `IsBinaryAggregation`, `IsDualSemiCopula`, `IsDisjunctiveAggregation`, `lukasiewiczBiResid` (`PaperLib.Logic.ManyValued.{Aggregation,UnitCopula,CompositionalInference}`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2207_12183'
```
