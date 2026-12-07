# Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vishal Agrawal, Megha Pandey, and Tanmoy Som,
*Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions*
(`arXiv:2206.13186`, June 2022).

## Overview and Scope

Every compiled mathematical definition, lemma, proposition, theorem, and example of
`Arxiv.tex` is formalized in Lean 4 strictly inside
`namespace Papers.arxiv_2206_13186` on canonical shared carriers (`EuclideanSpace ℝ (Fin q)`,
`dimH`, `Metric.lowerBoxDim`, `Metric.upperBoxDim`, `HolderWith`, `TauCeti.HolderSpace`,
`ContractingWith`, `Dynamics.setHutchinsonOp`, and `MeasureTheory.riemannLiouvilleIntegral`),
with zero `sorry`s and relying only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Illustrative surface plots in Example 4.11 (`a1.png`–`a9.png`) are non-theorem graphics and are
not formalized. Five mathematical discrepancies in `arXiv:2206.13186` (Note 3.2, Equation (3.5),
Lemma 4.6, Theorem 4.7 on unequal grids, and Theorem 5.2 on even cells for non-integer orders)
are documented in [Formalization Notes](#formalization-notes), each backed by a compiling counterexample in
`ErrataCounterexamples.lean` and a sharp amended theorem.

## Module Map

| Module | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv_2206_13186/Defs.lean` | Section 2 & 3.1 carriers: `UnitCube`, `graph`, `graphEquiv` (preserving `dimH`, `lowerBoxDim`, `upperBoxDim`), `GridPartition`, `uniformPartition`, `GridNet`, `etaParity`, `ContractionMap`, `ContractionNet`, repaired `affineMap`, `oscillation`, `MultivariateFIFData`, `AlphaFractalData`. |
| `Papers/arxiv_2206_13186/FractalInterpolation.lean` | Repaired Note 3.2 (`affineContractionMap`, `affineContractionNet`), Theorem 3.1 (`theorem_3_1_matching`, Read–Bajraktarević operator `rbOp` contraction and attractor graph), Section 3.1.1 (`AffineVertFIFData`, eq. (3.3)), Section 3.2 & Theorem 3.3 (`alphaFractal`, `theorem_3_3_alphaFractal`, uniqueness via self-referential equation). |
| `Papers/arxiv_2206_13186/GraphDimension.lean` | Lemma 4.1 (`lemma_4_1_dimH_graph_ge`), Lemma 4.3 (`lemma_4_3_cuboidCount` anisotropic cuboid counting bounds), general oscillation-sum covering bridge (`upperBoxDim_graph_le_of_general_osc_sum`, `upperBoxDim_graph_le_of_uniform_osc_sum`), and multivariate Hölder graph dimension bound (`upperBoxDim_graph_le_of_holder`). |
| `Papers/arxiv_2206_13186/BoxDimensionBounds.lean` | Remark 4.4 (`remark_4_4_gammaBar_pow`), amended Lemma 4.6 (`lemma_4_6_osc_step` and multi-exponent corollary), iterated oscillation bounds, and amended Theorem 4.7 on both uniform grids (`theorem_4_7_uniform_part_i`–`iii`) and general unequal grids (`theorem_4_7_general_part_i`–`iii`). |
| `Papers/arxiv_2206_13186/HolderAndRestrictions.lean` | Theorem 4.9 (`theorem_4_9_holder_and_dim`, Hölder regularity in `TauCeti.HolderSpace` and graph dimension bounds via `minAffineWidth`). |
| `Papers/arxiv_2206_13186/AxisRestrictions.lean` | Section 4.1 Theorem 4.12 (`theorem_4_12_axis_restriction`), Example 4.13 (`example_4_13_general`, `example_4_13_quadratic`, `example_4_13_additive`, `example_4_13_product_zero`), and Theorem 4.14 (`theorem_4_14_axis_restriction_holder_and_dim`). |
| `Papers/arxiv_2206_13186/FractionalIntegral.lean` | Section 5 mixed Riemann–Liouville fractional integral (`mixedRLIntegral`), 1D equivalence with `MeasureTheory.riemannLiouvilleIntegral`, amended Theorem 5.2 (`theorem_5_2_mixedRL_mapBox`, `theorem_5_2_mixedRL_selfRef`) for positive-slope/odd cells and all `β_k > 0`, plus `theorem_5_2_mixedRL_nat_orders_all_indices` in one dimension (`q = 1`) for all cells at positive integer orders. |
| `Papers/arxiv_2206_13186/ErrataCounterexamples.lean` | Compiling genuine-carrier counterexamples for all five formalization notes in `## Formalization Notes`. |
| `Papers/arxiv_2206_13186.lean` | Umbrella re-exporting all modules of the formalization. |

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source
`Arxiv.tex` (`arXiv:2206.13186`, June 2022). Each item is backed
by a compiling counterexample in `Papers/arxiv_2206_13186/ErrataCounterexamples.lean` and a
amended theorem in the main modules.

---

### 1. Note 3.2 (`\label{Naffine}`, `Arxiv.tex` lines 236–244): Swapped nodes in affine intercept

- **Printed claim**: For `u_{k, i_k}(x) = a_{k, i_k} x + b_{k, i_k}`, the intercept is written as
  `b_{k, i_k} = (x_{k, i_k} x_{k, M_k} - x_{k, i_k - 1} x_{k, 0}) / (x_{k, M_k} - x_{k, 0})` for
  odd `i_k`, and with `x_{k, i_k - 1}` and `x_{k, i_k}` swapped for even `i_k`, asserting that
  `u_{k, i_k}` satisfies Equation (3.1).
- **Details**: On `[x_{k, 0}, x_{k, M_k}] = [0, 1]`, the printed formula gives
  `b_{k, i_k} = x_{k, i_k}` for odd `i_k`, yielding `u_{k, i_k}(0) = x_{k, i_k} ≠ x_{k, i_k - 1}`
  and `u_{k, i_k}(1) = 2 x_{k, i_k} - x_{k, i_k - 1} ∉ [x_{k, i_k - 1}, x_{k, i_k}]`.
- **Counterexample**: `erratum_1_note_3_2_counterexample` (`M = 2`, uniform partition
  `{0, 1/2, 1}`, odd 1-based `i_k = 1`).
- **Formalization**: Swap `x_{k, i_k}` and `x_{k, i_k - 1}` in `b_{k, i_k}` (so `b_{k, i_k} = x_{k, i_k - 1}`
  for odd `i_k` and `b_{k, i_k} = x_{k, i_k}` for even `i_k`, with `M_k ≥ 2`), formalized in
  `affineIntercept`, `affineMap`, and `affineContractionMap`.

---

### 2. Section 3.2, Equation (3.5) (`\label{alphafrac}`, `Arxiv.tex` lines 273–279): Scaling argument misprint

- **Printed claim**: Substituting `u_i^{-1}(x)` into Equation (3.4),
  `ℋ_i(y, z) = f(u_i(y)) + α(u_i(y))(z - s(y))`, is written as
  `f^α(x) = f(x) + α(u_i^{-1}(x)) [f^α(u_i^{-1}(x)) - s(u_i^{-1}(x))]`.
- **Details**: Since `u_i(u_i^{-1}(x)) = x`, evaluating `ℋ_i` at `y = u_i^{-1}(x)` produces
  `α(x)` rather than `α(u_i^{-1}(x))`. (The paper itself uses `α(u_i(y))` / `α(x)` in
  Lemma 4.6, Theorem 4.9, and Section 4.1.) For non-constant `α`, the printed Equation (3.5)
  disagrees with the fixed point of `ℋ_i`.
- **Counterexample**: `erratum_2_eq_3_5_counterexample` (`q = 1`, `M = 2`, `f(x) = x(1 - x)`,
  `α(x) = x / 2`, `s = 0`, evaluated at `x = 1 / 4`).
- **Formalization**: Replace `α(u_i^{-1}(x))` by `α(x)`, proved in `AlphaFractalData.alphaFractal_selfRef`.

---

### 3. Lemma 4.6 (`\label{lemma3}`, `Arxiv.tex` lines 343–353): Reversed grid ordering and `‖f‖_∞` vs. `‖f^α‖_∞`

- **Printed claim**: Assuming `M_q < ⋯ < M_1`, the lemma bounds
  `Osc_{F_{i_m}}[G_{i_1…i_{m-1}}]` using `1 / M_1^{m σ}` and `K^* = K_α (‖f‖_∞ + ‖s‖_∞) + K_f`
  with `σ = min{σ_1, σ_2, σ_3}`.
- **Details**: Under `M_q < ⋯ < M_1`, the largest sub-cell side length is `1 / M_q`, not
  `1 / M_1`, so `max_k (1 / M_k^σ) = 1 / M_q^σ > 1 / M_1^σ`. Additionally, the proof (line 380)
  requires `‖f^α‖_∞` rather than `‖f‖_∞` in `K^*`, and downgrading `σ_k > σ` on `I^q` (`q ≥ 2`,
  diameter `√q > 1`) contributes a factor `q^{(σ_k - σ) / 2}`.
- **Counterexample**: `erratum_3_lemma_4_6_counterexample` (`q = 2`, `M_1 = 100 > M_2 = 2`,
  `f(x_1, x_2) = x_2`, `s = f`, `α = 0`, `σ_k = 1`, strictly positive Hölder constants
  `K_f = K_α = K_s = 1`, `K^* = 3`, `m = 1`: LHS `= 1/2 > 3 √2 / 100 =` RHS).
- **Formalization**: Use `M_min ≤ M_k` for all `k` (equivalently `M_1 ≤ ⋯ ≤ M_q`) and
  `K^* = K_α (‖f^α‖_∞ + ‖s‖_∞) + K_f` on a common Hölder exponent `σ` (with explicit diameter
  downgrade for `σ_k ≥ σ`), proved in `lemma_4_6_osc_step` and `lemma_4_6_osc_step_multi_exponent`.

---

### 4. Theorem 4.7 (`\label{Th4.10}`, `Arxiv.tex` lines 393–404): Unequal-grid box dimension bounds

- **Printed claim**: Without equalizing `M_1, …, M_q, M`, the theorem asserts for `α_min > 1 / M_1^σ`
  that `q ≤ dim_H(𝒢(f^α)) ≤ … ≤ 1 + log(γ̄) / log M` (part (i)), and for `α_max ≤ 1 / M_1^σ`
  that `upperBoxDim(𝒢(f^α)) ≤ q + 1 - σ` (part (iii)).
- **Details**:
  1. In part (i), the proof (lines 454–455) drops the `2 M^{m q}` term when taking the limit
     superior; for `q = 2`, `M_1 = 2, M_2 = 3, M = 4`, `σ = 1`, `α ≡ 3/5`, `γ̄ = 18/5 < 4`, so
     `1 + log(γ̄) / log M < 2 = q ≤ dim_H(𝒢(f^α))`.
  2. In part (iii), when `M_1 < M_2`, constraining `α_max ≤ 1 / M_1^σ` does not constrain
     oscillations along the finer `M_2`-direction; for `q = 2`, `M_1 = 2, M_2 = 10`, `σ = 1`,
     `f(x_1, x_2) = min(x_2, 1 - x_2)`, `s = 0`, `α ≡ 1/2`, the graph satisfies
     `upperBoxDim(𝒢(f^α)) > 2 = q + 1 - σ`.
  (In addition, the proof of Theorem 4.9 at line 503 writes `[T_f g]_σ = max_i [T_f g|_{D_i}]_σ`,
  which does not hold for `σ < 1`, though the statement of Theorem 4.9 itself is valid and is
  proved in `HolderAndRestrictions.lean` by a level-`m` axis-aligned splitting argument.)
- **Counterexamples**: `erratum_4a_theorem_4_7_i_counterexample` and
  `erratum_4b_theorem_4_7_iii_counterexample`.
- **Formalization**: On a uniform grid `M_1 = ⋯ = M_q = M ≥ 2` with `0 < σ ≤ 1`, all three printed
  bounds hold verbatim (`theorem_4_7_uniform_part_i`, `theorem_4_7_uniform_part_ii`,
  `theorem_4_7_uniform_part_iii`). For general unequal grids `2 ≤ M_min ≤ M_k ≤ M_v` with
  `0 < σ ≤ 1`, the sharp bounds are `max(q, q + 1 + log(γ̄ / ∏ M_k) / log M_v)`,
  `q + 1 + log(α_max) / log M_v`, and `q + 1 - σ log(M_min) / log(M_v)`
  (`theorem_4_7_general_part_i`, `theorem_4_7_general_part_ii`, `theorem_4_7_general_part_iii`).

---

### 5. Theorem 5.2 (`\label{Thm5.2}`, `Arxiv.tex` lines 638–713): Even-index negative slopes in fractional integrals

- **Printed claim**: The self-referential equation for the mixed Riemann–Liouville fractional
  integral `𝔍^{(β_1, …, β_q)} 𝒜` with real-valued map
  `F̂_{i_1…i_q}(x, z) = δ a_{q, i_q}^{β_q} ⋯ a_{1, i_1}^{β_1} z + B̂_{i_1…i_q}(x)` is stated for
  all cells `(i_1, …, i_q)` of the alternating affine IFS from Section 3.1 / Note 3.2 and all
  `β_1, …, β_q > 0`.
- **Details**: For any even 1-based index `i_k`, the alternating contraction `u_{k, i_k}` has
  negative slope `a_{k, i_k} = -(x_{k, i_k} - x_{k, i_k - 1}) < 0` and reverses orientation so
  `u_{k, i_k}(0) = x_{k, i_k} > u_{k, i_k}(x_k)` for `x_k > 0`. Consequently, for non-integer
  `β_k > 0` (such as `β_k = 1 / 2`), neither `a_{k, i_k}^{β_k}` nor the integrand factor
  `(u_{k, i_k}(x_k) - t_k)^{β_k - 1}` for `t_k ∈ (u_{k, i_k}(x_k), u_{k, i_k}(0))` is real-valued.
- **Counterexample**: `erratum_5_theorem_5_2_even_index_domain_obstruction` (`M = 2`, even 1-based
  `i_1 = 2`, showing `a_{1, 2} = -1/2 < 0` has no real square root and `u_{1, 2}(1/2) - t < 0` on
  `(u_{1, 2}(1/2), u_{1, 2}(0)) = (3/4, 1)`).
- **Formalization**: The identity holds for all `β_1, …, β_q > 0` whenever every coordinate map has
  positive slope `a_{k, i_k} > 0` and `0 ≤ u_{k, i_k}(0)` — in particular, for every all-odd
  multi-index in the alternating affine IFS (`theorem_5_2_mixedRL_mapBox`,
  `theorem_5_2_mixedRL_selfRef`) and for every cell of an order-preserving affine IFS
  (`mixedRLIntegral_comp_posAffine`). Moreover, in one dimension (`q = 1`) at positive integer
  orders `β ∈ ℕ_+`, the polynomial identity holds for both odd and even indices
  (`theorem_5_2_mixedRL_nat_orders_all_indices`).

## Source & Attribution

- **Title**: *Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions*
- **Author(s)**: Vishal Agrawal, Megha Pandey, Tanmoy Som
- **Copyright**: Copyright © 2022 Vishal Agrawal, Megha Pandey, Tanmoy Som (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13186 (`arXiv:2206.13186v1`); arXiv math.FA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
