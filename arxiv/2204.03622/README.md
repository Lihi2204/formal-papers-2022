# Formalization of `arXiv:2204.03622v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries of:

> Manuj Verma, Amit Priyadarshi, and Saurabh Verma,
> *"Fractal dimension for a class of complex-valued fractal interpolation functions"*,
> `arXiv:2204.03622v1` (2022).

All declarations in `Papers/arxiv_2204_03622/*.lean` are placed inside `namespace Papers.arxiv_2204_03622` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Notes

- **Scope**: Formalizes all compiled results in `main.tex` (Sections 2.1–2.3 and Section 3, Lemma 3.1 through Theorem 3.13 and Remark 3.14, including Remark 3.6 on Peano's space-filling curve together with Hilbert's curve) together with explicit non-vacuity witnesses on concrete domain objects.
- **Formalization notes**: Four minor mathematical discrepancies in `arXiv:2204.03622v1` (`main.tex`, Equation `(2.2)`, Lemma 3.4, and Theorem 3.11) are documented in `## Formalization Notes` with compiling formal counterexamples and amended statements.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`GraphDimension.lean`](Papers/arxiv_2204_03622/GraphDimension.lean) | Sec. 2; Sec. 3, Lemmas 3.1, 3.4, 3.5; Props. 3.2, 3.3 | `Metric.HasBoxDim`, `Metric.diamCoverNumber`, `LipschitzOnWith.upperBoxDim_image_le`, `BiLipschitzOnWith.dimH_image`, `Metric.biLipschitzWith_toLp_prod`, `Metric.dimH_Icc_eq_one`, `Metric.one_le_dimH_graphOn_Icc`, `Complex.exists_holderOnWith_iff_re_and_im`, `HolderOnWith.upperBoxDim_graphOn_Icc_le`, `Complex.max_dimH_graphOn_le`, `Complex.dimH_graphOn_eq_of_lipschitzOnWith`, `Complex.dimensions_graphOn_eq_of_lipschitzOnWith`, `Complex.dimH_graphOn_eq_prod` |
| [`LacunarySeries.lean`](Papers/arxiv_2204_03622/LacunarySeries.lean) | Auxiliary `1/2`-Hölder curves | `Real.lacunaryHalfHolder`, `Real.holderWith_lacunaryHalfHolder`, `Real.exists_lower_oscillation_lacunaryHalfHolder`, `Real.altLacunaryOne`, `Real.altLacunaryTwo` |
| [`PeanoCurve.lean`](Papers/arxiv_2204_03622/PeanoCurve.lean) | Sec. 3, Remark 3.6 | `Real.peanoFst`, `Real.peanoSnd`, `Real.dimensions_graphOn_peanoFst`, `Real.dimensions_graphOn_peanoSnd`, `Complex.peanoPairCurve`, `Complex.peanoComplexCurve`, `Complex.image_peanoPairCurve_Icc`, `Complex.exists_peano_halfHolder_remark` |
| [`OscillationDimension.lean`](Papers/arxiv_2204_03622/OscillationDimension.lean) | Sec. 3, Lemma 3.4 & Theorem 3.11 | `Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_lower_oscillation`, `Metric.hasBoxDim_graphOn_Icc_of_holder_and_lower_oscillation`, `Real.hasBoxDim_graphOn_lacunaryHalfHolder`, `Complex.not_hasBoxDim_graphOn_altLacunaryComplex`, `Complex.exists_not_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one`, `Complex.exists_not_all_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one` |
| [`AlphaFractal.lean`](Papers/arxiv_2204_03622/AlphaFractal.lean) | Sec. 2.2, 2.3; Sec. 3, Remark 3.6 | `Dynamics.IsFIFCompatible`, `Dynamics.complexFIF`, `Dynamics.IsAlphaFractalData`, `Dynamics.alphaFractal`, `Dynamics.alphaFractal_eq_on_subinterval`, `Dynamics.re_alphaFractal_eq_on_subinterval`, `Dynamics.im_alphaFractal_eq_on_subinterval`, `Dynamics.norm_alphaFractal_le_supBound`, `Complex.hilbertPairCurve`, `Complex.exists_halfHolder_complex_dimH_graphOn_ge_two`, `Complex.exists_halfHolder_complex_two_sub_lt_dimH_graphOn` |
| [`BiLipschitzIFS.lean`](Papers/arxiv_2204_03622/BiLipschitzIFS.lean) | Sec. 2.1, Theorem 2.1 | `Dynamics.SatisfiesMetricOSC`, `Dynamics.SatisfiesMetricSOSC`, `Dynamics.existsUnique_sum_rpow_eq_one`, `Dynamics.dimH_attractor_bounds_of_satisfiesMetricSOSC` |
| [`AlphaFractalDimension.lean`](Papers/arxiv_2204_03622/AlphaFractalDimension.lean) | Sec. 3, Theorem 3.7 | `Dynamics.dimH_graphOn_alphaFractal_bounds`, `Dynamics.exists_alphaFractal_biLipschitz_dimH_witness` |
| [`HolderDimension.lean`](Papers/arxiv_2204_03622/HolderDimension.lean) | Sec. 3, Theorem 3.10 | `Dynamics.holderSeminormOn`, `Dynamics.holderNormOn`, `Dynamics.alphaHolderSeminorm`, `Dynamics.alphaHolderNorm`, `Dynamics.minFifScaleCoeff`, `Dynamics.isAlphaFractalData_of_alphaHolderNorm_lt`, `Dynamics.alphaRBOperator`, `Dynamics.holderOnWith_alphaFractal_with_bound`, `Dynamics.holderOnWith_alphaFractal`, `Dynamics.holderOnWith_alphaFractal_of_alphaHolderNorm_lt` |
| [`HolderBoxDimension.lean`](Papers/arxiv_2204_03622/HolderBoxDimension.lean) | Sec. 3, Theorem 3.11 | `Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim`, `Dynamics.exists_alphaFractal_holder_boxDim_witness` |
| [`BoundedVariationDimension.lean`](Papers/arxiv_2204_03622/BoundedVariationDimension.lean) | Sec. 3, Definition 3.12, Theorem 3.13 & Remark 3.14 | `totalVariationIcc`, `bvNormIcc`, `BVFunctionIcc`, `Metric.dimH_and_hasBoxDim_graphOn_Icc_of_boundedVariationOn`, `Dynamics.boundedVariationOn_and_dim_alphaFractal`, `Dynamics.boundedVariationOn_and_dim_real_alphaFractal`, `Dynamics.exists_alphaFractal_bv_witness` |
| [`Counterexamples.lean`](Papers/arxiv_2204_03622/Counterexamples.lean) | Sec. 3, Theorem 3.11 formalization notes | `Dynamics.exists_alphaFractal_pointwise_oscillation_lowerBoxDim_eq_one`, `Dynamics.exists_alphaFractal_repaired_oscillation_not_hasBoxDim_complex` |

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of Manuj Verma, Amit Priyadarshi, and Saurabh Verma, *"Fractal dimension for a class of complex-valued fractal interpolation functions"* (`arXiv:2204.03622v1`, 2022), together with the formal counterexamples and amended statements proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Self-referential domain quantifier in Equation (2.2)

- **Source location**: `main.tex`, Section 2.3, Equation `(2.2)` (line 214):
  $$f^{\alpha}(t) = f(t) + \alpha_k(P_k^{-1}(t))\cdot (f^{\alpha} - b)(P_k^{-1}(t)) \quad \forall t \in J,\ k \in T.$$
- **Note**: For a fixed subinterval index $k \in T = \{1, \dots, N-1\}$, $P_k : J \to J_k$ maps $J = [x_1, x_N]$ onto $J_k = [x_k, x_{k+1}]$, so the self-referential identity holds for $t \in J_k$ rather than for every $t \in J$. Outside $J_k$, $P_k^{-1}(t)$ lies outside $J$ and the right-hand side does not in general agree with $f^{\alpha}(t)$ (for instance, at an endpoint $x_m \notin J_k$ when $f^{\alpha} \neq f$ elsewhere on $J$). Compare the analogous FIF equation on line 191 and the local equations on lines 427 and 484 of `main.tex`, which all write $t \in J_k$.
- **Formalization**: `Papers.arxiv_2204_03622.Dynamics.alphaFractal_eq_on_subinterval` (together with `re_alphaFractal_eq_on_subinterval` and `im_alphaFractal_eq_on_subinterval` in `Papers/arxiv_2204_03622/AlphaFractal.lean`) restricts $t$ to the subinterval `Icc (x k.castSucc) (x k.succ)` ($= J_k$).

---

### 2. Domain mismatch (`[a, b]` vs. `[0, 1]`) in Lemma 3.4

- **Source location**: `main.tex`, Section 3, Lemma 3.4 (lines 296–301):
  *"Suppose $f: [a,b] \to \mathbb{C}$ is a continuous function and $g, h : [a,b] \to \mathbb{R}$ is real and imaginary part of $f$ respectively, that is, $f = g + i h$. If $h$ is a Lipschitz function on $[0,1]$, then $\dim_H(\mathrm{G}(g+ih)) = \dim_H(\mathrm{G}(g+h)) = \dim_H(\mathrm{G}(g,h)) = \dim_H(\mathrm{G}(g))$, ..."*
- **Note**: The first sentence defines $f, g, h$ on an arbitrary compact interval $[a, b]$, whereas the second sentence assumes $h$ is Lipschitz on $[0, 1]$ rather than on $[a, b]$. When $[a, b]$ is disjoint from $[0, 1]$ (e.g. $[a, b] = [2, 3]$), $h$ can vanish identically on $[0, 1]$ while oscillating strongly on $[2, 3]$ so that $\dim_H(\mathrm{G}(g + ih)) \neq \dim_H(\mathrm{G}(g))$. Compare Lemma 3.1 and Propositions 3.2–3.3 (`main.tex`, lines 231–291), which state the Lipschitz hypothesis on $[a, b]$.
- **Counterexample & Formalization**:
  - `Papers.arxiv_2204_03622.Complex.exists_not_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one` in `Papers/arxiv_2204_03622/OscillationDimension.lean` constructs continuous $g, h : \mathbb{R} \to \mathbb{R}$ with $h$ Lipschitz on $[0, 1]$ ($h|_{[0,1]} = 0$) and $g|_{[2,3]} = 0$, such that on $[a, b] = [2, 3]$ the upper box-counting dimensions $\overline{\dim}_B$ of $\mathrm{G}(g + ih)$, $\mathrm{G}(g + h)$, and $\mathrm{G}(g, h)$ equal $3/2$ while $\overline{\dim}_B(\mathrm{G}(g)) = 1$.
  - `Papers.arxiv_2204_03622.Complex.exists_not_all_dimensions_graphOn_eq_of_lipschitzOnWith_Icc_zero_one` in `Papers/arxiv_2204_03622/OscillationDimension.lean` (using `Real.peanoFst`) constructs continuous $g, h : \mathbb{R} \to \mathbb{R}$ with $h|_{[0,1]} = 0$ and $g|_{[2,3]} = 0$ such that on $[a, b] = [2, 3]$ all four fractal dimensions ($\dim_H$, $\underline{\dim}_B$, $\overline{\dim}_B$, $\dim_P$) of all three combined graphs $\mathrm{G}(g + ih)$, $\mathrm{G}(g + h)$, and $\mathrm{G}(g, h)$ equal $3/2 \neq 1$ while all four dimensions of $\mathrm{G}(g)$ equal $1$.
  - `Papers.arxiv_2204_03622.Complex.dimensions_graphOn_eq_of_lipschitzOnWith` in `Papers/arxiv_2204_03622/GraphDimension.lean` proves all twelve dimension equalities under `LipschitzOnWith K h (Icc a b)`.

---

### 3. Pointwise $|t_1 - t_2|^\sigma$ vs. uniform $\delta^\sigma$ lower oscillation in Theorem 3.11

- **Source location**: `main.tex`, Section 3, Theorem 3.11 (line 463):
  *"Also, consider constants $l_{f_i}, \delta_0 > 0$ such that for all $t_1 \in J$ and $\delta < \delta_0$, there exists $t_2 \in J$ with $|t_1 - t_2| \le \delta$ and $|f_i(t_1) - f_i(t_2)| \ge l_{f_i} |t_1 - t_2|^\sigma$ for $i \in \{1, 2\}$."*
- **Note**: Because $|t_1 - t_2|$ is only required to satisfy $|t_1 - t_2| \le \delta$ (rather than $|t_1 - t_2| \asymp \delta$), the inequality $|f_i(t_1) - f_i(t_2)| \ge l_{f_i}|t_1 - t_2|^\sigma$ allows $t_2$ to be chosen at a much smaller scale $|t_1 - t_2| \ll \delta$ where $f_i$ has an isolated jump, while remaining flat at scale $\delta$. In the proof of Theorem 3.11 (`main.tex`, lines 501–516), the lower bound $N_\delta(\mathrm{G}(f_1^\alpha)) \ge L c^{n(\sigma - 2)}$ requires Falconer's uniform scale bound $|f_i(t_1) - f_i(t_2)| \ge l_{f_i} \delta^\sigma$ at every scale $\delta \in (0, \delta_0)$. Under the literal $|t_1 - t_2|^\sigma$ condition, the lower box-counting dimension can drop to $1 < 2 - \sigma$.
- **Counterexample & Formalization**:
  - `Papers.arxiv_2204_03622.Dynamics.exists_alphaFractal_pointwise_oscillation_lowerBoxDim_eq_one` in `Papers/arxiv_2204_03622/Counterexamples.lean` constructs a non-trivial complex-valued $\alpha$-fractal function on $[0, 1]$ with $\sigma = 1/2$ satisfying every hypothesis of Theorem 3.11 with $|t_1 - t_2|^{1/2}$ lower oscillation, for which $\underline{\dim}_B(\mathrm{G}(f_1^\alpha)) = \underline{\dim}_B(\mathrm{G}(f_2^\alpha)) = \underline{\dim}_B(\mathrm{G}(f^\alpha)) = 1 < 3/2$.
  - `Papers.arxiv_2204_03622.Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim` in `Papers/arxiv_2204_03622/HolderBoxDimension.lean` proves the theorem using the uniform scale bound $l_{f_i} \delta^\sigma \le |f_i(t_1) - f_i(t_2)|$.

---

### 4. Existence of $\dim_B(\mathrm{G}(f^\alpha))$ in the final inequality of Theorem 3.11

- **Source location**: `main.tex`, Section 3, Theorem 3.11 (line 464):
  *"Moreover, $1 \le \dim_H(\mathrm{G}(f^\alpha)) \le \dim_B(\mathrm{G}(f^\alpha)) \ge 2 - \sigma$."*
- **Note**: Writing $\dim_B(\mathrm{G}(f^\alpha))$ presupposes that the lower and upper box-counting dimensions $\underline{\dim}_B(\mathrm{G}(f^\alpha))$ and $\overline{\dim}_B(\mathrm{G}(f^\alpha))$ are equal. Even when all hypotheses of Theorem 3.11 hold with the repaired uniform $\delta^\sigma$ oscillation condition on both components $f_1, f_2$, the real and imaginary parts can oscillate at alternating dyadic scale blocks so that $\underline{\dim}_B(\mathrm{G}(f^\alpha)) < \overline{\dim}_B(\mathrm{G}(f^\alpha))$ and the two-sided box dimension $\dim_B(\mathrm{G}(f^\alpha))$ does not exist.
- **Counterexample & Formalization**:
  - `Papers.arxiv_2204_03622.Dynamics.exists_alphaFractal_repaired_oscillation_not_hasBoxDim_complex` in `Papers/arxiv_2204_03622/Counterexamples.lean` constructs a non-trivial complex-valued $\alpha$-fractal function on $[0, 1]$ with $\sigma = 1/2$ satisfying all amended hypotheses of Theorem 3.11 (including uniform $\delta^{1/2}$ oscillation on both components), for which $\underline{\dim}_B(\mathrm{G}(f^\alpha)) = 3/2 < 27/16 \le \overline{\dim}_B(\mathrm{G}(f^\alpha))$, so `¬ ∃ s, Metric.HasBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) s`.
  - `Papers.arxiv_2204_03622.Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim` in `Papers/arxiv_2204_03622/HolderBoxDimension.lean` proves the unconditional inequalities `1 ≤ dimH (Set.graphOn (alphaFractal h) J)`, `dimH (Set.graphOn (alphaFractal h) J) ≤ Metric.lowerBoxDim (Set.graphOn (alphaFractal h) J)`, `ENNReal.ofReal (2 - σ) ≤ Metric.lowerBoxDim (Set.graphOn (alphaFractal h) J)`, and `ENNReal.ofReal (2 - σ) ≤ Metric.upperBoxDim (Set.graphOn (alphaFractal h) J)` alongside `1 ≤ dimH ≤ ENNReal.ofReal (2 - σ)` and exact `Metric.HasBoxDim` for the real and imaginary component graphs.

## Source & Attribution

- **Title**: Fractal dimension for a class of complex-valued fractal interpolation functions
- **Authors / Creators**: Manuj Verma, Amit Priyadarshi, and Saurabh Verma
- **Source**: `arXiv:2204.03622v1` (<https://arxiv.org/abs/2204.03622>), submitted 2022-04-07 (`math.DS`)
- **Copyright**: Copyright © 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>). As provided under Section 5 of the CC BY 4.0 Public License, the original material and this adaptation are provided on an "as-is" and "as-available" basis without warranties of any kind.
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translated from the original LaTeX preprint (`main.tex`), including formalization of definitions, theorem statements, proofs, and source discrepancy notes. No endorsement of this adaptation by the original authors is implied.
