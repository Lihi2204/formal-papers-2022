# Mirror Symmetry for Open $r$-Spin Invariants (`arXiv:2203.02423`)

Lean 4 formalization of *Mirror Symmetry for open $r$-spin invariants* by Mark Gross, Tyler L. Kelly, and Ran J. Tessler (`arXiv:2203.02423v1`).

## Overview & Scope

All formalizable definitions, propositions, lemmas, corollaries, examples, and main theorems in `arXiv:2203.02423v1` are formalized in namespace `Papers.arxiv_2203_02423` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Twisted de Rham state space (Section 2)**: Algebraic exterior derivative, wedge multiplication by $dW$, twisted differential $\delta = d + \hbar^{-1} dW \wedge -$, chain-complex property $\delta^2 = 0$, integration-by-parts relations, explicit Milnor-box basis $\{ \prod_{i=1}^n x_i^{a_i} \Omega \mid 0 \le a_i \le r_i - 2 \}$, and dimension $\prod_{i=1}^n (r_i - 1)$ (`Proposition 2.1`).
- **Oscillatory integrals, dual cycles, and flat coordinates (Sections 2 & 3)**: Steepest-descent ray integrals evaluated via Euler's Gamma function, dual cycles $\Xi_j^r$ and Kronecker-delta duality $\int_{\Xi_j^r} x^k e^{x^r/\hbar}\,dx = \delta_{jk}$ (`Example 2.3`), Gamma-function integration by parts (`Lemma 2.4`), product-cycle duality (`Eq. (2.10)`–`(2.11)`), formal power-series criteria for primitive forms and flat coordinates (`Definition 3.1`), and explicit computation for the quartic unfolding $W = x^4 + y_2 x^2 + y_1 x + y_0$ (`Example 3.3`).
- **Open $r$-spin selection rules and partition combinatorics (Section 4)**: Following Section 1 and Theorem 4.1 of the paper, primary genus-zero open $r$-spin correlators are defined by the closed-form expression of Buryak–Clader–Tessler (`BCT:II`, Theorem 1.2), from which we prove finiteness bounds (`Proposition 4.2`), twist conditions (`Lemma 4.3`), hereditary submultiset and partition additivity (`Corollary 4.4`), the orbit-stabilizer fiber identity (`Eq. (4.8)`), and the inductive vanishing of the partition polynomial for $l \ge 2$ (`Eq. (4.12)`–`(4.16)`).
- **Main Mirror Symmetry Theorem (Sections 1 & 4)**: Proof of `Theorem 1.1` and `Theorem 4.5`, showing that the open $r$-spin generating potential $W_{\mathbf{t}}$ satisfies $W_{\mathbf{t}} \equiv x^r + \sum_{a=0}^{r-2} t_a x^a \pmod{\mathcal{I}_2}$, admits $\Omega = dx$ as a primitive form, has flat coordinates $t_0, \dots, t_{r-2}$, and recovers the quartic flat-coordinate unfolding at $r = 4$.

## Module Map

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2203_02423.lean` | Re-exports all modules below |
| Sec. 2 (`Prop. 2.1`, `Eq. (2.5)`) | `Papers/arxiv_2203_02423/TwistedDeRham.lean` | `fermatPotential`, `twistedDiff`, `twistedDiff_comp_twistedDiff`, `TwistedDeRhamTop`, `twistedDeRham_ibp_vanish`, `twistedDeRham_ibp_reduce`, `hypercoh_for_fermat_basis`, `finrank_twistedDeRhamTop` |
| Sec. 2–3 (`Ex. 2.3`, `Lem. 2.4`, `Def. 3.1`, `Ex. 3.3`) | `Papers/arxiv_2203_02423/OscillatoryIntegrals.lean` | `IsArgBranch`, `rayOscIntegral_eq_gamma`, `dualCycleOscIntegral_monomial`, `dualCycleOscIntegral_pow_mul_add`, `dualCycleOscIntegral_pow_mul_add_gamma`, `prodDualCycleOscIntegral_monomial`, `IsPrimitiveForm1D`, `flatCoord1D`, `flatCoord1D_quarticPerturbY_zero`, `flatCoord1D_quarticPerturbT` |
| Sec. 4 (`Thm. 4.1`, `Prop. 4.2`, `Lem. 4.3`, `Cor. 4.4`, `Eq. (4.8)`) | `Papers/arxiv_2203_02423/OpenRSpinCombinatorics.lean` | `openRSpinSelection`, `openRSpinInvariant`, `openRSpinInvariant_ne_zero_bounds`, `openRSpinInvariant_finite_support`, `openRSpinInvariant_ne_zero_iff`, `combo_corollary_submultiset`, `combo_corollary_partition`, `card_fiber_inducedMultisetPart`, `sum_finpartition_eq_sum_multisetPart` |
| Sec. 4 (`Eq. (4.12)`–`(4.16)`) | `Papers/arxiv_2203_02423/PartitionPolynomialVanishing.lean` | `partContrib`, `partContribSum`, `partContribSum_two`, `totalDegree_partContribSum_le`, `mvPolynomial_eq_zero_of_totalDegree_lt_of_eval_zero`, `partContribSum_eval_last_zero`, `partContribSum_eq_zero` |
| Sec. 1 & 4 (`Eq. (1.3)`, `Eq. (4.4)`–`(4.7)`) | `Papers/arxiv_2203_02423/OpenRSpinPotential.lean` | `openRSpinPerturb`, `openRSpinPotential`, `openRSpinPotential_eq_full_sum`, `openRSpinPotentialPoly_mod_I1`, `openRSpinPotentialPoly_mod_I2`, `open_r_spin_primitive_form` |
| Sec. 1 & 4 (`Thm. 1.1`, `Thm. 4.5`, `r = 4`) | `Papers/arxiv_2203_02423/OpenMirrorSymmetry.lean` | `flatCoord1D_openRSpinPerturb_coeff_eq_zero`, `open_r_spin_flat_coordinates`, `open_r_spin_mirror_symmetry`, `openRSpinPerturb_four_eq_quarticPerturbT` |

## Formalization Notes

- **Lemma 2.4 (`dualCycleOscIntegral_pow_mul_add`, `dualCycleOscIntegral_pow_mul_add_gamma`)**: The paper states Lemma 2.4 for $r \in \mathbb{N}$ and $n \in \mathbb{Z}$, where $n < 0$ leaves the finite product $\prod_{i=1}^n (i - 1 + \frac{k+1}{r})$ undefined and $r < 2$ breaks the dual-cycle construction and division by $r$. In `Papers/arxiv_2203_02423/OscillatoryIntegrals.lean`, both forms of Lemma 2.4 are formalized for `n k : ℕ` under the standing hypothesis `2 ≤ r` (with an explicit branch choice `IsArgBranch ℏ theta` for $\arg \hbar$), which is the exact regime invoked in the proof of Theorem 4.5.
- **Explicit standing hypotheses**: Following standard conventions implicit in the paper, `Proposition 2.1` (`TwistedDeRham.lean`) records `1 ≤ n`, `ℏ ≠ 0`, and `∀ i, 1 ≤ r i`; `Proposition 4.2` (`OpenRSpinCombinatorics.lean`) records `2 ≤ r`; and `Corollary 4.4` (`combo_corollary_submultiset`, `combo_corollary_partition`) explicitly requires nonempty submultisets (`I' ≠ 0`) and nonempty partition parts (`∀ J ∈ parts, J ≠ 0`).

## Source & Attribution

- **Title**: *Mirror Symmetry for open r-spin invariants*
- **Author(s)**: Mark Gross, Tyler L. Kelly, Ran J. Tessler
- **Copyright**: Copyright © 2022 Mark Gross, Tyler L. Kelly, Ran J. Tessler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02423v1 (`arXiv:2203.02423v1`, submitted 2022-03-04); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
