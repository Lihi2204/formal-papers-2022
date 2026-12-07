# Formalization of arXiv:2207.00504

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The closest vector problem and the zero-temperature p-spin landscape for lossy compression* by Alfredo Braunstein, Louise Budzynski, Stefano Crotti, and Federico Ricci-Tersenghi (`arXiv:2207.00504v2`, DOI: `10.1103/PhysRevE.106.054101`).

All declarations live in `namespace Papers.arxiv_2207_00504`, re-exported through `Papers/arxiv_2207_00504.lean`, and are proved on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `Matrix.checkedBy`, `CodingTheory.TannerGraph`, `hammingDist`, `ProbabilityTheory.DiscreteFactorGraph`).

## Source & Attribution

- **Title**: *The closest vector problem and the zero-temperature p-spin landscape for lossy compression*
- **Author(s)**: Alfredo Braunstein, Louise Budzynski, Stefano Crotti, Federico Ricci-Tersenghi
- **Copyright**: Copyright © 2022 Alfredo Braunstein, Louise Budzynski, Stefano Crotti, Federico Ricci-Tersenghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00504 (`arXiv:2207.00504v2`); DOI: https://doi.org/10.1103/PhysRevE.106.054101; arXiv cond-mat.dis-nn (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Paper Section(s) | Summary |
| --- | --- | --- |
| `Papers/arxiv_2207_00504.lean` | All | Public umbrella re-exporting all 19 modules |
| `Model.lean` | §I.1, §II.1–II.2, §III.1, §IV, App. D | Bit/spin map, Hamming distortion, XORSAT energy, hard & soft-`J` Gibbs measures (`J → ∞` limit), degree-profile rates, binary entropy, planted-source bound |
| `AlgorithmicEnsemble.lean` | §II.2, §II.5–II.7 | Uniform source moments, random graph ensemble `G_n(Λ, P)`, bipartite configuration model, locally tree-like neighborhoods, BP decimation, Max-Sum reinforcement, Survey Propagation domains & updates |
| `SparseBasisEquiv.lean` | §I.3, App. C.5 | Equivalence between existence of a `k`-sparse basis and `k`-step path-connectedness of binary linear codes; `1`-reduction check deletion |
| `BeliefPropagation.lean` | §II.3 | Finite-`β` Belief Propagation equations, marginals, Bethe free energy, average internal energy, and exactness on tree Tanner graphs |
| `MaxSumLimit.lean` | §II.4 | Zero-temperature (`β → ∞`) limit from BP to Max-Sum, integrality on acyclic graphs, and sharp soft-`J` message cutoff bounds |
| `BetheEnergy.lean` | §II.4 | Hard-constraint and soft-`J` Bethe minimal energies, `β → ∞` convergence of Bethe free energy, and uniqueness of Max-Sum fixed points on acyclic graphs |
| `BetheEnergyExactness.lean` | §II.4 | Tree exactness of Max-Sum beliefs and hard/soft Bethe minimal energies, with counterexamples to literal sign formulas |
| `Deg2MaxSum.lean` | §III.2 (`fig:ct`) | Computation trees and alternating-flip decomposition on cycle codes (`vnDegree ≤ 2`) |
| `Deg2MaxSumExactness.lean` | §III.2 (`fig:ct`) | Exactness of non-vanishing Max-Sum fixed points on cycle codes, vanishing-belief counterexample, and worked Figure `fig:ct` example |
| `GreedyOptimal.lean` | §III.3 | Residual negative-cycle optimality characterization and exact termination of the Greedy Optimal (GO) algorithm on cycle codes |
| `CavityMethodRS.lean` | App. B.1 | Residual degree distributions, finite-temperature RS cavity fixed-point equations, free energy, internal energy, and nontrivial `β = 0` fixed point |
| `CavityMethod1RSB.lean` | App. B.1 | Finite-temperature 1RSB Legendre complexity, population updates, potential, free energy, and Dirac RS lift |
| `CavityMethod1RSBXOne.lean` | App. B.1, §V.2 | `x = 1` finite-temperature 1RSB simplifications, overlap definitions, universal `q₀ ≤ q₁` inequality, and strict counterexample to `q₀ > q₁` |
| `CavityMethodZeroTRS.lean` | App. B.2 | Zero-temperature RS distributional cavity equations, Bethe energy, distortion, and `(2, 2)`-regular witness |
| `CavityMethodZeroT1RSB.lean` | App. B.2 | Zero-temperature 1RSB Legendre potential, convexity, derivative attainment, and population-level updates |
| `CavityMethodZeroT1RSBThermo.lean` | App. B.2, §V.1 | Zero-temperature 1RSB thermodynamic identity `dΦ/dy = -U_{int}`, RS collapse, Section V.1 Parisi-parameter admissibility, and counterexamples |
| `SparseBasisLR.lean` | App. C.1–C.4 | Depth-ordered Leaf Removal basis `(I | U')`, row-operation trees `B_t`, symmetric-difference support formula, and shortest-path weight bound |
| `SparseBasisMP.lean` | App. C.4 | Non-backtracking leaf walks and convergence of the Montanari–Semerjian minimal-rearrangement message-passing recursion |
| `GFqExtension.lean` | App. A | `GF(2^k)` binary Hamming distance, bit-packing equivalence, `GF(q)` Max-Sum equations, and exactness on trees |

*Scope note on numerical sections:* Sections III.1, IV, V, and Appendix D contain numerical population-dynamics, exact-enumeration, and message-passing simulation plots (`fig:deg2`, `fig:deg2-highrate`, `fig:cavity-predictions-deg123-yopt`, `fig:bp_dec`, `fig:exact_enum`, `fig:y_study`, `fig:entropic-dyn-transition`, `fig:gfq_MS_RS`, `fig:rearrangement_hist`, `fig:planted`). All analytical definitions, rate formulas, cavity equations, admissibility conditions, and theoretical bounds appearing in those sections are formalized; empirical simulation curves themselves are not mathematical theorems.

## Formalization Notes

During formalization of `arXiv:2207.00504v2`, several minor algebraic or hypothesis discrepancies in compiled equations were identified, verified by explicit counterexamples under standard Lean axioms, and paired with their sharp repaired statements and full downstream proofs:

1. **Missing block-length factor `n` in XORSAT energy (`sections/definitions.tex:38`)**: The text writes `E(σ) = 2 d_H(x, y) - 1` instead of `E(σ) = n (2 d_H(x, y) - 1)` for normalized distortion `d_H(x, y) = hammingDist x y / n`. Disproved literally by `Papers.arxiv_2207_00504.exists_xorsatEnergy_ne_two_mul_distortion_sub_one`; exact identity proved in `xorsatEnergy_spinOfBit_eq_card_mul` and `xorsatEnergy_spinOfBit_div_card`.
2. **Design rate denominator (`sections/definitions.tex:64`)**: The text writes `R = (n - m) / m` instead of `(n - m) / n`. Disproved by `Papers.arxiv_2207_00504.exists_designRate_ne_sub_div_m`.
3. **Max-Sum belief scaling and sign (`sections/definitions.tex:139`, `sections/cavity_method_results.tex:34`)**: The text states `h_i = E_i^{min}(+) - E_i^{min}(-)` whereas the `β → ∞` limit of BP marginals gives `h_i = (E_i^{min}(-) - E_i^{min}(+)) / 2`. Disproved literally by `Papers.arxiv_2207_00504.exists_maxSumBelief_ne_minEnergy_sub`; exact tree identity proved in `maxSumBelief_eq_fiberMin_sub_div_two_of_isTree`.
4. **Soft-`J` variable-to-factor message bound (`sections/definitions.tex:142`)**: The text writes `h_{i→a} ∈ [-1 - J (d_max - 1), 1 + J (d_max + 1)]`, whose upper endpoint exceeds the symmetric bound over `d_max - 1` incoming checks; the sharp bound is `|h_{i→a}| ≤ 1 + J (d_max - 1)` (proved in `softMS_var_abs_le`, with sharpness witnessed by `Papers.arxiv_2207_00504.exists_softMS_var_sharp_bound` and strict comparison to `1 + J (d_max + 1)` in `softMS_var_lt_paper_bound`).
5. **Sign conventions in hard and soft Bethe minimal energy (`sections/definitions.tex:154,158,166`)**: The text writes `+ ∑ E_{ia}` and `Θ(+∏ h_{i→a})` rather than `- ∑ E_{ia}` and `Θ(-∏ h_{i→a})` (matching the `β → ∞` limit of `sections/definitions.tex:96` and `sections/cavity_method_equations.tex:264`). Literal formulas are refuted on a 2-variable, 1-factor tree by `Papers.arxiv_2207_00504.exists_literalBetheEnergy_ne_minEnergy` and `Papers.arxiv_2207_00504.exists_literalSoftBetheEnergy_ne_minEnergy`; exactness of the repaired formulas on trees is proved in `betheEnergy_eq_minEnergy_of_isTree` and `softBetheEnergy_eq_minEnergy_of_isTree`.
6. **Non-vanishing belief and check-degree hypotheses in cycle-code Max-Sum exactness (`sections/deg2_results.tex:98-99`)**: The claim omits the explicit non-vanishing belief hypothesis `∀ i, h_i ≠ 0` (already tacitly used in `(89)-(93)` where `g_i` branches on `h_i > 0` vs. `h_i < 0`) and `∀ a, 2 ≤ checkDegree a`. On a 4-variable, 2-factor cycle code with a unique optimal codeword, `Papers.arxiv_2207_00504.exists_msFixedPoint_zero_belief_disagree` constructs a finite Max-Sum fixed point whose beliefs vanish on 3 variables and whose rounded configuration disagrees with the unique optimum. Under `∀ i, maxSumBelief ... i ≠ 0` and `∀ a, 2 ≤ checkDegree a`, exactness is proved in `msFixedPoint_decision_eq_optimal`, `msFixedPoint_decision_eq_optimal_hammingDist`, and `msFixedPoint_decision_eq_optimal_distortion`.
7. **Residual degree vs. excess degree index shift (`sections/cavity_method_equations.tex:37,248`)**: The recursive cavity equations require the excess-degree distribution `excessDegreeResidual` shifted by 1 from the endpoint degree distribution `endDegreeResidual` (distinguished in `Papers.arxiv_2207_00504.exists_endDegreeResidual_ne_excessDegreeResidual` and `Papers.arxiv_2207_00504.exists_literalEq248_ne_zeroTRSVarMap`).
8. **Overlap inequality direction (`sections/cavity_method_equations.tex:204`)**: Appendix B.1 writes `q_0 > q_1` in the 1RSB phase, reversing Jensen's inequality `q_0 ≤ q_1` (whereas Section V.2, `sections/cavity_method_results.tex:67`, correctly states `q_1 - q_0 > 0`). Proved universally as `overlapQ0_le_overlapQ1`, with strict bimodal witness `Papers.arxiv_2207_00504.exists_strict_overlap_disproving_eq204` (`q_0 = 0 < 1/4 = q_1`).
9. **Zero-temperature RS factor boundary clipping (`sections/cavity_method_equations.tex:254`)**: At the boundary `u = J`, subtracting the strict-tail term drops the clipped mass; refuted at `u = J = 1` by `Papers.arxiv_2207_00504.exists_literalEq254_ne_zeroTRSFactorMap`.
10. **Zero-temperature 1RSB distortion, edge potential sign, and edge internal energy denominator (`sections/cavity_method_results.tex:27`, `sections/cavity_method_equations.tex:325,342`)**:
    - `sections/cavity_method_results.tex:27` writes `D_{int}(y) = 2 U_{int}(y) - 1` instead of `(1 + U_{int}(y)) / 2` (refuted by `Papers.arxiv_2207_00504.exists_literalEq27_ne_zeroTInternalDistortion`).
    - `sections/cavity_method_equations.tex:325` writes `+y E_{ia}` in `\phi_{e,ia}`, giving nonzero complexity `-16 / 9` on a Dirac RS lift (refuted by `Papers.arxiv_2207_00504.exists_literalEq325_ne_zeroComplexity_diracLift`).
    - `sections/cavity_method_equations.tex:342` omits `\sum_{h,u}` in the denominator of `U_{ia}` and flips the sign of `y E_{ia}` (refuted by `Papers.arxiv_2207_00504.exists_literalEq342_ne_uZeroTEdge`).
    - With these repairs, `hasDerivAt_phiZeroT1RSB` establishes `dΦ/dy = -U_{int}` and Dirac RS collapse gives `Σ_e = 0`.
