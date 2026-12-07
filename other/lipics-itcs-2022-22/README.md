# Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck Problem

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.22`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vijay Bhattiprolu, Euiwoong Lee, and Madhur Tulsiani,
*"Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck Problem"*
(LIPIcs ITCS 2022), establishing unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) that there exists an explicit constant `ε₀ ∈ (0, 1)` such that
approximating the Grothendieck matrix norm `‖A‖_{ℓ_∞ → ℓ_1}` on rational matrices within a factor of
`π / 2 + ε₀` is `NP`-hard on multi-tape Turing machines
(`Papers.lipics_itcs_2022_22.grothendieck_inapprox_npHard`).

## Source & Attribution

- **Title**: *Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck Problem*
- **Author(s)**: Vijay Bhattiprolu, Euiwoong Lee, and Madhur Tulsiani
- **Copyright**: Copyright © Vijay Bhattiprolu, Euiwoong Lee, and Madhur Tulsiani (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-22`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions and theorems live in `namespace Papers.lipics_itcs_2022_22` and are exported via
`Papers/lipics_itcs_2022_22.lean`. The formalization reuses `Mathlib`, `Cslib`, and `CslibFrontier`
primitives for multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`),
promise-problem `NP`-hardness (`Cslib.Complexity.PromiseProblem.NPHard`), exact rational Bareiss
linear algebra (`Cslib.LinearAlgebra.ratKernelBasis`, `ratSolve`), Boolean Fourier analysis
(`Cslib.BitString.fourierCoeff`, `levelWeight`, `noiseStability`), and PCP hardness.

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Norms.lean` | §2.1 | `ellPNorm`, `opNormPQ`, `grothendieckNorm`, `grothendieckNorm_transpose`, `GapGrothendieckRatio` |
| `FourierHilbert.lean` | §2.2–2.3 | `fourierOp`, `linearFourier`, `linearFourierAdj`, `innerHE`, `innerHF1`, `innerConcatHE`, `innerConcatHF1` |
| `BerryEsseen.lean` | §2.6 (Thm. 2.10) | `berryEsseen_rademacher` (proved via Stein's method) |
| `GaussianNoiseIntegrand.lean` | §2.6 | `sgn`, `gaussNoiseIntegrand`, Gaussian integral bounds |
| `LTFNoiseStability.lean` | §2.6 (Thm. 2.11) | `ltf`, `ltf_noiseStability_abs_sub_le`, `ltf_levelWeight_one_le`, `shiftedLTF_levelWeight_one_le` |
| `PerturbedLTF.lean` | §2.6 (Lem. 2.12) | `perturbedLTF_disagreement_le`, `perturbedLTF_levelWeight_one_le` |
| `LTFAnalysis.lean` | §2.6 (Lem. 2.13) | `halfspace_inter_invariance_le`, `lemma_2_13_literal_counterexample`, `regularLTF_disagreement_le` |
| `SmoothLabelCoverDefs.lean` | §2.4 | `SmoothLabelCover`, `SmoothLabelCover.IsValid`, `SmoothLabelCover.opt` |
| `SmoothLabelCoverStage1.lean` – `SmoothLabelCover.lean` | §2.4 (Thm. 2.7) | `smoothLabelCoverReduction`, `isPolyTime_smoothLabelCoverReduction`, `smoothLabelCover_hardness` |
| `ConsistencySubspace.lean` | §2.5 (Lem. 2.8, Thm. 2.9) | `consistencySubspace`, `consistencyProj`, `consistencyProj_influential_card_le`, `consistencyProj_norm_le` |
| `ConsistencyCounterexample.lean` | §2.5 (Lem. 2.8) | `lemma_2_8_literal_counterexample` |
| `Reduction.lean` | §3.1 (Eq. 5) | `davieReedsOp`, `grothendieckMatrix`, `ratTableGrothendieckNorm_grothendieckMatrix`, `isPolyTime_grothendieckMatrix` |
| `Hardness.lean` | §3.2–3.3 (Lem. 3.2–3.3, Thm. 3.4) | `davieReeds_goodVertices_lower_bound`, `davieReeds_maximizer_inner_ge`, `davieReeds_completeness`, `davieReeds_soundness`, `grothendieck_inapprox_npHard`, `grothendieck_hardness_nonvacuous` |

## Formalization Notes

During formal verification of the source text (`paper.md`,
LIPIcs ITCS 2022), two quantitative statements required sharpening to hold unconditionally; both
adjustments preserve the full proof architecture and headline theorem (Theorem 3.4):

1. **Smoothness dependence on `T` in Lemma 2.8 and Theorem 2.9 (Section 2.5)**:
   The source states Lemma 2.8 and Theorem 2.9 for a `T`-to-1 smooth Label Cover instance under
   smoothness `J ≥ C · T / ξ` (linear in `T`). Under this linear hypothesis alone, for every
   constant `C > 1` and every hidden factor `K > 0`, there exists a valid `T`-to-1 smooth Label
   Cover instance satisfying regularity, connectedness, `J`-smoothness with `J ≥ C · T / ξ`, weak
   expansion, and `OPT ≤ ξ`, together with a `±1`-valued dictator function `f` for which every
   vertex violates the bounded-influence conclusion of Lemma 2.8. This is formally verified under
   standard Lean axioms in `Papers.lipics_itcs_2022_22.lemma_2_8_literal_counterexample`.
   Strengthening the smoothness hypothesis to `J ≥ 2 · T⁴ / ξ` (which remains directly supplied by
   Theorem 2.7 because the fiber bound `D = D(ξ)` is independent of `J`) repairs Lemma 2.8
   (`Papers.lipics_itcs_2022_22.consistencySubspace_influential_card_le`,
   `Papers.lipics_itcs_2022_22.consistencyProj_influential_card_le`), Theorem 2.9
   (`Papers.lipics_itcs_2022_22.consistencyProj_norm_le_explicit`,
   `Papers.lipics_itcs_2022_22.consistencyProj_norm_le`), and all downstream Section 3 results.

2. **Leading constant in Lemma 2.13 and corresponding constants/sign in Lemma 3.3 (Sections 2.6
   and 3.3)**:
   In Lemma 2.13, the source states `Pr[sgn(⟨a, x⟩) ≠ sgn(⟨b, x⟩)] ≤ 4√2 · ‖a - b‖_{ℓ_2} + O(ε^{1/6})`
   for vectors with `‖a‖_{ℓ_2}, ‖b‖_{ℓ_2} ≥ 1 / (4π)` and `‖a‖_{ℓ_∞}, ‖b‖_{ℓ_∞} ≤ ε`. For antipodal
   regular vectors `a = -b` of norm `1 / (4π)`, the disagreement probability is `1`, whereas
   `4√2 · ‖a - b‖_{ℓ_2} = 2√2 / π < 0.901 < 1`; this is formalized under standard Lean axioms in
   `Papers.lipics_itcs_2022_22.lemma_2_13_literal_counterexample`. Replacing `4√2` by `2π` yields
   the sharp bound proved in `Papers.lipics_itcs_2022_22.regularLTF_disagreement_le`
   (`≤ 2π · ‖a - b‖_{ℓ_2} + 45 · ε^{1/6}`). Propagating this constant into Lemma 3.3—along with the
   factor of `2` in `⟨f_v, g_v⟩ = 1 - 2 Pr[f_v ≠ g_v]`, the `O(λ)` disagreement term from Lemma 2.12
   Part 1, and a minus sign on the `O(ξ^c)` error term (printed as `+ ξ^{c_2}` in the source)—gives
   the verified bound in `Papers.lipics_itcs_2022_22.davieReeds_maximizer_inner_ge`, from which
   `Papers.lipics_itcs_2022_22.davieReeds_soundness` and headline Theorem 3.4
   (`Papers.lipics_itcs_2022_22.grothendieck_inapprox_npHard`, with explicit `ε₀ = 1 / 2000000` at
   `λ = 1 / 160000`) follow directly.
