# Formalization of *Root structures of polynomials with sparse exponents* (`arXiv:2204.05046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Reuben Wheeler's paper *"Root structures of polynomials with sparse exponents"* (`arXiv:2204.05046`) in Lean 4. Every definition, lemma, proposition, theorem, and structural remark in `main.tex` is formalized inside `namespace Papers.arxiv_2204_05046` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and solely under standard Lean axioms. For four local statements where the literal compiled formulation admits counterexamples (plus one typographical inequality reversal), we commit explicit counterexample theorems alongside the sharp repaired theorems and all downstream results (detailed in [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Root structures of polynomials with sparse exponents*
- **Author(s)**: Reuben Wheeler
- **Copyright**: Copyright © 2022 Reuben Wheeler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05046 (`arXiv:2204.05046v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared `PaperLib` Infrastructure

Four reusable, paper-independent harmonic analysis modules in `PaperLib/Analysis/HarmonicAnalysis/PhongStein/` establish the real and two-dimensional complex Phong–Stein / Wright polynomial oscillatory integral cluster bounds from first principles under standard Lean axioms:

- `PaperLib.Analysis.HarmonicAnalysis.PhongStein.PolynomialCluster` — van der Corput higher-derivative bounds, `MeasureTheory.phongSteinClusterRadius`, and the real polynomial cluster bound `MeasureTheory.norm_integral_exp_I_polynomial_le_cluster` (with improper-integral convergence `MeasureTheory.exists_improper_integral_exp_I_polynomial`).
- `PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexCutoff` — complex oscillatory phase `MeasureTheory.complexOscPhase`, scale-invariant $C^2$ bump norm `MeasureTheory.complexBumpNorm`, and smooth radial cluster cutoffs `MeasureTheory.complexClusterCutoff`.
- `PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexWirtingerBounds` — Wirtinger integration by parts on $\mathbb{C}$, planar polar tail estimates, and pointwise second-order integrand bounds.
- `PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexPolynomialCluster` — the two-dimensional complex Phong–Stein / Wright polynomial cluster bound `MeasureTheory.norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster`.

### Paper Modules (`Papers/arxiv_2204_05046/`)

Re-exported by `Papers/arxiv_2204_05046.lean`:

1. `SparsePolyDefs.lean` — signed elementary symmetric functions `esymmNeg`, sparse polynomials `sparsePoly` / `sparsePolyReal`, gap degrees `gapDeg` / `cumGapDeg`, critical index set `criticalIndexSet`, and reference heights `refHeight`.
2. `KowalskiWright.lean` — Theorem `thm:kowWri` (`kowalskiWright`) via Pellet's theorem and the four-regime model example of Section 4 (`modelPoly_regime_*`).
3. `TierStratification.lean` — Section 5 (`sec:strata`): cancellation comparability (`lem:cancComp`), tier regimes `IsTierRegime` (`def:tierDef`), tier indices (`def:distIndices`), existence of well-separated regimes (`exists_isTierRegime_of_growth`), and within-tier symmetric equations (`lem:symEqWithinTier`).
4. `SeriesExpansion.lean` — Section 7 (`sec:seriesExp`): highlighted-root identities (`lem:serHighlight`, `lem:serDistinguished`), recurrence relation (`lem:highlightToRecurrence`, `lem:recRelSol`), and explicit counterexamples + sharp repairs for the two local index/exponent statements.
5. `SingleTierClustering.lean` — Section 6 (`sec:strucInTier`) & Introduction `thm:tierStruc`: cluster matrix non-singularity (`det_clusterMatrix_ne_zero`), `singleTierStruc` (`thm:singleTierStruc`), `tierStrucGivenRegime` (`thm:tierStrucGivenRegime`), `tierStruc` / `tierStrucReal` (`thm:tierStruc`), and the sharp repeated-root example `tierSharpPoly_roots_ball_card`.
6. `HeightProcedure.lean` — Section 8 (`sec:heightEst`, Part 1): symmetric-function tier bounds, explicit greedy height estimation procedure `heightIdx` / `heightEst`, and tier alignment (`heightEstProcedure`, `heightEstProcedure_exists`, `lem:heightEstProcedure`).
7. `RefinedTierStructure.lean` — Section 8 (`sec:heightEst`, Part 2) & Introduction `thm:tierStrucFine`: refined large/small tier classification `tierRefined` (`prop:tierRefined`), refined root clustering `tierStrucFine` / `tierStrucFineReal` (`thm:tierStrucFine`), separated coefficient-ratio remark `separated_coeff_ratios_single_root_balls`, and unconditional non-vacuity witnesses.
8. `FactorizationError.lean` — Section 9 (`sec:nearFact`, Part 1): rough factors `roughFactor` and `roughFactorization` (`def:approxFactorisation`), factor root size comparability `factorRootSize_bounds` (`lem:factorRootSize`), and factorization error bound `factErr_bound` (`lem:factErr`).
9. `RootCellCovering.lean` — Section 9 (`sec:nearFact`, Part 2): sequential error parameters `seqErrParam` (`def:SeqErrParameters`), arithmetic mean `arithMean`, and root cell covering `rootCellCovering` (`lem:cellCovering`).
10. `RoughFactorization.lean` — Section 9 (`sec:nearFact`, Part 3) & Introduction unnumbered `Theorem*`: rough factorization theorem `approxFact` (`thm:approxFact`), unconditional introductory formulation `approxFact_intro`, and non-vacuity witness `approxFact_intro_witness`.
11. `OscillatorySharpness.lean` — Part 3 (`part:oscInt`): sharp oscillatory lower bounds `prop_oscIntSharpEx` (`prop:oscIntSharpEx`), `prop_oscIntSharpEx_alt` (`eq:unifEstExt2`), and necessity of $k_m \ge L - m + 1$ (`prop_oscIntSharpEx_necessity`).
12. `OscillatoryBase.lean` — sparse oscillatory phases `sparsePhaseReal` / `sparsePhaseComplex`, Phong–Stein recall `stePho_interval` / `stePho_improper` (`thm:stePho`), cluster-product construction `exists_cluster_prod_ge_of_tier_bound`, `oscIntEst` (`thm:oscIntEst`), `compOscIntEst`, counterexamples for `thm:oscIntEstFine` and the final proposition, and the repaired final proposition `oscIntEst_large_x`.
13. `OscillatoryIntegrals.lean` — inductive ascent cluster bound `exists_phongSteinClusterRadius_bound_fine`, refined real oscillatory integral estimates `oscIntEstFine` / `oscIntEstFine_of_ge_one` (`thm:oscIntEstFine`), refined complex estimates `compOscIntEstFine` / `compOscIntEstFine_literal` (`eq:compOscIntBound`), and unconditional non-vacuity witnesses.

## Statement Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2204_05046.*`) |
|---|---|
| Theorem `thm:tierStruc` (L102–109) | `tierStruc`, `tierStrucReal` (`SingleTierClustering.lean`) |
| Sharpness Remark (L111–114) | `tierSharpPoly_roots_ball_card` (`SingleTierClustering.lean`) |
| Theorem `thm:kowWri` (L117–119) | `kowalskiWright`, `kowalskiWright_nonvacuity_quadratic` (`KowalskiWright.lean`) |
| Theorem `thm:tierStrucFine` (L123–136) | `tierStrucFine`, `tierStrucFineReal`, `tierStrucFineReal_witness` (`RefinedTierStructure.lean`) |
| Theorem `thm:oscIntEst` (L145–148) | `oscIntEst` (`OscillatoryBase.lean`) |
| Theorem `thm:stePho` (L150–153) | `stePho_interval`, `stePho_improper` (`OscillatoryBase.lean`) |
| Theorem `thm:oscIntEstFine` (L157–161) | `oscIntEstFine`, `oscIntEstFine_of_ge_one`, `erratum_oscIntEstFine_unrescaled` (`OscillatoryIntegrals.lean`, `OscillatoryBase.lean`) |
| Complex Theorem `eq:compOscIntBound` (L165–172) | `compOscIntEst`, `compOscIntEstFine`, `compOscIntEstFine_literal` (`OscillatoryBase.lean`, `OscillatoryIntegrals.lean`) |
| Unnumbered `Theorem*` `eq:approxFactError` (L180–194) | `approxFact_intro`, `approxFact_intro_witness` (`RoughFactorization.lean`) |
| Definition of $S_j(\mathcal{A})$ (L230–232) | `esymmNeg` (`SparsePolyDefs.lean`) |
| Section 4 Model Example (L234–255) | `modelPoly_regime_zero_branch`, `modelPoly_regime_cancellation`, `modelPoly_regime_comparable`, `modelPoly_regime_separated` (`KowalskiWright.lean`) |
| Definitions `eq:dDef`, `def:hj` (L264–273) | `gapDeg`, `cumGapDeg`, `criticalIndexSet`, `refHeight` (`SparsePolyDefs.lean`) |
| Lemma `lem:cancComp` (L277–280) | `norm_root_le_choose_mul_succ_of_esymmNeg_eq_zero`, `refHeight_le_tranche_norm_mul` (`TierStratification.lean`) |
| Definitions `def:tierDef`, `def:distIndices` (L293–312) | `IsTierRegime`, `tierRoots`, `tierRefHeight`, `tierDegree`, `tierCriticalIndexSet` (`TierStratification.lean`) |
| Lemma `lem:symEqWithinTier` (L316–324) | `norm_esymmNeg_tierRoots_sub_tierSymmTarget_le`, `norm_esymmNeg_tierRoots_le_of_notMem` (`TierStratification.lean`) |
| Theorem `thm:singleTierStruc` (L348–349) | `singleTierStruc` (`SingleTierClustering.lean`) |
| Theorem `thm:tierStrucGivenRegime` (L352–361) | `tierStrucGivenRegime`, `tierStrucGivenRegimeReal` (`SingleTierClustering.lean`) |
| Lemmas `lem:serHighlight`, `lem:serDistinguished` (L368–380) | `esymmNeg_sub_card_eq_sum`, `series_expansion_distinguished` (`SeriesExpansion.lean`) |
| Definition `def:distIndicesK` (L386–393) | `tierDistExp`, `tierDistExpSet` (`SingleTierClustering.lean`) |
| Lemma `lem:highlightToRecurrence` (L496–506) | `series_expansion_highlightToRecurrence`, `erratum_highlightToRecurrence_exponent` (`SeriesExpansion.lean`) |
| Lemma `lem:recRelSol` (L515–520) | `recCoeff_eq_recCoeffClosed`, `recCoeff_top_eq_distinguishedCoeff`, `erratum_recRelSol_counterexample` (`SeriesExpansion.lean`) |
| Lemma `lem:heightEstProcedure` (L606–621) | `heightEstProcedure`, `heightEstProcedure_exists` (`HeightProcedure.lean`) |
| Proposition `prop:tierRefined` (L664–681) | `tierRefined` (`RefinedTierStructure.lean`) |
| Remark on separated coefficient ratios (L742–745) | `separated_coeff_ratios_single_root_balls` (`RefinedTierStructure.lean`) |
| Definition `def:approxFactorisation` (L756–764) | `roughFactor`, `roughFactorization` (`FactorizationError.lean`) |
| Theorem `thm:approxFact` (L768–778) | `approxFact` (`RoughFactorization.lean`) |
| Lemma `lem:factErr` (L785–790) | `factErr_bound` (`FactorizationError.lean`) |
| Definitions `def:SeqErrParameters`, arithmetic mean (L840–853) | `seqErrParam`, `arithMean` (`RootCellCovering.lean`) |
| Lemma `lem:cellCovering` (L856–865) | `rootCellCovering` (`RootCellCovering.lean`) |
| Lemma `lem:factorRootSize` (L922–924) | `factorRootSize_bounds` (`FactorizationError.lean`) |
| Propositions `prop:oscIntSharpEx`, `eq:unifEstExt2` (L964–977) | `prop_oscIntSharpEx`, `prop_oscIntSharpEx_alt`, `prop_oscIntSharpEx_necessity` (`OscillatorySharpness.lean`) |
| Final Proposition (L1018–1022) | `oscIntEst_large_x`, `erratum_finalProp_without_leading_dominance` (`OscillatoryBase.lean`) |

## Formalization Notes

Four local statements in `main.tex` (`arXiv:2204.05046`) require minor scope adjustments to hold as written (each accompanied by an explicit counterexample theorem under standard Lean axioms and its sharp repaired form), and one display contains a typographical inequality reversal:

1. **Recurrence-relation domain (`lem:recRelSol`, `main.tex:515–520`) and remainder exponent (`lem:highlightToRecurrence`, `main.tex:496–506`)**:
   - In `lem:recRelSol`, the closed form $a_m(j, l) = (-1)^{j-1} \binom{m-1+j}{l-1} \binom{m-1+j-l}{j-1}$ is stated for all $b \le l \le m$ with $b = \max(1, m + 1 - (D - m))$. When $b > 1$ (equivalently $m > D - m$), the recurrence resets terms below $b$ to $0$, so the closed form does not match for $b \le l < b + j - 1$; concretely for $D = 5, m = 3, j = 2, l = 2$, $a_3(2, 2) = -9 \neq -8$ (`Papers.arxiv_2204_05046.erratum_recRelSol_counterexample`). The sharp domain is $b + j - 1 \le l \le m$ (`Papers.arxiv_2204_05046.recCoeff_eq_recCoeffClosed`), which in particular includes $l = m$ for all $1 \le j \le D - m$ (`Papers.arxiv_2204_05046.recCoeff_top_eq_distinguishedCoeff`), leaving all downstream uses intact.
   - In `lem:highlightToRecurrence` (`main.tex:497`), the remainder term $|\varepsilon(\mathpzc{h})|$ is homogeneous of total degree $D - m$ in the roots, with one factor of $\delta = \max_{w \in \mathpzc{h}} |w - w_1|$ and $D - m - 1$ factors bounded by $h$, giving $|\varepsilon(\mathpzc{h})| \lesssim \delta h^{D - m - 1}$ (`Papers.arxiv_2204_05046.series_expansion_highlightToRecurrence`) rather than $\delta h^{D - m}$ (`Papers.arxiv_2204_05046.erratum_highlightToRecurrence_exponent`).

2. **Scale invariance in `thm:oscIntEstFine` (`main.tex:157–161`)**:
   - The second part of `thm:oscIntEstFine` is stated under $\max_j |y_j|^{1/k_j} = |y_m|^{1/k_m}$ and $k_m \ge L - m + 1$. Because $\max_j |y_j|^{1/k_j}$ is not invariant under the rescaling $\sigma = \max_j |y_j|^{1/(k_j+1)}$ used in the proof (`main.tex:987–989`), the literal condition fails in the small-coefficient regime $\max_j |y_j| < 1$: for $L = 3, k = (2, 4, 6), m = 3$ and $\Phi_R'(t) = R^{-1/2}((t/R)^2 - 1)^3$ as $R \to \infty$, $|y_3|^{1/6} = R^{-13/12}$ strictly maximizes $|y_j|^{1/k_j}$ while $|I_R| \gtrsim R^{7/8}$ outgrows $\min_j |y_j|^{-1/(k_j+1)} \le 3^{-1/3} R^{5/6}$ (`Papers.arxiv_2204_05046.erratum_oscIntEstFine_unrescaled`).
   - Replacing the maximizer condition by the scale-invariant hypothesis $\max_j |y_j|^{1/(k_j+1)} = |y_m|^{1/(k_m+1)}$ yields the sharp general theorem `Papers.arxiv_2204_05046.oscIntEstFine`. Moreover, when $|y_m| \ge 1$, the literal $1/k_j$ condition implies the $1/(k_j+1)$ condition at some $m' \ge m$, so the literal form holds for $|y_m| \ge 1$ (`Papers.arxiv_2204_05046.oscIntEstFine_of_ge_one`). In the complex setting with a fixed compactly supported cutoff $\phi \in C_c^2(\mathbb{C})$, the small-coefficient regime is bounded directly by $\|\phi\|_{L^1}$, so both the scale-invariant form (`Papers.arxiv_2204_05046.compOscIntEstFine`) and the exact literal $1/k_j$ form (`Papers.arxiv_2204_05046.compOscIntEstFine_literal`) hold.

3. **Leading-term dominance in the Final Proposition (`main.tex:1018–1022`)**:
   - The proposition states $|I(x, y)| \lesssim \epsilon \min_j |y_j|^{-1/(k_j+1)}$ whenever $|x| \gg_\epsilon \max_j |y_j|^{1/(k_j+1)}$, assuming in the proof (`main.tex:1027`) that all roots of the rescaled derivative have size comparable to $|\tilde{x}/\tilde{y}_L|^{1/k_L}$. Without lower control on $|y_L|$, this fails for $L = 2, k = (2, 4)$ and $\Phi_X'(t) = X - t^2 + (4X)^{-1} t^4 = (4X)^{-1}(t^2 - 2X)^2$, where $\max_j |y_j|^{1/(k_j+1)} = 1$, $|x| = X$ is arbitrarily large, and $|I(X, (-1, (4X)^{-1}))| \gtrsim 1$ uniformly (`Papers.arxiv_2204_05046.erratum_finalProp_without_leading_dominance`).
   - Under leading-term dominance $c_0 \max_j |y_j|^{1/(k_j+1)} \le |y_L|^{1/(k_L+1)}$ (with $c_0 > 0$ and $k_L \ge 2$), the rescaled roots all have size $\sim |\tilde{x}/\tilde{y}_L|^{1/k_L}$ and are well-separated, giving the sharp estimate `Papers.arxiv_2204_05046.oscIntEst_large_x`.

4. **Inequality direction in `prop:tierRefined` (`main.tex:677`)**:
   - The displayed separation in `prop:tierRefined` (`main.tex:677`) is printed as $|w_1| \ll |w_2| \ll \dots \ll |w_s|$, a typographical reversal of the descending tier ordering $|w_1| \gg |w_2| \gg \dots \gg |w_s|$ in `def:tierDef` (`main.tex:293–299`) and `thm:tierStrucFine` (`main.tex:128`). `Papers.arxiv_2204_05046.tierRefined` formalizes the intended descending separation.
