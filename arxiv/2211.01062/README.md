# Polynomial Identity Testing via Evaluation of Rational Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Polynomial Identity Testing via Evaluation of Rational
Functions* by Ivan Hu, Dieter van Melkebeek, and Andrew Morgan (`arXiv:2211.01062`, *Theory of
Computing* 20(1):1–70, 2024).

All definitions, lemmas, propositions, theorems, corollaries, and worked examples from the compiled
source are proved without `sorry` under standard Lean axioms in namespace
`Papers.arxiv_2211_01062`, together with intended-domain non-vacuity witnesses in
`Papers/arxiv_2211_01062/Witnesses.lean`.

## Source & Attribution

- **Title**: *Polynomial Identity Testing via Evaluation of Rational Functions*
- **Author(s)**: Ivan Hu, Dieter van Melkebeek, Andrew Morgan
- **Copyright**: Copyright © 2022 Ivan Hu, Dieter van Melkebeek, Andrew Morgan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01062 (`arXiv:2211.01062`); DOI: https://doi.org/10.4086/toc.2024.v020a001; Theory of Computing 20(1):1-70, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **`CslibFrontier`**:
  - `Cslib.Circuits.Arithmetic.IsROABP`, `IsAnyOrderROABP`, `roabpProd`, `coeff_roabpProd`,
    `roabpProd_mem_supported` (`CslibFrontier.Computability.Circuit.Arithmetic.ROABP`)
  - `MvPolynomial.SplitRankLE`, `aeval_congr_of_mem_supported`
    (`CslibFrontier.Foundations.Data.MvPolynomial.SplitRank`)
  - `CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`
  - `Matrix.cauchy`, `Matrix.isTotallyRegular_cauchy`,
    `Matrix.IsTotallyRegular.eq_zero_of_mulVec_eq_zero`
    (`CslibFrontier.Foundations.Data.Matrix.TotallyRegular`)
- **`Mathlib`**: `MvPolynomial`, `Polynomial`, `Lagrange`, `Matrix.projVandermonde` /
  `Matrix.det_projVandermonde`, `ExteriorAlgebra`, `exteriorPower.ιMulti`,
  `Module.Basis.exteriorPower`, `CliffordAlgebra.contractLeft`, `Set.powersetCard`, and
  `FractionRing`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2211_01062/Defs.lean` | Descending Vandermonde determinants, multilinearity, cored forms, RFE & Shpilka–Volkovich generators (`rfeEval`, `rfeVanishingIdeal`, `rfeSymbolicIdeal`, `svEval`, `svVanishingIdeal`), rational Schwartz–Zippel, EVC determinants, degree patterns, extremality, and partial-derivative/zero-substitution operators. |
| `Papers/arxiv_2211_01062/Zoom.lean` | Local ring at zero, Laurent-series nonvanishing, the Zoom Lemma, hitting property for cored polynomials, and homogeneity of RFE vanishing ideals. |
| `Papers/arxiv_2211_01062/Generators.lean` | Vanishing and structural properties of `evc`, worked example `EVC^0_1`, linear dependencies, core-based reduction, and the generating set characterization of `Van[RFE^k_l]`. |
| `Papers/arxiv_2211_01062/Membership.lean` | Multilinear Zoom Lemma, multilinear cored decomposition, the homogeneous and general membership tests, and `RFE^0_1` hitting read-once arithmetic formulas. |
| `Papers/arxiv_2211_01062/ZSubDeriv.lean` | Recursive zero-substitution and partial-derivative hitting framework. |
| `Papers/arxiv_2211_01062/Sparseness.lean` | Min/max degree filtering and sparseness hitting bound (`|supp(p)| < 2^(k + l + 1)`). |
| `Papers/arxiv_2211_01062/SetMultilinear.lean` | Elementary set-multilinear vanishing components (`esmvc`), multi-cored decomposition, and span characterization of degree-`(l + 1)` set-multilinear polynomials in `Van[RFE^k_l]`. |
| `Papers/arxiv_2211_01062/EquivSV.lean` | Diagonal rescaling equivalence between `RFE^{l-1}_l` and the Shpilka–Volkovich generator `SV^l`. |
| `Papers/arxiv_2211_01062/CoeffMatrix.lean` | Variable-split coefficient matrices, row spaces, `coeffMatrixRank`, equivalence with `MvPolynomial.SplitRankLE`, complement symmetry, and rescaling invariance. |
| `Papers/arxiv_2211_01062/ROABPNisan.lean` | Nisan's characterization of ordered ROABP width, connection to upstream `Cslib.Circuits.Arithmetic.IsROABP` / `IsAnyOrderROABP`, block-diagonal homogeneous rank additivity, and lowest-degree homogeneous part width preservation. |
| `Papers/arxiv_2211_01062/ROABPPrep.lean` | Cauchy-matrix coefficient equations, block zeroing, zero-to-nonzero transition existence, and variable rank-drop selection. |
| `Papers/arxiv_2211_01062/ROABP.lean` | Core rank lower bound, multilinear homogeneous hard part, and Theorem 6 (`rfe_hits_roabp`, `sv_hits_roabp`, `sv_hits_isROABP`). |
| `Papers/arxiv_2211_01062/SimplicialDefs.lean` | Oriented simplex spaces (`SimplexSpace`), simplicial decode/encode maps, polynomial-weighted boundary operators (`polyBoundary`, `iterPolyBoundary`), and iterated boundary expansion. |
| `Papers/arxiv_2211_01062/SimplicialEVC.lean` | Simplicial representation of elementary vanishing components (`simplicial_evc`). |
| `Papers/arxiv_2211_01062/Simplicial.lean` | Base-degree, multilinear, and general lifted homological characterizations of `Van[RFE^k_l]`. |
| `Papers/arxiv_2211_01062/Witnesses.lean` | Concrete, non-degenerate, intended-domain joint non-vacuity witnesses over `ℚ`. |

## Paper-to-Lean Map

| Source Item (`arXiv:2211.01062`) | Lean Declaration (`Papers.arxiv_2211_01062.*`) |
| :--- | :--- |
| Definition `def.rfegen` (`s.intro.tex:177`) | `rfeEval`, `rfeVanishingIdeal`, `rfeSymbolicIdeal`, `RFEHits`, `RFESymbolicHits` |
| Theorem `thm.ideal.generators` (`s.intro.tex:245`) | `rfeVanishingIdeal_eq_span_evc`, `rfeSymbolicIdeal_eq_span_evc`, `rfeVanishingIdeal_eq_evcCoreIdeal`, `evcCoreFinset_card_and_min_size` |
| Example `EVC^0_1` (`s.intro.tex:305`) | `evc_example_zero_one` |
| Equation `eq.generator.dependencies` (`s.intro.tex:332`) | `evc_linear_dependency` |
| Theorem `thm.ideal.membership` (`s.intro.tex:451`) | `membership_test`, `membership_test_symbolic` |
| Theorem `thm.roabp` (`s.intro.tex:586`) | `rfe_hits_roabp`, `rfe_hits_roabp_symbolic`, `sv_hits_roabp`, `sv_hits_isROABP` |
| Definitions `dfn.degree-pattern`, `dfn.extremal` (`s.zoom.tex:13,50`) | `DegreePattern`, `matchesPattern`, `patternCoeff`, `IsExtremal` |
| Zoom Lemma (`s.zoom.tex:87`) & Helper `lem.multi-zsub-deriv.helper` (`s.zoom.tex:411`) | `zoom_lemma`, `zoom_lemma_symbolic`, `laurent_minimal_nonzero` |
| Claim `claim.vangen-vanishes` & Property `property.vangen.basic` (`s.gens.tex:91,97`) | `evc_mem_rfeVanishingIdeal`, `evc_mem_rfeSymbolicIdeal`, `evc_isMultilinear`, `evc_isHomogeneous`, `evc_coeff_first`, `evc_coeff_subset_ne_zero`, `evc_ne_zero`, `evc_support_card` |
| Definition `def.sunform`, Lemma `lem.vangen-coredform`, Claim `lem.vangen-coredform.claim` (`s.gens.tex:186,198,219`) | `IsCoredWith`, `IsCored`, `exists_cored_mod_evcCoreIdeal`, `exists_lower_noncore_mod_evcCoreIdeal` |
| Lemma `lem.rfe-hits-cored` (`s.gens.tex:268`) | `rfe_hits_cored`, `rfe_hits_cored_symbolic` |
| Theorem `thm.ideal.membership.homogcase` & Fact `fact.rfe-homog` (`s.test.tex:13,37`) | `membership_test_homog`, `membership_test_homog_symbolic`, `rfe_homog_iff`, `rfe_homog_iff_symbolic` |
| Lemma `lem.multi-zsub-deriv.mlin` (`s.test.tex:151`) | `zoom_lemma_multilinear`, `zoom_lemma_multilinear_symbolic` |
| Claims `claim.vangen-multiaffine-coreform`, `claim.rfe-hits-multiaffine-coreform`, `claim.vangen-multiaffine-coreform.claim` (`s.test.tex:228,260,296`) | `exists_multilinear_cored_decomp`, `exists_disjoint_sets_single_monomial`, `exists_multilinear_lower_noncore` |
| Read-once arithmetic formulas (`s.test.tex:371-412`) | `ArithFormula`, `ArithFormula.IsReadOnce`, `readOnceFormula_exists_pos_homog_hit`, `rfe_hits_readOnceFormula`, `rfe_hits_readOnceFormula_symbolic` |
| Claim `claim.zsub-deriv-power` (`s.test.tex:472`) | `rfe_hits_of_zsub_deriv_family` |
| Lemma `lem.rfe-hits-sparse` & Claim `lem.rfe-hits-sparse.claim` (`s.sparse.tex:13,40`) | `rfe_hits_sparse`, `rfe_hits_sparse_symbolic`, `exists_minMaxSeq_singleton` |
| Definition `def.smvan1`, Example `ex.smvan1.k1l2`, Property `property.smvan1-basic` (`s.set-multiaffine.tex:19,45,119`) | `esmvc`, `esmvc_isSetMultilinear`, `esmvc_isHomogeneous`, `esmvc_coeff_first`, `esmvc_ne_zero`, `esmvc_perm_blocks`, `esmvc_perm_within` |
| Theorem `thm.smvan1` & Claims `claim.smvanone-vanishes`, `def.smcored`, `claim.smvanone-multicoredform`, `claim.rfe-hits-multicored` (`s.set-multiaffine.tex:162,191,239,251,270`) | `setMultilinear_vanishing_eq_span_esmvc`, `setMultilinear_vanishing_eq_span_esmvc_symbolic`, `esmvc_mem_rfeVanishingIdeal`, `IsMultiCored`, `exists_multicored_mod_esmvcSpan`, `rfe_hits_multicored`, `rfe_hits_setMultilinear_small_class_symbolic` |
| Definition `def.var-split-poly-matrix`, Lemmas `lem.roabp-char`, `lem.roabp-homog` (`s.constant-width-roabp.tex:60,80,119`) | `coeffMatrix`, `coeffMatrixRank`, `coeffMatrixRank_le_iff_splitRankLE`, `HasOrderedROABP`, `HasROABP`, `hasOrderedROABP_iff_coeffMatrixRank_le`, `hasOrderedROABP_lowestHomogPart`, `hasROABP_lowestHomogPart` |
| Claims `claim.application.roabp.hardpart`, `claim.application.roabp.core`, Prop `prop:ROABP:zero`, Claim `claim:ROABP:dselect`, Lemma `lem.application.roabp.coef-eqns`, Claim `claim.existence` (`s.constant-width-roabp.tex:154,235,253,282,430,495`) | `roabp_hardpart`, `roabp_hardpart_symbolic`, `roabp_core_rank_bound`, `roabp_zero_out_blocks`, `roabp_exists_zero_to_nonzero`, `roabp_coef_eqns`, `roabp_exists_var_rank_drop` |
| Definitions `def.simplex-space`, `def.Srepr-prim`, `def.polybdry` (`s.simplicial-repr.tex:429,475,498`) | `SimplexSpace`, `orientedSimplex`, `simplicialDecode`, `extSimplicialDecode`, `simplicialEncode`, `polyBoundary`, `iterPolyBoundary` |
| Lemma `lem.simplicial-vangen` (`s.simplicial-repr.tex:533`) | `simplicial_evc` |
| Theorems `thm.vanideal-char.base`, `thm.vanideal-char.multilinear`, `thm.vanideal-char.base-lift` (`s.simplicial-repr.tex:602,691,722`) | `vanideal_char_base`, `vanideal_char_base_symbolic`, `vanideal_char_multilinear`, `vanideal_char_multilinear_symbolic`, `vanideal_char_base_lift`, `vanideal_char_base_lift_symbolic` |
| Lemma `lem.schwz` (`a.rfe-as-hsg.tex:106`) | `rational_schwartz_zippel`, `exists_validRFESeed_eval_ne_zero`, `rfeVanishingIdeal_eq_rfeSymbolicIdeal` |
| Definition `def.sv` & Theorem `thm.rfe-equiv-sv` (`a.rfe-sv.tex:10,43`) | `svLagrange`, `svEval`, `svVanishingIdeal`, `svRescale`, `rfe_equiv_sv`, `rfe_equiv_sv_symbolic`, `svHits_iff_rfeHits` |
