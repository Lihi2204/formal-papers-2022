# Polynomial Identity Testing via Evaluation of Rational Functions

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.119`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Polynomial Identity Testing via Evaluation of Rational Functions* (LIPIcs ITCS 2022) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Source & Attribution

- **Title**: *Polynomial Identity Testing via Evaluation of Rational Functions*
- **Author(s)**: Dieter van Melkebeek and Andrew Morgan
- **Copyright**: Copyright © Dieter van Melkebeek and Andrew Morgan (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-119`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.119; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live in `namespace Papers.lipics_itcs_2022_119` and are re-exported by [`Papers/lipics-itcs-2022-119.lean`](Papers/lipics_itcs_2022_119/). The formalization builds on canonical Mathlib multivariate polynomials (`MvPolynomial`), univariate polynomials (`Polynomial`), function fields (`FractionRing`), and `Cslib`/`CslibFrontier` algebraic circuit carriers (`Formula`, `arithSignature`, `MvPolynomial.IsSetMultilinear`, `IsROABP`, `Matrix.IsTotallyRegular`, `Matrix.cauchy`).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/lipics_itcs_2022_119/Defs.lean) | `RFE_l^k` and `SV^l` hitting-set generators (`rfeVanishingIdeal`, `rfeHits`, `svVanishingIdeal`, `svHits`), variable rescaling (`rescaleHom`, `svRescaleCoeff`), elementary Vandermonde circulations (`evc`, `evcIdeal`, `evcCoreIdeal`), projections (`proj`), and unminored monomials (`IsUnminored`). |
| [`Appendix.lean`](Papers/lipics_itcs_2022_119/Appendix.lean) | Rational Schwartz–Zippel (Lemma 21 + `lemma21_counterexample_zero_num`), generic RFE/SV seeds (`isRFESeed_generic`, `mem_rfeVanishingIdeal_iff_generic`, `rfeVanishingIdeal_isPrime`), equivalence between `SV^l` and `RFE_l^{l-1}` (Lemma 23), and Theorem 1 (`rfe_subsumed_by_sv`). |
| [`ZoomLemma.lean`](Papers/lipics_itcs_2022_119/ZoomLemma.lean) | Non-disjoint Zoom Lemma (Lemma 13: `lemma13_zoom`, `lemma13_zoom_poly`), partial-derivative and zero-evaluation projection identities, and multilinear Zoom Lemma (Lemma 16: `lemma16_zoom_multilinear`). |
| [`GeneratingSet.lean`](Papers/lipics_itcs_2022_119/GeneratingSet.lean) | `EVC_l^k` membership and structure (Claim 5, Proposition 6), core reduction (Lemma 8), hitting of cored polynomials (Lemma 10), ideal generating set and minimality (Theorem 2: `theorem2_evcCoreIdeal_eq`, `theorem2_evcIdeal_eq`, `theorem2_evcCoreSet_card`, `theorem2_evcCoreSet_min_size`), and linear dependencies (`evc_linear_dependency_eq5`). |
| [`MembershipTest.lean`](Papers/lipics_itcs_2022_119/MembershipTest.lean) | Homogeneity of `Van[RFE_l^k]` (Proposition 15), multilinear decomposition (Claim 17), single-monomial core projection (Claim 18), homogeneous multilinear characterization (Lemma 14), and algebraic membership test (Theorem 3: `theorem3_membership_test`). |
| [`SetMultilinear.lean`](Papers/lipics_itcs_2022_119/SetMultilinear.lean) | Elementary Set-Multilinear Vandermonde Circulations (`esmvc`, `esmvc_isSetMultilinear`, `esmvc_mem_rfeVanishingIdeal`), block-size lower bound (`rfeVanishingIdeal_setMultilinear_min_block_card`), and uniqueness up to scaling (`esmvc_unique_up_to_smul`). |
| [`Corollaries.lean`](Papers/lipics_itcs_2022_119/Corollaries.lean) | Minimum monomial support (`rfeVanishingIdeal_min_monomial_support`, `rfeHits_of_exists_low_support`), degree and support size of `EVC_l^k`, the Fournier–Korwar conjecture (`fournier_korwar_conjecture`), zero/pole slices (`rfe_zero_slice_mem`, `rfe_pole_slice_mem`), and minimum sparseness (`rfeVanishingIdeal_min_sparseness`). |
| [`Applications.lean`](Papers/lipics_itcs_2022_119/Applications.lean) | Recursive hitting via partial derivatives and setting variables to zero (Claim 20: `claim20_recursive_hitting`, `rfeVanishingIdeal_evalZeroOn_single`, `rfeVanishingIdeal_pderiv_single`), read-once arithmetic formulas (`formulaPoly`, `IsReadOnce`), and hitting sets for read-once formulas (`readOnceFormula_hit_rfe`, `readOnceFormula_hit_sv`). |
| [`ROABPCore.lean`](Papers/lipics_itcs_2022_119/ROABPCore.lean) | Multilinear Cauchy systems (`SatisfiesCauchySystem`), block matrices (`blockMatrix`, `blockRank`), block truncation (`cauchySystem_truncate_left`), and the core bipartite rank lower bound (`core_bipartite_rank_impossible`). |
| [`ROABP.lean`](Papers/lipics_itcs_2022_119/ROABP.lean) | Reduction from `Van[RFE_l^{l-1}]` to Cauchy systems (`cauchySystem_of_mem_rfeVanishingIdeal`), ROABP rescaling invariance (`isROABP_rescaleHom`), Theorem 4 (`theorem4_rfe_hits_roabp`, `theorem4_sv_hits_roabp`), and ROABP width lower bounds (`roabp_width_lower_bound_of_mem_rfe`, `evc_roabp_width_lower_bound`, `esmvc_roabp_width_lower_bound`). |

## Paper-to-Lean Result Index

| Paper Item | Lean Declaration(s) (`Papers.lipics_itcs_2022_119.*`) |
| :--- | :--- |
| Theorem 1 (`RFE_l^k` vs `SV^l`) | `rfe_subsumed_by_sv`, `lemma23_sv_iff_rfe` |
| Theorem 2 (Generating set & minimality) | `theorem2_evcIdeal_eq`, `theorem2_evcCoreIdeal_eq`, `theorem2_evcCoreSet_card`, `theorem2_evcCoreSet_min_size` |
| Theorem 3 (Membership test) | `theorem3_membership_test` |
| Theorem 4 (ROABP hitting & width lower bounds) | `theorem4_sv_hits_roabp`, `theorem4_rfe_hits_roabp`, `roabp_width_lower_bound_of_mem_rfe`, `evc_roabp_width_lower_bound`, `esmvc_roabp_width_lower_bound` |
| Claim 5 (`EVC_l^k ∈ Van[RFE_l^k]`) | `claim5_evc_mem_rfeVanishingIdeal`, `evcIdeal_le_rfeVanishingIdeal` |
| Proposition 6 (Properties of `EVC_l^k`) | `prop6_evc_isHomogeneous`, `prop6_evc_isMultilinear`, `prop6_evc_support_subset`, `prop6_evc_coeff_subset_ne_zero`, `evc_totalDegree`, `evc_support_card`, `evc_linear_dependency_eq5` |
| Lemma 8 (Core reduction modulo `EVC`) | `lemma8_exists_cored_mod_evcCoreIdeal` |
| Lemma 10 (Cored polynomials hit by `RFE_l^k`) | `lemma10_cored_hit` |
| Lemma 13 (General Zoom Lemma) | `lemma13_zoom`, `lemma13_zoom_poly` |
| Lemma 14 (Homogeneous multilinear membership) | `lemma14_homogeneous_multilinear_mem_iff` |
| Proposition 15 (Homogeneity of `Van[RFE_l^k]`) | `prop15_mem_rfeVanishingIdeal_iff_homogeneousComponent` |
| Lemma 16 (Multilinear Zoom Lemma) | `lemma16_zoom_multilinear` |
| Claim 17 (Multilinear decomposition) | `claim17_multilinear_decomposition` |
| Claim 18 (Cored single-monomial projection) | `claim18_cored_single_monomial_proj` |
| Claim 20 (Recursive hitting via `∂/∂x_i` & `x_i = 0`) | `claim20_recursive_hitting`, `rfeVanishingIdeal_evalZeroOn_single`, `rfeVanishingIdeal_pderiv_single` |
| Lemma 21 (Rational Schwartz–Zippel) | `lemma21_rational_schwartz_zippel` |
| Lemma 23 (`SV^l` ↔ rescaled `RFE_l^{l-1}`) | `lemma23_sv_iff_rfe` |
| Section 3.1 (Minimum support & Fournier–Korwar) | `rfeVanishingIdeal_min_monomial_support`, `rfeHits_of_exists_low_support`, `fournier_korwar_conjecture` |
| Section 3.2 (Sparseness) | `rfeVanishingIdeal_min_sparseness`, `rfe_zero_slice_mem`, `rfe_pole_slice_mem` |
| Section 3.3 (Set-multilinear & `ESMVC_l^k`) | `rfeVanishingIdeal_setMultilinear_min_block_card`, `esmvc_isSetMultilinear`, `esmvc_mem_rfeVanishingIdeal`, `esmvc_unique_up_to_smul` |
| Section 3.4 (Read-once formulas) | `isMultilinear_formulaPoly_of_isReadOnce`, `readOnceFormula_nonconstant_hit_rfe`, `readOnceFormula_hit_rfe`, `readOnceFormula_hit_sv` |

## Formalization Notes

1. **Lemma 21 non-zero numerator hypothesis (`Appendix.lean`)**:
   Lemma 21 states a Schwartz–Zippel-type bound on the zeros of a rational function $f / g$ over a finite grid $S^m$, implicitly assuming $f \neq 0$ (as well as $g \neq 0$). If $f = 0$ and $g \neq 0$, then $f / g = 0$ vanishes at every point where $g \neq 0$, which can exceed $\deg(f) \cdot |S|^{m-1} = 0$. The Lean statement `lemma21_rational_schwartz_zippel` includes the explicit non-vanishing hypothesis `hf : f ≠ 0`, and `lemma21_counterexample_zero_num` provides a compiling witness over `ℚ` with $f = 0$, $g = 1$, $S = \{0, 1\}$.

2. **Validity of Lemma 10 and Theorem 2 over arbitrary fields (`GeneratingSet.lean`)**:
   The informal proof of Lemma 10 uses evaluations over an infinite field (or sufficiently large finite field) via Schwartz–Zippel. In our formalization, `rfeVanishingIdeal` is defined over the function field `FractionRing (Polynomial F)` (so the generator seeds are algebraic over `F`), allowing `lemma10_cored_hit`, `theorem2_evcCoreIdeal_eq`, and `theorem2_evcIdeal_eq` to hold unconditionally over **every** field `F` (finite or infinite) as long as `a : Fin n → F` is injective.

3. **Non-disjoint Zoom Lemma (`ZoomLemma.lean`)**:
   In the general case of Lemma 13 where $K$ and $L$ need not be disjoint, formalizing the specialization limit directly via clearing denominators in the polynomial ring `MvPolynomial (Fin k ⊕ Fin l) F[X]` (rather than rational-function limits at $\varepsilon \to 0$) yields a completely algebraic proof (`lemma13_zoom`) valid over any field `F` without characteristic restrictions.

4. **Claim 20 partial-derivative rescaling (`Applications.lean`)**:
   For $p \in \mathrm{Van}[\mathrm{RFE}_l^k]$ and any variable $x_i$, setting $x_i = 0$ drops $k$ by $1$ (`rfeVanishingIdeal_evalZeroOn_single`), while taking the partial derivative $\partial p / \partial x_i$ and rescaling the remaining variables $x_j \mapsto (a_j - a_i) x_j$ drops $l$ by $1$ (`rfeVanishingIdeal_pderiv_single`), holding unconditionally over every field `F` (including positive characteristic) via formal differentiation of the generic RFE substitution.

5. **Self-contained proofs of sparseness, set-multilinearity, and Theorem 4 (`Corollaries.lean`, `SetMultilinear.lean`, `ROABPCore.lean`, `ROABP.lean`)**:
   Several arguments deferred to the full version in the ITCS 2022 proceedings (the sparseness lower bound $\binom{k+l+2}{l+1}$, uniqueness of `ESMVC_l^k`, and the ROABP hitting/width lower bound Theorem 4) are proved completely from first principles. In particular, Theorem 4 is established via a self-contained strong induction on total bipartite block rank of multilinear Cauchy systems (`ROABPCore.core_bipartite_rank_impossible`) using rescaled partial derivatives and total regularity of Cauchy matrices (`Matrix.isTotallyRegular_cauchy`), combined with a telescoping rank-nullity filtration for ROABPs (`ROABP.theorem4_rfe_hits_roabp`, `ROABP.theorem4_sv_hits_roabp`).
