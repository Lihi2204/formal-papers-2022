module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.Dependence.IndepJoin

/-!
# Dependence Measures, Mixing Coefficients, and Independent Joins

Thin umbrella module re-exporting the dependence-measure, process-mixing, and independent-join
formalization for Richard C. Bradley's paper *On some possible combinations of mixing rates for
strictly stationary, reversible Markov chains* (`arXiv:2210.00355`), proved in Lean with standard
axioms:

- `Papers.arxiv_2210_00355.Dependence.Foundations`: asymptotic equivalence (`IsAsympEquiv`),
  at-least-exponential decay (`TendstoExpFast`), process $\sigma$-algebras (`rvSigma`,
  `familySigma`, `pastSigma`, `futureSigma`), strict stationarity (`IsStrictlyStationary`), and
  the $\alpha$- and $\beta$-dependence coefficients (`alphaDep`, `betaDep`, `rhoDep`).
- `Papers.arxiv_2210_00355.Dependence.MaximalCorr`: maximal correlation (`rhoDep`) API,
  `4 * alphaDep ≤ rhoDep ≤ 1`, independence characterization, and process mixing coefficients
  (`alphaMixingCoeff`, `betaMixingCoeff`, `rhoMixingCoeff`, `IsStrongMixing`, `IsAbsolutelyRegular`,
  `IsRhoMixing`).
- `Papers.arxiv_2210_00355.Dependence.IndepJoin`: two-factor, finite-index, and arbitrary-index
  independent-join subadditivity for `betaDep` (`betaDep_sup_le_add`,
  `betaDep_iSup_finset_le_sum`, `betaDep_iSup_le_tsum_ennreal`, `betaDep_iSup_le_tsum`) and the
  Csáki–Fischer identity for `rhoDep` (`rhoDep_sup_eq_max`, `rhoDep_iSup_finset_eq`,
  `rhoDep_iSup_eq_iSup`).

## Source correspondence

Corresponds to `main.tex`: Setting 1.1 intro and Parts 1–3
(, –), Section 2 Lemma, and Section 3 Step R(2) monotonicity helper
(`alphaDep_le_alphaDep_iSup`).

## Formalization Notes

None.
-/
