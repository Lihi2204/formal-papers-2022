# Calculus Rules for Proximal $\varepsilon$-Subdifferentials and Inexact Proximity Operators for Weakly Convex Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ewa Bednarczuk, Giovanni Bruccola, Gabriele
Scrivanti, and The Hung Tran, *Calculus rules for proximal $\varepsilon$-subdifferentials and
inexact proximity operators for weakly convex functions*, `arXiv:2211.14525v2` (`2024-04-23`,
initially submitted `2022-11-26`).

All definitions, examples, propositions, theorems, remarks, and corollaries in Sections 2–4 of
`eccarx.tex` are formalized with zero `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2211_14525` via
[`Papers/arxiv_2211_14525.lean`](Papers/arxiv_2211_14525/).

## Source & Attribution

- **Title**: *Calculus rules for proximal $\varepsilon$-subdifferentials and inexact proximity
  operators for weakly convex functions*
- **Authors**: Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran
- **Source**: <https://arxiv.org/abs/2211.14525> (`arXiv:2211.14525v2`, dated `2024-04-23`,
  initially submitted `2022-11-26`, compiled scope `eccarx.tex`
  lines 189–906)
- **Copyright**: Original paper copyright © 2022 the author(s), retained under the license below
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  and without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2211_14525.lean`,
  `Papers/arxiv_2211_14525/*.lean`), `README.md`, and `formalization.yaml` are an AI-generated
  adaptation translating and formalizing the mathematical definitions, statements, and proofs of the
  source preprint into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Canonical Shared Carriers & Non-Vacuity Witnesses

Throughout Sections 2–4, the formalization uses the shared
`PaperLib.Optimization.VariationalAnalysis.ProximalEpsSubdiff` and `TauCeti.Analysis.Convex`
carriers directly rather than duplicating local types:

- `VariationalAnalysis.IsWeaklyConvexEReal` and `VariationalAnalysis.IsGammaRho` for $\rho$-weak
  convexity and the class $\Gamma_\rho(H)$ of proper, lower semicontinuous, $\rho$-weakly convex
  extended-real functionals;
- `VariationalAnalysis.proxEpsSubdiff` for global proximal $\varepsilon$-subdifferentials
  $\partial^\varepsilon_{(2, C)} f(x_0)$;
- `VariationalAnalysis.IsEpsSolution` and `VariationalAnalysis.IsEpsCritical` for
  $\varepsilon$-solutions and $\varepsilon$-$C$-critical points;
- `VariationalAnalysis.epsProxSet` for $\varepsilon$-proximal point sets;
- `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `TauCeti.epsSubdifferential`,
  `TauCeti.infimalConv`, `TauCeti.IsProper`, and `TauCeti.HasLipschitzGrad` for convex duality
  and $L_0$-smoothness.

Standing-hypothesis non-vacuity for Sections 2–4 (including Propositions 4–5 and Corollary 1) is
verified on genuine non-convex, non-smooth extended-real functionals on `EuclideanSpace ℝ (Fin 2)`
and `ℝ` in [`Witnesses.lean`](Papers/arxiv_2211_14525/Witnesses.lean) (`witnessBall`, `witnessNonconvex`,
`witness_prop1_globalization`, `witness_prop2_domain`, `witness_prop3_theo2_and_theo3`,
`witness_sec4_inexact_prox_joint`, `witness_prop4_prop5_standing_hypotheses`).

## Formalization Notes

None.

## Scope & Section-to-Module Mapping

| Paper section | Compiled `eccarx.tex` lines | Lean module | Main declarations |
| :--- | :--- | :--- | :--- |
| Section 2 (, part 1) | 254–332 | [`Paraconvexity.lean`](Papers/arxiv_2211_14525/Paraconvexity.lean) | `IsGammaParaconvexWith`, `IsGammaParaconvex`, `IsAlphaParaconvex`, `isGammaParaconvex_iff_isAlphaParaconvex_rpow`, `localGammaSubdifferential`, `exampleOneFun`, `exampleOneFun_isGammaParaconvexWith`, `mem_localGammaSubdifferential_exampleOneFun_iff`, `globalGammaSubdifferential`, `localGammaSubdifferential_eq_global_of_isGammaParaconvexWith`, `exists_localGammaSubdifferential_eq_global` |
| Section 2 (, part 2) | 324–468 | [`ProximalSubdiff.lean`](Papers/arxiv_2211_14525/ProximalSubdiff.lean) | `proxEpsSubdiff_mono`, `isWeaklyConvexEReal_zero_iff`, `isWeaklyConvexEReal_iff_isGammaParaconvexWith`, `dom_proxEpsSubdiff_eq_dom_epsSubdifferential`, `dom_proxEpsSubdiff_subset_dom`, `dom_proxEpsSubdiff_eq_dom_of_pos`, `dom_proxEpsSubdiff_eq_dom_of_isGammaRho`, `isEpsCritical_of_isEpsSolution`, `epsSolution_subset_epsCritical`, `exampleTwoFun`, `exampleTwoFun_isGammaParaconvexWith`, `zero_isEpsCritical_exampleTwoFun` |
| Section 3 | 470–699 | [`CalculusRules.lean`](Papers/arxiv_2211_14525/CalculusRules.lean) | `rhoConjugate`, `rhoConjugate_eq_fenchelConjugate`, `mem_proxEpsSubdiff_iff_add_rhoConjugate_le`, `rockafellar_fenchelConjugate_add_eq`, `rockafellar_subdifferential_add_eq`, `rhoConjugate_add_eq_infimalConv`, `rhoConjugate_add_eq`, `proxEpsSubdiff_add_subset`, `proxEpsSubdiff_add_eq_biUnion`, `proxEpsSubdiff_add_eq_biUnion_eq`, `proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad`, `proxEpsSubdiff_add_subset_of_hasLipschitzGrad`, `epsSubdifferential_coe_add_subset_of_hasLipschitzGrad` |
| Section 4 (, part 1) | 708–766 | [`InexactProx.lean`](Papers/arxiv_2211_14525/InexactProx.lean) | `hasLipschitzGrad_norm_sub_sq_div`, `smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet`, `mem_proxEpsSubdiff_zero_of_isWeaklyConvexEReal`, `mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff`, `mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff`, `mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff_zero` |
| Section 4 (, part 2) | 768–890 | [`Type1Prox.lean`](Papers/arxiv_2211_14525/Type1Prox.lean) | `mem_epsSubdifferential_half_norm_sub_sq_div_iff`, `epsSubdifferential_half_norm_sub_sq_div_eq`, `exists_norm_sq_le_mem_proxEpsSubdiff_sum_of_mem_epsProxSet`, `mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half`, `mem_epsProxSet_zero_iff_exists_type1`, `mem_epsProxSet_iff_exists_type1`, `smul_sub_mem_proxEpsSubdiff_of_type1_approx`, `exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet`, `exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet_of_isGammaRho` |
| Intended-domain joint witnesses | 254–890 | [`Witnesses.lean`](Papers/arxiv_2211_14525/Witnesses.lean) | `witnessBall`, `witnessNonconvex`, `witness_prop1_globalization`, `witness_prop2_domain`, `witness_prop3_theo2_and_theo3`, `witness_sec4_inexact_prox_joint`, `witness_prop5_exact_equivalence`, `witness_prop4_prop5_standing_hypotheses`, `witness_examples_sec2` |

## Verification

- `lake build` builds cleanly with zero warnings or errors.
- `lake exe runLinter --no-build` passes with zero linter issues and verifies every declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lake exe module-system 'Papers.arxiv_2211_14525'` verifies every module opts into the Lean 4 module system (`module` / `public import`).
