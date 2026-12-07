# On composition ideals and dual ideals of bounded holomorphic mappings (`arXiv:2209.02956`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On composition ideals and dual ideals of bounded holomorphic mappings*
- **Author(s)**: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado
- **Copyright**: Copyright © 2022 M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02956 (`arXiv:2209.02956v2`); arXiv math.FA (2022; revised 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of M. G. Cabrera-Padilla, A. Jiménez-Vargas, and D. Ruiz-Casternado, *On composition ideals and dual ideals of bounded holomorphic mappings* (`arXiv:2209.02956v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific definitions, structures, and theorems reside inside `namespace Papers.arxiv_2209_02956` and are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.boundedHolomorphicFunctions`, `TauCeti.BoundedHolomorphicFunctions.geometricPredual`, `ContinuousLinearMap.OperatorIdeal`, `ContinuousLinearMap.NormedOperatorIdeal`, `ContinuousLinearMap.BanachOperatorIdeal`, `ContinuousLinearMap.IsPIntegralOperator`, `ContinuousLinearMap.IsPNuclearOperator`, `NormedSpace.IsWeaklyCompactSet`, `NormedSpace.IsRosenthalSet`, and `NormedSpace.IsAsplundSet`).

## Section-to-Module Map

| Paper Section | Source Labels | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| §1 Preliminaries |  | `Papers.arxiv_2209_02956.BoundedHolomorphicIdeal` | `mujica_linearization_theorem` |
| §2 Ideals & Composition Ideals | , , , , Prop. 2.6 | `Papers.arxiv_2209_02956.BoundedHolomorphicIdeal` | `HolomorphicIdeal`, `BoundedHolomorphicIdeal`, `NormedBoundedHolomorphicIdeal`, `BanachBoundedHolomorphicIdeal`, `compBoundedHolomorphicIdeal`, `compBoundedHolomorphicNorm`, `mem_compBoundedHolomorphicIdeal_iff_linearization_mem`, `compBoundedHolomorphicNorm_eq_opNorm_linearization`, `compBoundedHolomorphicNorm_attained_mujica`, `compBoundedHolomorphicLinearEquiv`, `compBoundedHolomorphicLinearIsometryEquiv`, `compBoundedHolomorphicIdeal_isClosed`, `compNormedBoundedHolomorphicIdeal`, `compBanachBoundedHolomorphicIdeal`, `component_le_of_compBoundedHolomorphicIdeal_le`, `component_eq_top_of_compBoundedHolomorphicIdeal_eq_top`, `compBoundedHolomorphicIdeal_eq_top_of_id_mem`, `compBoundedHolomorphicIdeal_nonvacuity_witness` |
| §3.1–§3.2 Local & Global Range Ideals | Remark 2.2, , ,  | `Papers.arxiv_2209_02956.RangeIdeals` | `IsLocallyCompactHolomorphic`, `isLocallyCompactHolomorphic_iff_totallyBounded`, `IsLocallyWeaklyCompactHolomorphic`, `IsLocallyRosenthalHolomorphic`, `IsLocallyAsplundHolomorphic`, `locallyCompactHolomorphicIdeal` .. `locallyAsplundBoundedHolomorphicIdeal`, `finiteRankBoundedHolomorphicIdeal_le`, `HolomorphicIdeal.finiteRank_mem`, `finiteRankBoundedHolomorphicIdeal` .. `asplundBoundedHolomorphicIdeal`, `rangeBoundedHolomorphicIdeal_inclusions`, `rangeBoundedHolomorphicIdeals_isClosed`, `not_finiteRankBoundedHolomorphicIdeal_isClosed`, `rangeBoundedHolomorphicIdeals_isInjective`, `rangeBoundedHolomorphicIdeals_isSurjective`, `finiteRankBoundedHolomorphicIdeal_eq_comp` .. `asplundBoundedHolomorphicIdeal_eq_comp`, `compBoundedHolomorphicNorm_opNormIdeal_eq_norm`, `compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm`, `rangeBoundedHolomorphicIdeals_compNorm_eq_norm` |
| §3.3 $p$-Integral Holomorphic Mappings | , , , Cor. 3.7–3.8 | `Papers.arxiv_2209_02956.PIntegralHolomorphic` | `IsPIntegralHolomorphic`, `pIntegralHolomorphicNorm`, `isPIntegralHolomorphic_iff_linearization`, `pIntegralHolomorphicNorm_eq_pIntegralNorm_linearization`, `pIntegralLinearIsometryEquiv`, `pIntegralBoundedHolomorphicIdeal`, `pIntegralNormedBoundedHolomorphicIdeal`, `pIntegralBanachBoundedHolomorphicIdeal`, `pIntegralBoundedHolomorphicIdeal_eq_comp`, `pIntegralNormedBoundedHolomorphicIdeal_eq_comp`, `pIntegralBanachBoundedHolomorphicIdeal_eq_comp`, `pIntegralBoundedHolomorphicIdeal_mono`, `pIntegralHolomorphicNorm_mono`, `pIntegralBoundedHolomorphicIdeal_le_weaklyCompact`, `IsPIntegralHolomorphic.isWeaklyCompactSet_range` |
| §3.4 $p$-Nuclear Holomorphic Mappings | Def. 3.9, , Cor. 3.11–3.13, , Cor. 3.15, Ex. 3.16 | `Papers.arxiv_2209_02956.PNuclearHolomorphic` | `IsPNuclearHolomorphic`, `pNuclearHolomorphicNorm`, `isPNuclearHolomorphic_iff_linearization`, `pNuclearHolomorphicNorm_eq_pNuclearNorm_linearization`, `pNuclearLinearIsometryEquiv`, `pNuclearBoundedHolomorphicIdeal`, `pNuclearNormedBoundedHolomorphicIdeal`, `pNuclearBanachBoundedHolomorphicIdeal`, `pNuclearBoundedHolomorphicIdeal_eq_comp`, `pNuclearNormedBoundedHolomorphicIdeal_eq_comp`, `pNuclearBanachBoundedHolomorphicIdeal_eq_comp`, `pNuclearBoundedHolomorphicIdeal_mono`, `pNuclearHolomorphicNorm_mono`, `pNuclearBoundedHolomorphicIdeal_le_compact`, `IsPNuclearHolomorphic.isCompact_closure_range`, `isPNuclearHolomorphic_iff_exists_compact_isPIntegralHolomorphic`, `pNuclearBoundedHolomorphicIdeal_le_pIntegral`, `pIntegralHolomorphicNorm_le_pNuclearHolomorphicNorm`, `isPNuclearHolomorphic_iff_isPIntegralHolomorphic_of_finiteDimensional`, `pNuclearHolomorphicNorm_eq_pIntegralHolomorphicNorm_of_finiteDimensional`, `locallyCompactBoundedHolomorphicIdeal_ne_compact`, `locallyCompactBoundedHolomorphicIdeal_ne_comp_compact`, `locallyWeaklyCompactBoundedHolomorphicIdeal_ne_weaklyCompact`, `locallyWeaklyCompactBoundedHolomorphicIdeal_ne_comp_weaklyCompact`, `pNuclearHolomorphic_nonvacuity_witness` |
| §4 Bounded-Holomorphic Dual Ideals | Def. 4.1–4.2, , Cor. 4.4–4.5 | `Papers.arxiv_2209_02956.DualIdeal` | `holomorphicTranspose`, `norm_holomorphicTranspose`, `predualDualEquiv_comp_holomorphicTranspose`, `dualBoundedHolomorphicMem`, `dualBoundedHolomorphicNorm`, `dualBoundedHolomorphicMem_iff_linearization_mem_dual`, `dualBoundedHolomorphicNorm_eq_dual_opNorm_linearization`, `dualBoundedHolomorphicIdeal`, `dualNormedBoundedHolomorphicIdeal`, `dualBanachBoundedHolomorphicIdeal`, `dualBoundedHolomorphicIdeal_eq_comp`, `dualBoundedHolomorphicNorm_eq_compNorm`, `dualNormedBoundedHolomorphicIdeal_eq_comp`, `dualBanachBoundedHolomorphicIdeal_eq_comp`, `finiteRankBoundedHolomorphicIdeal_eq_dual` .. `weaklyCompactBoundedHolomorphicIdeal_eq_dual`, `oneIntegralBoundedHolomorphicIdeal_eq_dual`, `oneIntegralBanachBoundedHolomorphicIdeal_eq_dual`, `dualBoundedHolomorphicIdeal_nonvacuity_witness` |

## Formalization Notes

None.

## Shared Mathematical Prerequisites (`PaperLib.Analysis.BanachIdeal.*`)

Paper-independent operator ideal foundations used across these modules are formalized in `PaperLib/Analysis/BanachIdeal/`:

- `PaperLib.Analysis.BanachIdeal.Basic`: `OperatorIdeal`, `NormedOperatorIdeal`, `BanachOperatorIdeal`, dual operator ideals, `finiteRankIdeal`, `approximableIdeal`, `compactIdeal`, `separableIdeal`, `weaklyCompactIdeal`, injectivity/surjectivity, and Pietsch Prop. 4.4.7 self-duality.
- `PaperLib.Analysis.BanachIdeal.WeakCompactHull`: complex balanced convex hulls, Krein's theorem on weak compactness of closed balanced convex hulls, and hull transfer criteria.
- `PaperLib.Analysis.BanachIdeal.Rosenthal`: Rosenthal sets, Rosenthal's $\ell_1$ dichotomy, and `IsRosenthalOperator` stability properties.
- `PaperLib.Analysis.BanachIdeal.RosenthalIdeal`: the closed, injective, and surjective Banach operator ideal `rosenthalBanachIdeal` ($\mathcal{R}$) with $\mathcal{W} \subseteq \mathcal{R}$.
- `PaperLib.Analysis.BanachIdeal.Asplund`: Asplund sets and the Banach ideal $\mathcal{A}$ of Asplund operators.
- `PaperLib.Analysis.BanachIdeal.PIntegral`: $p$-integral operators $(\mathcal{I}_p, \iota_p)$ ($1 \le p \le \infty$) and isometric self-duality $(\mathcal{I}_1, \iota_1)^{\mathrm{dual}} = (\mathcal{I}_1, \iota_1)$.
- `PaperLib.Analysis.BanachIdeal.PNuclear`: $p$-nuclear operators $(\mathcal{N}_p, \nu_p)$ ($1 \le p < \infty$).
- `PaperLib.Analysis.BanachIdeal.PIntegralNuclear`: inclusion $\mathcal{N}_p \le \mathcal{I}_p$, factorization $\mathcal{N}_p = \mathcal{K} \circ \mathcal{I}_p$, and finite-dimensional isometric coincidence $\mathcal{N}_p(E, F) = \mathcal{I}_p(E, F)$.
- `PaperLib.Analysis.BanachIdeal.MujicaLinearization`: Mujica's geometric predual $\mathcal{G}^\infty(U)$, universal mapping $g_U : U \to \mathcal{G}^\infty(U)$, linearization equivalence $H^\infty(U, F) \simeq_{\mathrm{li}} \mathcal{L}(\mathcal{G}^\infty(U), F)$, and predual functoriality $\widehat{h}$.
