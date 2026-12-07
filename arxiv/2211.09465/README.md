# Incidences of Cubic Curves in Finite Fields (`arxiv-2211.09465`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Audie Warren, *Incidences of Cubic Curves in Finite Fields* (`cubicpaper.tex`).

## Source & Attribution

- **Title**: *Incidences of Cubic Curves in Finite Fields*
- **Author(s)**: Audie Warren
- **Copyright**: Copyright © 2022 Audie Warren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09465 (`arXiv:2211.09465v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Over a prime field $\mathbb{F}_p$ (`ZMod p`), Warren proves upper bounds on the number of point–curve incidences $I(P, C)$ between a finite point set $P \subseteq \mathbb{F}_p^2$ satisfying $|P| \le p^{15/13}$ and a finite family $C$ of $\mathbb{F}_p$-irreducible affine plane cubic curves:

- **Dualized prime-field cubic incidence bound**:
  $$I(P, C) \ll (|P||C|)^{39/43} + |P|^{71/43}|C|^{28/43} + |C|.$$
- **Augmented prime-field cubic incidence bound**:
  $$I(P, C) \ll \min\bigl\{(|P||C|)^{39/43},\, |P||C|^{9/10},\, |P|^{1/2}|C|\bigr\} + |P| + |C|,$$
  which strictly improves upon the Kővári–Sós–Turán bounds throughout the range $|P|^{35/8} \le |C| \le |P|^{40/3}$.

Every algebraic-geometric ingredient of the proof — the canonical projective bivariate curve carrier `AffinePlaneCurve F`, bivariate Bézout bounds, Kővári–Sós–Turán bounds for lines and irreducible cubics, projective dualization to $\mathbb{P}^9(F) = \mathrm{Projectivization}\ F\ (\mathrm{CubicCoeffSpace}\ F)$ (`finrank = 10`, noted in `cubicpaper.tex` line 99 as $\mathbb{P}(\mathbb{F}_p^9)$ while listing all $\binom{3+2}{2} = 10$ homogeneous coordinates), characteristic-free $7$- and $8$-point Cayley–Bacharach independent-condition theorems (holding over *every* field `F`, removing the large-field restriction of Eisenbud–Green–Harris), the $2$-flat dichotomy for $\pi_S = \phi(\Gamma_S)$, and the $\le 2$ fiber multiplicity and $\frac{k-7}{2}$-richness transfer for the dual line map $\psi$ — is formalized over an arbitrary `[Field F]`.

## Module Structure

All Lean declarations in this package reside in `namespace Papers.arxiv_2211_09465`.

- `Papers/arxiv_2211_09465.lean`: Umbrella module re-exporting all six modules below.
- `Papers/arxiv_2211_09465/Defs.lean`: Canonical curve carrier `AffinePlaneCurve F` (`Projectivization F (MvPolynomial (Fin 2) F)`), principal-ideal characterization, point membership, scalar-invariant `degree` and `IsIrreducible`, degree predicates (`IsLine`, `IsConic`, `IsCubic`), and the equivalence `affineLineEquiv F : FiniteFieldIncidence.AffineLine F ≃ {γ : AffinePlaneCurve F // γ.IsLine}`.
- `Papers/arxiv_2211_09465/PlaneCurve.lean`: Bivariate Bézout bounds (`card_inter_le_nine_of_isCubic`), `curveIncidences`, the real planar Szemerédi–Trotter bound, Kővári–Sós–Turán bounds for lines and irreducible cubics, the reducible cubic sharpness construction achieving $I(P, C) = |P||C|$, and rich-curve / $7$-tuple double-counting.
- `Papers/arxiv_2211_09465/RichPoints.lean`: Stevens–de Zeeuw $t$-rich point bound, prime-field point–line incidence bound, projective $2$-flat $t$-rich point bound (`exists_const_card_richProjPoints_in_twoFlat_le`), and a `ZMod 3` witness.
- `Papers/arxiv_2211_09465/CubicGraph.lean`: Line-curve Stevens–de Zeeuw bridges onto `AffinePlaneCurve (ZMod p)`, Kővári–Sós–Turán crossover and improvement regime inequalities ($|P|^{35/8} \le |C| \le |P|^{40/3}$), depressed cubic graph curves $Y = X^3 + a X + b$, and a `ZMod 11` witness.
- `Papers/arxiv_2211_09465/CayleyBacharach.lean`: Projective dualization (`CubicCoeffSpace`, `dualPoint`, `dualPointEquiv`, `pointHyperplane`, `pointsSubspace`), characteristic-free $7$- and $8$-point independent cubic conditions, the $2$-flat intersection dichotomy, dual projective lines `dualLine` and `dualLineFamily`, fiber multiplicity $\le 2$, and exact real and natural-number $\frac{k-7}{2}$ richness transfer.
- `Papers/arxiv_2211_09465/MainTheorem.lean`: Local $7$-point $k$-rich cubic bound, global $k$-rich cubic bound, dyadic decomposition, the main prime-field cubic incidence bounds (`exists_const_curveIncidences_cubics_le_main2` and `exists_const_curveIncidences_cubics_le_main1`, alongside parameterized-cutoff variants), and the full joint non-vacuity witness `witness_zmod11_full_cubic_incidences` over `ZMod 11`.

## Source Correspondence

| Source item (`cubicpaper.tex`) | Lean declaration(s) in `Papers.arxiv_2211_09465` |
|:--- |:--- |
| Incidence definition $I(P, C)$ (line 47) | `AffinePlaneCurve`, `AffinePlaneCurve.curveIncidences` |
| Theorem 1 — Szemerédi–Trotter (, line 49) | `AffinePlaneCurve.exists_const_curveIncidences_real_lines_le_szemerediTrotter` |
| Equation (1) — Stevens–de Zeeuw bound (, line 56) | `exists_const_pointLineIncidences_le_stevensDeZeeuw`, `AffinePlaneCurve.exists_const_curveIncidences_lines_le_stevensDeZeeuw` |
| Kővári–Sós–Turán bound for lines (line 60) | `AffinePlaneCurve.curveIncidences_lines_le_kst` |
| Theorem 2 — main augmented cubic bound (, line 67) | `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main1`, `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main1_of_le_mul` |
| Theorem 3 — dualized cubic bound (, line 74) | `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main2`, `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main2_of_le_mul` |
| Bézout $\le 9$ & KST cubic bounds (lines 78–79) | `AffinePlaneCurve.card_inter_le_nine_of_isCubic`, `AffinePlaneCurve.curveIncidences_cubics_le_kst_nine_tenths`, `AffinePlaneCurve.curveIncidences_cubics_le_kst_half`, `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_kst` |
| Improvement range $|P|^{35/8} \le |C| \le |P|^{40/3}$ (lines 80–82) | `AffinePlaneCurve.cubic_main2_or_kst_half_le_main1_term`, `AffinePlaneCurve.cubic_incidence_improvement_regime` |
| Reducible cubic sharpness $I(P, C) = |P||C|$ (line 84) | `AffinePlaneCurve.exists_reducible_cubics_full_incidences` |
| Equation (2) — $7$-tuple counting (, line 95) | `AffinePlaneCurve.card_richCurves_le_sum_powersetCard_seven`, `AffinePlaneCurve.exists_const_card_richCurves_le_sum_powersetCard_seven` |
| Dualization $\phi$, $\pi_q$, $\pi_S = \phi(\Gamma_S)$ (lines 99–108) | `AffinePlaneCurve.dualPointEquiv`, `AffinePlaneCurve.pointHyperplane`, `AffinePlaneCurve.pointsSubspace_eq_biInf_pointHyperplane`, `AffinePlaneCurve.coe_pointsSubspace_eq_image_dualPointEquiv` |
| Lemma 1 — $2$-flat dichotomy (, line 109) | `AffinePlaneCurve.finrank_pointsSubspace_eq_three_or_richCurvesThrough_eq_empty`, `AffinePlaneCurve.isCubic_of_mem_pointsSubspace_of_richCurvesThrough_nonempty` |
| Proposition 1 — $7$- & $8$-point conditions (, line 113) | `AffinePlaneCurve.imposesIndependentCubicConditions_of_card_seven`, `AffinePlaneCurve.finrank_pointsSubspace_of_card_seven`, `AffinePlaneCurve.imposesIndependentCubicConditions_of_card_eight`, `AffinePlaneCurve.finrank_pointsSubspace_of_card_eight` |
| Dual lines $\psi$, multiplicity $\le 2$, $\frac{k-7}{2}$-richness (lines 127–135) | `AffinePlaneCurve.dualLine_le_and_finrank_eq_two`, `AffinePlaneCurve.mem_dualLine_dualPoint_iff_of_mem_richCurvesThrough`, `AffinePlaneCurve.ncard_dualLine_fiber_le_two`, `AffinePlaneCurve.div_two_sub_seven_le_ncard_dualLineFamily`, `AffinePlaneCurve.richness_dualPoint_in_dualLineFamily` |
| Corollary 1 — Stevens–de Zeeuw $t$-rich points (, line 136) | `exists_const_card_richPoints_le_stevensDeZeeuw`, `exists_const_card_richProjPoints_in_twoFlat_le`, `AffinePlaneCurve.exists_const_card_richCurvePoints_le_stevensDeZeeuw` |
| Local $|C_{k,S}|$, global $|C_k|$, and dyadic bounds (lines 143–156) | `AffinePlaneCurve.exists_const_card_richCurvesThrough_le`, `AffinePlaneCurve.exists_const_card_richCurves_le`, `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_dyadic` |
