# Percolation and Dissolution of Borromean Networks (`arXiv:2206.13571v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the graph-theoretic lattice models, connectivity invariants, exact dissolution probabilities, and comparison theorems from Donald G. Ferschweiler, Ryan Blair, and Alexander R. Klotz, *"Percolation and Dissolution of Borromean Networks"*.

## Source & Attribution

- **Title**: *Percolation and Dissolution of Borromean Networks*
- **Author(s)**: Donald G. Ferschweiler, Ryan Blair, Alexander R. Klotz
- **Copyright**: Copyright © 2022 Donald G. Ferschweiler, Ryan Blair, Alexander R. Klotz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13571 (`arXiv:2206.13571v1`); DOI: https://doi.org/10.1103/PhysRevE.107.024304; arXiv cond-mat.stat-mech (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, combinatorial counts, measure-theoretic identities, and analytic inequalities in `Papers.arxiv_2206_13571` are proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatic pillars.

- **Exact mathematical claims proved**:
  - Square-lattice Hopf, symmetric Borromean, and asymmetric $2 \times 2$ chainmail graph constructions on $\mathbb{Z} \times \mathbb{Z}$ and $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, including the exact $12$-triangle count per lattice site (`card_trianglesContaining`) and the $8$-vs.-$4$ sublattice triangle count (`card_chainmailTrianglesContaining`).
  - Triangle $3$-cliques, absence of $2$-site (dimer) Borromean connected components (`borromeanGraphZ2_no_dimer_component`, `borromeanRectGraph_card_component_one_or_ge_three`), exactness of two-stage Hopf-component clustering (`borromeanRectGraph_reachable_iff_induce_hopf`), one-site-wide Hopf bridge disconnection (`hopf_bridge_disconnects_borromean`, `hopf_two_column_bridge_disconnects_borromean`), and full translation/rotation symmetry of `borromeanGraphZ2` vs. sublattice symmetry breaking in `chainmailGraphZ2`.
  - Concrete realizations: the $16$-site Figure 2 (`mapping.png`) decomposition into sizes $10, 3, 1, 1, 1$; the $11$-site $7 \times 3$ Hopf bridge witness (`bridgeConfig`); the $2 \times 2$ chainmail contrast; and non-Brunnian single-site deletion witnesses (`full2x2_not_brunnian`, `fig2_triplet_removal_isolates`).
  - Ziff's doublet-to-triplet bridge probability $q^2 (1 - (1 - q)^4) < q^2$, strict monotonicity on $[0, 1]$, unique root in $[0, 1]$ (`ziffDoubletToTripletProb_unique_root`), and exact intermediate-value root bracket $(0.6004, 0.6005)$ at $q_c = 0.5927$.
  - Exact $\mathbb{Z}^2$-localization equivalences, configuration counts ($34$ of $2^8$ and $100$ of $2^{13}$), and Bernoulli product probabilities for Borromean singlets ($P_{1B}$), Borromean triplets ($P_{3B}$, repairing a typographical coefficient in Eq. (2)), Hopf singlets ($P_{1H}$), and Hopf triplets ($P_{3H}$, including `bernoulliHomMeasure_real_Z2_hopfTriplet` and `bernoulliHomMeasure_real_Z2_hopfTriplet_cluster`).
  - Global singlet dominance ($P_{1H} < P_{1B}$ on $(0, 1)$), global triplet-to-singlet ratio dominance ($P_{3B}/P_{1B} < P_{3H}/P_{1H}$ and $P_{3B}/P_{1B} < 3/25$ on $(0, 1)$, correcting a swapped-label remark in Section III.C), and the triplet mass-fraction crossing between $q = 1/10$ and $q = 2/5$ (`exists_tripletMassFrac_crossing`).
- **Computational simulation content outside formal proof scope**: Empirical Monte Carlo estimates of percolation thresholds ($q_c \approx 0.6075$ for the symmetric Borromean lattice, $0.5927$ for the square Hopf lattice, and $0.66$ for the asymmetric $2 \times 2$ chainmail lattice), finite-size scaling fits for the fractal dimension ($d_f \approx 91/48$) and Fisher cluster-size exponent ($\tau \approx -187/91$), and numerical simulation plots in Figures 3, 5, 6, and 7 are empirical computational observations outside formal proof scope.

## Formalization Notes

Two locally repairable statement discrepancies in `main.tex` (`arXiv:2206.13571v1`) are documented with machine-checked counterexamples and exact repaired proofs under standard Lean axioms:

1. **Coefficient of $p^{10} q^6$ in Equation (2) (`main.tex:212-216`, `arXiv:2206.13571v1`)**:
   Line 212 correctly states that $100$ of the $2^{13} = 8192$ configurations of the $13$ surrounding sites on a $4 \times 4$ grid isolate a given central L-shaped Borromean triplet, whereas Equation (2) (lines 214–216) prints $24 p^{10} q^6$ instead of $34 p^{10} q^6$ (yielding inner coefficient sum $90$ rather than $100$).
   - **Counterexamples**: `Papers.arxiv_2206_13571.borromeanTripletProb_printed_ne_exact`, `borromeanTripletProb_sub_printed` ($= 40 p^{10} q^6$), `borromeanTripletProb_printed_lt_exact`, `borromeanTripletProb_printed_ne_measure_half` (`SingletTriplet.lean`), and `bernoulliHomMeasure_real_Z2_borromeanTriplet_ne_printed` (`ZiffAndLocalization.lean`).
   - **Repaired formulation**: $P_{3B}(p, q) = 4(p^7 q^9 + 8 p^8 q^8 + 24 p^9 q^7 + 34 p^{10} q^6 + 24 p^{11} q^5 + 8 p^{12} q^4 + p^{13} q^3)$, proved in `card_isolatedBorromeanLTriplet_L0` ($= 100$), `bernoulliHomMeasure_real_isolatedBorromeanLTriplet_L0`, `bernoulliHomMeasure_real_isolatedBorromeanLTriplet_union` (`SingletTriplet.lean`), and `bernoulliHomMeasure_real_Z2_borromeanTriplet` (`ZiffAndLocalization.lean`).

2. **Swapped Borromean and Hopf labels in triplet-to-singlet ratio prose (`main.tex:219`, `arXiv:2206.13571v1`)**:
   Describing Figure 6 (right panel, *"Triplets per Singleton"*), line 219 writes *"with the ratio for Borromean networks peaking close to 20% near $q=0.4$, but only 10% for Hopf networks"*, reversing the two networks relative to the Abstract (`main.tex:21`), Figure 6 (`SpectrumCombo200.png`), and the exact formulas.
   - **Counterexamples and repaired bounds**: For all $q \in (0, 1)$, `borromeanTripletToSingletRatio_lt_hopf` proves $P_{3B}/P_{1B} < P_{3H}/P_{1H}$, `borromeanTripletToSingletRatio_lt_three_div_25` proves $P_{3B}/P_{1B} < 3/25 = 12\%$, `hopfTripletToSingletRatio_lt_one_fifth` proves $P_{3H}/P_{1H} < 1/5 = 20\%$, and `tripletToSingletRatio_at_two_fifths` (`HopfComparison.lean`) evaluates $P_{3B}(3/5, 2/5)/P_{1B}(3/5, 2/5) = 415152/4053125 < 11/100$ vs. $P_{3H}(3/5, 2/5)/P_{1H}(3/5, 2/5) = 2808/15625 > 17/100$.

## Module Map

- [Papers/arxiv-2206.13571.lean](Papers/arxiv_2206_13571/): package umbrella re-exporting all seven modules.
- [Defs.lean](Papers/arxiv_2206_13571/Defs.lean): `IsRightAngleCorner`, `IsUnitRightTriangle`, `trianglesContaining` (`= 12`), `hopfGraphZ2`, `borromeanGraphZ2`, `hopfRectGraph`, `borromeanRectGraph`, `ChainmailColor`, `IsChainmailTriangle`, `card_chainmailTrianglesContaining` ($8$ vs. $4$), `chainmailGraphZ2`, and `chainmailRectGraph`.
- [ChainmailSymmetry.lean](Papers/arxiv_2206_13571/ChainmailSymmetry.lean): `chainmailGraphZ2_le_borromean`, `chainmailRectGraph_le_borromean`, `chainmailGraphZ2_not_adj_blue_yellow`, `borromeanGraphZ2_translateIso`, `borromeanGraphZ2_rotate90Iso`, `chainmailGraphZ2_evenTranslateIso`, and `chainmailGraphZ2_full_not_unit_shift_invariant`.
- [Connectivity.lean](Papers/arxiv_2206_13571/Connectivity.lean): `borromeanGraphZ2_triangle_clique`, `borromeanGraphZ2_no_dimer_component`, `borromeanRectGraph_card_component_one_or_ge_three`, `borromeanRectGraph_reachable_iff_induce_hopf`, `hopf_bridge_disconnects_borromean`, `hopf_two_column_bridge_disconnects_borromean`, and `borromeanGraphZ2_full_not_brunnian`.
- [Examples.lean](Papers/arxiv_2206_13571/Examples.lean): Figure 2 (`mapping.png`) cluster realization (`fig2Config`, component sizes $10, 3, 1, 1, 1$), $7 \times 3$ Hopf bridge witness (`bridgeConfig`), $2 \times 2$ unit-cell chainmail contrast (`full2x2Config`), and non-Brunnian/dimer witnesses (`full2x2_not_brunnian`, `fig2_triplet_removal_isolates`, `hopfDimerConfig`).
- [SingletTriplet.lean](Papers/arxiv_2206_13571/SingletTriplet.lean): `ziffDoubletToTripletProb`, `IsIsolatedBorromean3x3` ($34$ of $2^8$), `borromeanSingletProb` ($P_{1B}$), `IsIsolatedBorromeanLTriplet` ($100$ of $2^{13}$), `borromeanTripletProb` ($P_{3B}$), and `borromeanTripletProb_printed_ne_exact`.
- [ZiffAndLocalization.lean](Papers/arxiv_2206_13571/ZiffAndLocalization.lean): infinite-lattice $\mathbb{Z} \times \mathbb{Z}$ cluster localization equivalences and Bernoulli product probabilities for Ziff's doublet-to-triplet bridge, Borromean singlets ($P_{1B}$), and all four central Borromean L-triplets ($P_{3B}$).
- [HopfComparison.lean](Papers/arxiv_2206_13571/HopfComparison.lean): `hopfSingletProb` ($P_{1H}$), `hopfTripletProb` ($P_{3H}$), `IsIsolatedHopf3x3`, `IsHopfComponent`, `bernoulliHomMeasure_real_Z2_hopfTriplet`, `bernoulliHomMeasure_real_Z2_hopfTriplet_cluster`, `ziffDoubletToTripletProb_strictMonoOn`, `ziffDoubletToTripletProb_bracket`, `ziffDoubletToTripletProb_unique_root`, `hopfSingletProb_lt_borromeanSingletProb`, `borromeanTripletToSingletRatio_lt_hopf`, `borromeanTripletToSingletRatio_lt_three_div_25`, `tripletToSingletRatio_at_two_fifths`, `exists_tripletMassFrac_crossing`, and triplet mass-fraction comparison theorems.

## Canonical Upstream Carriers Reused

- `PaperLib.Combinatorics.Grid.Polyomino`: `Combinatorics.Grid.gridGraphZ2` and adjacency API.
- `PaperLib.Combinatorics.Grid.RectGrid`: `Combinatorics.Grid.rectGridGraph`, `rectGridDist`, and `rectGridToZ2Embedding`.
- `PaperLib.Probability.Percolation.BernoulliProduct`: `ProbabilityTheory.bernoulliHomMeasure`, `splitSetMeasurableEquiv`, `bernoulliProdMeasure_real_singleton`, and `map_piCongrLeft_bernoulliProdMeasure`.
