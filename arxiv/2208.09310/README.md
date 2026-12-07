# Lean 4 Formalization: *A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Combinatorial Proof of Buryak-Feigin-Nakajima*
- **Author(s)**: Eve Vidalis
- **Copyright**: Copyright © 2023 Eve Vidalis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09310 (`arXiv:2208.09310v2`, `arXiv:2208.09310`); DOI: https://doi.org/10.37236/11489; The Electronic Journal of Combinatorics (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all definitions, constructions, lemmas, propositions, theorems, corollaries,
and worked examples (including §6.3) of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), using `sorry`-free proofs verified entirely under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations specific to the paper live inside `namespace Papers.arxiv_2208_09310`, built on
Mathlib's `YoungDiagram` and power-series APIs, `TauCeti`, and the reusable directed multigraph /
van Aardenne-Ehrenfest–de Bruijn tour–arborescence module in `PaperLib`. Nine minor source-text
typographical or boundary discrepancies uncovered during formalization are documented with explicit
Lean witnesses and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

### Reusable `PaperLib` Infrastructure

- [`PaperLib/Combinatorics/MatrixTree/EulerianTour.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/MatrixTree/EulerianTour.lean):
  Arc reversal (`DirectedMultigraph.op`), rooted out-arborescences (`DirectedMultigraph.IsOutTree`)
  and reversal duality, balanced directed multigraphs (`DirectedMultigraph.IsTGraph`), anchored
  Eulerian tours (`DirectedMultigraph.IsAnchoredEulerianTour`), local arrival assignments, and the
  van Aardenne-Ehrenfest–de Bruijn correspondence (`isOutTree_firstArrivalTreeEdges_of_tour`,
  `existsUnique_anchoredEulerianTour_of_isOutTree`, `exists_anchoredEulerianTour_arrivalList_iff`).

### Paper Export & Modules (`Papers/arxiv-2208.09310`)

- [`Papers/arxiv-2208.09310.lean`](Papers/arxiv_2208_09310/): Root umbrella importing all 23 modules
  of `Papers.arxiv_2208_09310`.
- [`BoundaryGraph.lean`](Papers/arxiv_2208_09310/BoundaryGraph.lean): §§2.1–2.2a — SE directed multigraphs, complete
  circuits, boundary multigraph $b(\mu)$, hook-length boundary inversions, rim hooks, and
  eventually-SE sequences (`SEDir`, `SEMultigraph`, `boundaryGraph`, `boundaryTour`,
  `boundarySeqEquiv`, `cellsHookLengthEquivBoundaryInversions`).
- [`AbacusCore.lean`](Papers/arxiv_2208_09310/AbacusCore.lean): §2.2b — $c$-abacus multigraph $M_c(\mu)$, runner charges,
  charge-lattice bijection, $c$-cores, and $c$-quotients (`IsCCoreOf`, `abacusGraph`, `cCore`,
  `coreChargeSubmoduleLinearEquiv`, `parCoreFinset`, `cQuotientEquiv`).
- [`GlaisherMap.lean`](Papers/arxiv_2208_09310/GlaisherMap.lean): §2.3a — Part multiplicities $m_d(\lambda)$,
  $\lambda^{c*}_\square$, $c$-restricted partitions $K_c$, Walsh–Warnaar/Glaisher map $G_c$, and
  core preservation (`partMult`, `divCParts`, `IsCRestricted`, `glaisherMapGc`, `glaisherMapGcCore`,
  `glaisherMapGc_example_three`).
- [`GlaisherSeries.lean`](Papers/arxiv_2208_09310/GlaisherSeries.lean): §2.3b — Formal power-series convergence guards and
  generating functions over $\mathrm{Par}$, $\mathrm{Par}^c_\mu$, $K_c \cap \mathrm{Par}^c_\mu$,
  and Theorem 2.13 (`tsum_parCore_card`, `tsum_isCRestricted_parCore_card`,
  `tsum_parCore_card_divCParts`).
- [`ArmLegStatistics.lean`](Papers/arxiv_2208_09310/ArmLegStatistics.lean): §§3.1–3.2a — Extended-real arm–leg ratio
  statistics $h^\pm_{x,c}$, boundary evaluations, critical rationals $C(n)$, and Proposition 3.4
  (`hPlus`, `hMinus`, `criticalRationals`, `tsum_parCore_hPlus_of_rat_equidist`,
  `tsum_parCore_hMinus_of_rat_equidist`).
- [`SlopeStatistics.lean`](Papers/arxiv_2208_09310/SlopeStatistics.lean): §§3.2b–3.3 — Statistics $\mathrm{crit}^\pm$,
  $\mathrm{mid}$, Proposition 3.5 bijection criteria, Buryak–Feigin–Nakajima reduction
  ($r + s \mid c$), and sum-over-$c$-cores reduction (`critPlus`, `critMinus`, `midStat`,
  `sum_parCoreFinset_hPlus_eq_hMinus_of_bijections`, `tsum_youngDiagram_card_critPlus_of_parCore`).
- [`Multigraph.lean`](Papers/arxiv_2208_09310/Multigraph.lean): §4.1 — Multigraph $M_{r,s,c}(\lambda)$, $(r,s,c)$-tour,
  flow conservation, unique strip lattice representatives, and $c$-core determination
  (`mrscGraph`, `mrscTour`, `mrscEin`, `mrscSin`, `SameMrscGraph.cCore_eq`,
  `existsUnique_lattice_point_mrsc_strip_int`).
- [`RscOrder.lean`](Papers/arxiv_2208_09310/RscOrder.lean): §4.2 — Point order $<_{r,s,c}$, addable corners, minimal-weight
  successors $<'_{r,s,c}$, partition order $<_{r,s,c}$, accumulation points, and triangular diagrams
  $\lambda_{r,s,k}$ (Propositions 4.7 and 4.9: `rscPointLt`, `IsRscSucc`, `RscLt`, `rskDiagram`,
  `isRscAccumulationPoint_rskDiagram`, `lt_rskDiagram_iff_rscLt`).
- [`AccumulationSuccessors.lean`](Papers/arxiv_2208_09310/AccumulationSuccessors.lean): §4.3 — Multigraph invariance along
  $\lambda_{r,s,k}$, above-diagonal step bounds, successor graph maps, and determination of
  $|\lambda|$ (`eq_rskDiagram_of_sameMrscGraph`, `IsMrscGraphSuccAt`,
  `existsUnique_isRscSucc_and_sameMrscGraph`, `SameMrscGraph.card_eq`).
- [`SuccessorDifferences.lean`](Papers/arxiv_2208_09310/SuccessorDifferences.lean): Prop. 4.1, Cors. 4.5–4.6, §6.1 —
  Boundary-inversion formulas for $\mathrm{crit}^\pm$ and $\mathrm{mid}$, Example 6.2
  (`example_six_two_counts`), Proposition 6.3 (`midStat_addCorner_sub` and
  `middifference_counterexample_c_eq_one`), and Proposition 6.5 (`critPlus_add_critMinus_addCorner_sub`).
- [`CtotFormula.lean`](Papers/arxiv_2208_09310/CtotFormula.lean): §§6.1–6.2 — Corollaries 6.4 and 6.6
  (`SameMrscGraph.midStat_eq`, `SameMrscGraph.critPlus_add_critMinus_eq`), Proposition 6.7
  (`critPlus_add_critMinus_eq_nat_of_rscLt_rskDiagram`), directed walks (`MrscDirectedWalk`), and
  Proposition 6.8 (`cylWindingNumber_eq_iff`, `windingNumber_verbatim_counterexample`).
- [`ArrivalWords.lean`](Papers/arxiv_2208_09310/ArrivalWords.lean): §5.1 — Explicit computable arrival words along
  $M_{r,s,c}(\lambda)$ (`mrscArrivalIndices`, `mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram`,
  `maxTopRightWeight`).
- [`CutoffGraph.lean`](Papers/arxiv_2208_09310/CutoffGraph.lean): §5.2 — Finite cutoff multigraph $M^{\le k}$, anchored
  Eulerian tour (`cutoffTour`), $T$-graph balance, and first-arrival out-arborescence
  (`cutoffTreeEdges`, `cutoffTreeDist`).
- [`CutoffRealizability.lean`](Papers/arxiv_2208_09310/CutoffRealizability.lean): §§5.1–5.2 — Finite-cutoff tour and
  out-arborescence realizability (`exists_youngDiagram_cutoff_iff`) and injectivity of
  `mrscArrivalWord r s c` (`mrscArrivalWord_injective`).
- [`FirstArrivalTree.lean`](Papers/arxiv_2208_09310/FirstArrivalTree.lean): §5.2 — Infinite-ray analysis (`YRay`) and
  Proposition 5.5 (`exists_youngDiagram_mrscArrivalWord_eq_iff`).
- [`SwitchVertices.lean`](Papers/arxiv_2208_09310/SwitchVertices.lean): §5.2 — Definition 5.6 switch, eastern, and southern
  vertices in $M^{\le k}$ (`IsSwitchVert`, `IsSwitchVertLiteral`, `IsCutoffEastern`,
  `IsCutoffSouthern`, `cutoffTreeDist_le_yAxis`).
- [`SwitchInvariance.lean`](Papers/arxiv_2208_09310/SwitchInvariance.lean): §§5.2 & 6.3 — Cutoff-$k$ invariance and global
  vertex classification (`isSwitchVert_iff_of_cutoff`, `IsMrscSwitch`, `IsEasternVert`,
  `IsSouthernVert`, `not_isMrscSwitch_of_gt_rskDiagram`).
- [`Involution.lean`](Papers/arxiv_2208_09310/Involution.lean): §5.3 & Prop. 6.10 setup — The involution $I_{r,s,c}$
  (`irsc`, `irsc_involutive`, `irsc_cCore_eq`, `irsc_card_eq`, `irsc_midStat_eq`,
  `irsc_critPlus_add_critMinus_eq`, `irscEquivParCore`) and local arrival-word inversion sums.
- [`InvolutionExamples.lean`](Papers/arxiv_2208_09310/InvolutionExamples.lean): §5 — Counterexample to literal Definition 5.6
  (`switchVertLiteral_counterexample`), Example 5.1 (`example_five_one_fillinaxes`), and Example 5.7
  (`example_five_seven_big_tree`).
- [`TreeDistances.lean`](Papers/arxiv_2208_09310/TreeDistances.lean): §6.3 — Proposition 6.9 (`di-di-1`) on first-arrival
  tree distance differences along the cutoff tour via cylindrical winding numbers and tree-path
  non-crossing (`cutoffTour_dist_sub_cases`).
- [`MainTheorem.lean`](Papers/arxiv_2208_09310/MainTheorem.lean): §§1, 3, 6.3 — Proposition 6.10 (`critPlus_irsc_eq_critMinus`,
  `hPlus_div_irsc_eq_hMinus_div`), unconditional Theorem 3.3 (`sum_parCoreFinset_pow_hPlus_eq_hMinus`),
  unconditional Theorem 3.2 (`tsum_parCore_hPlus`, `tsum_parCore_hMinus`), and Corollary 3.6 /
  Buryak–Feigin–Nakajima eq. (1) (`tsum_youngDiagram_card_critPlus_of_add_dvd`,
  `tsum_youngDiagram_card_critMinus_of_add_dvd`).
- [`ExtendedExampleCore.lean`](Papers/arxiv_2208_09310/ExtendedExampleCore.lean): §6.3 (part 1) — Computable `ofRowLens`
  cell/arm/leg/hook helpers, enumeration of $\mathrm{Par}^2_{(2,1)}(7)$
  (`parCoreFinset_two_extMu_seven`), even-hook boxes (Fig. `extex`), critical rationals, and
  values/distributions of $h^\pm_{x,2}$ at slopes `4`, `3`, `1`, `1/3`, `0`.
- [`ExtendedExample.lean`](Papers/arxiv_2208_09310/ExtendedExample.lean): §6.3 (part 2) — Arrival-word tables and
  `irsc 3 1 2 extPart61 = extPart43` (`extEx_six_one_arrivalWords_and_irsc`), step-by-step
  slope-shift identities (`extEx_step_chain_identities`), full involution tables under $I_{3,1,2}$,
  $I_{1,1,2}$, $I_{1,3,2}$, composite orbits (`extEx_composite_orbits`), and all-slope
  equidistribution over $\mathrm{Par}^2_{(2,1)}(7)$ (`extEx_equidistribution_all_pos`).

## Formalization Notes

This file records verified discrepancies in Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima*, Electronic Journal of Combinatorics (2023),
`https://doi.org/10.37236/11489`, source file
`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`
(`arXiv:2208.09310v2`). Every item below is a minor notational, typographical, or boundary
discrepancy; the formalization verifies the exact behaviors under standard Lean axioms and proves
the sharp repaired statements together with all downstream theorems.

1. **§1, Equations (1) and (6) (`L239`, `L256`): `q`/`t` symbol transposition**
   - *Source text*: Equations (1) and (6) transpose the formal variables `q` and `t` relative to
     the §3.3 specialization (`L1161`) and Theorems 3.2–3.3 (`L1078–1086`).
   - *Lean formalization*: `Papers.arxiv_2208_09310.tsum_youngDiagram_card_critPlus_of_add_dvd`
     and `Papers.arxiv_2208_09310.tsum_youngDiagram_card_critMinus_of_add_dvd` (`MainTheorem.lean`),
     together with `tsum_parCore_hPlus`, `tsum_parCore_hMinus`, and
     `sum_parCoreFinset_pow_hPlus_eq_hMinus`, use the consistent `q^{|\lambda|} t^{h^\pm}`
     convention matching §3.3 and Theorems 3.2–3.3.

2. **§2.3, Worked example for $G_3$ (`L944`): transposed part order in second component**
   - *Source text*: Line `L944` writes $G_3(\lambda) = ((4,4,2), (7,7,3,4,1))$ with parts `3, 4`
     out of non-increasing partition order, whereas the caption of Figure 2 (`L1001`) writes the
     properly ordered partition $((4,4,2), (7,7,4,3,1))$.
   - *Lean formalization*: `Papers.arxiv_2208_09310.glaisherMapGc_example_three`
     (`GlaisherMap.lean`) proves `G_3(7,7,4^7,3,2^3,1) = ((4,4,2), (7,7,4,3,1))`.

3. **§5.1, Example 5.1 (`fillinaxes`, `L1697–1698`, `L1708`, `L1772`, `L1784`, `L1810`): arrival-word
   table and divisibility typos**
   - *Source text*: The table in `L1697–1698` writes `(26, [0]) ↦ SE` and `(29, [0]) ↦ SS`, while
     `L1784` writes `SE` at `(26, [0])` and `L1772`/`L1810` write `SSE` at `(27, [1])`; additionally,
     `L1708` prints `3 ∤ w` instead of `2 ∤ w` (`s ∤ w` from `L1685`) in the `S`-branch condition.
   - *Lean formalization*: `Papers.arxiv_2208_09310.example_five_one_fillinaxes`
     (`InvolutionExamples.lean`) verifies the exact arrival words `(26, [0]) ↦ [.east, .south]`
     (`ES`, matching `L1744`), `(27, [1]) ↦ [.south, .east, .south]` (`SES`, matching `L1731`),
     and `(29, [0]) ↦ [.east, .east]` (`EE`, matching `L1768`/`L1808`), together with the general
     `boringArrivalWord` cutoff above weight `30`.

4. **§5.2, Definition 5.6 (`L1921`): omitted incoming-edge existence condition for switch vertices**
   - *Source text*: The literal wording of Definition 5.6 requires only that `(v + r, [i - 1])` and
     `(v - s, [i - 1])` exist as vertices of $M_{r,s,c}(\lambda)$ at equal first-arrival tree
     distance, without explicitly requiring that `(v, [i])` actually receive both an east edge and a
     south edge (`0 < mrscEin` and `0 < mrscSin`).
   - *Lean counterexample & repair*: `Papers.arxiv_2208_09310.switchVertLiteral_counterexample`
     (`InvolutionExamples.lean`) proves that `(3, [2])` in $M^{\le 6}_{1,1,3}((1,1))$ satisfies the
     literal vertex-only predicate (`IsSwitchVertLiteral`) while having `mrscSin = 0` and failing
     `IsSwitchVert`. `Papers.arxiv_2208_09310.IsSwitchVert` (`SwitchVertices.lean`) and
     `Papers.arxiv_2208_09310.IsMrscSwitch` (`SwitchInvariance.lean`) include the incoming-edge
     existence conditions needed for §5.3 and Proposition 6.10.

5. **§6.1, Example 6.2 (`L2108`): outgoing east count at `(7, [1])` on `(4, 2)`**
   - *Source text*: Line `L2108` computes $\mathrm{Eout}^+(7, [1]) = 1$ (giving total
     `1 * 1 + 1 = 2`), omitting the second outgoing east edge from `(1, 2)` alongside `(7, 0)`.
   - *Lean verification*: `Papers.arxiv_2208_09310.example_six_two_counts`
     (`SuccessorDifferences.lean`) proves `mrscEinBefore 3 1 2 lam 0 (7, 1) = 1`,
     `mrscSoutAfter 3 1 2 lam 0 (7, 1) = 1`, `mrscEout 3 1 2 lam (7, 1) = 1`, and
     `mrscEout 3 1 2 lam' (7, 1) = 2` (for `lam = (4, 1)` and `lam' = (4, 2)`), giving
     `mrscEinBefore * mrscSoutAfter + mrscEout lam' = 1 * 1 + 2 = 3`.

6. **§6.1, Proposition 6.3 (`middifference`, `L2114`): omitted `+1` term when `c = 1`**
   - *Source text*: Line `L2114` omits the `+1` contribution when `c = 1`, where the added corner
     box of hook length `1` satisfies `c ∣ 1`.
   - *Lean counterexample & repair*: `Papers.arxiv_2208_09310.middifference_counterexample_c_eq_one`
     (`SuccessorDifferences.lean`) gives the counterexample `(r, s, c) = (1, 1, 1)` on `⊥ ↦ (1)`
     (difference `1` vs sum `0`). `Papers.arxiv_2208_09310.midStat_addCorner_sub` gives the exact
     formula with `if c = 1 then 1 else 0`, and `midStat_addCorner_sub_of_two_le` gives the paper's
     sum formula for `2 ≤ c`.

7. **§6.2, Proposition 6.8(2) (`winding numbers`, `L2344`): boundary inequalities on remainder `u`**
   - *Source text*: Line `L2344` writes `-m < u ≤ lcm(c, r + s) - m` for the remainder `u` when a
     vertex `(v, [i])` lies `m ∈ {1, ..., L}` (`L = lcm(c, r + s)`) lattice steps below the upper
     strip boundary.
   - *Lean counterexample & repair*: `Papers.arxiv_2208_09310.windingNumber_verbatim_counterexample`
     (`CtotFormula.lean`) constructs two explicit walks on `⊥` for `(r, s, c) = (3, 2, 2)`
     refuting `-m < u ≤ L - m` (both at `m = 10` and `m = 1`). The sharp characterizations are
     `m - L ≤ u < m` (`Papers.arxiv_2208_09310.cylWindingNumber_eq_iff`) and, equivalently in
     terms of steps `m_low = L - m` above the lower boundary, `-m_low ≤ u < L - m_low`
     (`Papers.arxiv_2208_09310.cylWindingNumber_eq_iff_stepsAbove`).

8. **§6.3, Extended example (`L2549–2550`): pre-$I_{3,1,2}$ arrival-word table for `(6, 1)`**
   - *Source text*: Lines `L2549–2550` print `(6, [0]) ↦ SSE` and `(8, [0]) ↦ E` in the table for
     `(6, 1)` prior to applying $I_{3,1,2}$.
   - *Lean verification*: `Papers.arxiv_2208_09310.extEx_six_one_arrivalWords_and_irsc`
     (`ExtendedExample.lean`) proves that the true arrival words matching Figure `multex1` and
     transforming into `(4, 3)`'s `SSE` and `EE` under $I_{3,1,2}$ are `(6, [0]) ↦ SES`
     (`[.south, .east, .south]`) and `(8, [0]) ↦ EE` (`[.east, .east]`).

9. **§6.3, Extended example (`L2622`): swapped signs at $h^\pm_{1,2}$ and $h^\pm_{1/3,2}$**
   - *Source text*: Line `L2622` writes `$h_{4,2}^+((6,1)) = h_{1,2}^+((2,2,2,1))$` (using
     $h^+_{1,2}$ in place of $h^-_{1,2}$) and `$h_{1,2}^+(\lambda) = h_{1/3,2}^-(\lambda)$`
     (swapping both signs relative to the true identity
     $h^-_{1,2}(\lambda) = h^+_{1/3,2}(\lambda)$).
   - *Lean counterexample & repair*: `Papers.arxiv_2208_09310.extEx_step_chain_identities`
     (`ExtendedExample.lean`) proves both counterexample inequalities
     `hPlus 1 2 extPart2221 ≠ hPlus 4 2 extPart61` and
     `hPlus 1 2 extPart43 ≠ hMinus (1 / 3) 2 extPart43`, together with the true slope-shift
     identities `∀ lam ∈ parCoreFinset 2 extMu 7, hMinus 3 2 lam = hPlus 1 2 lam`,
     `∀ lam ∈ parCoreFinset 2 extMu 7, hMinus 1 2 lam = hPlus (1 / 3) 2 lam`,
     `∀ lam ∈ parCoreFinset 2 extMu 7, hMinus (1 / 3) 2 lam = hPlus 0 2 lam`, and
     `hPlus 4 2 extPart61 = hPlus 0 2 extPart211111`.
