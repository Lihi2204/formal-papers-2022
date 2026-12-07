# New Classes of Binary Sequences with High Merit Factor (`arXiv:2206.12070v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, symmetry-orbit
classifications, potential invariants, and algorithmic soundness/termination properties in
Miroslav Dimitrov, *"New Classes of Binary Sequences with High Merit Factor"*
(`arXiv:2206.12070v1`).

## Formalization Notes

The notes below record compiled mathematical discrepancies observed in Miroslav Dimitrov,
*"New Classes of Binary Sequences with High Merit Factor"*, `arXiv:2206.12070v1`
(`bare_jrnl.tex`), together with their Lean 4 counterexamples and
amended statements.

### 1. Theorem 1 Energy-Update Display (Theorem 1, Eq. (5); `bare_jrnl.tex`, lines 405–416)

- **Compiled statement**: For a skew-symmetric binary sequence $B$ of odd length $n = 2l + 1$ and
  symmetric pair flip $B^q$ at indices $q$ and $n - q - 1$ ($q < l$), Eq. (5) (lines 408–413) in
  Theorem 1 writes
  $$
  \mathbb{E}(B^q) = \mathbb{E}(B)
    + \sum_{r = q + 1,\, r \neq 2q + 1}^{n - q - 1} (16 + \sigma \kappa \epsilon_1)
    + \sum_{r = n - q,\, r \neq 2q + 1}^{n - 1}
        \bigl(\kappa(\epsilon_2 + \sigma \epsilon_1) + 32 + 32 \sigma \epsilon_1 \epsilon_2\bigr)
    + \sum_{r \ge n - q,\, r \le n - 1,\, r = 2q + 1} (16 + \kappa \epsilon_2)
  $$
  with $\sigma = (-1)^{l - q}$, $\kappa = -8 S_r L[q]$, $\epsilon_1(r) = B[r - q - 1]$, and
  $\epsilon_2(r) = B[q + r - n]$, without restricting the summation index $r$ to odd integers, and
  carrying over 1-indexed sidelobe notation $S_r = \hat{C}_{r - 1}(B) = C_{n - r}(B)$ (with
  $L[q] = B[q]$) from Dimitrov (`arXiv:2106.03377`), whereas Section III (lines 128–134) defines
  0-indexed $S_B[i] = \hat{C}_i(B)$.
- **Discrepancy on genuine carriers**: For even $r \in \{1, \dots, n - 1\}$, the corresponding
  0-indexed entry $\hat{C}_{r - 1}(B) = C_{n - r}(B)$ is an odd-lag autocorrelation of a
  skew-symmetric sequence and vanishes identically in both $B$ and $B^q$; including even values of
  $r$ in Eq. (5) adds nonzero constant terms ($16$ or $32 \pm 32$) for sidelobes whose energy
  change is $0$. On the length-$5$ skew-symmetric Barker sequence $B = (1, 1, 1, -1, 1)$ ($n = 5$,
  $l = 2$) at $q = 0$, $B^0 = (-1, 1, 1, -1, -1)$ has $\mathbb{E}(B) = 2$ and
  $\mathbb{E}(B^0) = 10$, whereas evaluating the printed Eq. (5) without restricting $r$ to odd
  integers gives $42$ under 1-indexed $S_r = \hat{C}_{r - 1}(B)$, $82$ over $1 \le r \le 4$ under
  0-indexed $S_r = \hat{C}_r(B)$, and $26$ over $1 \le r \le 3$ under 0-indexed
  $S_r = \hat{C}_r(B)$.
- **Counterexample**:
  `Papers.arxiv_2206_12070.theorem1_unrestricted_eq4_counterexample`
  (`Papers/arxiv_2206_12070/FlipEnergyUpdate.lean`).
- **Amended statements**: Restricting $r$ to odd integers (`Odd r`) with
  $S_r = \hat{C}_{r - 1}(B)$ and $L[q] = B[q]$ (equivalently, summing over even 0-indexed
  $u = r - 1 \in \{0, \dots, n - 2\}$ with `sidelobeArray B`) makes Eq. (5) of Theorem 1 hold
  identically for all odd $n = 2l + 1$, all skew-symmetric binary sequences $B$, and all $q < l$,
  proved in `Papers.arxiv_2206_12070.sidelobeEnergy_flipSymmetricPair` and
  `Papers.arxiv_2206_12070.sidelobeEnergy_flipSymmetricPair_even`
  (`Papers/arxiv_2206_12070/FlipEnergyUpdate.lean`).

### 2. Section III Sidelobe-Energy Display After Proposition 1 (`bare_jrnl.tex`, line 200)

- **Compiled statement**: Following Proposition 1, for a pseudo-skew-symmetric binary sequence $P$
  of even length $n + 1$ ($n = 2l + 1$ odd), the unnumbered display on line 200 writes
  $$
  \mathbb{E}(P)
    = \sum_{u = 0}^{n - 1} \hat{C}_u(P)^2
    = \sum_{u = 0,\, u\text{ even}}^{n - 1} (\pm 1)^2
      + \sum_{u = 0,\, u\text{ odd}}^{n - 1} \hat{C}_u(P)^2
    = \left\lfloor \frac{n}{2} \right\rfloor
      + \sum_{u = 1,\, u\text{ odd}}^{n} \hat{C}_u(P)^2.
  $$
- **Discrepancy on genuine carriers**: Because $n = 2l + 1$ is odd, $\{0, \dots, n - 1\}$ contains
  $(n + 1) / 2 = l + 1$ even indices rather than $\lfloor n / 2 \rfloor = l$, and raising the odd
  summation upper limit from $n - 1$ to $n$ includes the odd index $u = n$, which is the mainlobe
  $\hat{C}_n(P)^2 = C_0(P)^2 = (n + 1)^2$. On $P = B_5 \Vert 1 = (1, 1, 1, -1, 1, 1)$ ($n = 5$),
  $\mathbb{E}(P) = 7$, whereas $\lfloor 5 / 2 \rfloor + \sum_{u \in \{1, 3, 5\}} \hat{C}_u(P)^2 =
  2 + (4 + 0 + 36) = 42 \neq 7$.
- **Counterexample**:
  `Papers.arxiv_2206_12070.pss_energy_line200_counterexample`
  (`Papers/arxiv_2206_12070/PseudoSkewSymmetric.lean`).
- **Formalized statement**: Keeping the upper bound $n - 1$ and the even-index count $(n + 1) / 2$
  gives $\mathbb{E}(P) = \frac{n + 1}{2} + \sum_{u = 0,\, u\text{ odd}}^{n - 1} \hat{C}_u(P)^2$,
  proved in `Papers.arxiv_2206_12070.sidelobeEnergy_of_isPseudoSkewSymmetric`
  (`Papers/arxiv_2206_12070/PseudoSkewSymmetric.lean`).

## Source & Attribution

- **Title**: *New Classes of Binary Sequences with High Merit Factor*
- **Author(s)**: Miroslav Dimitrov
- **Copyright**: Copyright © 2022 Miroslav Dimitrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12070 (`arXiv:2206.12070v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, worked examples, operator properties, and
algorithmic step invariants in Sections II–VI of `arXiv:2206.12070v1` are formalized under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero assumed open conjectures.

Empirical heuristic search tables reporting discovered hexadecimal binary sequences and numerical
potentials/merit factors (Table II in Section IV and Tables IV–XV in Section VI) are experimental
computational records rather than mathematical theorem statements and are outside the theorem
scope; the structural operators $\eta_0$–$\eta_6$ (Table III), the $k = 6$ symmetry-orbit
transversal (Table I), the worked $n = 21, k = 6$ potential calculation $\mathbb{E}(Q^z) = 54$,
and the soundness and finite termination of Algorithm 1 (`AlgoMF`) are formalized. Two compiled
formula discrepancies in `arXiv:2206.12070v1` (Eq. (5) in Theorem 1 and the final step of the
unnumbered sidelobe-energy display after Proposition 1 on line 200) are documented with compiling
counterexamples and adjusted formulations in `## Formalization Notes`. In Table I,
`tableOneCompositions 9` uses the partition $(2, 2, 2)$ from the Partition column (whose
illustrative sign column on line 353 repeats row 9's string).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/InformationTheory/Coding/AperiodicAutocorrelation.lean` | Reusable `CodingTheory` foundations: `aperiodicAutocorr`, `sidelobeEnergy`, `IsBinarySeq`, `golayMeritFactor`, `IsSkewSymmetricSeq`, vanishing odd-lag sidelobes (`IsSkewSymmetricSeq.aperiodicAutocorr_eq_zero_of_odd`), LABS symmetries `seqRev`, `seqNeg`, `seqAltNeg`, order-$8$ group `labsSymmetryGroup`, Burnside/Losanitsch orbit count `card_orbits_labsSymmetryGroup`, and `barkerFiveSeq`. |
| `Papers/arxiv_2206_12070/Defs.lean` | Reversed autocorrelation `revAutocorr`, 0-indexed `sidelobeArray`, odd-index vanishing (`isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd`) and even-index energy collapse, sequence boundary operators and Table III operators `eta0`–`eta6`, Definition 1 (`IsPseudoSkewSymmetric`), Definition 2 (`restrictionClass`, `skewRestrictionClass`), `compositionPrefix` on Mathlib's `Composition k`, `compositionSkewClass`, `fixedPartCountSkewClass`, Definition 3 (`zeroedTernarySeq`, `potential`, `normalizedPotential`), `flipSymmetricPair`, `IsImprovingFlip`, `MeritSearchIterate`, and `meritSearchStep`. |
| `Papers/arxiv_2206_12070/PseudoSkewSymmetric.lean` | Section III Propositions 1 (`isPseudoSkewSymmetric_revAutocorr_even`), 2 (`sidelobeEnergy_appendBit_of_isSkewSymmetricSeq`), 3 (`isSkewSymmetricSeq_stripEnds`, `isPseudoSkewSymmetric_dropLast_of_isSkewSymmetricSeq`, `isPseudoSkewSymmetric_dropFirst_of_isSkewSymmetricSeq`), and 4 (`sidelobeEnergy_dropLast_of_isSkewSymmetricSeq`), pseudo-skew-symmetric energy decomposition (`sidelobeEnergy_of_isPseudoSkewSymmetric`) and line 200 counterexample (`pss_energy_line200_counterexample`), Section VI Table III preservation theorems (`isSkewSymmetricSeq_eta0`, `isPseudoSkewSymmetric_eta1`–`isPseudoSkewSymmetric_eta6`), and adjacent-length Golay merit-factor ratio identities. |
| `Papers/arxiv_2206_12070/RestrictionPotentials.lean` | Section IV cardinalities (`natCard_restrictionClass`, `natCard_skewRestrictionClass`), Table I $10$-orbit transversal bijection (`existsUnique_tableOneCompositions_applyLabsSymmetry`, `tableOneCompositions_orbitRel_bijective`), part-count hierarchy, sign independence, worked example $Q^z$ (`zeroedTernarySeq_exampleComp1122`, `sidelobes_exampleComp1122`, `compositionPotential_exampleComp1122`), Head immutability (`revAutocorr_eq_zeroedTernarySeq_of_lt`), Body vanishing (`revAutocorr_zeroedTernarySeq_body_eq_zero`), Tail evenness (`even_revAutocorr_zeroedTernarySeq_tail`), and length invariance for lengths $\ge 3k$ (`potential_eq_of_three_mul_le`, `normalizedPotential_eq_of_three_mul_le`). |
| `Papers/arxiv_2206_12070/FlipEnergyUpdate.lean` | Section V symmetric-flip preservation (`isSkewSymmetricSeq_flipSymmetricPair`, `flipSymmetricPair_mem_compositionSkewClass`), pointwise sidelobe shifts (`revAutocorr_flipSymmetricPair_sub`), Theorem 1 (`sidelobeEnergy_flipSymmetricPair`, `sidelobeEnergy_flipSymmetricPair_even`), and counterexample to the un-parity-restricted Theorem 1 Eq. (5) (`theorem1_unrestricted_eq4_counterexample`). |
| `Papers/arxiv_2206_12070/MeritFactorSearch.lean` | Algorithm 1 (`AlgoMF`) record monotonicity, exact `golayMeritFactor` soundness at lengths $n$, $n + 1$, and $n - 1$ (`meritSearchStep_bestNext_eq_golayMeritFactor`, `meritSearchStep_bestPrev_eq_golayMeritFactor`), trajectory invariants and finite termination (`meritSearch_trajectory_bounds`, `meritSearch_inner_loop_terminates`), and concrete length-$7$ Barker trajectory certification (`barkerSevenNextIterate_soundness`). |
| `Papers/arxiv_2206_12070.lean` | Public umbrella module re-exporting all five paper modules. |
