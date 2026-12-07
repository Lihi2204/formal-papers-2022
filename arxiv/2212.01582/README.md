# Formalization of `arXiv:2212.01582`: The Chvátal–Sankoff Problem via Stochastic Processes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Chv\'atal-Sankoff problem: Understanding random string comparison through stochastic processes*
- **Author(s)**: Alexander Tiskin
- **Copyright**: Copyright © 2022 Alexander Tiskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01582 (`arXiv:2212.01582v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This Lean 4 formalization covers the complete compiled mathematical content of Alexander Tiskin's
`arXiv:2212.01582` (`cs-problem_jms.tex`, Sections 1–9, active
lines 1–1412 and 2185–2210; blocks enclosed in `\begin{comment}...\end{comment}` at lines
1413–2183 and 2211–2263 via `\usepackage{verbatim}` are uncompiled in the source preprint and
excluded per the abstract footnote).

All results are proved in `namespace Papers.arxiv_2212_01582` (together with the reusable
combinatorics foundation in `PaperLib/Combinatorics/Words/ChvatalSankoff.lean`) strictly under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
additional axioms. Two minor source discrepancies are verified with genuine counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes).

---

## Module Architecture

- **Shared `PaperLib` foundation**:
  - [`PaperLib/Combinatorics/Words/ChvatalSankoff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/ChvatalSankoff.lean)
    (`namespace List`): extends `PaperLib.Combinatorics.Words.EditDistance` (`List.lcs`,
    `List.lcsLength`) with reversal symmetry, suffix dynamic programming, concatenation
    superadditivity (`List.lcsLength_add_lcsLength_le_append`), uniform expected LCS length
    (`List.expectedLcsLength`), the Chvátal–Sankoff constant (`List.chvatalSankoffConstant`),
    Fekete subadditive limit existence (`List.tendsto_expectedLcsLength_div_atTop`), variational
    supremum formula, and exact binary finite-length benchmarks (`List.half_lt_chvatalSankoffConstant_bool`).
- **Paper umbrella**:
  - [`Papers/arxiv_2212_01582.lean`](Papers/arxiv_2212_01582/): public module re-exporting all eight
    submodules below.
- **Paper submodules (`Papers/arxiv_2212_01582/`)**:
  - [`Defs.lean`](Papers/arxiv_2212_01582/Defs.lean): `probCompl`, LCS grid walks and equivalence with `List.lcsLength`
    (`isGreatest_lcsGridWalk_diagCount`), comparator gates and binary cell transitions
    (`comparatorGate`, `cellStep`), rectangular transposition networks (`rectSiteLeft`,
    `rectSiteTop`, `lcsRectLeft`, `lcsRectTop`), doubly-infinite `SiteConfig`, `stepInitConfig`,
    symmetries and duality (`shiftFlipConfig`, `revFlipConfig`, `dualSiteConfig`), diagonal
    half-steps (`halfStepEven`, `halfStepOdd`, `diagStep`), and Model `CS` dynamics (`csCellType`,
    `csHalfStepCells`, `csDiagHalfState`, `csDiagState`) bridged to rectangular networks.
  - [`ModelCS.lean`](Papers/arxiv_2212_01582/ModelCS.lean): Section 3 $0$-Hecke / sticky-braid relations (`heckeSort`),
    rectangular particle conservation and LCS length counts (`lcsLength_eq_bottomParticles`,
    `lcsLength_eq_rightHoles`, `lcsLength_eq_sub_rightParticles_of_length_eq`), Worked Examples 1–6
    for `"IOOO"` / `"OIOO"` (matching Figures `f-gridcs-{1,2,3}.pdf`), and Section 4 Model `CS`
    measure (`uniformBoolMeasure`, `uniformStringMeasure`, `csMeasure`), Proposition 1 (`p-three-ind`:
    3-cell mutual independence `csCellType_iIndepFun_three`, `⧄`-independence
    `csCellType_LShape_iIndepFun`, 4-cell XOR determination `csCellType_four_xor`/`_unique`, and
    non-uniform counterexample `nonuniform_LShape_not_indep`), Proposition 2 (`p-cs-shape`:
    `csDiagState_particle_count_Ico`, `_tsum`), and duality invariance.
  - [`ScalingLimits.lean`](Papers/arxiv_2212_01582/ScalingLimits.lean): Section 6 scalar conservation law PDEs, rarefaction
    wave $\partial_t y + \partial_x f(y) = 0$, transported mass integral $\int_0^\infty y(1, x)\,dx =
    \tilde{f}$, Burgers/TASEP instantiation $f(y) = y(1-y)$, network flux Eq. (1) (`eq-flux`),
    repair of line 855 (`erratum_line855_sum_eq_one`, `peakDensity_half_avg_eq_half`,
    `erratum_line855_witness`), and Model `CS` main-diagonal scaling limit equivalence with
    `List.chvatalSankoffConstant Bool` (`cs_mainDiagonal_scalingLimit_eq_chvatalSankoffConstant`).
  - [`ModelB.lean`](Papers/arxiv_2212_01582/ModelB.lean): Section 7 `DependsExclusively` via `ProbabilityTheory.CondIndepFun`,
    generalized Model `B` kernels (`modelBCellsKernel`, `modelBHalfEvenKernel`, `modelBHalfOddKernel`,
    `modelBDiagStepKernel`), pseudo-rate invariance in `(p₀, p₁, p₃)`, `IsAlternatingSeq` (`def-alt`)
    with arbitrary parity-flipping shifts/reversals (`shiftParityConfig`, `revParityConfig`),
    Eq. (2) (`eq-u`), Proposition 3 ($\bar{f}^X = 2u$), `IsABSeq` (`def-ab`) and `abMeasure`,
    Theorem 1 (`th-b-inv`) time-invariance equivalence with Eq. (3) (`eq-BI`), and Arratia–Steele
    `B(1/2)` stationary solution $u = \sqrt{2} - 1$, $\bar{f}^{B(1/2)} = 2(\sqrt{2} - 1) > 0.826280$.
  - [`LocalFitAlgebra.lean`](Papers/arxiv_2212_01582/LocalFitAlgebra.lean): Section 8 polynomial parameter predicates
    (`IsAdmissibleParams`, `IsInteriorParams`), `auxQ0..auxR3`, `SatisfiesTimeInv`,
    `SatisfiesTotalProb`, `SatisfiesLinkingEqs`, exact radical solution `B(opt)` (`uOpt`, `p0Opt`,
    `p1Opt`, `p2Opt`), six-digit numerical intervals, and uniqueness on $[0, 1]^4$
    (`unique_admissible_solution`).
  - [`LocalFitErratum.lean`](Papers/arxiv_2212_01582/LocalFitErratum.lean): boundary counterexamples
    (`erratum_boundary_half_zero_counterexample`, `erratum_boundary_zero_family_counterexample`) and
    sharp interior redundancy proof on $(0, 1)^4$ (`satisfiesTotalProb_of_interior`,
    `unique_interior_solution_without_totalProb`).
  - [`LocalFitOneStep.lean`](Papers/arxiv_2212_01582/LocalFitOneStep.lean): Section 8 one-half-step Model `B` measure
    (`modelBOneHalfStepMeasure`), single-entry conditional probabilities `q₀, q₁`, forward/reverse
    site-pair transition laws, Eq. (4) reverse cell probabilities (`r₀..r₃`), and Eq. (5) (`eq-BT`).
  - [`LocalFitB.lean`](Papers/arxiv_2212_01582/LocalFitB.lean): Section 8 multi-half-step Model `B` measures
    (`modelBTwoHalfStepMeasure`, `modelBThreeHalfStepMeasure`), Model `CS` 3-half-step parity rule
    (`csParityCell`, `csParityStep3Config`), causal factorizations, Eq. (6a–c) (`eq-BS`)
    probabilistic equivalence (`modelBThreeHalfStepMeasure_linking_iff`), `⧄`-independence at
    `B(opt)` (`bOpt_LShape_iIndepFun`), and non-preservation of AB independence at half-step 3
    (`bOpt_csParity_step3_gap`, `csParity_step3_not_ab`, `csParity_step3_not_indepFun`,
    `csParity_step3_not_isABSeq`).

---

## Formalization Notes

See [Formalization Notes](#formalization-notes) for full details and verified Lean witnesses for:
1. `cs-problem_jms.tex:855` (sum $u + \bar{u} = 1 \ne 1/2$ vs. average $(u + \bar{u}) / 2 = 1/2$).
2. `cs-problem_jms.tex:1363–1365` (boundary counterexamples $(1/2, 0, 0, 0)$ and $(0, p_0, p_1, 1)$
   on $[0, 1]^4$ vs. sharp redundancy of Eq. (`eq-BT`) on $(0, 1)^4$).

This file records the two minor source discrepancies identified while formalizing Alexander
Tiskin, *The Chvátal–Sankoff problem: Understanding random string comparison through stochastic
processes* (`arXiv:2212.01582`, `cs-problem_jms.tex`). Both have
been verified by explicit counterexamples on genuine carriers together with sharp repairs and full
downstream proofs under standard Lean axioms.

---

### 1. Site-Probability Sum vs. Average at `cs-problem_jms.tex:855`

- **Source location**: Section 6 (*Scaling limits*, subsection *Network model limit*),
  `cs-problem_jms.tex:855` (`arXiv:2212.01582`).
- **Discrepancy**: Using the manuscript's site-pair diagram notation (for horizontal bottom site $B$
  and vertical right site $R$), line 855 writes
  $$y = u + \bar{u} = P(B = 1) + P(R = 1) = P(B = 1) + P(B = 0) = P(R = 0) + P(R = 1) = \frac{1}{2}.$$
  Here each of the three sums combines a particle probability and a complementary hole probability,
  which equals $u + \bar{u} = 1$, not $1/2$. The intended peak density $y = 1/2$ is the average of
  horizontal and vertical site particle densities, $(u + \bar{u}) / 2 = 1/2$.
- **Lean verification & repair** (`Papers/arxiv_2212_01582/ScalingLimits.lean`):
  - `Papers.arxiv_2212_01582.erratum_line855_sum_eq_one` proves that all three complementary
    sums equal $u + \bar{u} = 1 \ne 1/2$ under the standing marginal assumptions.
  - `Papers.arxiv_2212_01582.erratum_line855_witness` constructs an explicit probability-space
    witness (`bernoulliBoolMeasure (1 / 3)`) satisfying all hypotheses jointly with $u = 1/3$ and
    sum $1 \ne 1/2$.
  - `Papers.arxiv_2212_01582.peakDensity_half_avg_eq_half` proves the sharp corrected identity
    that the half-sum $(u + \bar{u}) / 2$ of each pair equals $1/2$.

---

### 2. Boundary Redundancy of Eq. (`eq-BT`) on `[0, 1]^4` at `cs-problem_jms.tex:1363–1365`

- **Source location**: Section 8 (*Local fitting of model $B$ to model $\mathit{CS}$*, subsection
  *Solving the equations*), `cs-problem_jms.tex:1363–1365`
  (`arXiv:2212.01582`).
- **Discrepancy**: The manuscript states that on the admissible domain $[0, 1]^4$ of probabilities,
  the five-equation system consisting of time-invariance (`eq-BI`, Eq. (3)), total probability
  (`eq-BT`, Eq. (5)), and the three linking equations (`eq-BS`, Eq. (6a–c)) has total probability
  (`eq-BT`) as a formal consequence of time-invariance and the linking equations. On the closed
  hypercube $[0, 1]^4$, this implication does not hold everywhere: boundary configurations where
  certain entry or exit conditioning events have probability zero satisfy `eq-BI` and `eq-BS`
  while violating `eq-BT`.
- **Lean counterexamples** (`Papers/arxiv_2212_01582/LocalFitErratum.lean`):
  - `Papers.arxiv_2212_01582.erratum_boundary_half_zero_counterexample`: exhibits the isolated
    point $(u, p_0, p_1, p_2) = (1/2, 0, 0, 0) \in [0, 1]^4$ (with $0 < u < 1$, $q_0 = q_1 = r_1 = 0$),
    satisfying `IsAdmissibleParams`, `SatisfiesTimeInv`, and `SatisfiesLinkingEqs`, while failing
    `SatisfiesTotalProb` ($0 \ne 1/2$).
  - `Papers.arxiv_2212_01582.erratum_boundary_zero_family_counterexample`: exhibits the entire
    two-parameter boundary family $(0, p_0, p_1, 1) \in [0, 1]^4$ ($p_0, p_1 \in [0, 1]$),
    satisfying `IsAdmissibleParams`, `SatisfiesTimeInv`, and `SatisfiesLinkingEqs`, while failing
    `SatisfiesTotalProb` ($1 \ne 1/2$).
- **Sharp repair & full downstream resolution**:
  - `Papers.arxiv_2212_01582.satisfiesTotalProb_of_interior` proves that restricting to the open
    unit hypercube $(0, 1)^4$ (`IsInteriorParams u p₀ p₁ p₂`) makes `eq-BT` a genuine algebraic
    consequence of `eq-BI` and `eq-BS`.
  - `Papers.arxiv_2212_01582.unique_interior_solution_without_totalProb` proves uniqueness of
    $B(\mathit{opt})$ on $(0, 1)^4$ from `SatisfiesTimeInv` and `SatisfiesLinkingEqs` alone, and
    `Papers.arxiv_2212_01582.unique_admissible_solution` (in `LocalFitAlgebra.lean`) proves
    uniqueness across all of $[0, 1]^4$ when `eq-BT` is included, with $B(\mathit{opt}) \in
    (0, 1)^4$ (`isInteriorParams_bOpt`).
