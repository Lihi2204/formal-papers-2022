# Formalization of *Constructive Combinatorics of Dickson's Lemma* (`arXiv:2204.11298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Iosif Petrakis, *"Constructive Combinatorics of Dickson's Lemma"*,
> `arXiv:2204.11298v1` (2022-04-24), `main.tex`.

## Formalization Notes

Formalization notes for Iosif Petrakis, *"Constructive Combinatorics of Dickson's Lemma"*
(`arXiv:2204.11298v1`, 2022-04-24; compiled source `main.tex`).

### 1. Strict upper inequality in Proposition 2.6 (`\label{prp: 22}`, lines 809–815)

- **Source location**: Section 2, Proposition 2.6 (`\label{prp: 22}`, `arXiv:2204.11298v1`,
  lines 809–815).
- **Note**: The proposition states that for $\alpha, \beta \in \mathbb{F}(\mathbb{N}, \mathbb{N})$
  there exist $i, j$ and $M_{\alpha, \beta}(2, 2) \in \mathbb{N}$ such that
  $$i < j < M_{\alpha, \beta}(2, 2) \quad \text{and} \quad \alpha(i) \le \alpha(j) \wedge \beta(i) \le \beta(j),$$
  where $M_{\alpha, \beta}(2, 2) = \sum_{j=1}^K M_j$, $M_1 = M_\alpha(1, 3)$, and
  $\beta(i_1^{(1)}) \le 1 \to K = 1$. Unlike Propositions 2.3 and 2.7 (which write inclusive
  $i_l \le M_\alpha(1, l)$ and $i_l \le M_{\alpha, \beta}(2, l)$), line 809 uses strict inequality
  $j < M_{\alpha, \beta}(2, 2)$. When $\alpha = (1, 0, 0, \dots)$ and $\beta = (0, 1, 0, \dots)$,
  we have $M_\alpha(1, 3) = 3$ and $i_1^{(1)} = 1$, so $\beta(i_1^{(1)}) = 1 \le 1$ gives $K = 1$
  and $\sum_{j=1}^K M_j = 3$; however, no pair $0 \le i < j < 3$ satisfies both
  $\alpha(i) \le \alpha(j)$ and $\beta(i) \le \beta(j)$ (the first common good pair is $(2, 3)$,
  which attains $j = 3 = \sum_{j=1}^K M_j$).
- **Lean counterexample** (`Papers/arxiv_2204_11298/StrongFinite.lean`):
  - `Papers.arxiv_2204_11298.exists_not_lt_blockSumTwoTwo`: constructs $\alpha(n) = [n = 0]$ and
    $\beta(n) = [n = 1]$, proves `blockSumTwoTwo α β = 3`, and refutes
    `∃ i j : ℕ, i < j ∧ j < blockSumTwoTwo α β ∧ α i ≤ α j ∧ β i ≤ β j`.
- **Amended statements** (`Papers/arxiv_2204_11298/StrongFinite.lean`):
  - `Papers.arxiv_2204_11298.dicksonStrongTwoTwo_le_blockSum`: proves the inclusive upper bound
    `∃ i j : ℕ, i < j ∧ j ≤ blockSumTwoTwo α β ∧ α i ≤ α j ∧ β i ≤ β j` for the exact block sum
    $\sum_{j=1}^K M_j$.
  - `Papers.arxiv_2204_11298.dicksonStrongTwoTwo`: defines
    `boundTwoTwo α β := blockSumTwoTwo α β + 1` and proves the strict inequality
    `∃ i j : ℕ, i < j ∧ j < boundTwoTwo α β ∧ α i ≤ α j ∧ β i ≤ β j`.

### 2. Formalization notes on displayed recurrence notation

- **Cumulative tail offsets in Propositions 2.3, 2.6, and 2.7 (lines 705, 727, 824, 896, 909)**:
  In the displayed descriptions of the block-sum bounds $M_\alpha(1, l) = \sum_{j=1}^N M_j$,
  $M_{\alpha, \beta}(2, 2) = \sum_{j=1}^K M_j$, and $M_{\alpha, \beta}(2, l) = \sum_{k=1}^K M^{(k)}$,
  each $M_j$ is the length of the $j$-th tail block, so the $(j+1)$-st tail starts at the
  cumulative offset $\sum_{r=1}^j M_r$ (rather than $M_j$ alone for $j \ge 2$). The formalization
  uses the cumulative offsets `cumOffsetOne`, `vertTower`, and `cumOffsetTwo` in
  `Papers/arxiv_2204_11298/StrongFinite.lean`.
- **Step parameter typos in Propositions 2.6 and 2.7 (lines 821, 823, 899–900, 906–907)**:
  In Proposition 2.6, lines 821 and 823 print $\beta(i_1^{(j+1)}) + 1$ and
  $\beta(i_1^{(j)} + 1)$ for the length parameter $\beta(i_1^{(j)}) + 1$ used in the proof
  (line 846). In Proposition 2.7, lines 899–900 and 906–907 print
  $M_{\dots}(2, l)$ in the base blocks where the proof (lines 919–923) applies
  $\mathrm{DL}^*(2, 2)$ with $M_{\dots}(2, 2)$.
- **Duplicate LaTeX label in Section 4 (lines 1382 and 1398)**:
  Both the peak-or-ascent lemma (line 1382) and the main implication
  $\mathrm{LPO} \to \mathrm{DL}(1, \infty)$ (line 1398) carry `\label{prp: LPO implies DL(1, S)}`;
  they are formalized separately as `Papers.arxiv_2204_11298.isPeak_or_exists_ge_of_lpo` and
  `Papers.arxiv_2204_11298.dicksonInfinite_one_of_lpo` in
  `Papers/arxiv_2204_11298/InfiniteReverse.lean`.

## Source & Attribution

- **Title**: *Constructive Combinatorics of Dickson's Lemma*
- **Author(s)**: Iosif Petrakis
- **Source**: https://arxiv.org/abs/2204.11298 (`arXiv:2204.11298v1`, 2022-04-24; `math.CO`)
- **Copyright**: Copyright © 2022 Iosif Petrakis (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv_2204_11298.lean`
  and `Papers/arxiv_2204_11298/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source preprint; no endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope

- **Complete compiled coverage**: Formalizes all definitions, propositions, theorems, corollaries,
  counterexamples, and remarks across Sections 1–4 of `main.tex`
  (good index pairs and chains, finite/infinite/unbounded versions of Dickson's lemma, failure of
  $\mathrm{DL}(\infty, 2)$, strong finite cases $\mathrm{DL}^*(k, l)$ with explicit computable
  bounds and witnesses, finite Stolzenberg pigeonhole bounds, one-step unprovability theorems for
  $\mathrm{DL}(1, l) \nrightarrow \mathrm{DL}(2, 2)$ and
  $\mathrm{DL}(2, 2) \nrightarrow \mathrm{DL}(3, 2)$, and the constructive reverse-mathematics
  equivalences $\mathrm{DL}(k, U) \leftrightarrow \mathrm{DL}(k, \infty) \leftrightarrow
  \mathrm{DL}(1, \infty) \leftrightarrow \mathrm{LPO} \leftrightarrow \mathrm{PH}(2, \mathbb{N}, \mathbb{N})$).
- **Formalization notes**: One strict-versus-inclusive upper bound discrepancy in Proposition 2.6 is documented with a compiling Lean counterexample and amended theorems in
  `## Formalization Notes`.

## Canonical Carriers Reused

- Well-quasi-ordered sequence predicates (`Order.IsGoodSeq`, `Order.isGoodSeq_iff`):
  `PaperLib.Order.WellQuasiOrder.Basic`
- Finite sets, sorted chains, and finite pigeonhole principle (`Finset`, `Finset.orderEmbOfFin`,
  `Fintype.exists_ne_map_eq_of_card_lt_of_maps_to`): `Mathlib.Data.Finset.Sort` and
  `Mathlib.Combinatorics.Pigeonhole`
- Multi-way equivalence chains (`List.TFAE`): `Mathlib.Tactic.TFAE`

All declarations live in the namespace `Papers.arxiv_2204_11298`.

## Module Architecture & Source Correspondence

| Module | Source items (`main.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2204_11298/Defs.lean) | Section 1, Section 2, Section 4 | `Papers.arxiv_2204_11298.IsGoodPair`, `Papers.arxiv_2204_11298.IsGoodOn`, `Papers.arxiv_2204_11298.IsGoodChain`, `Papers.arxiv_2204_11298.exists_isGoodPair_iff_isGoodSeq`, `Papers.arxiv_2204_11298.IsUnboundedNatSet`, `Papers.arxiv_2204_11298.IsGoodOnSubdomain`, `Papers.arxiv_2204_11298.DicksonFinite`, `Papers.arxiv_2204_11298.DicksonInfinite`, `Papers.arxiv_2204_11298.DicksonUnbounded`, `Papers.arxiv_2204_11298.dlInfCounterexample`, `Papers.arxiv_2204_11298.not_dicksonInfiniteCount_two`, `Papers.arxiv_2204_11298.IsMonochromaticPair`, `Papers.arxiv_2204_11298.IsMonochromaticSet`, `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq`, `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite`, `Papers.arxiv_2204_11298.PigeonholeInfSeqInf`, `Papers.arxiv_2204_11298.IsPeak`, `Papers.arxiv_2204_11298.LimitedPrincipleOfOmniscience`, `Papers.arxiv_2204_11298.StrongDicksonWitness`, `Papers.arxiv_2204_11298.PrefixSearch`, `Papers.arxiv_2204_11298.InfiniteGoodSubseq`, `Papers.arxiv_2204_11298.OmniscienceDecider` |
| [StrongFinite.lean](Papers/arxiv_2204_11298/StrongFinite.lean) | Section 2 (`\label{sec: strong}`, general $\mathrm{DL}^*(k, l)$) | `Papers.arxiv_2204_11298.boundOneTwo`, `Papers.arxiv_2204_11298.strongDicksonWitnessOneTwo`, `Papers.arxiv_2204_11298.dicksonStrongOneTwo`, `Papers.arxiv_2204_11298.exists_seq_not_goodPair_lt_boundOneTwo`, `Papers.arxiv_2204_11298.exists_le_sum_le_add`, `Papers.arxiv_2204_11298.exists_seq_optimality_sum_add`, `Papers.arxiv_2204_11298.not_exists_strictMono_lt`, `Papers.arxiv_2204_11298.not_exists_orderIso_nat_prod_lex`, `Papers.arxiv_2204_11298.exists_sub_ge_le_of_forall_dicksonFinite`, `Papers.arxiv_2204_11298.boundOne`, `Papers.arxiv_2204_11298.strongDicksonWitnessOne`, `Papers.arxiv_2204_11298.dicksonStrongOne`, `Papers.arxiv_2204_11298.not_exists_consecutive_le_mod_two`, `Papers.arxiv_2204_11298.pigeonholeInfSeqFinite_two_of_dicksonFinite_one`, `Papers.arxiv_2204_11298.boundPigeonholeTwo`, `Papers.arxiv_2204_11298.pigeonholeNatFinite_two_bound`, `Papers.arxiv_2204_11298.blockSumTwoTwo`, `Papers.arxiv_2204_11298.boundTwoTwo`, `Papers.arxiv_2204_11298.dicksonStrongTwoTwo_le_blockSum`, `Papers.arxiv_2204_11298.dicksonStrongTwoTwo`, `Papers.arxiv_2204_11298.exists_not_lt_blockSumTwoTwo`, `Papers.arxiv_2204_11298.boundTwo`, `Papers.arxiv_2204_11298.dicksonStrongTwo`, `Papers.arxiv_2204_11298.strongDicksonWitness`, `Papers.arxiv_2204_11298.dicksonFinite` |
| [OneStepUnprovability.lean](Papers/arxiv_2204_11298/OneStepUnprovability.lean) | Section 3 | `Papers.arxiv_2204_11298.forall_exists_le_not_le_prod2`, `Papers.arxiv_2204_11298.not_exists_monotone_reflecting_prod2`, `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le_bounded`, `Papers.arxiv_2204_11298.exists_const_lt_or_cross_le`, `Papers.arxiv_2204_11298.exists_isMonochromaticSet_lt_or_cross_le`, `Papers.arxiv_2204_11298.exists_chain_le_not_le_prod2`, `Papers.arxiv_2204_11298.not_exists_oneStep_dlOne_to_dlTwoTwo`, `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3_of_eq_zero`, `Papers.arxiv_2204_11298.exists_nonzero_pair_le_not_le_prod3`, `Papers.arxiv_2204_11298.exists_pair_le_not_le_prod3`, `Papers.arxiv_2204_11298.not_exists_oneStep_dlTwoTwo_to_dlThreeTwo` |
| [InfiniteReverse.lean](Papers/arxiv_2204_11298/InfiniteReverse.lean) | Section 4 | `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_dicksonInfinite`, `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_dicksonUnbounded_one`, `Papers.arxiv_2204_11298.dicksonUnbounded_one_iff_dicksonUnbounded`, `Papers.arxiv_2204_11298.dicksonInfinite_tfae`, `Papers.arxiv_2204_11298.limitedPrincipleOfOmniscience_of_dicksonInfinite_one`, `Papers.arxiv_2204_11298.limitedPrincipleOfOmniscience_of_dicksonUnbounded`, `Papers.arxiv_2204_11298.forall_or_exists_not_of_lpo`, `Papers.arxiv_2204_11298.isPeak_or_exists_ge_of_lpo`, `Papers.arxiv_2204_11298.dicksonInfinite_one_of_lpo`, `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_lpo`, `Papers.arxiv_2204_11298.pigeonholeInfSeqInf_two_of_dicksonInfinite_one`, `Papers.arxiv_2204_11298.pigeonholeNatInf_two_of_dicksonInfinite_one`, `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_pigeonholeNatInf_two`, `Papers.arxiv_2204_11298.omniscienceDeciderOfInfiniteGoodSubseq`, `Papers.arxiv_2204_11298.infiniteGoodSubseqOfOmniscienceDecider` |

## Joint Non-Vacuity & Benchmark Witnesses

- **Unconditional finite inhabitation**: `Papers.arxiv_2204_11298.dicksonFinite` proves
  `DicksonFinite k l` for every `k, l : ℕ` unconditionally via witness erasure from the computable
  `Papers.arxiv_2204_11298.strongDicksonWitness k l`, while
  `Papers.arxiv_2204_11298.StrongDicksonWitness.idTwo` and
  `Papers.arxiv_2204_11298.InfiniteGoodSubseq.idSeq` instantiate the `Type`-valued witness
  structures on the strictly increasing sequence `n ↦ n`.
- **Optimality and sharpness benchmarks**:
  - `Papers.arxiv_2204_11298.exists_seq_not_goodPair_lt_boundOneTwo` and
    `Papers.arxiv_2204_11298.exists_seq_optimality_sum_add` prove tightness of $M_\alpha(1, 2) = \alpha(0) + 1$
    and $\sum_{j=0}^{n-1} \alpha(j)$.
  - `Papers.arxiv_2204_11298.not_exists_consecutive_le_mod_two` verifies that the alternating sequence
    `n ↦ n % 2` has no monotone triad of consecutive indices.
  - `Papers.arxiv_2204_11298.not_dicksonInfiniteCount_two` (via `dlInfCounterexample`) and
    `Papers.arxiv_2204_11298.exists_not_lt_blockSumTwoTwo` provide concrete negative witnesses for
    $\mathrm{DL}(\infty, 2)$ and strict inequality `< blockSumTwoTwo α β`.
- **Peak benchmarks**: `Papers.arxiv_2204_11298.isPeak_singleSpike`,
  `Papers.arxiv_2204_11298.not_isPeak_singleSpike_of_lt`, and
  `Papers.arxiv_2204_11298.not_isPeak_id` verify positive and negative instances of `IsPeak`.

## Verification Commands

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2204_11298'`
- `lake exe axioms --module 'Papers.arxiv_2204_11298'`
