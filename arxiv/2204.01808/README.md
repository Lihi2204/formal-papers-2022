# A Generalized Hamming Distance of Sequence Patterns (`arXiv:2204.01808v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Pengyu Liu and Jingzhou Na, *"A Generalized Hamming Distance of Sequence Patterns"*, `arXiv:2204.01808v2` (2022).

## Formalization Notes

All references below are anchored to the compiled LaTeX source `main.tex` (`arXiv:2204.01808v2`).

### Note

#### Section 3.4, `main.tex` line 470 and Lemma  / Formula `\eqref{eqxiq}` (lines 474–481)

- **Compiled text (`arXiv:2204.01808v2`)**: Line 470 defines a subset $X(Q) \subset C(Q)$ as *maximally connected* if all cross sections in $X(Q)$ are pairwise connected *"and any cross section in $C(Q) - X(Q)$ is connected to some cross section in $X(Q)$"*. Lemma  then defines $\mathcal{X}_i(Q)$ as the collection of all such subsets containing $c_i$, $v(\mathcal{X}_i(Q))$ as the maximum cardinality in $\mathcal{X}_i(Q)$, and states Formula `\eqref{eqxiq}`:
  $$d(\langle Q \rangle) = n - \max_{\Phi \in S_\ell^k} s(\Phi(Q)) = n - \max_{1 \le i \le n} v(\mathcal{X}_i(Q)).$$
- **Note**: The word *"not"* is omitted before *"connected"* in line 470. Literally read, line 470 defines a **clique dominating set** (`IsLitDomConnectedIdxSubset`) rather than an inclusion-maximal pairwise-connected subset (**maximal clique**). Because cross-section connectedness (`CrossSectionConnected`) is non-transitive, two failure modes arise under the literal definition:
  1. No clique dominating set need exist at all, leaving $\mathcal{X}_i(Q) = \emptyset$ for every $i$.
  2. Even when every $\mathcal{X}_i(Q)$ is nonempty and all standing hypotheses ($k \ge 2$, $n, \ell \ge 1$) hold, the largest pairwise-connected clique can fail to dominate the remaining cross sections and thus be excluded from every $\mathcal{X}_i(Q)$, making $n - \max_i v(\mathcal{X}_i(Q))$ strictly larger than $d(\langle Q \rangle)$.
- **Formalized counterexamples in [`ExactDistance.lean`](Papers/arxiv_2204_01808/ExactDistance.lean)**:
  1. `errataSmallCounterexQ` (`n = 2`, `ℓ = 2`, `k = 2`, rows `[0, 0]` and `[0, 1]`): `errataSmallCounterexQ_litDom_empty` proves `litDomConnectedSubsetsAt errataSmallCounterexQ i = ∅` for both `i : Fin 2`, and `errataSmallCounterexQ_dist_ne_litDom` proves `1 ≠ 2`.
  2. `errataCounterexQ` (`n = 8`, `ℓ = 7`, `k = 5`, rows `[0,0,0,0,0]`, `[0,2,2,2,2]`, `[1,1,1,3,3]`, `[2,3,3,1,1]`, `[3,0,4,1,4]`, `[4,4,0,4,1]`, `[5,1,5,0,5]`, `[6,5,1,5,0]`):
     - All 8 cross sections are distinct (`errataCounterexQ_rows_injective`) and all 5 sequence patterns are distinct (`errataCounterexQ_patterns_injective`).
     - `errataCounterexQ_litDom_nonempty` proves `litDomConnectedSubsetsAt errataCounterexQ i` is **nonempty** for every `i : Fin 8`.
     - `errataCounterexQ_litDom_sup` proves `Finset.univ.sup (litDomMaxCard errataCounterexQ) = 4`.
     - `errataCounterexQ_dist` proves `seqPatternTupleDist (fun j ↦ toSeqPattern (errataCounterexQ j)) = 3` (realized by the pairwise-connected 5-clique `{1, 4, 5, 6, 7}`, which is not connected to row `0`).
     - `errataCounterexQ_dist_ne_litDom` concludes `3 ≠ 8 - 4`.
- **Formalized statement**: Replacing *"is connected"* by *"is not connected"* (`IsMaxConnectedIdxSubset`) makes `IsMaxConnectedIdxSubset Q S` equivalent to inclusion-maximality among pairwise-connected index subsets (`isMaxConnectedIdxSubset_iff_maximal`). With this repair, `maxConnectedSubsetsAt Q i` is always nonempty (`maxConnectedSubsetsAt_nonempty`) and Formula `\eqref{eqxiq}` holds unconditionally (`seqPatternTupleDist_eq_sub_sup_maxConnectedMaxCard`, `seqPatternTupleDist_eq_sub_max_maxConnectedMaxCard`).

### Formalization Notes (Non-Statement Details)

The items below are minor prose typos or standing-assumption clarifications in `arXiv:2204.01808v2` that do not affect the truth of the numbered theorem statements:

- **Proof of Lemma  (`main.tex` line 348)**: The proof writes $i, j \in N$ rather than $i, j \in K$ for indices of coordinates within cross sections $c, c'$ and permutation entries $\phi_i$. The lemma statement itself is unaffected (`seqPatternTupleDist_eq_sub_one_iff_no_connected`).
- **Proof of Lemma  (`main.tex` line 437)**: The prose states that the $\ell$ constant cross sections of $M'$ *"persist in $\Phi'(M')$"*. A fixed row index constant in $M'$ need not stay constant under $\Phi'$, but because the rows of $M'$ exhaust all $\ell^{k-1}$ combinations in $L^{k-1}$, the transformed table $\Phi'(M')$ still contains every constant cross section at permuted row indices (`isCompleteSeqTuple_lexMaxSeqTuple`).
- **Proof of Theorem  (`main.tex` lines 457–461)**: Writing $n = m\ell^{k-1} + r$ with $0 \le r < \ell^{k-1}$, the proof writes $d(\langle M_n \rangle) = n - (m + 1) = n - \lceil n / \ell^{k-1} \rceil$ without separately noting the boundary case $r = 0$, where $M_r$ has length $0$ and the maximum constant cross-section count is $m = \lceil m\ell^{k-1} / \ell^{k-1} \rceil$ rather than $m + 1$. Theorem  itself holds for all $n \ge 0$, $\ell \ge 1$, $k \ge 1$ (`maxSeqPatternTupleDist_eq_sub_ceil_rat`, `constCrossSectionCount_smul_extremalSeqTuple_le`).
- **Standing positivity and arity assumptions**: Following Section 2.1 (`main.tex` line 86) and Section 3.1 (`main.tex` line 222), Theorem  / `\eqref{enum2}` and $|\mathcal{T}_{n,2}| = 2^{n-1}$ require $1 \le n$, Theorem  / `\eqref{mdk}` requires $1 \le \ell$ and $1 \le k$ (covering $k \ge 2$), and the $k$-dimensional assignment sum over $x \in \mathrm{Fin}\,\ell$ requires $1 \le k$ (when $k = 0$, all cross sections are vacuously constant so $s(\Phi(Q)) = n$ whereas summing over $x \in \mathrm{Fin}\,\ell$ counts $\ell \cdot n$).

## Source & Attribution

- **Title**: A Generalized Hamming Distance of Sequence Patterns
- **Authors**: Pengyu Liu, Jingzhou Na
- **Copyright**: Copyright © 2022 Pengyu Liu and Jingzhou Na (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2204.01808](https://arxiv.org/abs/2204.01808) (`arXiv:2204.01808v2`, 2022-04-04; staged at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper is provided as-is, without warranties of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2204_01808.lean`, `Papers/arxiv_2204_01808/*.lean`, and `README.md`) is an AI-generated adapted work translating the definitions, mathematical statements, and proofs of the source preprint into Lean 4. In Section 3.4, Lemma  / Formula `\eqref{eqxiq}` is formalized under the repaired maximal pairwise-connected subset definition (with the literal `arXiv:2204.01808v1` wording and compiling counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all definitions, propositions, lemmas, theorems, numbered equations, and worked numerical examples in Sections 1, 2.1, 2.2, 3.1, 3.2, 3.3, and 3.4 of `arXiv:2204.01808v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. All declarations are isolated inside `namespace Papers.arxiv_2204_01808`.

- **Exact formalized version**: `arXiv:2204.01808v2`.
- **Repaired Section 3.4 statement**: Line 470 of `main.tex` omits `"not"` in the definition of maximally connected subset; [`ExactDistance.lean`](Papers/arxiv_2204_01808/ExactDistance.lean) formalizes both the amended theorem (under inclusion-maximal pairwise-connected subsets `IsMaxConnectedIdxSubset`) and two compiling counterexamples (`errataSmallCounterexQ` and `errataCounterexQ`) refuting the literal reading.
- **Excluded prose**: Section 4 consists of open discussion questions and an external software repository link, with no theorem statements.
- **0-based indexing convention**: Index sets $\{1, \dots, n\}$, symbol sets $\{1, \dots, \ell\}$, and sequence-tuple indices $\{1, \dots, k\}$ are modeled canonically as `Fin n`, `Fin ℓ`, and `Fin k`, so the first symbol `1` corresponds to `0 : Fin ℓ` and constant/standard-order conventions adjust by `- 1`.

## Section-to-Module Mapping

| Source location (`main.tex`) | Module | Mathematical content |
|:--- |:--- |:--- |
| Sec 1, Sec 2.1, Sec 2.2 (lines 125–132, 189–193), ,  | [`Patterns.lean`](Papers/arxiv_2204_01808/Patterns.lean) | Sequences `LevelSeq`, relabeling equivalence, `SeqPattern` quotient, constant patterns, standard-order representatives `IsStandardSeq`, kernel `Finpartition` bijections, Stirling/Bell counts, pigeonhole symbol repetition (`ℓ < n`) |
| Sec 2.2 (lines 134–192), , `\eqref{enum2}`, , `\eqref{oct}`, `\eqref{derangem}`, `\eqref{eq}`, `\eqref{enum}` | [`Enumeration.lean`](Papers/arxiv_2204_01808/Enumeration.lean) | Arndt–Sloane alternating sum, Burnside orbit-counting enumeration over deranging-`m`-symbol classes $S_{\ell\mid m}$, binary specialization `2 ^ (n - 1)`, Bell specialization at `n = ℓ`, and Dobiński's formula |
| Sec 3.1–3.2 (lines 198–292), , , `\eqref{diff}`, `\eqref{diffq}`, `\eqref{diffx}`, ,  | [`Distance.lean`](Papers/arxiv_2204_01808/Distance.lean) | Cross sections `CrossSection k ℓ`, constant count `s(Q)`, sequence-tuple and pattern-tuple Hamming distance, Mathlib `hammingDist` bridge, 3-sequence worked example, and scoped `MetricSpace (SeqPattern n ℓ)` |
| Sec 3.3 (lines 296–403), `\eqref{maxdiff}`, , , ,  | [`CrossSections.lean`](Papers/arxiv_2204_01808/CrossSections.lean) | Maximal distance $D_{n,\ell,k}$, upper bound `n - 1`, incompatible and connected cross sections, distance-`n - 1` characterization, simultaneous alignment of pairwise connected cross sections, head fibers $\mathcal{C}_{k,\ell\mid a}$, cyclic links $\mathcal{L}(c)$ and `linkFinpartition` |
| Sec 3.3 (lines 404–462), `\eqref{mm}`, , , `\eqref{mdk}` | [`MaxDistance.lean`](Papers/arxiv_2204_01808/MaxDistance.lean) | Complete and semi-complete tuples, vertical concatenation/replication, lexicographic extremal tuple $M$ and prefix $M_r$, completeness of $M$ and semi-completeness of $M_r$, pigeonhole lower bound, and exact $D_{n,\ell,k} = n - \lceil n / \ell^{k-1} \rceil$ |
| Sec 3.4 (lines 467–499), , `\eqref{eqxiq}`, `\eqref{diffm}` | [`ExactDistance.lean`](Papers/arxiv_2204_01808/ExactDistance.lean) | Maximal pairwise-connected index subsets, repaired exact distance formula, literal line-470 counterexamples (`n = 2` and nonempty-$\mathcal{X}_i$ `n = 8, ℓ = 7, k = 5`), pair-count matrix $A_Q$, permutation matrix $P_\Phi$, matrix trace formula, and linear / $k$-dimensional assignment reductions |
| Umbrella export | [`../arxiv-2204.01808.lean`](Papers/arxiv_2204_01808/) | Re-exports all six submodules |

## Key Highlights

- **Canonical carriers & metric geometry**: Sequence patterns `SeqPattern n ℓ` are constructed directly as `MulAction.orbitRel.Quotient (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)`, endowed with a scoped `MetricSpace (SeqPattern n ℓ)` (`open scoped Papers.arxiv_2204_01808`) via `MetricSpace.ofDistTopology` matching the discrete quotient topology without typeclass diamonds or global quotient pollution.
- **Enumerative bridges**: Connects `SeqPattern` orbits cleanly to bounded/unbounded `Finpartition`s, Stirling numbers of the second kind, Bell numbers, rencontre counts, and Dobiński's infinite series (`bell_eq_exp_inv_mul_tsum`).
- **Extremal construction & pigeonhole tightness**: Constructs the lexicographic tuple `lexMaxSeqTuple` ($M$) with `StrictMono` base-`ℓ` cross-section enumeration and pairs link-partition pigeonhole with block concatenation `extremalSeqTuple` to prove $D_{n,\ell,k} = n - \lceil n / \ell^{k-1} \rceil$ across `ℚ`, `ℝ`, and `ℕ`.
- **Assignment reductions**: Reduces pairwise pattern distance (`k = 2`) to `Matrix.trace (P_Φ * A_Q)` and linear assignment over permutation matrices (`Matrix.IsPermutationMatrix`), and general `k`-tuple distance (`1 ≤ k`) to maximizing the axial $k$-dimensional assignment objective over `crossSectionCountTensor`.
