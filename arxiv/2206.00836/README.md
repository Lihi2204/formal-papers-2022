# Concerning Two Conjectures of Frick and Jafari (`arXiv:2206.00836v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saeed Shaebani, *"Concerning Two Conjectures of Frick and Jafari"*
(`arXiv:2206.00836v1`).

## Formalization Notes

1. **Problem 3 preamble identity (`main.tex:296–298`, `arXiv:2206.00836v1`)**:
   - **Compiled source statement**: In the preamble to `Problem 3`, referring to the complete $r$-uniform hypergraph ${\cal G}$ on $n = rs - 1$ vertices from `Example 1` (`\label{Trivial}`, where $\{r, s\} \subseteq \{2, 3, 4, \dots\}$), the paper states that for $r \ge s$,
     $$\left\lceil \frac{{\rm cd}^r({\cal G})}{r-1} \right\rceil - \chi({\rm KG}^r({\cal G}_{s\text{-stable}})) = 1.$$
   - **Mathematical note**: In `Example 1` (`main.tex:267`), the colorability defect evaluated on ${\cal G}$ is ${\rm cd}^s({\cal G}) = s - 1$, not ${\rm cd}^r({\cal G})$. Whenever $2 \le s < r$, we have $n = rs - 1 \le r(r - 1)$, so the vertex set $[n]$ can be partitioned into $r$ color classes each of size at most $r - 1$ (containing no $r$-element hyperedge). Consequently ${\rm cd}^r({\cal G}) = 0$ while $\chi({\rm KG}^r({\cal G}_{s\text{-stable}})) = 0$, so the difference is $0 \neq 1$ (witnessed for instance at $r = 3, s = 2$ on $K_5^{(3)}$).
   - **Lean 4 formalization (`Papers/arxiv_2206_00836/TrivialCounterexamples.lean`)**:
     - Vanishing for `2 ≤ s < r`: `Papers.arxiv_2206_00836.colorabilityDefect_r_trivialCounterexampleHypergraph_eq_zero_of_lt` and `Papers.arxiv_2206_00836.ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_zero_of_lt`.
     - Concrete witness (`r = 3, s = 2`): `Papers.arxiv_2206_00836.exists_lt_witness_trivialCounterexample`.
     - Disproof of the universal `2 ≤ s ≤ r` statement with `cd^r` (proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`): `Papers.arxiv_2206_00836.not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one`.
     - Adjusted formulations:
       1. Keeping ${\rm cd}^r({\cal G})$: equality to $1$ holds if and only if $r = s$ (`Papers.arxiv_2206_00836.ceil_cd_sub_chromaticNum_trivialCounterexample_self_eq_one` and `Papers.arxiv_2206_00836.ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one_iff`).
       2. Replacing ${\rm cd}^r({\cal G})$ by ${\rm cd}^s({\cal G})$ (matching `Example 1`): equality to $1$ holds for all $2 \le s \le r$ (`Papers.arxiv_2206_00836.ceil_cd_s_sub_chromaticNum_trivialCounterexample_eq_one`).
     - Downstream scope: No subsequent theorem in `arXiv:2206.00836v1` relies on this preamble remark; `Theorem 5` establishes the upper bound $\le 1$ across arbitrary hypergraphs under `Conjecture 3` (`Papers.arxiv_2206_00836.ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one`).

## Source & Attribution

- **Title**: Concerning Two Conjectures of Frick and Jafari
- **Author**: Saeed Shaebani (School of Mathematics and Computer Science, Damghan University)
- **Copyright**: Copyright © 2022 Saeed Shaebani (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2206.00836 (formalized version: `arXiv:2206.00836v1`, 1 June 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2206_00836.lean` and
  `Papers/arxiv_2206_00836/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2206.00836v1` by translating the mathematical
  definitions, conjectures, counterexamples, and proofs into machine-checked Lean 4 code. No
  endorsement by, or affiliation with, the original author is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2206_00836.AlmostStableKneserConjecture` (definitional alias of
  `Hypergraph.AlmostStableKneserConjecture`, formalizing Shaebani's open `Conjecture 3`, `main.tex:350–356`) is passed as an explicit `Prop` hypothesis solely to
  the conditional theorems `Papers.arxiv_2206_00836.ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one_all`, and
  `Papers.arxiv_2206_00836.not_forall_exists_le_ceil_cd_sub_chromaticNum_sStableSub` (`Theorem 5`).

## Mathematical Scope & Conventions

- **Unconditional results**: Every proved statement in the paper — including the cited Abyazi
  Sani–Alishahi equitable colorability defect bound (`Theorem 1`, proved in Lean under standard
  Lean axioms via Meunier's discrete $\mathbb{Z}_p$-Tucker lemma and Alon–Frankl–Lovász
  multiplicative composition), the refutations of Frick's and Jafari's conjectures (`Conjecture 1`,
  `Conjecture 2`, `Example 1`), the reduction to the non-$s$-stable graph $\mathcal{F}_n^s$ and its
  exact independence and chromatic numbers (`Lemma 1`, `Remark 1`, `Theorem 8`), the $r \ge s$
  impossibility, existence, converse-range, and order-finiteness theorems (`Theorem 2`, `Theorem 3`,
  `Theorem 4`, `Remark 2`), and the arbitrarily large graph and hypergraph counterexample families
  (`Theorem 6`, `Theorem 7`, and the final unlabelled graph theorem) — is proved under standard
  Lean axioms with zero `sorry`s.
- **Conditional theorem matching the source**: `Conjecture 3` is defined as a
  `Prop` predicate (`Papers.arxiv_2206_00836.AlmostStableKneserConjecture`, aliasing
  `Hypergraph.AlmostStableKneserConjecture` in `PaperLib.Combinatorics.Hypergraph.StableKneser`,
  where unconditional proofs are also established in the base regimes $s = 1$ and $n \le r$) and
  assumed as an explicit hypothesis solely in `Theorem 5` (`\label{AlmosttoProblem3}`: *"If the
  Conjecture 3 is true, then..."*), whose proof uses the unconditional one-color extension bound
  $\chi(\mathrm{KG}^r(\mathcal{G}_{\widetilde{s\text{-}\mathrm{stable}}})) \le \chi(\mathrm{KG}^r(\mathcal{G}_{s\text{-}\mathrm{stable}})) + 1$
  (`Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`).
- **Standing hypergraph conventions**: On $[n]$ (modeled by `Fin n`), hypergraphs have finite
  vertex sets and nonempty hyperedges (`Hypergraph.HasNonemptyEdges`), matching standard
  combinatorial hypergraph conventions; key reduction and impossibility theorems are provided both
  for spanning hypergraphs (`V(H) = Set.univ` and `H.HasNonemptyEdges`) and without restriction
  across arbitrary `Hypergraph (Fin n)`.
- **Formalization note (`Problem 3` preamble, `main.tex:296–298`)**: In the preamble to `Problem 3`,
  the paper states that `Example 1` ($n = rs - 1$, $E = \binom{[n]}{r}$) satisfies
  $\lceil \mathrm{cd}^r(\mathcal{G}) / (r - 1) \rceil - \chi(\mathrm{KG}^r(\mathcal{G}_{s\text{-}\mathrm{stable}})) = 1$
  for $r \ge s$. When $2 \le s < r$, however, $rs - 1 \le r(r - 1)$, so $\mathrm{cd}^r(\mathcal{G}) = 0$
  and the difference is $0 \neq 1$ (e.g. at $r = 3, s = 2$). Both the formal refutation
  (`Papers.arxiv_2206_00836.not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one`) and
  adjusted formulations (`= 1 ↔ r = s` with $\mathrm{cd}^r$, and `= 1` for all $2 \le s \le r$ with
  $\mathrm{cd}^s$) are proved in `Papers.arxiv_2206_00836.TrivialCounterexamples` and documented
  in [Formalization Notes](#formalization-notes).

## Module Mapping

### Reusable Hypergraph & Topological Combinatorics Foundations

- `PaperLib/Combinatorics/Hypergraph/Kneser.lean`: hypergraph `k`-colorability, equitable
  `k`-colorability and indexed partition equivalence (`Hypergraph.equitablyColorable_iff_exists_partition`,
  corresponding to `Definition 1`), classical and equitable colorability defects
  (`Hypergraph.colorabilityDefect`, `Hypergraph.equitableColorabilityDefect`,
  `Hypergraph.colorabilityDefect_le_equitableColorabilityDefect`), complete uniform hypergraphs,
  general Kneser hypergraphs `KG^r(H)`, and Alon–Frankl–Lovász multiplicative defect composition.
- `PaperLib/Combinatorics/Hypergraph/SimplicialChain.lean` &
  `PaperLib/Combinatorics/Hypergraph/SimplicialTucker.lean`: normalized simplicial chains,
  iterated joins, barycentric subdivision, Smith $(\tau, \sigma)$ homological obstruction, and
  Meunier's discrete $\mathbb{Z}_p$-Tucker lemma (`ZMod.exists_chain_of_equivariant_labeling`).
- `PaperLib/Combinatorics/Hypergraph/EquitableDefect.lean`: Abyazi Sani–Alishahi equitable
  colorability defect bound (`Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber`,
  `Theorem 1`), Kříž's classical defect bound, Alon–Frankl–Lovász formula for `KG^r(K_n^{(k)})`,
  and strict separation between $\mathrm{cd}^3$ and $\mathrm{ecd}^3$.
- `PaperLib/Combinatorics/Hypergraph/StableKneser.lean`: $s$-stable and almost $s$-stable
  subsets on `Fin n`, spanning subhypergraphs `Hypergraph.sStableSub` and
  `Hypergraph.almostSStableSub`, the unconditional one-color Kneser chromatic extension inequality
  (`Hypergraph.chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`), and Shaebani's
  almost-stable Kneser conjecture (`Hypergraph.AlmostStableKneserConjecture`, `Conjecture 3`).

### Paper Modules (`Papers/arxiv_2206_00836/`)

All declarations in `Papers/arxiv_2206_00836/` live strictly inside `namespace Papers.arxiv_2206_00836`
and are re-exported by `Papers/arxiv_2206_00836.lean`:

| Source item (`main.tex`) | Module | Principal Lean declarations (`Papers.arxiv_2206_00836.*`) |
|:--- |:--- |:--- |
| Definition 1, Theorem 1 (`\cite{AbAl}`), Conjecture 1, Conjecture 2, Example 1, Problem 3 formalization note & repairs | `TrivialCounterexamples.lean` | `EquitablyColorable`, `equitableColorabilityDefect`, `abyaziSani_alishahi_bound`, `FrickStatement`, `JafariStatement`, `trivialCounterexampleHypergraph`, `not_frickStatement`, `not_jafariStatement`, `tendsto_ceil_colorabilityDefect_trivialCounterexampleHypergraph`, `tendsto_ceil_equitableColorabilityDefect_trivialCounterexampleHypergraph`, `not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one`, `ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one_iff`, `ceil_cd_s_sub_chromaticNum_trivialCounterexample_eq_one` |
| Definition 2 ($\mathcal{F}_n^s$), Lemma 1, Remark 1, Theorem 8 | `NonStableGraph.lean` | `nonSStableGraph`, `nonSStableGraph_adj_iff_abs`, `nonSStableGraphRotIso`, `coloring_periodic_mul_of_interval_mem`, `chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph`, `exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff`, `indepNum_nonSStableGraph`, `chromaticNumber_nonSStableGraph` |
| Subsection 1.1: Theorem 2, Theorem 3, Theorem 4, Remark 2 | `RegimeRGeS.lean` | `colorabilityDefect_nonSStableGraph_le_sub_one`, `not_exists_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`, `exists_ge_two_mul_add_one_and_kneser_eq_zero_and_ceil_cd_eq_one`, `mem_Icc_add_ceil_of_exists_kneser_eq_zero_and_ceil_cd_eq_one`, `exists_ge_two_mul_and_kneser_eq_zero_and_ceil_cd_eq_one_iff`, `finite_and_nonempty_setOf_exists_kneser_eq_zero_and_ceil_cd_eq_one`, `witness_nonSStableGraph_eleven_four_five` |
| Problem 3, Conjecture 3, Theorem 5 | `AlmostStable.lean` | `AlmostStableKneserConjecture`, `chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`, `ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one`, `ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one_all`, `not_forall_exists_le_ceil_cd_sub_chromaticNum_sStableSub` |
| Subsection 1.2: Problems 1–2, Theorem 6, Theorem 7 | `FreeParameters.lean` | `chromaticNumber_nonSStableGraph_mul_succ_add_one`, `exists_gt_and_kneser_eq_zero_and_one_le_ceil_cd`, `exists_max_lt_and_kneser_eq_zero_and_one_le_ceil_cd`, `shaebaniFreeHypergraph`, `exists_gt_and_kneser_eq_one_and_two_le_ceil_cd`, `exists_gt_and_kneser_eq_one_and_two_le_ceil_ecd`, `shaebaniFreeHypergraph_two_three_two_witness` |
| Section 2: Final unlabelled graph theorem (`main.tex:675–742`) | `CliqueGraph.lean` | `shaebaniCliqueGraph`, `shaebaniCliqueGraphRotIso`, `chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph`, `le_colorabilityDefect_shaebaniCliqueGraph`, `exists_graph_kneser_eq_one_and_two_le_ceil_cd`, `exists_graph_kneser_eq_one_and_two_le_ceil_ecd`, `shaebaniCliqueGraph_three_one_witness` |
