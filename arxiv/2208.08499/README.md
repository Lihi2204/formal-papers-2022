# Formalization of *Every graph is eventually Turán-good* (`arXiv:2208.08499v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Every graph is eventually Turán-good*
- **Author(s)**: Natasha Morrison, JD Nir, Sergey Norin, Paweł Rzążewski, and Alexandra Wesolek
- **Copyright**: Copyright © 2023 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2208.08499v2> (`arXiv:2208.08499v2`, submitted `2022-08-17`,
  updated `2022-11-11`; published in *Journal of Combinatorial Theory, Series B*, `2023-09-01`,
  DOI `10.1016/j.jctb.2023.06.004`; LaTeX source in `turangood.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2208_08499/*.lean`
  and `README.md`) is an AI-generated adaptation translating and verifying the definitions,
  theorems, lemmas, claims, and corollaries of the preprint in Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every formalizable definition, theorem, lemma, corollary, and claim in the
  compiled body of `turangood.tex` (Sections 1–3), including the proof of the Gerbner–Palmer
  conjecture that every finite simple graph $H$ is $K_{r+1}$-Turán-good for all sufficiently large
  $r$ (and every nonempty finite simple graph $H$ is $K_{r+1}$-Turán-good for all
  $r \ge 300 \mathsf{v}(H)^9$), together with the exact bound
  $\mathrm{inj}(H, G) \le \mathrm{inj}(H, T_r(n))$ for all $n$-vertex $K_{r+1}$-free graphs $G$.
- **Counter convention**: In `turangood.tex`, claims are declared via `thmtools` with
  `numberwithin=theorem` (where `lemma` shares the `theorem` counter), so the four claims in the
  proof of Lemma 2.3 compile as Claims 2.3.1–2.3.4.
- **Statement clarifications**: Two compiled statements in `turangood.tex` (Theorem 1.1 at
  $k = 2$, and Claim 2.3.2 without $y \le 2$) omit side conditions noted in the surrounding prose
  or proof, and Theorem 1.2 implicitly uses the standard graph-theory convention $\mathsf{v}(H) \ge 1$
  (`[Nonempty W]`). Each is documented under `## Formalization Notes` below with compiling Lean
  counterexamples on genuine carriers and sharp repaired theorems.

## Formalization Notes

### Statement Clarifications (with Counterexamples and Sharp Repairs)

1. **Section 1, Theorem 1.1 (`turangood.tex`, lines 79–82, `arXiv:2208.08499v2`)**:
   - **Compiled source statement**: "Let $F$ be a graph with chromatic number $k \ge 2$. Then
     $\mathrm{ex}(n, K_2, F) = (1 + o(1)) \mathrm{e}(T_{k-1}(n))$."
   - **Note**: At $k = 2$ (bipartite graphs $F$), the $1$-partite Turán graph $T_1(n)$ is
     edgeless ($\mathrm{e}(T_1(n)) = 0$), so $(1 + o(1)) \mathrm{e}(T_1(n))$ would require
     $\mathrm{ex}(n, K_2, F) = 0$ for all sufficiently large $n$. This fails for bipartite graphs
     with at least two edges or cycles such as $F = C_4$: $\chi(C_4) = 2$, yet for every $n \ge 2$
     the star $K_{1, n-1}$ is $C_4$-free and has $n - 1 \ge 1$ edges, so $\mathrm{ex}(n, K_2, C_4)
     \ge n - 1$ (indeed $\Theta(n^{3/2})$) and $\mathrm{ex}(n, K_2, C_4) - \mathrm{e}(T_1(n))$ is
     not $o(\mathrm{e}(T_1(n)))$. The prose immediately preceding Theorem 1.1 (line 77) already
     restricts the multiplicative asymptotic to "all non-bipartite graphs $F$".
   - **Compiling Lean counterexample**:
     `Papers.arxiv_2208_08499.erdos_stone_simonovits_counterexample_cycleGraph_four`
     (`Papers/arxiv_2208_08499/Errata.lean`), proving `(cycleGraph 4).chromaticNumber = (2 : ℕ)`
     and
     `¬ ((fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (cycleGraph 4) : ℝ) - ((turanGraph n (2 - 1)).edgeFinset.card : ℝ)) =o[atTop] (fun n : ℕ ↦ ((turanGraph n (2 - 1)).edgeFinset.card : ℝ)))`.
   - **Sharp repaired statements**:
     - `Papers.arxiv_2208_08499.erdos_stone_simonovits` (`Papers/arxiv_2208_08499/Main.lean`,
       recalling `SimpleGraph.erdos_stone_simonovits`): the multiplicative form
       $\mathrm{ex}(n, K_2, H) - \mathrm{e}(T_{k-1}(n)) = o(\mathrm{e}(T_{k-1}(n)))$ holds for
       all finite $H$ with $k = \chi(H) \ge 3$.
     - `Papers.arxiv_2208_08499.erdos_stone_simonovits_isLittleO_sq`
       (`Papers/arxiv_2208_08499/Main.lean`, recalling
       `SimpleGraph.erdos_stone_simonovits_isLittleO_sq`): the quadratic error form
       $\mathrm{ex}(n, K_2, H) - \mathrm{e}(T_{k-1}(n)) = o(n^2)$ holds for all finite $H$ with
       $k = \chi(H) \ge 2$.

2. **Section 2, Claim 2.3.2 (numbered within Lemma 2.3 via `thmtools` `numberwithin=theorem`; `turangood.tex`, lines 215–218, `arXiv:2208.08499v2`)**:
   - **Compiled source statement**: "Let $x, y$ be non-negative reals and $p$ be a non-negative
     integer. Then $(1 - x)(1 - y)^p \ge 1 - x - py$."
   - **Note**: The inequality holds for all $0 \le x$, $0 \le y \le 2$, and $p \in \mathbb{N}$, and
     fails for every $y > 2$ (for example, $x = 0$, $y = 4$, $p = 3$ gives
     $(1 - 0)(1 - 4)^3 = -27 < -11 = 1 - 0 - 3 \cdot 4$, and for any $y > 2$, taking $p = 2$
     and $x = \frac{y}{y - 2} + 1 > 0$ gives $(1 - x)(1 - y)^2 - (1 - x - 2y) = -y(y - 2) < 0$).
     Only the source's inductive proof step (multiplying $(1 - x - y + xy) \ge (1 - x - y)$ by
     $(1 - y)^{p-1}$ on line 224) requires $1 - y \ge 0$ (i.e., $y \le 1$); on $1 < y \le 2$, the
     inequality still holds directly for $p \in \{0, 1\}$ and via $|(1 - y)^p| \le 1$ for
     $p \ge 2$. In every application in the paper, $y = 2\delta$ with $0 < \delta \le 1/4$, so
     $y \le 1/2 \le 1$ holds.
   - **Compiling Lean counterexamples**: `Papers.arxiv_2208_08499.claim_xyp_counterexample`
     (`Papers/arxiv_2208_08499/Errata.lean`, exhibiting $x = 0$, $y = 4$, $p = 3$) and
     `Papers.arxiv_2208_08499.claim_xyp_counterexample_of_two_lt` (exhibiting a counterexample for
     every $y > 2$).
   - **Sharp repaired statement**: `Papers.arxiv_2208_08499.one_sub_mul_one_sub_pow_ge`
     (`Papers/arxiv_2208_08499/Rebalance.lean`), proving
     $(1 - x)(1 - y)^p \ge 1 - x - py$ for all $0 \le x$, $0 \le y \le 2$, and $p \in \mathbb{N}$.

3. **Section 1, Theorem 1.2 (`turangood.tex`, lines 92–94, `arXiv:2208.08499v2`)**:
   - **Compiled source statement**: "Let $H$ be a graph and $r \ge 300\mathsf{v}(H)^9$. Then $H$ is
     $K_{r+1}$-Turán-good."
   - **Note**: Following standard graph-theory convention, graphs $H$ are nonempty
     ($\mathsf{v}(H) \ge 1$, `[Nonempty W]` in `isTuranGood_turanGraph` and
     `generalizedExtremalNumber_eq_copyCount_turanGraph`), which ensures $r \ge 300\mathsf{v}(H)^9 \ge 1$.
     If an empty vertex set $W = \mathsf{Empty}$ were permitted with $r = 0$, then $300 \cdot 0^9 \le 0$
     holds, yet for every $n \ge 1$ no $n$-vertex graph is $K_1$-free, so
     $\mathrm{ex}(n, H, K_1) = 0 \ne 1 = \mathcal{N}(H, T_0(n))$ and $H$ is not $K_1$-Turán-good.
     Both Theorem 1.3 (`labelledCopyCount_le_labelledCopyCount_turanGraph`,
     `copyCount_le_copyCount_turanGraph`) and the Gerbner–Palmer conjecture
     (`gerbner_palmer_conjecture`, taking $r_0 = 1$ when $W$ is empty) hold without `[Nonempty W]`.
   - **Compiling Lean check**:
     `Papers.arxiv_2208_08499.isTuranGood_turanGraph_empty_zero_counterexample`
     (`Papers/arxiv_2208_08499/Errata.lean`).

### Proof-Step Notes (Valid Statements)

- **Section 2, Lemma 2.4 (`turangood.tex`, lines 309–311)**: In the rebalancing case where $G$ is
  complete $r$-partite with parts $|A| \ge |B'| + 2$, the source proof forms the $n$-vertex
  rebalanced graph $G'$ by deleting $a \in A$ and adding a new vertex $b$ adjacent to every vertex
  outside $B'$ (a clone of the vertices in $B'$), and applies Lemma 2.3 via the unnamed
  $(n + 1)$-vertex auxiliary graph obtained by adding $b$ before deleting $a$
  (`completePartiteGtilde` in `Papers/arxiv_2208_08499/Partite.lean`). Because that $(n + 1)$-vertex
  auxiliary graph has $n + 1$ vertices, applying Lemma 2.3 directly yields a factor
  $(n + 1)^{\mathsf{v}(H) - 2}$ rather than $n^{\mathsf{v}(H) - 2}$; when
  $1 - 3\delta \mathsf{v}(H)^3 < 0$ (which is permitted by the hypotheses $0 < \delta \le 1/4$ and
  $\mathsf{v}(H) \ge 3$),
  $(1 - 3\delta \mathsf{v}(H)^3)(n + 1)^{\mathsf{v}(H) - 2} <
  (1 - 3\delta \mathsf{v}(H)^3) n^{\mathsf{v}(H) - 2}$. The printed statement of Lemma 2.4 holds
  unconditionally across the entire range $0 < \delta \le 1/4$ by tracking the uniform bound
  $M = n$ directly in `Papers.arxiv_2208_08499.labelledCopyCount_rebalance_of_bounds`
  (`Papers/arxiv_2208_08499/Rebalance.lean`), which bounds `|V(G̃) \ {b}| = n`,
  `|V(G̃) \ (A ∪ B)| ≥ (1 - 2δ)n`, and `|A| + |B| ≤ 2δn`.
- **Minor typographical slips in proofs**: `turangood.tex` lines 191–192 sum over $S \subseteq V(G)$
  rather than $S \subseteq V(H)$; line 243 writes $2((|A| - 1)|B| - 2(|B| - 1)|A|)$ instead of
  $2((|A| - 1)|B| - (|B| - 1)|A|)$ before simplifying to $2(|A| - |B|)$ on line 244; and line 351
  writes $\mathrm{e}(T_r(n)) - e(G)$ in place of $\mathrm{e}(T_r(n)) - \mathrm{e}(G)$. None of
  these slips affects the printed statements.

## Module Overview

Modules under [`Papers/arxiv_2208_08499/`](Papers/arxiv_2208_08499/):

| Module | Source section | Key contents |
| :--- | :--- | :--- |
| `PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood` | Preliminaries, Thm 1.1, Thm 1.4, Lem 2.1, Cor 2.2 | `SimpleGraph.IsTuranGood` with positive/negative witnesses, `SimpleGraph.erdos_stone_simonovits`, `SimpleGraph.exists_colorable_subgraph_furedi`, `SimpleGraph.IsDeltaDense`, `SimpleGraph.card_copy_extend_of_isDeltaDense`, `SimpleGraph.mul_pow_le_labelledCopyCount_of_isDeltaDense` |
| [`Rebalance.lean`](Papers/arxiv_2208_08499/Rebalance.lean) | Section 2 (Lemma 2.1, Corollary 2.2, Lemma 2.3, Claims 2.3.1–2.3.4) | Recalls (`IsDeltaDense`, `card_copy_extend_of_isDeltaDense`, `mul_pow_le_labelledCopyCount_of_isDeltaDense`), repaired Bernoulli bound (`one_sub_mul_one_sub_pow_ge`), complementary host bound (`labelledCopyCount_sdiff_ge`), `sliceCopy` / `sliceDelta` API, small- and large-slice sums (`sum_delta_card_le_two_ge`, `sum_delta_card_ge_three_ge`), and `labelledCopyCount_rebalance` / `labelledCopyCount_rebalance_of_bounds` |
| [`Partite.lean`](Papers/arxiv_2208_08499/Partite.lean) | Section 2 (Lemma 2.4) | Edge-addition step, balanced complete multipartite isomorphism to `turanGraph`, and multipartite comparison `labelledCopyCount_turanGraph_sub_ge_of_colorable` |
| [`Main.lean`](Papers/arxiv_2208_08499/Main.lean) | Sections 1 & 3 (Theorems 1.1–1.4) | Section 1 recalls (`IsTuranGood`, `erdos_stone_simonovits`, `erdos_stone_simonovits_isLittleO_sq`), Füredi stability statements, `labelledCopyCount_le_labelledCopyCount_turanGraph`, `copyCount_le_copyCount_turanGraph`, `generalizedExtremalNumber_eq_copyCount_turanGraph`, `isTuranGood_turanGraph`, `gerbner_palmer_conjecture`, and joint intended-domain witnesses |
| [`Errata.lean`](Papers/arxiv_2208_08499/Errata.lean) | Sections 1 & 2 | Counterexamples for Theorem 1.1 at $k = 2$ ($C_4$), Claim 2.3.2 ($y > 2$), and Theorem 1.2 at $\mathsf{v}(H) = 0, r = 0$ |

## Source Correspondence

| Compiled source item (`turangood.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, `$F$-free`, $\mathcal{N}(H, G)$, $\mathrm{ex}(n, H, F)$ (lines 72–75) | `SimpleGraph.Free`, `SimpleGraph.copyCount`, `SimpleGraph.generalizedExtremalNumber` |
| Section 1, Theorem 1.1 (lines 79–82, Erdős–Stone–Simonovits) | `Papers.arxiv_2208_08499.erdos_stone_simonovits`, `Papers.arxiv_2208_08499.erdos_stone_simonovits_isLittleO_sq`, `SimpleGraph.tendsto_generalizedExtremalNumber_top_fin_two_div_sq`, `Papers.arxiv_2208_08499.erdos_stone_simonovits_counterexample_cycleGraph_four` |
| Section 1, Definition of $F$-Turán-good (line 87) | `Papers.arxiv_2208_08499.IsTuranGood`, `SimpleGraph.isTuranGood_def`, `SimpleGraph.isTuranGood_iff` |
| Section 1, Gerbner–Palmer conjecture (line 89) | `Papers.arxiv_2208_08499.gerbner_palmer_conjecture` |
| Section 1, Theorem 1.2 (lines 92–94) | `Papers.arxiv_2208_08499.isTuranGood_turanGraph`, `Papers.arxiv_2208_08499.isTuranGood_turanGraph_empty_zero_counterexample` |
| Section 1.1, $\mathrm{INJ}(H, G)$, $\mathrm{inj}(H, G)$, orbit-stabilizer identity (lines 104–107) | `SimpleGraph.Copy`, `SimpleGraph.labelledCopyCount`, `SimpleGraph.labelledCopyCount_eq_card_iso_mul_copyCount` |
| Section 1.1, Theorem 1.3 (lines 111–117) | `Papers.arxiv_2208_08499.labelledCopyCount_le_labelledCopyCount_turanGraph`, `Papers.arxiv_2208_08499.copyCount_le_copyCount_turanGraph`, `Papers.arxiv_2208_08499.generalizedExtremalNumber_eq_copyCount_turanGraph` |
| Section 1.2, Theorem 1.4 (lines 126–130) | `Papers.arxiv_2208_08499.furedi_stability`, `Papers.arxiv_2208_08499.furedi_stability_maximal`, `SimpleGraph.exists_colorable_subgraph_furedi` |
| Section 2, Definition of $\delta$-dense (line 138) | `Papers.arxiv_2208_08499.IsDeltaDense`, `SimpleGraph.isDeltaDense_def`, `SimpleGraph.isDeltaDense_iff` |
| Section 2, Lemma 2.1 (lines 142–144) | `Papers.arxiv_2208_08499.card_copy_extend_of_isDeltaDense` |
| Section 2, Corollary 2.2 (lines 163–166) | `Papers.arxiv_2208_08499.mul_pow_le_labelledCopyCount_of_isDeltaDense` |
| Section 2, Lemma 2.3 (lines 170–178) | `Papers.arxiv_2208_08499.labelledCopyCount_rebalance`, `Papers.arxiv_2208_08499.labelledCopyCount_rebalance_of_bounds` |
| Section 2, Claim 2.3.1 (lines 198–200) | `Papers.arxiv_2208_08499.labelledCopyCount_sdiff_ge` |
| Section 2, Claim 2.3.2 (lines 215–218) | `Papers.arxiv_2208_08499.one_sub_mul_one_sub_pow_ge`, `Papers.arxiv_2208_08499.claim_xyp_counterexample`, `Papers.arxiv_2208_08499.claim_xyp_counterexample_of_two_lt` |
| Section 2, Claim 2.3.3 (lines 234–236) | `Papers.arxiv_2208_08499.sum_delta_card_le_two_ge` |
| Section 2, Claim 2.3.4 (lines 266–268) | `Papers.arxiv_2208_08499.sum_delta_card_ge_three_ge` |
| Section 2, Lemma 2.4 (lines 294–300) | `Papers.arxiv_2208_08499.labelledCopyCount_turanGraph_sub_ge_of_colorable` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2208_08499.Rebalance Papers.arxiv_2208_08499.Partite Papers.arxiv_2208_08499.Main Papers.arxiv_2208_08499.Errata
```
