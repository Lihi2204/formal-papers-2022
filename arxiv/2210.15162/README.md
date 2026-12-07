# On the Genus of Random Regular Graphs (`arXiv:2210.15162v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"On the Genus of Random Regular Graphs"** by **Lucas Blakeslee** (`arXiv:2210.15162v2`).

## Formalization Notes

Both numbered results of `arXiv:2210.15162v2` — **Lemma 1** and **Theorem 1** — hold as stated without additional hypotheses. We record one localized proof-step refinement from the proof of Theorem 1.

### 1. Relating Short Faces $c(m)$ to Unoriented Short Cycles (`arXiv:2210.15162v2`, Section 2, Proof of Theorem 1)

- **Source passage**: In the proof of Theorem 1 (Section 2), after establishing
  $$\frac{F}{E} \le \frac{2}{m} + \left(1 - \frac{1}{m}\right) \frac{c(m)}{E},$$
  where $c(m)$ denotes the number of faces of boundary length at most $m$, the text invokes Lemma 1 (which counts unoriented simple cycles via $\binom{n}{t} \frac{t!}{2t}$) directly as an upper bound on $c(m)$ *"due to the fact that every face is a cycle."*
- **Mathematical nuance**:
  1. **Two faces sharing opposite orientations of one cycle**: Even when every facial boundary walk is a simple cycle, two distinct faces can bound the two opposite cyclic orientations of the same unoriented cycle. On the connected $2$-regular triangle $C_3$ ($d = 2, n = 3, m = 3$, satisfying Theorem 1's hypothesis $d \ge 2$ at minimum orientable genus $g = 0$), every graph rotation system has $c(3) = 2$ triangular faces while $C_3$ contains only $1$ unoriented cycle of length at most $3$, so $c(3) > X_{\le 3}(C_3)$.
  2. **Pinched facial walks at cut-vertices**: Even for $d \ge 3$ at minimum orientable genus, a facial boundary walk need not be a simple cycle. Joining two copies of the octahedron-minus-an-edge through a shared degree-$4$ cut-vertex produces a connected $4$-regular planar simple graph on $13$ vertices whose minimum-genus ($g = 0$) rotation system has a facial boundary walk of length $8$ that visits the cut-vertex twice.
- **Verified Lean witnesses**:
  - `Papers.arxiv_2210_15162.cycleGraph_three_shortFaceCount_gt_shortCycleCount` (`Papers/arxiv_2210_15162/FaceCycles.lean`): proves on `cycleGraph 3` ($d = 2, n = 3$, connected, $2$-regular, `graphGenus = 0`) that `shortFaceCount (cycleGraph 3) ρ 3 = 2` while `shortCycleCount (cycleGraph 3) 3 = 1` for every rotation system `ρ`.
  - `Papers.arxiv_2210_15162.fourRegularPinchedGraph_counterexample` (`Papers/arxiv_2210_15162/FacialSubcycles.lean`): constructs the connected $4$-regular planar simple graph `Papers.arxiv_2210_15162.fourRegularPinchedGraph` on `Fin 13` (`graphGenus = 0`) and exhibits a minimum-genus rotation system with two distinct darts sharing the same face and the same source vertex.
- **Amended intermediate bound**: Because minimum degree $d \ge 2$ rules out consecutive dart backtracking (`SimpleGraph.rotationFacePerm_snd_ne_fst`), every facial walk of length at most $m$ contains a simple subcycle of length at most $m$ whose oriented darts all belong to that face (`Papers.arxiv_2210_15162.exists_isCycle_le_rotationFaceDegree` in `Papers/arxiv_2210_15162/FacialSubcycles.lean`). Since distinct faces partition `G.Dart` and any unoriented simple cycle of length $t$ supports only $2t$ darts in total, at most two faces map to the same unoriented cycle, giving the sharp universal bound
  $$c(m) \le 2 \, X_{\le m}(G)$$
  (`Papers.arxiv_2210_15162.shortFaceCount_le_two_mul_shortCycleCount` in `Papers/arxiv_2210_15162/FaceCycles.lean`). Because $2 \cdot o(n) = o(n)$, $c(m) / E = o(1)$ with high probability still follows immediately from Lemma 1, and Theorem 1 holds in full with no change to its statement.

## Source & Attribution

- **Title**: On the Genus of Random Regular Graphs
- **Author**: Lucas Blakeslee
- **Copyright**: Copyright © 2022 Lucas Blakeslee (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2210.15162 (formalized version: `arXiv:2210.15162v2`, updated 2023-01-30; originally submitted 2022-10-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2210_15162.lean` and `Papers/arxiv_2210_15162/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2210.15162v2`, translating the mathematical definitions, lemmas, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope & Verification Status

All mathematical definitions, intermediate inequalities, lemmas, and theorems in `arXiv:2210.15162v2` (Abstract and Section 2) are formalized inside `namespace Papers.arxiv_2210_15162` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conditional conjecture hypotheses:

- **Canonical carriers**: Random $d$-regular graphs on $n$ vertices are modeled by the uniform probability measure `Papers.arxiv_2210_15162.uniformRegularMeasure n d` on $d$-regular simple graphs on `Fin n` (`SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ d)`), taking limits as $n \to \infty$ along admissible vertex counts satisfying `Even (d * n)` (`Papers.arxiv_2210_15162.regularAdmissibleFilter d`). Orientable graph genus is modeled by `SimpleGraph.graphGenus` via dart rotation systems (`SimpleGraph.IsGraphRotation`, `SimpleGraph.RotationFace`, `SimpleGraph.rotationGenus`).
- **Lemma 1**: For every $d, m \in \mathbb{N}$ with $m > 0$ and every constant $c > 0$, a random $d$-regular graph on $n$ vertices has fewer than $c n$ unoriented simple cycles of length at most $m$ with high probability (`Papers.arxiv_2210_15162.shortCycleCount_lt_mul_withHighProbability`), proved via conditional 2-switch edge-insertion bounds, exact $\binom{n}{t} \frac{t!}{2t}$ cycle enumeration in $K_n$, bounded expected short-cycle counts, and Markov's inequality.
- **Theorem 1**: For every integer $d \ge 2$, the orientable genus $\gamma(G)$ (`SimpleGraph.graphGenus`) of a random $d$-regular simple graph $G$ on $n$ vertices satisfies
  $$\left| \frac{\gamma(G)}{n} - \frac{d - 2}{4} \right| < \varepsilon$$
  with high probability for every $\varepsilon > 0$ (`Papers.arxiv_2210_15162.abs_graphGenus_div_sub_lt_withHighProbability`, together with the `o(1)` ratio form `Papers.arxiv_2210_15162.isLittleOWithHighProbability_abs_graphGenus_div_sub`, the `o(n)` unnormalized form `Papers.arxiv_2210_15162.isLittleOWithHighProbability_abs_graphGenus_sub`, the proof's lower bound `Papers.arxiv_2210_15162.sub_lt_graphGenus_div_withHighProbability`, and the Abstract's multiplicative $(1 - \varepsilon)$ lower bounds `Papers.arxiv_2210_15162.mul_one_sub_le_graphGenus_withHighProbability` and `Papers.arxiv_2210_15162.mul_one_sub_lt_graphGenus_withHighProbability`).
- **Section 3 (Numerical Experiments)**: Section 3 reports an empirical plot (`Figure 1`) computed by brute-force rotational-embedding enumeration in Haskell on small random cubic graphs ($n \le 30$). Its rotational-embedding formulation of minimum orientable genus is directly realized by `SimpleGraph.graphGenus`, and its small-$n$ cubic behavior is illustrated at $n = 4$ by $K_4$ (`Papers.arxiv_2210_15162.completeGraph_fin_four_cubic_planar`, where $\gamma(K_4) = 0 < \frac{1}{4}$); the empirical plot itself is experimental prose rather than a mathematical theorem.

## Module Mapping

| Paper Section / Item (`arXiv:2210.15162v2`) | Lean Module | Key Declarations (`Papers.arxiv_2210_15162.*`) |
|:--- |:--- |:--- |
| Section 2: random $d$-regular law, `w.h.p.`, `o(h(n))` w.h.p. | `Papers/arxiv_2210_15162/Defs.lean` | `uniformRegularMeasure`, `regularAdmissibleFilter`, `WithHighProbability`, `IsLittleOWithHighProbability` |
| Section 2 (Lemma 1 proof): unoriented simple cycles and exact $K_n$ $t$-cycle count | `Papers/arxiv_2210_15162/CycleEnum.lean` | `IsCycleEdgeSet`, `shortCycleCount`, `two_mul_ncard_isCycleEdgeSet_top`, `ncard_isCycleEdgeSet_top_cast` |
| Section 2 (Lemma 1 proof): one-step conditional 2-switch edge-insertion bound | `Papers/arxiv_2210_15162/EdgeSwitching.lean` | `edgeDegreeIn`, `uniformPrescribedDegreeMeasure_real_insert_edge_le` |
| Section 2 (Lemma 1 proof & connectedness): iterated $t$-cycle bound & connectedness transfer | `Papers/arxiv_2210_15162/Switching.lean` | `uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow`, `uniformPrescribedDegreeMeasure_real_not_connected_le`, `exists_nontrivial_cycle_switching_witness` |
| Section 2, Lemma 1: expected short-cycle sum, Markov's inequality, w.h.p. short-cycle sparsity | `Papers/arxiv_2210_15162/ShortCycles.lean` | `blakesleeCycleSum`, `blakesleeCycleSum_le_mul_max_term`, `integral_shortCycleCount_le_blakesleeCycleSum`, `markov_uniformRegularMeasure_real_ge_le`, `shortCycleCount_lt_mul_withHighProbability`, `isLittleOWithHighProbability_shortCycleCount` |
| Section 2, Eq. (*), face double counting, $2$-regular planarity | `Papers/arxiv_2210_15162/RotationEuler.lean` | `faceCount`, `shortFaceCount`, `euler_genus_ratio_eq`, `euler_genus_ratio_ge_of_isRegularOfDegree`, `graphGenus_div_le_of_connected`, `graphGenus_eq_zero_of_isRegularOfDegree_two`, `two_mul_card_edges_ge_shortFaceCount_add`, `faceCount_div_card_edges_le` |
| Section 2 (Theorem 1 proof): facial subcycle extraction & $4$-regular pinched-face witness | `Papers/arxiv_2210_15162/FacialSubcycles.lean` | `exists_isCycle_le_rotationFaceDegree`, `fourRegularPinchedGraph`, `fourRegularPinchedGraph_counterexample` |
| Section 2 (Theorem 1 proof): universal $2$-to-$1$ short-face to short-cycle bound & $C_3$ sharpness | `Papers/arxiv_2210_15162/FaceCycles.lean` | `shortFaceCount_le_two_mul_shortCycleCount`, `cycleGraph_three_shortFaceCount_gt_shortCycleCount` |
| Abstract & Section 2, Theorem 1; Section 3 $K_4$ benchmark; cubic non-vacuity | `Papers/arxiv_2210_15162/GenusGrowth.lean` | `connected_withHighProbability`, `isLittleOWithHighProbability_minGenusFaceCount_div_edges`, `sub_lt_graphGenus_div_withHighProbability`, `mul_one_sub_le_graphGenus_withHighProbability`, `mul_one_sub_lt_graphGenus_withHighProbability`, `abs_graphGenus_div_sub_lt_withHighProbability`, `isLittleOWithHighProbability_abs_graphGenus_div_sub`, `isLittleOWithHighProbability_abs_graphGenus_sub`, `completeGraph_fin_four_cubic_planar`, `exists_intended_domain_cubic_nonplanar_witness` |
| Top-level paper umbrella | `Papers/arxiv_2210_15162.lean` | Re-exports all nine modules above |
