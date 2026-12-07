# Lean 4 Formalization of `arXiv:2212.00610v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Daniel W. Cranston and Hudson LaFayette, *"The
$t$-Tone Chromatic Number of Classes of Sparse Graphs"* (`arXiv:2212.00610v2`; *Australasian Journal
of Combinatorics* 86(3) (2023), 458–476).

## Scope

All definitions, intermediate constructions, preliminary lemmas (Lemmas 2.1–2.9, including the
full proof of Bickle–Phillips's exact path formula Lemma 2.4 for all $t \ge 1$ and $n \ge 0$),
planar/outerplanar/MAD theorems (Lemma 3.1, Theorems 3.2–3.3, Lemma 3.4, Theorem 3.5), cycle
theorems (Lemma 4.1, Theorems 4.2–4.4), grid-graph theorems (Theorems 5.1–5.3), and the four open
conjectures (Conjectures 3.6–3.8 and 4.5, formalized as explicit `Prop` predicates) are formalized
in full under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero custom axioms or external megatheorems.

Five inequalities / existential edge statements in the source omit an edgeless-graph exclusion
($\Delta(G) \ge 1$ or $E(G) \ne \emptyset$); genuine finite connected counterexamples on $K_1$ and
repaired theorems are verified in `Papers/arxiv_2212_00610/ErrataCounterexamples.lean` and
documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The $t$-Tone Chromatic Number of Classes of Sparse Graphs*
- **Author(s)**: Daniel W. Cranston, Hudson LaFayette
- **Copyright**: Copyright © 2022 Daniel W. Cranston, Hudson LaFayette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00610 (`arXiv:2212.00610v2`); Australasian Journal of Combinatorics Volume 86(3) (2023), Pages 458-476
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Reusable Library Modules (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib/Combinatorics/SimpleGraph/TToneColoring.lean` | Canonical `SimpleGraph.IsTToneColoring`, `IsPartialTToneColoring`, `IsTToneColorable`, `tToneChromaticNumber`, $\tau_1 = \chi$ equivalence, small benchmarks, and open $t$-tone conjectures |
| `PaperLib/Combinatorics/RibbonGraph/RotationMap/PlanarLightVertices.lean` | Rotation-system discharging proof of `IsTopologicallyPlanar.exists_degree_le_five_at_most_two_high` (Balogh–Kochol–Pluhár–Yu light-vertex theorem) |
| `PaperLib/Combinatorics/SimpleGraph/Outerplanar/LightEdges.lean` | Structural proof of `IsOuterplanar.exists_lightEdge` (Fabrici outerplanar light-edge theorem) |

### Paper Modules (`Papers/arxiv_2212_00610/`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2212_00610.lean` | Root module re-exporting all paper modules |
| `Papers/arxiv_2212_00610/Defs.lean` | Path bound formula `pathBound`, threshold `pathThreshold`, `K_t`, exact graph distances (`pathGraph_edist`, `cycleGraph_edist`, `boxProd_pathGraph_edist`), fat triangle `fatTriangle t`, and $\ell$-thread predicate `IsLThread` |
| `Papers/arxiv_2212_00610/PathBlocks.lean` | Periodic modular gap-block coloring engine and decidable verification for $1 \le t \le 21$ |
| `Papers/arxiv_2212_00610/PathBlocksLarge.lean` | Analytic verification of `closedFormBlocks t` for all $t \ge 22$ (`isTToneColorable_pathGraph_all`) |
| `Papers/arxiv_2212_00610/PathColoring.lean` | Small-$n$ shared/private coloring (`n ≤ pathThreshold t`) and **Lemma 2.4** (`lemma2_4_path_chromatic_number`) |
| `Papers/arxiv_2212_00610/Prelims.lean` | **Lemmas 2.1–2.3 and 2.5–2.9** (subgraph monotonicity, $C_4$, star lower bound, greedy $\Delta$ bound, $k$-degenerate bound, planar/outerplanar light-element exports, and fat triangle $H_t$) |
| `Papers/arxiv_2212_00610/Planar.lean` | **Lemma 2.5**, **Lemma 3.1** (1st/2nd neighborhood extension), edge-contraction pullback/planarity preservation, **Theorem 3.2** (planar $\tau_2$ bounds), and **Theorem 3.3** (outerplanar $\tau_2$ bounds) |
| `Papers/arxiv_2212_00610/PlanarGirth.lean` | Euler-formula girth edge bound and $\mathrm{mad}(G) < 12/5$ for planar graphs of girth at least $12$ |
| `Papers/arxiv_2212_00610/MadThreads.lean` | Discharging proof of **Lemma 3.4** (`lemma3_4_mad_threads`) and internal thread distinctness helpers |
| `Papers/arxiv_2212_00610/MadGirth.lean` | Reducible-configuration induction and **Theorem 3.5** (`thm3_5_mad`, `thm3_5_planar_girth_twelve`) |
| `Papers/arxiv_2212_00610/CycleConcat.lean` | **Lemma 4.1** (`pathSeam_cycle_concat`, `cycle_concat_of_cycleSeam`), path-to-cycle lower bound (`pathBound_le_tToneChromaticNumber_pathGraph`), row verifier, and small cycles ($C_3, C_4, C_5, C_6, C_7$) |
| `Papers/arxiv_2212_00610/Cycles.lean` | **Theorems 4.2, 4.3, and 4.4** (exact values of $\tau_3(C_n)$, $\tau_4(C_n)$, and $\tau_5(C_n)$ for all $n \ge 3$) |
| `Papers/arxiv_2212_00610/Grids.lean` | Grid embeddings, double-counting lower bounds, and **Theorems 5.1, 5.2, and 5.3** ($\tau_3, \tau_4, \tau_5$ of $P_m \square P_n$) |
| `Papers/arxiv_2212_00610/Conjectures.lean` | **Conjectures 3.6, 3.7, 3.8, and 4.5** (`Conj3_6`, `Conj3_7`, `Conj3_8`, `Conj4_5`), equivalences to `PaperLib` predicates, and implications |
| `Papers/arxiv_2212_00610/ErrataCounterexamples.lean` | Verified $K_1$ ($\Delta = 0$, $E = \emptyset$) boundary counterexamples |

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`102–110`) | `SimpleGraph.IsTToneColoring`, `SimpleGraph.tToneChromaticNumber` | Verified |
| Lemma 2.1 (`183–186`) | `Papers.arxiv_2212_00610.lemma2_1_subgraph_chromaticNumber` | Verified |
| Lemma 2.2 (`188–194`) | `Papers.arxiv_2212_00610.lemma2_2_cycle_four` | Verified |
| Lemma 2.3 (`196–205`) | `Papers.arxiv_2212_00610.lemma2_3_star_lower_bound`, `counterexample_lemma2_3_star_edgeless` | Repaired ($\Delta \ge 1$) |
| Lemma 2.4 (`207–220`) | `Papers.arxiv_2212_00610.lemma2_4_path_chromatic_number` | Verified |
| Lemma 2.5 (`222–228`) | `Papers.arxiv_2212_00610.lemma2_5_two_tone_delta_bound`, `counterexample_lemma2_5_delta_edgeless` | Repaired ($\Delta \ge 1$) |
| Lemma 2.6 (`231–240`) | `Papers.arxiv_2212_00610.lemma2_6_k_degenerate` | Verified |
| Lemma 2.7 (`242–247`) | `Papers.arxiv_2212_00610.lemma2_7_planar_light_vertex` | Verified (`Nonempty V`) |
| Lemma 2.8 (`249–253`) | `Papers.arxiv_2212_00610.lemma2_8_outerplanar_light_edge`, `counterexample_lemma2_8_outerplanar_lightEdge_edgeless` | Repaired ($E \ne \emptyset$) |
| Lemma 2.9 (`259–333`) | `Papers.arxiv_2212_00610.lemma2_9_fat_triangle`, `lemma2_9_fat_triangle_gap_le_one` | Verified |
| Lemma 3.1 (`367–444`) | `Papers.arxiv_2212_00610.lemma3_1_extend_partial_two_tone` | Verified |
| Theorem 3.2 (`454–496`) | `Papers.arxiv_2212_00610.thm3_2_planar`, `thm3_2_planar_bound_le` | Verified / Repaired ($\Delta \ge 1$) |
| Theorem 3.3 (`521–547`) | `Papers.arxiv_2212_00610.thm3_3_outerplanar`, `thm3_3_outerplanar_bound_le` | Verified / Repaired ($\Delta \ge 1$) |
| Lemma 3.4 (`568–618`) | `Papers.arxiv_2212_00610.lemma3_4_mad_threads` | Verified (`Nonempty V`) |
| Theorem 3.5 (`621–793`) | `Papers.arxiv_2212_00610.thm3_5_mad`, `thm3_5_planar_girth_twelve` | Verified |
| Conjecture 3.6 (`797–800`) | `Papers.arxiv_2212_00610.Conj3_6`, `SimpleGraph.TTonePlanarSqrtBoundConjecture` | Stated (`Prop`) |
| Conjecture 3.7 (`804–807`) | `Papers.arxiv_2212_00610.Conj3_7`, `SimpleGraph.TTonePlanarSharpConjecture` | Stated (`Prop`) |
| Conjecture 3.8 (`812–815`) | `Papers.arxiv_2212_00610.Conj3_8`, `SimpleGraph.TTonePlanarGirthFiveConjecture` | Stated (`Prop`) |
| Lemma 4.1 (`862–917`) | `Papers.arxiv_2212_00610.cycle_concat_of_cycleSeam`, `pathSeam_cycle_concat` | Verified |
| Theorem 4.2 (`990–1049`) | `Papers.arxiv_2212_00610.thm4_2_three_tone_cycles` | Verified |
| Theorem 4.3 (`1051–1085`) | `Papers.arxiv_2212_00610.thm4_3_four_tone_cycles` | Verified |
| Theorem 4.4 (`1087–1150`) | `Papers.arxiv_2212_00610.thm4_4_five_tone_cycles` | Verified |
| Conjecture 4.5 (`1154–1157`) | `Papers.arxiv_2212_00610.Conj4_5`, `SimpleGraph.TToneCyclePathEventuallyEqConjecture` | Stated (`Prop`) |
| Theorem 5.1 (`1195–1226`) | `Papers.arxiv_2212_00610.thm5_1_grid_three_tone` | Verified |
| Theorem 5.2 (`1229–1289`) | `Papers.arxiv_2212_00610.thm5_2_grid_four_tone` | Verified |
| Theorem 5.3 (`1291–1330`) | `Papers.arxiv_2212_00610.thm5_3_grid_five_tone` | Verified |

## Formalization Notes

All items below concern `main.tex` (`arXiv:2212.00610v2`, published
in *Australasian Journal of Combinatorics* 86(3) (2023), 458–476). Every boundary discrepancy
is witnessed on the connected planar and outerplanar single-vertex graph $K_1$
(`⊥ : SimpleGraph (Fin 1)`, where $\Delta(K_1) = 0$ and $\tau_2(K_1) = 2$) under standard Lean
axioms in `Papers/arxiv_2212_00610/ErrataCounterexamples.lean`.

### 1. Edgeless-Graph ($\Delta = 0$) Boundary Hypotheses

Section 1 of the paper states only that all graphs are finite and simple (`main.tex:91`), without
excluding edgeless graphs ($\Delta(G) = 0$, $E(G) = \emptyset$). Five inequalities or existential
edge assertions in the preprint require $\Delta(G) \ge 1$ (equivalently, $E(G) \ne \emptyset$):

1. **Lemma 2.3 (`main.tex:196–205`)** — States
   $\lceil \sqrt{2\Delta(G) + 0.25} + 2.5 \rceil \le \tau_2(G)$ for all graphs $G$. On $K_1$
   ($\Delta = 0$), the left-hand side evaluates to $\lceil 0.5 + 2.5 \rceil = 3$ while
   $\tau_2(K_1) = 2$.
   - *Counterexample*: `Papers.arxiv_2212_00610.counterexample_lemma2_3_star_edgeless`.
   - *Repair*: `Papers.arxiv_2212_00610.lemma2_3_star_lower_bound` adds `1 ≤ G.maxDegree`.

2. **Lemma 2.5 (`main.tex:222–228`)** — States
   $\tau_2(G) \le \lceil (2 + \sqrt{2})\Delta(G) \rceil$ for every graph $G$. On $K_1$ ($\Delta = 0$),
   the right-hand side evaluates to $\lceil 0 \rceil = 0 < 2 = \tau_2(K_1)$.
   - *Counterexample*: `Papers.arxiv_2212_00610.counterexample_lemma2_5_delta_edgeless`.
   - *Repair*: `Papers.arxiv_2212_00610.lemma2_5_two_tone_delta_bound` (re-exported as
     `lemma2_5_constant_delta_bound`) adds `1 ≤ G.maxDegree`.

3. **Lemma 2.8 (`main.tex:249–253`)** — Asserts that every outerplanar graph $G$ contains an edge
   $xy \in E(G)$ with $d(x) = 1$, or $d(x) = 2$ and $d(y) \le 4$. An edgeless outerplanar graph
   such as $K_1$ has $E(G) = \emptyset$.
   - *Counterexample*: `Papers.arxiv_2212_00610.counterexample_lemma2_8_outerplanar_lightEdge_edgeless`.
   - *Repair*: `SimpleGraph.IsOuterplanar.exists_lightEdge` (re-exported as
     `Papers.arxiv_2212_00610.lemma2_8_outerplanar_light_edge`) adds `∃ u v : V, G.Adj u v`.

4. **Theorem 3.2 chained floor inequality (`main.tex:454–462`)** — Writes
   $\tau_2(G) \le \lfloor \sqrt{4\Delta(G) + 50.25} + 31.1 \rfloor \le \lfloor \sqrt{4\Delta(G)} + 36.5 \rfloor$.
   Both upper bounds on $\tau_2(G)$ hold unconditionally for every finite planar graph (since
   $\tau_2(G) \le 2$ whenever $\Delta(G) = 0$), whereas the chained inequality between the two
   right-hand expressions fails at $\Delta(G) = 0$, where $\lfloor \sqrt{50.25} + 31.1 \rfloor = 38 > 36 = \lfloor 36.5 \rfloor$.
   - *Counterexample*: `Papers.arxiv_2212_00610.counterexample_thm3_2_planar_chained_ineq_edgeless`.
   - *Repair*: `Papers.arxiv_2212_00610.thm3_2_planar` proves all three upper bounds on $\tau_2(G)$
     unconditionally for all finite planar graphs, and `Papers.arxiv_2212_00610.thm3_2_planar_bound_le`
     proves the chained floor inequality for all `1 ≤ d`.

5. **Theorem 3.3 chained floor inequality (`main.tex:521–527`)** — Writes
   $\tau_2(G) \le \lfloor \sqrt{2\Delta(G) + 4.25} + 5.5 \rfloor \le \lfloor \sqrt{2\Delta(G)} + 6.6 \rfloor$.
   Both upper bounds on $\tau_2(G)$ hold unconditionally for every finite outerplanar graph, whereas
   the chained inequality between the two expressions fails at $\Delta(G) = 0$, where
   $\lfloor \sqrt{4.25} + 5.5 \rfloor = 7 > 6 = \lfloor 6.6 \rfloor$.
   - *Counterexample*: `Papers.arxiv_2212_00610.counterexample_thm3_3_outerplanar_chained_ineq_edgeless`.
   - *Repair*: `Papers.arxiv_2212_00610.thm3_3_outerplanar` proves both upper bounds on $\tau_2(G)$
     unconditionally for all finite outerplanar graphs, and
     `Papers.arxiv_2212_00610.thm3_3_outerplanar_bound_le` proves the chained floor inequality
     for all `1 ≤ d`.

### 2. Minor Formalization Notes (Not Discrepancies)

- **Lemmas 2.7 and 3.4 (`main.tex:242–247`, `main.tex:568–618`)**: Following standard
  graph-theoretic convention that graphs are nonempty when asserting existence of a vertex or
  thread, `SimpleGraph.IsTopologicallyPlanar.exists_degree_le_five_at_most_two_high`,
  `Papers.arxiv_2212_00610.lemma2_7_planar_light_vertex`, and
  `Papers.arxiv_2212_00610.lemma3_4_mad_threads` carry `[Nonempty V]` (an empty graph vacuously
  satisfies $\delta(G) \ge 2$ and $\mathrm{mad}(G) < 12/5$ without containing a thread).
- **Lemma 2.6 (`main.tex:231–235`)**: The source statement includes an unused bound $\Delta(G) \le r$
  in the hypothesis while writing $\Delta(G)^{1 - 1/t}$ in the conclusion; `lemma2_6_k_degenerate`
  states the conclusion directly in terms of `G.maxDegree`.
- **Theorems 4.2, 4.3, 4.4 (`main.tex:990–1150`)**: As explicitly stated in the paper's
  introduction (`main.tex:146`), cycle graphs $C_n$ are considered for `3 ≤ n`.
- **Table typo check in Theorems 4.2–4.4 (`main.tex:1013–1113`)**: Every explicit cyclic block
  and exceptional $C_n$ coloring row used in `Cycles.lean` was verified directly by the Lean
  kernel (`decide +kernel`) against the cycle and path-seam $t$-tone coloring predicates.
