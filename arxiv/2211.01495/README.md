# On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny's Constant

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Edge Derivative of the Normalized Laplacian with Applications to
Kemeny's Constant* by Connor Albright, Kimberly P. Hadaway, Ari Holcombe Pomerance, Joel Jeffries,
Kate J. Lorenzen, and Abigail K. Nix (`arXiv:2211.01495v2`).

## Source & Attribution

- **Title**: *On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny's Constant*
- **Author(s)**: Connor Albright, Kimberly P. Hadaway, Ari Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix
- **Copyright**: Copyright © 2022 Connor Albright, Kimberly P. Hadaway, Ari Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01495 (`arXiv:2211.01495v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `SimpleGraph.MaxNormLapEdgeDerivConjecture` (`PaperLib.Combinatorics.SpectralGraph.EdgeDerivative`) — Conjecture `conj:max_dir_dir` (`main.tex:878-881`): maximum normalized Laplacian edge derivative over connected finite simple graphs and distinct vertex pairs equals `1`. Used by: `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lower_bound_of_maxNormLapEdgeDerivConjecture`.
  - `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture` (`PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation`) — Conjecture `conj:max_K_dir` (`main.tex:1086-1089`): for each order `n ≥ 2`, the maximum Kemeny edge derivative on `n`-vertex connected simple graphs is attained at the far edge of a lollipop graph `L_{r, s}` (`r + s = n`) and grows as `O(n)`. Used by: `Papers.arxiv_2211_01495.exists_lollipopGraph_ge_of_maxKemenyEdgeDerivLollipopConjecture`, `Papers.arxiv_2211_01495.isBigO_maxKemenyEdgeDeriv_of_maxKemenyEdgeDerivLollipopConjecture`, `Papers.arxiv_2211_01495.kemenyEdgeDeriv_sandwich_of_extremal_conjectures`.
  - `SimpleGraph.MinKemenyEdgeDerivPathConjecture` (`PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation`) — Conjecture `conj:min_K_dir` (`main.tex:1156-1158`): for each order `n ≥ 3`, the minimum Kemeny edge derivative on `n`-vertex connected simple graphs is attained on the path graph `P_n` at the non-edge joining its endpoints and grows in magnitude as `O(n^3)`. Used by: `Papers.arxiv_2211_01495.pathGraph_kemenyEdgeDeriv_le_of_minKemenyEdgeDerivPathConjecture`, `Papers.arxiv_2211_01495.isBigO_minKemenyEdgeDeriv_of_minKemenyEdgeDerivPathConjecture`, `Papers.arxiv_2211_01495.kemenyEdgeDeriv_sandwich_of_extremal_conjectures`.

## Scope

All proved theorems, lemmas, corollaries, observations, concrete graph examples, closed-form
families, and Section 3.2 numerical table verifications in `Papers.arxiv_2211_01495` (together
with the supporting reusable definitions and theorems in `PaperLib.Combinatorics.SimpleGraph.Lollipop`,
`PaperLib.Combinatorics.SpectralGraph.EdgeDerivative`, and
`PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation`) are verified unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
or external megatheorems.

- **Small-Order Classifications & Open Conjectures**: Small-order extremal classifications
  (`n = 2, 3, 4`), attainment of `dλ/d{x, y} = 1` on `P_3` and the five-vertex fuzzy paw graph,
  and all exact rational/real calculations across Sections 2 and 3 are proved unconditionally;
  conditional consequences of the three open conjectures posed in Sections 2.4 and 3.2 are proved
  via explicit `(h : ...)` hypotheses.
- **Table Scope & Informal Exposition**:
  - For Table 1 (`fig:max-dk`, `5 ≤ n ≤ 12`), the exact far-edge Kemeny derivatives, exact
    Theorem `kbounds` upper bounds (`K`), inequality checks `dK_far ≤ K`, decimal rounding checks,
    and strict optimality across all lollipop graphs `L_{r', s'}` (`r', s' ≥ 1`, `r' + s' = n`) are
    proved unconditionally; global optimality over *all* connected `n`-vertex graphs for `n ≥ 5`
    remains open under `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`.
  - For Table 3 (`fig:eight-ninths`, `P_{15}`), exact `kemenyEdgeDeriv`, `kemenyConstant`, `ΔK`,
    decimal checks, and minimizer separation are proved across pairs `{0, k}` incident to vertex `0`.
  - Section 4 consists of informal remarks and future directions for weighted and directed graphs
    rather than theorem statements.

## Formalization Notes

Three statement and numerical discrepancies occur in the compiled source
(`main.tex`, `arXiv:2211.01495v2`). Each item has a compiling Lean
4 counterexample or exact-value proof under standard Lean axioms together with the corresponding
sharp value or repair:

1. **Small-order `L_{3, n - 3}` maximality claim (`main.tex:1056`, `arXiv:2211.01495v2`)**:
   In Section 3.2 (*Maximum Value (Lollipop Graphs)*), the text states that for all graphs on
   $n \le 7$ vertices, the maximum directional edge derivative of Kemeny's constant occurs on the
   lollipop graph $L_{3, n - 3}$ with respect to its far edge. At $n = 4$, the lollipop graph
   $L_{3, 1}$ (`SimpleGraph.pawGraph`) has Kemeny edge derivative $5 / 32 = 0.15625$ along its
   pendant far edge $\{2, 3\}$, whereas the path graph $P_4 \simeq L_{2, 2}$ has Kemeny edge
   derivative $4 / 9 \approx 0.44444$ along its far edge $\{2, 3\}$ (and even within $L_{3, 1}$
   itself, the clique edge $\{0, 1\}$ has derivative $49 / 288 \approx 0.17014 > 5 / 32$). For
   $n \le 3$, $n - 3 \le 0$ does not yield a $K_3$-to-path lollipop graph.
   - *Counterexamples & sharp repair*:
     `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_three_one_lt_two_two`,
     `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_three_one_lt_max_four`, and
     `Papers.arxiv_2211_01495.kemenyEdgeDeriv_pawGraph_pendant_lt_opp` refute the $n = 4$ claim.
     Exhaustive classification of all connected simple graphs on `Fin 4`
     (`Papers.arxiv_2211_01495.finFour_connected_iso_prototype`) establishes
     `SimpleGraph.maxKemenyEdgeDeriv 4 = 4 / 9`
     (`Papers.arxiv_2211_01495.maxKemenyEdgeDeriv_four`), attained on $P_4 \simeq L_{2, 2}$
     (`Papers.arxiv_2211_01495.kemenyEdgeDeriv_pathGraph_four_farEdge`,
     `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_two_two_farEdge`), together with
     `SimpleGraph.minKemenyEdgeDeriv 4 = -32 / 9`
     (`Papers.arxiv_2211_01495.minKemenyEdgeDeriv_four`). For $n = 2, 3$,
     `SimpleGraph.maxKemenyEdgeDeriv 2 = 0` (`SimpleGraph.maxKemenyEdgeDeriv_two`,
     `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_one_one`) and
     `SimpleGraph.maxKemenyEdgeDeriv 3 = 0` (`Papers.arxiv_2211_01495.maxKemenyEdgeDeriv_three`,
     `Papers.arxiv_2211_01495.lollipop_and_path_extremal_three`) hold on $K_2 \simeq L_{1, 1}$
     and $P_3 \simeq L_{2, 1}$, while for $5 \le n \le 7$, $L_{3, n - 3}$ uniquely maximizes the
     far-edge derivative among lollipop graphs
     (`Papers.arxiv_2211_01495.lollipop_farEdge_max_five`,
     `Papers.arxiv_2211_01495.lollipop_farEdge_max_six`,
     `Papers.arxiv_2211_01495.lollipop_farEdge_max_seven`).
2. **Table 1 (`fig:max-dk`) far-edge derivative for $L_{3, 3}$ at $n = 6$ (`main.tex:1065`, `arXiv:2211.01495v2`)**:
   Table 1 prints `d𝒦 / d{n - 1, n} = 1.86` for $L_{3, 3}$, whereas exact rational evaluation yields
   $133 / 72 = 1.847222\dots < 1.855$, which rounds to `1.85` at two decimal places. Verified in
   `Papers.arxiv_2211_01495.lollipop_table1_farEdgeDeriv_exact`,
   `Papers.arxiv_2211_01495.lollipop_three_three_farEdge_lt_printed`, and
   `Papers.arxiv_2211_01495.lollipop_three_three_farEdge_rounding`.
3. **Table 2 (`fig:min-dk`) Theorem `kbounds` lower bound for $P_6$ at $n = 6$ (`main.tex:1125`, `arXiv:2211.01495v2`)**:
   Table 2 prints `-52` in the `Lower Bound` row for $P_6$, whereas exact evaluation of
   $\bigl(\sum_{\lambda \ne 0} -2 / \lambda^2\bigr) + \mathcal{K}(P_6)$ yields $-264 / 5 = -52.8$.
   Verified in `Papers.arxiv_2211_01495.pathGraph_table2_kbounds_lower_exact` and
   `Papers.arxiv_2211_01495.pathGraph_six_kbounds_lower_ne_neg_fiftyTwo`.

## Module Structure

All paper-specific declarations reside inside `namespace Papers.arxiv_2211_01495` and are
re-exported by `Papers/arxiv_2211_01495.lean`:

- `Papers/arxiv_2211_01495/Lancaster.lean`: implicit-function construction of local `C^∞` and
  real-analytic unit-norm simple-eigenpair branches around real symmetric matrices, first-variation
  eigenvalue derivative formula, and simple-eigenvalue multiplicity characterization (Section 2).
- `Papers/arxiv_2211_01495/EdgeDerivative.lean`: parameterized normalized Laplacian `ℒ(t)`,
  entrywise derivative at `t = 0` matching `SimpleGraph.normLapDeriv`, smooth simple-eigenvalue
  branch bridge to `SimpleGraph.normLapEdgeDeriv`, orthonormal-basis formula, and linearity in
  vertex pairs (Section 2, Lemmas `the-other-formula` and `deriv definition`, and Observation).
- `Papers/arxiv_2211_01495/SpectralStructure.lean`: vanishing of `normLapEdgeDeriv` at `λ = 0` and
  `λ = 2`, bipartite eigenspace symmetry, and `d(2 - λ)/de = -dλ/de` along edges of bipartite
  graphs (Section 2.1, Theorems `lambda-zero`, `lambda-two`, Corollary, and `eigval-symmetric`).
- `Papers/arxiv_2211_01495/Twins.lean`: eigenvalue and edge-derivative theorems and corollaries for
  connected (true) twins and non-adjacent (false) twins (Sections 2.1 and 2.3, Theorems `twins connected`
  and `twins non-adjacent`, Corollaries `cor: twins connected` and `cor:twins iso`).
- `Papers/arxiv_2211_01495/TraceSumsAndBounds.lean`: vanishing of the sum of `normLapEdgeDeriv`
  over all eigenvalues with multiplicity and over all graph edges, vanishing on edge-transitive
  graphs, connected-bipartite non-edge formulas (`0` across parts and `-2 / |E|` within a part),
  and sharp universal bounds `-λ ≤ dλ/d{x, y} ≤ 2 - λ` (Sections 2.1–2.4, Theorems `edge-sum-0`,
  `evals-sum-0`, `edge-trans`, `bipartite-nonedge-diffpart`, `bipartite-nonedge-samepart`, and
  `lambda-bounds`).
- `Papers/arxiv_2211_01495/Kemeny.lean`: analytical `HasDerivAt` proof that the Moore–Penrose
  trace `t ↦ tr(ℒ(t)⁺)` has derivative `SimpleGraph.kemenyEdgeDeriv` at `t = 0` on connected
  graphs, Levene–Loizou spectral sum formula for `SimpleGraph.kemenyConstant`, vanishing of edge
  sums, vanishing on edge-transitive graphs, universal bounds on `d𝒦/d{x, y}`, unconditional
  `n = 2, 3` extremal classifications, and conditional consequences of the three extremal
  conjectures (Section 3, Theorems `kprime`, `k-prime-complete-biparite-cycle`, and `kbounds`).
- `Papers/arxiv_2211_01495/RationalCore.lean`: integer pseudoinverse core and sorted simple-spectrum
  verification lemmas enabling exact rational spectral and Kemeny evaluations on concrete graphs and
  closed-form families.
- `Papers/arxiv_2211_01495/RankOneUpdate.lean`: general Sherman–Morrison rank-one edge-addition
  formula computing `(G + {x, y}).kemenyConstant` directly from an integer pseudoinverse core of
  `G`.
- `Papers/arxiv_2211_01495/Examples.lean`: parameterized four-vertex paw graph `SimpleGraph.pawGraph`
  (`L_{3, 1}`) normalized Laplacian entries and positive bridge Kemeny derivative `5 / 32`
  (Figure `fig:pawandL`).
- `Papers/arxiv_2211_01495/FuzzyPawExample.lean`: five-vertex fuzzy paw graph simple spectrum
  `{0, 1, 3/2, (5 ± √5)/4}`, all 50 edge/non-edge derivative table entries (exact rational and
  `ℚ(√5)` formulas plus `< 1 / 200` decimal bounds), row/column sum checks, Kemeny constant `11 / 3`,
  and exact edge Kemeny derivatives (Figures `fig:ex1`, `fig:fuzzy paw`, Example `derivatives`).
- `Papers/arxiv_2211_01495/BraessExamples.lean`: Braess paradoxes via clique-edge deletion on
  `SimpleGraph.barbellGraph 6 4 6` (`4201 / 42` down to `4961 / 51`, Figure `fig:barbell`) and
  non-edge addition on the 13-vertex `almostBarbellGraph` (`6373 / 115` up to `3463 / 60`, positive
  derivative `18049 / 7935`, Figure `fig:almost_barbell`).
- `Papers/arxiv_2211_01495/SmallOrderExtrema.lean`: four-vertex bipartite path non-edge benchmarks
  (`fig:bip`), complete classification of all six connected graphs on `Fin 4`, unconditional
  extrema `maxKemenyEdgeDeriv 4 = 4 / 9` and `minKemenyEdgeDeriv 4 = -32 / 9`, and the `n = 4`
  counterexample `5 / 32 < 4 / 9` refuting `L_{3, n - 3}` maximality (`main.tex:1056`).
- `Papers/arxiv_2211_01495/LollipopCore.lean`: closed-form integer pseudoinverse core `lollipopCore`,
  Kemeny constant, and far-edge Kemeny derivative formulas for all `SimpleGraph.lollipopGraph r s`
  (`1 ≤ r`, `1 ≤ s`).
- `Papers/arxiv_2211_01495/LollipopTables.lean`: rational bridges and full verification of Section
  3.2 Table 1 (`fig:max-dk`, `5 ≤ n ≤ 12`), including `L_{r', s'}` optimality and the `L_{3, 3}`
  rounding note (`133 / 72 < 1.855`, `main.tex:1065`).
- `Papers/arxiv_2211_01495/PathTables.lean`: closed-form integer pseudoinverse core `pathCore` for
  `SimpleGraph.pathGraph n`, closed-form Theorem `kbounds` lower bound and chord-addition Kemeny
  constant, Section 3.2 Tables 2 and 3 (`fig:min-dk` and `fig:eight-ninths`), `P_{15}` minimizer
  separation (`k = 12` for `ΔK` vs `k = 14` for `kemenyEdgeDeriv`), and the `P_6` lower-bound note
  (`-264 / 5 < -52`, `main.tex:1125`).
