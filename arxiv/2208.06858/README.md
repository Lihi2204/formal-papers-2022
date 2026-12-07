# The Success Probability in Levine's Hat Problem, and Independent Sets in Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Noga Alon, Ehud Friedgut, Gil Kalai, and Guy Kindler, *"The Success Probability in Levine's Hat Problem, and Independent Sets in Graphs"* (`arXiv:2208.06858v2`, *SIAM Journal on Discrete Mathematics*, 2023).

## Formalization Notes

This document records two minor discrepancies identified during formal verification of Alon, Friedgut, Kalai, and Kindler, *"The Success Probability in Levine's Hat Problem, and Independent Sets in Graphs"* (`main.tex`, `arXiv:2208.06858v2`). Both issues leave the paper's main theorems (Theorem 1.2, Theorem 4.2, etc.) unaffected once repaired as stated below; compiling Lean 4 counterexamples and general repairs live in [ErrataCounterexamples.lean](Papers/arxiv_2208_06858/ErrataCounterexamples.lean).

### 1. Missing $n \ge n_0(d)$ Hypothesis in the Section 3.2 Blocker-Construction Lemma (Lemma 3.3)

- **Source location**: `main.tex:666–673` (Section 3.2, *Constructing blockers for the hats game*; proof at `main.tex:682–696`).
- **Statement in preprint**: Defining $k(1) = 2$, $\beta(1) = 1$, $k(d+1) = k(d)\binom{2k(d)}{k(d)}$, and $\beta(d+1) = \beta(d)\bigl(2\binom{2k(d)}{k(d)}\bigr)^{-1}$, the lemma states *"Then, for every $d$ there exist a family of blockers $A_1, \dots, A_r \subset B^d$ with (1) $|A_i| = k(d)$ for all $i$, (2) $\mu(\bigcup A_i) \ge \beta(d)$"*, without an explicit threshold $n \ge n_0(d)$ on the stack height $n$ in $B = \{0, 1\}^n$.
- **Note**: The proof constructs $\ell$-tuples of distinct vectors from partitions of $[n]$ into $2k(d)$ nonempty parts, which requires $n$ to be large enough relative to $d$. When $d = 2$ and $n = 1$, $k(2) = 12$ and $\beta(2) = 1/12$, whereas $|B^2| = (2^1)^2 = 4 < 12$, so no $12$-element subset of $B^2$ exists. Similarly, at $d = 2, n = 2$, $|B^2| = 16 < 24$ (precluding two disjoint $12$-blockers), and at $d = 3, n = 2$, $|B^3| = 64 < k(3) = 12\binom{24}{12}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2208_06858.erratum_blocker_lemma_d2_n1` (along with `erratum_blocker_lemma_fails_at_d2_n1`, `erratum_blocker_lemma_d2_n2_no_two_disjoint`, and `erratum_blocker_lemma_d3_n2`) provides a formal counterexample to the unguarded small-$n$ claims in [ErrataCounterexamples.lean](Papers/arxiv_2208_06858/ErrataCounterexamples.lean).
  - `Papers.arxiv_2208_06858.exists_dictBlockers` in [BlockersMain.lean](Papers/arxiv_2208_06858/BlockersMain.lean) proves the amended statement quantifying `∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ...` for all $d \ge 1$ (covering $d = 1$ with $n_0 = 1$ as well as $d > 1$, which feeds cleanly into `corollary_pDict_succ_le` and `theorem_main` as $n \to \infty$).

### 2. Head/Tail Index Swap in the Proof of Theorem 4.2 (Section 4.1)

- **Source location**: `main.tex:812–816` (Section 4.1, *Proof of Theorem 4.2*, `main.tex:792–819`).
- **Statement in preprint**: For a set $H$ of at most $k$ directed edges in $K = \{1, \dots, 2k\}$, the proof writes *"Let $S$ be a set of $k$ points in $K$ that does not contain the head of any of these $k$ directed edges, and put $T = K - S$. Then the maximum independent set consisting of all pairs $(s, t)$ with $s \in S, t \in T$ does not intersect $H$."*
- **Note**: For a pair $(s, t) \in S \times T$, $s$ is the *tail* and $t \in K \setminus S$ is the *head*. Avoiding all *heads* forces $t \notin S$ (hence $t \in T = K \setminus S$), which fails to avoid $H$. Specifically, when $k = 1$, $K = \{0, 1\}$, and $H = \{(0, 1)\}$, the $1$-subset $S = \{0\}$ avoids every head ($1 \notin S$), yet $(0, 1) \in S \times (K \setminus S)$ lies in $H$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2208_06858.erratum_t12_head_typo_k1` and `erratum_t12_head_typo_forall_k1` in [ErrataCounterexamples.lean](Papers/arxiv_2208_06858/ErrataCounterexamples.lean) prove that avoiding heads fails at $k = 1$.
  - `Papers.arxiv_2208_06858.disjoint_shiftBipartite_of_forall_tail_notMem` and `exists_maxIndepSet_disjoint_of_card_le` (and `maxIndepHittingNum_shiftGraph` in [ShiftAndRegularHitting.lean](Papers/arxiv_2208_06858/ShiftAndRegularHitting.lean)) prove the valid proof step obtained by choosing $S$ of cardinality $k$ disjoint from the *tails* (equivalently, containing all *heads*).

## Source & Attribution

- **Title**: *The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs*
- **Author(s)**: Noga Alon, Ehud Friedgut, Gil Kalai, Guy Kindler
- **Copyright**: Copyright © 2023 Noga Alon, Ehud Friedgut, Gil Kalai, Guy Kindler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06858 (`arXiv:2208.06858v2`); DOI: https://doi.org/10.1137/22m1515975; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, conjecture statements, and conjecture implications in `main.tex` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom or external pillar axioms. In particular, cited background theorems — Hajnal's theorem, Sapozhenko's regular-graph container theorem, Harris's (FKG) inequality, Kleitman's diameter theorem and extremal ball uniqueness, Spencer's $\sqrt{T}$ vector discrepancy theorem, and Kneser's chromatic number — are proved from first principles in `Mathlib` and `PaperLib` under standard Lean axioms. Open conjectures stated in the paper (Conjectures 1.1, 2.1, 2.2, 2.6, 2.8, 2.9, 4.1, and 5.1) are formalized as `Prop` definitions, with every stated implication proved unconditionally under standard Lean axioms.

Two minor discrepancies in the source preprint (a missing large-$n$ threshold $n \ge n_0(d)$ in the Section 3.2 blocker-construction lemma, Lemma 3.3, and a head/tail index swap in the Section 4 proof of Theorem 4.2) are documented with compiling Lean counterexamples and amended statements in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2208_06858`)

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2208_06858/Defs.lean) | Cooperative guessing games, direct & inductive strategies (`DirectStrategy`, `IndStrategy`, `directIndEquiv`), cube families (`dictFamily`, `intersectingFamily`, `balancedMonotoneFamily`), asymptotic success probabilities (`pDict`, `pIntersecting`, `pMonotone`), Conjectures 1.1, 2.1, 2.2 & implications |
| [LoopedGraphDefs.lean](Papers/arxiv_2208_06858/LoopedGraphDefs.lean) | Looped graphs (`LoopedGraph`), Hamming box powers (`LoopedGraph.boxProd`, `LoopedGraph.boxPower`), simple-graph conversions, looped Kneser cube $K(n)$ (`kneserCubeGraph`), and Conjecture 2.6 |
| [KneserAndPartition.lean](Papers/arxiv_2208_06858/KneserAndPartition.lean) | Observation $p_{\mathrm{intersecting}}(t,n) = \bar{\alpha}(K(n)^{\square t})$, equivalence Conjecture 2.1 $\iff$ Conjecture 2.6, Lemma 2.7, Harris's inequality (`fkg_cube_upperSet`), $p_{\mathrm{intersecting}}(2) \le 3/8$, and Inequality (1) |
| [RandomSubgraphDefs.lean](Papers/arxiv_2208_06858/RandomSubgraphDefs.lean) | $\mathcal{D}_r$ (`IsPosCorrHalfDist`), $\bar{\alpha}(G)$, vertex-partition $\alpha^*(G)$ (with `alphaStar_top_fin_two` anti-collapse witness), `inducedIndepNum`, $\alpha^{**}(G)$ (`alphaStarStar` via `SimpleGraph.avgInducedIndepRatio`), $\epsilon^*(\alpha)$, $\epsilon^{**}(\alpha)$, Conjectures 2.8 & 2.9, and disjoint-union invariance |
| [RandomSubgraphBounds.lean](Papers/arxiv_2208_06858/RandomSubgraphBounds.lean) | Combinatorial deletion bounds, Theorem 2.10 ($\alpha(G) = (1/4 + \tau)n \implies \alpha^{**}(G) \le 1/4 + \tau - \tau^2/3$), uniform $\ge 3/8$ gap, Theorem 2.11 for regular graphs ($\alpha(G) = (1/8 + \tau)n$), and finite upper-bound witnesses on $\epsilon^{**}$ |
| [KneserImplication.lean](Papers/arxiv_2208_06858/KneserImplication.lean) | Implication Conjecture 2.8 $\implies$ Conjecture 2.6 $\implies$ Conjecture 2.1 $\implies$ Conjecture 1.1 via simple Kneser cubes and isolated-vertex padding |
| [BlockersMain.lean](Papers/arxiv_2208_06858/BlockersMain.lean) | Blockers (`IsBlocker`, `IsDictBlocker`), Lemma 3.2, tower blocker construction (`exists_dictBlockers` with $n \ge n_0(d)$), Corollary 3.4 for $d \ge 1$, $p_{\mathrm{dict}}(2) \le 3/8$, and Theorem 1.2 ($p(t+1) < p(t)$) |
| [ShiftAndRegularHitting.lean](Papers/arxiv_2208_06858/ShiftAndRegularHitting.lean) | Conjecture 4.1, shift graph $G_k$ (Theorem 4.2), and regular-graph hitting-set bound (Proposition 4.4) |
| [HammingBallHitting.lean](Papers/arxiv_2208_06858/HammingBallHitting.lean) | Hamming-distance graph $G_{m,t}$ (Theorem 4.3, $h(G_{m,t}) = \Theta(t^2)$), Kneser $2t$ remark, and Section 5 chromatic bounds $2t \le \chi(G_{m,t}) \le O(t^2)$ |
| [KneserColoringBound.lean](Papers/arxiv_2208_06858/KneserColoringBound.lean) | Self-contained combinatorial proof of Kneser's chromatic lower bound $\chi(KG(n,k)) \ge n - 2k + 2$ via discrete Octahedral Tucker's Lemma |
| [BoldConjecture.lean](Papers/arxiv_2208_06858/BoldConjecture.lean) | Section 5 blocker-partition Conjecture 5.1 and proof that Conjecture 5.1 $\implies$ Conjecture 2.9 |
| [ErrataCounterexamples.lean](Papers/arxiv_2208_06858/ErrataCounterexamples.lean) | Compiling counterexamples and adjusted formulations for the discrepancies recorded in `## Formalization Notes` |

### Reusable Library Infrastructure (`PaperLib`)

- `PaperLib.Combinatorics.SimpleGraph.AvgInducedIndep`: average induced independence number and ratio (`SimpleGraph.avgInducedIndepNum`, `SimpleGraph.avgInducedIndepRatio`) with isomorphism and disjoint-union invariance (supporting `alphaStarStar`).
- `PaperLib.Combinatorics.SimpleGraph.Kneser`, `PaperLib.Combinatorics.SpectralGraph.BoxProduct`, and `PaperLib.Combinatorics.FractionalColoring.Basic`: canonical Kneser graphs (`SimpleGraph.kneserGraph`), Hamming box powers (`SimpleGraph.boxPower`), and independence/coloring APIs (supporting `kneserGraphEmbedKneserCubeGraph`, `simpleKneserCube`, and `BoldConjecture`).
- `PaperLib.Combinatorics.SimpleGraph.MaxIndepHitting`: `SimpleGraph.maxIndepFamily`, `SimpleGraph.maxIndepHittingNum`, Hajnal's intersection-union theorem (`SimpleGraph.hajnal_inter_add_union_ge`, `SimpleGraph.hajnal_filter_card_inter_ge`), and `SimpleGraph.BollobasErdosTuzaHittingConjecture` (supporting Proposition 2.12, Theorem 2.10, Theorem 2.11, Conjecture 4.1, Proposition 4.4).
- `PaperLib.Combinatorics.SimpleGraph.RegularContainer`: Sapozhenko's regular-graph independent-set container theorem (`SimpleGraph.exists_regular_container_finset`) and binary entropy bounds (`Real.binEntropyNat`, `Real.sum_choose_le_exp_mul_binEntropyNat`) (supporting Theorem 2.13, Theorem 2.11, Proposition 4.4).
- `PaperLib.Combinatorics.SetFamily.KleitmanUniqueness` and `PaperLib.InformationTheory.Coding.SpherePacking`: Kleitman's diameter theorem (`Finset.card_le_sum_choose_of_hammingDist_le`), extremal uniqueness of Hamming balls (`Finset.exists_eq_hammingBall_of_hammingDist_le_of_card_eq`), and Hamming ball / covering radius API (`TauCeti.hammingBall`, `TauCeti.coveringRadius`) (supporting Theorem 4.3).
- `PaperLib.Combinatorics.Discrepancy.Spencer`: Spencer's six-standard-deviations discrepancy theorem for set systems and signed vectors (`Discrepancy.exists_isSignVector_sum_mul_le_sqrt_fintype`) (supporting Theorem 4.3).

## Theorem Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2208_06858`) |
|:--- |:--- |
| Conjecture 1.1 (L220–222) | `LevineHatConjecture` |
| Theorem 1.2 (L224–226) | `theorem_main` |
| Folklore $p(2) \le 3/8$ (L236) | `pDict_two_le_three_eighths`, `pIntersecting_two_le_three_eighths` |
| Section 2 strategies & families (L254–283) | `DirectStrategy`, `IndStrategy`, `directIndEquiv`, `dictFamily`, `intersectingFamily`, `balancedMonotoneFamily`, `pDictFin_le_pIntersectingFin`, `pIntersectingFin_le_pMonotoneFin` |
| Conjectures 2.1, 2.2 (L285–290) | `KneserHatConjecture`, `MonotoneHatConjecture`, `monotoneHatConjecture_imp_kneserHatConjecture`, `kneserHatConjecture_imp_levineHatConjecture` |
| Section 2.1 $K(n)$, $G^{\square t}$, Observation, Conjecture 2.6 (L294–321) | `kneserCubeGraph`, `LoopedGraph.boxPower`, `pIntersectingFin_eq_barAlpha_kneserCubeGraph`, `Kneser2Conjecture`, `kneserHatConjecture_iff_kneser2Conjecture` |
| Lemma 2.7 (L341–346) | `lemma_p_succ`, `lemma_p_succ_dict`, `lemma_p_succ_intersecting` |
| Section 2.3 Harris inequality & Equation (1) (L358–380) | `fkg_cube_upperSet`, `InducedMaxInterDist`, `half_le_cond_inducedMaxInterDist`, `pIntersectingFin_succ_le`, `pIntersectingFin_succ_le_posCorr`, `pMonotoneFin_succ_le` |
| Section 2.4 Conjectures 2.8, 2.9 & implication (L391–435) | `IsPosCorrHalfDist`, `alphaStar`, `alphaStar_top_fin_two`, `alphaStarStar`, `epsStar`, `epsStar_le_one_eighth`, `epsStarStar`, `RandomIndSetConjecture`, `AlphaStarConjecture`, `randomIndSetConjecture_imp_kneser2Conjecture`, `randomIndSetConjecture_imp_alphaStarConjecture` |
| Theorem 2.10 (L437–443) | `theorem_t16`, `theorem_t16_le` |
| Theorem 2.11 (L445–453) | `theorem_p17` |
| Section 2.5 Proposition 2.12 & Theorem 2.13 (L471–549) | `SimpleGraph.hajnal_inter_add_union_ge`, `SimpleGraph.exists_regular_container_finset` |
| Section 3.1 Definition 3.1 & Lemma 3.2 (L646–657) | `IsBlocker`, `IsDictBlocker`, `lemma_blockers_fin`, `lemma_blockers` |
| Section 3.2 Lemma 3.3 & Corollary 3.4 (L666–680) | `blockerSize`, `blockerMeasure`, `exists_dictBlockers`, `corollary_pDict_succ_le` |
| Conjecture 4.1 (L708–714) | `BollobasErdosTuzaConjecture` |
| Theorem 4.2 (L717–722) | `shiftGraph`, `indepNum_shiftGraph`, `maxIndepHittingNum_shiftGraph`, `theorem_t12` |
| Theorem 4.3 (L723–730) | `hammingDistGraph`, `indepNum_hammingDistGraph`, `maxIndepHittingNum_hammingDistGraph_bounds`, `theorem_t13` |
| Proposition 4.4 (L741–747) | `proposition_p14` |
| Section 5 Conjecture 5.1 & implication (L877–884) | `BoldConjecture`, `boldConjecture_imp_alphaStarConjecture` |
| Section 5 $\chi(G_{m,t})$ bounds (L885–893) | `two_mul_le_chromaticNumber_hammingDistGraph`, `chromaticNumber_hammingDistGraph_le_maxIndepHittingNum`, `chromaticNumber_hammingDistGraph_bounds` |
