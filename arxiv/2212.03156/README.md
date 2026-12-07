# Extending Snow's Algorithm for Computations in the Finite Weyl Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rafael Stekolshchik**, *"Extending Snow's algorithm for computations in the finite Weyl groups"*, `arXiv:2212.03156v1`.

## Formalization Notes

The notes below record mathematical statement and formula discrepancies encountered while formalizing **Rafael Stekolshchik**, *"Extending Snow's algorithm for computations in the finite Weyl groups"*, `arXiv:2212.03156v1` (2022-12-06). Each item cites the exact compiled LaTeX location in `arXiv:2212.03156v1`, explains the mathematical discrepancy, and lists both the compiling Lean counterexample on canonical root-system carriers and the sharp amended statement in `namespace Papers.arxiv_2212_03156`.

---

### 1. Orbit Size and Maximal Level on Singular vs. Regular Dominant Weights

- **Compiled source location (`arXiv:2212.03156v1`)**: §1.1 (`Intro.tex`, lines 21–23) and §2.3 (`Intro.tex`, lines 191–202).
- **Note**: In §1.1, the introductory overview states that *"each element from the closure of the fundamental Weyl chamber generates a Weyl group orbit ($W$-orbit) whose length coincides with the order of the Weyl group."* Similarly, in §2.3, starting from an arbitrary dominant weight $\mu \in \Lambda^+$, the decomposition $W \cdot \mu = \bigsqcup_{i=0}^N L_i$ asserts that *"by Proposition A.6 the number $N$ is the number of positive roots in $C$, since this is the maximal length of a Weyl group element."* Both properties hold for interior (regular) dominant weights $v \in C$, whereas boundary (singular) dominant weights $v \in \overline{C} \setminus C$ have non-trivial parabolic wall stabilizers $W_v$ and strictly smaller orbits and maximal levels. On $D_4$, the non-zero first fundamental dominant weight $\bar\omega_1 \in \Lambda^+$ has orbit size $|W(D_4) \cdot \bar\omega_1| = 8 < 192 = |W(D_4)|$ with level sizes $[1, 1, 1, 2, 1, 1, 1]$ across levels $0 \dots 6$, attaining maximal non-empty level $6 < 12 = |\Phi^+|$ (`L_{12} = \emptyset`).
- **Lean counterexamples**:
  - `Papers.arxiv_2212_03156.d4FirstFundWeightRat_mem_dominantWeightSet`, `Papers.arxiv_2212_03156.d4FirstFundWeightRat_ne_zero`, `Papers.arxiv_2212_03156.ncard_orbit_d4FirstFundWeightRat`, `Papers.arxiv_2212_03156.orbitLevel_d4FirstFundWeightRat_six_nonempty`, `Papers.arxiv_2212_03156.orbitLevel_d4FirstFundWeightRat_eq_empty_of_ge_seven`, and `Papers.arxiv_2212_03156.orbitLevel_d4FirstFundWeightRat_ncard_posRoots_eq_empty` (`D4SnowLevels.lean`).
  - `Papers.arxiv_2212_03156.card_orbit_zero_lt_card_weylGroup` and `Papers.arxiv_2212_03156.orbitLevel_zero_weight_eq_empty` (`SnowAlgorithm.lean`).
- **Amended Lean statements**:
  - Regular dominant weights: `Papers.arxiv_2212_03156.card_orbit_eq_card_weylGroup_of_mem_openDominantChamber` and `Papers.arxiv_2212_03156.orbitLevel_ncard_posRoots_of_mem_openDominantChamber` (`SnowAlgorithm.lean`).
  - General dominant weights in $\overline{C}$: `Papers.arxiv_2212_03156.stabilizer_eq_parabolic_zeroCorootSet`, `Papers.arxiv_2212_03156.existsUnique_minimal_smul_eq_of_mem_dominantChamber`, `Papers.arxiv_2212_03156.weightLevel_le_ncard_posRoots`, and `Papers.arxiv_2212_03156.iUnion_orbitLevel_eq_orbit` (`SnowAlgorithm.lean`).

---

### 2. Printed Order of the Weyl Group $W(D_8)$

- **Compiled source location (`arXiv:2212.03156v1`)**: §1.2 (`Intro.tex`, line 109) and §2.4, Table 2.1 (, `Intro.tex`, line 288).
- **Note**: Both the execution-time summary in §1.2 and the `total` row of the $D_8$ column in Table 2.1 print the total number of elements of $W(D_8)$ as `5169960`. The order of $W(D_8)$ is $2^7 \cdot 8! = 5160960$, which also matches the sum of the individual level sizes listed in the $D_8$ column of Table 2.1 (`Intro.tex`, lines 254–282).
- **Lean counterexample**: `Papers.arxiv_2212_03156.natCard_typeDSubgroup_d8_ne_printed` (`TypeD4RootSystem.lean`).
- **Amended Lean statement**: `Papers.arxiv_2212_03156.natCard_typeDSubgroup_d8` (`Nat.card (SignedPerm.typeDSubgroup 8) = 5160960` in `TypeD4RootSystem.lean`).

---

### 3. Coordinate Subscript in Theorem 2.1

- **Compiled source location (`arXiv:2212.03156v1`)**: §2.4, Theorem 2.1 (, `Intro.tex`, lines 322 and 328–329).
- **Note**: In Theorem 2.1, line 322 prints `$x_i \geq 0$ for $j > i$` (with subscript $i$ instead of $j$), and Eq. `(2.8)` on line 329 prints `$x_k \geq 0, j > i$` (reusing the level index $k$ instead of $j$), whereas the accompanying prose on line 325 states *"the coordinates of $s_i(\nu)$ after the $i$th are nonnegative"*, i.e., $x_j \ge 0$ for all $j > i$. Because $(s_i(\nu))_i = -\nu_i < 0$ whenever $\nu_i > 0$, requiring $x_i \ge 0$ alongside $y_i > 0$ produces the empty set.
- **Lean counterexamples**: `Papers.arxiv_2212_03156.weightCoords_ofIdx_smul_self`, `Papers.arxiv_2212_03156.snowLiteralSelfIndex_empty`, and the rank-two $B_2$ witness `Papers.arxiv_2212_03156.snowLiteralB2Witness` (`SnowAlgorithm.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.snowExistsUniqueParent`, `Papers.arxiv_2212_03156.snowTransitionEquiv`, and `Papers.arxiv_2212_03156.nodup_snowLevels` (`SnowAlgorithm.lean`).

---

### 4. Strict Dictionary Inequality $\delta < \nu / 2$ in Remark 3.1 When $\omega_2 = 0$

- **Compiled source location (`arXiv:2212.03156v1`)**: §3.3, Remark 3.1 (`Intro.tex`, lines 448–460).
- **Note**: Remark 3.1 establishes the exact relation $\delta = (\nu - \omega_2)/2$ between the level size $\nu = |L_k|$, the count $\omega_2$ of elements of order $2$ in $L_k$, and the count $\delta$ of non-involution inverse pairs recorded in the dictionary during the level pass, and then states (lines 457–458): *"The number of elements of any level in the dictionary will always be less than half of all elements of this level."* From $2\delta = \nu - \omega_2$, the non-strict bound $2\delta \le \nu$ holds universally, whereas strict inequality $2\delta < \nu$ holds at a level $k \ge 1$ if and only if $\omega_2 > 0$. On $W(A_2)$ at level $k = 2$, $L_2 = \{s_1 s_2, s_2 s_1\}$ consists solely of two mutually inverse elements of order $3$, giving $\nu = 2$, $\omega_2 = 0$, and $\delta = 1 = \nu / 2$ ($2\delta = \nu$). On $W(D_4)$, every level $0 \le k \le 12$ contains at least one self-inverse element, so $2\delta < \nu$ holds strictly across all $13$ levels of $W(D_4)$.
- **Lean counterexample**: `Papers.arxiv_2212_03156.remarkable_strict_ineq_fails_A2_level_two` (`ExtendedSnow.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.remarkable_level_partition_counts` (`ExtendedSnow.lean`) and the $W(D_4)$ strict-inequality theorem `Papers.arxiv_2212_03156.two_mul_pairs_lt_length_d4SnowDoubleLevels` (`D4SnowLevels.lean`).

---

### 5. Printed Matrix for Level-$2$ Element $8$ ($s_2 s_4$) in Table 5.3

- **Compiled source location (`arXiv:2212.03156v1`)**: §5, Table 5.3 (, `D4_LevelLatex_0_1_2.tex`, lines 148–151).
- **Note**: For level-$2$ element $N^\circ = 8$ ($s_2 s_4$, listed with order $3$ and inverse $N^\circ = 5$, $s_4 s_2$), Table 5.3 prints rows $2$–$4$ of the $4 \times 4$ representation matrix as $[1, 0, -1, 1]$, $[0, 0, -1, 0]$, $[0, 1, 0, 1]$. That printed matrix does not equal the product `s2 * s4`, does not cube to $I_4$, and does not invert the matrix of $s_4 s_2$; the true matrix of $s_2 s_4$ has rows $[1, 0, 0, 0]$, $[1, 0, 1, -1]$, $[0, 0, 1, 0]$, $[0, 1, 0, -1]$, matching the Python sample output in Appendix B.4 (`App_implem.tex`, lines 304–307).
- **Lean counterexamples**: `Papers.arxiv_2212_03156.d4WordMatrix_s2_s4_ne_printed`, `Papers.arxiv_2212_03156.d4PrintedTable53S2S4Matrix_pow_three_ne_one`, and `Papers.arxiv_2212_03156.d4PrintedTable53S2S4Matrix_mul_s4_s2_ne_one` (`D4SnowLevels.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.d4WordMatrix_s2_s4_pow_three` and `Papers.arxiv_2212_03156.d4SnowDoubleLevels_two_matrices` (`D4SnowLevels.lean`).

---

### 6. Dominant Weight Quantifier Over $\Phi$ vs. $\Phi^+$ in Eq. 

- **Compiled source location (`arXiv:2212.03156v1`)**: Appendix A.2, Eq. `(A.4)` (, `App_weights.tex`, lines 63–68; cf. `Intro.tex`, line 167).
- **Note**: Eq. `(A.4)` defines a dominant weight $\lambda \in \mathcal{E}$ by requiring $\langle \lambda, \alpha \rangle \in \mathbb{Z}$ and $\langle \lambda, \alpha \rangle \ge 0$ *"for all $\alpha \in \Phi$"*. Because $-\alpha \in \Phi$ whenever $\alpha \in \Phi$ and $\langle \lambda, -\alpha \rangle = -\langle \lambda, \alpha \rangle$, requiring non-negativity across all of $\Phi$ forces $\langle \lambda, \alpha \rangle = 0$ for every root (and thus $\lambda = 0$ in the root span), whereas Eq. `(A.8)` ($\Lambda^+ = \Lambda \cap \overline{C}$) and §A.2.2 ($\langle \bar\omega_i, \alpha_j \rangle = \delta_{ij}$) use the standard restriction $\langle \lambda, \alpha \rangle \ge 0$ for all $\alpha \in \Phi^+$ (equivalently $\alpha \in \Delta$).
- **Lean counterexample**: `Papers.arxiv_2212_03156.not_forall_coroot'_nonneg_of_ne_zero` (`WeightFoundations.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.dominantWeightSet` and `Papers.arxiv_2212_03156.mem_dominantWeightSet_iff_isDominantIntegral` (`WeightFoundations.lean`).

---

### 7. Simple-Root Coordinate Indexing in §A.3.3

- **Compiled source location (`arXiv:2212.03156v1`)**: Appendix A.3.3 (, `App_weights.tex`, lines 166–181; cf. Appendix B.3, `App_implem.tex`, line 125).
- **Note**: With $m_j = \langle \lambda, \alpha_j \rangle$ and $c_{ij} = \langle \alpha_i, \alpha_j \rangle$ (`⟨x, β⟩ = 2(x, β)/(β, β)`), expanding a simple root in the fundamental weights gives $\alpha_i = \sum_{j=1}^l c_{ij} \bar\omega_j$ (the $i$-th row of $C$), so $s_i(\lambda) = \lambda - m_i \alpha_i$ has $j$-th coordinate $m_j - m_i c_{ij}$ as in Eq. `(A.14)`. The intermediate display on line 167 writes $\alpha_j = \sum_{i=1}^l c_{ij} \bar\omega_i$ (and `newPossibleWeight` in Appendix B.3 line 125 indexes `Cmatr[jW][numbRefl]`), which agrees with $c_{ij}$ when the Cartan matrix is symmetric (including $D_4$) but differs on non-simply-laced root systems such as $B_2$.
- **Lean counterexamples**: `Papers.arxiv_2212_03156.root_B_two_ne_sum_transposed_cartanMatrix`, `Papers.arxiv_2212_03156.root_rationalRootSystem_B_two_ne_sum_transposed_cartanMatrix`, and `Papers.arxiv_2212_03156.weightCoords_reflection_B_two_ne_transposed` (`WeightFoundations.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.root_eq_sum_cartanRow_smul_fundamentalWeightBasis`, `Papers.arxiv_2212_03156.weightCoords_ofIdx_smul`, and `Papers.arxiv_2212_03156.weightCoords_ofIdx_smul_of_isSymm_cartanMatrix` (`WeightFoundations.lean`).

---

### 8. Displayed Formulas for $e_4$ and the $D_4$ Cartan Matrix $B$ in Appendix A.6

- **Compiled source location (`arXiv:2212.03156v1`)**: Appendix A.6 (`App_weights.tex`, lines 236 and 259–265).
- **Note**:
  1. Line 236 prints the fourth canonical basis vector in terms of the Bourbaki simple roots as $e_4 = \frac{\alpha_4 - \alpha_4}{2}$ (which vanishes identically) instead of $e_4 = \frac{\alpha_4 - \alpha_3}{2}$.
  2. Line 262 prints the $(2, 2)$ entry of the $D_4$ Cartan matrix $B$ as $-2$ instead of $2$ (whereas `Cmatr` in Appendix B.1 line 39 prints $2$), so the displayed matrix $B$ fails $B B^{-1} = I_4$.
- **Lean counterexamples**: `Papers.arxiv_2212_03156.d4StdBasis_three_ne_printed` and `Papers.arxiv_2212_03156.d4PrintedMatrixEqA20_mul_inv_ne_one` (`TypeD4RootSystem.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.d4StdBasis_three_eq` and `Papers.arxiv_2212_03156.d4CartanMatrix_mul_inv` (`TypeD4RootSystem.lean`).

---

### 9. $1$-Based vs. $0$-Based `N^o in Level` Indexing in Section 6 Table 

- **Compiled source location (`arXiv:2212.03156v1`)**: §6, Table  (`D4_CCLLatex_0_1.tex`, lines 14 and 25–36; cf. `Intro.tex`, lines 99–101, §5 Tables –, and `D4_CCLLatex_2.tex`–`D4_CCLLatex_11_12.tex`).
- **Note**: All level tables in §5 (`D4_LevelLatex_0_1_2.tex`–`D4_LevelLatex_11_12.tex`, matching `n_in_lvl = 0 .. |L_k| - 1` in Appendix B) and all conjugacy-class tables for classes $2$ through $12$ (`D4_CCLLatex_2.tex`–`D4_CCLLatex_11_12.tex`, $179$ entries) record `N^o in Level` using $0$-based indexing (`0 .. |L_k| - 1`). By contrast, the two tables in `D4_CCLLatex_0_1.tex` (conjugacy class $0$, $1$ entry, and conjugacy class $1$, $12$ entries) record `N^o in Level` using $1$-based indexing (`idx + 1`): for example, class $0$ prints `(Level = 0, N^o in Level = 1)` whereas $L_0$ has a single element numbered $N^\circ = 0$ in §5; class $1$ prints `(1, 4)` for $s_4$ (`|L_1| = 4`, numbered $0 \dots 3$) and `(3, 16)` for $s_4 s_2 s_4$ (`|L_3| = 16`, numbered $0 \dots 15$); and `(3, 6)` appears both for $s_2 s_1 s_2$ in class $1$ ($0$-based index $5$ in $L_3$) and for $s_3 s_1 s_2$ in class $6$ ($0$-based index $6$ in $L_3$). Subtracting $1$ on classes $0$ and $1$ aligns all $192$ entries across §6 bijectively with §5 (`d4SnowDoubleLevels`).
- **Lean counterexamples**: `Papers.arxiv_2212_03156.d4ConjClass0_printedIdx_out_of_bounds`, `Papers.arxiv_2212_03156.d4ConjClass1_printedIdx_out_of_bounds`, and `Papers.arxiv_2212_03156.d4ConjClass1_class6_level3_idx6_collision` (`WeylOrdersAndTableLinks.lean`).
- **Amended Lean statements**: `Papers.arxiv_2212_03156.d4ConjClassTableEntries_zeroBased_lookup_of_two_le`, `Papers.arxiv_2212_03156.d4ConjClassTableEntries_oneBased_lookup_of_lt_two`, `Papers.arxiv_2212_03156.d4ConjClassTableEntries_normalized_lookup`, `Papers.arxiv_2212_03156.nodup_d4AllConjClassNormalizedLocations`, and `Papers.arxiv_2212_03156.mem_d4AllConjClassNormalizedLocations_iff` (`WeylOrdersAndTableLinks.lean`).

## Source & Attribution

- **Title**: *Extending Snow's algorithm for computations in the finite Weyl groups*
- **Author(s)**: Rafael Stekolshchik
- **Copyright**: Copyright © 2022 Rafael Stekolshchik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.03156 (`arXiv:2212.03156v1`); DOI: https://doi.org/10.1186/s13663-023-00755-w; Fixed Point Theory and Algorithms for Sciences and Engineering (2023) 2023:15, 1--45
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, theorems, propositions, algorithmic invariants, Carter diagram factorizations, signed cycle-type classifications, and explicit $W(D_4)$ level and conjugacy-class tables of `arXiv:2212.03156v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms. All paper-specific declarations reside in `namespace Papers.arxiv_2212_03156` on canonical `RootPairing`, `RootDatum`, `SignedPerm`, `Matrix`, and `LieAlgebra.IsKilling` carriers.

- **Covered in full**:
  - **Appendix A (§A.1–§A.6)**: Weyl chambers, simple transitivity of the Weyl group on open chambers, fundamental domain theorem for $\overline{C}$, dominant integral weights and dominance partial order, fundamental dominant weights, Coxeter length as positive-root inversion count, length step under simple reflections, uniqueness of the longest element $w_0$, Snow's coordinate reflection formula, Lie module weight spaces, Cartan's theorem of the highest weight over $\mathbb{C}$, and the Euclidean realization and inverse Cartan matrix of type $D_4$.
  - **Sections 1–2**: minimal Coxeter-length weight levels, orbit cardinality and Kostant minimal coset representatives on regular vs. singular dominant weights, the three-case simple-reflection level transition law, disjoint orbit-level decomposition, Snow's repetition-free parent uniqueness theorem, and executable duplicate-free level and reduced-word traversal.
  - **Section 3 & Appendix B**: word-reversal inverse law and non-preservation of Snow's canonical reduced words, faithful simple-root matrix representation, matrix-inversion-free double identification `(word, matr)`, single-pass dictionary inverse pairing (Cases 1–3), the exact count relation $2\delta = \nu - \omega_2$, and both its general sharp bound $2\delta \le \nu$ (with $W(A_2)$ equality witness) and strict inequality $2\delta < \nu$ across all $13$ levels of $W(D_4)$.
  - **Sections 4–6**: Carter diagram factorizations of $D_4(a_1)$ and $4A_1$, Carter's signed cycle-types on $B_n$ and $D_n$, complete partition of all $192$ elements of $W(D_4)$ across $13$ Coxeter-length levels (`[1, 4, 9, 16, 23, 28, 30, 28, 23, 16, 9, 4, 1]`) and across $13$ conjugacy classes (`Nat.card (ConjClasses d4RootDatum.weylGroup) = 13`), cross-table `(Element, Level, N^o in Level)` lookup from all $192$ entries of §6 into `d4SnowDoubleLevels` (§5), element-order spectrum $\{1, 2, 3, 4, 6\}$ (`1 + 43 + 32 + 84 + 32 = 192`), sample Python output verification, and exact Weyl group orders for $B_7$, $E_7$, $D_8$, and $B_8$.
- **Out-of-scope empirical prose**: hardware CPU runtime measurements (in seconds on Python 3.7.3 in §1.2 and Table 2.1), multi-million per-level Python benchmark output rows in Table 2.1 for $B_7$, $D_8$, $E_7$, and $B_8$, and empirical hash-table complexity remarks for CPython 2 vs. CPython 3 (§3.4) are non-mathematical runtime benchmarks; the exact total group orders of $W(B_7)$, $W(E_7)$, $W(D_8)$, and $W(B_8)$ as well as all mathematical single-pass fold invariants and complete $W(D_4)$ level/conjugacy tables are formalized.

## Section-to-Module Mapping

| Source section (`arXiv:2212.03156v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| Appendix A.1–A.5 (`App_weights.tex`) | [`WeightFoundations.lean`](Papers/arxiv_2212_03156/WeightFoundations.lean) | `weylGroupEquivOpenChambers`, `existsUnique_mem_openWeylChambers`, `existsUnique_orbit_inter_dominantChamber`, `mem_dominantChamber_iff_forall_weylGroup_weightLE`, `existsUnique_orbit_isDominantIntegral`, `weylLength_eq_ncard_posRoots_sent_to_negRoots`, `weylLength_ofIdx_mul_of_inv_mem_posRoots`, `existsUnique_weylLength_eq_ncard_posRoots`, `root_eq_sum_cartanRow_smul_fundamentalWeightBasis`, `weightCoords_ofIdx_smul`, `cartan_highest_weight_existsUnique`, `cartan_highest_weight_nonempty_equiv_iff`, `cartan_highest_weight_exists_irreducible` |
| §1.1 & §2 (`Intro.tex`) | [`SnowAlgorithm.lean`](Papers/arxiv_2212_03156/SnowAlgorithm.lean) | `weightLevel`, `weylGroupEquivOrbit`, `existsUnique_minimal_smul_eq_of_mem_dominantChamber`, `weightLevel_ofIdx_smul`, `orbitLevel`, `pairwiseDisjoint_orbitLevel`, `iUnion_orbitLevel_eq_orbit`, `snowExistsUniqueParent`, `snowTransitionEquiv`, `snowLevels`, `snowWordLevels`, `nodup_snowLevels`, `nodup_map_wordProd_snowWordLevels`, `snowCanonicalWord` |
| §1.2, §3 & Appendix B.2–B.3 (`Intro.tex`, `App_implem.tex`) | [`ExtendedSnow.lean`](Papers/arxiv_2212_03156/ExtendedSnow.lean) | `reindexedWordProd_inv_eq_reverse`, `snowCanonicalWord_reverse_ne_B2`, `simpleReflMatrix`, `weylToMatrixHom`, `weylToMatrixHom_injective`, `SnowDoubleElem`, `weylSnowDoubleLevels`, `snowSinglePassPairing`, `snowSinglePassPairing_weylSnowDoubleLevels_spec`, `remarkable_level_partition_counts`, `remarkable_strict_ineq_fails_A2_level_two` |
| §1.2, §2.4.1, §4.1, Appendix A.6 & B.1 (`App_weights.tex`, `CCL_D4_explain.tex`, `App_implem.tex`) | [`TypeD4RootSystem.lean`](Papers/arxiv_2212_03156/TypeD4RootSystem.lean) | `d4RootDatum`, `d4Base`, `d4CartanMatrix`, `d4CartanInv`, `d4FundWeightEuclid_eq_cartanInv_smul`, `d4ReflMatrix`, `d4WeylToMatrixHom_injective`, `d4WeylEquivTypeD`, `natCard_d4WeylGroup`, `card_signedPerm_b7`, `card_signedPerm_b8`, `natCard_typeDSubgroup_d8`, `d4Class11_conj_s1_eq_carter`, `d4Class12_eq_four_orthog_refls` |
| §4.2, Tables 4.1–4.2 & §6 (`CCL_D4_explain.tex`, `D4_CCLLatex_*.tex`) | [`D4ConjugacyClasses.lean`](Papers/arxiv_2212_03156/D4ConjugacyClasses.lean) | `signedPermEuclidAct`, `signedCycleType`, `signedCycleType_eq_of_isConj`, `d4Class8_basis_and_cycleType`..`d4Class12_basis_and_cycleType`, `d4Split_cycleType_22`, `d4Split_cycleType_4`, `d4ConjClassTableWords`, `isReduced_d4ConjClassTableWords`, `existsUnique_isConj_d4ConjClassRep`, `d4ConjClassesEquiv`, `natCard_conjClasses_d4WeylGroup` |
| §2.3, §5 & Appendix B.4 (`D4_LevelLatex_*.tex`, `App_implem.tex`) | [`D4SnowLevels.lean`](Papers/arxiv_2212_03156/D4SnowLevels.lean) | `d4SnowDoubleLevels`, `map_d4SnowElemToRat_d4SnowDoubleLevels`, `map_length_d4SnowDoubleLevels`, `d4AllSnowWords`, `nodup_d4AllSnowWords`, `mem_d4AllSnowWords`, `two_mul_pairs_lt_length_d4SnowDoubleLevels`, `d4SnowDoubleLevels_two_pairing`, `d4SnowDoubleLevels_twelve`, `orbitLevel_d4FirstFundWeightRat_ncard_posRoots_eq_empty` |
| §1.2, Table 2.1 & §6 cross-table lookup (`Intro.tex`, `D4_CCLLatex_*.tex`) | [`WeylOrdersAndTableLinks.lean`](Papers/arxiv_2212_03156/WeylOrdersAndTableLinks.lean) | `natCard_e7WeylGroup`, `mem_map_word_d4SnowDoubleLevels_of_mem_tableWords`, `d4ConjClassTableEntries`, `level_eq_length_of_mem_d4ConjClassTableEntries`, `d4ConjClassTableEntries_zeroBased_lookup_of_two_le`, `d4ConjClassTableEntries_oneBased_lookup_of_lt_two`, `d4ConjClassTableEntries_normalized_lookup`, `nodup_d4AllConjClassNormalizedLocations`, `mem_d4AllConjClassNormalizedLocations_iff` |

Statement and formula discrepancies identified in `arXiv:2212.03156v1` and their repaired Lean counterparts are recorded in `## Formalization Notes`.
