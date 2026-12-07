# Formalization of "A graphical representation of binary linear codes" (`arXiv:2205.10574v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper:

- **Title**: *A graphical representation of binary linear codes*
- **Authors**: Lisbeth Danyeli Delgado Ordoñez, John H. Castillo, and Alexander Holguín-Villa
- **Preprint**: `arXiv:2205.10574v1` ([https://arxiv.org/abs/2205.10574](https://arxiv.org/abs/2205.10574))

---

## Scope

All sections, definitions, theorems, corollaries, and concrete examples (including Figures 1, 2, 3,
and 4) of `arXiv:2205.10574v1` (`Graph_Codes_Final.tex`) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms. Two literal
statement discrepancies in `arXiv:2205.10574v1` have explicit compiling counterexamples and sharp
repaired formulations documented below.

---

## Formalization Notes

1. **Corollary 3.1 (, `Graph_Codes_Final.tex:330–340`, `arXiv:2205.10574v1`) — Equality vs. Upper Bound in Case 2**:
   - **Source statement**: For a binary linear code $\mathcal{C} \subseteq \mathbb{F}_2^n$ and
     cosets $\mathcal{C}_k, \mathcal{C}_l \in \mathfrak{cl}(\mathcal{C})$ with coset leaders
     $\boldsymbol{x}_k \in CL(\mathcal{C}_k)$ and $\boldsymbol{x}_l \in CL(\mathcal{C}_l)$,
     Corollary 3.1 asserts $d_\Gamma(\mathcal{C}_k, \mathcal{C}_l) = d(\boldsymbol{x}_k,
     \boldsymbol{x}_l)$ when $\mathcal{C}_k \prec \mathcal{C}_l$ and $\boldsymbol{x}_k \prec
     \boldsymbol{x}_l$ (Case 1), and $d_\Gamma(\mathcal{C}_k, \mathcal{C}_l) = d(\boldsymbol{x}_k,
     \boldsymbol{x}'') + d(\boldsymbol{x}'', \boldsymbol{x}_l)$ when $\mathcal{C}_k \not\prec
     \mathcal{C}_l$, $\mathcal{C}'' \in \Omega = \{\boldsymbol{y} + \mathcal{C} :
     \boldsymbol{y} + \mathcal{C} \prec \mathcal{C}_k \wedge \boldsymbol{y} + \mathcal{C} \prec
     \mathcal{C}_l\}$ maximizes $\mathrm{wt}(\mathcal{C}')$ over $\Omega$, and
     $\boldsymbol{x}'' \in CL(\mathcal{C}'')$ (Case 2).
   - **Formalization & counterexamples**: Case 1 holds unconditionally
     (`dist_cosetGraph_eq_hammingDist_of_wordSupportLT`,
     `dist_cosetGraph_eq_hammingDist_of_wordSupportLE`,
     `dist_cosetGraph_eq_hammingDist_of_cosetLT`).
     In Case 2, any common descendant $\mathcal{C}'' \in \Omega$ gives a sharp upper bound
     $d_\Gamma(\mathcal{C}_k, \mathcal{C}_l) \le d(\boldsymbol{x}_k, \boldsymbol{x}'') +
     d(\boldsymbol{x}'', \boldsymbol{x}_l)$ for compatible coset leaders $\boldsymbol{x}'' \preceq
     \boldsymbol{x}_k$ and $\boldsymbol{x}'' \preceq \boldsymbol{x}_l$
     (`dist_cosetGraph_le_add_hammingDist_of_common_descendant`,
     `exists_leaders_dist_cosetGraph_le_add_hammingDist`). Equality can fail for two independent
     reasons, both formalized under standard Lean axioms in [`Examples.lean`](Papers/arxiv_2205_10574/Examples.lean):
     - *Shortest paths through common ancestors*: In the $[6, 1, 6]$ binary repetition code
       (`Papers.arxiv_2205_10574.counterexample_cor2_1_repetition_six`), the weight-$2$ cosets
       $\mathcal{C}_k = 110000 + \mathcal{C}$ and $\mathcal{C}_l = 000110 + \mathcal{C}$ are
       incomparable ($\mathcal{C}_k \not\prec \mathcal{C}_l$ and $\mathcal{C}_l \not\prec
       \mathcal{C}_k$), have unique coset leaders $CL(\mathcal{C}_k) = \{110000\}$ and
       $CL(\mathcal{C}_l) = \{000110\}$, and have $\Omega = \{\mathcal{C}_0\}$ with unique coset
       leader $\boldsymbol{x}'' = 000000$, giving $d(\boldsymbol{x}_k, \boldsymbol{x}'') +
       d(\boldsymbol{x}'', \boldsymbol{x}_l) = 4$, while their shared weight-$3$ parent
       $\mathcal{C}_p = 111000 + \mathcal{C} = 000111 + \mathcal{C}$ yields
       $d_\Gamma(\mathcal{C}_k, \mathcal{C}_l) = 2 \ne 4$.
     - *Choice of coset leaders when $|CL(\mathcal{C}_i)| > 1$*: In the $[5, 2, 3]$ code of
       Example 2.1 (`Papers.arxiv_2205_10574.counterexample_cor2_1_example21`), the weight-$2$
       orphans $\mathcal{C}_6$ and $\mathcal{C}_7$ have $d_\Gamma(\mathcal{C}_6, \mathcal{C}_7) =
       2$ and maximum-weight common descendant $\mathcal{C}_1 = 10000 + \mathcal{C} \in \Omega$,
       yet for the valid coset leaders $\boldsymbol{x}_6 = 10100 \in CL(\mathcal{C}_6)$,
       $\boldsymbol{x}_7 = 01100 \in CL(\mathcal{C}_7)$, and $\boldsymbol{x}_1 = 10000 \in
       CL(\mathcal{C}_1)$, $d(\boldsymbol{x}_6, \boldsymbol{x}_1) + d(\boldsymbol{x}_1,
       \boldsymbol{x}_7) = 1 + 3 = 4 \ne 2$.

2. **Theorem 3.5 (`Graph_Codes_Final.tex:417, 428–431`, `arXiv:2205.10574v1`) — Star Graph Index $S_{2^{n-k}}$ vs. $S_{2^{n-k}-1}$**:
   - **Source statement**: Line 417 defines $S_m = K_{1, m}$ (which has $m + 1$ vertices), and
     Theorem 3.5 states $\Gamma(\mathcal{C}) \simeq S_{2^{n-k}} \iff \rho(\mathcal{C}) = 1$.
   - **Disproof & sharp repair**: Since $|V_\mathcal{C}| = 2^{n-k}$ (`natCard_cosets`),
     $S_{2^{n-k}} = K_{1, 2^{n-k}}$ has $2^{n-k} + 1$ vertices and is never isomorphic to
     $\Gamma(\mathcal{C})$ (`Papers.arxiv_2205_10574.not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow`).
     The sharp characterization holds for $S_{2^{n-k}-1} = K_{1, 2^{n-k}-1}$ for every proper
     binary linear code $\mathcal{C} \subsetneq \mathbb{F}_2^n$
     (`nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`,
     `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one`, and unconditionally
     `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_le_one`), witnessed on the $[3, 1, 3]$
     binary repetition code (`Papers.arxiv_2205_10574.starGraph_repetition_three_witness`, where
     $\rho(\mathcal{C}) = 1$, $\Gamma(\mathcal{C}) \simeq K_{1, 3}$, and
     $\Gamma(\mathcal{C}) \not\simeq K_{1, 4}$) alongside the $[5, 2, 3]$ intended-domain check
     (`Papers.arxiv_2205_10574.example21_main_theorems_witness`).

   **Refuted literal claims & downstream impact:**
   - **Corollary 3.1 Case 2 equality (, `Graph_Codes_Final.tex:336–338`, `arXiv:2205.10574v1`)**:
     Refuted in `Papers.arxiv_2205_10574.counterexample_cor2_1_repetition_six` and
     `Papers.arxiv_2205_10574.counterexample_cor2_1_example21` (sharp upper bound proved in
     `Papers.arxiv_2205_10574.dist_cosetGraph_le_add_hammingDist_of_common_descendant` and
     `Papers.arxiv_2205_10574.exists_leaders_dist_cosetGraph_le_add_hammingDist`).
   - **Theorem 3.5 literal star index $S_{2^{n-k}} = K_{1, 2^{n-k}}$ (`Graph_Codes_Final.tex:428–431`, `arXiv:2205.10574v1`)**:
     Refuted in `Papers.arxiv_2205_10574.not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow` and
     `Papers.arxiv_2205_10574.starGraph_repetition_three_witness` (sharp characterization for
     $S_{2^{n-k}-1} = K_{1, 2^{n-k}-1}$ proved in
     `Papers.arxiv_2205_10574.nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`).
   - **Downstream impact:** None — Corollary 3.2 relies only on Corollary 3.1 Case 1
     (`dist_cosetGraph_zero_left`), and all remaining Section 3 theorems hold unconditionally.

---

## Mathematical Overview and Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2205_10574` and are exported through the
umbrella module [`Papers/arxiv_2205_10574.lean`](Papers/arxiv_2205_10574/).

### 1. [`CosetPoset.lean`](Papers/arxiv_2205_10574/CosetPoset.lean) — Sections 1 and 2

- **Section 1 (Introduction)**:
  - Standard-form generator matrix $G = [I_k \mid A]$ and parity-check matrix
    $H = [A^t \mid I_{n-k}]$ (Equations , , and
    Theorem 1.1):
    `generatedBy_one_fromCols_eq_checkedBy_fromCols_transpose_one`,
    `isParityCheckMatrix_fromCols_transpose_one`,
    `linearIndependent_row_fromCols_transpose_one`,
    `isGeneratorMatrix_euclideanDual_fromCols_transpose_one`, and
    `isParityCheckMatrix_fromCols_transpose_one_submatrix`.
- **Section 2 (Preliminaries)**:
  - **Cosets, error patterns, and syndromes**:
    `quotient_mk_eq_iff_sub_mem`, `errorPattern_quotient_mk_eq`, `natCard_coset_fiber`,
    `natCard_cosets`, `syndrome_eq_iff_quotient_mk_eq`, and the linear isomorphism
    `syndromeLinearEquiv : ((ι → ZMod 2) ⧸ C) ≃ₗ[ZMod 2] (ρ → ZMod 2)`.
  - **Coset leaders $CL(\mathcal{C}_i)$ and coset weights $\mathrm{wt}(\mathcal{C}_i)$**:
    `cosetLeaders`, `cosetLeaders_nonempty`, `hammingNorm_eq_cosetWeight_of_mem_cosetLeaders`,
    `cosetLeaders_zero`, and uniqueness of coset leaders for cosets of weight
    $\le t = \lfloor (d(\mathcal{C}) - 1)/2 \rfloor$
    (`existsUnique_mem_cosetLeaders_of_cosetWeight_le`).
  - **Support partial order on $\mathbb{F}_2^n$**:
    `wordSupportLE`, `wordSupportLT`, reflexivity/antisymmetry/transitivity, the additive weight
    characterizations `wordSupportLE_iff_hammingNorm_eq_add_sub` and
    `wordSupportLE_iff_hammingNorm_eq_add_hammingDist`, and downward coset-leader heredity under
    $\preceq$ (`isCosetLeader_of_wordSupportLE`).
  - **Coset partial order on $\mathfrak{cl}(\mathcal{C}) = \mathbb{F}_2^n / \mathcal{C}$**:
    `cosetLE`, `cosetLT`, upward leader lifting
    `exists_mem_cosetLeaders_wordSupportLE_of_cosetLE`, strict weight monotonicity
    `cosetWeight_lt_of_cosetLT`, and the wrapper type `CosetPoset C` equipped with
    `PartialOrder (CosetPoset C)` and `OrderBot (CosetPoset C)`.
  - **Covering radius $\rho(\mathcal{C})$**:
    `coveringRadius_eq_sInf_iUnion_hammingBall`, `coveringRadius_eq_sSup_hammingDistInf`,
    `coveringRadius_eq_sSup_cosetWeight_binary`, `cosetWeight_le_coveringRadius`, and
    `exists_cosetWeight_eq_coveringRadius`.
  - **The coset Hasse graph $\Gamma(\mathcal{C})$**:
    `cosetGraph`, `cosetGraph_adj_iff_add_one`, the cover-relation equivalence
    `covBy_cosetPoset_iff`, and the graph isomorphism `cosetGraphIsoHasse` between `cosetGraph C`
    and `SimpleGraph.hasse (CosetPoset C)`.
  - **Children, parents, descendants, ancestors, and orphans** (including the Remark in Section 2):
    `IsChild`, `IsParent`, `IsDescendant`, `IsAncestor`, `IsOrphan`,
    `isDescendant_zero_of_ne_zero`, `exists_isChild_of_cosetLT`, `isOrphan_iff_isMax`,
    `isOrphan_of_cosetWeight_eq_coveringRadius`, and
    `exists_isOrphan_cosetWeight_eq_coveringRadius`.

### 2. [`GraphProperties.lean`](Papers/arxiv_2205_10574/GraphProperties.lean) — Section 3

- **Theorem 3.1**: `connected_cosetGraph` proves that $\Gamma(\mathcal{C})$ is a connected simple
  graph via downward child-step induction (`exists_isChild_right_of_cosetLT` and
  `exists_walk_of_cosetLE`).
- **Corollary 3.1**:
  - Lower bound on all walks: `natAbs_cosetWeight_sub_le_dist_cosetGraph`.
  - Case 1 (exact equality for comparable cosets): `dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE`,
    `dist_cosetGraph_eq_hammingDist_of_wordSupportLE`,
    `dist_cosetGraph_eq_hammingDist_of_wordSupportLT`,
    `dist_cosetGraph_eq_hammingDist_of_cosetLT`, and distance to the code coset $\mathcal{C}_0$
    (`dist_cosetGraph_zero_left`, `dist_cosetGraph_zero_right`).
  - Case 2 (existence of maximum-weight common descendant and sharp upper bound):
    `commonDescendants`, `exists_max_cosetWeight_commonDescendants`,
    `dist_cosetGraph_le_add_hammingDist_of_common_descendant`, and
    `exists_leaders_dist_cosetGraph_le_add_hammingDist`.
- **Corollary 3.2**: `coveringRadius_le_diam_cosetGraph` proves that
  $\mathrm{diam}(\Gamma(\mathcal{C})) \ge \rho(\mathcal{C})$.
- **Theorem 3.2**: `cliqueFree_cosetGraph_three` proves that
  $\Gamma(\mathcal{C})$ is triangle-free (`(cosetGraph C).CliqueFree 3`).
- **Theorem 3.3**: `oddWeightCosets`, `evenWeightCosets`, `isBipartiteWith_cosetGraph`,
  `isBipartite_cosetGraph`, and `chromaticNumber_cosetGraph_eq_two` prove that
  $\Gamma(\mathcal{C})$ is bipartite with parts $U$ (odd-weight cosets) and $V$ (even-weight
  cosets) and has chromatic number $\chi(\Gamma(\mathcal{C})) = 2$ for every proper binary linear
  code $\mathcal{C} \subsetneq \mathbb{F}_2^n$.
- **Theorem 3.4**: `cosetGraphIsoOfPermEquiv` and
  `nonempty_cosetGraph_iso_of_isPermutationEquivalent` prove that permutation-equivalent binary
  linear codes have isomorphic coset graphs.
- **Theorem 3.5**: `cosetGraph_eq_starGraph_iff_coveringRadius_le_one`,
  `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_le_one`,
  `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one`,
  `nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`, and
  `not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow` establish the sharp star-graph
  characterization $\Gamma(\mathcal{C}) \simeq S_{2^{n-k}-1} = K_{1, 2^{n-k}-1} \iff
  \rho(\mathcal{C}) = 1$ for proper codes $\mathcal{C} \subsetneq \mathbb{F}_2^n$ and disprove the
  literal off-by-one index $S_{2^{n-k}} = K_{1, 2^{n-k}}$.

### 3. [`Examples.lean`](Papers/arxiv_2205_10574/Examples.lean) — Concrete Examples, Counterexamples, and Witnesses

- **Corollary 3.1 Case 2 counterexamples**:
  - `counterexample_cor2_1_repetition_six`: in the $[6, 1, 6]$ binary repetition code, the
    weight-$2$ cosets $110000 + \mathcal{C}$ and $000110 + \mathcal{C}$ have unique coset leaders
    and unique common strict descendant $\mathcal{C}_0$, with graph distance $2$ (via their common
    weight-$3$ parent $111000 + \mathcal{C} = 000111 + \mathcal{C}$) compared to $2 + 2 = 4$ from
    the Case 2 formula.
  - `counterexample_cor2_1_example21`: in the $[5, 2, 3]$ code of Example 2.1, the cosets
    $\mathcal{C}_6$ and $\mathcal{C}_7$ have graph distance $2$, while choosing the valid coset
    leaders $10100 \in CL(\mathcal{C}_6)$ and $01100 \in CL(\mathcal{C}_7)$ around their
    maximum-weight common descendant $\mathcal{C}_1 = 10000 + \mathcal{C}$ yields Hamming distance
    sum $1 + 3 = 4$.
- **Example 2.1 (, Figure 1 `Ejemplo_grafo1.pdf`)**: `example21Code`
  ($[5, 2, 3]$ code), its dimension (`finrank_example21Code`), minimum distance
  (`hammingMinDist_example21Code`), number of cosets (`natCard_cosets_example21Code`), double coset
  leaders of $\mathcal{C}_6$ and $\mathcal{C}_7$ (`example21_double_cosetLeaders`), complete
  classification of its three orphans $\mathcal{C}_5$ (weight $1$), $\mathcal{C}_6$ (weight $2$),
  and $\mathcal{C}_7$ (weight $2$) (`isOrphan_example21Coset5`, `isOrphan_example21Coset6`,
  `isOrphan_example21Coset7`, `isOrphan_example21Code_iff`), and the joint intended-domain check
  `example21_main_theorems_witness`.
- **Example 2.2 (Figure 2 `Ejemplo_grafo4.pdf`)**: `example22Code` ($[6, 2, 4]$ code), its
  dimension (`finrank_example22Code`), minimum distance (`hammingMinDist_example22Code`), number of
  cosets (`natCard_cosets_example22Code`), and complete classification of its three orphans
  $\mathcal{C}_7 = 110000 + \mathcal{C}$ (weight $2$), $\mathcal{C}_{14} = 101010 + \mathcal{C}$
  (weight $3$), and $\mathcal{C}_{15} = 101001 + \mathcal{C}$ (weight $3$)
  (`isOrphan_example22Coset7`, `isOrphan_example22Coset14`, `isOrphan_example22Coset15`,
  `isOrphan_example22Code_iff`).
- **Example 3.1 (Figure 3 `Ejemplo_grafo3.pdf`)**: `example31CodeC` ($[6, 3, 3]$ code) and
  `example31CodeD` ($[8, 5, 2]$ code), proving in `nonempty_cosetGraph_iso_example31` that their
  coset graphs are both isomorphic to the $8$-vertex bipartite spindle graph $K_{2, 6}$ of Figure 3
  (`cosetGraph example31CodeC ≃g cosetGraph example31CodeD`) while the codes themselves are not
  permutation equivalent (`not_isPermutationEquivalent_example31`).
- **Theorem 3.5 witness (Figure 4 `Estrella_infinita.pdf`)**:
  `starGraph_repetition_three_witness` instantiates Theorem 3.5 and the off-by-one star index on
  the $[3, 1, 3]$ binary repetition code ($\rho(\mathcal{C}) = 1$,
  $\Gamma(\mathcal{C}) \simeq K_{1, 3}$, $\Gamma(\mathcal{C}) \not\simeq K_{1, 4}$).

---

## Source & Attribution

- **Title**: *A graphical representation of binary linear codes*
- **Author(s)**: Lisbeth Danyeli Delgado Ordoñez, John H. Castillo, Alexander Holguín-Villa
- **Copyright**: Copyright © 2022 Lisbeth Danyeli Delgado Ordoñez, John H. Castillo, Alexander
  Holguín-Villa (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2205.10574](https://arxiv.org/abs/2205.10574)
  (`arXiv:2205.10574v1`, submitted 21 May 2022; arXiv cs.IT)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2205_10574.lean` and
  `Papers/arxiv_2205_10574/*.lean`, together with this `README.md`, constitute an AI-generated
  mathematical formalization adapted from `arXiv:2205.10574v1` by translating its informal
  definitions, theorems, proofs, and examples into machine-checked Lean 4 code.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright
  holders is implied.
