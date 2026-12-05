# The First Cotangent Cohomology Module for Matroids (`arXiv:2204.05777`)

Complete, `sorry`-free Lean 4 formalization proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the preprint *The first Cotangent Cohomology Module for Matroids* by William Bitsch and Alexandru Constantinescu.

## Formalization Notes

The following minor boundary hypotheses and formulation adjustments were needed when formalizing the
compiled source preprint (`BC_T1forMatroids.tex`, `arXiv:2204.05777v1`). Each item below cites the
exact compiled result and source location, explains the boundary case or adjustment in understated
terms, records any compiling Lean counterexample in
[`SourceErrataCounterexamples.lean`](Papers/arxiv_2204_05777/SourceErrataCounterexamples.lean), and identifies the
formalized theorem in this repository.

---

### 1. Remark 2.4 (`BC_T1forMatroids.tex`, lines 317–327)

- **Source statement**: When $\mathbf{b} \in \Delta$, Remark 2.4 states
  $N_{\mathbf{b}}(\Delta) = \Delta \setminus \operatorname{star}_\Delta \mathbf{b}$.
- **Note**: By Definition 2.3 (`BC_T1forMatroids.tex`, line 313),
  $N_{\mathbf{b}}(\Delta) = \{F \in \Delta \mid F \cap \mathbf{b} = \emptyset \text{ and } F \cup \mathbf{b} \notin \Delta\}$.
  Because $\operatorname{star}_\Delta \mathbf{b} = \{G \in \Delta \mid \mathbf{b} \cup G \in \Delta\}$,
  the set difference $\Delta \setminus \operatorname{star}_\Delta \mathbf{b}$ consists of all faces
  $F \in \Delta$ with $F \cup \mathbf{b} \notin \Delta$ and omits the disjointness requirement
  $F \cap \mathbf{b} = \emptyset$.
- **Counterexample (`Papers.arxiv_2204_05777.erratum_remark_2_4_counterexample`)**:
  Let $\Delta = \langle \{0, 1\}, \{1, 2\} \rangle$ on $\{0, 1, 2\}$ and $\mathbf{b} = \{0, 1\} \in \Delta$.
  The face $F = \{1, 2\} \in \Delta$ satisfies $F \cup \mathbf{b} = \{0, 1, 2\} \notin \Delta$, so
  $F \in \Delta \setminus \operatorname{star}_\Delta \mathbf{b}$; however,
  $F \cap \mathbf{b} = \{1\} \neq \emptyset$, so $F \notin N_{\mathbf{b}}(\Delta)$.
- **Formalized statement**:
  `Papers.arxiv_2204_05777.nDel_eq_sdiff_star_of_mem` in
  [`CotangentCohomology.lean`](Papers/arxiv_2204_05777/CotangentCohomology.lean) proves
  $N_{\mathbf{b}}(\Delta) = (\Delta \setminus \mathbf{b}) \setminus \operatorname{star}_\Delta \mathbf{b}$.

---

### 2. Proposition 3.2 (iii), Lemma 3.5, and Proposition 4.9 (`BC_T1forMatroids.tex`, lines 396, 435, and 736)

- **Source statements**:
  - Proposition 3.2 (iii) asserts $\min_\subseteq N_{\mathbf{b}}(\Delta) = \{C \setminus \mathbf{b} \mid C \in \mathcal{C}_\Delta,\ \mathbf{b} \subseteq C\}$ whenever $\widetilde{N}_{\mathbf{b}}(\Delta) = \emptyset$, without requiring $\mathbf{b} \neq \emptyset$.
  - Lemma 3.5 asserts that $\varphi : \mathcal{C}_\Delta(\mathbf{b}) \to \min_\subseteq N_{\mathbf{b}}(\Delta)$, $C \mapsto C \setminus \mathbf{b}$, is a bijection whenever every minimal nonface $C$ satisfies $\mathbf{b} \cap C = \emptyset$ or $\mathbf{b} \subseteq C$, without requiring $\mathbf{b} \neq \emptyset$.
  - Proposition 4.9 asserts that $C \mapsto C \setminus \mathbf{b}$ is a bijection $\mathcal{C}_\Lambda(\mathbf{b}) \to \mathcal{C}_{\operatorname{link}_\Lambda \mathbf{b}} \setminus \mathcal{C}_{\Lambda \setminus \mathbf{b}}$ for any $\mathbf{b} \in \Lambda$ contained in or disjoint from every circuit of $\Lambda$, without requiring $\mathbf{b} \neq \emptyset$.
- **Note**: When $\mathbf{b} = \emptyset$, Definition 2.3 gives $N_\emptyset(\Delta) = \{F \in \Delta \mid F \cup \emptyset \notin \Delta\} = \emptyset$ and $\widetilde{N}_\emptyset(\Delta) = \emptyset$, so $\min_\subseteq N_\emptyset(\Delta) = \emptyset$. Meanwhile $\mathcal{C}_\Delta(\emptyset) = \mathcal{C}_\Delta$, which is nonempty whenever $\Delta \neq 2^{[n]}$, and $\mathcal{C}_{\operatorname{link}_\Lambda \emptyset} \setminus \mathcal{C}_{\Lambda \setminus \emptyset} = \mathcal{C}_\Lambda \setminus \mathcal{C}_\Lambda = \emptyset$.
- **Counterexample (`Papers.arxiv_2204_05777.erratum_empty_b_counterexample`)**:
  For the rank-0 uniform matroid $\mathcal{M} = U_1^0 = \{\emptyset\}$ on $\{0\}$ and $\mathbf{b} = \emptyset \in \mathcal{M}$,
  $N_\emptyset(\mathcal{M}) = \emptyset$ whereas $\mathcal{C}_{\mathcal{M}}(\emptyset) = \{\{0\}\}$ has cardinality $1$.
- **Amended statements**:
  `Papers.arxiv_2204_05777.minimal_elements_nDel_eq_of_nDelRed_eq_empty` and
  `Papers.arxiv_2204_05777.minNonfacesContainingEquivMinimalNDel` in
  [`SimplicialBounds.lean`](Papers/arxiv_2204_05777/SimplicialBounds.lean), together with
  `Papers.arxiv_2204_05777.IsMatroidComplex.minNonfacesContainingLinkEquiv` in
  [`MatroidCotangentFormula.lean`](Papers/arxiv_2204_05777/MatroidCotangentFormula.lean), include the hypothesis
  `B.Nonempty` ($\mathbf{b} \neq \emptyset$).

---

### 3. Proposition 4.5, Theorem 4.7, and Corollary 4.8 (`BC_T1forMatroids.tex`, lines 640, 678, and 725)

- **Source statements**:
  - Proposition 4.5 states five equivalences characterizing when a simplicial complex $\Delta$ on $[n]$ is a matroid, omitting $\Delta \neq \emptyset$.
  - Theorem 4.7 states that a simplicial complex $\Delta$ on $[n]$ is a matroid if and only if $\dim_{\mathbb{K}} T^1_{\mathbf{a}-\mathbf{b}}(\Delta)$ satisfies the circuit-counting formula for all $\mathbf{a} - \mathbf{b} \in \mathbb{Z}^n$, omitting $\Delta \neq \emptyset$.
  - Corollary 4.8 states that a simplicial complex $\Delta$ on $[n]$ is a matroid if and only if $\dim_{\mathbb{K}} T^1_{-e_i}(\Delta) = \max\{\#\mathcal{C}_\Delta(i) - 1, 0\}$ for all $i \in [n]$, omitting $\Delta \neq \emptyset$.
- **Note**: Section 2.1 (`BC_T1forMatroids.tex`, line 226) defines a matroid to be a *nonempty* simplicial complex ($\emptyset \in \Delta$), and the proof of Theorem 4.7 (line 714) explicitly assumes "that $\Delta$ is a nonempty simplicial complex that is not a matroid". For the empty complex $\Delta = \emptyset$, $\Delta$ is not a matroid ($\emptyset \notin \Delta$), yet $T^1(\emptyset) = 0$, $N_{\mathbf{b}}(\emptyset) = \emptyset$ for all $\mathbf{b}$, and $\mathcal{C}_\emptyset = \{\emptyset\}$ so $\mathcal{C}_\emptyset(i) = \emptyset$, whence the graph conditions and dimension formulas hold vacuously.
- **Counterexample (`Papers.arxiv_2204_05777.erratum_empty_complex_counterexample`)**:
  For $\Delta = \emptyset$ (`⊥ : LowerSet (Finset (Fin 1))`) on $\{0\}$, $\Delta$ is not a matroid, yet
  $\dim_{\mathbb{K}} T^1_{-e_0}(\emptyset) = 0 = \max\{\#\mathcal{C}_\emptyset(0) - 1, 0\}$.
- **Amended statements**:
  `Papers.arxiv_2204_05777.isMatroidComplex_tfae_connectedComponent`,
  `Papers.arxiv_2204_05777.isMatroidComplex_iff_forall_finrank_gradedFirstCotangent`, and
  `Papers.arxiv_2204_05777.isMatroidComplex_iff_forall_finrank_neg_single` in
  [`MatroidCotangentFormula.lean`](Papers/arxiv_2204_05777/MatroidCotangentFormula.lean) include the standing nonemptiness
  hypothesis `(∅ : Finset ι) ∈ Δ`.

---

### 4. Proposition 5.3 (i) (`BC_T1forMatroids.tex`, lines 844–856)

- **Source statement**: For any simplicial complex $\Delta$ on $[n]$,
  $\operatorname{rk}(\Delta) \ge 1 + \max\{\#A \mid T^1(\operatorname{link}_\Delta A) \neq 0\}$.
- **Note**: When every link $\operatorname{link}_\Delta A$ is algebraically rigid (for example, when $\Delta$ is a rank-0 discrete matroid), the set $\{\#A \mid T^1(\operatorname{link}_\Delta A) \neq 0\}$ is empty. Under the standard convention $\max \emptyset = 0$ on $\mathbb{N}$ (`Nat.sSup ∅ = 0`), the right-hand side evaluates to $1 + 0 = 1$, exceeding $\operatorname{rk}(\Delta) = 0$.
- **Counterexample (`Papers.arxiv_2204_05777.erratum_prop_5_3_i_counterexample`)**:
  For the rank-0 discrete matroid $\mathcal{M} = U_1^0 = \{\emptyset\}$ on $\{0\}$, every link is
  either $U_1^0$ or $\emptyset$, both algebraically rigid, so
  $\{\#A \mid T^1(\operatorname{link}_{\mathcal{M}} A) \neq 0\} = \emptyset$ and
  $\operatorname{rk}(\mathcal{M}) = 0 < 1 = 1 + \sup \emptyset$.
- **Amended statements**:
  `Papers.arxiv_2204_05777.card_lt_complexRank_of_not_isAlgebraicallyRigid` proves unconditionally
  that $T^1(\operatorname{link}_\Delta A) \neq 0 \implies \#A < \operatorname{rk}(\Delta)$, and
  `Papers.arxiv_2204_05777.one_add_sSup_le_complexRank` in
  [`DiscreteMatroidsAndRank.lean`](Papers/arxiv_2204_05777/DiscreteMatroidsAndRank.lean) proves
  $1 + \sup\{\#A \mid T^1(\operatorname{link}_\Delta A) \neq 0\} \le \operatorname{rk}(\Delta)$
  whenever the set is nonempty.

---

### 5. Lemma 5.4 (`BC_T1forMatroids.tex`, lines 890–905)

- **Source statement**: "If $\mathcal{M}$ is a matroid of rank one, then we can reconstruct the independent sets of $\mathcal{M}$ from the degreewise dimensions of the first cotangent cohomology module $T^1(\mathcal{M})$."
- **Note**: Writing $\mathcal{M} = U_m^1 * U_\ell^0$ as in the proof (`BC_T1forMatroids.tex`, line 896), when $m = 1$ the matroid $\mathcal{M}$ consists of one coloop and $\ell$ loops and is therefore discrete ($T^1(\mathcal{M}) = 0$ by Corollary 5.2). Distinct rank-1 discrete matroids on the same ground set have identically zero graded cotangent cohomology and cannot be distinguished from $T^1(\mathcal{M})$ alone (as noted in Theorem 5.5, line 913, which restricts reconstruction to $T^1(\mathcal{M}) \neq 0$).
- **Counterexample (`Papers.arxiv_2204_05777.erratum_lemma_5_4_counterexample`)**:
  On $\{0, 1\}$, the two rank-1 discrete matroids $\mathcal{M}_1 = \{\emptyset, \{0\}\}$ and
  $\mathcal{M}_2 = \{\emptyset, \{1\}\}$ both satisfy
  $\dim_{\mathbb{K}} T^1_{\mathbf{c}}(\mathcal{M}_1) = 0 = \dim_{\mathbb{K}} T^1_{\mathbf{c}}(\mathcal{M}_2)$
  for every $\mathbf{c} \in \mathbb{Z}^2$, yet $\mathcal{M}_1 \neq \mathcal{M}_2$.
- **Formalized statement**:
  `Papers.arxiv_2204_05777.IsMatroidComplex.eq_of_complexRank_eq_one_of_finrank_gradedFirstCotangent_eq`
  in [`MatroidReconstruction.lean`](Papers/arxiv_2204_05777/MatroidReconstruction.lean) includes the non-rigidity hypothesis
  `¬ IsAlgebraicallyRigid K M₁` ($T^1(\mathcal{M}_1) \neq 0$, corresponding to $m \ge 2$).

---

### 6. Proposition 3.8 (`BC_T1forMatroids.tex`, lines 503–520)

- **Source statement**: For a nonface $\mathbf{b} \in 2^{[n]} \setminus \Delta$, Proposition 3.8 states that $\dim_{\mathbb{K}} T^1_{-\mathbf{b}}(\Delta) = 1$ if $\Delta \cong (\Delta \setminus \mathbf{b}) * \partial \mathbf{b}$ and $\#\mathbf{b} > 1$, and $0$ otherwise.
- **Note**: For the empty complex $\Delta = \emptyset$ (`⊥`), the join identity $\emptyset = (\emptyset \setminus \mathbf{b}) * \partial \mathbf{b}$ holds trivially for every $\mathbf{b}$, whereas $\dim_{\mathbb{K}} T^1_{-\mathbf{b}}(\emptyset) = 0$. In the proof of Proposition 3.8, the condition $\Delta \cong (\Delta \setminus \mathbf{b}) * \partial \mathbf{b}$ is deduced from the circuit characterization that $\mathbf{b}$ is a minimal nonface of $\Delta$ disjoint from all other minimal nonfaces of $\Delta$; the two conditions are equivalent whenever $\Delta \neq \emptyset$.
- **Formalized statement**:
  `Papers.arxiv_2204_05777.finrank_firstCotangentNeg_of_notMem` in
  [`SimplicialBounds.lean`](Papers/arxiv_2204_05777/SimplicialBounds.lean) uses the circuit characterization
  `1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧ ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C`,
  which agrees with $\Delta = (\Delta \setminus \mathbf{b}) * \partial \mathbf{b}$ and $\#\mathbf{b} > 1$ for all nonempty complexes $\Delta \neq \emptyset$ and holds without exception for $\Delta = \emptyset$ as well.

---

### 7. Theorem 4.7, displayed dimension formula (`BC_T1forMatroids.tex`, lines 678–695)

- **Source statement**: In the displayed formula of Theorem 4.7 (Eq. (4.2) in the compiled paper, appearing as the first displayed theorem formula in Section 4), the first branch states that $\dim_{\mathbb{K}} T^1_{\mathbf{a}-\mathbf{b}}(\Delta) = 0$ if $A \notin \Delta$ or $\mathbf{b} = \emptyset$ or $\widetilde{N}_{\mathbf{b}}(\Delta) \neq \emptyset$.
- **Note**: By the link reduction Eq. (2.1), $T^1_{\mathbf{a}-\mathbf{b}}(\Delta) \cong T^1_{-\mathbf{b}}(\operatorname{link}_\Delta A)$, and the proof of Theorem 4.7 immediately reduces to $\operatorname{link}_\Delta A$ (applying the vanishing test $\widetilde{N}_{\mathbf{b}}(\operatorname{link}_\Delta A) \neq \emptyset$ rather than $\widetilde{N}_{\mathbf{b}}(\Delta) \neq \emptyset$). Writing $\widetilde{N}_{\mathbf{b}}(\Delta)$ in the first branch is a minor typographical slip for $\widetilde{N}_{\mathbf{b}}(\operatorname{link}_\Delta A)$.
- **Formalized statement**:
  `Papers.arxiv_2204_05777.isMatroidComplex_iff_forall_finrank_gradedFirstCotangent` in
  [`MatroidCotangentFormula.lean`](Papers/arxiv_2204_05777/MatroidCotangentFormula.lean) uses the repaired condition
  $\widetilde{N}_{\mathbf{b}}(\operatorname{link}_\Delta A) \neq \emptyset$ (`(nDelRed B (complexLink Δ A)).Nonempty`) in the first branch, matching the proof of Theorem 4.7.

## Source & Attribution

- **Title**: *The first Cotangent Cohomology Module for Matroids*
- **Author(s)**: William Bitsch, Alexandru Constantinescu
- **Copyright**: Copyright © 2022 William Bitsch, Alexandru Constantinescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05777 (`arXiv:2204.05777v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in `BC_T1forMatroids.tex` (`arXiv:2204.05777v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Topological realizations and degree-0 relative/reduced singular cohomology** ([`OpenSimplices.lean`](Papers/arxiv_2204_05777/OpenSimplices.lean)):
   - Relatively open simplices $\langle F \rangle$, topological realizations $\langle \Gamma \rangle$ (with cone construction when $\emptyset \in \Gamma$), and incidence/subset graphs $G^\subset(\Gamma)$.
   - Locally constant $K$-valued functions on $\Gamma$ (vanishing on $\Gamma'$ or modulo constants) and canonical $K$-linear isomorphisms with degree-0 relative singular cohomology $H^0(\langle \Gamma \rangle, \langle \Gamma' \rangle; K)$ and reduced singular cohomology $\widetilde{H}^0(\langle \Gamma \rangle; K)$ (Theorem 2.5).
2. **Simplicial complexes and matroid complexes** ([`SimplicialMatroids.lean`](Papers/arxiv_2204_05777/SimplicialMatroids.lean)):
   - Abstract simplicial complexes on finite ground sets represented as `LowerSet (Finset ι)`, facets, minimal nonfaces, rank function, loops, coloops, restriction, deletion, join, link, star, uniform complexes $U_\iota^k$, and simplex boundaries $\partial F$.
   - Matroid complexes (`IsMatroidComplex`), equivalence with `Mathlib.Combinatorics.Matroid.Basic` (`matroidComplexEquivMatroid`), strong circuit elimination `(C3')` (`isMatroidComplex_iff_strong_circuit_elim`), and characterization of discrete matroids as joins $U_\ell^0 * U_c^c$ (`IsMatroidComplex.forall_isComplexLoop_or_isComplexColoop_iff_sumJoin`).
3. **Multigraded first cotangent cohomology $T^1(\Delta)$** ([`CotangentCohomology.lean`](Papers/arxiv_2204_05777/CotangentCohomology.lean), [`CotangentCohomologyIso.lean`](Papers/arxiv_2204_05777/CotangentCohomologyIso.lean), [`CotangentCohomologyCorollaries.lean`](Papers/arxiv_2204_05777/CotangentCohomologyCorollaries.lean)):
   - Stanley–Reisner ideal $I_\Delta$ and ring $K[\Delta]$, derivations $\operatorname{Der}_K(S, S)$, first cotangent cohomology $T^1(\Delta) = \operatorname{coker}(\operatorname{Der}_K(S, S) \to \operatorname{Hom}_S(I_\Delta, K[\Delta]))$, and multigraded components $T^1_{\mathbf{a}-\mathbf{b}}(\Delta)$.
   - Subcollections $N_{\mathbf{b}}(\Delta)$ and $\widetilde{N}_{\mathbf{b}}(\Delta)$, Remark 2.4 (`nDel_eq_sdiff_star_of_mem`, `nDel_eq_sdiff_of_notMem`), vanishing outside $0 \neq \mathbf{b} \in \{0,1\}^n$, $\operatorname{supp}(\mathbf{a}) \in \Delta$, $\operatorname{supp}(\mathbf{b}) \subseteq [\operatorname{link}_\Delta \operatorname{supp}(\mathbf{a})]$ (Lemma 2.1), link reduction Eq. (2.1), the Altmann–Christophersen cohomology isomorphism (Theorem 2.5), and the graph-component dimension formula Eq. (3.1) (`finrank_gradedFirstCotangent_eq_card_components`).
4. **Upper bounds on $\dim_K T^1_{-\mathbf{b}}(\Delta)$ for general simplicial complexes** ([`SimplicialBounds.lean`](Papers/arxiv_2204_05777/SimplicialBounds.lean)):
   - Minimal elements of $N_{\mathbf{b}}(\Delta)$ and $\widetilde{N}_{\mathbf{b}}(\Delta)$ (Lemma 3.1), characterization of $\widetilde{N}_{\mathbf{b}}(\Delta) = \emptyset$ (Proposition 3.2), non-equivalence counterexample (Remark 3.3), minimal nonfaces containing $\mathbf{b}$ (Lemma 3.5), dimension upper bounds for $\mathbf{b} \in \Delta$ (Proposition 3.6 and Corollary 3.7), and full computation for nonfaces $\mathbf{b} \notin \Delta$ (Proposition 3.8).
5. **Circuit-counting formula and characterization of matroids** ([`MatroidCotangentFormula.lean`](Papers/arxiv_2204_05777/MatroidCotangentFormula.lean)):
   - Basis invariance under deletion and equality of maximal elements in $N_{\mathbf{b}}(\mathcal{M})$ and $\widetilde{N}_{\mathbf{b}}(\mathcal{M})$ (Lemma 4.1 and Corollary 4.2).
   - Equivalence of the matroid property with uniqueness of minimal elements in $N_v(\Delta)$ (Lemma 4.3) and connected components of $G^{\cup}_{\emptyset, \mathbf{b}}(\Delta)$ (Proposition 4.5).
   - Exact dimension formula for $\dim_K T^1_{\mathbf{a}-\mathbf{b}}(\mathcal{M})$ characterizing matroids (Theorem 4.7), degree-$-e_i$ characterization (Corollary 4.8), link-circuit bijection (Proposition 4.9), non-matroid counterexample (Remark 4.10), and explicit dimensions for uniform matroids $U_n^k$ (Example 4.11).
6. **Algebraic rigidity and reconstruction of matroids from $T^1$** ([`GradedRigidity.lean`](Papers/arxiv_2204_05777/GradedRigidity.lean), [`RigidityAndJoin.lean`](Papers/arxiv_2204_05777/RigidityAndJoin.lean), [`DiscreteMatroidsAndRank.lean`](Papers/arxiv_2204_05777/DiscreteMatroidsAndRank.lean), [`MatroidReconstruction.lean`](Papers/arxiv_2204_05777/MatroidReconstruction.lean)):
   - Graded characterization of algebraic rigidity (`isAlgebraicallyRigid_iff_forall_graded`) and simplicial join decomposition of $T^1(\Delta_1 * \Delta_2)$ (`isAlgebraicallyRigid_complexSumJoin_iff`).
   - Characterization of loops and coloops via $T^1$ (Lemma 5.1) and equivalence of algebraic rigidity, $\emptyset$-rigidity, and discreteness $U_\ell^0 * U_c^c$ for matroids (Corollary 5.2).
   - Rank bounds and equality $\operatorname{rk}(\mathcal{M}) = 1 + \max\{\#A \mid T^1(\operatorname{link}_{\mathcal{M}} A) \neq 0\}$ for non-discrete matroids (Proposition 5.3), rank-1 matroid reconstruction (Lemma 5.4), link multidegree identity Eq. (5.2), and full reconstruction of any non-discrete matroid from the graded dimensions of $T^1(\mathcal{M})$ (Theorem 5.5).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2204_05777.lean`](Papers/arxiv_2204_05777/) | All | Public root export module |
| [`OpenSimplices.lean`](Papers/arxiv_2204_05777/OpenSimplices.lean) | §2.2 (Theorem 2.5) | `openSimplex`, `subsetGraph`, `openSimplexRealization`, `finrank_singularCohomology_zero_openSimplexPair`, `finrank_reducedSingularCohomology_zero_openSimplex` |
| [`SimplicialMatroids.lean`](Papers/arxiv_2204_05777/SimplicialMatroids.lean) | §2.1 | `IsMatroidComplex`, `matroidComplexEquivMatroid`, `isMatroidComplex_iff_strong_circuit_elim`, `IsMatroidComplex.forall_isComplexLoop_or_isComplexColoop_iff_sumJoin` |
| [`CotangentCohomology.lean`](Papers/arxiv_2204_05777/CotangentCohomology.lean) | §2.2, §3 Eq. (3.1) | `FirstCotangent`, `IsAlgebraicallyRigid`, `IsEmptyRigid`, `gradedFirstCotangent`, `nDel`, `nDelRed`, `nDel_eq_sdiff_star_of_mem` |
| [`CotangentCohomologyIso.lean`](Papers/arxiv_2204_05777/CotangentCohomologyIso.lean) | §2.2 (Theorem 2.5) | `gradedFirstCotangentEquivCohomology`, `gradedFirstCotangentEquivCocycle` |
| [`CotangentCohomologyCorollaries.lean`](Papers/arxiv_2204_05777/CotangentCohomologyCorollaries.lean) | §2.2, §3 Eq. (3.1) | `subsingleton_gradedFirstCotangent_of_not_support_cond`, `finrank_gradedFirstCotangent_eq_card_components` |
| [`SimplicialBounds.lean`](Papers/arxiv_2204_05777/SimplicialBounds.lean) | §3 (Lem. 3.1 – Prop. 3.8) | `lemma_minimal_elements_nDel`, `nDelRed_eq_empty_iff`, `remark_3_3_counterexample`, `finrank_firstCotangentNeg_le_min_card`, `finrank_firstCotangentNeg_of_notMem` |
| [`MatroidCotangentFormula.lean`](Papers/arxiv_2204_05777/MatroidCotangentFormula.lean) | §4 (Lem. 4.1 – Ex. 4.11) | `isMatroidComplex_iff_unique_minimal_nDel`, `isMatroidComplex_tfae_connectedComponent`, `isMatroidComplex_iff_forall_finrank_gradedFirstCotangent`, `isMatroidComplex_iff_forall_finrank_neg_single`, `finrank_gradedFirstCotangent_uniformComplex` |
| [`GradedRigidity.lean`](Papers/arxiv_2204_05777/GradedRigidity.lean) | §5 (Graded Rigidity) | `isAlgebraicallyRigid_iff_forall_graded`, `isAlgebraicallyRigid_bot`, `isAlgebraicallyRigid_top`, `isAlgebraicallyRigid_uniformComplex_zero`, `isAlgebraicallyRigid_uniformComplex_top` |
| [`RigidityAndJoin.lean`](Papers/arxiv_2204_05777/RigidityAndJoin.lean) | §5 (Join Decomposition) | `complexLink_complexSumJoin`, `finrank_gradedFirstCotangent_complexSumJoin_inl`, `isAlgebraicallyRigid_complexSumJoin_iff` |
| [`DiscreteMatroidsAndRank.lean`](Papers/arxiv_2204_05777/DiscreteMatroidsAndRank.lean) | §5 (Lem. 5.1 – Prop. 5.3) | `IsMatroidComplex.isComplexLoop_or_isComplexColoop_tfae`, `IsMatroidComplex.isAlgebraicallyRigid_tfae`, `finrank_gradedFirstCotangent_complexLink`, `IsMatroidComplex.complexRank_eq_one_add_sSup` |
| [`MatroidReconstruction.lean`](Papers/arxiv_2204_05777/MatroidReconstruction.lean) | §5 (Lem. 5.4 – Thm. 5.5) | `IsMatroidComplex.eq_of_complexRank_eq_one_of_finrank_gradedFirstCotangent_eq`, `IsMatroidComplex.eq_of_not_isAlgebraicallyRigid_of_finrank_gradedFirstCotangent_eq` |
| [`SourceErrataCounterexamples.lean`](Papers/arxiv_2204_05777/SourceErrataCounterexamples.lean) | Formalization Notes | `erratum_remark_2_4_counterexample`, `erratum_empty_b_counterexample`, `erratum_empty_complex_counterexample`, `erratum_prop_5_3_i_counterexample`, `erratum_lemma_5_4_counterexample` |
