# Assigned Rational Functions of a Rooted Tree (`arXiv:2203.00090v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Damnjanović, *"Assigned rational functions of a rooted tree"*
(`arXiv:2203.00090v2` / `arXiv:2203.00090`, *Appl. Math. Comput. Sci.* **7** (2023), 1–16).

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2203.00090v2` /
`arXiv:2203.00090`, Ivan Damnjanović, *"Assigned rational functions of a rooted tree"*,
*Appl. Math. Comput. Sci.* **7** (2023), 1–16).

All main theorems and corollaries of the paper hold as stated on their intended graph-theoretic
domains. Two minor local discrepancies in compiled Section 3 statements/proof displays are noted
below together with their Lean 4 counterexamples and repairs:

1. **Sign of $a \in \mathbb{R}$ in Lemma 4 (`main.tex` lines 714 and 777–789)**:
   - *Source text*: Subsection 3.2 introduces the Dickson polynomials of the second kind
     $E_j(x, a)$ for an arbitrary fixed constant $a \in \mathbb{R}$ (`main.tex` line 714) and
     defines $\Psi(E_j(x, a))$ as the sum of absolute values of all of the roots of $E_j(x, a)$
     (`main.tex` line 775). Lemma 4 (`main.tex` lines 777–785) states
     $\Psi(E_j(x, a)) = 2\sqrt{a}(\cot(\frac{\pi}{2j+2}) - 1)$ for odd $j$ and
     $\Psi(E_j(x, a)) = 2\sqrt{a}(\csc(\frac{\pi}{2j+2}) - 1)$ for even $j$, factoring $2\sqrt{a}$
     out of the absolute value in
     $\sum_{h=1}^j |2\sqrt{a}\cos(\frac{h}{j+1}\pi)| = 2\sqrt{a}\sum_{h=1}^j |\cos(\frac{h}{j+1}\pi)|$
     (`main.tex` line 789).
   - *Note & counterexample*: Factoring $\sqrt{a}$ outside $|\cdot|$ requires $a \ge 0$ (which is
     always satisfied in the paper's Bethe tree application $a = d - 1 \ge 1$). When $a < 0$, the
     roots of $E_j(x, a)$ in $\mathbb{C}$ are purely imaginary of modulus
     $2\sqrt{|a|}\lvert\cos(\frac{h}{j+1}\pi)\rvert$. For example, at $a = -1 \in \mathbb{R}$ and
     $j = 2$, $E_2(x, -1) = x^2 + 1$ has complex roots $\pm i$ with modulus sum
     $\Psi(E_2(x, -1)) = |i| + |-i| = 2$, whereas for every $w \in \mathbb{C}$ with $w^2 = -1$,
     $2w(\csc(\frac{\pi}{6}) - 1) = 2w \in \{2i, -2i\} \ne 2$. This is witnessed in
     `Papers/arxiv_2203_00090/BetheTrees.lean` by
     `Papers.arxiv_2203_00090.dicksonAbsRootSum_neg_one_two` and
     `Papers.arxiv_2203_00090.not_exists_sq_eq_neg_one_dicksonAbsRootSum_formula`.
   - *Formalization*: `Papers.arxiv_2203_00090.dicksonAbsRootSum` defines $\Psi(E_j(x, a))$ as the
     sum of complex norms of the roots of `Polynomial.dickson 2 (a : ℂ) j` (which agrees with the
     sum of real absolute values of real roots when $a \ge 0$,
     `dicksonAbsRootSum_eq_sum_real_roots`). Both the universal identity over all $a \in \mathbb{R}$
     with $2\sqrt{|a|}$ (`dicksonAbsRootSum_of_odd_abs`, `dicksonAbsRootSum_of_even_abs`) and the
     $a \ge 0$ specialization with $2\sqrt{a}$ (`dicksonAbsRootSum_of_odd`,
     `dicksonAbsRootSum_of_even`) are proved.

2. **Denominator typographical slip in the final proof display of Theorem 5 (`main.tex` line 933)**:
   - *Source text*: Theorem 5 (`main.tex` line 917) states the multiplicity exponent
     $\frac{(j-1)(k-1)!}{j!}$ for $2 \le j \le k - 1$ in its displayed characteristic polynomial
     formula, and the second line of the proof calculation (`main.tex` line 932) correctly writes
     $j\frac{(k-1)!}{j!} - \frac{(k-1)!}{j!}$, but the final line (`main.tex` line 933) prints
     $\frac{(j-1)(k-1)!}{(k-j)!}$ with denominator $(k - j)!$ in place of $j!$.
   - *Note & counterexample*: At $k = 4$ and $j = 3$ ($1 \le j \le k - 1$), the true multiplicity
     exponent $n(\mathcal{A}_4, 2) - n(\mathcal{A}_4, 1) = \frac{(3-1)\cdot 3!}{3!} = 2$ differs
     from $\frac{(3-1)\cdot 3!}{(4-3)!} = 12$, as witnessed in
     `Papers/arxiv_2203_00090/AntifactorialTrees.lean` by
     `Papers.arxiv_2203_00090.antifactorial_exp_ne_proof_typo_four_three`.
   - *Formalization*: `Papers.arxiv_2203_00090.balancedTreeExp_antifactorialBranching` and
     `Papers.arxiv_2203_00090.charpoly_adjMatrix_antifactorialTree` prove the exact Theorem 5
     statement with denominator $j!$.

## Source & Attribution

- **Title**: *Assigned rational functions of a rooted tree*
- **Author(s)**: Ivan Damnjanović
- **Copyright**: Copyright © 2022 Ivan Damnjanović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00090 (`arXiv:2203.00090` / `arXiv:2203.00090v2`); Appl. Math. Comput. Sci. 7 (2023) 1-16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, lemma, theorem, corollary, worked small-tree example (including Figures 1–4), and
mathematical remark in `main.tex` (`arXiv:2203.00090v2`) is
formalized inside `namespace Papers.arxiv_2203_00090` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no
unproved conjecture hypotheses.

The formalization builds on shared carriers for finite simple graphs, rooted and balanced trees,
adjacency and Laplacian matrices, characteristic polynomials, real graph eigenvalues and eigenspaces,
graph energy, rational function fields, Dickson polynomials of the second kind, and probabilists'
Hermite polynomials (`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsTree.IsBalancedTree`,
`SimpleGraph.adjMatrix`, `SimpleGraph.lapMatrix`, `SimpleGraph.adjEigenvalues`,
`SimpleGraph.spectrumMultiset`, `SimpleGraph.eigenvalueMultiplicity`, `SimpleGraph.eigenspace`,
`SimpleGraph.energy`, `RatFunc`, `Polynomial.dickson`, and `Polynomial.hermite`).

Minor statement and proof-display notes encountered during formalization are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2203_00090.lean` — Top-level umbrella re-exporting all six modules below.
- `Papers/arxiv_2203_00090/AssignedRatFunc.lean` — **Section 1 (Corollaries 1–2) & Section 2.1**:
  bottom-up assigned rational functions `assignedRatFunc` ($\mathcal{F}(v, x)$),
  `adjAssignedRatFunc` ($\mathcal{G}(v, x)$), and `lapAssignedRatFunc` ($\mathcal{H}(v, x)$) over
  an arbitrary integral domain `R`; monic polynomial quotient representation and unit property in
  `RatFunc R` (`exists_monic_quotient_assignedRatFunc`, `isUnit_assignedRatFunc`); level-block
  matrices and Schur-complement recurrence (`levelDiagRatFunc_eq`); and characteristic polynomial
  product formulas for $B_1(T) = A(T) + \mathrm{diag}(\beta)$,
  $B_2(T) = -A(T) + \mathrm{diag}(\beta)$, $A(T)$, and $L(T)$
  (`charpoly_generalizedTreeMatrix₁_eq_prod`, `charpoly_generalizedTreeMatrix₂_eq_prod`,
  `charpoly_generalizedTreeMatrix₁_eq_charpoly_generalizedTreeMatrix₂`,
  `charpoly_adjMatrix_eq_prod_adjAssignedRatFunc`,
  `charpoly_lapMatrix_eq_prod_lapAssignedRatFunc`).
- `Papers/arxiv_2203_00090/SmallTreeExamples.lean` — **Section 2.2 (Examples 1–2, Figures 1–4)**:
  explicit 8-vertex (`smallTree1`) and 13-vertex (`smallTree2`) rooted trees, vertex-by-vertex
  evaluations of $\mathcal{G}$ and $\mathcal{H}$, exact characteristic polynomials $P(T, x)$ and
  $Q(T, x)$, real eigenvalue multisets, simplicity of the cubic/sextic factors, Laplacian
  eigenvalue multiplicities of `0` and `1` for Example 2
  (`rootMultiplicity_charpoly_lapMatrix_smallTree2_zero`,
  `rootMultiplicity_charpoly_lapMatrix_smallTree2_one`), and the closed graph energy formula
  $\mathcal{E}(T) = \sqrt{14 + 2\sqrt{5}} + \sqrt{14 - 2\sqrt{5}}$ for Example 1
  (`energy_smallTree1`).
- `Papers/arxiv_2203_00090/BalancedTrees.lean` — **Section 3.1**: level-invariance of assigned
  rational functions on balanced trees with level-constant weights
  (`assignedRatFunc_eq_of_isBalancedTree`), downward rational-function recurrences
  `balancedAdjRatFunc` and `balancedLapRatFunc`, trivial-tree ($l = 0$) counterexamples confirming
  that nontriviality is needed in the Laplacian case (`not_lapAssignedRatFunc_root_eq_sub_one_of_zero`,
  `charpoly_lapMatrix_balancedTree_zero_ne`), polynomial factorizations of $P(T, x)$ and $Q(T, x)$
  via `balancedTreePoly` ($W_j$) and `lapBalancedTreePoly` ($Y_j$)
  (`charpoly_adjMatrix_of_isBalancedTree_via_ratFunc`, `charpoly_lapMatrix_of_isBalancedTree`), and
  active-level characterizations of the distinct real eigenvalues of $A(T)$ and $L(T)$
  (`range_adjEigenvalues_of_isBalancedTree_eq_iUnion`,
  `lapMatrix_charpoly_rootSet_of_isBalancedTree`).
- `Papers/arxiv_2203_00090/BetheTrees.lean` — **Section 3.2**: Bethe trees $\mathcal{B}_{d, k}$
  (`betheTree`), realization of $W_j$ via Dickson polynomials of the second kind
  `Polynomial.dickson 2 (d - 1) j` (`balancedTreePoly_betheBranching`), characteristic polynomial
  factorization (`charpoly_adjMatrix_of_isBalancedTree_bethe`, `charpoly_adjMatrix_betheTree`),
  trigonometric distinct eigenvalue sets for $d \ge 3$ and $d = 2$
  (`range_adjEigenvalues_betheTree_of_three_le`, `range_adjEigenvalues_betheTree_two`), closed-form
  sums of root moduli $\Psi(E_j(x, a))$ (`dicksonAbsRootSum_of_odd`, `dicksonAbsRootSum_of_even`,
  `dicksonAbsRootSum_of_odd_abs`, `dicksonAbsRootSum_of_even_abs`), and closed-form graph energy
  formulas for $\mathcal{B}_{d, k}$ (`energy_betheTree_of_three_le`, `energy_betheTree_two`, and
  isomorphism-invariant counterparts).
- `Papers/arxiv_2203_00090/AntifactorialTrees.lean` — **Section 3.3**: anti-factorial trees
  $\mathcal{A}_k$ (`antifactorialTree`), realization of $W_j$ via probabilists' Hermite polynomials
  `Polynomial.hermite` (`balancedTreePoly_antifactorialBranching`), factorial level-cardinality and
  multiplicity-exponent formulas (`levelCard_antifactorialBranching`,
  `balancedTreeExp_antifactorialBranching`), characteristic polynomial factorization
  (`charpoly_adjMatrix_of_isBalancedTree_antifactorial`, `charpoly_adjMatrix_antifactorialTree`),
  and distinct real eigenvalue characterizations for $k \ge 2$ and $k = 1$
  (`range_adjEigenvalues_antifactorialTree`, `range_adjEigenvalues_antifactorialTree_one`).
- `Papers/arxiv_2203_00090/TreeMerging.lean` — **Section 4**: equivalence between multiset spectrum
  inclusion (`SimpleGraph.spectrumMultiset`) and pointwise multiplicity dominance
  (`SimpleGraph.eigenvalueMultiplicity`) (`sum_spectrumMultiset_le_iff`), sector subtree invariance
  (`assignedRatFunc_induce_sector`) and integer-polynomial root fraction representation of
  $\mathcal{G}(r(T), x)$ (`exists_int_poly_rootMultiplicity_eq_adjAssignedRatFunc`), the explicit
  `mergedTree` construction and root-children isomorphism (`mergedTreeIsoOfRootChildren`), general
  and doubling multiplicity lower bounds (`le_eigenvalueMultiplicity_of_rootChildren_iso`,
  `le_eigenvalueMultiplicity_mergedTree`, `sum_eigenvalueMultiplicity_le_of_double_rootChildren`,
  `sum_eigenvalueMultiplicity_le_mergedTree_two`), multiset spectrum preservation
  (`sum_spectrumMultiset_le_of_double_rootChildren`, `sum_spectrumMultiset_le_mergedTree_two`), and
  the alternative branch-difference eigenspace proof (`mergedBranchDiffVec_mem_eigenspace`,
  `linearIndependent_mergedBranchDiffVec`, `le_eigenvalueMultiplicity_mergedTree_via_eigenvectors`,
  `le_eigenvalueMultiplicity_of_rootChildren_iso_via_eigenvectors`).
