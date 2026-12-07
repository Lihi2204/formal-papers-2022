# On the Laplacian Spectrum of $k$-Symmetric Graphs (`arXiv:2211.11164`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sunyo Moon and Hyungkee Yoo**, *"On the Laplacian spectrum of
$k$-symmetric graphs"*, `arXiv:2211.11164`, *Discrete Mathematics* 347 (2024), 113681.

## Source & Attribution

- **Title**: *On the Laplacian spectrum of k-symmetric graphs*
- **Author(s)**: Sunyo Moon, Hyungkee Yoo
- **Copyright**: Copyright © 2024 Sunyo Moon, Hyungkee Yoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.11164 (`arXiv:2211.11164v1`); DOI: https://doi.org/10.1016/j.disc.2023.113681; Discrete Mathematics 347 (2024), 113681
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and diagram-supported
examples in Sections 1–5 of `arXiv:2211.11164` (`main_arxiv.tex`)
are formalized inside `namespace Papers.arxiv_2211_11164` across the four concrete modules below
and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero external megatheorems and zero unproved conjecture hypotheses.

Five minor boundary omissions and subscript-sign transcription discrepancies in intermediate and
corollary statements (Theorem 2.1, Corollary 2.2(b), Proposition 3.2 at $n = 2$, Corollary 5.2(a)
at $n = 1$, and Corollary 5.5 at $k = 1$), together with the paper's implicit graph-nonemptiness
conventions made explicit in Propositions 3.4–3.5 and Theorems 4.2 and 4.5, are documented in
[Formalization Notes](#formalization-notes) alongside compiling counterexamples and sharp repaired
theorems.

## Module Map

- **`Papers/arxiv_2211_11164/ToeplitzPrelim.lean`** (Section 2, *Preliminaries*):
  - Row-minus-column Toeplitz matrices (`rowToeplitz`), the repaired Lv–Huang Toeplitz inversion
    theorem (`thm_toe_repaired`, `thm_toe_repaired_field`), and counterexamples to the un-negated
    printed vector (`printed_thm_toe_part_a_counterexample`,
    `printed_thm_toe_part_b_counterexample`).
  - Toeplitz-inversion derivation of $(a I_n + b J_n)^{-1}$
    (`inv_smul_one_add_smul_ones_via_toeplitz`, complementing general ring/field formulas in
    `PaperLib.LinearAlgebra.Matrix.ToeplitzInversion`) and the $n = 1$ boundary counterexample
    (`coro_detinv_part_b_counterexample`).
- **`Papers/arxiv_2211_11164/SymmetricGraph.lean`** (Section 3, *$k$-Symmetric graphs*):
  - Symmetric graphs, $k$-symmetric graphs, and $k$-symmetric automorphisms (`IsSymmetricGraph`,
    `IsKSymmetric`, `IsKSymmetricAut`, `isKSymmetric_iff_exists_aut`).
  - Regularity and Hamiltonian dichotomy for $n$-symmetric graphs on $n \ne 2$ vertices
    (`IsKSymmetric.exists_isRegularOfDegree`,
    `IsKSymmetric.isHamiltonian_or_compl_of_card_ne_two`,
    `proposition_3_2_counterexample_card_two`).
  - Symmetry, $5$-symmetry, distinct bases, non-Hamiltonicity, and non-$10$-symmetry of the
    Petersen graph (`isSymmetricGraph_petersenGraph`, `isKSymmetric_petersenGraph_five`,
    `petersenBaseSpoke`, `petersenBaseSkew`, `not_isHamiltonian_petersenGraph`,
    `not_isKSymmetric_petersenGraph_ten`).
  - Closure of $k$-symmetry under positive divisors (`IsKSymmetric.of_dvd`), disjoint unions
    (`IsKSymmetric.sum`, `IsKSymmetric.sigmaGraph`), and Cartesian products
    (`IsKSymmetric.boxProd`).
  - Minimal orbit bases $B_\varphi$ (`IsSymmBase`, `IsKSymmetricAut.symmBaseOrbitEquiv`,
    `IsKSymmetricAut.card_base_eq_div`), binary and indexed $k$-symmetric joins (`kSymmJoin`,
    `kSymmJoinFamily`), and the two non-isomorphic $5$-symmetric joins of $C_5$ with itself
    yielding $C_5 \square K_2$ and the Petersen graph (`c5JoinSameIsoBoxProd`,
    `c5JoinSkewIsoPetersen`, `isEmpty_c5BoxProd_iso_petersenGraph`).
- **`Papers/arxiv_2211_11164/EigenvalueOne.lean`** (Section 4 & Theorem 1.1, *$2$-connected
  $k$-symmetric graphs with Laplacian eigenvalue $1$*):
  - Graph equitable partitions, Laplacian divisor matrices, and quotient eigenvalue multiplicity
    bounds (`IsGraphEquitablePartition`, `lapDivisorMatrix`,
    `IsGraphEquitablePartition.le_lapMultiplicity`, `isEquitablePartition_lapMatrix_of_offDiag_deg`).
  - Multiplicity bounds for $l$-fold $k$-symmetric joins and $K_m \square G$
    (`lapMultiplicity_kSymmJoinFamily_ge`, `lapMultiplicity_nSymmJoinFamily_ge`,
    `kSymmJoinFamilyConstIsoBoxProd`, `lapMultiplicity_completeGraph_boxProd_ge`).
  - Orbit-join construction $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ (`orbitJoinGraph`),
    induced-base cut-vertex structure (`isCutVertex_induce_orbitJoinBase_inl_zero`), Laplacian
    eigenvalue $1$ multiplicity bound $m_G(1) \ge l - 1$ (`lapMultiplicity_one_orbitJoinGraph_ge`),
    $2$-vertex-connectivity and Cartesian-product primality
    (`isVertexConnected_two_and_isBoxProdPrime_orbitJoinGraph`), disconnected-component sharpness
    (`isCutVertex_and_not_isVertexConnected_two_orbitJoinGraph_bot`), and Theorem 1.1
    (`mainEigenvalueOneGraph_spec`, `exists_two_connected_boxProdPrime_lapMultiplicity_one_ge`).
- **`Papers/arxiv_2211_11164/LaplacianIntegralGraphs.lean`** (Section 5 & Theorem 1.2, *Laplacian
  integral graphs*):
  - Graph families $\mathcal{C}(n, m) = \overline{K}_n \vee_n m K_n$ (`cGraph`) and
    $\mathcal{C}(n, k, m) = \overline{K}_k \vee_k m K_n$ (`cGenGraph`), uniqueness up to graph
    isomorphism across arbitrary $k$-symmetric automorphisms and bases of $K_n$
    (`kSymmJoinCompleteIsoCGenGraph`), and induced $P_4$ / non-cograph property for $n \ge 2$
    (`pathFourEmbeddingCGraph`, `not_isCograph_cGraph`).
  - Closed-form Laplacian characteristic polynomials over any commutative ring
    (`charpoly_lapMatrix_cGenGraph`, `charpoly_lapMatrix_cGraph`,
    `charpoly_lapMatrix_kSymmJoinComplete`).
  - Quadratic-root characterization of Laplacian integrality (`isLaplacianIntegral_cGenGraph_iff`,
    `isLaplacianIntegral_cGraph_iff`), repaired parameter-swap and divisor-lift corollaries with
    boundary counterexamples (`isLaplacianIntegral_cGraph_swap`, `coro_5_2_a_counterexample`,
    `isLaplacianIntegral_cGenGraph_div`, `isLaplacianIntegral_cGenGraph_mul_div`,
    `coro_5_5_counterexample`), Vieta parametric families (`vieta_rskl_eq`,
    `isLaplacianIntegral_cGraph_mul_succ_pred`, `isRegular_and_laplacianIntegral_cGraph_sq_add`),
    and Theorem 1.2 (`infinite_laplacianIntegral_cGraph_pairs`,
    `infinite_nonCograph_laplacianIntegral_cGraph_pairs`).

### Shared Upstream Additions (`PaperLib/`)

- `PaperLib.LinearAlgebra.Matrix.ToeplitzInversion`: Lv–Huang circulant-triangular Toeplitz
  matrix inversion over commutative rings and determinant/inverse formulas for scalar-identity plus
  all-ones perturbations.
- `PaperLib.Combinatorics.SpectralGraph.LaplacianIntegral`: Laplacian eigenvalue multiplicity,
  equitable-partition multiplicity bounds, canonical Laplacian characteristic polynomials (including
  the Kelmans–Merris complement identity), Merris's cograph Laplacian integrality theorem, and
  Cartesian-product primality with common-neighbor fiber obstructions.

## Formalization Notes

This document records five minor statement discrepancies and boundary omissions encountered while
formalizing `main_arxiv.tex` (`arXiv:2211.11164`, Sunyo Moon and
Hyungkee Yoo, *"On the Laplacian spectrum of $k$-symmetric graphs"*, *Discrete Mathematics* 347
(2024), 113681), together with the paper's implicit graph-nonemptiness hypotheses made explicit
in Lean. None of these affect the main theorems of the paper (Theorems 1.1, 1.2, 4.2, 4.5,
4.6, 5.1, and 5.3). Each of items 1–5 is accompanied by a compiling counterexample to the literal
printed statement together with the sharp repaired theorem proved under standard Lean axioms.

---

### 1. Sign of Indices in the Toeplitz Right-Hand Side Vector $f$ (Theorem 2.1, `main_arxiv.tex` lines 198–236)

- **Printed statement**: Theorem 2.1 quotes Theorem 1 of X.-G. Lv and T.-Z. Huang (*Appl. Math.
  Lett.* 20(12), 2007, 1189–1193) after switching the Toeplitz indexing convention from
  $T = (t_{j-i})_{i,j=1}^n$ to $T = (a_{i-j})_{i,j=1}^n$ (`main_arxiv.tex` lines 186–199), while
  retaining the un-negated subscript formula
  $$f = (0, a_{n-1} - a_{-1}, \dots, a_2 - a_{-(n-2)}, a_1 - a_{-(n-1)})^T.$$
- **Discrepancy and counterexamples**: Under $t_m = a_{-m}$, the Lv–Huang vector
  $(0, t_{n-1} - t_{-1}, \dots, t_1 - t_{-(n-1)})^T$ translates to
  $$f = (0, a_{-(n-1)} - a_1, \dots, a_{-(n-2)} - a_2, a_{-1} - a_{n-1})^T.$$
  With the printed un-negated vector (`Papers.arxiv_2211_11164.printedToeplitzRhs`):
  1. **Part (a)** (*"$T$ is invertible"*) fails at $n = 3$ for
     $(a_{-2}, a_{-1}, a_0, a_1, a_2) = (-10, 1, 2, 4, 8)$: both $T x = f_{\mathrm{printed}}$
     ($x = (0, 10/3, 1/3)^T$) and $T y = e_1$ ($y = (0, 1/21, -2/21)^T$) are solvable over
     $\mathbb{R}$, yet the third row of $T$ is twice the second row so $\det T = 0$
     (`Papers.arxiv_2211_11164.printed_thm_toe_part_a_counterexample`).
  2. **Part (b)** (*"$T^{-1} = T_1 U_1 + T_2 U_2$"*) fails even for invertible $T$ at $n = 2$ with
     $(a_{-1}, a_0, a_1) = (1, 2, 3)$ ($\det T = 1$): solving $T x = f_{\mathrm{printed}} = (0, 2)^T$
     gives $x = (-2, 4)^T$ and $y = (2, -3)^T$, for which
     $T_1 U_1 + T_2 U_2 = \begin{pmatrix} 2 & -5 \\ -3 & 2 \end{pmatrix} \ne
     \begin{pmatrix} 2 & -1 \\ -3 & 2 \end{pmatrix} = T^{-1}$
     (`Papers.arxiv_2211_11164.printed_thm_toe_part_b_counterexample`).
  Note that Corollary 2.2(b) applies Theorem 2.1 only to symmetric matrices $a I_n + b J_n$ where
  $a_k = a_{-k}$ and both definitions of $f$ vanish identically.
- **Repaired statement**: Using $f_k = a_{k-n} - a_k$ for $1 \le k \le n - 1$
  (`Papers.arxiv_2211_11164.repairedToeplitzRhs`), both parts (a) and (b) hold over every
  commutative ring and field (`Papers.arxiv_2211_11164.thm_toe_repaired`,
  `Papers.arxiv_2211_11164.thm_toe_repaired_field` in
  `Papers/arxiv_2211_11164/ToeplitzPrelim.lean`).

---

### 2. Boundary Case $n = 1, a = 0$ in $(a I_n + b J_n)^{-1}$ (Corollary 2.2(b), `main_arxiv.tex` line 242)

- **Printed statement**: If $a I_n + b J_n \in M_n(\mathbb{F})$ is invertible, then its inverse is
  $\frac{1}{a(a + n b)} ((a + n b) I_n - b J_n)$.
- **Discrepancy and counterexample**: By Corollary 2.2(a), $\det(a I_n + b J_n) = a^{n-1}(a + n b)$.
  For $n \ge 2$, invertibility forces both $a \ne 0$ and $a + n b \ne 0$, but at $n = 1$ the
  exponent $n - 1 = 0$ drops the factor $a$: taking $n = 1, a = 0, b = 1$ gives the invertible
  matrix $a I_1 + b J_1 = [1]$ while $a(a + n b) = 0$ and $(a + n b) I_1 - b J_1 = [0]$
  (`Papers.arxiv_2211_11164.coro_detinv_part_b_counterexample`).
- **Repaired statement**: Proved under `IsUnit (a • 1 + b • Matrix.of fun _ _ ↦ 1)` together with
  $a \ne 0$ for all $n \ge 1$ (`Matrix.inv_smul_one_add_smul_ones_of_isUnit_of_ne_zero`), and under
  `IsUnit` alone for all $n \ge 2$ (`[Nontrivial ι]`,
  `Matrix.inv_smul_one_add_smul_ones_of_isUnit` in
  `PaperLib/LinearAlgebra/Matrix/ToeplitzInversion.lean`), as well as via the paper's
  Toeplitz-inversion construction
  (`Papers.arxiv_2211_11164.inv_smul_one_add_smul_ones_via_toeplitz` in
  `Papers/arxiv_2211_11164/ToeplitzPrelim.lean`).

---

### 3. Order $n = 2$ in the Hamiltonian Dichotomy for $n$-Symmetric Graphs (Proposition 3.2, `main_arxiv.tex` lines 314–318)

- **Printed statement**: Let $G$ be a graph with $n$ vertices. If $G$ is $n$-symmetric, then either
  $G$ or its complement $\overline{G}$ has a Hamiltonian cycle.
- **Discrepancy and counterexample**: In a simple graph on $n = 2$ vertices, no closed walk of
  length $\ge 3$ without repeated vertices exists, so neither $K_2$ nor $\overline{K}_2$ is
  Hamiltonian even though $K_2$ is $2$-symmetric on $2$ vertices
  (`Papers.arxiv_2211_11164.proposition_3_2_counterexample_card_two`).
- **Repaired statement**: Holds for all finite vertex sets of cardinality $n \ne 2$ (and yields a
  Hamiltonian cycle of length $n$ for all $n \ge 3$):
  `Papers.arxiv_2211_11164.IsKSymmetric.isHamiltonian_or_compl_of_card_ne_two` and
  `Papers.arxiv_2211_11164.IsKSymmetric.isHamiltonian_or_compl_of_three_le` in
  `Papers/arxiv_2211_11164/SymmetricGraph.lean`.

---

### 4. Boundary Case $n = 1$ in Parameter Symmetry of $\mathcal{C}(n, m)$ (Corollary 5.2(a), `main_arxiv.tex` line 701)

- **Printed statement**: For positive integers $n, m$, if $\mathcal{C}(n, m)$ is Laplacian
  integral, then $\mathcal{C}(m, n)$ is also Laplacian integral.
- **Discrepancy and counterexample**: By Theorem 5.1, the quadratic factor
  $(x^2 - (m + n + 1) x + m n)^{n - 1}$ in $\mu(L(\mathcal{C}(n, m)), x)$ carries exponent $n - 1$.
  At $n = 1, m = 2$, the exponent $n - 1 = 0$ eliminates this quadratic factor, so
  $\mathcal{C}(1, 2) \cong P_3$ has characteristic polynomial $x(x - 1)(x - 3)$ and is Laplacian
  integral, whereas $\mathcal{C}(2, 1) \cong P_4$ has characteristic polynomial
  $x(x - 2)(x^2 - 4 x + 2)$ with non-integer eigenvalues $2 \pm \sqrt{2}$
  (`Papers.arxiv_2211_11164.coro_5_2_a_counterexample`).
- **Repaired statement**: Holds whenever $n \ge 2$ or $m = 1$
  (`Papers.arxiv_2211_11164.isLaplacianIntegral_cGraph_swap` and
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGraph_swap_of_two_le` in
  `Papers/arxiv_2211_11164/LaplacianIntegralGraphs.lean`).

---

### 5. Boundary Case $k = 1$ in Divisor Lift from $\mathcal{C}(n, k, m)$ to $\mathcal{C}(n, n, m d)$ (Corollary 5.5, `main_arxiv.tex` lines 822–824)

- **Printed statement**: Suppose that $\mathcal{C}(n, k, m)$ is Laplacian integral for positive
  integers $n, m, k$ with $k \mid n$, and let $d = n / k$. Then $\mathcal{C}(n, n, m d)$ is
  Laplacian integral.
- **Discrepancy and counterexample**: By Theorem 5.3, the quadratic factor
  $(x^2 - (m d + n + 1) x + m d n)^{k - 1}$ in $\mu(L(\mathcal{C}(n, k, m)), x)$ has exponent
  $k - 1$, whereas in $\mu(L(\mathcal{C}(n, n, m d)), x)$ it has exponent $n - 1$. At
  $n = 2, k = 1, m = 2$ ($d = 2$), $\mathcal{C}(2, 1, 2)$ has characteristic polynomial
  $x(x - 1)(x - 3)^2(x - 5)$ and is Laplacian integral, whereas $\mathcal{C}(2, 2, 4)$ has
  characteristic polynomial $x(x - 1)^3(x - 3)^3(x - 5)(x^2 - 7 x + 8)$ with non-integer
  eigenvalues $(7 \pm \sqrt{17}) / 2$ (`Papers.arxiv_2211_11164.coro_5_5_counterexample`).
- **Repaired statement**: Holds whenever $k \ge 2$ or $n = 1$
  (`Papers.arxiv_2211_11164.isLaplacianIntegral_cGenGraph_mul_div` and
  `Papers.arxiv_2211_11164.isLaplacianIntegral_cGenGraph_mul_div_of_two_le` in
  `Papers/arxiv_2211_11164/LaplacianIntegralGraphs.lean`).

---

### 6. Implicit Graph and Index Nonemptiness Made Explicit (Propositions 3.4 & 3.5, Theorems 4.2 & 4.5)

- **Printed statements**: Following standard graph-theoretic convention (`main_arxiv.tex` line 65,
  where graphs have $n$ vertices with $0 = \lambda_n(G)$, and lines 470, 552, where equitable
  partitions split $V(G)$ into $l$ parts $V(G_1), \dots, V(G_l)$), Moon and Yoo treat graphs and
  index families as nonempty without stating nonemptiness separately.
- **Formalization detail**:
  - In `Papers/arxiv_2211_11164/SymmetricGraph.lean`: Proposition 3.4's indexed union
    (`IsKSymmetric.sigmaGraph`, `main_arxiv.tex` lines 365–367) carries `[Nonempty ι]`, and
    Proposition 3.5 (`IsKSymmetric.boxProd` / `IsKSymmetric.boxProdRight`, `main_arxiv.tex`
    lines 382–384) carries `[Nonempty W]` / `[Nonempty V]`, since an empty factor makes
    $V(G \square H) = \emptyset$ and breaks $k$-symmetry for $k \ge 2$.
  - In `Papers/arxiv_2211_11164/EigenvalueOne.lean`: Theorem 4.2 (`lapMultiplicity_kSymmJoinFamily_ge`,
    `main_arxiv.tex` lines 463–468) and Theorem 4.5 (`lapMultiplicity_one_orbitJoinGraph_ge`,
    `main_arxiv.tex` lines 541–548) carry `[∀ i, Nonempty (V i)]`. For $k \ge 2$, nonemptiness
    already follows from `IsKSymmetricAut`; for $k = 1$, an empty vertex type $V_i$ would prevent
    the cell map $\pi$ from being surjective and would allow $m_G < l - 1$ (e.g., $l = 2, k = 1$
    with one empty component gives a $1$-vertex join with $m_G(1) = 0 < 1$).

