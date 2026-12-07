# Hessenberg-Sobolev Matrices and Favard-Type Theorems (`arXiv:2206.05612v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Héctor Pijeira-Cabrera, Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo,
*Hessenberg-Sobolev matrices and Favard type theorems* (`arXiv:2206.05612v3`).

## Formalization Notes

During the Lean 4 formalization of Héctor Pijeira-Cabrera, Laura Decalo-Salgado, and Ignacio
Pérez-Yzquierdo, *Hessenberg-Sobolev matrices and Favard type theorems* (`arXiv:2206.05612v3`,
`main.tex`), the following boundary conditions and minor statement
discrepancies in the preprint were identified, verified against explicit counterexample witnesses,
and resolved in the formalized statements.

### 1. Zero Matrix in the Finite- vs. Infinite-Index Hankel-Sobolev Partition (Section 1, line 153)

- **Preprint statement**: A Hankel-Sobolev matrix $\mathcal{M}$ is defined to have finite index
  $d \in \mathbb{Z}_+$ if $\mathcal{H}_d \neq \mathcal{O}$ and $\mathcal{H}_k = \mathcal{O}$ for
  all $k > d$, and the text adds: *"Otherwise, we will say that $\mathcal{M}$ is of infinite index."*
- **Note**: The infinite zero matrix $\mathcal{M} = \mathcal{O}$ has $\mathcal{H}_k =
  \mathcal{O}$ for all $k \ge 0$, so it satisfies neither the finite-index condition
  ($\mathcal{H}_d \neq \mathcal{O}$) nor the infinite-index property that arbitrarily large
  $k$ have $\mathcal{H}_k \neq \mathcal{O}$.
- **Formalized resolution**: `Papers.arxiv_2206_05612.IsHankelSobolevInfiniteIndex` requires
  $\forall d,\, \exists k > d,\, \mathcal{H}_k \neq \mathcal{O}$, giving the exhaustive three-way
  partition `IsHankelSobolev.eq_zero_or_exists_index_or_infiniteIndex` in `Defs.lean`.

### 2. Zero-Matrix Case in Parity Symmetry of $\Phi(\mathcal{A}, \eta)$ (Section 2, Proposition 2.4, line 334)

- **Preprint statement**: *"Assume that $\mathcal{A} \in \mathbb{M}$ is a symmetric matrix, then
  $\Phi(\mathcal{A}, \eta)$ is a symmetric (antisymmetric) matrix if and only if $\eta$ is an even
  (odd) integer number."*
- **Note**: The proof establishes $(\Phi(\mathcal{A}, \eta))^{\mathrm{T}} = (-1)^\eta
  \Phi(\mathcal{A}, \eta)$ (`transpose_phiOp_of_isSymm`), which implies symmetry for even $\eta$
  and antisymmetry for odd $\eta$. However, the converse fails whenever $\Phi(\mathcal{A}, \eta) =
  \mathcal{O}$, since $\mathcal{O}$ is simultaneously symmetric and antisymmetric.
- **Counterexample witness**: For the symmetric positive-definite Hankel moment matrix $\mathcal{M}$
  of the standard Gaussian measure $\mathcal{N}(0, 1)$, $\Phi(\mathcal{M}, 1) = \mathcal{O}$ is
  symmetric with odd $\eta = 1$, and $\Phi(\mathcal{M}, 2) = \mathcal{O}$ is antisymmetric with
  even $\eta = 2$ (`exists_isSymm_posDef_phiOp_symm_not_even_antisymm_not_odd` in
  `HankelSobolev.lean`). The sharp equivalences `isSymm_phiOp_iff_even_of_ne_zero` and
  `transpose_phiOp_eq_neg_iff_odd_of_ne_zero` assume $\Phi(\mathcal{A}, \eta) \neq \mathcal{O}$.

### 3. Non-Symmetry of $\mathcal{U}^\eta \mathcal{A} \mathcal{U}^{-\nu}$ for $\eta \neq \nu$ (Section 2, Lemma 2.2, line 372)

- **Preprint statement**: *"Let $\mathcal{A} = [a_{i,j}]$ be an infinite symmetric matrix, whose
  $(i,j)$ entry is $a_{i,j}$. Then, for all $\eta, \nu \in \mathbb{Z}_+$, the matrix
  $(\mathcal{U}^\eta \mathcal{A} \mathcal{U}^{-\nu})$ is symmetric."*
- **Note**: For symmetric $\mathcal{A}$, the $(i,j)$-entry of $\mathcal{U}^\eta
  \mathcal{A} \mathcal{U}^{-\nu}$ is $a_{i+\eta, j+\nu} = a_{j+\nu, i+\eta}$, so
  $(\mathcal{U}^\eta \mathcal{A} \mathcal{U}^{-\nu})^{\mathrm{T}} = \mathcal{U}^\nu \mathcal{A}
  \mathcal{U}^{-\eta}$ (`transpose_infPow_upperShift_infMul_upperShiftNegPow`). This equals
  $\mathcal{U}^\eta \mathcal{A} \mathcal{U}^{-\nu}$ when $\eta = \nu$ or when $\mathcal{A}$ is
  Hankel, but fails in general when $\eta \neq \nu$.
- **Counterexample witness**: For the symmetric positive-definite non-lacunary index-$1$ Gaussian
  Sobolev moment matrix $\mathcal{M} = \mathrm{sobolevMomentMatrix}(1, (\gamma_{0,1},
  \gamma_{0,1}))$, $\mathcal{U}^1 \mathcal{M} \mathcal{U}^0$ has $(0, 1)$-entry $2$ and
  $(1, 0)$-entry $1$ (`isSymm_posDef_nonLacunary_and_not_isSymm_shift_gaussianReal` in
  `HankelSobolev.lean`). Theorem 4(a) is proved directly from the Pochhammer
  evaluation of $\Phi(\mathcal{R}_k, 2k)$ and Proposition 2.2.

### 4. Lower Bound $\eta \ge 1$ in Downward Reduction (Section 2, Theorem 5 (Eq. (19)), line 433)

- **Preprint statement**: For $\eta \in \mathbb{Z}_+$ with $\Phi(\mathcal{A}, 2\eta + 1) =
  \mathcal{O}$, the theorem writes $\Phi(\mathcal{A}_\eta, 2\eta - 1) = \mathcal{O}$.
- **Note**: The difference order $2\eta - 1$ lies in $\mathbb{Z}_+$ only for $\eta \ge 1$
  (at $\eta = 0$, $\mathcal{A}_0 = \mathcal{A} - \mathcal{R}_0 = \mathcal{O}$).
- **Formalized resolution**: `phiOp_sub_hankelSobolevTopTerm_two_mul_sub_one` in
  `HankelSobolev.lean` explicitly records `1 ≤ η`.

### 5. Sign of $\tau_{n,n}$ in the Monic Orthogonal Polynomial Norm (Section 3, Remark, line 540)

- **Preprint statement**: For the monic polynomial $q_n = \tau_{n,n} Q_n$ generated by a
  non-degenerate Hessenberg matrix $\mathcal{G}$ with $t_{0,0} > 0$, the remark states
  $\|q_n\|_{\mathcal{G}} = \tau_{n,n} = t_{n,n}^{-1}$.
- **Note**: Non-degeneracy requires $g_{k,k+1} \neq 0$ (line 191) rather than
  $g_{k,k+1} > 0$, so $\tau_{n,n} = t_{0,0}^{-1} \prod_{k=0}^{n-1} g_{k,k+1}$ can be negative
  while $\|q_n\|_{\mathcal{G}} \ge 0$.
- **Counterexample witness**: The exact identity is $\|q_n\|_{\mathcal{G}} = |\tau_{n,n}|$
  (`hessenbergNorm_monicHessenbergPoly` in `HessenbergFormal.lean`), which reduces to $\tau_{n,n}$
  when $\prod_{k=0}^{n-1} g_{k,k+1} > 0$ (`hessenbergNorm_monicHessenbergPoly_of_prod_pos`). For
  $\mathcal{G} = -\mathcal{U}$, $t_0 = 1$, and $n = 1$, $\|q_1\|_{\mathcal{G}} = 1$ whereas
  $\tau_{1,1} = -1$ (`hessenbergNorm_monicHessenbergPoly_neg_upperShift_ne`).

### 6. Unbound Exponent in the Operator Congruence Identity (Section 3, Theorem 9, lines 559 and 572)

- **Preprint statement**: Both displays write $\Psi(\mathcal{G}, \eta) = (-1)^n \mathcal{T}
  \Phi(\mathcal{M}_{\mathcal{G}}, \eta) \mathcal{T}^{\mathrm{T}}$ with an unbound symbol $n$.
- **Note**: Reindexing $\ell = \eta - k$ in $\sum_{k=0}^\eta (-1)^k \binom{\eta}{k} \cdots$
  produces $(-1)^{\eta - \ell} = (-1)^\eta (-1)^\ell$, so the exponent is $\eta$ rather than $n$.
- **Formalized resolution**: `psiOp_eq_neg_one_pow_smul_conj_phiOp` in `HessenbergFormal.lean`
  states the exact factor `(-1 : ℝ) ^ η`.

### 7. Discrete-Continuous Support Conditions and Trailing Zero Measures (Section 1, lines 253 & 267; Section 4, lines 633–647)

- **Preprint statement**: Definition $\mathfrak{M}_d(\mathbb{R})$ (line 253) requires
  $\mathrm{supp}(\mu_0)$ to be infinite, while the discrete-continuous case (line 267 and Theorem
  12, line 642) requires $\mathrm{supp}(\mu_d)$ infinite and
  $\mathrm{supp}(\mu_0), \dots, \mathrm{supp}(\mu_{d-1})$ finite. Furthermore, Theorem
  11 (line 633) equates existence of a discrete Sobolev tuple of
  length $d + 1$ with $\mathcal{G}$ being Hessenberg-Sobolev of index $d$.
- **Note**: For $d \ge 1$, $\mathrm{supp}(\mu_0)$ cannot be simultaneously infinite and
  finite (`IsDiscreteContSobolevTuple.not_inSobolevClassM_of_pos` in `Defs.lean`). Moreover, for a
  fixed tuple length $d + 1$ ($d \ge 1$), setting $\mu_d = 0$ yields a discrete Sobolev tuple of
  actual index $< d$ rather than $d$, and intermediate zero measures $\mu_j = 0$ ($1 \le j < d$) in
  lacunary tuples have empty support of cardinality $m_j = 0$.
- **Formalized resolution**: `favard_sobolev_discreteCont` uses `IsDiscreteContSobolevTuple d μ`
  (requiring $\mathrm{supp}(\mu_d)$ infinite and $\mathrm{supp}(\mu_k)$ finite for $k < d$);
  `favard_sobolev_discrete` includes `μ (Fin.last d) ≠ 0` when $d$ is fixed, while
  `exists_favard_sobolev_discrete` trims trailing zero measures to recover the existential index
  $\exists d \in \mathbb{N}$ (`FavardSobolev.lean`).

## Source & Attribution

- **Title**: *Hessenberg-Sobolev Matrices and Favard type theorems*
- **Author(s)**: Héctor Pijeira-Cabrera, Laura Decalo-Salgado, Ignacio Pérez-Yzquierdo
- **Copyright**: Copyright © 2022 Héctor Pijeira-Cabrera, Laura Decalo-Salgado, Ignacio Pérez-Yzquierdo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05612 (`arXiv:2206.05612v3`, submitted 2022-06-11); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, remarks, and examples in
`main.tex` are formalized inside `namespace Papers.arxiv_2206_05612`
and verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero extra axioms. Several boundary-condition refinements identified during
formalization are documented with explicit compiling counterexample witnesses in
`## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2206.05612.lean`](Papers/arxiv_2206_05612/): root export module importing all four paper modules.
- [`Papers/arxiv-2206.05612/Defs.lean`](Papers/arxiv_2206_05612/Defs.lean): infinite real matrices (`Matrix ℕ ℕ ℝ`), finite-summand infinite matrix multiplication `infMul`, leading principal truncations `prefixSubmatrix`, determinantal positive-definiteness orders, upper/lower shifts `upperShift`/`lowerShift`, Sobolev diagonals `sobolevDiag`, Hankel-Sobolev matrices and index/lacunarity predicates, lower Hessenberg matrices, difference operators `phiOp` and `psiOp`, Sobolev measure classes `InSobolevClassM`/`InSobolevClassMInf`, and Sobolev polynomial inner products `sobolevPolyInner` and moment matrices `sobolevMomentMatrix`.
- [`Papers/arxiv-2206.05612/HankelSobolev.lean`](Papers/arxiv_2206_05612/HankelSobolev.lean): uniqueness of Hankel-Sobolev decompositions (`hankelSobolevSum_unique`), shift-commutator recurrence for `phiOp`, Euler's finite difference lemma (`sum_neg_one_pow_choose_eval_eq_of_natDegree_eq`), intrinsic `phiOp` characterization of finite-index Hankel-Sobolev matrices (`isHankelSobolevOfIndex_iff_phiOp`), and reduction of definiteness and determinacy of the Sobolev moment problem (`isSobolevMomentDefinite_iff`, `isSobolevMomentDeterminate_iff`) to component classical moment problems via `PaperLib.Probability.Moments.ShohatTamarkin`.
- [`Papers/arxiv-2206.05612/HessenbergFormal.lean`](Papers/arxiv_2206_05612/HessenbergFormal.lean): polynomial sequence `hessenbergPoly` generated by a non-degenerate lower Hessenberg infinite matrix `G`, lower-triangular coefficient matrix `hessenbergCoeffMatrix` and unique two-sided inverse `hessenbergCoeffInv`, formal moment matrix `formalMomentMatrix`, formal inner product `hessenbergInner` and orthonormality of generated polynomials, monic orthogonal polynomials `monicHessenbergPoly`, similarity `G = T U T⁻¹`, and operator congruence `psiOp_eq_neg_one_pow_smul_conj_phiOp`.
- [`Papers/arxiv-2206.05612/FavardSobolev.lean`](Papers/arxiv_2206_05612/FavardSobolev.lean): intrinsic `psiOp` characterization of Hessenberg-Sobolev matrices (`isHessenbergSobolevOfIndex_iff_psiOp`), classical Favard theorem (`favard_classical`) and upper-shift counterexample (`not_exists_measure_upperShift`), Favard-type theorems for continuous (`favard_sobolev_continuous`), discrete (`favard_sobolev_discrete`), and discrete-continuous (`favard_sobolev_discreteCont`) Sobolev orthogonality, and intended-domain non-vacuity checks (`chebyshevJacobi_satisfies_favard_hypotheses`).
- [`PaperLib/Probability/Moments/ShohatTamarkin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/ShohatTamarkin.lean): general Shohat–Tamarkin Hankel determinant characterization of infinite-support and finite $k$-point Hamburger moment sequences and finite-order determinacy, proved unconditionally under standard Lean axioms.

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2206_05612.*`) |
|:--- |:--- |
| Section 1: Infinite matrices, `U`, `H[r_i]`, `D_k`, Eq. (2), Eq. (3) | `IsDiagOffset`, `prefixSubmatrix`, `IsPosDefInfiniteOrder`, `IsPosDefOfOrder`, `infMul`, `upperShift`, `lowerShift`, `infHankelOfSeq`, `sobolevDiag`, `hankelSobolevSum`, `IsHankelSobolevOfIndex`, `phiOp` (`Defs.lean`) |
| Theorem 1 (Eq. (4), Eq. (5)) | `isHankelSobolevOfIndex_iff_phiOp`, `hankelSobolevRecovered_eq_of_hankelSobolevSum` (`HankelSobolev.lean`) |
| Section 1: Lower Hessenberg `ℍ`, Eq. (7), Eq. (8), `T`, `T⁻¹`, `M_G` | `IsLowerHessenberg`, `IsNonDegenerateHessenberg`, `psiOp` (`Defs.lean`); `hessenbergPoly`, `hessenbergCoeffMatrix`, `hessenbergCoeffInv`, `formalMomentMatrix` (`HessenbergFormal.lean`) |
| Theorem 2 | `isHessenbergSobolevOfIndex_iff_psiOp` (`FavardSobolev.lean`) |
| Section 1: Eq. (12), `𝔐_d(ℝ)`, Eq. (13), continuous/discrete cases | `InSobolevClassM`, `sobolevPolyInner`, `sobolevMomentMatrix`, `IsContinuousSobolevTuple`, `IsDiscreteSobolevTuple`, `IsDiscreteContSobolevTuple` (`Defs.lean`); `hessenbergInner` (`HessenbergFormal.lean`) |
| Theorem 3 | `favard_sobolev_continuous`, `favard_sobolev_continuous_rev`, `exists_favard_sobolev_continuous` (`FavardSobolev.lean`) |
| Proposition 2.1 | `hankelSobolevSum_unique`, `IsHankelSobolevOfIndex.eq_of_isHankelSobolevOfIndex` (`HankelSobolev.lean`) |
| Proposition 2.2 (Eq. (15)) | `phiOp_succ` (`HankelSobolev.lean`) |
| Proposition 2.3 | `phiOp_eq_zero_of_le`, `isInfHankel_phiOp_pred`, `isInfHankel_smul_phiOp_pred` (`HankelSobolev.lean`) |
| Proposition 2.4 | `transpose_phiOp_of_isSymm`, `isSymm_phiOp_iff`, `transpose_phiOp_eq_neg_iff` (`HankelSobolev.lean`) |
| Theorem 4 | `phiOp_sum_hankelSobolevTerm_two_mul_add_one`, `hankel_eq_phiOp_sum_hankelSobolevTerm` (`HankelSobolev.lean`) |
| Lemma 2.1 | `sum_neg_one_pow_choose_eval_eq_of_natDegree_eq`, `sum_neg_one_pow_choose_eval_complex_eq_of_natDegree_eq` (`HankelSobolev.lean`) |
| Lemma 2.2 | `transpose_infPow_upperShift_infMul_upperShiftNegPow`, `isSymm_infPow_upperShift_infMul_upperShiftNegPow_self` (`HankelSobolev.lean`) |
| Theorem 5 (Eq. (19)) | `phiOp_sub_hankelSobolevTopTerm_two_mul_sub_one` (`HankelSobolev.lean`) |
| Lemma 2.3 | `exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder`, `exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder`, `existsUnique_hamburger_of_isPosDefOfOrder` (`HankelSobolev.lean` & `ShohatTamarkin.lean`) |
| Theorem 6 | `isSobolevMomentDefinite_iff`, `isSobolevMomentDeterminate_iff` (`HankelSobolev.lean`) |
| Proposition 3.1 | `isSymm_formalMomentMatrix`, `posDef_prefixSubmatrix_formalMomentMatrix`, `isPosDefInfiniteOrder_formalMomentMatrix` (`HessenbergFormal.lean`) |
| Theorem 7 | `hessenbergInnerCore`, `hessenbergInner_X_pow_X_pow`, `hessenbergInner_hessenbergPoly`, `hessenbergInner_X_mul_hessenbergPoly` (`HessenbergFormal.lean`) |
| Remark 3.1 (`q_n = τ_{n,n} Q_n`) | `monicHessenbergPoly`, `hessenbergNorm_monicHessenbergPoly`, `hessenbergNorm_monicHessenbergPoly_of_prod_pos` (`HessenbergFormal.lean`) |
| Theorem 8 (Eq. (21)) | `eq_coeffMatrix_infMul_upperShift_formalMomentMatrix`, `eq_coeffMatrix_infMul_upperShift_inv` (`HessenbergFormal.lean`) |
| Theorem 9 | `psiOp_eq_neg_one_pow_smul_conj_phiOp`, `psiOp_eq_zero_iff_phiOp_eq_zero` (`HessenbergFormal.lean`) |
| Theorem 10 | `favard_classical` (`FavardSobolev.lean`) |
| Example 4.1 (`G = U`) | `hessenbergPoly_upperShift_one`, `hessenbergInner_upperShift_X_pow`, `psiOp_upperShift_one_ne_zero`, `not_exists_measure_upperShift` (`FavardSobolev.lean`) |
| Theorem 11 | `favard_sobolev_discrete`, `favard_sobolev_discrete_rev`, `exists_favard_sobolev_discrete` (`FavardSobolev.lean`) |
| Theorem 12 | `favard_sobolev_discreteCont`, `favard_sobolev_discreteCont_rev`, `exists_favard_sobolev_discreteCont` (`FavardSobolev.lean`) |
