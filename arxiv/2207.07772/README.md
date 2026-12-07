# A New Modified Newton Iteration for Computing Nonnegative $Z$-Eigenpairs of Nonnegative Tensors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
`arXiv:2207.07772v1` by Chun-Hua Guo, Wen-Wei Lin, and Ching-Sung Liu.

## Source & Attribution

- **Title**: *A new modified Newton iteration for computing nonnegative $Z$-eigenpairs of nonnegative tensors*
- **Authors**: Chun-Hua Guo, Wen-Wei Lin, and Ching-Sung Liu
- **Copyright**: Copyright © 2022 Chun-Hua Guo, Wen-Wei Lin, Ching-Sung Liu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2207.07772 (`arXiv:2207.07772v1`, dated July 15, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2207_07772.lean` and
  `Papers/arxiv_2207_07772/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the preprint `arXiv:2207.07772v1`, translating and
  formalizing its mathematical definitions, algorithms, examples, and proofs in Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, algorithms, examples,
observations, and theorems in `main.tex` (`arXiv:2207.07772v1`)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems, no open-conjecture hypotheses, and no omitted sections. All declarations are
scoped strictly inside `namespace Papers.arxiv_2207_07772.CubicTensor`:

1. **Nonnegative tensors and $Z$-eigenpairs (Section 1)**:
   - Order-$m$, dimension-$n$ real tensors `CubicTensor m n ℝ := (Fin m → Fin n) → ℝ` (from
     `PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue`), entrywise nonnegativity
     (`Papers.arxiv_2207_07772.CubicTensor.IsNonneg`), Chang–Pearson–Zhang irreducibility
     (`Papers.arxiv_2207_07772.CubicTensor.IsIrreducible`), and $\ell_1$/$\ell_2$ vector and
     product norms bridged to Mathlib's `WithLp` / `PiLp` spaces.
   - Definition 1 (`Papers.arxiv_2207_07772.CubicTensor.IsZ1Eigenpair`,
     `Papers.arxiv_2207_07772.CubicTensor.IsZ2Eigenpair`,
     `Papers.arxiv_2207_07772.CubicTensor.IsNonnegZEigenpair`), the scaling equivalence between
     $Z_1$- and $Z_2$-eigenpairs
     (`Papers.arxiv_2207_07772.CubicTensor.isZ1Eigenpair_iff_isZ2Eigenpair`), and strict positivity
     of nonnegative $Z$-eigenvectors of irreducible nonnegative tensors
     (`Papers.arxiv_2207_07772.CubicTensor.IsNonnegZEigenpair.pos_of_isIrreducible`).
2. **Nonlinear system, bordered Jacobian, and modified Newton iterations (Section 2)**:
   - The nonlinear eigenpair map $\mathbf{f}(\mathbf{x}, \lambda)$
     (`Papers.arxiv_2207_07772.CubicTensor.zEigenpairMap`), the partial-derivative contraction
     Jacobian $T(\mathbf{x})$ for arbitrary (not necessarily symmetric) tensors
     (`Papers.arxiv_2207_07772.CubicTensor.contractJacobian`,
     `Papers.arxiv_2207_07772.CubicTensor.deriv_vecContract_update`,
     `Papers.arxiv_2207_07772.CubicTensor.hasFDerivAt_vecContract_general`), Euler's homogeneous
     function identity $T(\mathbf{x})\mathbf{x} = (m - 1)\mathcal{A}\mathbf{x}^{m-1}$
     (`Papers.arxiv_2207_07772.CubicTensor.contractJacobian_mulVec_self`), and the
     $(n + 1) \times (n + 1)$ bordered Jacobian $\mathbf{Jf}(\mathbf{x}, \lambda)$
     (`Papers.arxiv_2207_07772.CubicTensor.zJacobian`).
   - Original Newton step (`Papers.arxiv_2207_07772.CubicTensor.newtonStepZ`), Schur-complement
     determinant factorization (`Papers.arxiv_2207_07772.CubicTensor.det_zJacobian_eq_neg_mul`,
     `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero`),
     and closed-form Newton update formulas
     (`Papers.arxiv_2207_07772.CubicTensor.newtonStepZ_eq_closedForm`) when
     $\mathbf{e}^T \widehat{\mathbf{x}}_k = 1$ and $\widehat{\lambda}_k I - T(\widehat{\mathbf{x}}_k)$
     is nonsingular.
   - Formalization of MNI (Algorithm 1: `Papers.arxiv_2207_07772.CubicTensor.mniDirection`,
     `Papers.arxiv_2207_07772.CubicTensor.mniVecStep`,
     `Papers.arxiv_2207_07772.CubicTensor.mniVecStep_pos`,
     `Papers.arxiv_2207_07772.CubicTensor.onesVec_dotProduct_mniVecStep`,
     `Papers.arxiv_2207_07772.CubicTensor.mniDefaultLambda`), PNI
     (`Papers.arxiv_2207_07772.CubicTensor.bllxMinRatio`,
     `Papers.arxiv_2207_07772.CubicTensor.bllxMaxRatio`,
     `Papers.arxiv_2207_07772.CubicTensor.bllxMinRatio_le_bllxMaxRatio`,
     `Papers.arxiv_2207_07772.CubicTensor.pniStep`, `Papers.arxiv_2207_07772.CubicTensor.pniSeq`),
     and the proposed Modified Projected Newton Iteration MPNI (Algorithm 2:
     `Papers.arxiv_2207_07772.CubicTensor.mpniInitLambda`,
     `Papers.arxiv_2207_07772.CubicTensor.mpniStep`,
     `Papers.arxiv_2207_07772.CubicTensor.mpniSeq`,
     `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq`), together with the simplex positive-part
     projection $\mathsf{proj}(\mathbf{x})$
     (`Papers.arxiv_2207_07772.CubicTensor.simplexPosProj`) and its $\ell_1$ nonexpansiveness
     $\|\mathsf{proj}(\mathbf{u}) - \mathbf{x}_*\|_1 \le \|\mathbf{u} - \mathbf{x}_*\|_1$
     whenever $\mathbf{e}^T \mathbf{u} = 1$ and $\mathbf{x}_* \ge \mathbf{0}$
     (`Papers.arxiv_2207_07772.CubicTensor.l1Norm_simplexPosProj_sub_le`).
   - Exact polynomial analysis of $\det \mathbf{Jf}(\mathbf{x}_k, \lambda)$ as a polynomial of
     degree $n - 1$ with leading coefficient $-1$ asymptotic to $-\lambda^{n-1}$ as
     $\lambda \to \infty$, guaranteeing nonsingularity after an arbitrarily small positive shift
     $\lambda_k + \epsilon_k$ (`Papers.arxiv_2207_07772.CubicTensor.zJacobianDetPoly`,
     `Papers.arxiv_2207_07772.CubicTensor.degree_zJacobianDetPoly`,
     `Papers.arxiv_2207_07772.CubicTensor.leadingCoeff_zJacobianDetPoly`,
     `Papers.arxiv_2207_07772.CubicTensor.tendsto_det_zJacobian_div_neg_pow`,
     `Papers.arxiv_2207_07772.CubicTensor.exists_pos_forall_isUnit_det_zJacobian_add`).
3. **Examples 1 and 2 (Section 2)**:
   - **Example 1** (`Papers.arxiv_2207_07772.CubicTensor.example1Tensor` in $\mathbb{R}_+^{[4, 2]}$):
     proof that the tensor has exact count `3` of nonnegative $Z_1$-eigenpairs
     (`Papers.arxiv_2207_07772.CubicTensor.ncard_nonnegZEigenpairs_example1Tensor`), four-digit
     rounding bounds for the eigenpair near $([0.1874, 0.8126]^T, 0.7923)$, four-digit
     verification of the ratio intervals $[\underline{\lambda}, \overline{\lambda}]$ at
     $[0.19, 0.81]^T$, $[0.187, 0.813]^T$, and $[0.1875, 0.8125]^T$, and proof that neither
     `0.7923` nor the exact eigenvalue lies in any of these intervals
     (`Papers.arxiv_2207_07772.CubicTensor.approx_notMem_ratio_Icc_example1`,
     `Papers.arxiv_2207_07772.CubicTensor.example1Eigenval_notMem_ratio_Icc_example1`).
   - **Example 2** (`Papers.arxiv_2207_07772.CubicTensor.example2Tensor` in $\mathbb{R}_+^{[3, 3]}$):
     verification of the boundary eigenpair $([1, 0, 0]^T, 0)$
     (`Papers.arxiv_2207_07772.CubicTensor.isNonnegZEigenpair_example2`), exact $4 \times 4$
     matrix entries of $\mathbf{Jf}(\mathbf{x}_*, \lambda_*)$ with determinant `1`
     (`Papers.arxiv_2207_07772.CubicTensor.reindex_zJacobian_example2`,
     `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_example2`), and singularity of
     $\lambda_* I - T(\mathbf{x}_*)$
     (`Papers.arxiv_2207_07772.CubicTensor.not_isUnit_det_sub_contractJacobian_example2`).
4. **Local quadratic convergence and PNI–MPNI comparison (Section 2, Theorem 1)**:
   - Complete proof of the local quadratic step bound for original Newton's method on
     $\mathbf{f}(\mathbf{x}, \lambda) = 0$
     (`Papers.arxiv_2207_07772.CubicTensor.exists_newtonStepZ_quadratic_bound`), step-by-step
     $\ell_1$ dominance of MPNI over original Newton
     (`Papers.arxiv_2207_07772.CubicTensor.pairL1Norm_mpniStep_sub_le_newtonStepZ`), local
     quadratic convergence of MPNI
     (`Papers.arxiv_2207_07772.CubicTensor.mpni_local_quadratic_convergence`,
     `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq_local_quadratic_convergence`), exact
     coincidence of PNI and MPNI under the three favorable assumptions
     (`Papers.arxiv_2207_07772.CubicTensor.pniSeq_eq_mpniSeq_of_favorable`), and concrete
     algorithmic convergence witnesses on both Example 2 and Example 1.

## Section-to-Module Mapping

| Source location (`main.tex`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1, Definition 1 (`eq: NEP`, lines 63–90) | Tensors, $Z_1$/$Z_2$-eigenpairs, norm scaling equivalence | `Papers/arxiv_2207_07772/Defs.lean` | `Papers.arxiv_2207_07772.CubicTensor.IsNonneg`, `Papers.arxiv_2207_07772.CubicTensor.IsZ1Eigenpair`, `Papers.arxiv_2207_07772.CubicTensor.IsZ2Eigenpair`, `Papers.arxiv_2207_07772.CubicTensor.isZ1Eigenpair_iff_isZ2Eigenpair` |
| §1 (line 93) | Positivity of nonnegative $Z$-eigenpairs for irreducible tensors | `Papers/arxiv_2207_07772/Defs.lean` | `Papers.arxiv_2207_07772.CubicTensor.IsIrreducible`, `Papers.arxiv_2207_07772.CubicTensor.IsNonnegZEigenpair.pos_of_isIrreducible` |
| §2, Eqs. (2)–(3) (`eq:Fx`, `eq: graF`, lines 104–128) | Nonlinear map $\mathbf{f}$, contraction Jacobian $T(\mathbf{x})$, bordered Jacobian $\mathbf{Jf}$ | `Papers/arxiv_2207_07772/Defs.lean` | `Papers.arxiv_2207_07772.CubicTensor.zEigenpairMap`, `Papers.arxiv_2207_07772.CubicTensor.contractJacobian`, `Papers.arxiv_2207_07772.CubicTensor.deriv_vecContract_update`, `Papers.arxiv_2207_07772.CubicTensor.contractJacobian_mulVec_self`, `Papers.arxiv_2207_07772.CubicTensor.zJacobian` |
| §2, Eqs. (4)–(9) (`eq:step1`–`vw`, lines 130–184) | Bordered Newton step, Schur determinant identity, closed-form updates | `Papers/arxiv_2207_07772/Iterations.lean` | `Papers.arxiv_2207_07772.CubicTensor.newtonStepZ`, `Papers.arxiv_2207_07772.CubicTensor.det_zJacobian_eq_neg_mul`, `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero`, `Papers.arxiv_2207_07772.CubicTensor.newtonStepZ_eq_closedForm` |
| §2, Eqs. (10)–(13), Alg. 1 (`alg:MNI`, lines 185–296) | Componentwise ratio bounds, MNI, and PNI | `Papers/arxiv_2207_07772/Defs.lean`, `Papers/arxiv_2207_07772/Iterations.lean` | `Papers.arxiv_2207_07772.CubicTensor.minVecRatio`, `Papers.arxiv_2207_07772.CubicTensor.maxVecRatio`, `Papers.arxiv_2207_07772.CubicTensor.bllxMinRatio`, `Papers.arxiv_2207_07772.CubicTensor.bllxMaxRatio`, `Papers.arxiv_2207_07772.CubicTensor.mniVecStep`, `Papers.arxiv_2207_07772.CubicTensor.mniVecStep_pos`, `Papers.arxiv_2207_07772.CubicTensor.pniStep`, `Papers.arxiv_2207_07772.CubicTensor.pniSeq` |
| §2, Examples 1–2 (`ex3`, `ex2`, lines 298–336) | Ratio-interval counterexample in $\mathbb{R}_+^{[4,2]}$ and singular-block example in $\mathbb{R}_+^{[3,3]}$ | `Papers/arxiv_2207_07772/Examples.lean` | `Papers.arxiv_2207_07772.CubicTensor.example1Tensor`, `Papers.arxiv_2207_07772.CubicTensor.ncard_nonnegZEigenpairs_example1Tensor`, `Papers.arxiv_2207_07772.CubicTensor.example1Eigenval_notMem_ratio_Icc_example1`, `Papers.arxiv_2207_07772.CubicTensor.example2Tensor`, `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_example2`, `Papers.arxiv_2207_07772.CubicTensor.not_isUnit_det_sub_contractJacobian_example2` |
| §2, Alg. 2 (`alg:MPNI`, lines 340–385) | Simplex positive-part projection, MPNI, degree-$(n - 1)$ determinant polynomial, shift nonsingularity | `Papers/arxiv_2207_07772/Defs.lean`, `Papers/arxiv_2207_07772/Iterations.lean` | `Papers.arxiv_2207_07772.CubicTensor.simplexPosProj`, `Papers.arxiv_2207_07772.CubicTensor.l1Norm_simplexPosProj_sub_le`, `Papers.arxiv_2207_07772.CubicTensor.mpniStep`, `Papers.arxiv_2207_07772.CubicTensor.mpniSeq`, `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq`, `Papers.arxiv_2207_07772.CubicTensor.zJacobianDetPoly`, `Papers.arxiv_2207_07772.CubicTensor.degree_zJacobianDetPoly`, `Papers.arxiv_2207_07772.CubicTensor.exists_pos_forall_isUnit_det_zJacobian_add` |
| §2, Theorem 1 (`quadratic`, lines 387–475) | Local quadratic convergence of MPNI, step-by-step accuracy comparison, and PNI–MPNI equivalence | `Papers/arxiv_2207_07772/Convergence.lean`, `Papers/arxiv_2207_07772/Iterations.lean` | `Papers.arxiv_2207_07772.CubicTensor.exists_newtonStepZ_quadratic_bound`, `Papers.arxiv_2207_07772.CubicTensor.pairL1Norm_mpniStep_sub_le_newtonStepZ`, `Papers.arxiv_2207_07772.CubicTensor.mpni_local_quadratic_convergence`, `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq_local_quadratic_convergence`, `Papers.arxiv_2207_07772.CubicTensor.pniSeq_eq_mpniSeq_of_favorable` |
