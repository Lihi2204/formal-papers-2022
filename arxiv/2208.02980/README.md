# A Fock Space Approach to the Theory of Strictly Positive Kernels (`arXiv:2208.02980v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michio Seto, *An unbounded approach to the theory of kernel functions*
(arXiv metadata title: *A Fock space approach to the theory of strictly positive kernels*,
`arXiv:2208.02980v2`, revising `v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Fock space approach to the theory of strictly positive kernels* (compiled TeX title:
  *An unbounded approach to the theory of kernel functions*)
- **Author(s)**: Michio Seto
- **Copyright**: Copyright © 2022 Michio Seto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02980 (`arXiv:2208.02980v2`, updated 2022-09-26; `v1`
  posted 2022-08-05); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All five sections of `arXiv:2208.02980v2` are formalized inside `namespace Papers.arxiv_2208_02980`
on canonical reproducing kernel Hilbert spaces (`RKHS`, `Matrix.PosSemidef.KolmogorovSpace`),
positive-semidefinite and strictly positive-definite kernels (`Matrix.PosSemidef`,
`Matrix.IsStrictlyPosDef`), conditionally negative-definite kernels and Schoenberg's generator
theorem (`TauCeti.IsConditionallyNegDef`), power-series and Drury–Arveson kernels
(`TauCeti.powerSeriesKernel`, `TauCeti.druryArvesonKernel`), pseudo-hyperbolic distance
(`TauCeti.pseudoHyperbolicExpr`), Hilbert tensor products (`UniformSpace.Completion`),
$\ell^2$-direct sums (`lp`), and unbounded linear operators (`LinearPMap`):

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (Preliminaries) | `Papers.arxiv_2208_02980.Defs` | `posSemidef_of_rkhs`, `posSemidef_inner_swap`, `isStrictlyPosDef_of_rkhs_linearIndependent`, `IsFinitelySeparated`, `summable_powerSeriesKernel`, `exists_linearFunctional_injective` |
| Section 2 (Fock space and $\varphi(\mathcal{H}_k)$) | `Papers.arxiv_2208_02980.FockRKHS` | `KernelRKHS`, `TensorPower`, `HilbertTensorPower`, `diagMap`, `DiagRKHS`, `diagProjection`, `inner_diagProjection`, `mulDiag`, `mulDiag_diagProjection`, `tensorMulCLM`, `mulDiagTensor`, `mulDiagTensor_diagProjection`, `FockSpace`, `gammaCLM`, `isClosed_ker_gammaCLM` (`prop:3-1`), `PhiRKHS`, `kernel_phiRKHS`, `constOnePhiRKHS`, `fockTrunc`, `tendsto_fockTrunc` |
| Section 3 (Main results: Lemma 3.1, Theorem 3.3, Lemma 3.4, Theorem 3.5) | `Papers.arxiv_2208_02980.StrictPositivity` | `multOp`, `dense_multOp_domain`, `adjoint_multOp_kerFun`, `dense_adjoint_multOp_domain`, `isClosed_adjoint_multOp`, `isClosable_multOp` (`lem:3-1`), `isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated` (`thm:3-1`), `isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun` (`lem:3-2`), `isStrictlyPosDef_exp_mul_inner`, `isStrictlyPosDef_exp_neg_mul_norm_sq` (`thm:3-2`), `strictPositivity_nonvacuity_witness` |
| Section 4 (Examples: Gaussian, Drury–Arveson, pseudo-hyperbolic, free group word metric) | `Papers.arxiv_2208_02980.Examples` | `isStrictlyPosDef_gaussian`, `isStrictlyPosDef_druryArveson`, `isConditionallyNegDef_pseudoHyperbolicExpr_sq`, `posSemidef_exp_neg_mul_pseudoHyperbolicExpr_sq`, `posSemidef_pseudoHyperbolicAuxKernel`, `isStrictlyPosDef_exp_neg_mul_pseudoHyperbolicExpr_sq`, `norm_sq_haagerupEmbedding_sub`, `posSemidef_exp_neg_mul_wordDist`, `isStrictlyPosDef_exp_neg_mul_wordDist` |
| Section 5 (Universality: Theorem 5.1, Corollary 5.2) | `Papers.arxiv_2208_02980.Universality` | `fockFinSupp`, `gammaFinSuppAlgebra`, `gammaFinSuppSubalgebra`, `fockPolySubalgebra`, `gammaFinSuppSubalgebra_topologicalClosure_eq_top`, `universal_approximation_exp_kernel` (`thm:5-1`), `universal_approximation_exp_kernel_norm`, `universal_approximation_gaussian_rn` (`cor:5-1`), `universal_approximation_gaussian_rn_norm` |

## Formalization Notes

None.
