# Formalization of `arxiv-2206.05865`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential operators*
- **Author(s)**: Evan Randles, Laurent Saloff-Coste
- **Copyright**: Copyright © 2023 Evan Randles, Laurent Saloff-Coste (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05865 (`arXiv:2206.05865v1`); DOI: https://doi.org/10.1016/j.jde.2023.03.011; Journal of Differential Equations (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `InHomOnDiagEst_ArXiv.tex` (`arXiv:2206.05865`). All results are proved in Lean 4 inside `namespace Papers.arxiv_2206_05865` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no axiomatized external theorems.

Five minor source discrepancies (repairable display typos and a complex-perturbation edge case in Theorem 4.1 Item 1) are accompanied by formal counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes) for details. The six PDF figures in `arXiv:2206.05865` (`IntroPhi.pdf`, `IntroAttractor.pdf`, `PhiHat.pdf`, `PsiHat.pdf`, `ExampleLogLog.pdf`, `NonExampleLogLog.pdf`) are illustrative numerical plots of the concrete examples formalized in Sections 3 and 5.

## Module Map

| Module | Paper Coverage |
| --- | --- |
| `Papers/arxiv_2206_05865.lean` | Public umbrella re-exporting all 12 submodules |
| `Papers/arxiv_2206_05865/Defs.lean` | Core definitions: one-parameter groups `t^E`, contracting/non-expanding generators, positive homogeneous and nondegenerate multivariate homogeneous functions, subhomogeneity, measure-preserving shear map `T`, heat kernel `H_P^t(x)`, and on-diagonal function `φ(t) = H_P^t(0)` |
| `Papers/arxiv_2206_05865/Homogeneous.lean` | Section 2: Propositions 2.2, 2.3 (`prop:PosHomChar`), 2.5 (`prop:HomOrder`), 2.7 (`prop:NMHChar`), 2.9 (`prop:CompIsPosHom`), and Lemma 2.6 (`lem:ExpIntegrability`) |
| `Papers/arxiv_2206_05865/HomogeneousExamples.lean` | Section 2 examples (Examples 1–6): `‖ξ‖^α`, semi-elliptic polynomials (`eq:SemiElliptic`) and concrete examples, `ζ^α`, canonical and general multivariate homogeneous maps (`ex:CanonicalNMH`, `ex:AGeneralQ`), and Example 6 (`P ∘ Q`, see Note 1) |
| `Papers/arxiv_2206_05865/TechnicalEstimates.lean` | Appendix A & Section 4 technical tools: Lemmas A.1–A.6 (`lem:GroupEstForP`, `lem:SumEst`, `lem:EasySumEst`, `lem:CompareEst`), Lemma 3.3 (`lem:P2P1Estimates`), Lemma 4.2 (`lem:RTildeNice`), and Proposition 4.3 (`prop:RTildeVeryNice`) |
| `Papers/arxiv_2206_05865/OnDiagonal.lean` | Section 3: Theorem 3.1 (`thm:OnDiagonal`), Remark 1 (`rmk:OrderTrace`), Proposition 3.2 (inside Example 8, `ex:CanonicalNMHFollowUp`), Theorem 3.4 (`thm:TrueAsymptotic`), and Examples 7 and 9 (`ex:OnDiagonalMotivatingExample`, `ex:OnDiagonalMotivatingExampleTrueAsymptotics`) |
| `Papers/arxiv_2206_05865/NonHypoelliptic.lean` | Section 6: Distribution-level non-hypoellipticity of `Λ̃` (`¬ Distribution.IsHypoellipticOp widetildeLambda`) via an explicit Weierstrass-lacunary null distribution, plus the fourth-derivative Hörmander ratio `384` (see Note 5) |
| `Papers/arxiv_2206_05865/Perturbation.lean` | Section 4 & Section 6: Theorem 4.1 (`thm:Perturbation`, including Note 2 counterexample and sharp repairs), Examples 10, 11, 12 (`ex:PerturbByLaplace`), 13 (`ex:R1R2Details`), 14 (`ex:PerturbByLaplaceFollowUp`), Proposition 4.4 (`prop:CanonicalPerturbation`), Corollary 4.5 (`cor:LaplaceCompareSemiElliptic`), and the combined Proposition 6.1 (`prop61_widetildeLambda`) |
| `Papers/arxiv_2206_05865/ConvolutionBasics.lean` | Section 5 preliminaries: lattice convolution powers `φ^{(n)}`, Fourier transform `φ̂`, shifted-torus Fourier inversion (`eq:ConvolutionFTRepresentation`), and `latSupNorm` |
| `Papers/arxiv_2206_05865/LocalLimit.lean` | Section 5 main theorems: Lemma 5.3 (`lem:RTildeExponentLimit`), Lemma 5.4 (`lem:CompactSetFromIntegrability`), Theorem 5.1 (`thm:LLT`), and Corollary 5.2 (`cor:ConvSupNorm`) |
| `Papers/arxiv_2206_05865/ConcreteSymbols.lean` | Concrete 2D symbol estimates (`‖ξ‖⁹ = o(P)`, monomial bounds `2a + b > 8`) and the introductory function `φ` (exact Fourier transform, unique maximum on `𝕋²`, and Note 3) |
| `Papers/arxiv_2206_05865/ConcreteTaylor.lean` | Degree-8 Taylor and Big-O bounds for `φ` and `ψ`, establishing `log(φ̂) + P/100 = o(P/100)` |
| `Papers/arxiv_2206_05865/ConcreteExamples.lean` | Section 5 concrete examples: Example 15 (`φ` LLT and supremum-norm limit), Example 16 (`ψ`, exact Fourier transform, Note 4, remainder decomposition `R = R₁ + R₂`), Proposition 5.5 (`prop:PsiNotAsymptitic`), and Lemma 5.6 (`lem:PsiNotAymptotic`) |

## Key Formalized Results

All declarations live in `namespace Papers.arxiv_2206_05865`:

- **Section 2 (Homogeneous Functions)**:
  - Proposition 2.2: `IsContracting.trace_pos`, `IsNonExpanding.trace_nonneg`
  - Proposition 2.3 (`prop:PosHomChar`): `posHomChar`
  - Proposition 2.5 (`prop:HomOrder`): `isCompact_symSubgroup`, `homOrder_eq_trace`, `homOrder_pos`
  - Lemma 2.6 (`lem:ExpIntegrability`): `integrable_exp_neg_mul`
  - Proposition 2.7 (`prop:NMHChar`): `nmhChar`
  - Proposition 2.9 (`prop:CompIsPosHom`): `comp_nmh`, `comp_neg_nmh`
- **Section 3 (On-Diagonal Asymptotics)**:
  - Theorem 3.1 (`thm:OnDiagonal`): `thm_onDiagonal`, `thm_onDiagonal_trace`
  - Proposition 3.2 (inside Example 8, `ex:CanonicalNMHFollowUp`): `prop34_canonicalNMH_onDiagonal`
  - Lemma 3.3 (`lem:P2P1Estimates`): `p2p1_smallTime_est`, `p2p1_largeTime_est`, `p2p1Estimates`
  - Theorem 3.4 (`thm:TrueAsymptotic`): `thm_trueAsymptotic_zero`, `thm_trueAsymptotic_atTop`, `thm_trueAsymptotic`
  - Examples 7 & 9: `example33_onDiagonal`, `example37_trueAsymptotic`, `motivatingP_onDiagonal`, `motivatingP_trueAsymptotic_zero`, `motivatingP_trueAsymptotic_atTop`
- **Section 4 (Perturbation Theory)**:
  - Theorem 4.1 (`thm:Perturbation`): `integrable_perturbed_heatKernel_integrand`, `thm_perturbation_uniform`, `thm_perturbation_onDiagonal_eventually`, `thm_perturbation_onDiagonal_real`, `thm_perturbation_trueAsymptotic`
  - Lemma 4.2 (`lem:RTildeNice`): `isLittleO_shearMap_iff`, `isSubhomogeneous_of_isLittleO`
  - Proposition 4.3 (`prop:RTildeVeryNice`): `rTildeVeryNice_tfae`
  - Proposition 4.4 (`prop:CanonicalPerturbation`): `prop49_canonicalPerturbation`
  - Corollary 4.5 (`cor:LaplaceCompareSemiElliptic`): `cor410_laplaceCompareSemiElliptic`, `cor410_motivatingP`
  - Examples 10–13: `example43_*`, `example44_*`, `example45_*`, `example47_R1_isLittleO`, `example47_R2_not_isLittleO`
- **Section 5 (Convolution Powers on `ℤ^d`)**:
  - Theorem 5.1 (`thm:LLT`): `thm_LLT`, `thm_LLT_of_log`
  - Corollary 5.2 (`cor:ConvSupNorm`): `cor_convSupNorm_asymp`, `cor_convSupNorm_trueAsymptotic`
  - Lemma 5.3 (`lem:RTildeExponentLimit`): `lem_rTildeExponentLimit`, `lem_rTildeExponentLimit_of_isLittleO`
  - Lemma 5.4 (`lem:CompactSetFromIntegrability`): `lem_compactSetFromIntegrability`
  - Example 15 (`φ`): `fourierTransform_introPhi`, `introPhi_fourierTransform_unique_max`, `introPhi_gamma_isLittleO`, `example55_LLT`, `example55_supNorm_asymp`, `example55_supNorm_limit`
  - Example 16 (`ψ`), Proposition 5.5, Lemma 5.6: `fourierTransform_introPsi`, `introPsi_fourierTransform_unique_max`, `introPsiR2_isLittleO`, `introPsiR1_tilde_tendsto_atBot`, `not_introPsiRem_isLittleO`, `prop58_psiNotAsymptotic`, `lem57_psiNotAsymptotic`
- **Section 6 (Discussion / Dual Non-Hypoelliptic Operator)**:
  - Proposition 6.1: `not_isHypoellipticOp_widetildeLambda`, `tendsto_iteratedDeriv_zeta_widetildeP_div`, `prop61_widetildeLambda`
- **Appendix A (Technical Estimates)**:
  - Lemmas A.1–A.6: `groupEstForP`, `sumEst`, `easySumEst`, `compareEst`, `isSubhomogeneous_errInfty`, `exists_approx_homogeneous_nhd`

## Formalization Notes

Source file: `InHomOnDiagEst_ArXiv.tex` (`arXiv:2206.05865`).
All counterexamples and repaired theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2206_05865`.

### 1. Example 6 — Sign of `P(ξ₁, ξ₂) = ξ₁⁵ + ξ₂²` (`InHomOnDiagEst_ArXiv.tex:605`)

- **Compiled statement**: Example 6 states that `P(ξ₁, ξ₂) = ξ₁⁵ + ξ₂²` is a positive homogeneous function on `ℝ²`.
- **Discrepancy**: Because the exponent `5` is odd, `P(-1, 0) = -1 < 0`, so `P` is not positive-definite on `ℝ²` and therefore is not positive homogeneous.
  - Formal counterexample: `Papers.arxiv_2206_05865.not_isPositiveHomogeneous_ex215_literal` (`Papers/arxiv_2206_05865/HomogeneousExamples.lean`).
- **Repair**: Replacing `ξ₁⁵` with `|ξ₁|⁵` gives a positive homogeneous function `P_abs(ξ₁, ξ₂) = |ξ₁|⁵ + ξ₂²` (`isPositiveHomogeneous_ex215_abs`) that agrees identically with `P` on the image of `Q(ζ) = (ζ₁² + ζ₂⁴, (ζ₁ + ζ₃³)⁵)` because `ζ₁² + ζ₂⁴ ≥ 0` (`comp_ex215_literal_eq_abs`). Applying Proposition 2.9 yields the exact composition `(ζ₁² + ζ₂⁴)⁵ + (ζ₁ + ζ₃³)¹⁰`, its positive homogeneity, exponent `diag(1/10, 1/20, 1/30)`, and homogeneous order `11/60` (`example215_comp_posHom`).

### 2. Theorem 4.1 Item 1 (`thm:Perturbation`) — Complex Perturbations at `t = 1` (`InHomOnDiagEst_ArXiv.tex:932–935`)

- **Compiled statement**: For a continuous complex-valued perturbation `R : ℝ^d → ℂ` with `R(ξ) = o(P(ξ))` as `ξ → 0` and `Re(R(ξ)) ≥ 0`, Theorem 4.1 Item 1 asserts `|H_{P+R}^t(0)| ≍ t^{-μ_∞}` for all `t ≥ 1`.
- **Discrepancy**: Although the uniform perturbation estimate `H_{P+R}^t(x) = H_P^t(x) + o(t^{-μ_∞})` (`thm_perturbation_uniform`) implies `|H_{P+R}^t(0)| ≍ t^{-μ_∞}` for all sufficiently large `t ≥ t₀`, a general complex-valued perturbation with `Re(R) = 0` and `R = o(P)` can cause `H_{P+R}^t(0)` to vanish at `t = 1`, violating a positive lower bound `C t^{-μ_∞} ≤ |H_{P+R}^t(0)|` on all of `[1, ∞)`.
  - Formal counterexample: `Papers.arxiv_2206_05865.thm_perturbation_complex_vanishes_at_one` (`Papers/arxiv_2206_05865/Perturbation.lean`), constructing a continuous purely imaginary perturbation `R` on `ℝ²` for `P(η, ζ) = (η + ζ²)² + η⁴` with `Re(R) = 0`, `R = o(P)` at `0`, and `H_{P+R}^1(0) = 0`.
- **Repair**: Both sharp versions are formalized in `Papers/arxiv_2206_05865/Perturbation.lean`:
  1. For any complex-valued continuous `R` with `Re(R) ≥ 0` and `R = o(P)`, there exists `t₀ ≥ 1` such that `|H_{P+R}^t(0)| ≍ t^{-μ_∞}` on `[t₀, ∞)` (`thm_perturbation_onDiagonal_eventually`).
  2. For any real-valued continuous `R ≥ 0` with `R = o(P)` (which covers all examples in Section 4), `H_{P+R}^t(0) > 0` for all `t > 0`, so `H_{P+R}^t(0) ≍ t^{-μ_∞}` holds on all of `[1, ∞)` (`thm_perturbation_onDiagonal_real`).

### 3. Introductory Example (Equation (3), `eq:IntroPhi`) — Two Missing Symbols in `φ` (`InHomOnDiagEst_ArXiv.tex:137, 159`)

- **Compiled statement**: In the piecewise definition of `φ = (3840000)⁻¹ (φ₁/12 + φ₂/8 + φ₃/3)` (Equation (3)), `φ₁(∓(3, 0))` is printed as `72000 ± 9024` (missing the imaginary unit `i`) and `φ₃((±3, ±2))` is printed as `1128 i` (missing the sign `±`).
- **Discrepancy**: For the literal printed function `introPhiLiteral`, `φ̂_literal(0, 0) = 1 + (47/120000) i ≠ 1`, violating the claimed normalization `φ̂(0, 0) = 1` and the real-valued Fourier transform formula in Example 15.
  - Formal counterexample: `Papers.arxiv_2206_05865.fourierTransform_introPhiLiteral_zero_ne_one` (`Papers/arxiv_2206_05865/ConcreteSymbols.lean`).
- **Repair**: Restoring `72000 ± 9024 i` at `∓(3, 0)` and `± 1128 i` at `(±3, ±2)` defines `introPhi`, whose Fourier transform matches the exact real-valued trigonometric formula of Example 15 (`fourierTransform_introPhi`), has unique maximum `1` at `0` on `𝕋²` (`introPhi_fourierTransform_unique_max`), satisfies `log(φ̂) + P/100 = o(P/100)` (`introPhi_gamma_isLittleO`), and yields the local limit theorem and supremum-norm asymptotics (`example55_LLT`, `example55_supNorm_asymp`, `example55_supNorm_limit`).

### 4. Example 16 — Omitted Terms in Displayed Formula for `ψ̂(ξ)` (`InHomOnDiagEst_ArXiv.tex:1624`)

- **Compiled statement**: For the finitely supported function `ψ` defined at `InHomOnDiagEst_ArXiv.tex:1591–1621`, the displayed formula at line 1624 writes `ψ̂(ξ) = (1/100)(100 - (sin η + 4 sin²(ζ/2))² - (1/6) sin⁶ ζ)` and asserts that `|ψ̂|` attains its maximum `1` on `𝕋²` uniquely at `(0, 0)`.
- **Discrepancy**: The displayed formula omits the two terms `-(797/600) sin⁴(η) - 10 sin⁶(η/2)` coming from the `±(3, 0)` and `±(4, 0)` coefficients of `ψ₁`. At `(π, 0) ∈ 𝕋² \ {0}`, the literal printed expression `psiHatLiteral` equals `1` (violating unique maximization at `0`), whereas the actual Fourier transform of `ψ` evaluates to `9/10`.
  - Formal counterexamples: `Papers.arxiv_2206_05865.fourierTransform_introPsi_ne_psiHatLiteral` and `Papers.arxiv_2206_05865.psiHatLiteral_pi_zero_eq_one` (`Papers/arxiv_2206_05865/ConcreteExamples.lean`).
- **Repair**: The exact Fourier transform of the printed `ψ` is `psiHatReal(η, ζ) = (1/100)(100 - (sin η + 4 sin²(ζ/2))² - (797/600) sin⁴ η - 10 sin⁶(η/2) - (1/6) sin⁶ ζ)` (`fourierTransform_introPsi`), which attains its maximum `1` uniquely at `(0, 0)` on `𝕋²` (`introPsi_fourierTransform_unique_max`), reproduces the exact Taylor expansion `eq:RBadDecomposition` (`introPsiR2_isLittleO`), and yields Proposition 5.5 and Lemma 5.6 (`prop58_psiNotAsymptotic`, `lem57_psiNotAsymptotic`).

### 5. Proposition 6.1 Proof — Fourth Derivative Display for `P̃` (`InHomOnDiagEst_ArXiv.tex:1771`)

- **Compiled statement**: In the proof of Proposition 6.1, line 1771 displays `∂_ζ⁴ P̃(η, ζ) = 384 ζ⁴ - 1152 ζ²(η - ζ²) + 144(ζ - ζ²)²`.
- **Discrepancy**: The third term has `ζ` in place of `η`; at `(η, ζ) = (0, 2)`, the true derivative is `384·16 - 1152·4·(-4) + 144·16 = 26880`, whereas the printed expression evaluates to `25152`.
  - Formal counterexample: `Papers.arxiv_2206_05865.iteratedDeriv_zeta_widetildeP_source_erratum` (`Papers/arxiv_2206_05865/NonHypoelliptic.lean`).
- **Repair**: The exact derivative `∂_ζ⁴ P̃(η, ζ) = 384 ζ⁴ - 1152 ζ²(η - ζ²) + 144(η - ζ²)²` is proved in `iteratedDeriv_zeta_widetildeP`; along the parabola `η = ζ²`, the third term vanishes identically, yielding the claimed Hörmander ratio `384` (`iteratedDeriv_zeta_widetildeP_parabola_div`, `tendsto_iteratedDeriv_zeta_widetildeP_div`) and the non-hypoellipticity of `Λ̃` (`not_isHypoellipticOp_widetildeLambda`, `prop61_widetildeLambda`).
