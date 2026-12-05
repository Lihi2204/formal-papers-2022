# Cryptanalysis of Three Quantum Money Schemes (`arXiv:2205.10488`)

This directory contains a complete Lean 4 formalization of the mathematical definitions,
lemmas, facts, propositions, theorems, and worked example in *Cryptanalysis of Three Quantum
Money Schemes* by Andriyan Bilyk, Javad Doliskani, and Zhiyong Gong (`arXiv:2205.10488`). Every
result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Cryptanalysis of Three Quantum Money Schemes*
- **Author(s)**: Andriyan Bilyk, Javad Doliskani, Zhiyong Gong
- **Copyright**: Copyright © 2022 Andriyan Bilyk, Javad Doliskani, Zhiyong Gong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10488 (`arXiv:2205.10488`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2205_10488` and are re-exported by
`Papers/arxiv_2205_10488.lean`:

| Module | Scope (`main.tex`) |
| :--- | :--- |
| `Papers.arxiv_2205_10488.Preliminaries` | Section 2 (`main.tex:215-237`): pure-state trace norm, Kronecker trace-norm subadditivity, product qubit states, `𝔽₂ⁿ` dot products, character sums, `n`-qubit Hadamard matrix. |
| `Papers.arxiv_2205_10488.HiddenSubspace` | Section 3.1–3.2 (`main.tex:244-348`): hidden-subspace quantum money verification, Zariski cotangent/tangent spaces on `TauCeti.AlgebraicGeometry`, Facts 3.3–3.5, Jacobian characterization (`equ:tang-spc`), polynomial ideals over `𝔽₂`. |
| `Papers.arxiv_2205_10488.HiddenSubspaceAttack` | Section 3.1 & 3.3 (`main.tex:276-380`): Lemma 3.1 (polynomial-oracle recovery), Proposition 3.6 (`prp:tang-intrs`), and separation witnesses between `I_{d, Y}`, pointwise vanishing, and multilinear vanishing over `𝔽₂`. |
| `Papers.arxiv_2205_10488.HiddenSubspaceExample` | Section 3.4 (`main.tex:382-469`): complete verification of the `n = 8, m = 9` hidden-subspace cryptanalysis example (`p₁, …, p₉`, `x`, Jacobian `J(x)`, and `ker J(x) = A`). |
| `Papers.arxiv_2205_10488.MultivariateHash` | Section 4 (`main.tex:476-567`): quadratic hash mini-scheme, Fact 4.1 (`span{|⚡_y⟩} = span{|φ_r⟩}`), exact/approximate attack amplitude equations (`equ:0-y-bolt`, `equ:0-y-bolt-1`), uncomputation fidelity bounds, repetition probability, and a balanced non-degenerate witness. |
| `Papers.arxiv_2205_10488.BrandtHecke` | Section 5.1–5.2 (`main.tex:574-715`): quaternion fractional ideals and right-class equivalence on `Cslib.BpInfinity`, formal Hecke operators on `ℂ⟦q⟧` (`equ:hecke-rec`, `equ:eigenform-coeff`), Petersson inner product, and `BrandtHeckeModule`. |
| `Papers.arxiv_2205_10488.QuaternionReduction` | Section 5.3 (`main.tex:715-834`): Eichler theta equivariance (`thm:eichler-basis`), Lemma 5.2 (`lem:eigen-coeff`), linear system reduction (`equ:eigen-equ-lin`, `equ:lin-sys`), level-11 Brandt–Hecke witness, `s`-gate preparation circuit on `Cslib.Quantum.Circuit`, and Main Theorem (`prb:init-state`). |

## Upstream Carriers Reused

- `CslibFrontier.Foundations.Quantum.DensityMatrix`, `.Pure`, `.FidelityTraceDistance`,
  `.TraceDistanceDataProcessing`, and `.Measurement` (`Cslib.Quantum.pureState`, `traceDistance`,
  `IsDensityMatrix`, `Matrix.traceNorm`, `ket`, `measureProb`).
- `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Gate`, `PlacedGate`,
  `Circuit`, `Circuit.eval`, `Circuit.run`).
- `CslibFrontier.Foundations.Algebra.Quaternion.BpInfinity` (`Cslib.BpInfinity`).
- `TauCeti.AlgebraicGeometry.TangentSpace.Affine` (`TauCeti.AlgebraicGeometry.ZariskiCotangentSpace`,
  `ZariskiTangentSpace`, `affineSpaceCotangentEquiv`).
- `Mathlib` (`MvPolynomial`, `MvPolynomial.pderiv`, `PowerSeries`, `EuclideanSpace`, `ZMod`,
  `Matrix.kronecker`, `Matrix.unitaryGroup`, `Ideal`, `Submodule`).

## Correspondence with Source Paper (`arXiv:2205.10488`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2205_10488` |
| :--- | :--- |
| Section 2 pure-state trace norm (`main.tex:223`) | `traceNorm_pureState_sub`, `traceDistance_pureState` |
| Section 2 tensor trace-norm subadditivity (`main.tex:225`) | `traceNorm_kronecker`, `traceNorm_kronecker_sub_le`, `traceDistance_kronecker_le`, `traceNorm_productQubitState_sub_le` |
| Section 3.1 subspace verification (`main.tex:252-262`) | `orthComp`, `subspaceState`, `subspaceOracle`, `subspaceProj`, `verificationOp`, `verificationOp_eq_pureState`, `verificationOp_acceptProb` |
| Lemma 3.1 (`\label{lem:poly-orac}`, `main.tex:277-280`) & Problem `prb:hidden-subsp` (`main.tex:282-285`) | `one_sub_card_div_pow_ge_rpow`, `lemma_poly_orac_general`, `lemma_poly_orac_ideal`, `lemma_poly_orac_pointwise`, `lemma_poly_orac_multilinear` |
| Fact 3.3 (`\label{fct:tang-incl}`, `main.tex:294-299`) | `cotangentPullback_surjective`, `tangentInclusion`, `fact_tang_incl` |
| Fact 3.4 (`\label{fct:tang-int}`, `main.tex:300-303`) | `fact_tang_int` |
| Equation `equ:tang-spc` (`main.tex:322-326`) | `jacobianMatrix`, `taylor_sub_mem_ker_sq`, `affineTangentSpaceEquivKerJacobian` |
| Fact 3.5 (`\label{fct:tang-lin}`, `main.tex:327-330`) | `fact_tang_lin`, `fact_tang_lin_homogeneous` |
| Proposition 3.6 (`\label{prp:tang-intrs}`, `main.tex:350-369`) | `tangentLinearMap`, `tangentLinearMapSub_surjective`, `claim_half_vanish_linear`, `subspace_le_ker_jacobianMatrix`, `prop_tang_intrs`, `ker_jacobianMatrix_eq_iff`, `prop_tang_intrs_exp_bound` |
| Section 3.4 `n = 8, m = 9` example (`main.tex:382-469`) | `exampleGenMatrix`, `exampleSubspace`, `examplePolys`, `examplePolys_mem_idealDegreeLe`, `examplePoint_mem_exampleSubspace`, `jacobianMatrix_examplePolys_eq`, `ker_jacobianMatrix_examplePolys_eq` |
| Section 4.1 quadratic hash & mini-bolts (`main.tex:486-507`) | `IsUpperTriangular`, `quadHash`, `IsNonAffine`, `IsNonAffineMultiCollision`, `miniBolt`, `phaseState`, `orthonormal_miniBolt` |
| Fact 4.1 (`main.tex:503-507`) | `phaseState_eq_sum_miniBolt`, `sum_f2Sign_phaseState_eq`, `fact_span_miniBolt_eq_span_phaseState`, `finrank_boltSpan_eq_pow_of_surjective` |
| Cited Theorem (`\label{thm:cmpt-r}`, `main.tex:509-512`) & Section 4.2 cryptanalysis (`equ:0-y-bolt`, `equ:0-y-bolt-1`, `main.tex:517-567`) | `sum_phaseState_orth_eq`, `sum_phaseState_orth_eq_zeroOrYState`, `hashEvalUnitary_mem_unitaryGroup`, `hashEvalState_zeroOrYState`, `measureProb_secondRegister_eq`, `postMeasure_secondRegister_eq_miniBolt`, `attack_step4_exact_of_uncompute`, `attack_step4_approx_of_uncompute`, `attack_repeat_successProb`, `witness_balanced_quadHash_attack` |
| Section 5.1 quaternion ideals & Hecke operators (`equ:hecke-rec`, `equ:eigenform-coeff`, `main.tex:600-670`) | `QuaternionFractionalIdeal`, `leftOrder`, `rightOrder`, `RightClassEquiv`, `equivalence_rightClassEquiv`, `sigmaPrime`, `heckePowerSeriesOp`, `heckePowerSeriesOp_mul`, `heckePowerSeriesOp_prime_pow`, `eigenform_coeff_identities`, `brandtInner`, `eisensteinForm`, `brandtInner_eisenstein_eq_sum`, `BrandtHeckeModule`, `eigenvalue_im_eq_zero`, `sum_eq_zero_of_eigenvalue_ne_sigmaPrime` |
| Theorem 5.1 / Eichler equivariance (`\label{thm:eichler-basis}`, `main.tex:729-734`) | `brandtTheta`, `brandtTheta_hecke_prime`, `brandtTheta_hecke_equivariant` |
| Lemma 5.2 (`\label{lem:eigen-coeff}`, `main.tex:736-757`) | `lemma_eigen_coeff_hecke`, `lemma_eigen_coeff_ne_zero_iff` |
| Section 5.3 linear system reduction (`equ:eigenform-idty`, `equ:eigen-equ-lin`, `equ:lin-sys`, `main.tex:763-786`) | `normalized_brandtTheta_coeffs`, `eigen_lin_sys`, `eigen_lin_sys_of_unitCount_two`, `pureState_normalized_alpha_eq_phi`, `witnessBrandtHeckeLevel11` |
| Main Theorem (`prb:init-state`, `main.tex:788-833`) | `squarefreeProd`, `eigenvalue_squarefreeProd`, `sum_sq_eigenCoeff_eq_prod`, `singleQubitEigenState`, `eigenCoeffState`, `eigenCoeffState_eq_productQubitState`, `eigenPrepCircuit`, `eigenPrepCircuit_length`, `eigenPrepCircuit_run_zero`, `singleQubitEigenState_traceNorm_eq`, `theorem_eigenState_prep_traceNorm`, `theorem_eigenState_prep_traceDistance`, `theorem_brandt_eigenform_state_prep` |

## Formalization Notes

During formalization of `arXiv:2205.10488`, four localized discrepancies in the source text were
identified, verified with compiling standard-Lean-axiom counterexamples, and paired with exact
repaired formulations:

1. **Scheme-theoretic ideal `I_{d, Y}` vs. pointwise/multilinear vanishing over `𝔽₂` in
   Proposition 3.6 and Section 3.4 (`main.tex:276, 338-369, 409-466`)**:
   - In Section 3.3, Proposition 3.6 (`prp:tang-intrs`) relies on the property that every sampled
     polynomial `p` vanishes in the defining ideal `I(Y)` of the linear variety `Y` (so `Y ⊆ V(p)`
     as schemes, giving `Y = T_x Y ⊆ T_x V(p)` and uniformly distributed tangent linear forms in
     `I_{1, Y}`). Over `𝔽₂`, the pointwise vanishing space `I_{d, A}^{pt}` (and even its
     multilinear quotient `I_{d, A}^{ml}` for `d ≥ 3`) strictly contains `I_{d, Y}` because of
     field equations `T_j² - T_j` and products such as `(T₁ + 1)(T₂ + 1)` or `T₁ T₂ T₃` whose
     formal Jacobian does not vanish on `A`.
   - We formalize Proposition 3.6 verbatim on the scheme-theoretic space `idealDegreeLe A d`
     (`Papers.arxiv_2205_10488.prop_tang_intrs`, `Papers.arxiv_2205_10488.prop_tang_intrs_exp_bound`),
     and confirm in `HiddenSubspaceExample.lean` that all nine polynomials `p₁, …, p₉` of
     Section 3.4 indeed belong to `idealDegreeLe exampleSubspace 3`
     (`Papers.arxiv_2205_10488.examplePolys_mem_idealDegreeLe`) once a missing `+` between
     `T₇³` and `T₂² T₈` in `p₅` (`main.tex:428-429`) is restored, yielding the exact Jacobian at
     `main.tex:454-466` (`Papers.arxiv_2205_10488.jacobianMatrix_examplePolys_eq`).
   - Conversely, `Papers.arxiv_2205_10488.counterexample_pointwiseVanishing_not_subset_tangent`,
     `Papers.arxiv_2205_10488.counterexample_multilinearVanishing_not_subset_tangent`, and
     `Papers.arxiv_2205_10488.prob_pointwiseVanishing_ker_eq_bot` prove that Proposition 3.6
     does not hold verbatim if polynomials are sampled uniformly from `pointwiseVanishingDegreeLe`
     or `multilinearVanishingDegreeLe` (e.g., for `d ≥ 2`, `Y ⊈ T_x X` occurs with probability
     at least `1 - 2^{-m}` on `pointwiseVanishingDegreeLe`).
   - In addition, the prose after Fact 3.3 (`main.tex:297`) prints the cotangent map arrow as
     `𝔪_y/𝔪_y² → 𝔪_x/𝔪_x²` rather than the pullback `𝔪_x/𝔪_x² → 𝔪_y/𝔪_y²` induced by the
     surjection `𝒪_{X, y} → 𝒪_{Y, y}`; `Papers.arxiv_2205_10488.cotangentPullback_surjective`
     and `Papers.arxiv_2205_10488.fact_tang_incl` formalize the correct contravariant direction.

2. **Missing square roots on `C₀, C_y` in `equ:0-y-bolt` (`main.tex:525`)**:
   - Equation `equ:0-y-bolt` (`main.tex:525`) writes the proportionality
     `C₀ |⚡₀'⟩ + C_y |⚡_y'⟩ ∝ ∑_{r · y = 0} |φ_r⟩` with `C₀, C_y` rather than `√C₀, √C_y`
     (whereas `equ:0-y-bolt-1` at `main.tex:532` immediately restores the correct `√C₀, √C_y`
     weights).
   - We formalize the exact identity with `√C₀, √C_y` in
     `Papers.arxiv_2205_10488.sum_phaseState_orth_eq` and
     `Papers.arxiv_2205_10488.sum_phaseState_orth_eq_zeroOrYState`, and prove the counterexample
     `Papers.arxiv_2205_10488.counterexample_eq_0_y_bolt_missing_sqrt` showing that when
     `C₀ ≠ C_y` (`C₀, C_y > 0`), `C₀ |⚡₀'⟩ + C_y |⚡_y'⟩` is not a scalar multiple of
     `∑_{r · y = 0} |φ_r⟩`.

3. **Unit-count weight `w_k / 2` in `equ:bilin-zero`, `equ:eigenform-idty`, and
   `equ:eigen-equ-lin` (`main.tex:754, 767, 775`)**:
   - Under the weighted Petersson inner product `⟨[I_i], [I_j]⟩ = δ_{ij} w_i / 2`
     (`main.tex:667`), the pairing `⟨[I_k], φ⟩` equals `(w_k / 2) α_k` rather than `α_k`
     (`main.tex:754`). Because `w_k > 0`, Lemma 5.2 (`lem:eigen-coeff`) holds verbatim
     (`Papers.arxiv_2205_10488.lemma_eigen_coeff_ne_zero_iff`).
   - In the subsequent normalization (`equ:eigenform-idty`, `main.tex:767`) and linear system
     (`equ:eigen-equ-lin`, `main.tex:775`), the first Fourier coefficient is `w_k α_k`, giving
     `(A α)_i = (w_k / 2) a_{n_i}` (`Papers.arxiv_2205_10488.eigen_lin_sys`), which matches
     `equ:lin-sys` verbatim whenever `w_k = 2`
     (`Papers.arxiv_2205_10488.eigen_lin_sys_of_unitCount_two`) and rescales the right-hand side
     globally by `w_k / 2` otherwise (leaving the normalized quantum state `|α⟩ = |φ⟩` unchanged;
     see `Papers.arxiv_2205_10488.pureState_normalized_alpha_eq_phi`).
   - `Papers.arxiv_2205_10488.witness_and_counterexample_unitCount_four` constructs an explicit
     non-degenerate level-11 Brandt–Hecke module (`w = (6, 4)`) with a cusp eigenform where
     `w_1 = 4` yields `(A α)_0 = 2 λ_1 ≠ λ_1`.

4. **Factor of `2` in the single-qubit trace-norm bound of the Section 5 Main Theorem
   (`main.tex:825`)**:
   - Section 2 (`main.tex:222-223`) defines the unnormalized trace norm
     `‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = 2 √(1 - |⟨ψ|φ⟩|²)`, whereas line `825` drops the leading factor of `2`
     when bounding each single-qubit term by `|a_ℓ - ã_ℓ|`.
   - `Papers.arxiv_2205_10488.counterexample_line825_factor_two` demonstrates that with
     `s = 1, κ = 2, c = 1, a = 0, ã = 1/2`, `|a - ã| = 1 / (s κ^c)` yields unnormalized trace norm
     `2 / √5 > 1 / 2 = 1 / κ^c`.
   - We prove both sharp formulations of the Main Theorem:
     - `Papers.arxiv_2205_10488.theorem_eigenState_prep_traceNorm` (and its end-to-end Brandt
       corollary `Papers.arxiv_2205_10488.theorem_brandt_eigenform_state_prep`): exact
       unnormalized trace norm `≤ 1 / κ^c` under per-prime precision `|a_{ℓ_r} - ã_r| ≤ 1 / (2 s κ^c)`.
     - `Papers.arxiv_2205_10488.theorem_eigenState_prep_traceDistance`: half-normalized trace
       distance `Cslib.Quantum.traceDistance ≤ 1 / κ^c` under the paper's stated per-prime
       precision `|a_{ℓ_r} - ã_r| ≤ 1 / (s κ^c)`.
   - Note also that `equ:n_i` (`main.tex:799-801`) indexes the `2^s` squarefree products of `s`
     distinct primes (`Fin s → Bool`), matching the `2^s`-dimensional product state in
     `main.tex:805, 818`.
