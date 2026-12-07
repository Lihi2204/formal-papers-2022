# Quantum Metrology of Noisy Spreading Channels (`arXiv:2208.09386`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a Lean 4 (`v4.36.0`) formalization of Wojciech Górecki, Alberto Riccardi,
and Lorenzo Maccone, *"Quantum metrology of noisy spreading channels"* (`arXiv:2208.09386`,
DOI `10.1103/PhysRevLett.129.240503`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.
Two minor discrepancies in Appendix E of `arXiv:2208.09386` are repaired in full and documented
with compiling counterexamples in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Quantum metrology of noisy spreading channels*
- **Author(s)**: Wojciech Górecki, Alberto Riccardi, Lorenzo Maccone
- **Copyright**: Copyright © 2022 Wojciech Górecki, Alberto Riccardi, Lorenzo Maccone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09386 (`arXiv:2208.09386v2`); DOI: https://doi.org/10.1103/PhysRevLett.129.240503
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live under `namespace Papers.arxiv_2208_09386` and are exported via
`Papers/arxiv_2208_09386.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_09386/FisherInfo.lean` | Classical Fisher information (discrete, binary, continuous), Cramér–Rao bound and `M`-repetition i.i.d. additivity, convexity under mixtures, `O(α)` self-projection optimality, noisy readout collapse, binomial MLE uniqueness |
| `Papers/arxiv_2208_09386/QuantumFisher.lean` | Symmetric logarithmic derivative (`IsSLD`), quantum Fisher information, Braunstein–Caves bound and spectral POVM saturation, QFI convexity, self-projection POVM, pure unitary QFI `4 Var_ψ(G)` |
| `Papers/arxiv_2208_09386/SpreadingChannel.lean` | Unitary-averaged spreading channels, Bures expansion, `F_C(α) = F̄_Q + O(α)` and QFI sandwich `F_Q(ρ_α) = F̄_Q + O(α)`, Appendix A discontinuity example, Appendix B symmetrization |
| `Papers/arxiv_2208_09386/BosonicMode.lean` | Single-mode bosonic optics on `𝓢(ℝ, ℂ)` and `L²(ℝ, ℂ)`: Fock basis, ladder operators, CCR, `G(φ)`, Weyl displacements `D(z)` and `D(α, φ)`, phase rotations `U_φ`, squeezing `S(r)`, coherent, squeezed vacuum, and multi-cat states |
| `Papers/arxiv_2208_09386/OpticalMetrology.lean` | Photon-number bound `F̄_Q(ψ) ≤ 8(⟨a† a⟩ + 1/2)`, coherent-state energy-independent QFI `4`, Fock-state Laguerre overlap `e^{-α²} (L_N(α²))²`, Fock bound saturation, zero-overlap non-monotonicity for `N ≥ 1`, and small-`α` optimality |
| `Papers/arxiv_2208_09386/SqueezedMetrology.lean` | Bogoliubov squeezing relations, squeezed-vacuum QFI, anti-squeezing + vacuum photodetection equivalence, Bessel `I_0` phase-averaged overlap, strict monotonicity and unique global MLE, small-`α` optimality, classical mixture bound, `2N + 1` quantum advantage ratios, optical Appendix B symmetrization |
| `Papers/arxiv_2208_09386/QuadratureMoments.lean` | Appendix E quadrature densities, phase-pairing reduction, exact `x̂`, `x̂²`, `x̂⁴` moments on squeezed vacuum, repaired `A = x̂²` error-propagation variance, and `appendixE_variance_discrepancy` |
| `Papers/arxiv_2208_09386/RayleighCurse.lean` | Appendix E general Rayleigh's curse via Glaeser's inequality and dominated convergence, `appendixE_piecewise_branch_discrepancy`, countability of non-degenerate zeros, unconditional quadrature CFI convexity, and Rayleigh's curse for all Schwartz probe states |
| `Papers/arxiv_2208_09386/Witnesses.lean` | Concrete, unconditional, non-degenerate intended-domain joint-hypothesis witnesses for the main theorems |

## Upstream Carriers Reused

- **CslibFrontier / Cslib**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`,
  `Cslib.Quantum.isDensityMatrix_pureState`, `Cslib.Quantum.pureState_mul_self_of_norm_eq_one`,
  `Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.densityProb`, `Matrix.PosSemidef.trace_mul_nonneg`,
  and `EuclideanSpace.star_dotProduct_self_eq_norm_sq`.
- **TauCeti**: `TauCeti.hermiteFunction`, `TauCeti.hermiteFunctionLp`,
  `TauCeti.hermiteHilbertBasis`, `TauCeti.hermiteSchwartzMap`, `Real.besselI`,
  `Real.hasSum_besselI_natCast`, and `Real.integral_exp_mul_cos_mul_cos`.
- **Mathlib**: `SchwartzMap`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.unitaryGroup`,
  `fourierIntegral_gaussian`, `integral_gaussian`, parametric differentiation, and dominated
  convergence.

## Source-to-Declaration Mapping

| Source Location (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2208_09386.*`) |
| :--- | :--- |
| Cramér–Rao bound & `M`-copy scaling (`main.tex:242–245`) | `classicalFisherInfo`, `cramer_rao_variance`, `classicalFisherInfo_iid`, `cramer_rao_rmse_iid` |
| QFI, SLD, Braunstein–Caves & saturation (`main.tex:246–253`) | `IsSLD`, `quantumFisherInfo`, `classicalFisherInfo_povm_le_quantumFisherInfo`, `classicalFisherInfo_spectralPOVM_eq_quantumFisherInfo`, `exists_povm_classicalFisherInfo_eq_quantumFisherInfo` |
| Self-projection measurement & `O(α)` optimality (`main.tex:255–305`) | `selfProjectionPOVM`, `binaryFisherInfo`, `binaryFisherInfo_sub_isBigO`, `binaryFisherInfo_sub_isBigO_of_contDiff` |
| General unitary-averaged spreading channels, QFI convexity & sandwich (`main.tex:309–329`) | `quantumFisherInfo_mixture_le`, `quantumFisherInfo_pureUnitary`, `unitary_survivalProb_bounds`, `spreadingChannel_selfProjection_isBigO`, `qfi_sandwich_isBigO` |
| Bosonic displacement channel, `G(φ)²`, photon-number bound (`main.tex:338–362`) | `dispGenerator`, `dispGenerator_sq`, `displacementOp`, `dispPureQFI_displacementOp`, `dispAvgQFI_le_photonBound` |
| Fock-state QFI, Laguerre overlap, zeros & optimality (`main.tex:364–366, 394–408`) | `bosonicMeanPhoton_fock`, `dispPureQFI_fock`, `dispAvgQFI_fock`, `fock_displacement_overlap_sq`, `fock_overlap_has_zero_and_not_antitone`, `fock_selfProjection_isBigO` |
| Squeezed-vacuum QFI, Bessel `I_0` overlap, monotonicity, unique MLE & optimality (`main.tex:367–391, 398–413`) | `bosonicMeanPhoton_squeezedVacuum`, `dispPureQFI_squeezedVacuum`, `dispAvgQFI_squeezedVacuum`, `squeezedVacuum_displacement_overlap_sq`, `squeezedVacuum_avgOverlap_eq_besselI`, `squeezedVacuum_avgOverlap_eq_besselI_photonNumber`, `strictAntiOn_squeezedAvgOverlap`, `squeezedAvgOverlap_unique_mle`, `squeezed_selfProjection_isBigO` |
| Classical coherent/thermal states & `2N + 1` quantum advantage (`main.tex:437–465`) | `coherent_displacement_overlap_sq`, `coherent_overlap_eq_vacuum_overlap`, `bosonicMeanPhoton_coherent`, `dispPureQFI_coherent`, `dispAvgQFI_coherent`, `dispAvgQFI_classical_mixture_eq_four`, `quantum_advantage_qfi_ratio`, `quantum_advantage_fock_qfi_ratio` |
| Anti-squeezing + vacuum photodetection & noisy readout collapse (`main.tex:486–506`) | `squeezedVacuum_antiSqueeze_eq`, `tendsto_noisyBinaryFisherInfo_zero` |
| Appendix A QFI discontinuity at `α = 0` (`main.tex:681–702`) | `appendixAState`, `appendixASLD`, `isDensityMatrix_appendixAState`, `isSLD_appendixASLD`, `appendixA_qfi_eq`, `appendixA_tendsto_four`, `appendixA_isSLD_zero`, `appendixA_qfi_at_zero` |
| Appendix B binomial MLE & phase symmetrization (`main.tex:711–727`) | `binomialLikelihood_le_at_empirical`, `binomialLikelihood_lt_of_ne`, `symmetrization_integral_eq`, `unitary_symmetrization_overlap`, `optical_symmetrization_eq` |
| Appendix C multi-cat state definition (`main.tex:749`) | `multiCatUnnorm` |
| Appendix E `x̂` / `A = x̂²` moments & error propagation (`main.tex:899–916`) | `phaseAvgQuadratureMoment_squeezedVacuum_one`, `_two`, `_four`, `squeezedVacuum_xSq_condVar_avg`, `squeezedVacuum_xSq_variance`, `squeezedVacuum_xSq_errorPropVar_eq`, `tendsto_squeezedVacuum_xSq_errorPropVar_atTop_zero`, `squeezedVacuum_xSq_errorPropVar_ge`, `tendsto_squeezedVacuum_xSq_errorPropVar_atTop_atTop`, `appendixE_variance_discrepancy` |
| Appendix E phase-pairing, convexity & Rayleigh's curse (`main.tex:919–973`) | `phaseAvgQuadratureDensity_eq_symMix`, `continuousFisherInfo_phaseAvg_le_symMix`, `tendsto_deriv_symMixDensity_zero`, `tendsto_symMix_fisherIntegrand`, `appendixE_piecewise_branch_discrepancy`, `countable_zero_and_second_deriv_ne_zero`, `tendsto_continuousFisherInfo_symMix_zero`, `tendsto_continuousFisherInfo_phaseAvg_schwartz_zero`, `rayleigh_curse_squeezedVacuum`, `rayleigh_curse_fock` |
| Concrete joint non-vacuity witnesses | `qubit_spreading_witness`, `appendixA_concrete_witness`, `optical_metrology_concrete_witness`, `bernoulli_cramer_rao_witness` |

## Formalization Notes

During formalization of Appendix E of `arXiv:2208.09386`, two localized discrepancies were
identified in intermediate expressions; in both cases the main physical conclusion of Appendix E
(Rayleigh's curse for quadrature measurements as `α → 0`) holds unconditionally and is proved in
full under standard Lean axioms.

1. **Variance and large-`α` error-propagation scaling of `A = x̂²` on the phase-averaged displaced
   squeezed vacuum (`main.tex:907–915`, `arXiv:2208.09386`)**:
   - The second moment `⟨A⟩ = α² + (1/2) e^{-2r}` (`main.tex:907`) is exact
     (`Papers.arxiv_2208_09386.phaseAvgQuadratureMoment_squeezedVacuum_two`).
   - However, the variance printed at `main.tex:908`, `e^{-2r}(2α² + (1/2)e^{-2r})`, equals the
     phase average of the conditional variance `E_φ[Var(x̂² | φ)]`
     (`Papers.arxiv_2208_09386.squeezedVacuum_xSq_condVar_avg`) and omits the between-phase term
     `Var_φ(E[x̂² | φ]) = Var_φ(α² cos(2φ)) = (1/2) α⁴` from the law of total variance.
   - The exact total variance is
     `⟨Δ² A⟩ = (1/2) α⁴ + e^{-2r}(2α² + (1/2)e^{-2r})`
     (`Papers.arxiv_2208_09386.squeezedVacuum_xSq_variance`), giving error-propagation variance
     `Δ² α̃ = α²/8 + e^{-2r}(4α² + e^{-2r}) / (8α²)`
     (`Papers.arxiv_2208_09386.squeezedVacuum_xSq_errorPropVar_eq`).
   - Consequently, the small-`α` Rayleigh's curse divergence `Δ² α̃ → +∞` as `α → 0⁺` still holds
     (`Papers.arxiv_2208_09386.tendsto_squeezedVacuum_xSq_errorPropVar_atTop_zero`), while for
     large `α` the variance diverges as `α²/8` rather than approaching `(1/2)e^{-2r}` (in fact
     `Δ² α̃ ≥ (3/4)e^{-2r}` for all `α ≠ 0`,
     `Papers.arxiv_2208_09386.squeezedVacuum_xSq_errorPropVar_ge`,
     `Papers.arxiv_2208_09386.tendsto_squeezedVacuum_xSq_errorPropVar_atTop_atTop`).
   - Compiling counterexample: `Papers.arxiv_2208_09386.appendixE_variance_discrepancy` proves
     both the strict variance gap for every `r : ℝ` and `α ≠ 0` and the concrete large-`α` bound
     `12 < squeezedVacuum_xSq_errorPropVar 0 10` (where `α² = 100 ≫ 1 = e^{0}`).

2. **Swapped piecewise branch conditions and countability wording in the pointwise Fisher-integrand
   limit (`main.tex:961–968`, `arXiv:2208.09386`)**:
   - In the displayed piecewise limit at `main.tex:963–966`, the two branch conditions `f(x) = 0`
     and `f(x) ≠ 0` are transposed relative to the preceding derivation (`main.tex:953–959`). The
     true limit for any nonnegative `C²` density `f` is `4 cos²(φ) f''(x)` when `f(x) = 0` and `0`
     when `f(x) ≠ 0` (`Papers.arxiv_2208_09386.tendsto_symMix_fisherIntegrand`, proved
     unconditionally including at degenerate zeros `f(x) = f''(x) = 0` via a local Glaeser
     inequality).
   - Compiling counterexample: `Papers.arxiv_2208_09386.appendixE_piecewise_branch_discrepancy`
     evaluates the vacuum quadrature density `f = quadratureDensity (fockSchwartz 0)` at `x = 0`,
     `φ = 0`, where `f(0) ≠ 0` and `4 cos²(0) f''(0) = -8 / √π ≠ 0`, while the actual limit is `0`.
   - At `main.tex:968`, "at least countably many" is a slip for "at most countably many": the set
     `{x : ℝ | f x = 0 ∧ f''(x) ≠ 0}` consists of isolated points, hence is countable and of
     Lebesgue measure zero (`Papers.arxiv_2208_09386.countable_zero_and_second_deriv_ne_zero`),
     yielding the claimed vanishing of the integral limit
     (`Papers.arxiv_2208_09386.tendsto_continuousFisherInfo_symMix_zero`,
     `Papers.arxiv_2208_09386.rayleigh_curse_squeezedVacuum`,
     `Papers.arxiv_2208_09386.rayleigh_curse_fock`).
