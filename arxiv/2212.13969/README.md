# Quantum simulation of partial differential equations via Schrodingerisation

Lean 4 formalization of Shi Jin, Nana Liu, and Yue Yu, *Quantum simulation of partial differential
equations via Schrodingerisation* (`arXiv:2212.13969`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) across 20 modules under
`namespace Papers.arxiv_2212_13969`.

## Source & Attribution

- **Title**: *Quantum simulation of partial differential equations via Schrodingerisation*
- **Author(s)**: Shi Jin, Nana Liu, Yue Yu
- **Copyright**: Copyright © 2022 Shi Jin, Nana Liu, Yue Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13969 (`arXiv:2212.13969`); DOI: https://doi.org/10.1103/PhysRevLett.133.230602
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every compiled mathematical definition, lemma, theorem, application, and appendix derivation of
`main.tex` (`arXiv:2212.13969`) is formalized in
`namespace Papers.arxiv_2212_13969`:

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:125-128`) | `SparseAccess`, `SparseAccess.oracleF`, `SparseAccess.oracleM`, `SparseAccess.canonical` | Sparse-access unitary oracles `O_F` and `O_M` with `b`-bit complex fixed-point encoding. |
| Lemma 2 (, `main.tex:130-133`) | `lemma_hamiltonian_simulation`, `ctrl_hamiltonian_simulation` | Complete Berry–Childs–Cleve–Kothari–Somma sparse Hamiltonian simulation (`O(τ log(τ/ε) / log log(τ/ε))` queries, `O(τ (m_H + log^{2.5}(τ/ε)) log(τ/ε) / log log(τ/ε))` elementary gates). |
| Section 3 & Appendix A (`main.tex:137-164, 223-256`) | `warpedPhase_linear_pde`, `warpedPhase_heat_pde`, `warpedPhase_fourier_schrodinger`, `warpedPhase_integral_recovery`, `warpedPhase_pointwise_recovery`, `schrodingerisation_exact_recovery_matrix` | Continuous warped-phase transformation `w(t, p) = e^{-p} u(t)`, heat/convection PDE and Fourier Schrödingerisation identities, exact integral and pointwise recovery, and non-commuting contour-integral recovery for arbitrary `A = H + i H̄` with `H ⪰ 0`. |
| Theorem 3 (, `main.tex:166-170`, Appendix B) | `theorem_heat_equation`, `simulate_kronecker_diagFreq`, `discrete_schrodingerisation_window_error`, `bhmt_amplify_postselect` | End-to-end Schrödingerisation quantum circuit for `exp(-t H)|u(0)⟩` with BHMT amplitude amplification on the `[1, 2)` dyadic window (success probability `≥ 1 / 2`) and polylogarithmic `1/ε` overhead (`O(κ τ log²(κ τ / ε))` queries, `O(κ τ (m + log³(κ τ / ε)) log²(κ τ / ε))` gates). |
| Section 3.1 & Appendix C — Ground states (`main.tex:172-174, 280-314`) | `ground_state_spectral_repr`, `ground_state_norm_sq`, `ground_state_fidelity_eq`, `ground_state_fidelity_ge`, `ground_state_schrodingerisation_complexity` | Exact spectral evolution, fidelity `≥ 1 - ε_fid`, norm ratio `κ ≤ e^{E₀ t} / |α₀|`, and end-to-end quantum circuit complexity via Theorem 3. |
| Section 3.1 & Appendix C — Gibbs states (`main.tex:175, 315`) | `thermofieldDoubleState`, `gibbs_state_norm_ratio`, `gibbs_state_partialTrace_eq`, `gibbs_state_schrodingerisation_complexity` | Exact norm ratio `√(D / Z)`, partial trace recovery `ρ_Gibbs(β) = Z⁻¹ exp(-β H)` matching `TauCeti`'s `Matrix.gibbsState`, and end-to-end circuit complexity via Theorem 3. |
| Section 4 & Appendix D — Linear transport (`main.tex:177-188, 317-401`) | `transportHamiltonian`, `transportHamiltonian_eq_schrodingerised`, `transportHamiltonian_isHermitian`, `matrixSparsity_transportHamiltonian_le`, `maxNorm_transportHamiltonian_le`, `transport_warped_norm_eq`, `wigner_observable_moment_eq_inner`, `linear_transport_schrodingerisation_complexity` | Discretized Wigner transport Hamiltonian, sparsity `≤ s(σ) + 1`, max-norm bound, double-QFT unitarity, observable moment fidelity identity, and end-to-end circuit complexity via Theorem 4. |
| Section 5 & Theorem 4 (, `main.tex:191-210`) | `hermitianPart`, `skewHermitianPart`, `hermitianDecomposition_eq`, `schrodingerisedTotalMatrix`, `theorem_general_formulation` | General non-Hermitian linear ODE/PDE Schrödingerisation on `d * r` qubits (`D = M^d`) with `O(κ τ_tot log(κ τ_tot / ε))` queries (independent of `d`) and `O(κ (d r + log³(κ τ_tot / ε)) τ_tot log(κ τ_tot / ε))` elementary gates. |
| Non-vacuity witnesses | `witness_lemma_hamiltonian_simulation`, `witness_theorem_heat_equation`, `witness_gibbs_state_laplacian4`, `witness_continuous_recovery_noncommuting`, `witness_theorem_general_formulation` | Concrete non-diagonal 4-site periodic Laplacian `laplacian4` (`m = 2`, `s = 3`, gap `Δ = 2`) and genuinely non-commuting non-Hermitian `noncommutingA4 = laplacian4 + i |00⟩⟨00|` jointly inhabiting all theorem hypotheses. |

## Upstream Libraries Used

- **`Mathlib`**: `Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.toEuclideanCLM`, `NormedSpace.exp`, `Real.fourierIntegral`, Bochner integration, `MeasureTheory.integral_comp_mul_right`, Poisson summation, and real/complex analysis bounds.
- **`TauCeti`**: `Matrix.gibbsState` (matched identically in `gibbs_state_partialTrace_eq`).
- **`CslibFrontier`**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.ket`, `Cslib.Quantum.qft`, `Cslib.Quantum.maxEntangled`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceRight`, and `Cslib.Quantum.IsDensityMatrix`.

## Module Structure

- `Defs.lean`: matrix sparsity, max-norm, Schur operator-norm bound, binary fixed-point encoding, Definition 1 (`SparseAccess` and `SparseAccess.canonical`), Hermitian decomposition, and discrete frequency grids.
- `OracleModel.lean`: `OracleCircuit` query/gate counting model over `Cslib.Quantum.PlacedGate`, wire lifting, oracle monotonicity, circuit inversion, and `statePrepOracles`.
- `QuantumCircuits.lean`: elementary 1- and 2-qubit gates, Toffoli/multi-controlled gate decompositions with linear ancilla reuse, and phase/controlled rotations.
- `WarpedPhase.lean`: continuous warped-phase transformation, non-commuting contour-integral recovery (`schrodingerisation_exact_recovery_matrix`), and lower-half-plane contraction bounds.
- `AmplitudeAmplification.lean`: exact Brassard–Høyer–Mosca–Tapp (BHMT) 2D rotation geometry, QFT circuit over `Cslib.Quantum.qft`, and pattern-reflection circuits.
- `SparseOraclePrep.lean` & `SparseBlockEncoding.lean`: exact unitary block-encoding of `sa.approxMatrix` from `O_F` and `O_M`.
- `TensorCircuits.lean`: `splitBitsEquiv`, `tensorQubits`, and exact `mapWires` matrix-element semantics.
- `TaylorLCU.lean` & `TaylorOAA.lean`: truncated Taylor-series LCU block-encoding and oblivious amplitude amplification for a single segment.
- `HamiltonianSimulation.lean`: controlled and uncontrolled sparse Hamiltonian simulation (**Lemma 2**, `lemma_hamiltonian_simulation`).
- `KroneckerSimulation.lean`: binary-decomposed simulation of `exp(-i t (H ⊗ D))` using only sparse access to `H` (`simulate_kronecker_diagFreq`).
- `StatePrep.lean`: exact Grover–Rudolph arbitrary-state preparation circuit (`prepareArbitraryStateCircuit`), centered QFT (`centeredQftCircuit`), and dyadic `[1, 2)` prefix characterization (`dyadicInterval_iff`).
- `SmoothedKernel.lean` & `SmoothedDiscretization.lean`: Gaussian-smoothed frequency profile, Poisson aliasing and frequency-truncation error bounds, and end-to-end discrete `[1, 2)` window `ℓ²` error (`discrete_schrodingerisation_window_error`).
- `BHMTAmplification.lean`: circuit-level BHMT amplitude amplification (`bhmt_amplify_postselect`) achieving success probability `≥ 1 / 2` with zero `k`-fold error amplification.
- `Applications.lean`: Section 3.1 (ground and Gibbs states), Section 4 (linear transport), and public counterexample theorems.
- `SchrodingerisationCircuit.lean` & `MainTheorems.lean`: shared circuit assembly (`schrodingerisation_postselect_core`), **Theorem 3** (`theorem_heat_equation`), **Theorem 4** (`theorem_general_formulation`), and end-to-end application corollaries.
- `Witnesses.lean`: concrete non-degenerate joint non-vacuity witnesses on `laplacian4` and `noncommutingA4`.

## Formalization Notes

1. **Positive-semidefiniteness of `H` in Theorem 3 (`main.tex:164, 166, 261`, `arXiv:2212.13969`)**:
   In Section 3 (`main.tex:164, 166`) and Appendix B (`main.tex:261`), Theorem 3 is stated for an
   arbitrary Hermitian matrix `H`, whereas Section 5 (`main.tex:197`) notes that stability assumes
   `H` is positive semidefinite. When `H` has a strictly negative eigenvalue `λ < 0`, the warped
   convection `∂_t w + H ∂_p w = 0` propagates information from `p < 0` into `p > 0`, so the
   Fourier-integral Schrödingerisation formula fails to recover `e^{-p} e^{-t H}` whenever
   `p < -λ t`. This is verified under standard Lean axioms by
   `Papers.arxiv_2212_13969.counterexample_non_posSemidef_warped_recovery` (taking the
   `2 × 2` Hermitian matrix `H = diag(-1, 0)` at `t = 1`, where the positive-half-line integral
   `∫_{p > 0} e^{-|p - 1|} dp ≠ e^1` fails to recover `e^{-t (-1)} = e^1` and the rescaled
   pointwise values `e^p w(1, p)` disagree at `p = 1/2` and `p = 1`). Accordingly,
   `theorem_heat_equation` and `schrodingerisation_exact_recovery_matrix` assume `H.PosSemidef`
   (matching Section 5, `main.tex:197`).

2. **Ground-state energy scale in Appendix C (`main.tex:313`, `arXiv:2212.13969`)**:
   Appendix C (`main.tex:313`) writes the condition `E_0 ≪ t_final` when concluding that the
   ground-state complexity does not suffer an exponential factor in `E_0 t_final`. Because
   `‖u(0)‖ / ‖u(t)‖ = Θ(e^{E_0 t} / |α_0|)` depends on the product `E_0 t_final`, the condition
   `E_0 < t_final` alone allows `E_0 t_final` to be arbitrarily large:
   `Papers.arxiv_2212_13969.counterexample_ground_state_E0_lt_t` exhibits a `2 × 2` positive
   definite Hamiltonian with `E_0 = 2 < t = 10` and `|α_0| = 1 / √2` for which
   `‖u(0)‖ / ‖u(t)‖ ≥ e^{20}`. Our formalization states the sharp factor `exp(E_0 * t) / α_0`
   explicitly in `ground_state_fidelity_ge` and `ground_state_schrodingerisation_complexity`,
   which yields the claimed `Õ(s · scale / (|α_0| Δ))` scaling whenever `E_0 t = O(1)` (for
   instance after shifting `H` so `E_0 = 0`).

## Implementation Notes

- **Gaussian-smoothed discrete initial state and polylogarithmic `1/ε` scaling (`main.tex:166, 263-278`)**:
  Discretizing the unsmoothed initial profile `e^{-|p|}` directly on a periodic box `[-L, L]`
  introduces an `O(1/N)` algebraic aliasing tail from the derivative jump at `p = 0`, leading to
  the `O(1/ε)` factor in `main.tex:166, 263, 278`. Replacing the discrete frequency profile by
  the Gaussian-smoothed factor `(2 / (1 + η_k²)) exp(-σ² η_k² / 2)` with `σ = (2 Λ)^{-1/2}` and
  post-selecting onto the dyadic spatial window `p_j ∈ [1, 2)` (an exact `(ℓ + 1)`-qubit
  computational-basis pattern on the `p`-register) makes all three discretization errors
  (smoothing, periodic aliasing, and frequency truncation) exponentially small in `Λ = log(O(κ τ / ε))`.
  Combined with binary-decomposed simulation of `H ⊗ D` (`simulate_kronecker_diagFreq`) and
  BHMT amplitude amplification (`bhmt_amplify_postselect`), this proves a strictly stronger
  polylogarithmic-in-`1/ε` complexity in `theorem_heat_equation` (and `theorem_general_formulation`)
  with explicit post-selection success probability `≥ 1 / 2`.
- **Conventions aligned with standard quantum-algorithmic definitions**:
  - For the normalized maximally entangled initial state `|u(0)⟩ = D^{-1/2} ∑ |E_j E_j⟩`,
    `gibbs_state_norm_ratio` and `gibbs_state_partialTrace_eq` use `‖u(0)‖ = 1`, `‖u(β/2)‖ = √(Z / D)`
    (preserving the ratio `√(D / Z)`), and the normalized Gibbs state `ρ_Gibbs(β) = Z⁻¹ exp(-β H)`.
  - For `i d ṽ / dt = H_total ṽ` (`main.tex:205`), `H_total = H ⊗ D + H̄ ⊗ 1` acts on the
    `(d r + q)`-qubit Hilbert space of dimension `M^d N × M^d N` (`M^d = 2^{d r}`, `N = 2^q`) with
    unitary propagator `exp(-i H_total t)`.
  - BHMT amplitude amplification uses the standard Grover reflection `S_w = 1 - 2 |w(t)⟩⟨w(t)|` and
    `O(‖w(t)‖ / (√N ‖u(t)‖))` iterations to guarantee success probability `≥ 1 / 2`.
