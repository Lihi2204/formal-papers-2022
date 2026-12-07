# Higher-Order Topological Matter and Fractional Chiral States

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological matter and fractional chiral states*, Eur. Phys. J. Plus 137, 796 (2022) (`arXiv:2211.02362v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Note on Formalization Divergences:** Six discrepancy groups (seven compiled statements) in the compiled LaTeX source `1Manuscript.tex` (`arXiv:2211.02362v1`) contain minor algebraic, sign, normalization, or asymptotic discrepancies relative to the verified model: the `26`-vs-`32` chiral subspace count (`eqs. (63)–(hk)`), the real/pseudo-real degree-3 labels (`Section 3.1`, table `(tb)`), the spatial inversion sign (`Section 3.3.2`), the linearized mass sign (`Section 4.1`), the real-space covariant derivative sign (`Section 4.2.1`, `eq. (3d)`), the corner-state `L²` normalization factor (`Section 4.2.1`, `eq. (rl)`), and the Dirac-delta limit direction `mᵢ → 0` vs. `mᵢ → ∞` (`Section 4.2.2`). All seven are repairable (all downstream results are formalized cleanly with zero omitted claims or conditional wrappers), and each discrepancy has an explicit counterexample and repaired formulation in `Papers/arxiv_2211_02362/Errata.lean` and the main modules (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Higher order topological matter and fractional chiral states*
- **Author(s)**: L. B. Drissi, S. Lounis, E. H. Saidi
- **Copyright**: Copyright © 2022 L. B. Drissi, S. Lounis, E. H. Saidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02362 (`arXiv:2211.02362v1`); DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2; Eur. Phys. J. Plus 137, 796 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This development formalizes the algebraic, spectral, analytic, and topological index results across Sections 2–5 and Appendices A–D of `arXiv:2211.02362v1` inside `namespace Papers.arxiv_2211_02362`, under standard Lean axioms:

- **Clifford algebra and chiral fractionalization** (Section 2, Appendices B and D): realization of the six `8 × 8` Hermitian Dirac gamma matrices `Γ₁, …, Γ₆` as triple Pauli Kronecker products, universal `CliffordAlgebra` homomorphism, pseudo-real / real decomposition `Υᵢ = Γ_{2i-1}`, `Λᵢ = Γ_{2i}`, factorization of the chiral operator `Γ₇ = Cₓ C_y C_z` into commuting involutive fractional chiral observables `Cᵢ`, unitary `ℤ₂³` representation, and `8n`-band generalization.
- **Spinor eigenstates and `su(8)` chiral decomposition** (Sections 2.2 and 3.1): two-component spinor projections `λ = λ₊ + λ₋`, joint eigenbasis of `(Cₓ, C_y, C_z)` and `Γ₇`, trace-orthogonal `64`-element Clifford basis of `u(8)`, exact `31`-vs-`32` commuting/anticommuting split of the `63` traceless `su(8)` generators, reality classification of the `20` degree-3 blocks, characterization of every Hermitian `Γ₇`-anticommuting `8 × 8` matrix in `chiralHam32`, and `±E` spectral symmetry via even characteristic polynomials.
- **Reduced Hamiltonian, 3D SSH lattice model, and discrete symmetries** (Sections 3.1–3.3, Appendix C): `6`-parameter reduced Hamiltonian `H_k`, mass-matrix factorization `∑ₗ Υₗ (fₗ - i φₗ)`, multiplicity-`4` eigenvalues `±E_g / 2`, fractional chiral sign-flip symmetries and `2/3` / `1/3` fixed loci, Fourier equivalence with the Appendix C real-space nearest-neighbor tight-binding model (including general lattice spacing `a`), class-BDI time-reversal and particle-hole symmetries, mirror and spatial inversion symmetries, and the eight Brillouin-zone Dirac points separating the topological (`|Δᵢ| < |tᵢ|`) and trivial (`|tᵢ| < |Δᵢ|`) phases for general hoppings `t` and lattice constants `a`.
- **Continuum Dirac limit and evanescent corner zero modes** (Section 4, Appendix A): first-order Taylor linearization of `unitSshHam` and general `sshHamWithSpacing` near `(nₓ π / aₓ, n_y π / a_y, n_z π / a_z)`, moduli mass cube `ℰ_M` with corners `A₁..A₈` and dimensional blow-down limits, real-space Dirac operator `Dᵢ = ∂ᵢ + φᵢ`, octant `L²`-integrability criterion `θᵢ(rᵢ - r_{0,i}) > 0`, exact normalization `√(8 |mₓ m_y m_z|)`, and weak `δ₃(r - r₀)` localization limit for independent `|m_i| → ∞`.
- **Chiral polarization tables and topological index** (Section 5): explicit right- and left-handed polarization spinors `Ω_{q,R}` (corners `A1, A3, A5, A7`) and `Ω_{q,L}` (corners `A2, A4, A6, A8`), orthonormal basis spanning property in `ℂ⁸`, factorization of the cube-corner index into `∏ᵢ ½[sgn(mᵢ⁺) - sgn(mᵢ⁻)]`, `+1/8` contribution per corner, and total `8`-Dirac-point lattice topological index for both unit parameters and general hoppings `t` / lattice constants `a` (`8` in the non-trivial topological phase `∀ i, |Δᵢ| < tᵢ`, and `0` whenever `∃ i, |tᵢ| < |Δᵢ|`).

## Module Map

- `Papers/arxiv_2211_02362/CliffordGamma.lean` — Pauli basis, `4 × 4` and `8 × 8` Clifford gamma matrices, universal Clifford homomorphism, and `Υᵢ` / `Λᵢ` reality split.
- `Papers/arxiv_2211_02362/ChiralOperators.lean` — Chiral operator `Γ₇`, fractional chiral observables `Cₓ, C_y, C_z`, companions `C'ᵢ`, Pauli charge operators `Qᵢ`, unitary `ℤ₂³` representation, and `8n`-band extension.
- `Papers/arxiv_2211_02362/SpinorEigenstates.lean` — Two-component spinor projections, triple tensor-product spinor states, joint `Cᵢ` / `Γ₇` eigenstates, and `Ψ_R, Ψ_L`.
- `Papers/arxiv_2211_02362/CliffordBasis.lean` — Trace-orthogonal `64`-element Clifford basis of `u(8)` and exact `31`-vs-`32` commuting/anticommuting split of `su(8)`.
- `Papers/arxiv_2211_02362/ChiralAlgebra.lean` — Degree-3 blocks, `26`- and full `32`-parameter chiral Hamiltonians, characterization of all Hermitian `Γ₇`-anticommuting `8 × 8` matrices in `chiralHam32`, and `±E` spectral pairing.
- `Papers/arxiv_2211_02362/HamiltonianSymmetries.lean` — Reduced `6`-parameter Hamiltonian, mass-matrix form, multiplicity-`4` spectrum, fractional chiral fixed loci, 3D SSH lattice model (`sshHam`, `unitSshHam`, `sshHamWithSpacing`), general-`a` Fourier transforms and Appendix C real-space Fourier equivalence, TRS/PHS/mirror/inversion symmetries, and eight Dirac points for general lattice constants `a` and hoppings `t`.
- `Papers/arxiv_2211_02362/ContinuumDirac.lean` — Continuum Dirac linearization of `unitSshHam` and general `sshHamWithSpacing`, imaginary-momentum zero modes, mass cube `ℰ_M`, corners `A₁..A₈`, gap energy invariance, and blow-down limits.
- `Papers/arxiv_2211_02362/CornerZeroModes.lean` — Real-space Dirac operator `Dᵢ = ∂ᵢ + φᵢ`, evanescent corner zero modes, octant `L²` integrability criterion, and exact unit normalization `√(8 |mₓ m_y m_z|)`.
- `Papers/arxiv_2211_02362/CornerLocalization.lean` — Weak `δ₃(r - r₀)` localization limit as inverse decay lengths diverge independently (`|m_i| → ∞`, with independent-filter and scaling-ray specializations).
- `Papers/arxiv_2211_02362/TopologicalIndex.lean` — Right- and left-handed polarization tables, orthonormal basis spanning property, cube-corner index factorization, and `8`-Dirac-point lattice topological index for both unit parameters and general hoppings `t` / lattice constants `a`.
- `Papers/arxiv_2211_02362/Errata.lean` — Compiling standard-Lean-axioms counterexamples on genuine carriers for the six mathematical divergences (seven counterexamples) in `arXiv:2211.02362v1`.

## Formalization Notes

This section records the six mathematical divergences identified in the compiled LaTeX source `1Manuscript.tex` (`arXiv:2211.02362v1`), together with the verified formulations and the seven compiling standard-Lean-axioms counterexamples in `Papers/arxiv_2211_02362/Errata.lean`.

### 1. Dimension of the Chiral Anticommuting Subspace (`32` vs. `26`)

- **Source location**: Section 2.1, eqs. `(63)`–`(hk)` (`1Manuscript.tex`, lines 230–275, specifically lines 263–275, `arXiv:2211.02362v1`).
- **Source statement**: After decomposing the `63` traceless Hermitian generators `T_ν` of `su(8)` into six classes (`6` of type `Γ_A`, `15` of type `Γ_{AB}`, `20` of type `Γ_{ABC}`, `15` of type `Γ₇ Γ_{AB}`, `6` of type `Γ₇ Γ_A`, and `1` of type `Γ₇`), the text states that only `Γ_A` (`6`) and `Γ_{ABC}` (`20`) anticommute with `Γ₇`, yielding at most `26` chiral parameters.
- **Mathematical note**: Because `Γ₇` anticommutes with every `Γ_A` and `Γ₇² = I₈`, the six Hermitian traceless matrices `i Γ₇ Γ_A` also anticommute with `Γ₇`:
  `Γ₇ (i Γ₇ Γ_A) = i Γ_A = -(i Γ₇ Γ_A) Γ₇`.
  Thus the `63` traceless generators split into `31` commuting (`15` of `Γ_{AB}`, `15` of `Γ₇ Γ_{AB}`, and `Γ₇`) and `32` anticommuting (`6` of `Γ_A`, `20` of `Γ_{ABC}`, and `6` of `i Γ₇ Γ_A`) directions.
- **Formalization & counterexample**: `card_commuting_and_anticommuting_generators` in `CliffordBasis.lean` proves the exact `31` / `32` split; `chiralHam32` and `eq_chiralHam32_of_isHermitian_of_gamma7_anticomm` in `ChiralAlgebra.lean` formalize and characterize every Hermitian `Γ₇`-anticommuting `8 × 8` matrix alongside `chiralHam26`; and `Papers.arxiv_2211_02362.erratum_extra_chiral_generator` in `Papers/arxiv_2211_02362/Errata.lean` proves that `i Γ₇ Γ₁` is nonzero, Hermitian, traceless, anticommutes with `Γ₇`, and is linearly independent of `chiralHam26`.

### 2. Reality vs. Pseudo-Reality Labels of the Degree-3 Generators

- **Source location**: Section 3.1, table `(tb)` (`1Manuscript.tex`, lines 537–540, `arXiv:2211.02362v1`).
- **Source statement**: Using `Υᵢ = Γ_{2i-1}` (`Υᵢ^* = -Υᵢ`, pseudo-real) and `Λ_a = Γ_{2a}` (`Λ_a^* = Λ_a`, real) from eq. `(fl)`, the text states that the `20` degree-3 generators decompose into `10` pseudo-real matrices (`Υ₁₂₃ = -i Υ₁ Υ₂ Υ₃` and `Υᵢ Λ_{ab}`) and `10` real matrices (`Λ₁₂₃ = -i Λ₁ Λ₂ Λ₃` and `Υ_{ij} Λ_a`), where `Λ_{ab} = i Λ_a Λ_b` and `Υ_{ij} = i Υᵢ Υⱼ`.
- **Mathematical note**: Entrywise complex conjugation conjugates `i ↦ -i`, flips the sign of each `Υᵢ`, and fixes each `Λ_a`:
  - `Υ₁₂₃^* = (+i)(-Υ₁)(-Υ₂)(-Υ₃) = -i Υ₁ Υ₂ Υ₃ = +Υ₁₂₃` (real, not pseudo-real), and `(Υᵢ Λ_{ab})^* = (-Υᵢ)(-i Λ_a Λ_b) = +Υᵢ Λ_{ab}` (real).
  - `Λ₁₂₃^* = (+i) Λ₁ Λ₂ Λ₃ = -Λ₁₂₃` (pseudo-real, not real), and `(Υ_{ij} Λ_a)^* = (-i)(-Υᵢ)(-Υⱼ) Λ_a = -Υ_{ij} Λ_a` (pseudo-real).
  Thus the `10` real and `10` pseudo-real labels in Section 3.1 are interchanged.
- **Formalization & counterexample**: `matConj_upsilon123`, `matConj_upsilon_mul_lambdaProd2`, `matConj_lambda123`, and `matConj_lambda_mul_upsilonProd2` in `ChiralAlgebra.lean` establish the exact conjugation signs, and `Papers.arxiv_2211_02362.erratum_degree_three_reality_labels` in `Papers/arxiv_2211_02362/Errata.lean` disproves `Υ₁₂₃^* = -Υ₁₂₃` and `Λ₁₂₃^* = Λ₁₂₃`.

### 3. `L²` Normalization Prefactor of Evanescent Corner Zero Modes

- **Source location**: Section 4.2.1 (`1Manuscript.tex`, line 1123), eq. `(rl)` (lines 1172–1179), Section 5.1.1 (line 1291), and Section 5.2 (line 1396) of `arXiv:2211.02362v1`.
- **Source statement**: For `Ψ_q(r) = 𝒩 e^{-m · (r - r₀)} Ω_q` supported on the octant `sgn(rᵢ - r_{0,i}) = sgn(mᵢ)` with `tr(Ω_q† Ω_q) = 1`, the source writes `𝒩 = 1 / √(8 |mₓ m_y m_z|)` on line 1123 (omits the square on `𝒩` in the density expression on line 1291, and writes `|mₓ m_y m_z|^{-1/2}` on line 1396).
- **Mathematical note**: Integrating the exponential density over the matching octant gives
  `∫_{O} e^{-2 m · (r - r₀)} d³r = ∏_{i=1}^3 ∫_0^∞ e^{-2 |mᵢ| u} du = 1 / (8 |mₓ m_y m_z|)`.
  Enforcing `∫_O tr(Ψ_q† Ψ_q) d³r = 𝒩² / (8 |mₓ m_y m_z|) = 1` requires `𝒩 = √(8 |mₓ m_y m_z|)` rather than `1 / √(8 |mₓ m_y m_z|)`.
- **Formalization & counterexample**: `integral_evanescentWave_norm_sq` and `integral_normalizedCornerState_norm_sq` in `CornerZeroModes.lean` prove the exact octant integral and unit `L²` normalization with `𝒩 = √(8 |mₓ m_y m_z|)`, and `Papers.arxiv_2211_02362.erratum_corner_state_normalization` in `Papers/arxiv_2211_02362/Errata.lean` verifies that `1 / √(8 |mₓ m_y m_z|)` gives total `L²` norm squared `1 / 64 ≠ 1` at `m = (1, 1, 1)`.

### 4. Signs in the Real-Space Covariant Derivative `𝒟ᵢ` and Linearized Mass `g_{l, n_l}`

- **Source location**: Section 4.1 (`1Manuscript.tex`, lines 841 and 865) and Section 4.2.1, eq. `(3d)` (line 1076) of `arXiv:2211.02362v1`.
- **Source statement**:
  1. In eq. `(3d)` (line 1076), the zero-mode equation `(-i ∑_i Υᵢ 𝒟ᵢ) Ψ = 0` is written with `𝒟ᵢ = ∂ᵢ - φᵢ` (`φᵢ = gᵢ Cᵢ`), while seeking evanescent solutions `Ψ(r) = 𝒩 e^{-m · (r - r₀)} Ω` with `mᵢ = θᵢ gᵢ` (`Cᵢ Ω = θᵢ Ω`).
  2. On line 841 (and line 865 for `n_l = 0`), expanding the 3D SSH lattice Hamiltonian `eq. (32)` (`fₗ = sin kₗ`, `gₗ = Δₗ - cos kₗ` for `tₗ = 1`) near `kₗ = nₗ π + k'ₗ` (`nₗ ∈ {0, 1}`) into `H_{nπ} = ∑ₗ e^{i nₗ π} Υₗ (k'ₗ - i g_{l, n_l} Cₗ)` is stated with `g_{l, n_l} = 1 - e^{i nₗ π} Δₗ`.
- **Mathematical note**:
  1. From `H₀ = ∑ₗ Υₗ (∂/(i ∂xₗ) - i φₗ) = -i ∑ₗ Υₗ (∂ₗ + φₗ)`, using `𝒟ᵢ = ∂ᵢ - φᵢ` gives `(∂ᵢ - φᵢ)(e^{-m·(r-r₀)} Ω) = (-mᵢ - gᵢ θᵢ) Ψ = -2 mᵢ Ψ ≠ 0`, whereas `𝒟ᵢ = ∂ᵢ + φᵢ` gives `(∂ᵢ + φᵢ) Ψ = 0`.
  2. Since `Δₗ - cos(nₗ π + k'ₗ) = Δₗ - (-1)^{nₗ} + O(k'ₗ²)` and `-i (-1)^{nₗ} Υₗ Cₗ = (-1)^{nₗ} Λₗ`, matching `(-1)^{nₗ} g_{l, n_l} = Δₗ - (-1)^{nₗ}` gives `g_{l, n_l} = (-1)^{nₗ} Δₗ - 1 = -(1 - (-1)^{nₗ} Δₗ)`. As proved in `calliasOrientedLatticeIndex_eq_latticeTopologicalIndex` and `calliasOrientedLatticeIndexWithSpacing_eq_latticeTopologicalIndexWithHopping` (`TopologicalIndex.lean`), both sign conventions yield the same total `8`-Dirac-point lattice topological index (`8` for `∀ i, |Δᵢ| < tᵢ` when `aᵢ, tᵢ > 0`, and `0` whenever `∃ i, |tᵢ| < |Δᵢ|`).
- **Formalization & counterexample**: `unitSshHam_firstOrder_eq_diracHamAtDiracPoint`, `unitSshHam_tangent_eq_diracHamAtDiracPoint`, and `sshHamWithSpacing_tangent_eq_diracHamAtDiracPoint` in `ContinuumDirac.lean` and `realSpaceDiracOp_evanescentWave_eq_zero` in `CornerZeroModes.lean` formalize the exact linearization and zero-mode operator `𝒟ᵢ = ∂ᵢ + φᵢ`; `Papers.arxiv_2211_02362.erratum_covariant_derivative_sign` in `Papers/arxiv_2211_02362/Errata.lean` verifies that `∂ᵢ - φᵢ` does not annihilate `evanescentWave` at `g = (1, 1, 1)`, and `Papers.arxiv_2211_02362.erratum_linearized_mass_sign` verifies that `g_{l, n_l} = 1 - (-1)^{nₗ} Δₗ` mismatches `unitSshHam` at `Δ = 0`, `k_* = 0`.

### 5. Sign and Subscript Convention in the Spatial Inversion Operator `ℐ`

- **Source location**: Section 3.3.2 (`1Manuscript.tex`, lines 798–800, `arXiv:2211.02362v1`).
- **Source statement**: Forming spatial inversion from the three mirror operators `ℳᵢ = i Υᵢ Γ₇` (`eq. (2m)`) via `ℐ = i ℳ_z ℳ_y ℳ_x` is written in the text as being realized by `i Λ₂ Λ₄ Λ₆`.
- **Mathematical note**: Under the paper's `1`-based indexing `Λ_a = Γ_{2a}` (`a ∈ {1, 2, 3}`, eq. `(fl)`), the three real gamma matrices are `Λ₁, Λ₂, Λ₃` (i.e. `Γ₂, Γ₄, Γ₆`), and direct multiplication of `ℳᵢ = i Υᵢ Γ₇` yields `i ℳ_z ℳ_y ℳ_x = -i Λ₁ Λ₂ Λ₃` (with prefactor `-i` rather than `+i`).
- **Formalization & counterexample**: `inversionOp_eq_neg_I_mul_lambda` and `inversionOp_conj_sshHam` in `HamiltonianSymmetries.lean` prove `ℐ = -i Λ₁ Λ₂ Λ₃ = Λ₁₂₃` and `ℐ H(k; Δ) ℐ⁻¹ = H(-k; Δ)`, and `Papers.arxiv_2211_02362.erratum_inversion_operator_sign` in `Papers/arxiv_2211_02362/Errata.lean` verifies `inversionOp ≠ i Λ₁ Λ₂ Λ₃`.

### 6. Limit Direction for the 3D Dirac Delta Localization (`mᵢ → 0` vs. `mᵢ → ∞`)

- **Source location**: Section 4.2.2 (`1Manuscript.tex`, lines 1192–1196, `arXiv:2211.02362v1`).
- **Source statement**: After displaying the normalized fractional chiral wave functions `Ψ_{q, R}` and `Ψ_{q, L}` in eq. `(rl)`, the text states that in the limit `mᵢ → 0`, the fractional waves tend to `Ω_{q, R} δ₃(r - r₀)` where `δ₃` is the 3D Dirac delta distribution.
- **Mathematical note**: With `L²`-normalized density `8 |mₓ m_y m_z| e^{-2 m · (r - r₀)}` supported on the matching octant `sgn(rᵢ - r_{0,i}) = sgn(mᵢ)`, sending `mᵢ → 0` flattens the exponential decay (`1 / |m|` characteristic decay length diverges) and shrinks the prefactor `8 |mₓ m_y m_z| → 0`, so the wave function delocalizes and its `L²` density against any compactly supported bounded test function converges to `0`. Conversely, sending `|mᵢ| → ∞` independently along each coordinate axis concentrates the total unit mass in arbitrarily small neighborhoods of `r₀`, yielding the weak `δ₃(r - r₀)` localization limit.
- **Formalization & counterexample**: `tendsto_integral_normalizedCornerState_mul`, `tendsto_integral_normalizedCornerState_mul_independent`, and `tendsto_integral_normalizedCornerState_mul_ray` in `CornerLocalization.lean` prove the weak `δ₃(r - r₀)` limit as `|mᵢ| → ∞` independently, and `Papers.arxiv_2211_02362.erratum_delta_limit_direction` in `Papers/arxiv_2211_02362/Errata.lean` proves that under `m = (n + 1)⁻¹ • m₀` (`mᵢ → 0`) with `φ = 1_{[0,1]³}` (`φ(0) = 1`), the octant `L²` density integral converges to `0 ≠ 1`.
