module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarina M. Sutter, Klaas J. H. Giesbertz,
   "One-body reduced density-matrix functional theory for the canonical ensemble",
   arXiv:2209.11663 (v1), https://arxiv.org/abs/2209.11663, DOI:
   https://doi.org/10.1103/PhysRevA.107.022210. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11663.NRepresentability
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Gibbs Variational Principle, Strict Concavity, and Mermin's Theorem for Canonical 1RDMFT

This module establishes the variational characterization of the canonical Gibbs state, the
gauge-fixed invertibility of the potential-to-state and potential-to-1RDM maps (Mermin's theorem),
the strict concavity of the equilibrium Helmholtz free energy and von Neumann entropy, the strict
convexity of the Helmholtz functional, and the Hilbert–Schmidt Lipschitz continuity of the energy
functional, following Sutter and Giesbertz (`arXiv:2209.11663v1`, Sections III–V) under standard
Lean axioms.

## Main declarations

- `nonempty_configIndex_of_valid`, `canonicalHamiltonian_isHermitian`, `partitionFunction_pos`,
  `gibbsDensityOp_eq_inv_partitionFunction_smul_exp`, `gibbsDensityOp_mem_posDefDensityOperators`,
  `gibbsDensityOp_mem_densityOperators`, `cfc_log_gibbsDensityOp`: nonemptiness of the canonical
  configuration basis, positivity of the partition function, matrix logarithm, and membership of
  the Gibbs state in the positive-definite density-matrix set.
- `helmholtz_euler_lagrange`, `helmholtzFunctional_eq_gibbsFreeEnergy_at_gibbsDensityOp`,
  `helmholtzFunctional_gibbsDensityOp_le`, `helmholtzFunctional_eq_iff_eq_gibbsDensityOp`:
  Euler–Lagrange stationarity and unique global minimization of the Helmholtz functional by the
  Gibbs density operator.
- `gibbsDensity_eq_iff_sub_eq_smul_one`,
  `gibbsDensityOp_eq_iff_canonicalHamiltonian_sub_eq_smul_one`, `gibbsDensityOp_add_smul_one`,
  `gibbsOneRDM_add_smul_one`, `gibbsDensityOp_injOn_tracelessPotentials`: characterization of
  Hamiltonians sharing a Gibbs state up to a scalar shift, gauge invariance under constant
  potential shifts, and injectivity on traceless Hermitian potentials.
- `equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp`,
  `equilibriumHelmholtz_eq_csInf_posDefDensityOperators`,
  `equilibriumHelmholtz_eq_neg_inv_mul_log_partitionFunction`,
  `helmholtzFunctional_eq_iff_eq_gibbsDensityOp_at_equilibrium`,
  `equilibriumHelmholtz_concaveOn_hermitianMatrices`,
  `equilibriumHelmholtz_strictConcaveOn_tracelessPotentials`: variational equalities and strict
  concavity of the equilibrium Helmholtz free energy.
- `energyFunctional_sub_potential`, `helmholtzFunctional_sub_potential`,
  `gibbsOneRDM_injOn_tracelessPotentials`: potential-shift identities and Mermin's theorem on
  the invertibility of the potential-to-1RDM map on traceless potentials.
- `entropyFunctional_strictConcaveOn_densityOperators`,
  `helmholtzFunctional_strictConvexOn_densityOperators`: strict concavity of the von Neumann
  entropy and strict convexity of the Helmholtz functional on `N`-particle density operators.
- `abs_energyFunctional_sub_le_hilbertSchmidtNorm`: Cauchy–Schwarz Lipschitz bound for the energy
  functional with respect to the Hilbert–Schmidt norm.

## Source correspondence

- `CanonicalRDMFT.tex` (`arXiv:2209.11663v1`):
  - Section II (Eq. (3), `line 242`) and Section V (Proposition V.3, `lines 554–563`):
    `abs_energyFunctional_sub_le_hilbertSchmidtNorm`.
  - Section III (Eqs. (7)–(11), `lines 280–316`): `partitionFunction_pos`,
    `gibbsDensityOp_eq_inv_partitionFunction_smul_exp`, `helmholtz_euler_lagrange`,
    `helmholtzFunctional_eq_gibbsFreeEnergy_at_gibbsDensityOp`,
    `helmholtzFunctional_gibbsDensityOp_le`, `helmholtzFunctional_eq_iff_eq_gibbsDensityOp`.
  - Section IV (Theorem IV.1, Remark 1, Corollary 1, Theorem IV.2, Theorem IV.3, Theorem IV.4,
    Corollary 2; `lines 342–447`): `gibbsDensityOp_eq_iff_canonicalHamiltonian_sub_eq_smul_one`,
    `gibbsDensityOp_add_smul_one`, `gibbsDensityOp_injOn_tracelessPotentials`,
    `equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp`,
    `equilibriumHelmholtz_eq_csInf_posDefDensityOperators`,
    `equilibriumHelmholtz_eq_neg_inv_mul_log_partitionFunction`,
    `equilibriumHelmholtz_strictConcaveOn_tracelessPotentials`,
    `gibbsOneRDM_injOn_tracelessPotentials`,
    `entropyFunctional_strictConcaveOn_densityOperators`,
    `helmholtzFunctional_strictConvexOn_densityOperators`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2209_11663

/-! ### Gibbs state positivity, Euler–Lagrange stationarity, and global minimization -/

/-- The canonical `N`-particle configuration basis is nonempty under valid bosonic (`1 ≤ N`,
`1 ≤ Nb`) or fermionic (`1 ≤ N < Nb`) particle-number bounds. -/
theorem nonempty_configIndex_of_valid {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    Nonempty (ConfigIndex s Nb N) := by
  rcases hs with ⟨rfl, _, hNb⟩ | ⟨rfl, _, hNNb⟩
  · exact ⟨⟨fun _ ↦ ⟨0, by omega⟩, monotone_const⟩⟩
  · exact ⟨⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ hab ↦ hab⟩⟩

/-- The full `N`-particle Hamiltonian `Ĥ_v = Ĥ_0 + V̂_v` is Hermitian whenever both the reference
Hamiltonian `H₀` and the one-body potential `v` are Hermitian. -/
theorem canonicalHamiltonian_isHermitian {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    {v : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hH₀ : H₀.IsHermitian) (hv : v.IsHermitian) :
    (canonicalHamiltonian s Nb N H₀ v).IsHermitian := by
  rw [canonicalHamiltonian_def]
  exact hH₀.add (oneBodyPotentialOp_isHermitian hv)

/-- The canonical partition function `Z[v] = Re Tr(exp(-β Ĥ_v))` is strictly positive on a
nonempty configuration space whenever `H₀` and `v` are Hermitian. -/
theorem partitionFunction_pos {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    0 < partitionFunction s Nb N H₀ β v := by
  rw [partitionFunction_def]
  exact ((canonicalHamiltonian_isHermitian hH₀ hv).smul
    (IsSelfAdjoint.all β)).neg.re_trace_exp_pos

/-- Explicit exponential normalization formula `ρ̂_v = Z[v]⁻¹ • exp(-β Ĥ_v)` for the canonical
Gibbs density-matrix operator. -/
theorem gibbsDensityOp_eq_inv_partitionFunction_smul_exp
    {s : ParticleStatistics} {Nb N : ℕ}
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    gibbsDensityOp s Nb N H₀ β v =
      (partitionFunction s Nb N H₀ β v)⁻¹ •
        NormedSpace.exp (-(β • canonicalHamiltonian s Nb N H₀ v)) := by
  rw [gibbsDensityOp_def, Matrix.gibbsDensity_def, inv_inv, ← partitionFunction_def]

/-- Positive-definite `N`-particle density operators form a subset of all `N`-particle density
operators. -/
theorem posDefDensityOperators_subset_densityOperators (s : ParticleStatistics) (Nb N : ℕ) :
    posDefDensityOperators s Nb N ⊆ densityOperators s Nb N := by
  intro ρ hρ
  rw [mem_posDefDensityOperators_iff] at hρ
  rw [mem_densityOperators_iff, Matrix.isDensityMatrix_iff]
  exact ⟨hρ.1.posSemidef, hρ.2⟩

/-- The `N`-particle density-matrix set `𝒫̄_{N,±}` is convex over `ℝ`. -/
theorem convex_densityOperators (s : ParticleStatistics) (Nb N : ℕ) :
    Convex ℝ (densityOperators s Nb N) := by
  have heq : densityOperators s Nb N =
      {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ | ρ.IsDensityMatrix} :=
    Set.ext fun _ ↦ mem_densityOperators_iff
  rw [heq]
  exact Matrix.convex_setOf_isDensityMatrix

/-- For Hermitian `H₀` and `v` on a nonempty configuration space, the canonical Gibbs state `ρ̂_v`
is positive definite and has unit trace, hence lies in `𝒫_{N,±}`. -/
theorem gibbsDensityOp_mem_posDefDensityOperators {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    gibbsDensityOp s Nb N H₀ β v ∈ posDefDensityOperators s Nb N := by
  rw [mem_posDefDensityOperators_iff, gibbsDensityOp_def]
  have hH := canonicalHamiltonian_isHermitian hH₀ hv
  exact ⟨hH.posDef_gibbsDensity β⁻¹, (hH.isDensityMatrix_gibbsDensity β⁻¹).trace⟩

/-- For Hermitian `H₀` and `v` on a nonempty configuration space, the canonical Gibbs state `ρ̂_v`
is an `N`-particle density operator in `𝒫̄_{N,±}`. -/
theorem gibbsDensityOp_mem_densityOperators {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    gibbsDensityOp s Nb N H₀ β v ∈ densityOperators s Nb N :=
  posDefDensityOperators_subset_densityOperators s Nb N
    (gibbsDensityOp_mem_posDefDensityOperators hH₀ β hv)

/-- Matrix logarithm of the canonical Gibbs density operator:
`log ρ̂_v = -β Ĥ_v - log(Z[v]) • 1`. -/
theorem cfc_log_gibbsDensityOp {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    cfc Real.log (gibbsDensityOp s Nb N H₀ β v) =
      -(β • canonicalHamiltonian s Nb N H₀ v) -
        Real.log (partitionFunction s Nb N H₀ β v) • 1 := by
  rw [gibbsDensityOp_def, (canonicalHamiltonian_isHermitian hH₀ hv).cfc_log_gibbsDensity,
    inv_inv, ← partitionFunction_def]

/-- First-order Euler–Lagrange stationarity identity for the Helmholtz functional at the Gibbs
state `ρ̂_v` along any traceless variation `δρ`. -/
theorem helmholtz_euler_lagrange {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian)
    {δρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hδρ : δρ.trace = 0) :
    (δρ * (canonicalHamiltonian s Nb N H₀ v +
      (β⁻¹ : ℝ) • cfc Real.log (gibbsDensityOp s Nb N H₀ β v))).trace +
      (β⁻¹ : ℂ) * δρ.trace = 0 := by
  rw [cfc_log_gibbsDensityOp hH₀ β hv]
  have hcancel :
      canonicalHamiltonian s Nb N H₀ v +
        (β⁻¹ : ℝ) • (-(β • canonicalHamiltonian s Nb N H₀ v) -
          Real.log (partitionFunction s Nb N H₀ β v) •
            (1 : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)) =
        -(β⁻¹ * Real.log (partitionFunction s Nb N H₀ β v)) •
          (1 : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) := by
    rw [smul_sub, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, neg_smul]
    abel
  rw [hcancel, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hδρ, smul_zero, mul_zero,
    add_zero]

private theorem helmholtzFunctional_eq_re_trace_sub {s : ParticleStatistics} {Nb N : ℕ}
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    helmholtzFunctional s Nb N H₀ β v ρ =
      RCLike.re (canonicalHamiltonian s Nb N H₀ v * ρ).trace - β⁻¹ * ρ.vonNeumannEntropy := by
  rw [helmholtzFunctional_def, energyFunctional_def, entropyFunctional_def,
    Matrix.trace_mul_comm ρ]

private theorem gibbsFreeEnergy_canonicalHamiltonian {s : ParticleStatistics} {Nb N : ℕ}
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix.gibbsFreeEnergy (canonicalHamiltonian s Nb N H₀ v) β⁻¹ =
      -β⁻¹ * Real.log (partitionFunction s Nb N H₀ β v) := by
  rw [Matrix.gibbsFreeEnergy_def, inv_inv, ← partitionFunction_def]

/-- Evaluating the Helmholtz functional `Ω_v` at the Gibbs density operator `ρ̂_v` yields
`-β⁻¹ log Z[v]`. -/
theorem helmholtzFunctional_eq_gibbsFreeEnergy_at_gibbsDensityOp
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    helmholtzFunctional s Nb N H₀ β v (gibbsDensityOp s Nb N H₀ β v) =
      -β⁻¹ * Real.log (partitionFunction s Nb N H₀ β v) := by
  rw [helmholtzFunctional_eq_re_trace_sub, gibbsDensityOp_def,
    (canonicalHamiltonian_isHermitian hH₀ hv).gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy
      (inv_pos.mpr hβ),
    gibbsFreeEnergy_canonicalHamiltonian]

/-- Gibbs variational inequality: the Gibbs density operator `ρ̂_v` minimizes the Helmholtz
functional `Ω_v` over all `N`-particle density operators `ρ ∈ 𝒫̄_{N,±}`. -/
theorem helmholtzFunctional_gibbsDensityOp_le
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian)
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) :
    helmholtzFunctional s Nb N H₀ β v (gibbsDensityOp s Nb N H₀ β v) ≤
      helmholtzFunctional s Nb N H₀ β v ρ := by
  have hρD : ρ.IsDensityMatrix := mem_densityOperators_iff.mp hρ
  have : Nonempty (ConfigIndex s Nb N) := hρD.nonempty
  rw [helmholtzFunctional_eq_gibbsFreeEnergy_at_gibbsDensityOp hH₀ hβ hv,
    ← gibbsFreeEnergy_canonicalHamiltonian, helmholtzFunctional_eq_re_trace_sub]
  exact (canonicalHamiltonian_isHermitian hH₀ hv).gibbsFreeEnergy_le (inv_pos.mpr hβ) hρD

/-- Uniqueness of the Gibbs minimizer: a density operator `ρ ∈ 𝒫̄_{N,±}` attains the value of
`Ω_v` at `ρ̂_v` if and only if `ρ = ρ̂_v`. -/
theorem helmholtzFunctional_eq_iff_eq_gibbsDensityOp
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian)
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) :
    helmholtzFunctional s Nb N H₀ β v ρ =
      helmholtzFunctional s Nb N H₀ β v (gibbsDensityOp s Nb N H₀ β v) ↔
        ρ = gibbsDensityOp s Nb N H₀ β v := by
  have hρD : ρ.IsDensityMatrix := mem_densityOperators_iff.mp hρ
  have : Nonempty (ConfigIndex s Nb N) := hρD.nonempty
  rw [helmholtzFunctional_eq_gibbsFreeEnergy_at_gibbsDensityOp hH₀ hβ hv,
    ← gibbsFreeEnergy_canonicalHamiltonian, helmholtzFunctional_eq_re_trace_sub,
    gibbsDensityOp_def]
  exact (canonicalHamiltonian_isHermitian hH₀ hv).gibbsFreeEnergy_eq_iff (inv_pos.mpr hβ) hρD

/-! ### Invertibility of the Hamiltonian-to-state and potential-to-state maps -/

/-- Two Hermitian Hamiltonians yield the same Gibbs density matrix at positive inverse temperature
`β > 0` if and only if their difference is a real scalar multiple of the identity matrix. -/
theorem gibbsDensity_eq_iff_sub_eq_smul_one
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H₁ H₂ : Matrix m m ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    Matrix.gibbsDensity H₁ β⁻¹ = Matrix.gibbsDensity H₂ β⁻¹ ↔ ∃ c : ℝ, H₁ - H₂ = c • 1 := by
  constructor
  · intro heq
    have hlog := congrArg (cfc Real.log) heq
    rw [hH₁.cfc_log_gibbsDensity, hH₂.cfc_log_gibbsDensity, inv_inv] at hlog
    set Z₁ : ℝ := RCLike.re (NormedSpace.exp (-(β • H₁))).trace
    set Z₂ : ℝ := RCLike.re (NormedSpace.exp (-(β • H₂))).trace
    have hβsub : β • (H₁ - H₂) = (Real.log Z₂ - Real.log Z₁) • (1 : Matrix m m ℂ) := by
      rw [smul_sub, sub_smul]
      have hmove :
          β • H₁ - β • H₂ =
            (-(β • H₂) - Real.log Z₂ • (1 : Matrix m m ℂ)) -
              (-(β • H₁) - Real.log Z₁ • (1 : Matrix m m ℂ)) +
              (Real.log Z₂ • (1 : Matrix m m ℂ) - Real.log Z₁ • (1 : Matrix m m ℂ)) := by
        abel
      rw [hmove, ← hlog, sub_self, zero_add]
    refine ⟨β⁻¹ * (Real.log Z₂ - Real.log Z₁), ?_⟩
    calc
      H₁ - H₂ = (β⁻¹ * β) • (H₁ - H₂) := by rw [inv_mul_cancel₀ hβ.ne', one_smul]
      _ = β⁻¹ • (β • (H₁ - H₂)) := mul_smul β⁻¹ β _
      _ = β⁻¹ • ((Real.log Z₂ - Real.log Z₁) • (1 : Matrix m m ℂ)) := by rw [hβsub]
      _ = (β⁻¹ * (Real.log Z₂ - Real.log Z₁)) • (1 : Matrix m m ℂ) := smul_smul _ _ _
  · rintro ⟨c, hc⟩
    have hH₁_eq : H₁ = H₂ + c • (1 : Matrix m m ℂ) := by
      rw [← hc]
      abel
    set K₂ : Matrix m m ℂ := -(β • H₂)
    set s : ℝ := -(β * c)
    have hexp :
        NormedSpace.exp (-(β • H₁)) = Real.exp s • NormedSpace.exp K₂ := by
      have harg : -(β • H₁) = K₂ + s • (1 : Matrix m m ℂ) := by
        simp only [hH₁_eq, K₂, s, smul_add, smul_smul, neg_add_rev, neg_smul]
        abel
      have hcomm : Commute K₂ (s • (1 : Matrix m m ℂ)) :=
        (Commute.one_right K₂).smul_right s
      have hsc : (s • (1 : Matrix m m ℂ)).IsHermitian :=
        Matrix.isHermitian_one.smul (IsSelfAdjoint.all s)
      rw [harg, Matrix.exp_add_of_commute _ _ hcomm, ← hsc.cfc_exp,
        ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one]
    rw [Matrix.gibbsDensity_def, Matrix.gibbsDensity_def, inv_inv, hexp]
    set Z₂ : ℝ := RCLike.re (NormedSpace.exp K₂).trace
    have htr : RCLike.re (Real.exp s • NormedSpace.exp K₂).trace = Real.exp s * Z₂ := by
      rw [Matrix.trace_smul, RCLike.smul_re]
    rw [htr, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (Real.exp_pos s).ne']

/-- Two canonical `N`-particle Hamiltonians yield the same Gibbs density operator at `β > 0` if
and only if they differ by a real scalar multiple of the identity operator. -/
theorem gibbsDensityOp_eq_iff_canonicalHamiltonian_sub_eq_smul_one
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ H₀' : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hH₀ : H₀.IsHermitian) (hH₀' : H₀'.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {v₁ v₂ : Matrix (Fin Nb) (Fin Nb) ℂ} (hv₁ : v₁.IsHermitian) (hv₂ : v₂.IsHermitian) :
    gibbsDensityOp s Nb N H₀ β v₁ = gibbsDensityOp s Nb N H₀' β v₂ ↔
      ∃ c : ℝ,
        canonicalHamiltonian s Nb N H₀ v₁ - canonicalHamiltonian s Nb N H₀' v₂ = c • 1 := by
  rw [gibbsDensityOp_def, gibbsDensityOp_def]
  exact gibbsDensity_eq_iff_sub_eq_smul_one (canonicalHamiltonian_isHermitian hH₀ hv₁)
    (canonicalHamiltonian_isHermitian hH₀' hv₂) hβ

private theorem canonicalHamiltonian_sub_potential (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v₁ v₂ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    canonicalHamiltonian s Nb N H₀ v₁ - canonicalHamiltonian s Nb N H₀ v₂ =
      oneBodyPotentialOp s Nb N (v₁ - v₂) := by
  rw [canonicalHamiltonian_def, canonicalHamiltonian_def, add_sub_add_left_eq_sub,
    ← oneBodyPotentialOp_sub]

/-- Gauge invariance of the Gibbs density operator: shifting the one-body potential `v` by a real
scalar multiple `c • 1` of the one-body identity leaves `ρ̂_v` unchanged. -/
theorem gibbsDensityOp_add_smul_one {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) (c : ℝ) :
    gibbsDensityOp s Nb N H₀ β (v + c • 1) = gibbsDensityOp s Nb N H₀ β v := by
  have hvc : (v + c • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)).IsHermitian :=
    hv.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  rw [gibbsDensityOp_eq_iff_canonicalHamiltonian_sub_eq_smul_one hH₀ hH₀ hβ hvc hv]
  refine ⟨c * (N : ℝ), ?_⟩
  rw [canonicalHamiltonian_sub_potential, add_sub_cancel_left]
  have hc1 : c • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) =
      (c : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hc1, oneBodyPotentialOp_smul_one]
  ext I J
  simp [Complex.real_smul]

/-- Gauge invariance of the Gibbs 1RDM: shifting the one-body potential `v` by `c • 1` leaves
`γ_v` unchanged. -/
theorem gibbsOneRDM_add_smul_one {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) (c : ℝ) :
    gibbsOneRDM s Nb N H₀ β (v + c • 1) = gibbsOneRDM s Nb N H₀ β v := by
  rw [gibbsOneRDM_def, gibbsOneRDM_def, gibbsDensityOp_add_smul_one hH₀ hβ hv c]

/-- Injectivity of the potential-to-state map `v ↦ ρ̂_v` on the space `𝒱` of traceless Hermitian
one-body potentials. -/
theorem gibbsDensityOp_injOn_tracelessPotentials {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    Set.InjOn (gibbsDensityOp s Nb N H₀ β) (tracelessPotentials Nb) := by
  have : Nonempty (ConfigIndex s Nb N) := nonempty_configIndex_of_valid hs
  intro v₁ hv₁ v₂ hv₂ heq
  have hv₁H : v₁.IsHermitian := (mem_tracelessPotentials_iff.mp hv₁).1
  have hv₂H : v₂.IsHermitian := (mem_tracelessPotentials_iff.mp hv₂).1
  rcases (gibbsDensityOp_eq_iff_canonicalHamiltonian_sub_eq_smul_one hH₀ hH₀ hβ hv₁H hv₂H).mp heq
    with ⟨c, hc⟩
  rw [canonicalHamiltonian_sub_potential] at hc
  have hc' : oneBodyPotentialOp s Nb N (v₁ - v₂) =
      (c : ℂ) • (1 : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) := by
    rw [hc]
    ext I J
    simp [Complex.real_smul]
  have hsub : v₁ - v₂ ∈ tracelessPotentials Nb := (tracelessPotentials Nb).sub_mem hv₁ hv₂
  exact sub_eq_zero.mp (oneBodyPotentialOp_injective_on_tracelessPotentials hsub hc' hs).1

/-! ### Variational equalities and strict concavity of the equilibrium Helmholtz free energy -/

private theorem isLeast_helmholtzFunctional_densityOperators
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    IsLeast (helmholtzFunctional s Nb N H₀ β v '' densityOperators s Nb N)
      (helmholtzFunctional s Nb N H₀ β v (gibbsDensityOp s Nb N H₀ β v)) := by
  refine ⟨⟨gibbsDensityOp s Nb N H₀ β v, gibbsDensityOp_mem_densityOperators hH₀ β hv, rfl⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact helmholtzFunctional_gibbsDensityOp_le hH₀ hβ hv hρ

private theorem isLeast_helmholtzFunctional_posDefDensityOperators
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    IsLeast (helmholtzFunctional s Nb N H₀ β v '' posDefDensityOperators s Nb N)
      (helmholtzFunctional s Nb N H₀ β v (gibbsDensityOp s Nb N H₀ β v)) := by
  refine ⟨⟨gibbsDensityOp s Nb N H₀ β v,
    gibbsDensityOp_mem_posDefDensityOperators hH₀ β hv, rfl⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact helmholtzFunctional_gibbsDensityOp_le hH₀ hβ hv
    (posDefDensityOperators_subset_densityOperators s Nb N hρ)

/-- Attainment of the equilibrium Helmholtz free energy `Ω_{N,±}[v]` at the Gibbs state `ρ̂_v`. -/
theorem equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    equilibriumHelmholtz s Nb N H₀ β v =
      helmholtzFunctional s Nb N H₀ β v (gibbsDensityOp s Nb N H₀ β v) := by
  rw [equilibriumHelmholtz_def]
  exact (isLeast_helmholtzFunctional_densityOperators hH₀ hβ hv).csInf_eq

/-- Minimizing the Helmholtz functional over all density operators `𝒫̄_{N,±}` coincides with
minimizing over the positive-definite density operators `𝒫_{N,±}`. -/
theorem equilibriumHelmholtz_eq_csInf_posDefDensityOperators
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    equilibriumHelmholtz s Nb N H₀ β v =
      sInf (helmholtzFunctional s Nb N H₀ β v '' posDefDensityOperators s Nb N) := by
  rw [equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv]
  exact (isLeast_helmholtzFunctional_posDefDensityOperators hH₀ hβ hv).csInf_eq.symm

/-- Partition-function identity `Ω_{N,±}[v] = -β⁻¹ log Z[v]` for the equilibrium Helmholtz free
energy. -/
theorem equilibriumHelmholtz_eq_neg_inv_mul_log_partitionFunction
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    equilibriumHelmholtz s Nb N H₀ β v =
      -β⁻¹ * Real.log (partitionFunction s Nb N H₀ β v) := by
  rw [equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv,
    helmholtzFunctional_eq_gibbsFreeEnergy_at_gibbsDensityOp hH₀ hβ hv]

/-- A density operator `ρ ∈ 𝒫̄_{N,±}` attains the equilibrium free energy `Ω_{N,±}[v]` if and only
if `ρ` equals the Gibbs state `ρ̂_v`. -/
theorem helmholtzFunctional_eq_iff_eq_gibbsDensityOp_at_equilibrium
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian)
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) :
    helmholtzFunctional s Nb N H₀ β v ρ = equilibriumHelmholtz s Nb N H₀ β v ↔
      ρ = gibbsDensityOp s Nb N H₀ β v := by
  have : Nonempty (ConfigIndex s Nb N) := (mem_densityOperators_iff.mp hρ).nonempty
  rw [equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv,
    helmholtzFunctional_eq_iff_eq_gibbsDensityOp hH₀ hβ hv hρ]

/-- The equilibrium Helmholtz free energy `Ω_{N,±}[v]` bounds `Ω_v[ρ]` from below for every
density operator `ρ ∈ 𝒫̄_{N,±}`. -/
theorem equilibriumHelmholtz_le_helmholtzFunctional
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian)
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) :
    equilibriumHelmholtz s Nb N H₀ β v ≤ helmholtzFunctional s Nb N H₀ β v ρ := by
  have : Nonempty (ConfigIndex s Nb N) := (mem_densityOperators_iff.mp hρ).nonempty
  rw [equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv]
  exact helmholtzFunctional_gibbsDensityOp_le hH₀ hβ hv hρ

/-- Strict variational bound: for any density operator `ρ ∈ 𝒫̄_{N,±}` distinct from the Gibbs
state `ρ̂_v`, `Ω_{N,±}[v] < Ω_v[ρ]`. -/
theorem equilibriumHelmholtz_lt_helmholtzFunctional_of_ne
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian)
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) (hne : ρ ≠ gibbsDensityOp s Nb N H₀ β v) :
    equilibriumHelmholtz s Nb N H₀ β v < helmholtzFunctional s Nb N H₀ β v ρ := by
  refine lt_of_le_of_ne (equilibriumHelmholtz_le_helmholtzFunctional hH₀ hβ hv hρ) ?_
  intro heq
  exact hne ((helmholtzFunctional_eq_iff_eq_gibbsDensityOp_at_equilibrium hH₀ hβ hv hρ).mp
    heq.symm)

private theorem helmholtzFunctional_affine_potential
    {s : ParticleStatistics} {Nb N : ℕ}
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v₁ v₂ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    {a b : ℝ} (hab : a + b = 1) :
    helmholtzFunctional s Nb N H₀ β (a • v₁ + b • v₂) ρ =
      a * helmholtzFunctional s Nb N H₀ β v₁ ρ + b * helmholtzFunctional s Nb N H₀ β v₂ ρ := by
  have hH :
      canonicalHamiltonian s Nb N H₀ (a • v₁ + b • v₂) =
        a • canonicalHamiltonian s Nb N H₀ v₁ + b • canonicalHamiltonian s Nb N H₀ v₂ := by
    rw [canonicalHamiltonian_def, canonicalHamiltonian_def, canonicalHamiltonian_def,
      oneBodyPotentialOp_add, oneBodyPotentialOp_smul, oneBodyPotentialOp_smul]
    calc
      H₀ + (a • oneBodyPotentialOp s Nb N v₁ + b • oneBodyPotentialOp s Nb N v₂) =
          (a + b) • H₀ + (a • oneBodyPotentialOp s Nb N v₁ +
            b • oneBodyPotentialOp s Nb N v₂) := by rw [hab, one_smul]
      _ = a • (H₀ + oneBodyPotentialOp s Nb N v₁) +
          b • (H₀ + oneBodyPotentialOp s Nb N v₂) := by
          rw [add_smul, smul_add, smul_add]
          abel
  have hE :
      energyFunctional s Nb N H₀ (a • v₁ + b • v₂) ρ =
        a * energyFunctional s Nb N H₀ v₁ ρ + b * energyFunctional s Nb N H₀ v₂ ρ := by
    rw [energyFunctional_def, energyFunctional_def, energyFunctional_def, hH, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      map_add, RCLike.smul_re, RCLike.smul_re]
  rw [helmholtzFunctional_def, helmholtzFunctional_def, helmholtzFunctional_def, hE]
  linear_combination (β⁻¹ * entropyFunctional ρ) * hab

/-- Concavity of the equilibrium Helmholtz free energy `v ↦ Ω_{N,±}[v]` on the real subspace
`ℍ(Nb)` of Hermitian one-body potentials. -/
theorem equilibriumHelmholtz_concaveOn_hermitianMatrices
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    ConcaveOn ℝ (hermitianMatrices Nb : Set (Matrix (Fin Nb) (Fin Nb) ℂ))
      (equilibriumHelmholtz s Nb N H₀ β) := by
  refine ⟨(hermitianMatrices Nb).convex, ?_⟩
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  have hv₁H : v₁.IsHermitian := mem_hermitianMatrices_iff.mp hv₁
  have hv₂H : v₂.IsHermitian := mem_hermitianMatrices_iff.mp hv₂
  have hvH : (a • v₁ + b • v₂).IsHermitian :=
    mem_hermitianMatrices_iff.mp ((hermitianMatrices Nb).convex hv₁ hv₂ ha hb hab)
  set ρ := gibbsDensityOp s Nb N H₀ β (a • v₁ + b • v₂)
  have hρ : ρ ∈ densityOperators s Nb N := gibbsDensityOp_mem_densityOperators hH₀ β hvH
  have h₁ := equilibriumHelmholtz_le_helmholtzFunctional hH₀ hβ hv₁H hρ
  have h₂ := equilibriumHelmholtz_le_helmholtzFunctional hH₀ hβ hv₂H hρ
  rw [equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hvH]
  change a * equilibriumHelmholtz s Nb N H₀ β v₁ + b * equilibriumHelmholtz s Nb N H₀ β v₂ ≤
    helmholtzFunctional s Nb N H₀ β (a • v₁ + b • v₂) ρ
  rw [helmholtzFunctional_affine_potential H₀ β v₁ v₂ ρ hab]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Strict concavity of the equilibrium Helmholtz free energy `v ↦ Ω_{N,±}[v]` on the space `𝒱`
of traceless Hermitian one-body potentials. -/
theorem equilibriumHelmholtz_strictConcaveOn_tracelessPotentials
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    StrictConcaveOn ℝ (tracelessPotentials Nb : Set (Matrix (Fin Nb) (Fin Nb) ℂ))
      (equilibriumHelmholtz s Nb N H₀ β) := by
  have : Nonempty (ConfigIndex s Nb N) := nonempty_configIndex_of_valid hs
  refine ⟨(tracelessPotentials Nb).convex, ?_⟩
  intro v₁ hv₁ v₂ hv₂ hv₁₂ a b ha hb hab
  have hv₁H : v₁.IsHermitian := (mem_tracelessPotentials_iff.mp hv₁).1
  have hv₂H : v₂.IsHermitian := (mem_tracelessPotentials_iff.mp hv₂).1
  have hv_mem : a • v₁ + b • v₂ ∈ tracelessPotentials Nb :=
    (tracelessPotentials Nb).convex hv₁ hv₂ ha.le hb.le hab
  have hvH : (a • v₁ + b • v₂).IsHermitian := (mem_tracelessPotentials_iff.mp hv_mem).1
  set ρ := gibbsDensityOp s Nb N H₀ β (a • v₁ + b • v₂)
  have hρ : ρ ∈ densityOperators s Nb N := gibbsDensityOp_mem_densityOperators hH₀ β hvH
  rw [equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hvH]
  change a * equilibriumHelmholtz s Nb N H₀ β v₁ + b * equilibriumHelmholtz s Nb N H₀ β v₂ <
    helmholtzFunctional s Nb N H₀ β (a • v₁ + b • v₂) ρ
  rw [helmholtzFunctional_affine_potential H₀ β v₁ v₂ ρ hab]
  by_cases hρ₁ : ρ = gibbsDensityOp s Nb N H₀ β v₁
  · have hρ₂ : ρ ≠ gibbsDensityOp s Nb N H₀ β v₂ := by
      intro hρ₂
      exact hv₁₂ (gibbsDensityOp_injOn_tracelessPotentials hH₀ hβ hs hv₁ hv₂ (hρ₁.symm.trans hρ₂))
    have h₁ := equilibriumHelmholtz_le_helmholtzFunctional hH₀ hβ hv₁H hρ
    have h₂ := equilibriumHelmholtz_lt_helmholtzFunctional_of_ne hH₀ hβ hv₂H hρ hρ₂
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le, mul_lt_mul_of_pos_left h₂ hb]
  · have h₁ := equilibriumHelmholtz_lt_helmholtzFunctional_of_ne hH₀ hβ hv₁H hρ hρ₁
    have h₂ := equilibriumHelmholtz_le_helmholtzFunctional hH₀ hβ hv₂H hρ
    nlinarith [mul_lt_mul_of_pos_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb.le]

/-! ### Potential-shift identities and Mermin's theorem -/

/-- Potential-difference identity `E_{v₁}[ρ̂] = E_{v₂}[ρ̂] + Re tr((v₁ - v₂) γ[ρ̂])` for the
energy functional. -/
theorem energyFunctional_sub_potential (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v₁ v₂ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    energyFunctional s Nb N H₀ v₁ ρ =
      energyFunctional s Nb N H₀ v₂ ρ + traceInner (v₁ - v₂) (oneRDM ρ) := by
  have hdiff :
      energyFunctional s Nb N H₀ v₁ ρ - energyFunctional s Nb N H₀ v₂ ρ =
        traceInner (v₁ - v₂) (oneRDM ρ) := by
    rw [energyFunctional_def, energyFunctional_def, ← map_sub, ← Matrix.trace_sub,
      ← Matrix.mul_sub, canonicalHamiltonian_sub_potential,
      re_trace_mul_oneBodyPotentialOp_eq_re_trace_mul_oneRDM, traceInner_apply]
  linarith

/-- Potential-difference identity `Ω_{v₁}[ρ̂] = Ω_{v₂}[ρ̂] + Re tr((v₁ - v₂) γ[ρ̂])` for the
Helmholtz functional. -/
theorem helmholtzFunctional_sub_potential (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v₁ v₂ : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    helmholtzFunctional s Nb N H₀ β v₁ ρ =
      helmholtzFunctional s Nb N H₀ β v₂ ρ + traceInner (v₁ - v₂) (oneRDM ρ) := by
  rw [helmholtzFunctional_def, helmholtzFunctional_def,
    energyFunctional_sub_potential s Nb N H₀ v₁ v₂ ρ]
  ring

/-- Mermin's theorem for canonical-ensemble 1RDMFT: the potential-to-1RDM map `v ↦ γ_v` is
injective on the space `𝒱` of traceless Hermitian one-body potentials. -/
theorem gibbsOneRDM_injOn_tracelessPotentials {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    Set.InjOn (gibbsOneRDM s Nb N H₀ β) (tracelessPotentials Nb) := by
  have : Nonempty (ConfigIndex s Nb N) := nonempty_configIndex_of_valid hs
  intro v₁ hv₁ v₂ hv₂ hγ
  by_contra hv₁₂
  have hv₁H : v₁.IsHermitian := (mem_tracelessPotentials_iff.mp hv₁).1
  have hv₂H : v₂.IsHermitian := (mem_tracelessPotentials_iff.mp hv₂).1
  set ρ₁ := gibbsDensityOp s Nb N H₀ β v₁
  set ρ₂ := gibbsDensityOp s Nb N H₀ β v₂
  have hρ₁ : ρ₁ ∈ densityOperators s Nb N := gibbsDensityOp_mem_densityOperators hH₀ β hv₁H
  have hρ₂ : ρ₂ ∈ densityOperators s Nb N := gibbsDensityOp_mem_densityOperators hH₀ β hv₂H
  have hρ₁₂ : ρ₁ ≠ ρ₂ := fun h ↦
    hv₁₂ (gibbsDensityOp_injOn_tracelessPotentials hH₀ hβ hs hv₁ hv₂ h)
  have hγ_eq : oneRDM ρ₁ = oneRDM ρ₂ := by
    simpa only [gibbsOneRDM_def, ρ₁, ρ₂] using hγ
  have hineq₁ :
      equilibriumHelmholtz s Nb N H₀ β v₂ + traceInner (v₁ - v₂) (oneRDM ρ₁) <
        equilibriumHelmholtz s Nb N H₀ β v₁ := by
    have hlt := equilibriumHelmholtz_lt_helmholtzFunctional_of_ne hH₀ hβ hv₂H hρ₁ hρ₁₂
    have heq₁ := helmholtzFunctional_sub_potential s Nb N H₀ β v₁ v₂ ρ₁
    have heq₂ := equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv₁H
    linarith
  have hineq₂ :
      equilibriumHelmholtz s Nb N H₀ β v₁ + traceInner (v₂ - v₁) (oneRDM ρ₁) <
        equilibriumHelmholtz s Nb N H₀ β v₂ := by
    have hlt := equilibriumHelmholtz_lt_helmholtzFunctional_of_ne hH₀ hβ hv₁H hρ₂ hρ₁₂.symm
    have heq₁ := helmholtzFunctional_sub_potential s Nb N H₀ β v₂ v₁ ρ₂
    have heq₂ := equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv₂H
    rw [hγ_eq]
    linarith
  have hcancel :
      traceInner (v₁ - v₂) (oneRDM ρ₁) + traceInner (v₂ - v₁) (oneRDM ρ₁) = 0 := by
    rw [traceInner_apply, traceInner_apply, ← map_add, ← Matrix.trace_add, ← Matrix.add_mul,
      sub_add_sub_cancel, sub_self, Matrix.zero_mul, Matrix.trace_zero, map_zero]
  linarith

/-! ### Strict concavity of entropy and strict convexity of the Helmholtz functional -/

/-- Strict concavity of the von Neumann entropy functional `S[ρ̂]` on the convex set `𝒫̄_{N,±}` of
`N`-particle density operators. -/
theorem entropyFunctional_strictConcaveOn_densityOperators
    (s : ParticleStatistics) (Nb N : ℕ) :
    StrictConcaveOn ℝ (densityOperators s Nb N)
      (entropyFunctional (s := s) (Nb := Nb) (N := N)) := by
  refine ⟨convex_densityOperators s Nb N, ?_⟩
  intro ρ₀ hρ₀_mem ρ₁ hρ₁_mem h₀₁ a b ha hb hab
  have hρ₀ : ρ₀.IsDensityMatrix := mem_densityOperators_iff.mp hρ₀_mem
  have hρ₁ : ρ₁.IsDensityMatrix := mem_densityOperators_iff.mp hρ₁_mem
  set ρ := a • ρ₀ + b • ρ₁
  have hρ : ρ.IsDensityMatrix := Matrix.convex_setOf_isDensityMatrix hρ₀ hρ₁ ha.le hb.le hab
  have hker₀ : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker ρ₀.mulVecLin := fun x hx ↦ by
    have h := (hρ₀.posSemidef.smul ha.le).mulVec_eq_zero_of_posSemidef_sub
      (by simpa [ρ] using hρ₁.posSemidef.smul hb.le) hx
    rw [Matrix.smul_mulVec, smul_eq_zero] at h
    exact h.resolve_left ha.ne'
  have hker₁ : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin := fun x hx ↦ by
    have h := (hρ₁.posSemidef.smul hb.le).mulVec_eq_zero_of_posSemidef_sub
      (by simpa [ρ] using hρ₀.posSemidef.smul ha.le) hx
    rw [Matrix.smul_mulVec, smul_eq_zero] at h
    exact h.resolve_left hb.ne'
  set r₀ : ℝ := -ρ₀.vonNeumannEntropy - RCLike.re (ρ₀ * cfc Real.log ρ).trace
  set r₁ : ℝ := -ρ₁.vonNeumannEntropy - RCLike.re (ρ₁ * cfc Real.log ρ).trace
  have hrel₀ : Matrix.relativeEntropy ρ₀ ρ = (r₀ : EReal) :=
    hρ₀.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₀
  have hrel₁ : Matrix.relativeEntropy ρ₁ ρ = (r₁ : EReal) :=
    hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁
  have hr₀_nn : 0 ≤ r₀ := by
    have hnn := hρ₀.relativeEntropy_nonneg hρ
    rwa [hrel₀, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
  have hr₁_nn : 0 ≤ r₁ := by
    have hnn := hρ₁.relativeEntropy_nonneg hρ
    rwa [hrel₁, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
  have hρ₀_ne_ρ : ρ₀ ≠ ρ := by
    intro heq
    have hsub : b • (ρ₀ - ρ₁) = 0 := by
      calc
        b • (ρ₀ - ρ₁) = (a + b) • ρ₀ - (a • ρ₀ + b • ρ₁) := by
          rw [add_smul, smul_sub]
          abel
        _ = ρ₀ - ρ := by rw [hab, one_smul]
        _ = 0 := sub_eq_zero.mpr heq
    rw [smul_eq_zero] at hsub
    exact h₀₁ (sub_eq_zero.mp (hsub.resolve_left hb.ne'))
  have hr₀_ne : r₀ ≠ 0 := by
    intro hr₀
    have hrel_zero : Matrix.relativeEntropy ρ₀ ρ = 0 := by rw [hrel₀, hr₀, EReal.coe_zero]
    exact hρ₀_ne_ρ ((hρ₀.relativeEntropy_eq_zero_iff hρ).mp hrel_zero)
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn hr₀_ne.symm
  have hSρ : ρ.vonNeumannEntropy = -RCLike.re (ρ * cfc Real.log ρ).trace :=
    hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hlog :
      RCLike.re (ρ * cfc Real.log ρ).trace =
        a * RCLike.re (ρ₀ * cfc Real.log ρ).trace +
          b * RCLike.re (ρ₁ * cfc Real.log ρ).trace := by
    simp only [ρ, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, map_add,
      RCLike.smul_re]
  change a * entropyFunctional ρ₀ + b * entropyFunctional ρ₁ < entropyFunctional ρ
  rw [entropyFunctional_def, entropyFunctional_def, entropyFunctional_def]
  have hmix :
      a * r₀ + b * r₁ =
        ρ.vonNeumannEntropy - (a * ρ₀.vonNeumannEntropy + b * ρ₁.vonNeumannEntropy) := by
    dsimp only [r₀, r₁]
    rw [hSρ, hlog]
    ring
  have hpos : 0 < a * r₀ + b * r₁ :=
    add_pos_of_pos_of_nonneg (mul_pos ha hr₀_pos) (mul_nonneg hb.le hr₁_nn)
  linarith

/-- Strict convexity of the Helmholtz free-energy functional `ρ̂ ↦ Ω_v[ρ̂]` on `𝒫̄_{N,±}` at
positive inverse temperature `β > 0`. -/
theorem helmholtzFunctional_strictConvexOn_densityOperators
    {s : ParticleStatistics} {Nb N : ℕ}
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    {β : ℝ} (hβ : 0 < β) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    StrictConvexOn ℝ (densityOperators s Nb N) (helmholtzFunctional s Nb N H₀ β v) := by
  refine ⟨convex_densityOperators s Nb N, ?_⟩
  intro ρ₀ hρ₀ ρ₁ hρ₁ h₀₁ a b ha hb hab
  have hS := (entropyFunctional_strictConcaveOn_densityOperators s Nb N).2 hρ₀ hρ₁ h₀₁ ha hb hab
  change a * entropyFunctional ρ₀ + b * entropyFunctional ρ₁ <
    entropyFunctional (a • ρ₀ + b • ρ₁) at hS
  have hE :
      energyFunctional s Nb N H₀ v (a • ρ₀ + b • ρ₁) =
        a * energyFunctional s Nb N H₀ v ρ₀ + b * energyFunctional s Nb N H₀ v ρ₁ := by
    rw [energyFunctional_def, energyFunctional_def, energyFunctional_def, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      map_add, RCLike.smul_re, RCLike.smul_re]
  change helmholtzFunctional s Nb N H₀ β v (a • ρ₀ + b • ρ₁) <
    a * helmholtzFunctional s Nb N H₀ β v ρ₀ + b * helmholtzFunctional s Nb N H₀ β v ρ₁
  rw [helmholtzFunctional_def, helmholtzFunctional_def, helmholtzFunctional_def, hE]
  have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
  nlinarith [mul_lt_mul_of_pos_left hS hβ_inv]

/-! ### Hilbert–Schmidt Lipschitz bound for the energy functional -/

private theorem hilbertSchmidtNorm_eq_sqrt_sum_prod {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    hilbertSchmidtNorm A = Real.sqrt (∑ p : m × m, ‖A p.1 p.2‖ ^ 2) := by
  rw [hilbertSchmidtNorm_def]
  congr 1
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  have hterm : ∀ i j : m, RCLike.re (star (A j i) * A j i) = ‖A j i‖ ^ 2 := fun i j ↦ by
    have hconj : star (A j i) * A j i = ((‖A j i‖ : ℂ) ^ 2) := RCLike.conj_mul (A j i)
    rw [hconj]
    norm_cast
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type fun p : m × m ↦ ‖A p.1 p.2‖ ^ 2).symm

/-- Cauchy–Schwarz Lipschitz bound `|E_v[ρ̂_0] - E_v[ρ̂_1]| ≤ ‖Ĥ_v‖₂ ‖ρ̂_0 - ρ̂_1‖₂` for the
energy functional with respect to the Hilbert–Schmidt norm. -/
theorem abs_energyFunctional_sub_le_hilbertSchmidtNorm
    (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ₀ ρ₁ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    |energyFunctional s Nb N H₀ v ρ₀ - energyFunctional s Nb N H₀ v ρ₁| ≤
      hilbertSchmidtNorm (canonicalHamiltonian s Nb N H₀ v) * hilbertSchmidtNorm (ρ₀ - ρ₁) := by
  set H := canonicalHamiltonian s Nb N H₀ v
  set Δ := ρ₀ - ρ₁
  have hdiff :
      energyFunctional s Nb N H₀ v ρ₀ - energyFunctional s Nb N H₀ v ρ₁ =
        RCLike.re (Δ * H).trace := by
    rw [energyFunctional_def, energyFunctional_def, ← map_sub, ← Matrix.trace_sub,
      ← Matrix.sub_mul]
  rw [hdiff, hilbertSchmidtNorm_eq_sqrt_sum_prod H, hilbertSchmidtNorm_eq_sqrt_sum_prod Δ]
  have htr : (Δ * H).trace = ∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N,
      Δ p.1 p.2 * H p.2 p.1 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]
    exact (Fintype.sum_prod_type fun p : ConfigIndex s Nb N × ConfigIndex s Nb N ↦
      Δ p.1 p.2 * H p.2 p.1).symm
  have hswap :
      (∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖H p.2 p.1‖ ^ 2) =
        ∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖H p.1 p.2‖ ^ 2 :=
    Equiv.sum_comp (Equiv.prodComm (ConfigIndex s Nb N) (ConfigIndex s Nb N))
      (fun p ↦ ‖H p.1 p.2‖ ^ 2)
  calc
    |RCLike.re (Δ * H).trace| ≤ ‖(Δ * H).trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, Δ p.1 p.2 * H p.2 p.1‖ := by rw [htr]
    _ ≤ ∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖Δ p.1 p.2 * H p.2 p.1‖ :=
      norm_sum_le _ _
    _ = ∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖H p.2 p.1‖ * ‖Δ p.1 p.2‖ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [norm_mul, mul_comm]
    _ ≤ Real.sqrt (∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖H p.2 p.1‖ ^ 2) *
          Real.sqrt (∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖Δ p.1 p.2‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun p : ConfigIndex s Nb N × ConfigIndex s Nb N ↦ ‖H p.2 p.1‖)
        (fun p : ConfigIndex s Nb N × ConfigIndex s Nb N ↦ ‖Δ p.1 p.2‖)
    _ = Real.sqrt (∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖H p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : ConfigIndex s Nb N × ConfigIndex s Nb N, ‖Δ p.1 p.2‖ ^ 2) := by
      rw [hswap]

end Papers.arxiv_2209_11663
