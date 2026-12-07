module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarina M. Sutter, Klaas J. H. Giesbertz,
   "One-body reduced density-matrix functional theory for the canonical ensemble",
   arXiv:2209.11663 (v3), https://arxiv.org/abs/2209.11663, DOI:
   https://doi.org/10.1103/PhysRevA.107.022210. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Canonical-Ensemble 1RDM Functional Theory: Core Spaces and Functionals

This module defines the fundamental spaces, states, operators, and thermodynamic functionals
for one-body reduced density-matrix functional theory (1RDMFT) in the canonical ensemble at
finite basis size `Nb` and inverse temperature `β > 0`, following Sutter and Giesbertz
(`arXiv:2209.11663v3`, Sections II–V).

## Main declarations

- `ParticleStatistics`: bosonic (`+`) vs. fermionic (`-`) particle statistics.
- `ConfigIndex`, `basisState`: canonical index set and orthonormal basis states of the bosonic
  symmetric `N`-particle space `ℋ₊^N = Sym^N(ℂ^{Nb})` and fermionic antisymmetric `N`-particle
  space `ℋ₋^N = ∧^N(ℂ^{Nb})`.
- `hermitianMatrices`, `tracelessPotentials`: the real subspace `ℍ(Nb)` of Hermitian `Nb × Nb`
  matrices and the gauge-fixed potential space `𝒱 = {v ∈ ℍ(Nb) | tr(v) = 0}`.
- `densityOperators`, `posDefDensityOperators`, `hilbertSchmidtNorm`: the closed convex set
  `𝒫̄_{N,±}` of `N`-particle density matrices, its positive-definite interior `𝒫_{N,±}`, and the
  Hilbert–Schmidt norm `‖ρ̂‖₂ = √(Re Tr(ρ̂ᴴ ρ̂))`.
- `oneBodyPotentialOp`, `creationAnnihilationPairOp`, `canonicalHamiltonian`, `gibbsDensityOp`,
  `partitionFunction`: the second-quantized one-body potential operator `V̂_v`, pairwise
  creation-annihilation operator `â†_j â_i`, full Hamiltonian `Ĥ_v = Ĥ_0 + V̂_v`, Gibbs state
  `ρ̂_v`, and canonical partition function `Z[v]`.
- `energyFunctional`, `entropyFunctional`, `helmholtzFunctional`, `equilibriumHelmholtz`:
  energy `E_v[ρ̂]`, von Neumann entropy `S[ρ̂]`, Helmholtz functional `Ω_v[ρ̂]`, and
  equilibrium free energy `Ω_{N,±}[v] = inf_{ρ̂ ∈ 𝒫̄_{N,±}} Ω_v[ρ̂]`.
- `oneRDM`, `gibbsOneRDM`, `nRepresentable1RDMs`, `openNRepresentable1RDMs`,
  `vRepresentable1RDMs`, `universalFunctional`: the one-body reduced density matrix map
  `γ[ρ̂]`, `N`-representable and strictly fractional 1RDM sets `𝒩̄_{N,±}` and `𝒩_{N,±}`,
  `v`-representable set `𝒱_{N,±}`, and universal functional `F_{N,±}[γ]`.

## Source correspondence

- `CanonicalRDMFT.tex` (`arXiv:2209.11663v3`):
  - Section II (, lines 224–276): `ParticleStatistics`, `ConfigIndex`,
    `basisState`, `densityOperators` (Eq. (2),
    `\eqref{definition set of density-matrix operators}`), `hilbertSchmidtNorm` (Eq. (3),
    `\eqref{defintion norm for density-matrix operators}`), `configKernel` (Eq. (5)),
    `creationAnnihilationPairOp`, `oneRDM`, `nRepresentable1RDMs` (Eqs. (6a)–(6b)).
  - Section III (, lines 278–339): `helmholtzFunctional`
    (Eq. (7)), `energyFunctional` (Eq. (8)), `entropyFunctional` (Eq. (9)), `gibbsDensityOp`,
    `partitionFunction` (Eq. (11)), `tracelessPotentials` (Eq. (12)), `vRepresentable1RDMs`
    (Eq. (13)), `equilibriumHelmholtz` (Eq. (14)), `universalFunctional` and
    `extendedUniversalFunctional` (Eq. (15)).
  - Section IV (`lines 366–387`): `posDefDensityOperators` (Eq. (16)), `openNRepresentable1RDMs`
    (Eqs. (19)–(20)).

## Formalization Notes

- In `arXiv:2209.11663v3`, Section IV, Eqs. (19)–(20) (`lines 384–387`) write `𝒩_{N,+}` and
  `𝒩_{N,-}` without repeating the particle-number normalization `tr(γ) = N` from Eqs. (6a)–(6b);
  `openNRepresentable1RDMs` includes `γ.trace = (N : ℂ)` to match `ri(𝒩̄_{N,±})` and Theorem V.2(i)
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2209_11663

/-- Particle statistics distinguishing bosonic (`+`, symmetric `N`-particle wavefunctions) from
fermionic (`-`, antisymmetric `N`-particle wavefunctions) systems. -/
inductive ParticleStatistics : Type
  | bosonic
  | fermionic
  deriving DecidableEq, Repr

/-- Canonical index type for an orthonormal basis of the `N`-particle Hilbert space `ℋ_{N,±}`
built from `Nb` single-particle basis orbitals: non-decreasing `N`-tuples (`Monotone`) for
bosons and strictly increasing `N`-tuples (`StrictMono`, Slater determinants) for fermions. -/
@[expose] def ConfigIndex (s : ParticleStatistics) (Nb N : ℕ) : Type :=
  match s with
  | .bosonic => {f : Fin N → Fin Nb // Monotone f}
  | .fermionic => {f : Fin N → Fin Nb // StrictMono f}

instance instFintypeConfigIndex (s : ParticleStatistics) (Nb N : ℕ) :
    Fintype (ConfigIndex s Nb N) := by
  cases s <;> dsimp only [ConfigIndex] <;> infer_instance

instance instDecidableEqConfigIndex (s : ParticleStatistics) (Nb N : ℕ) :
    DecidableEq (ConfigIndex s Nb N) := by
  cases s <;> dsimp only [ConfigIndex] <;> infer_instance

/-- Permutation orbit of a bosonic occupation tuple `f : Fin N → Fin Nb`. -/
def bosonicOrbit {Nb N : ℕ} (f : Fin N → Fin Nb) : Finset (Fin N → Fin Nb) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin N) ↦ f ∘ σ

theorem bosonicOrbit_def {Nb N : ℕ} (f : Fin N → Fin Nb) :
    bosonicOrbit f = Finset.univ.image fun σ : Equiv.Perm (Fin N) ↦ f ∘ σ := by
  rw [bosonicOrbit]

/-- Orthonormal basis wavefunction `Φ_I : (Fin N → Fin Nb) → ℂ` in the `N`-particle configuration
basis corresponding to `I : ConfigIndex s Nb N`: normalized symmetric permanent over
`bosonicOrbit` for bosons and normalized Slater determinant `(N!)⁻¹/² ∑_σ sgn(σ) δ_{x, f ∘ σ}`
for fermions. -/
def basisState {s : ParticleStatistics} {Nb N : ℕ} (I : ConfigIndex s Nb N)
    (x : Fin N → Fin Nb) : ℂ :=
  match s, I with
  | .bosonic, ⟨f, _⟩ =>
      if x ∈ bosonicOrbit f then ((Real.sqrt ((bosonicOrbit f).card : ℝ))⁻¹ : ℂ) else 0
  | .fermionic, ⟨f, _⟩ =>
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
        ∑ σ : Equiv.Perm (Fin N),
          if x = f ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0

theorem basisState_bosonic_def {Nb N : ℕ} (I : ConfigIndex .bosonic Nb N)
    (x : Fin N → Fin Nb) :
    basisState I x =
      if x ∈ bosonicOrbit I.1 then ((Real.sqrt ((bosonicOrbit I.1).card : ℝ))⁻¹ : ℂ) else 0 := by
  rw [basisState.eq_def]
  rfl

theorem basisState_fermionic_def {Nb N : ℕ} (I : ConfigIndex .fermionic Nb N)
    (x : Fin N → Fin Nb) :
    basisState I x =
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
        ∑ σ : Equiv.Perm (Fin N),
          if x = I.1 ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0 := by
  rw [basisState.eq_def]
  rfl

/-- The real subspace `ℍ(Nb)` of Hermitian `Nb × Nb` complex matrices. -/
def hermitianMatrices (Nb : ℕ) : Submodule ℝ (Matrix (Fin Nb) (Fin Nb) ℂ) where
  carrier := {A | A.IsHermitian}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c _ hA := hA.smul (IsSelfAdjoint.all c)

@[simp, grind =]
theorem mem_hermitianMatrices_iff {Nb : ℕ} {A : Matrix (Fin Nb) (Fin Nb) ℂ} :
    A ∈ hermitianMatrices Nb ↔ A.IsHermitian := by
  rw [hermitianMatrices, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]

/-- The gauge-fixed space `𝒱 = {v ∈ ℍ(Nb) | tr(v) = 0}` of traceless Hermitian one-body
potentials. -/
def tracelessPotentials (Nb : ℕ) : Submodule ℝ (Matrix (Fin Nb) (Fin Nb) ℂ) where
  carrier := {v | v.IsHermitian ∧ v.trace = 0}
  add_mem' hv hw := ⟨hv.1.add hw.1, by rw [Matrix.trace_add, hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩
  smul_mem' c _ hv := ⟨hv.1.smul (IsSelfAdjoint.all c), by
    rw [Matrix.trace_smul, hv.2, smul_zero]⟩

@[simp, grind =]
theorem mem_tracelessPotentials_iff {Nb : ℕ} {v : Matrix (Fin Nb) (Fin Nb) ℂ} :
    v ∈ tracelessPotentials Nb ↔ v.IsHermitian ∧ v.trace = 0 := by
  rw [tracelessPotentials, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]

/-- The set `𝒫̄_{N,±}` of `N`-particle density-matrix operators on `ℋ_{N,±}` (positive
semidefinite with unit trace). -/
def densityOperators (s : ParticleStatistics) (Nb N : ℕ) :
    Set (Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :=
  {ρ | ρ.IsDensityMatrix}

@[simp, grind =]
theorem mem_densityOperators_iff {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} :
    ρ ∈ densityOperators s Nb N ↔ ρ.IsDensityMatrix := by
  rw [densityOperators, Set.mem_ofPred_eq]

/-- The set `𝒫_{N,±}` of positive-definite `N`-particle density-matrix operators on `ℋ_{N,±}`
(strictly positive occupation probabilities, realized by finite-temperature Gibbs states). -/
def posDefDensityOperators (s : ParticleStatistics) (Nb N : ℕ) :
    Set (Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :=
  {ρ | ρ.PosDef ∧ ρ.trace = 1}

@[simp, grind =]
theorem mem_posDefDensityOperators_iff {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} :
    ρ ∈ posDefDensityOperators s Nb N ↔ ρ.PosDef ∧ ρ.trace = 1 := by
  rw [posDefDensityOperators, Set.mem_ofPred_eq]

/-- Hilbert–Schmidt (`L²` Schatten) norm `‖A‖₂ = √(Re Tr(Aᴴ * A))` on matrices. -/
def hilbertSchmidtNorm {m : Type*} [Fintype m] (A : Matrix m m ℂ) : ℝ :=
  Real.sqrt (RCLike.re (Aᴴ * A).trace)

theorem hilbertSchmidtNorm_def {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    hilbertSchmidtNorm A = Real.sqrt (RCLike.re (Aᴴ * A).trace) := by
  rw [hilbertSchmidtNorm]

/-- Configuration-space matrix kernel of a one-body operator `v : Matrix (Fin Nb) (Fin Nb) ℂ`
acting additively across the `N` particle slots. -/
def configOneBodyKernel {Nb N : ℕ} (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (x y : Fin N → Fin Nb) : ℂ :=
  ∑ k : Fin N, if ∀ m : Fin N, m ≠ k → x m = y m then v (x k) (y k) else 0

theorem configOneBodyKernel_def {Nb N : ℕ} (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (x y : Fin N → Fin Nb) :
    configOneBodyKernel v x y =
      ∑ k : Fin N, if ∀ m : Fin N, m ≠ k → x m = y m then v (x k) (y k) else 0 := by
  rw [configOneBodyKernel]

/-- Second-quantized one-body potential operator `V̂_v = ∑_{i,j} v_{ij} â†_i â_j` represented in the
canonical orthonormal basis of `ℋ_{N,±}`. -/
def oneBodyPotentialOp (s : ParticleStatistics) (Nb N : ℕ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ :=
  Matrix.of fun I J ↦
    ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
      star (basisState I x) * configOneBodyKernel v x y * basisState J y

theorem oneBodyPotentialOp_def (s : ParticleStatistics) (Nb N : ℕ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    oneBodyPotentialOp s Nb N v =
      Matrix.of fun I J ↦
        ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          star (basisState I x) * configOneBodyKernel v x y * basisState J y := by
  rw [oneBodyPotentialOp]

@[simp, grind =]
theorem oneBodyPotentialOp_apply (s : ParticleStatistics) (Nb N : ℕ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) (I J : ConfigIndex s Nb N) :
    oneBodyPotentialOp s Nb N v I J =
      ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
        star (basisState I x) * configOneBodyKernel v x y * basisState J y := by
  rw [oneBodyPotentialOp_def, Matrix.of_apply]

/-- Number-conserving pairwise creation-annihilation operator `â†_j â_i` on `ℋ_{N,±}`, realized as
the second quantization of the elementary matrix unit `E_{j,i}`. -/
def creationAnnihilationPairOp (s : ParticleStatistics) (Nb N : ℕ) (j i : Fin Nb) :
    Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ :=
  oneBodyPotentialOp s Nb N (Matrix.single j i 1)

theorem creationAnnihilationPairOp_def (s : ParticleStatistics) (Nb N : ℕ) (j i : Fin Nb) :
    creationAnnihilationPairOp s Nb N j i =
      oneBodyPotentialOp s Nb N (Matrix.single j i 1) := by
  rw [creationAnnihilationPairOp]

/-- Full `N`-particle Hamiltonian `Ĥ_v = Ĥ_0 + V̂_v` for kinetic-plus-interaction operator `H₀`
and external one-body potential `v`. -/
def canonicalHamiltonian (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ :=
  H₀ + oneBodyPotentialOp s Nb N v

theorem canonicalHamiltonian_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    canonicalHamiltonian s Nb N H₀ v = H₀ + oneBodyPotentialOp s Nb N v := by
  rw [canonicalHamiltonian]

/-- Canonical Gibbs density-matrix operator `ρ̂_v = exp(-β Ĥ_v) / Z[v]` at inverse temperature
`β > 0` (`ε = β⁻¹`). -/
def gibbsDensityOp (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ :=
  Matrix.gibbsDensity (canonicalHamiltonian s Nb N H₀ v) β⁻¹

theorem gibbsDensityOp_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    gibbsDensityOp s Nb N H₀ β v =
      Matrix.gibbsDensity (canonicalHamiltonian s Nb N H₀ v) β⁻¹ := by
  rw [gibbsDensityOp]

/-- Canonical partition function `Z[v] = Re Tr(exp(-β Ĥ_v))` at inverse temperature `β`. -/
def partitionFunction (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  RCLike.re (NormedSpace.exp (-(β • canonicalHamiltonian s Nb N H₀ v))).trace

theorem partitionFunction_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    partitionFunction s Nb N H₀ β v =
      RCLike.re (NormedSpace.exp (-(β • canonicalHamiltonian s Nb N H₀ v))).trace := by
  rw [partitionFunction]

/-- Energy expectation functional `E_v[ρ̂] = Re Tr(ρ̂ Ĥ_v)`. -/
def energyFunctional (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) : ℝ :=
  RCLike.re (ρ * canonicalHamiltonian s Nb N H₀ v).trace

theorem energyFunctional_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    energyFunctional s Nb N H₀ v ρ =
      RCLike.re (ρ * canonicalHamiltonian s Nb N H₀ v).trace := by
  rw [energyFunctional]

/-- Von Neumann entropy functional `S[ρ̂] = -Tr(ρ̂ log ρ̂)`. -/
def entropyFunctional {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) : ℝ :=
  ρ.vonNeumannEntropy

theorem entropyFunctional_def {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    entropyFunctional ρ = ρ.vonNeumannEntropy := by
  rw [entropyFunctional]

/-- Helmholtz free-energy functional `Ω_v[ρ̂] = E_v[ρ̂] - β⁻¹ S[ρ̂]` at inverse temperature `β`. -/
def helmholtzFunctional (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) : ℝ :=
  energyFunctional s Nb N H₀ v ρ - β⁻¹ * entropyFunctional ρ

theorem helmholtzFunctional_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    helmholtzFunctional s Nb N H₀ β v ρ =
      energyFunctional s Nb N H₀ v ρ - β⁻¹ * entropyFunctional ρ := by
  rw [helmholtzFunctional]

/-- Equilibrium Helmholtz free energy `Ω_{N,±}[v] = inf {Ω_v[ρ̂] | ρ̂ ∈ 𝒫̄_{N,±}}` at inverse
temperature `β`. -/
def equilibriumHelmholtz (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  sInf (helmholtzFunctional s Nb N H₀ β v '' densityOperators s Nb N)

theorem equilibriumHelmholtz_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    equilibriumHelmholtz s Nb N H₀ β v =
      sInf (helmholtzFunctional s Nb N H₀ β v '' densityOperators s Nb N) := by
  rw [equilibriumHelmholtz]

/-- Configuration-space kernel `ρ(x; y) = ∑_{I,J} Φ_I(x) ρ̂_{I,J} Φ_J^*(y)` of an `N`-particle
operator `ρ̂`. -/
def configKernel {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (x y : Fin N → Fin Nb) : ℂ :=
  ∑ I : ConfigIndex s Nb N, ∑ J : ConfigIndex s Nb N,
    basisState I x * ρ I J * star (basisState J y)

theorem configKernel_def {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (x y : Fin N → Fin Nb) :
    configKernel ρ x y =
      ∑ I : ConfigIndex s Nb N, ∑ J : ConfigIndex s Nb N,
        basisState I x * ρ I J * star (basisState J y) := by
  rw [configKernel]

/-- One-body reduced density matrix (1RDM) `γ[ρ̂] ∈ Matrix (Fin Nb) (Fin Nb) ℂ` obtained by
contraction of `N - 1` particle coordinates:
`γ_{ij}[ρ̂] = ∑_{k=1}^N ∑_{x, y} 1_{x_k = i, y_k = j, x_{-k} = y_{-k}} ρ(x; y)`. -/
def oneRDM {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    Matrix (Fin Nb) (Fin Nb) ℂ :=
  Matrix.of fun i j ↦
    ∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
      if x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m then
        configKernel ρ x y
      else 0

theorem oneRDM_def {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    oneRDM ρ =
      Matrix.of fun i j ↦
        ∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          if x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m then
            configKernel ρ x y
          else 0 := by
  rw [oneRDM]

@[simp, grind =]
theorem oneRDM_apply {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (i j : Fin Nb) :
    oneRDM ρ i j =
      ∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
        if x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m then
          configKernel ρ x y
        else 0 := by
  rw [oneRDM_def, Matrix.of_apply]

/-- Canonical Gibbs 1RDM `γ_v = γ[ρ̂_v]` generated by the potential `v` at inverse temperature
`β`. -/
def gibbsOneRDM (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin Nb) ℂ :=
  oneRDM (gibbsDensityOp s Nb N H₀ β v)

theorem gibbsOneRDM_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    gibbsOneRDM s Nb N H₀ β v = oneRDM (gibbsDensityOp s Nb N H₀ β v) := by
  rw [gibbsOneRDM]

/-- The set `𝒩̄_{N,±}` of `N`-representable 1RDMs: Hermitian `Nb × Nb` matrices `γ ≥ 0` with
`tr(γ) = N` (and `γ^2 ≤ γ`, i.e., `1 - γ ≥ 0`, in the fermionic case). -/
def nRepresentable1RDMs (s : ParticleStatistics) (Nb N : ℕ) :
    Set (Matrix (Fin Nb) (Fin Nb) ℂ) :=
  match s with
  | .bosonic => {γ | γ.PosSemidef ∧ γ.trace = (N : ℂ)}
  | .fermionic => {γ | γ.PosSemidef ∧ (γ - γ ^ 2).PosSemidef ∧ γ.trace = (N : ℂ)}

theorem mem_nRepresentable1RDMs_bosonic_iff {Nb N : ℕ} {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ ∈ nRepresentable1RDMs .bosonic Nb N ↔ γ.PosSemidef ∧ γ.trace = (N : ℂ) := by
  rw [nRepresentable1RDMs, Set.mem_ofPred_eq]

theorem mem_nRepresentable1RDMs_fermionic_iff {Nb N : ℕ} {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ ∈ nRepresentable1RDMs .fermionic Nb N ↔
      γ.PosSemidef ∧ (γ - γ ^ 2).PosSemidef ∧ γ.trace = (N : ℂ) := by
  rw [nRepresentable1RDMs, Set.mem_ofPred_eq]

/-- The open / relative-interior set `𝒩_{N,±}` of strictly fractional 1RDMs: positive-definite
1RDMs (`0 < n_i`) with `tr(γ) = N` (and `γ - γ^2 > 0`, i.e., `0 < n_i < 1`, in the fermionic
case). -/
def openNRepresentable1RDMs (s : ParticleStatistics) (Nb N : ℕ) :
    Set (Matrix (Fin Nb) (Fin Nb) ℂ) :=
  match s with
  | .bosonic => {γ | γ.PosDef ∧ γ.trace = (N : ℂ)}
  | .fermionic => {γ | γ.PosDef ∧ (γ - γ ^ 2).PosDef ∧ γ.trace = (N : ℂ)}

theorem mem_openNRepresentable1RDMs_bosonic_iff {Nb N : ℕ} {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ ∈ openNRepresentable1RDMs .bosonic Nb N ↔ γ.PosDef ∧ γ.trace = (N : ℂ) := by
  rw [openNRepresentable1RDMs, Set.mem_ofPred_eq]

theorem mem_openNRepresentable1RDMs_fermionic_iff {Nb N : ℕ} {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ ∈ openNRepresentable1RDMs .fermionic Nb N ↔
      γ.PosDef ∧ (γ - γ ^ 2).PosDef ∧ γ.trace = (N : ℂ) := by
  rw [openNRepresentable1RDMs, Set.mem_ofPred_eq]

/-- The set `𝒱_{N,±}` of ensemble `v`-representable 1RDMs generated by traceless Hermitian
potentials `v ∈ 𝒱` at inverse temperature `β`. -/
def vRepresentable1RDMs (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ) :
    Set (Matrix (Fin Nb) (Fin Nb) ℂ) :=
  {γ ∈ nRepresentable1RDMs s Nb N | ∃ v ∈ tracelessPotentials Nb, gibbsOneRDM s Nb N H₀ β v = γ}

theorem mem_vRepresentable1RDMs_iff {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} {β : ℝ}
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ ∈ vRepresentable1RDMs s Nb N H₀ β ↔
      γ ∈ nRepresentable1RDMs s Nb N ∧
        ∃ v ∈ tracelessPotentials Nb, gibbsOneRDM s Nb N H₀ β v = γ := by
  rw [vRepresentable1RDMs, Set.mem_ofPred_eq]

/-- Real-valued universal functional `F_{N,±}[γ] = inf {Ω_0[ρ̂] | ρ̂ ∈ 𝒫̄_{N,±}, γ[ρ̂] = γ}` on
`𝒩̄_{N,±}` (returning `0` on an empty fiber via `sInf`). -/
def universalFunctional (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  sInf {val : ℝ | ∃ ρ ∈ densityOperators s Nb N,
    oneRDM ρ = γ ∧ helmholtzFunctional s Nb N H₀ β 0 ρ = val}

theorem universalFunctional_def (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    universalFunctional s Nb N H₀ β γ =
      sInf {val : ℝ | ∃ ρ ∈ densityOperators s Nb N,
        oneRDM ρ = γ ∧ helmholtzFunctional s Nb N H₀ β 0 ρ = val} := by
  rw [universalFunctional]

/-- Extended-real universal functional `F̃_{N,±} : Matrix (Fin Nb) (Fin Nb) ℂ → EReal` taking the
value `(F_{N,±}[γ] : EReal)` for `γ ∈ 𝒩̄_{N,±}` and `⊤` outside `𝒩̄_{N,±}`. -/
def extendedUniversalFunctional (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : EReal :=
  @ite _ (γ ∈ nRepresentable1RDMs s Nb N) (Classical.propDecidable _)
    (universalFunctional s Nb N H₀ β γ : EReal) ⊤

theorem extendedUniversalFunctional_of_mem {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} {β : ℝ}
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∈ nRepresentable1RDMs s Nb N) :
    extendedUniversalFunctional s Nb N H₀ β γ = (universalFunctional s Nb N H₀ β γ : EReal) := by
  classical
  simp [extendedUniversalFunctional, hγ]

theorem extendedUniversalFunctional_of_notMem {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} {β : ℝ}
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∉ nRepresentable1RDMs s Nb N) :
    extendedUniversalFunctional s Nb N H₀ β γ = ⊤ := by
  classical
  simp [extendedUniversalFunctional, hγ]

/-- Real Frobenius trace inner product `⟨A, B⟩ = Re Tr(A * B)` on `Matrix (Fin Nb) (Fin Nb) ℂ`,
which restricts to the Euclidean inner product on Hermitian matrices `ℍ(Nb)`. -/
def traceInner {Nb : ℕ} :
    Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B ↦ RCLike.re (A * B).trace
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c B ↦ by simp [Matrix.trace_smul] }
  map_add' A₁ A₂ := by
    ext B
    simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by
    ext B
    simp [Matrix.trace_smul]

@[simp, grind =]
theorem traceInner_apply {Nb : ℕ} (A B : Matrix (Fin Nb) (Fin Nb) ℂ) :
    traceInner A B = RCLike.re (A * B).trace := by
  rw [traceInner, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

end Papers.arxiv_2209_11663
