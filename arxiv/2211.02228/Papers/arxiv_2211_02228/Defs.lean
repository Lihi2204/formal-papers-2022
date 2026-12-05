module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Quantum
   Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars",
   arXiv:2211.02228 (v1), https://arxiv.org/abs/2211.02228. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quantum Hypothesis Testing, Helstrom Measurements, and Stackelberg Game Definitions

This module formalizes the foundational objects of Section 2 of Yinan Hu and Quanyan Zhu,
*Quantum Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars*
(`arXiv:2211.02228v1`), over an arbitrary `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) and finite
orthonormal basis index type `n`:

1. Rank-one ket-bra operators `ketBra`, spectral density ensembles `spectralDensity` and their
   equivalence with `Matrix.IsDensityMatrix`, pure-state projective decision rules `decisionRule`,
   and counterfactual detection and false-alarm rates `detectionRate` and `falseAlarmRate`.
2. The passive detector's Bayesian risk `detectorBayesRisk`, the Helstrom positive-eigenspace
   spectral projection `helstromProjection`, its ket-bra eigenbasis expansion, Helstrom optimality
   at the prior-odds threshold `τ = c₀ / c₁`, and a concrete counterexample showing that the
   inverted ratio `c₁ / c₀` printed in prose does not minimize `detectorBayesRisk` when `c₁ ≠ c₀`.
3. Trace-preserving Kraus families `IsKrausFamily` and pairs `IsAttackerKrausPair` (together with
   the unital variant `IsUnitalKrausFamily` for errata analysis), the attacker's relative-entropy
   regularized objective in both `EReal` (`attackerCostEReal`) and `ℝ` (`attackerCost`), the closed
   formulas for the optimal partition function `optimalPartitionFunction`, optimal distorted
   densities `optimalAttackerDensity0` and `optimalAttackerDensity1`, genuine detection and
   false-alarm rates `genuineDetectionRate` and `genuineFalseAlarmRate`, and the Stackelberg game
   structure `QuantumMITMStackelbergGame`.

## Main declarations

- `Papers.«arxiv-2211.02228».ketBra`, `Papers.«arxiv-2211.02228».spectralDensity`,
  `Papers.«arxiv-2211.02228».isDensityMatrix_spectralDensity`,
  `Papers.«arxiv-2211.02228».exists_spectralDensity_of_isDensityMatrix`
- `Papers.«arxiv-2211.02228».decisionRule`, `Papers.«arxiv-2211.02228».detectionRate`,
  `Papers.«arxiv-2211.02228».falseAlarmRate`
- `Papers.«arxiv-2211.02228».detectorBayesRisk`, `Papers.«arxiv-2211.02228».helstromProjection`,
  `Papers.«arxiv-2211.02228».isStarProjection_helstromProjection`,
  `Papers.«arxiv-2211.02228».helstromProjection_eq_sum_ketBra`,
  `Papers.«arxiv-2211.02228».detectorBayesRisk_helstromProjection_le`,
  `Papers.«arxiv-2211.02228».exists_counterexample_inverted_prior_odds`
- `Papers.«arxiv-2211.02228».IsKrausFamily`, `Papers.«arxiv-2211.02228».IsUnitalKrausFamily`,
  `Papers.«arxiv-2211.02228».IsAttackerKrausPair`
- `Papers.«arxiv-2211.02228».attackerCostEReal`, `Papers.«arxiv-2211.02228».attackerCost`,
  `Papers.«arxiv-2211.02228».optimalPartitionFunction`,
  `Papers.«arxiv-2211.02228».optimalAttackerDensity0`,
  `Papers.«arxiv-2211.02228».optimalAttackerDensity1`,
  `Papers.«arxiv-2211.02228».genuineDetectionRate`,
  `Papers.«arxiv-2211.02228».genuineFalseAlarmRate`
- `Papers.«arxiv-2211.02228».Player`, `Papers.«arxiv-2211.02228».Hypothesis`,
  `Papers.«arxiv-2211.02228».QuantumMITMStackelbergGame`

## Source correspondence

- `MAIN_ICASSP_PAPER.tex`, `\label{sec:format}`:
  - Equation `\label{hypo_rho1_rho0}` (lines 208–211): `ketBra`, `spectralDensity`,
    `isDensityMatrix_spectralDensity`, `exists_spectralDensity_of_isDensityMatrix`.
  - Equation `\label{PD_PF}` (lines 212–216): `decisionRule`, `detectionRate`, `falseAlarmRate`.
  - Equations `\label{sol_stackelberg_detector}` and `\label{detector_stackelberg_passive}`
    (lines 217–241): `detectorBayesRisk`, `helstromProjection`,
    `helstromProjection_eq_sum_ketBra`, `detectorBayesRisk_helstromProjection_le`.
  - Equation `\label{action_space_attacker_Alice}` (lines 244–248): `IsKrausFamily`,
    `IsAttackerKrausPair`, `IsUnitalKrausFamily`.
  - Equation `\label{attacker_stackelberg}` (lines 261–270): `attackerCostEReal`, `attackerCost`.
  - Definition `\label{def:stackelberg_detector}` (lines 277–284): `Player`, `Hypothesis`,
    `QuantumMITMStackelbergGame`.
  - Equations `\label{sol0_attacker_Stackelberg}`, `\label{sol1_attacker_Stackelberg}`, and
    `\label{bar_PD}` (lines 289–295, 338–341): `optimalPartitionFunction`,
    `optimalAttackerDensity0`, `optimalAttackerDensity1`, `genuineDetectionRate`,
    `genuineFalseAlarmRate`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2211_02228

/-! ### Section 1: Spectral Ensembles, Projective Measurements, and Detection Rates -/

section SpectralAndRates

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- The rank-one outer-product matrix `|v⟩⟨v|` on `EuclideanSpace 𝕜 n`, with `(i, j)`-entry
`v i * star (v j)`. -/
def ketBra (v : EuclideanSpace 𝕜 n) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ v.ofLp i * star (v.ofLp j)

theorem ketBra_def (v : EuclideanSpace 𝕜 n) :
    ketBra v = Matrix.of fun i j ↦ v.ofLp i * star (v.ofLp j) := by rfl

@[simp]
theorem ketBra_apply (v : EuclideanSpace 𝕜 n) (i j : n) :
    ketBra v i j = v.ofLp i * star (v.ofLp j) := by rfl

/-- Any rank-one outer product `ketBra v` is Hermitian. -/
theorem isHermitian_ketBra (v : EuclideanSpace 𝕜 n) : (ketBra v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Any rank-one outer product `ketBra v` is positive semidefinite. -/
theorem posSemidef_ketBra [Finite n] (v : EuclideanSpace 𝕜 n) : (ketBra v).PosSemidef := by
  let row : Matrix Unit n 𝕜 := Matrix.of fun _ j ↦ star (v.ofLp j)
  have h_eq : ketBra v = rowᴴ * row := by
    ext i j
    simp [row, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self row

section FintypeRates

variable [Fintype n]

/-- The trace of `ketBra v` equals `(‖v‖ ^ 2 : 𝕜)`. -/
theorem trace_ketBra (v : EuclideanSpace 𝕜 n) :
    (ketBra v).trace = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, ketBra_apply, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]

/-- For a unit vector `v`, `ketBra v` is a density matrix. -/
theorem isDensityMatrix_ketBra {v : EuclideanSpace 𝕜 n} (hv : ‖v‖ = 1) :
    (ketBra v).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_ketBra v, ?_⟩
  rw [trace_ketBra, hv, one_pow, RCLike.ofReal_one]

/-- Spectral ensemble `∑ i, r i • |ψ_i⟩⟨ψ_i|` formed from weights `r : n → ℝ` and an orthonormal
basis `ψ` of `EuclideanSpace 𝕜 n`. -/
def spectralDensity (r : n → ℝ) (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) : Matrix n n 𝕜 :=
  ∑ i, r i • ketBra (ψ i)

theorem spectralDensity_def (r : n → ℝ) (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    spectralDensity r ψ = ∑ i, r i • ketBra (ψ i) := by rfl

@[simp]
theorem spectralDensity_apply (r : n → ℝ) (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (a b : n) :
    spectralDensity r ψ a b = ∑ i, r i • ((ψ i).ofLp a * star ((ψ i).ofLp b)) := by
  simp [spectralDensity_def, Matrix.sum_apply]

/-- A spectral ensemble with nonnegative weights summing to `1` is a density matrix. -/
theorem isDensityMatrix_spectralDensity {r : n → ℝ}
    (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (hr_nonneg : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1) :
    (spectralDensity r ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_sum _ fun i _ ↦ (posSemidef_ketBra (ψ i)).smul (hr_nonneg i), ?_⟩
  rw [spectralDensity_def, Matrix.trace_sum]
  have hterm : ∀ i : n, (r i • ketBra (ψ i)).trace = (r i : 𝕜) := fun i ↦ by
    rw [Matrix.trace_smul, trace_ketBra, ψ.orthonormal.1 i, one_pow, RCLike.ofReal_one,
      RCLike.real_smul_eq_coe_mul, mul_one]
  simp_rw [hterm, ← RCLike.ofReal_sum, hr_sum, RCLike.ofReal_one]

/-- Every Hermitian matrix expands as `spectralDensity hA.eigenvalues hA.eigenvectorBasis`. -/
theorem IsHermitian.eq_spectralDensity [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = spectralDensity hA.eigenvalues hA.eigenvectorBasis := by
  conv_lhs => rw [hA.spectral_theorem]
  ext a b
  rw [Unitary.conjStarAlgAut_apply]
  change (((hA.eigenvectorUnitary : Matrix n n 𝕜) *
    Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
    (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ : Matrix n n 𝕜) a b) = _
  rw [Matrix.mul_apply, spectralDensity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.real_smul_eq_coe_mul]
  ring

/-- Every density matrix admits a spectral ensemble representation `∑ i, r i • |ψ_i⟩⟨ψ_i|` in an
orthonormal basis with nonnegative eigenvalues summing to `1`. -/
theorem exists_spectralDensity_of_isDensityMatrix {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ∃ (r : n → ℝ) (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)),
      (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧ ρ = spectralDensity r ψ := by
  classical
  refine ⟨hρ.isHermitian.eigenvalues, hρ.isHermitian.eigenvectorBasis,
    fun i ↦ hρ.posSemidef.eigenvalues_nonneg i, ?_, IsHermitian.eq_spectralDensity hρ.isHermitian⟩
  have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.re_trace, map_sum] at htr
  simpa using htr.symm

/-- Every star-projection matrix `P` (`P * P = P` and `Pᴴ = P`) is positive semidefinite. -/
theorem posSemidef_of_isStarProjection {P : Matrix n n 𝕜} (hP : IsStarProjection P) :
    P.PosSemidef := by
  have h_eq : P = Pᴴ * P := by
    have hs : Pᴴ = P := hP.isSelfAdjoint.star_eq
    rw [hs, hP.isIdempotentElem.eq]
  rw [h_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- Every star-projection matrix `P` is a quantum POVM effect (`0 ≤ P` and `0 ≤ 1 - P`). -/
theorem isEffect_of_isStarProjection [DecidableEq n] {P : Matrix n n 𝕜}
    (hP : IsStarProjection P) : P.IsEffect :=
  Matrix.isEffect_iff.mpr ⟨posSemidef_of_isStarProjection hP,
    posSemidef_of_isStarProjection (isStarProjection_one_sub_iff.mpr hP)⟩

/-- Pure-state Born expectation `δ(φ) = Re ⟨φ, P φ⟩` of a measurement operator `P` on a state
vector `φ : EuclideanSpace 𝕜 n`. -/
def decisionRule [DecidableEq n] (P : Matrix n n 𝕜) (φ : EuclideanSpace 𝕜 n) : ℝ :=
  RCLike.re ⟪φ, Matrix.toEuclideanLin P φ⟫_𝕜

theorem decisionRule_def [DecidableEq n] (P : Matrix n n 𝕜) (φ : EuclideanSpace 𝕜 n) :
    decisionRule P φ = RCLike.re ⟪φ, Matrix.toEuclideanLin P φ⟫_𝕜 := by rfl

/-- Counterfactual detection rate `P_D(P) = Re Tr(P ρ₁)` of measurement `P` on target density
`ρ₁`. -/
def detectionRate (ρ₁ P : Matrix n n 𝕜) : ℝ :=
  RCLike.re (P * ρ₁).trace

theorem detectionRate_def (ρ₁ P : Matrix n n 𝕜) :
    detectionRate ρ₁ P = RCLike.re (P * ρ₁).trace := by rfl

@[simp]
theorem detectionRate_zero_right (ρ₁ : Matrix n n 𝕜) : detectionRate ρ₁ 0 = 0 := by
  simp [detectionRate_def]

@[simp]
theorem detectionRate_one_right [DecidableEq n] {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) :
    detectionRate ρ₁ 1 = 1 := by
  rw [detectionRate_def, one_mul, hρ₁.re_trace]

/-- Counterfactual false-alarm rate `P_F(P) = Re Tr(P ρ₀)` of measurement `P` on null-hypothesis
density `ρ₀`. -/
def falseAlarmRate (ρ₀ P : Matrix n n 𝕜) : ℝ :=
  RCLike.re (P * ρ₀).trace

theorem falseAlarmRate_def (ρ₀ P : Matrix n n 𝕜) :
    falseAlarmRate ρ₀ P = RCLike.re (P * ρ₀).trace := by rfl

/-- On a rank-one pure state `ketBra φ`, `detectionRate (ketBra φ) P` coincides with
`decisionRule P φ`. -/
theorem detectionRate_ketBra [DecidableEq n] (P : Matrix n n 𝕜) (φ : EuclideanSpace 𝕜 n) :
    detectionRate (ketBra φ) P = decisionRule P φ := by
  rw [detectionRate_def, decisionRule_def]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The real trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem re_trace_mul_nonneg_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  open scoped Matrix.Norms.Frobenius in
  have h : 0 ≤ RCLike.re ⟪A, B⟫_𝕜 := hA.re_frobenius_inner_nonneg hB
  rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq] at h

/-- For any density matrix `ρ` and POVM effect `P`, `detectionRate ρ P ∈ [0, 1]`. -/
theorem detectionRate_mem_Icc [DecidableEq n] {ρ P : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hP : P.IsEffect) :
    detectionRate ρ P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨re_trace_mul_nonneg_of_posSemidef hP.posSemidef hρ.posSemidef, ?_⟩
  have hsub : 0 ≤ RCLike.re ((1 - P) * ρ).trace :=
    re_trace_mul_nonneg_of_posSemidef hP.one_sub.posSemidef hρ.posSemidef
  rw [sub_mul, one_mul, Matrix.trace_sub, map_sub, hρ.re_trace, sub_nonneg] at hsub
  rw [detectionRate_def]
  exact hsub

/-- On a unit pure state `φ` and orthogonal projection `P`, `decisionRule P φ ∈ [0, 1]`. -/
theorem decisionRule_mem_Icc [DecidableEq n] {P : Matrix n n 𝕜} {φ : EuclideanSpace 𝕜 n}
    (hP : IsStarProjection P) (hφ : ‖φ‖ = 1) :
    decisionRule P φ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← detectionRate_ketBra]
  exact detectionRate_mem_Icc (isDensityMatrix_ketBra hφ) (isEffect_of_isStarProjection hP)

end FintypeRates

end SpectralAndRates

/-! ### Section 2: Detector Bayesian Risk and Helstrom Optimal Measurement -/

section Helstrom

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Passive detector's Bayesian risk
`u_B(P, ρ₁, ρ₀) = c₁ Re Tr((1 - P) ρ₁) + c₀ Re Tr(P ρ₀)` under prior probabilities `c₁, c₀`. -/
def detectorBayesRisk [DecidableEq n] (c₁ c₀ : ℝ) (P ρ₁ ρ₀ : Matrix n n 𝕜) : ℝ :=
  c₁ * RCLike.re ((1 - P) * ρ₁).trace + c₀ * RCLike.re (P * ρ₀).trace

theorem detectorBayesRisk_def [DecidableEq n] (c₁ c₀ : ℝ) (P ρ₁ ρ₀ : Matrix n n 𝕜) :
    detectorBayesRisk c₁ c₀ P ρ₁ ρ₀ =
      c₁ * RCLike.re ((1 - P) * ρ₁).trace + c₀ * RCLike.re (P * ρ₀).trace := by rfl

/-- Rewriting `detectorBayesRisk` in terms of `detectionRate` and `falseAlarmRate` when `ρ₁` has
real trace `1`. -/
theorem detectorBayesRisk_eq_rates [DecidableEq n] (c₁ c₀ : ℝ) {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (P ρ₀ : Matrix n n 𝕜) :
    detectorBayesRisk c₁ c₀ P ρ₁ ρ₀ =
      c₁ * (1 - detectionRate ρ₁ P) + c₀ * falseAlarmRate ρ₀ P := by
  rw [detectorBayesRisk_def, sub_mul, one_mul, Matrix.trace_sub, map_sub, hρ₁.re_trace,
    detectionRate_def, falseAlarmRate_def]

/-- Linear trace identity `u_B(P, ρ₁, ρ₀) = c₁ - Re Tr(P (c₁ • ρ₁ - c₀ • ρ₀))` for any density
matrix `ρ₁`. -/
theorem detectorBayesRisk_eq_sub_re_trace [DecidableEq n] (c₁ c₀ : ℝ) {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (P ρ₀ : Matrix n n 𝕜) :
    detectorBayesRisk c₁ c₀ P ρ₁ ρ₀ =
      c₁ - RCLike.re (P * (c₁ • ρ₁ - c₀ • ρ₀)).trace := by
  rw [detectorBayesRisk_eq_rates c₁ c₀ hρ₁, detectionRate_def, falseAlarmRate_def]
  simp only [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, map_sub,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  ring

/-- The Helstrom positive-eigenspace spectral projection
`Π₁*(τ) = cfc (𝟏_{(0, ∞)}) (ρ₁ - τ • ρ₀)` associated with likelihood-ratio threshold `τ`. -/
def helstromProjection [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (τ : ℝ) : Matrix n n 𝕜 :=
  cfc ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (ρ₁ - τ • ρ₀)

theorem helstromProjection_def [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (τ : ℝ) :
    helstromProjection ρ₁ ρ₀ τ =
      cfc ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (ρ₁ - τ • ρ₀) := by rfl

/-- `helstromProjection ρ₁ ρ₀ τ` is always an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_helstromProjection [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (τ : ℝ) :
    IsStarProjection (helstromProjection ρ₁ ρ₀ τ) :=
  TauCeti.isStarProjection_cfc_indicator (ρ₁ - τ • ρ₀) (Set.Ioi (0 : ℝ))

/-- `helstromProjection ρ₁ ρ₀ τ` is Hermitian. -/
theorem isHermitian_helstromProjection [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (τ : ℝ) :
    (helstromProjection ρ₁ ρ₀ τ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr
    (isStarProjection_helstromProjection ρ₁ ρ₀ τ).isSelfAdjoint

/-- `helstromProjection ρ₁ ρ₀ τ` is a valid quantum POVM effect. -/
theorem isEffect_helstromProjection [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (τ : ℝ) :
    (helstromProjection ρ₁ ρ₀ τ).IsEffect :=
  isEffect_of_isStarProjection (isStarProjection_helstromProjection ρ₁ ρ₀ τ)

/-- Spectral ket-bra expansion `Π₁*(τ) = ∑_{η_j > 0} |η_j⟩⟨η_j|` of `helstromProjection` in the
orthonormal eigenbasis of `ρ₁ - τ • ρ₀`. -/
theorem helstromProjection_eq_sum_ketBra [DecidableEq n] {ρ₁ ρ₀ : Matrix n n 𝕜} {τ : ℝ}
    (hΔ : (ρ₁ - τ • ρ₀).IsHermitian) :
    helstromProjection ρ₁ ρ₀ τ =
      ∑ j with 0 < hΔ.eigenvalues j, ketBra (hΔ.eigenvectorBasis j) := by
  rw [helstromProjection_def, hΔ.cfc_eq, Matrix.IsHermitian.cfc]
  ext a b
  rw [Unitary.conjStarAlgAut_apply]
  change (((hΔ.eigenvectorUnitary : Matrix n n 𝕜) *
    Matrix.diagonal (RCLike.ofReal ∘ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) ∘ hΔ.eigenvalues) *
    (hΔ.eigenvectorUnitary : Matrix n n 𝕜)ᴴ : Matrix n n 𝕜) a b) = _
  rw [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < hΔ.eigenvalues j
  · simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, hj]
  · simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, hj]

/-- Multiplying `helstromProjection ρ₁ ρ₀ τ` by `ρ₁ - τ • ρ₀` extracts its positive semidefinite
part, so `Re Tr(Π₁*(τ) (ρ₁ - τ • ρ₀)) = posPartTrace (ρ₁ - τ • ρ₀)`. -/
theorem re_trace_helstromProjection_mul_sub [DecidableEq n] {ρ₁ ρ₀ : Matrix n n 𝕜} {τ : ℝ}
    (hΔ : (ρ₁ - τ • ρ₀).IsHermitian) :
    RCLike.re (helstromProjection ρ₁ ρ₀ τ * (ρ₁ - τ • ρ₀)).trace =
      Matrix.posPartTrace (ρ₁ - τ • ρ₀) := by
  rw [helstromProjection_def, hΔ.cfc_mul, Matrix.posPartTrace_eq_re_trace_cfc]
  have hfun : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x * x) =
      fun t : ℝ ↦ max t 0 := by
    ext x
    by_cases hx : 0 < x
    · simp [hx, max_eq_left hx.le]
    · have hx' : x ≤ 0 := not_lt.mp hx
      simp [hx, max_eq_right hx']
  rw [hfun]

/-- **Helstrom's optimal measurement theorem**: for any density matrices `ρ₁, ρ₀`, priors `c₁ > 0`
and `c₀ ≥ 0`, and any POVM effect `P` (in particular any orthogonal projection), the Helstrom
projection `helstromProjection ρ₁ ρ₀ (c₀ / c₁)` minimizes `detectorBayesRisk c₁ c₀ P ρ₁ ρ₀`. -/
theorem detectorBayesRisk_helstromProjection_le [DecidableEq n] {ρ₁ ρ₀ P : Matrix n n 𝕜}
    {c₁ c₀ : ℝ} (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix)
    (hc₁ : 0 < c₁) (hP : P.IsEffect) :
    detectorBayesRisk c₁ c₀ (helstromProjection ρ₁ ρ₀ (c₀ / c₁)) ρ₁ ρ₀ ≤
      detectorBayesRisk c₁ c₀ P ρ₁ ρ₀ := by
  set τ : ℝ := c₀ / c₁
  have hτ₀ : (τ • ρ₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hρ₀.isHermitian.eq]
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian := hρ₁.isHermitian.sub hτ₀
  have hscale : c₁ • ρ₁ - c₀ • ρ₀ = c₁ • (ρ₁ - τ • ρ₀) := by
    rw [smul_sub, smul_smul]
    have hc : c₁ * τ = c₀ := mul_div_cancel₀ c₀ hc₁.ne'
    rw [hc]
  have htr_eq : ∀ Q : Matrix n n 𝕜,
      RCLike.re (Q * (c₁ • ρ₁ - c₀ • ρ₀)).trace =
        c₁ * RCLike.re (Q * (ρ₁ - τ • ρ₀)).trace := fun Q ↦ by
    rw [hscale, mul_smul_comm, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  rw [detectorBayesRisk_eq_sub_re_trace c₁ c₀ hρ₁, detectorBayesRisk_eq_sub_re_trace c₁ c₀ hρ₁,
    htr_eq, htr_eq, re_trace_helstromProjection_mul_sub hΔ]
  have hbound : RCLike.re (P * (ρ₁ - τ • ρ₀)).trace ≤ Matrix.posPartTrace (ρ₁ - τ • ρ₀) :=
    Matrix.re_trace_mul_le_posPartTrace hΔ hP
  linarith [mul_le_mul_of_nonneg_left hbound hc₁.le]

/-- Concrete `2 × 2` real symmetric strictly positive simple-spectrum counterexample showing that
the inverted threshold `c₁ / c₀` printed on line 217 of `arXiv:2211.02228v1` fails to minimize
`detectorBayesRisk` over orthogonal projections when `c₁ ≠ c₀`. -/
theorem exists_counterexample_inverted_prior_odds :
    ∃ (ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) ℝ) (c₁ c₀ : ℝ),
      ρ₁.IsDensityMatrix ∧ ρ₁.PosDef ∧ ρ₀.IsDensityMatrix ∧ ρ₀.PosDef ∧
      0 < c₁ ∧ 0 < c₀ ∧ c₁ + c₀ = 1 ∧
      detectorBayesRisk c₁ c₀ (helstromProjection ρ₁ ρ₀ (c₀ / c₁)) ρ₁ ρ₀ <
        detectorBayesRisk c₁ c₀ (helstromProjection ρ₁ ρ₀ (c₁ / c₀)) ρ₁ ρ₀ := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 5, 2 / 5]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 / 5, 3 / 5]
  have hρ₁ : ρ₁.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [ρ₁, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hρ₀ : ρ₀.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [ρ₀, Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨ρ₁, ρ₀, 3 / 4, 1 / 4, hρ₁,
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, hρ₀,
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have hΔ_opt : (ρ₁ - ((1 / 4 : ℝ) / (3 / 4)) • ρ₀).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁, ρ₀]
  have hΔ_inv : (ρ₁ - ((3 / 4 : ℝ) / (1 / 4)) • ρ₀).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁, ρ₀]
  have hsub_opt : ρ₁ - ((1 / 4 : ℝ) / (3 / 4)) • ρ₀ =
      Matrix.diagonal (![7 / 15, 1 / 5] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁, ρ₀] <;> norm_num
  have hsub_inv : ρ₁ - ((3 / 4 : ℝ) / (1 / 4)) • ρ₀ =
      Matrix.diagonal (![-3 / 5, -7 / 5] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁, ρ₀] <;> norm_num
  have hscale_opt : (3 / 4 : ℝ) • ρ₁ - (1 / 4 : ℝ) • ρ₀ =
      (3 / 4 : ℝ) • (ρ₁ - ((1 / 4 : ℝ) / (3 / 4)) • ρ₀) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁, ρ₀] <;> norm_num
  have hpos_opt : Matrix.posPartTrace (ρ₁ - ((1 / 4 : ℝ) / (3 / 4)) • ρ₀) = 2 / 3 := by
    rw [hsub_opt]
    have hd := Matrix.posPartTrace_diagonal (𝕜 := ℝ) (![7 / 15, 1 / 5] : Fin 2 → ℝ)
    simpa [Fin.sum_univ_two] using hd.trans (by norm_num [Fin.sum_univ_two])
  have hproj_inv : helstromProjection ρ₁ ρ₀ ((3 / 4 : ℝ) / (1 / 4)) = 0 := by
    rw [helstromProjection_def, hΔ_inv.cfc_eq, Matrix.IsHermitian.cfc]
    suffices hd : Matrix.diagonal
        (RCLike.ofReal ∘ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) ∘ hΔ_inv.eigenvalues) = 0 by
      rw [hd, map_zero]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
        Matrix.zero_apply]
      have hx_le : hΔ_inv.eigenvalues i ≤ 0 := by
        have hnonpos : (-(ρ₁ - ((3 / 4 : ℝ) / (1 / 4)) • ρ₀)).PosSemidef := by
          rw [hsub_inv]
          have hneg : -Matrix.diagonal (![-3 / 5, -7 / 5] : Fin 2 → ℝ) =
              Matrix.diagonal (![3 / 5, 7 / 5] : Fin 2 → ℝ) := by
            ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
          rw [hneg]
          exact Matrix.PosSemidef.diagonal fun k ↦ by fin_cases k <;> norm_num
        have hv := hnonpos.dotProduct_mulVec_nonneg (hΔ_inv.eigenvectorBasis i).ofLp
        have hmul : -(ρ₁ - ((3 / 4 : ℝ) / (1 / 4)) • ρ₀) *ᵥ
            (hΔ_inv.eigenvectorBasis i).ofLp =
            (-hΔ_inv.eigenvalues i) • (hΔ_inv.eigenvectorBasis i).ofLp := by
          rw [Matrix.neg_mulVec, hΔ_inv.mulVec_eigenvectorBasis, neg_smul]
        rw [hmul, dotProduct_smul, smul_eq_mul] at hv
        have hpos_v : 0 < star (hΔ_inv.eigenvectorBasis i).ofLp ⬝ᵥ
            (hΔ_inv.eigenvectorBasis i).ofLp := by
          have h1 := hΔ_inv.eigenvectorBasis.orthonormal.1 i
          have hsq : ‖(hΔ_inv.eigenvectorBasis i)‖ ^ 2 = 1 := by rw [h1, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hsq
          have hdot : star (hΔ_inv.eigenvectorBasis i).ofLp ⬝ᵥ
              (hΔ_inv.eigenvectorBasis i).ofLp = 1 := by
            simpa [dotProduct, Fin.sum_univ_two, pow_two] using hsq
          linarith
        nlinarith
      exact Set.indicator_of_notMem (not_lt.mpr hx_le) _
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [detectorBayesRisk_eq_sub_re_trace _ _ hρ₁, detectorBayesRisk_eq_sub_re_trace _ _ hρ₁,
    hproj_inv, zero_mul, Matrix.trace_zero, map_zero, sub_zero, hscale_opt,
    mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have htr_opt := re_trace_helstromProjection_mul_sub hΔ_opt
  rw [RCLike.re_to_real] at htr_opt
  rw [htr_opt, hpos_opt]
  norm_num

end Helstrom

/-! ### Section 3: Kraus Operations, Attacker Objectives, and the Stackelberg Game -/

section StackelbergGame

section Density0

variable {𝕜 n : Type*}

/-- Attacker's optimal distorted density under hypothesis `H₀`: `ρ'₀* = ρ₀`. -/
def optimalAttackerDensity0 (ρ₀ : Matrix n n 𝕜) : Matrix n n 𝕜 := ρ₀

theorem optimalAttackerDensity0_def (ρ₀ : Matrix n n 𝕜) :
    optimalAttackerDensity0 ρ₀ = ρ₀ := by rfl

@[simp]
theorem optimalAttackerDensity0_eq (ρ₀ : Matrix n n 𝕜) :
    optimalAttackerDensity0 ρ₀ = ρ₀ := by rfl

end Density0

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- A finite family of Kraus matrices `E : ι → Matrix n n 𝕜` is trace-preserving when
`∑ k, (E k)ᴴ * E k = 1` (the standard operator-sum completeness relation). -/
def IsKrausFamily {ι : Type*} [Fintype ι] [DecidableEq n] (E : ι → Matrix n n 𝕜) : Prop :=
  ∑ k, (E k)ᴴ * E k = 1

theorem isKrausFamily_def {ι : Type*} [Fintype ι] [DecidableEq n] (E : ι → Matrix n n 𝕜) :
    IsKrausFamily E = (∑ k, (E k)ᴴ * E k = 1) := by rfl

@[simp]
theorem isKrausFamily_iff {ι : Type*} [Fintype ι] [DecidableEq n] {E : ι → Matrix n n 𝕜} :
    IsKrausFamily E ↔ ∑ k, (E k)ᴴ * E k = 1 := by rfl

/-- The unital operator-sum relation `∑ k, E k * (E k)ᴴ = 1` printed in equation (5) of
`arXiv:2211.02228v1` (contrasted with `IsKrausFamily` in `KrausEquivalence.lean`). -/
def IsUnitalKrausFamily {ι : Type*} [Fintype ι] [DecidableEq n] (E : ι → Matrix n n 𝕜) : Prop :=
  ∑ k, E k * (E k)ᴴ = 1

theorem isUnitalKrausFamily_def {ι : Type*} [Fintype ι] [DecidableEq n]
    (E : ι → Matrix n n 𝕜) :
    IsUnitalKrausFamily E = (∑ k, E k * (E k)ᴴ = 1) := by rfl

@[simp]
theorem isUnitalKrausFamily_iff {ι : Type*} [Fintype ι] [DecidableEq n]
    {E : ι → Matrix n n 𝕜} :
    IsUnitalKrausFamily E ↔ ∑ k, E k * (E k)ᴴ = 1 := by rfl

/-- An attacker action pair `(E⁰, E¹)` consists of two trace-preserving Kraus families indexed by
`ι` (in particular `ι = n × n` of cardinality `d²`) applied under hypotheses `H₀` and `H₁`. -/
def IsAttackerKrausPair {ι : Type*} [Fintype ι] [DecidableEq n]
    (E₀ E₁ : ι → Matrix n n 𝕜) : Prop :=
  IsKrausFamily E₀ ∧ IsKrausFamily E₁

theorem isAttackerKrausPair_def {ι : Type*} [Fintype ι] [DecidableEq n]
    (E₀ E₁ : ι → Matrix n n 𝕜) :
    IsAttackerKrausPair E₀ E₁ = (IsKrausFamily E₀ ∧ IsKrausFamily E₁) := by rfl

@[simp]
theorem isAttackerKrausPair_iff {ι : Type*} [Fintype ι] [DecidableEq n]
    {E₀ E₁ : ι → Matrix n n 𝕜} :
    IsAttackerKrausPair E₀ E₁ ↔ IsKrausFamily E₀ ∧ IsKrausFamily E₁ := by rfl

/-- Extended-real attacker objective
`u_A(ρ'₁, ρ'₀, P) = Re Tr(P ρ'₁) + lam * (S(ρ'₁ ‖ ρ₁) + S(ρ'₀ ‖ ρ₀))` valued in `EReal`,
well-defined for all density matrices `ρ₁, ρ₀` including states with nontrivial kernels. -/
def attackerCostEReal [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (lam : ℝ)
    (ρ'₁ ρ'₀ P : Matrix n n 𝕜) : EReal :=
  (RCLike.re (P * ρ'₁).trace : EReal) +
    (lam : EReal) * (Matrix.relativeEntropy ρ'₁ ρ₁ + Matrix.relativeEntropy ρ'₀ ρ₀)

theorem attackerCostEReal_def [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (lam : ℝ)
    (ρ'₁ ρ'₀ P : Matrix n n 𝕜) :
    attackerCostEReal ρ₁ ρ₀ lam ρ'₁ ρ'₀ P =
      (RCLike.re (P * ρ'₁).trace : EReal) +
        (lam : EReal) * (Matrix.relativeEntropy ρ'₁ ρ₁ + Matrix.relativeEntropy ρ'₀ ρ₀) := by
  rfl

/-- Real-valued attacker objective
`Re Tr(P ρ'₁) + lam * (Re Tr(ρ'₁ (ln ρ'₁ - ln ρ₁)) + Re Tr(ρ'₀ (ln ρ'₀ - ln ρ₀)))`
for strictly positive definite reference states `ρ₁, ρ₀`. -/
def attackerCost [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (lam : ℝ)
    (ρ'₁ ρ'₀ P : Matrix n n 𝕜) : ℝ :=
  RCLike.re (P * ρ'₁).trace +
    lam * (RCLike.re (ρ'₁ * (cfc Real.log ρ'₁ - cfc Real.log ρ₁)).trace +
      RCLike.re (ρ'₀ * (cfc Real.log ρ'₀ - cfc Real.log ρ₀)).trace)

theorem attackerCost_def [DecidableEq n] (ρ₁ ρ₀ : Matrix n n 𝕜) (lam : ℝ)
    (ρ'₁ ρ'₀ P : Matrix n n 𝕜) :
    attackerCost ρ₁ ρ₀ lam ρ'₁ ρ'₀ P =
      RCLike.re (P * ρ'₁).trace +
        lam * (RCLike.re (ρ'₁ * (cfc Real.log ρ'₁ - cfc Real.log ρ₁)).trace +
          RCLike.re (ρ'₀ * (cfc Real.log ρ'₀ - cfc Real.log ρ₀)).trace) := by rfl

/-- When both reference states `ρ₁` and `ρ₀` are positive definite, `attackerCostEReal` is the
coercion of `attackerCost` to `EReal`. -/
theorem attackerCostEReal_eq_coe [DecidableEq n] {ρ₁ ρ₀ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosDef) (hρ₀ : ρ₀.PosDef) (lam : ℝ) (ρ'₁ ρ'₀ P : Matrix n n 𝕜) :
    attackerCostEReal ρ₁ ρ₀ lam ρ'₁ ρ'₀ P =
      ((attackerCost ρ₁ ρ₀ lam ρ'₁ ρ'₀ P : ℝ) : EReal) := by
  rw [attackerCostEReal_def, attackerCost_def, Matrix.relativeEntropy_of_posDef hρ₁,
    Matrix.relativeEntropy_of_posDef hρ₀, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]

/-- Normalization partition function `Z₁ = Re Tr(exp(ln ρ₁ - lam⁻¹ • P))` of the attacker's optimal
distorted state under hypothesis `H₁`. -/
def optimalPartitionFunction [DecidableEq n] (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) : ℝ :=
  RCLike.re (NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P)).trace

theorem optimalPartitionFunction_def [DecidableEq n] (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) :
    optimalPartitionFunction ρ₁ P lam =
      RCLike.re (NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P)).trace := by rfl

/-- Attacker's optimal distorted density under hypothesis `H₁`:
`ρ'₁* = exp(ln ρ₁ - lam⁻¹ • P) / Tr(exp(ln ρ₁ - lam⁻¹ • P))`. -/
def optimalAttackerDensity1 [DecidableEq n] (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) :
    Matrix n n 𝕜 :=
  (optimalPartitionFunction ρ₁ P lam)⁻¹ •
    NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P)

theorem optimalAttackerDensity1_def [DecidableEq n] (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) :
    optimalAttackerDensity1 ρ₁ P lam =
      (optimalPartitionFunction ρ₁ P lam)⁻¹ •
        NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P) := by rfl

/-- Genuine detection rate `P̄_D(P) = Re Tr(P ρ'₁*)` experienced by the passive detector under the
attacker's optimal manipulation `optimalAttackerDensity1 ρ₁ P lam`. -/
def genuineDetectionRate [DecidableEq n] (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) : ℝ :=
  detectionRate (optimalAttackerDensity1 ρ₁ P lam) P

theorem genuineDetectionRate_def [DecidableEq n] (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) :
    genuineDetectionRate ρ₁ P lam =
      detectionRate (optimalAttackerDensity1 ρ₁ P lam) P := by rfl

/-- Genuine false-alarm rate `P̄_F(P) = Re Tr(P ρ'₀*)` under the attacker's optimal manipulation
`optimalAttackerDensity0 ρ₀`, which equals the counterfactual `falseAlarmRate ρ₀ P`. -/
def genuineFalseAlarmRate (ρ₀ P : Matrix n n 𝕜) : ℝ :=
  falseAlarmRate (optimalAttackerDensity0 ρ₀) P

theorem genuineFalseAlarmRate_def (ρ₀ P : Matrix n n 𝕜) :
    genuineFalseAlarmRate ρ₀ P = falseAlarmRate (optimalAttackerDensity0 ρ₀) P := by rfl

@[simp]
theorem genuineFalseAlarmRate_eq_falseAlarmRate (ρ₀ P : Matrix n n 𝕜) :
    genuineFalseAlarmRate ρ₀ P = falseAlarmRate ρ₀ P := by
  rw [genuineFalseAlarmRate_def, optimalAttackerDensity0_eq]

end StackelbergGame

section GameStructure

/-- The two players `ℐ = {Attacker, Detector}` of the quantum man-in-the-middle Stackelberg game. -/
inductive Player : Type
  /-- The quantum man-in-the-middle leader who intercepts and distorts states. -/
  | attacker
  /-- The passive Bayesian quantum detector (follower). -/
  | detector
  deriving DecidableEq, Repr

/-- Finite enumeration of `Player`. -/
instance instFintypePlayer : Fintype Player where
  elems := {.attacker, .detector}
  complete p := by cases p <;> simp

/-- Binary hypotheses `Θ = {H₀, H₁}` of the target quantum system. -/
inductive Hypothesis : Type
  /-- Null hypothesis `H₀` (e.g. absence of target, state `ρ₀`). -/
  | H0
  /-- Alternative hypothesis `H₁` (e.g. presence of target, state `ρ₁`). -/
  | H1
  deriving DecidableEq, Repr

/-- Finite enumeration of `Hypothesis`. -/
instance instFintypeHypothesis : Fintype Hypothesis where
  elems := {.H0, .H1}
  complete h := by cases h <;> simp

/-- Stackelberg game `𝒢 = ⟨ℐ, Θ, ℋ, ℰ, 𝒱, u_A, u_B⟩` between a quantum man-in-the-middle attacker
(leader) and a passive Bayesian quantum detector (follower) on `Matrix n n 𝕜`. -/
@[ext]
structure QuantumMITMStackelbergGame (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] where
  /-- Null-hypothesis density matrix `ρ₀ ∈ 𝒮`. -/
  ρ₀ : Matrix n n 𝕜
  /-- Alternative-hypothesis density matrix `ρ₁ ∈ 𝒮`. -/
  ρ₁ : Matrix n n 𝕜
  /-- Prior probability `c₀ > 0` of hypothesis `H₀`. -/
  c₀ : ℝ
  /-- Prior probability `c₁ > 0` of hypothesis `H₁`. -/
  c₁ : ℝ
  /-- Regularization parameter `lam > 0` weighting the von Neumann relative-entropy penalty. -/
  lam : ℝ
  /-- `ρ₀` is a valid density matrix. -/
  hρ₀ : ρ₀.IsDensityMatrix
  /-- `ρ₁` is a valid density matrix. -/
  hρ₁ : ρ₁.IsDensityMatrix
  /-- Prior weight `c₀` is strictly positive. -/
  hc₀ : 0 < c₀
  /-- Prior weight `c₁` is strictly positive. -/
  hc₁ : 0 < c₁
  /-- Prior probabilities sum to `1`. -/
  hc_sum : c₁ + c₀ = 1
  /-- Distortion penalty weight `lam` is strictly positive. -/
  hlam : 0 < lam

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- True density matrix associated with each hypothesis `θ ∈ Θ` in `G`. -/
def QuantumMITMStackelbergGame.stateOfHypothesis
    (G : QuantumMITMStackelbergGame 𝕜 n) : Hypothesis → Matrix n n 𝕜
  | .H0 => G.ρ₀
  | .H1 => G.ρ₁

@[simp]
theorem QuantumMITMStackelbergGame.stateOfHypothesis_H0
    (G : QuantumMITMStackelbergGame 𝕜 n) : G.stateOfHypothesis .H0 = G.ρ₀ := by rfl

@[simp]
theorem QuantumMITMStackelbergGame.stateOfHypothesis_H1
    (G : QuantumMITMStackelbergGame 𝕜 n) : G.stateOfHypothesis .H1 = G.ρ₁ := by rfl

/-- Prior odds threshold `τ = c₀ / c₁` of `G` for the follower's Helstrom decision rule. -/
def QuantumMITMStackelbergGame.priorOdds
    (G : QuantumMITMStackelbergGame 𝕜 n) : ℝ :=
  G.c₀ / G.c₁

theorem QuantumMITMStackelbergGame.priorOdds_def
    (G : QuantumMITMStackelbergGame 𝕜 n) : G.priorOdds = G.c₀ / G.c₁ := by rfl

/-- Follower's Bayesian-optimal Helstrom projection `Π₁*` in `G`. -/
def QuantumMITMStackelbergGame.optimalMeasurement
    (G : QuantumMITMStackelbergGame 𝕜 n) : Matrix n n 𝕜 :=
  helstromProjection G.ρ₁ G.ρ₀ G.priorOdds

theorem QuantumMITMStackelbergGame.optimalMeasurement_def
    (G : QuantumMITMStackelbergGame 𝕜 n) :
    G.optimalMeasurement = helstromProjection G.ρ₁ G.ρ₀ G.priorOdds := by rfl

/-- Follower's Bayesian risk `u_B(P, G.ρ₁, G.ρ₀)` in `G`. -/
def QuantumMITMStackelbergGame.detectorObjective
    (G : QuantumMITMStackelbergGame 𝕜 n) (P : Matrix n n 𝕜) : ℝ :=
  detectorBayesRisk G.c₁ G.c₀ P G.ρ₁ G.ρ₀

theorem QuantumMITMStackelbergGame.detectorObjective_def
    (G : QuantumMITMStackelbergGame 𝕜 n) (P : Matrix n n 𝕜) :
    G.detectorObjective P = detectorBayesRisk G.c₁ G.c₀ P G.ρ₁ G.ρ₀ := by rfl

/-- Leader's extended-real cost `u_A(ρ'₁, ρ'₀, P)` in `G`. -/
def QuantumMITMStackelbergGame.attackerObjectiveEReal
    (G : QuantumMITMStackelbergGame 𝕜 n) (ρ'₁ ρ'₀ P : Matrix n n 𝕜) : EReal :=
  attackerCostEReal G.ρ₁ G.ρ₀ G.lam ρ'₁ ρ'₀ P

theorem QuantumMITMStackelbergGame.attackerObjectiveEReal_def
    (G : QuantumMITMStackelbergGame 𝕜 n) (ρ'₁ ρ'₀ P : Matrix n n 𝕜) :
    G.attackerObjectiveEReal ρ'₁ ρ'₀ P =
      attackerCostEReal G.ρ₁ G.ρ₀ G.lam ρ'₁ ρ'₀ P := by rfl

/-- Leader's real-valued cost `u_A(ρ'₁, ρ'₀, P)` in `G`. -/
def QuantumMITMStackelbergGame.attackerObjective
    (G : QuantumMITMStackelbergGame 𝕜 n) (ρ'₁ ρ'₀ P : Matrix n n 𝕜) : ℝ :=
  attackerCost G.ρ₁ G.ρ₀ G.lam ρ'₁ ρ'₀ P

theorem QuantumMITMStackelbergGame.attackerObjective_def
    (G : QuantumMITMStackelbergGame 𝕜 n) (ρ'₁ ρ'₀ P : Matrix n n 𝕜) :
    G.attackerObjective ρ'₁ ρ'₀ P = attackerCost G.ρ₁ G.ρ₀ G.lam ρ'₁ ρ'₀ P := by rfl

/-- Follower optimality in `G`: `G.optimalMeasurement` is an orthogonal projection minimizing
`G.detectorObjective` over all POVM effects `P`. -/
theorem QuantumMITMStackelbergGame.detectorObjective_optimalMeasurement_le
    (G : QuantumMITMStackelbergGame 𝕜 n) {P : Matrix n n 𝕜} (hP : P.IsEffect) :
    G.detectorObjective G.optimalMeasurement ≤ G.detectorObjective P :=
  detectorBayesRisk_helstromProjection_le G.hρ₁ G.hρ₀ G.hc₁ hP

end GameStructure

end Papers.arxiv_2211_02228
