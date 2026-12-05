module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Çalıkyılmaz, Sadi Turgut, "Quantum
   search in sets with prior knowledge", arXiv:2207.10770, https://arxiv.org/abs/2207.10770.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Quantum Search with Prior Knowledge: Core Definitions

Core mathematical definitions and semantic APIs for the generic quantum search algorithm of
Umut Çalıkyılmaz and Sadi Turgut, *"Quantum search in sets with prior knowledge"*
(`arXiv:2207.10770`, `main.tex`).

The quantum search space on `N` elements is modeled as the complex Hilbert space
`EuclideanSpace ℂ (Fin N)` with computational basis states `Cslib.Quantum.ket i` and Born-rule
probabilities `Cslib.Quantum.measureProb` from `CslibFrontier.Foundations.Quantum.Measurement`.

## Main definitions

* `Papers.arxiv_2207_10770.initialState`: real-amplitude initial superposition `|ψ⟩`
  (Eq. (1), `main.tex:117`).
* `Papers.arxiv_2207_10770.nonSolutionState`: normalized non-solution state `|ns⟩`
  (Eq. (2), `main.tex:124`).
* `Papers.arxiv_2207_10770.oracleOp`: oracle reflection `O = I - 2|s⟩⟨s|`
  (Eq. (3), `main.tex:129`).
* `Papers.arxiv_2207_10770.reflectionOp`: state reflection `R = I - 2|ψ⟩⟨ψ|`
  (Eq. (4), `main.tex:133`).
* `Papers.arxiv_2207_10770.groverIterate`: single Grover iterate `G = R ∘ O` (`main.tex:137`).
* `Papers.arxiv_2207_10770.initialAngle`, `Papers.arxiv_2207_10770.finalAngle`: initial and
  post-iteration angles `φᵢ` and `θᵢ` (Eqs. (5)–(7), `main.tex:139-148`).
* `Papers.arxiv_2207_10770.stepSuccessProb`, `Papers.arxiv_2207_10770.stepFailProb`:
  per-step Born success and failure probabilities (Eqs. (8)–(9),
  `main.tex:155-164`).
* `Papers.arxiv_2207_10770.expectedItersAt`, `Papers.arxiv_2207_10770.expectedIters`:
  infinite-horizon expected iterations (Eqs. (10)–(12), `main.tex:175-189`).
* `Papers.arxiv_2207_10770.modExpectedIters`, `Papers.arxiv_2207_10770.constraintDefect`,
  `Papers.arxiv_2207_10770.IsFeasibleConfig`: finite-horizon modified method expected iterations
  and normalization constraints (Eqs. (13)–(15),
  `main.tex:200-215`).
* `Papers.arxiv_2207_10770.literalLagrangian`, `Papers.arxiv_2207_10770.repairedLagrangian`,
  `Papers.arxiv_2207_10770.SatisfiesOptimalityConditions`: Lagrangians and optimality equations
  for Section III (Eqs. (16)–(21), `\label{opt1}`–`\label{opt3}`, `main.tex:224-252`).
-/

public section

namespace Papers.arxiv_2207_10770

open Finset Real
open scoped InnerProductSpace

noncomputable section

/-! ### Section 2.1: Quantum States, Reflections, and Angles -/

/-- The initial quantum state `|ψ⟩ = ∑_{i=0}^{N-1} c_i |i⟩` with real amplitudes `c : Fin N → ℝ`
(Eq. (1), `main.tex:117`). Note that Eq. (1) prints `∑_{i=0}^N` while the
text (`main.tex:120`) and all subsequent sums (`main.tex:189,200,214,266`) index the `N`-element
search space by `i = 0, ..., N - 1`. -/
def initialState {N : ℕ} (c : Fin N → ℝ) : EuclideanSpace ℂ (Fin N) :=
  ∑ i : Fin N, (c i : ℂ) • Cslib.Quantum.ket i

/-- Coordinate evaluation of `initialState`. -/
@[simp]
theorem initialState_ofLp {N : ℕ} (c : Fin N → ℝ) (i : Fin N) :
    (initialState c).ofLp i = (c i : ℂ) := by
  simp [initialState, Finset.sum_apply, Cslib.Quantum.ket_apply]

/-- Inner product of a computational basis state `|i⟩` with `initialState c`. -/
@[simp]
theorem inner_ket_initialState {N : ℕ} (c : Fin N → ℝ) (i : Fin N) :
    ⟪Cslib.Quantum.ket i, initialState c⟫_ℂ = (c i : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [Cslib.Quantum.ket_apply, initialState_ofLp]

/-- Squared Euclidean norm of `initialState c`. -/
theorem norm_sq_initialState {N : ℕ} (c : Fin N → ℝ) :
    ‖initialState c‖ ^ 2 = ∑ i : Fin N, c i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [initialState_ofLp, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Normalization of `initialState c` when `∑ i, c i ^ 2 = 1`. -/
theorem norm_initialState_eq_one {N : ℕ} {c : Fin N → ℝ} (hc : ∑ i : Fin N, c i ^ 2 = 1) :
    ‖initialState c‖ = 1 := by
  have hsq : ‖initialState c‖ ^ 2 = 1 := by rw [norm_sq_initialState, hc]
  nlinarith [norm_nonneg (initialState c)]

/-- The normalized non-solution state
`|ns⟩ = (1 / √(1 - |c_s|²)) ∑_{i ≠ s} c_i |i⟩` (Eq. (2), `main.tex:124`). -/
def nonSolutionState {N : ℕ} (c : Fin N → ℝ) (s : Fin N) : EuclideanSpace ℂ (Fin N) :=
  (((Real.sqrt (1 - c s ^ 2))⁻¹ : ℝ) : ℂ) •
    ∑ i ∈ Finset.univ.erase s, (c i : ℂ) • Cslib.Quantum.ket i

/-- The solution coordinate of `nonSolutionState c s` vanishes. -/
@[simp]
theorem nonSolutionState_ofLp_self {N : ℕ} (c : Fin N → ℝ) (s : Fin N) :
    (nonSolutionState c s).ofLp s = 0 := by
  simp [nonSolutionState, Finset.sum_apply, Cslib.Quantum.ket_apply]

/-- Non-solution coordinate evaluation of `nonSolutionState c s`. -/
theorem nonSolutionState_ofLp_ne {N : ℕ} (c : Fin N → ℝ) {s i : Fin N} (his : i ≠ s) :
    (nonSolutionState c s).ofLp i =
      (((Real.sqrt (1 - c s ^ 2))⁻¹ * c i : ℝ) : ℂ) := by
  have hmem : i ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩
  simp only [nonSolutionState, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.univ.erase s) i (fun j ↦ (c j : ℂ))]
  simp only [hmem, ↓reduceIte]
  push_cast
  rfl

/-- `|s⟩` and `|ns⟩` are orthogonal. -/
@[simp]
theorem inner_ket_nonSolutionState_self {N : ℕ} (c : Fin N → ℝ) (s : Fin N) :
    ⟪Cslib.Quantum.ket s, nonSolutionState c s⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [Cslib.Quantum.ket_apply, nonSolutionState_ofLp_self]

/-- `|ns⟩` and `|s⟩` are orthogonal. -/
@[simp]
theorem inner_nonSolutionState_ket_self {N : ℕ} (c : Fin N → ℝ) (s : Fin N) :
    ⟪nonSolutionState c s, Cslib.Quantum.ket s⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_ket_nonSolutionState_self, map_zero]

/-- The oracle reflection operator `O = I - 2|s⟩⟨s|` (Eq. (3), `main.tex:129`), constructed
canonically as `Submodule.reflection` across `(ℂ ∙ |s⟩)ᗮ`. -/
def oracleOp {N : ℕ} (s : Fin N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  (ℂ ∙ Cslib.Quantum.ket s)ᗮ.reflection

/-- Explicit formula `O |ξ⟩ = |ξ⟩ - 2 ⟨s|ξ⟩ |s⟩` for the oracle operator (Eq. (3),
`main.tex:129`). -/
theorem oracleOp_apply {N : ℕ} (s : Fin N) (ξ : EuclideanSpace ℂ (Fin N)) :
    oracleOp s ξ = ξ - (2 * ⟪Cslib.Quantum.ket s, ξ⟫_ℂ) • Cslib.Quantum.ket s := by
  rw [oracleOp, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    Cslib.Quantum.norm_ket]
  simp only [map_one, one_pow, div_one, neg_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Nat.cast_ofNat]

/-- The oracle operator is involutive: `O² = I`. -/
@[simp]
theorem oracleOp_involutive {N : ℕ} (s : Fin N) (ξ : EuclideanSpace ℂ (Fin N)) :
    oracleOp s (oracleOp s ξ) = ξ :=
  Submodule.reflection_reflection _ ξ

/-- The reflection operator `R_ψ = I - 2|ψ⟩⟨ψ|` for a state `|ψ⟩` (Eq. (4), `main.tex:133`),
constructed canonically as `Submodule.reflection` across `(ℂ ∙ |ψ⟩)ᗮ`. -/
def reflectionOp {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  (ℂ ∙ ψ)ᗮ.reflection

/-- Explicit formula `R_ψ |ξ⟩ = |ξ⟩ - 2 ⟨ψ|ξ⟩ |ψ⟩` for a unit vector `|ψ⟩` (Eq. (4),
`main.tex:133`). -/
theorem reflectionOp_apply {N : ℕ} {ψ : EuclideanSpace ℂ (Fin N)} (hψ : ‖ψ‖ = 1)
    (ξ : EuclideanSpace ℂ (Fin N)) :
    reflectionOp ψ ξ = ξ - (2 * ⟪ψ, ξ⟫_ℂ) • ψ := by
  rw [reflectionOp, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    hψ]
  simp only [map_one, one_pow, div_one, neg_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Nat.cast_ofNat]

/-- The reflection operator is involutive: `R_ψ² = I`. -/
@[simp]
theorem reflectionOp_involutive {N : ℕ} (ψ ξ : EuclideanSpace ℂ (Fin N)) :
    reflectionOp ψ (reflectionOp ψ ξ) = ξ :=
  Submodule.reflection_reflection _ ξ

/-- Single Grover iteration `G = R_ψ ∘ O` for initial amplitudes `c` and marked index `s`
(`main.tex:137`). -/
def groverIterate {N : ℕ} (c : Fin N → ℝ) (s : Fin N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  (oracleOp s).trans (reflectionOp (initialState c))

/-- Evaluation of a single Grover iterate `G |ξ⟩ = R_ψ (O |ξ⟩)`. -/
theorem groverIterate_apply {N : ℕ} (c : Fin N → ℝ) (s : Fin N) (ξ : EuclideanSpace ℂ (Fin N)) :
    groverIterate c s ξ = reflectionOp (initialState c) (oracleOp s ξ) := by
  rfl

/-- Applying `0` Grover iterations acts as the identity. -/
theorem groverIterate_pow_zero_apply {N : ℕ} (c : Fin N → ℝ) (s : Fin N)
    (ξ : EuclideanSpace ℂ (Fin N)) :
    (groverIterate c s ^ 0) ξ = ξ := by
  simp

/-- Applying `m + 1` Grover iterations equals applying `G` after `m` iterations. -/
theorem groverIterate_pow_succ_apply {N : ℕ} (c : Fin N → ℝ) (s : Fin N) (m : ℕ)
    (ξ : EuclideanSpace ℂ (Fin N)) :
    (groverIterate c s ^ (m + 1)) ξ = groverIterate c s ((groverIterate c s ^ m) ξ) := by
  rw [pow_succ']
  rfl

/-- Initial angle `φ_i = arcsin c_i` between `|ψ⟩` and `|ns⟩` (Eq. (5), `main.tex:139`). -/
def initialAngle {N : ℕ} (c : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.arcsin (c i)

/-- Explicit `arcsin` formula for `initialAngle`. -/
theorem initialAngle_eq_arcsin {N : ℕ} (c : Fin N → ℝ) (i : Fin N) :
    initialAngle c i = Real.arcsin (c i) := by
  rfl

/-- Hypothetical final angle `θ_i = (2m + 1) arcsin c_i` after `m` Grover iterations
(Eqs. (6)–(7), `main.tex:143,148`). -/
def finalAngle {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) : ℝ :=
  (2 * (m : ℝ) + 1) * initialAngle c i

/-- Formula for `finalAngle` in terms of `initialAngle`. -/
theorem finalAngle_eq_mul_initialAngle {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    finalAngle m c i = (2 * (m : ℝ) + 1) * initialAngle c i := by
  rfl

/-- Formula for `finalAngle` in terms of `Real.arcsin`. -/
theorem finalAngle_eq_mul_arcsin {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    finalAngle m c i = (2 * (m : ℝ) + 1) * Real.arcsin (c i) := by
  rfl

/-- Base case `finalAngle 0 c i = initialAngle c i`. -/
@[simp]
theorem finalAngle_zero {N : ℕ} (c : Fin N → ℝ) (i : Fin N) :
    finalAngle 0 c i = initialAngle c i := by
  simp [finalAngle]

/-- Inductive step `finalAngle (m + 1) c i = finalAngle m c i + 2 * initialAngle c i`. -/
theorem finalAngle_succ {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    finalAngle (m + 1) c i = finalAngle m c i + 2 * initialAngle c i := by
  simp only [finalAngle, Nat.cast_add, Nat.cast_one]
  ring

/-- Probability `P(succ | i) = |⟨i | G^m | ψ⟩|²` of identifying solution `i` after `m` Grover
iterations (Eq. (8), `main.tex:155`), via `Cslib.Quantum.measureProb`. -/
def stepSuccessProb {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) : ℝ :=
  Cslib.Quantum.measureProb ((groverIterate c i ^ m) (initialState c)) {i}

/-- Evaluation of `stepSuccessProb` as a singleton `Cslib.Quantum.measureProb`. -/
theorem stepSuccessProb_eq_measureProb {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    stepSuccessProb m c i =
      Cslib.Quantum.measureProb ((groverIterate c i ^ m) (initialState c)) {i} := by
  rfl

/-- Probability `P(fail | i) = 1 - P(succ | i)` of failing to identify solution `i`
(Eq. (9), `main.tex:163`). -/
def stepFailProb {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) : ℝ :=
  1 - stepSuccessProb m c i

/-- Evaluation of `stepFailProb` as `1 - stepSuccessProb`. -/
theorem stepFailProb_eq_one_sub {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    stepFailProb m c i = 1 - stepSuccessProb m c i := by
  rfl

/-- `stepSuccessProb` equals the squared inner-product modulus `|⟨i | G^m | ψ⟩|²`
(Eq. (8), `main.tex:155`). -/
theorem stepSuccessProb_eq_norm_inner_sq {N : ℕ} (m : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    stepSuccessProb m c i =
      ‖⟪Cslib.Quantum.ket i, (groverIterate c i ^ m) (initialState c)⟫_ℂ‖ ^ 2 := by
  have hinner :
      ⟪Cslib.Quantum.ket i, (groverIterate c i ^ m) (initialState c)⟫_ℂ =
        ((groverIterate c i ^ m) (initialState c)).ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [Cslib.Quantum.ket_apply]
  rw [stepSuccessProb, Cslib.Quantum.measureProb, Finset.sum_singleton, hinner]

/-- `stepFailProb` equals the measurement probability on the complement `{i}ᶜ` for any unit
initial state. -/
theorem stepFailProb_eq_measureProb_compl {N : ℕ} (m : ℕ) {c : Fin N → ℝ}
    (hc : ∑ k : Fin N, c k ^ 2 = 1) (i : Fin N) :
    stepFailProb m c i =
      Cslib.Quantum.measureProb ((groverIterate c i ^ m) (initialState c)) ({i}ᶜ) := by
  rw [Cslib.Quantum.measureProb_compl, LinearIsometryEquiv.norm_map,
    norm_initialState_eq_one hc, one_pow, stepFailProb, stepSuccessProb]

/-! ### Section 2.2: Infinite-Horizon Expected Iterations -/

/-- Probability `∏_{k=0}^{j-1} cos² θ_i^{(k)}` that steps `0, ..., j - 1` all fail when the
solution is `i` (0-based indexing; `j = 0` gives the empty product `1`, Eq. (11),
`main.tex:182`). -/
def failPrefixProb {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, Real.cos (θ k i) ^ 2

/-- Product formula for `failPrefixProb`. -/
theorem failPrefixProb_eq_prod {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) :
    failPrefixProb θ i j = ∏ k ∈ Finset.range j, Real.cos (θ k i) ^ 2 := by
  rfl

/-- Empty product convention: `failPrefixProb θ i 0 = 1` (Eq. (11), `main.tex:182`). -/
@[simp]
theorem failPrefixProb_zero {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) :
    failPrefixProb θ i 0 = 1 := by
  simp [failPrefixProb]

/-- Recurrence `failPrefixProb θ i (j + 1) = failPrefixProb θ i j * cos²(θ j i)`. -/
theorem failPrefixProb_succ {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) :
    failPrefixProb θ i (j + 1) = failPrefixProb θ i j * Real.cos (θ j i) ^ 2 := by
  simp [failPrefixProb, Finset.prod_range_succ]

/-- `failPrefixProb` is nonnegative. -/
theorem failPrefixProb_nonneg {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) :
    0 ≤ failPrefixProb θ i j :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- `failPrefixProb` is at most `1`. -/
theorem failPrefixProb_le_one {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) :
    failPrefixProb θ i j ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ ?_
  nlinarith [Real.sin_sq_add_cos_sq (θ k i), sq_nonneg (Real.sin (θ k i))]

/-- Probability that the search first succeeds at step `j` when the solution is `i`. -/
def hitProb {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) : ℝ :=
  failPrefixProb θ i j * Real.sin (θ j i) ^ 2

/-- Multiplicative formula for `hitProb`. -/
theorem hitProb_eq_mul {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) :
    hitProb θ i j = failPrefixProb θ i j * Real.sin (θ j i) ^ 2 := by
  rfl

/-- `hitProb` equals the drop `failPrefixProb θ i j - failPrefixProb θ i (j + 1)`. -/
theorem hitProb_eq_sub {N : ℕ} (θ : ℕ → Fin N → ℝ) (i : Fin N) (j : ℕ) :
    hitProb θ i j = failPrefixProb θ i j - failPrefixProb θ i (j + 1) := by
  rw [hitProb, failPrefixProb_succ]
  have hsc : Real.sin (θ j i) ^ 2 = 1 - Real.cos (θ j i) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ j i)]
  rw [hsc]
  ring

/-- Expected number of Grover iterations `E_i = ∑'_{j ≥ 0} m_j ∏_{k < j} cos² θ_i^{(k)}` when the
solution is `i` (Eq. (10), `main.tex:175`). -/
def expectedItersAt {N : ℕ} (m : ℕ → ℝ) (θ : ℕ → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑' j : ℕ, m j * failPrefixProb θ i j

/-- Series formula for `expectedItersAt` (Eq. (10), `main.tex:175`). -/
theorem expectedItersAt_eq_tsum {N : ℕ} (m : ℕ → ℝ) (θ : ℕ → Fin N → ℝ) (i : Fin N) :
    expectedItersAt m θ i = ∑' j : ℕ, m j * failPrefixProb θ i j := by
  rfl

/-- Total expected number of Grover iterations `E = ∑_{i=0}^{N-1} p_i E_i` under prior distribution
`p` (Eq. (12), `main.tex:189`). -/
def expectedIters {N : ℕ} (p : Fin N → ℝ) (m : ℕ → ℝ) (θ : ℕ → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * expectedItersAt m θ i

/-- Weighted sum formula for `expectedIters` (Eq. (12), `main.tex:189`). -/
theorem expectedIters_eq_sum {N : ℕ} (p : Fin N → ℝ) (m : ℕ → ℝ) (θ : ℕ → Fin N → ℝ) :
    expectedIters p m θ = ∑ i : Fin N, p i * expectedItersAt m θ i := by
  rfl

/-! ### Sections 2.3–2.4: Modified Finite-Horizon Method and Constraints -/

/-- The predetermined final-step Grover iteration count `(π / 4) √N` (`main.tex:196`). -/
def groverFinalIters (N : ℕ) : ℝ :=
  (Real.pi / 4) * Real.sqrt N

/-- Explicit formula for `groverFinalIters`. -/
theorem groverFinalIters_eq (N : ℕ) :
    groverFinalIters N = (Real.pi / 4) * Real.sqrt N := by
  rfl

/-- Step iteration count for the `(K + 1)`-step modified method: `m j` for `j < K` and `mLast`
at the final step `j = K` (`main.tex:196`). -/
def modStepCount {K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (j : Fin (K + 1)) : ℝ :=
  Fin.lastCases mLast m j

/-- Evaluation of `modStepCount` on an optimizable step `j : Fin K`. -/
@[simp]
theorem modStepCount_castSucc {K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (j : Fin K) :
    modStepCount m mLast j.castSucc = m j := by
  simp [modStepCount]

/-- Evaluation of `modStepCount` on the final step `Fin.last K`. -/
@[simp]
theorem modStepCount_last {K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) :
    modStepCount m mLast (Fin.last K) = mLast := by
  simp [modStepCount]

/-- Finite-horizon prefix failure probability `∏_{k < j} cos² θ_i^{(k)}` for `j : Fin (K + 1)`
(Eq. (13), `main.tex:200`). -/
def modFailPrefixProb {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) (j : Fin (K + 1)) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)), Real.cos (θ k i) ^ 2

/-- Product formula for `modFailPrefixProb`. -/
theorem modFailPrefixProb_eq_prod {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N)
    (j : Fin (K + 1)) :
    modFailPrefixProb θ i j =
      ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)), Real.cos (θ k i) ^ 2 := by
  rfl

/-- Prefix failure probability at step `0` equals `1`. -/
@[simp]
theorem modFailPrefixProb_zero {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) :
    modFailPrefixProb θ i 0 = 1 := by
  simp [modFailPrefixProb]

/-- Prefix failure probability at the final step `Fin.last K` is the full product over `Fin K`. -/
theorem modFailPrefixProb_last {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) :
    modFailPrefixProb θ i (Fin.last K) = ∏ k : Fin K, Real.cos (θ k i) ^ 2 := by
  have hfilt :
      Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (Fin.last K : ℕ)) = Finset.univ := by
    ext k
    simp
  rw [modFailPrefixProb, hfilt]

/-- Recurrence for `modFailPrefixProb` advancing from `j.castSucc` to `j.succ`. -/
theorem modFailPrefixProb_succ {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) (j : Fin K) :
    modFailPrefixProb θ i j.succ = modFailPrefixProb θ i j.castSucc * Real.cos (θ j i) ^ 2 := by
  have hfilt :
      Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j.succ : ℕ)) =
        insert j (Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j.castSucc : ℕ))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
  have hnotmem : j ∉ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j.castSucc : ℕ)) := by
    simp
  rw [modFailPrefixProb, hfilt, Finset.prod_insert hnotmem, mul_comm, modFailPrefixProb]

/-- `modFailPrefixProb` is nonnegative. -/
theorem modFailPrefixProb_nonneg {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N)
    (j : Fin (K + 1)) : 0 ≤ modFailPrefixProb θ i j :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- `modFailPrefixProb` is at most `1`. -/
theorem modFailPrefixProb_le_one {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N)
    (j : Fin (K + 1)) : modFailPrefixProb θ i j ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ ?_
  nlinarith [Real.sin_sq_add_cos_sq (θ k i), sq_nonneg (Real.sin (θ k i))]

/-- Expected number of iterations for solution `i` in the `(K + 1)`-step modified method
(Eq. (13), `main.tex:200`). -/
def modExpectedItersAt {N K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∑ j : Fin (K + 1), modStepCount m mLast j * modFailPrefixProb θ i j

/-- Sum formula for `modExpectedItersAt`. -/
theorem modExpectedItersAt_eq_sum {N K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ)
    (i : Fin N) :
    modExpectedItersAt m mLast θ i =
      ∑ j : Fin (K + 1), modStepCount m mLast j * modFailPrefixProb θ i j := by
  rfl

/-- Total expected number of iterations `E` for the `(K + 1)`-step modified method
(Eq. (13), `main.tex:200`). -/
def modExpectedIters {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ) (mLast : ℝ)
    (θ : Fin K → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * modExpectedItersAt m mLast θ i

/-- Weighted sum formula for `modExpectedIters` (Eq. (13), `main.tex:200`). -/
theorem modExpectedIters_eq_sum {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ) (mLast : ℝ)
    (θ : Fin K → Fin N → ℝ) :
    modExpectedIters p m mLast θ = ∑ i : Fin N, p i * modExpectedItersAt m mLast θ i := by
  rfl

/-- Constraint function `Γ^{(j)} = ∑_{i=0}^{N-1} (θ_i^{(j)})² - 4 (m^{(j)})²`
(Eq. (17), `main.tex:230`). -/
def constraintDefect {N K : ℕ} (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (j : Fin K) : ℝ :=
  (∑ i : Fin N, θ j i ^ 2) - 4 * m j ^ 2

/-- Explicit formula for `constraintDefect` (Eq. (17), `main.tex:230`). -/
theorem constraintDefect_eq {N K : ℕ} (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (j : Fin K) :
    constraintDefect m θ j = (∑ i : Fin N, θ j i ^ 2) - 4 * m j ^ 2 := by
  rfl

/-- Feasibility predicate `∀ j, ∑_i (θ_i^{(j)})² = 4 (m^{(j)})²` for the modified method
(Eq. (15), `main.tex:214`). -/
def IsFeasibleConfig {N K : ℕ} (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) : Prop :=
  ∀ j : Fin K, constraintDefect m θ j = 0

/-- Characterization of `IsFeasibleConfig` in terms of `constraintDefect`. -/
theorem isFeasibleConfig_iff_defect_zero {N K : ℕ} (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) :
    IsFeasibleConfig m θ ↔ ∀ j : Fin K, constraintDefect m θ j = 0 := by
  rfl

/-- Characterization of `IsFeasibleConfig` as the explicit sum-of-squares constraint Eq. (15). -/
theorem isFeasibleConfig_iff {N K : ℕ} (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) :
    IsFeasibleConfig m θ ↔ ∀ j : Fin K, ∑ i : Fin N, θ j i ^ 2 = 4 * m j ^ 2 := by
  simp [IsFeasibleConfig, constraintDefect, sub_eq_zero]

/-! ### Section III: Lagrangians and Optimality Conditions -/

/-- The literal Lagrangian printed in Eq. (16) (`main.tex:224`):
`L_lit = E - ∑_{j=1}^{n-1} λ^{(j)} Γ^{(j)}`. -/
def literalLagrangian {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ) (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) : ℝ :=
  modExpectedIters p m mLast θ - ∑ j : Fin K, lam j * constraintDefect m θ j

/-- Explicit formula for `literalLagrangian` (Eq. (16), `main.tex:224`). -/
theorem literalLagrangian_eq {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ) (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    literalLagrangian p mLast m θ lam =
      modExpectedIters p m mLast θ - ∑ j : Fin K, lam j * constraintDefect m θ j := by
  rfl

/-- The sign-corrected Lagrangian `L_+ = E + ∑_{j=1}^{n-1} λ^{(j)} Γ^{(j)}` whose stationarity
equations match Eqs. (19)–(21) with positive multipliers `λ^{(j)*}`. -/
def repairedLagrangian {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ) (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) : ℝ :=
  modExpectedIters p m mLast θ + ∑ j : Fin K, lam j * constraintDefect m θ j

/-- Explicit formula for `repairedLagrangian`. -/
theorem repairedLagrangian_eq {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ) (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    repairedLagrangian p mLast m θ lam =
      modExpectedIters p m mLast θ + ∑ j : Fin K, lam j * constraintDefect m θ j := by
  rfl

/-- Punctured prefix failure product `∏_{k < j, k ≠ ℓ} cos² θ_i^{(k)}` appearing in Eq. (21)
(`\label{opt3}`, `main.tex:250`). -/
def modFailPrefixProbWithout {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N) (ℓ : Fin K)
    (j : Fin (K + 1)) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ) ∧ k ≠ ℓ), Real.cos (θ k i) ^ 2

/-- Product formula for `modFailPrefixProbWithout`. -/
theorem modFailPrefixProbWithout_eq_prod {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N)
    (ℓ : Fin K) (j : Fin (K + 1)) :
    modFailPrefixProbWithout θ i ℓ j =
      ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ) ∧ k ≠ ℓ),
        Real.cos (θ k i) ^ 2 := by
  rfl

/-- Factoring out `cos² θ_i^{(ℓ)}` from `modFailPrefixProb` whenever `ℓ < j`. -/
theorem modFailPrefixProb_eq_mul_without {N K : ℕ} (θ : Fin K → Fin N → ℝ) (i : Fin N)
    {ℓ : Fin K} {j : Fin (K + 1)} (hℓj : (ℓ : ℕ) < (j : ℕ)) :
    modFailPrefixProb θ i j =
      Real.cos (θ ℓ i) ^ 2 * modFailPrefixProbWithout θ i ℓ j := by
  have hmem : ℓ ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)) := by
    simp [hℓj]
  have herase :
      (Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ))).erase ℓ =
        Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ) ∧ k ≠ ℓ) := by
    ext k
    simp [and_comm]
  rw [modFailPrefixProb, ← Finset.mul_prod_erase _ _ hmem, herase, modFailPrefixProbWithout]

/-- Remaining expected cost `R_i^{(ℓ)} = ∑_{j=ℓ+1}^n m^{(j)} ∏_{k=ℓ+1}^{j-1} cos² θ_i^{(k)}`
after step `ℓ`, used in the transcendental reduction of Eq. (21) (`main.tex:262`). -/
def remainingCost {N K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
    modStepCount m mLast j *
      ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (ℓ : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)),
        Real.cos (θ k i) ^ 2

/-- Sum formula for `remainingCost`. -/
theorem remainingCost_eq_sum {N K : ℕ} (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin K) :
    remainingCost m mLast θ i ℓ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
        modStepCount m mLast j *
          ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (ℓ : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)),
            Real.cos (θ k i) ^ 2 := by
  rfl

/-- The three repaired optimality conditions of Section III (`main.tex:242-252`):
Eq. (19) (with product factor index `k` instead of the typographical `j`), Eq. (20), and
Eq. (21). -/
structure SatisfiesOptimalityConditions {N K : ℕ} (p : Fin N → ℝ) (mLast : ℝ)
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) : Prop where
  /-- Repaired Eq. (19) (`\label{opt1}`, `main.tex:242`):
  `∑_i p_i ∏_{k < j} cos² θ_i^{(k)*} = 8 λ^{(j)*} m^{(j)*}`. -/
  opt_m : ∀ j : Fin K,
    ∑ i : Fin N, p i * modFailPrefixProb θ i j.castSucc = 8 * lam j * m j
  /-- Eq. (20) (`\label{opt2}`, `main.tex:246`):
  `∑_i (θ_i^{(j)*})² = 4 (m^{(j)*})²`. -/
  opt_constraint : ∀ j : Fin K,
    ∑ i : Fin N, θ j i ^ 2 = 4 * m j ^ 2
  /-- Eq. (21) (`\label{opt3}`, `main.tex:250`):
  `p_i cos θ_i^{(ℓ)*} sin θ_i^{(ℓ)*} ∑_{j > ℓ} m^{(j)*} ∏_{k < j, k ≠ ℓ} cos² θ_i^{(k)*} =
   λ^{(ℓ)*} θ_i^{(ℓ)*}`. -/
  opt_theta : ∀ (ℓ : Fin K) (i : Fin N),
    p i * Real.cos (θ ℓ i) * Real.sin (θ ℓ i) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ (ℓ : ℕ) < (j : ℕ)),
        modStepCount m mLast j * modFailPrefixProbWithout θ i ℓ j =
      lam ℓ * θ ℓ i

/-- Literal formula printed in Eq. (19) (`\label{opt1}`, `main.tex:242`), where the product factor
uses `θ_i^{(j)*}` rather than `θ_i^{(k)*}`. Formalized to witness the Case-1 index discrepancy
in `Optimality.lean`. -/
def SatisfiesLiteralOpt1 {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) : Prop :=
  ∀ j : Fin K,
    ∑ i : Fin N, p i * ∏ _k ∈ Finset.range (j : ℕ), Real.cos (θ j i) ^ 2 = 8 * lam j * m j

/-- Characterization of `SatisfiesLiteralOpt1`. -/
theorem satisfiesLiteralOpt1_iff {N K : ℕ} (p : Fin N → ℝ) (m : Fin K → ℝ)
    (θ : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    SatisfiesLiteralOpt1 p m θ lam ↔
      ∀ j : Fin K,
        ∑ i : Fin N, p i * ∏ _k ∈ Finset.range (j : ℕ), Real.cos (θ j i) ^ 2 =
          8 * lam j * m j := by
  rfl

end

end Papers.arxiv_2207_10770
