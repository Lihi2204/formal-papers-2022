module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyong-Hao Chen, "Lower bounds for adiabatic
   quantum algorithms by quantum speed limits", arXiv:2207.01604v1,
   https://arxiv.org/abs/2207.01604, DOI: https://doi.org/10.1103/physrevresearch.5.033175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2207_01604.TypeIAlgorithms

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-II Optimization Hamiltonians, Adiabatic Grover Search, and Ising Chains

This file formalizes Type-II diagonal cost Hamiltonians, adiabatic Grover search, and the
periodic 1D Ising chain example from Jyong-Hao Chen, *Lower bounds for adiabatic quantum
algorithms by quantum speed limits* (`arXiv:2207.01604v1`):

- Type-II diagonal cost Hamiltonian `H₁ = ∑_z h(z) |z⟩⟨z|` (`Final Hamiltonian of Type II`,
  `main.tex:500-578`), exact expectation values `⟨H₁⟩₀ = h̄ = 2⁻ⁿ Tr(H₁)`,
  `⟨H₁²⟩₀ = h²̄ = 2⁻ⁿ Tr(H₁²)`, and variance formula `δV_n = √(h²̄ - h̄²)`.
- Footnote 3 (`main.tex:539-549`): matrix Frobenius vs. nuclear (trace) norm characterization
  `‖H₁‖_F² = ‖H₁‖_* ↔ h²̄ = h̄` for nonnegative cost functions `h ≥ 0`, paired with a concrete
  signed counterexample showing the nonnegativity hypothesis is necessary.
- Adiabatic Grover search (`main.tex:579-600` and Supplemental Material Section S4,
  `main.tex:1128-1188`): equivalence of Type-II and Type-I projector formulations, overlap
  `|⟨Φ₁ | Φ₀⟩|² = M / N` (`eq: C function Grover asymptotic multiple`), and lower bound
  `1 / δV_n ≥ √(N / M)` (`Θ(√(N / M))`).
- Periodic 1D Ising chain `H₁ = -∑_{i=0}^{n-1} Z_i Z_{i+1}` (Supplemental Material Section S2,
  `main.tex:343-345, 962-1025`): `Z |+⟩ = |-⟩`, `Z |-⟩ = |+⟩`, `⟨H₁⟩₀ = 0`, `⟨H₁²⟩₀ = n`,
  `δV_n = √n`, and `1 / δV_n → 0` as `n → ∞`.
-/

public section

namespace Papers.arxiv_2207_01604

open scoped InnerProductSpace Matrix
open Cslib.Quantum Cslib.BitString Finset Filter Asymptotics

section TypeIIGeneral

/-- Diagonal cost Hamiltonian `H₁ = ∑_{z ∈ {0,1}^n} h(z) |z⟩⟨z|`
(`Final Hamiltonian of Type II`, `main.tex:505-508`). -/
noncomputable def diagonalCostOp {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    QubitSpace n →L[ℂ] QubitSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun z => (h z : ℂ) * v.ofLp z)
      map_add' := fun x y => by ext z; simp only [PiLp.add_apply]; ring
      map_smul' := fun c x => by
        ext z; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Coordinate action of `diagonalCostOp h`. -/
theorem diagonalCostOp_ofLp {n : ℕ} (h : (Fin n → Bool) → ℝ) (v : QubitSpace n)
    (z : Fin n → Bool) :
    (diagonalCostOp h v).ofLp z = (h z : ℂ) * v.ofLp z := by
  rfl

/-- `diagonalCostOp h` equals `∑_{z ∈ {0,1}^n} h(z) |z⟩⟨z|` (`Final Hamiltonian of Type II`). -/
theorem diagonalCostOp_eq_sum_rankOne {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    diagonalCostOp h = ∑ z : Fin n → Bool, (h z : ℂ) • rankOneProjector (ket z) := by
  ext v z
  rw [diagonalCostOp_ofLp, FunLike.coe_sum, Finset.sum_apply, ofLp_sum]
  simp only [smul_apply, PiLp.smul_apply, rankOneProjector_apply, ket_apply, smul_eq_mul]
  have hinner : ∀ x : Fin n → Bool, ⟪ket x, v⟫_ℂ = v.ofLp x := by
    intro x
    rw [PiLp.inner_apply]
    simp [ket_apply, RCLike.inner_apply]
  simp_rw [hinner]
  have hterm : ∀ x : Fin n → Bool,
      (h x : ℂ) * (v.ofLp x * (if z = x then (1 : ℂ) else 0)) =
        if x = z then (h z : ℂ) * v.ofLp z else 0 := by
    intro x
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [Ne.symm hxz, hxz]
  simp_rw [hterm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- `diagonalCostOp h` is self-adjoint. -/
theorem isSelfAdjoint_diagonalCostOp {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    IsSelfAdjoint (diagonalCostOp h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, diagonalCostOp_ofLp, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  refine sum_congr rfl fun z _ => ?_
  ring

/-- The square of `diagonalCostOp h` is `diagonalCostOp (fun z => (h z) ^ 2)`. -/
theorem diagonalCostOp_mul_self {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    diagonalCostOp h * diagonalCostOp h = diagonalCostOp (fun z => (h z) ^ 2) := by
  ext v z
  change (diagonalCostOp h (diagonalCostOp h v)).ofLp z = _
  simp only [diagonalCostOp_ofLp]
  push_cast
  ring

/-- Matrix representation `diag(h(z))` of `diagonalCostOp h` in the computational basis. -/
noncomputable def diagonalCostMatrix {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (fun z => (h z : ℂ))

/-- Arithmetic average `h̄ = 2^{-n} ∑_{z ∈ {0,1}^n} h(z)` (`main.tex:515-523`). -/
noncomputable def costMean {n : ℕ} (h : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ z : Fin n → Bool, h z

/-- Second-moment arithmetic average `h²̄ = 2^{-n} ∑_{z ∈ {0,1}^n} h(z)²` (`main.tex:525-533`). -/
noncomputable def costSqMean {n : ℕ} (h : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ z : Fin n → Bool, (h z) ^ 2

/-- Trace identity `h̄ = 2^{-n} Re(Tr H₁)` (`main.tex:515-523`). -/
theorem costMean_eq_trace {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    costMean h = ((2 ^ n : ℕ) : ℝ)⁻¹ * (diagonalCostMatrix h).trace.re := by
  unfold costMean diagonalCostMatrix
  rw [Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- Trace identity `h²̄ = 2^{-n} Re(Tr H₁²)` (`main.tex:525-533`). -/
theorem costSqMean_eq_trace {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    costSqMean h =
      ((2 ^ n : ℕ) : ℝ)⁻¹ * ((diagonalCostMatrix h * diagonalCostMatrix h).trace).re := by
  unfold costSqMean diagonalCostMatrix
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  norm_cast
  ring

/-- First moment `⟨Φ₀ | H₁ | Φ₀⟩ = h̄` for `|Φ₀⟩ = |+⟩^{⊗ n}` (`main.tex:509-523`). -/
theorem expectVal_diagonalCostOp_uniform {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    expectVal (diagonalCostOp h) (uniformSuperposition n) = costMean h := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [expectVal_eq_re_inner]
  unfold costMean
  rw [PiLp.inner_apply, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [diagonalCostOp_ofLp, uniformSuperposition_ofLp, RCLike.inner_apply]
  simp only [map_inv₀, Complex.conj_ofReal]
  norm_cast
  have hsq : (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ =
      ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2pos.le]
  calc h z * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹
      = ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹) * h z := by ring
    _ = ((2 ^ n : ℕ) : ℝ)⁻¹ * h z := by rw [hsq]

/-- Second moment `⟨Φ₀ | H₁² | Φ₀⟩ = h²̄` for `|Φ₀⟩ = |+⟩^{⊗ n}` (`main.tex:525-533`). -/
theorem expectVal_diagonalCostOp_sq_uniform {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    expectVal (diagonalCostOp h * diagonalCostOp h) (uniformSuperposition n) = costSqMean h := by
  rw [diagonalCostOp_mul_self, expectVal_diagonalCostOp_uniform]
  rfl

/-- Quantum uncertainty of a Type-II diagonal Hamiltonian on `|+⟩^{⊗ n}` equals the standard
deviation `√(h²̄ - h̄²)` of the cost function (`main.tex:509-537`). -/
theorem quantumUncertainty_diagonalCostOp_uniform {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    quantumUncertainty (diagonalCostOp h) (uniformSuperposition n) =
      Real.sqrt (costSqMean h - (costMean h) ^ 2) := by
  rw [quantumUncertainty_eq_sqrt_sub, expectVal_diagonalCostOp_sq_uniform,
    expectVal_diagonalCostOp_uniform]

/-- Under the Type-II moments condition `h²̄ = h̄`
(`eq: condition for restrcited combinotorial optimization problem`, `main.tex:550-577`),
`0 ≤ h̄ ≤ 1` and `δV_n = √(h̄ (1 - h̄))` (`eq: lower bound on runtime type II`). -/
theorem typeII_moments_consequences {n : ℕ} {h : (Fin n → Bool) → ℝ}
    (hmom : costSqMean h = costMean h) :
    costMean h ∈ Set.Icc (0 : ℝ) 1 ∧
      quantumUncertainty (diagonalCostOp h) (uniformSuperposition n) =
        Real.sqrt (costMean h * (1 - costMean h)) := by
  have hsm : SatisfiesMomentsCondition (diagonalCostOp h) (uniformSuperposition n) := by
    rw [satisfiesMomentsCondition_iff, expectVal_diagonalCostOp_sq_uniform,
      expectVal_diagonalCostOp_uniform, hmom]
  refine ⟨?_, ?_⟩
  · have hmem := expectVal_mem_Icc_of_momentsCondition (isSelfAdjoint_diagonalCostOp h)
      (norm_uniformSuperposition n) hsm
    rwa [expectVal_diagonalCostOp_uniform] at hmem
  · rw [quantumUncertainty_of_momentsCondition hsm, expectVal_diagonalCostOp_uniform]

/-- Squared Frobenius norm `‖A‖_F²` using Mathlib's `Matrix.frobeniusSeminormedAddCommGroup`. -/
noncomputable def frobeniusNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  (@norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A) ^ 2

/-- For a diagonal real cost matrix `H₁ = diag(h(z))`, `‖H₁‖_F² = ∑_z h(z)²`. -/
theorem frobeniusNormSq_diagonalCostMatrix {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    frobeniusNormSq (diagonalCostMatrix h) = ∑ z : Fin n → Bool, (h z) ^ 2 := by
  unfold frobeniusNormSq
  have hdef := @Matrix.frobenius_norm_def (Fin n → Bool) (Fin n → Bool) ℂ _ _ _
    (diagonalCostMatrix h)
  rw [hdef]
  have hsum_nonneg : 0 ≤ ∑ i : Fin n → Bool, ∑ j : Fin n → Bool,
      ‖diagonalCostMatrix h i j‖ ^ (2 : ℝ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg]
  norm_num
  refine sum_congr rfl fun i _ => ?_
  have hinner : ∑ j : Fin n → Bool, ‖diagonalCostMatrix h i j‖ ^ 2 = (h i) ^ 2 := by
    have hterm : ∀ j : Fin n → Bool,
        ‖diagonalCostMatrix h i j‖ ^ 2 = if j = i then (h i) ^ 2 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [diagonalCostMatrix, Matrix.diagonal_apply_eq, Complex.norm_real,
          Real.norm_eq_abs]
      · simp [diagonalCostMatrix, Matrix.diagonal_apply_ne _ (Ne.symm hji), hji]
    simp_rw [hterm]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  exact hinner

/-- For a diagonal real cost matrix `H₁ = diag(h(z))`, the nuclear (trace) norm equals
`‖H₁‖_* = ∑_z |h(z)|`. -/
theorem traceNorm_diagonalCostMatrix {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    (diagonalCostMatrix h).traceNorm = ∑ z : Fin n → Bool, |h z| := by
  apply le_antisymm
  · obtain ⟨U, hU, hUeq, _⟩ := Matrix.traceNorm_eq_max_re_trace (diagonalCostMatrix h)
    rw [← hUeq, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply]
    refine sum_le_sum fun z _ => ?_
    have hentry : (Uᴴ * diagonalCostMatrix h) z z = starRingEnd ℂ (U z z) * (h z : ℂ) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ w : Fin n → Bool,
          Uᴴ z w * diagonalCostMatrix h w z =
            if w = z then starRingEnd ℂ (U z z) * (h z : ℂ) else 0 := by
        intro w
        by_cases hwz : w = z
        · subst hwz
          simp [diagonalCostMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        · simp [diagonalCostMatrix, hwz]
      simp_rw [hterm]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hentry]
    have hUzz : ‖U z z‖ ≤ 1 := by
      have hprod : (Uᴴ * U) z z = 1 := by
        have hm : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
        rw [hm, Matrix.one_apply_eq]
      have hsum : ∑ w : Fin n → Bool, ‖U w z‖ ^ 2 = 1 := by
        have hre : ((Uᴴ * U) z z).re = 1 := by rw [hprod]; simp
        rw [Matrix.mul_apply, Complex.re_sum] at hre
        have hterm : ∀ w : Fin n → Bool, (Uᴴ z w * U w z).re = ‖U w z‖ ^ 2 := by
          intro w
          rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp_rw [hterm] at hre
        exact hre
      have hle : ‖U z z‖ ^ 2 ≤ ∑ w : Fin n → Bool, ‖U w z‖ ^ 2 :=
        single_le_sum (fun w _ => sq_nonneg ‖U w z‖) (mem_univ z)
      rw [hsum] at hle
      nlinarith [norm_nonneg (U z z)]
    calc (starRingEnd ℂ (U z z) * (h z : ℂ)).re
        ≤ ‖starRingEnd ℂ (U z z) * (h z : ℂ)‖ := Complex.re_le_norm _
      _ = ‖U z z‖ * |h z| := by
          rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * |h z| := mul_le_mul_of_nonneg_right hUzz (abs_nonneg _)
      _ = |h z| := one_mul _
  · let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.diagonal (fun z => if 0 ≤ h z then (1 : ℂ) else (-1 : ℂ))
    have hUH : Uᴴ = U := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [U, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        split_ifs <;> simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp [U, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hxy,
          Matrix.diagonal_apply_ne _ hyx]
    have hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hUH]
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [U, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs <;> simp
      · simp [U, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    have hle := Matrix.re_trace_conjTranspose_mul_le_traceNorm (diagonalCostMatrix h) U hU
    have heq : (Uᴴ * diagonalCostMatrix h).trace.re = ∑ z : Fin n → Bool, |h z| := by
      rw [hUH]
      simp only [U, diagonalCostMatrix, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Complex.re_sum]
      refine sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · simp [abs_of_nonneg hz]
      · simp [abs_of_neg (not_le.mp hz)]
    rwa [heq] at hle

/-- Sharp repaired Footnote 3 (`main.tex:539-549`): for a nonnegative cost function `h ≥ 0`,
the moments condition `h²̄ = h̄` is equivalent to `‖H₁‖_F² = ‖H₁‖_*`. -/
theorem frobeniusNormSq_eq_traceNorm_iff_moments_of_nonneg {n : ℕ} {h : (Fin n → Bool) → ℝ}
    (hnonneg : ∀ z, 0 ≤ h z) :
    frobeniusNormSq (diagonalCostMatrix h) = (diagonalCostMatrix h).traceNorm ↔
      costSqMean h = costMean h := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [frobeniusNormSq_diagonalCostMatrix, traceNorm_diagonalCostMatrix]
  have habs : ∑ z : Fin n → Bool, |h z| = ∑ z : Fin n → Bool, h z :=
    sum_congr rfl fun z _ => abs_of_nonneg (hnonneg z)
  rw [habs]
  unfold costSqMean costMean
  constructor
  · intro heq; rw [heq]
  · intro heq
    exact mul_left_cancel₀ (inv_ne_zero h2pos.ne') heq

/-- Counterexample for Footnote 3 (`main.tex:539-549`) when `h` takes negative values:
for `n = 1` and `h(false) = -1, h(true) = 1`, we have `‖H₁‖_F² = 2 = ‖H₁‖_*`, whereas
`h²̄ = 1 ≠ 0 = h̄`. -/
theorem footnote_frobenius_traceNorm_signed_counterexample :
    ∃ (h : (Fin 1 → Bool) → ℝ),
      frobeniusNormSq (diagonalCostMatrix h) = (diagonalCostMatrix h).traceNorm ∧
      costSqMean h ≠ costMean h := by
  let h : (Fin 1 → Bool) → ℝ := fun z => if z 0 then 1 else -1
  refine ⟨h, ?_, ?_⟩
  · rw [frobeniusNormSq_diagonalCostMatrix, traceNorm_diagonalCostMatrix]
    refine sum_congr rfl fun z _ => ?_
    simp only [h]
    cases z 0 <;> norm_num
  · unfold costSqMean costMean
    have hsum_sq : ∑ z : Fin 1 → Bool, (h z) ^ 2 = 2 := by
      have h1 : ∀ z : Fin 1 → Bool, (h z) ^ 2 = 1 := fun z => by
        simp only [h]; cases z 0 <;> norm_num
      simp [h1]
    have hsum : ∑ z : Fin 1 → Bool, h z = 0 := by
      let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Equiv.sum_comp e]
      simp [e, h]
    rw [hsum_sq, hsum]
    norm_num

end TypeIIGeneral

section AdiabaticGrover

/-- Grover optimization cost function `h(z) = 0` for marked items `z ∈ M` and `h(z) = 1`
otherwise (`main.tex:582`). -/
def groverCost {n : ℕ} (M : Finset (Fin n → Bool)) (z : Fin n → Bool) : ℝ :=
  if z ∈ M then 0 else 1

/-- Orthogonal projection `∑_{m ∈ M} |m⟩⟨m|` onto the solution subspace (`main.tex:594, 1142`). -/
noncomputable def groverProj {n : ℕ} (M : Finset (Fin n → Bool)) :
    QubitSpace n →L[ℂ] QubitSpace n :=
  ∑ m ∈ M, rankOneProjector (ket m)

/-- Equivalence of Type-II and Type-I projector formulations of the adiabatic Grover final
Hamiltonian: `∑_z h(z) |z⟩⟨z| = I - ∑_{m ∈ M} |m⟩⟨m|` (`main.tex:594-596, 1142`). -/
theorem groverHamiltonian_eq_typeI {n : ℕ} (M : Finset (Fin n → Bool)) :
    diagonalCostOp (groverCost M) = typeIHamiltonian (groverProj M) := by
  ext v z
  rw [typeIHamiltonian_eq]
  unfold groverProj
  rw [diagonalCostOp_ofLp, sub_apply, one_apply_eq_self,
    PiLp.sub_apply, FunLike.coe_sum, Finset.sum_apply, ofLp_sum]
  simp only [rankOneProjector_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  have hinner : ∀ m : Fin n → Bool, ⟪ket m, v⟫_ℂ = v.ofLp m := by
    intro m
    rw [PiLp.inner_apply]
    simp [ket_apply, RCLike.inner_apply]
  simp_rw [hinner]
  have hterm : ∀ m ∈ M, v.ofLp m * (if z = m then (1 : ℂ) else 0) =
      if m = z then v.ofLp z else 0 := by
    intro m _
    by_cases hmz : m = z
    · subst hmz; simp
    · simp [Ne.symm hmz, hmz]
  rw [sum_congr rfl hterm, sum_ite_eq']
  unfold groverCost
  split_ifs <;> simp

/-- Grover target ground state `|Φ₁⟩ = M^{-1/2} ∑_{m ∈ M} |m⟩`
(Supplemental Material Section S4, `main.tex:1136-1139`). -/
noncomputable def groverFinalState {n : ℕ} (M : Finset (Fin n → Bool)) : QubitSpace n :=
  ((Real.sqrt (M.card : ℝ))⁻¹ : ℂ) • ∑ m ∈ M, ket m

/-- Coordinate values of `groverFinalState M`. -/
private lemma groverFinalState_ofLp {n : ℕ} (M : Finset (Fin n → Bool)) (z : Fin n → Bool) :
    (groverFinalState M).ofLp z =
      if z ∈ M then ((Real.sqrt (M.card : ℝ))⁻¹ : ℂ) else 0 := by
  unfold groverFinalState
  rw [PiLp.smul_apply, ofLp_sum]
  simp only [ket_apply, smul_eq_mul, sum_ite_eq]
  split_ifs <;> simp

/-- `groverFinalState M` is a unit vector whenever `M` is nonempty. -/
theorem norm_groverFinalState {n : ℕ} {M : Finset (Fin n → Bool)} (hM : M.Nonempty) :
    ‖groverFinalState M‖ = 1 := by
  have hpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr hM.card_pos
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ z : Fin n → Bool, ‖(groverFinalState M).ofLp z‖ ^ 2 = 1 := by
    rw [← sum_subset (subset_univ M)]
    · have hterm : ∀ z ∈ M, ‖(groverFinalState M).ofLp z‖ ^ 2 = (M.card : ℝ)⁻¹ := by
        intro z hz
        rw [groverFinalState_ofLp]
        simp only [hz, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    · intro z _ hz
      rw [groverFinalState_ofLp]
      simp [hz]
  rw [hsum, Real.sqrt_one]

/-- `groverFinalState M` is a zero-energy ground state of the Grover final Hamiltonian
(`main.tex:1145-1147`). -/
theorem groverHamiltonian_groundState {n : ℕ} (M : Finset (Fin n → Bool)) :
    diagonalCostOp (groverCost M) (groverFinalState M) = 0 := by
  ext z
  rw [diagonalCostOp_ofLp, groverFinalState_ofLp, PiLp.zero_apply]
  unfold groverCost
  split_ifs <;> simp

/-- Overlap `|⟨Φ₁ | Φ₀⟩|² = M / N` for multi-solution adiabatic Grover search
(`eq: C function Grover asymptotic multiple`, `main.tex:1152-1175`). -/
theorem grover_overlap_sq {n : ℕ} {M : Finset (Fin n → Bool)} (hM : M.Nonempty) :
    fidelity (groverFinalState M) (uniformSuperposition n) =
      (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr hM.card_pos
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hinner : ⟪groverFinalState M, uniformSuperposition n⟫_ℂ =
      (((M.card : ℝ) *
        ((Real.sqrt (M.card : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, ← sum_subset (subset_univ M)]
    · have hterm : ∀ z ∈ M,
          ⟪(groverFinalState M).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
            (((Real.sqrt (M.card : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        intro z hz
        rw [groverFinalState_ofLp]
        simp only [hz, ↓reduceIte, uniformSuperposition_ofLp, RCLike.inner_apply,
          map_inv₀, Complex.conj_ofReal]
        norm_cast
        ring
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      norm_cast
    · intro z _ hz
      rw [groverFinalState_ofLp]
      simp [hz]
  rw [fidelity_eq_norm_sq, hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsqM : (Real.sqrt (M.card : ℝ))⁻¹ ^ 2 = (M.card : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hMpos.le]
  have hsqN : (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h2pos.le]
  calc ((M.card : ℝ) * ((Real.sqrt (M.card : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹)) ^ 2
      = (M.card : ℝ) ^ 2 * ((Real.sqrt (M.card : ℝ))⁻¹ ^ 2 *
          (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ ^ 2) := by ring
    _ = (M.card : ℝ) ^ 2 * ((M.card : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹) := by rw [hsqM, hsqN]
    _ = (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by field_simp [hMpos.ne', h2pos.ne']

/-- Moments `h̄ = h²̄ = 1 - M / N` for adiabatic Grover search (`main.tex:583, 1178-1182`). -/
theorem grover_moments {n : ℕ} (M : Finset (Fin n → Bool)) :
    costMean (groverCost M) = 1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) ∧
      costSqMean (groverCost M) = costMean (groverCost M) := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hsum : ∑ z : Fin n → Bool, groverCost M z = ((2 ^ n : ℕ) : ℝ) - (M.card : ℝ) := by
    unfold groverCost
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    have hcard : #{z : Fin n → Bool | z ∉ M} = 2 ^ n - M.card := by
      have htot : #{z : Fin n → Bool | z ∈ M} + #{z : Fin n → Bool | z ∉ M} =
          #(univ : Finset (Fin n → Bool)) := by
        have h := sum_filter_add_sum_filter_not (univ : Finset (Fin n → Bool)) (fun z => z ∈ M)
          (fun _ => (1 : ℕ))
        simpa using h
      have hMcard : #{z : Fin n → Bool | z ∈ M} = M.card := by
        rw [filter_mem_eq_inter, univ_inter]
      rw [hMcard, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
      omega
    have hle : M.card ≤ 2 ^ n := by
      calc M.card ≤ (univ : Finset (Fin n → Bool)).card := card_le_univ M
        _ = 2 ^ n := by simp
    rw [hcard, Nat.cast_sub hle]
  have hmean : costMean (groverCost M) = 1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    unfold costMean
    rw [hsum]
    field_simp [h2pos.ne']
  have hsq : costSqMean (groverCost M) = costMean (groverCost M) := by
    unfold costSqMean costMean
    congr 1
    refine sum_congr rfl fun z _ => ?_
    unfold groverCost
    split_ifs <;> norm_num
  exact ⟨hmean, hsq⟩

/-- Quantum uncertainty `δV_n = √((M / N)(1 - M / N))` and runtime lower bound
`1 / δV_n ≥ √(N / M)` for adiabatic Grover search (`main.tex:586-593, 1184-1187`). -/
theorem grover_quantumUncertainty_and_bound {n : ℕ} {M : Finset (Fin n → Bool)}
    (hpos : 0 < M.card) (hlt : M.card < 2 ^ n) :
    quantumUncertainty (diagonalCostOp (groverCost M)) (uniformSuperposition n) =
        Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
          (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))) ∧
      Real.sqrt (((2 ^ n : ℕ) : ℝ) / (M.card : ℝ)) ≤
        (quantumUncertainty (diagonalCostOp (groverCost M)) (uniformSuperposition n))⁻¹ := by
  have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr hpos
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hltR : (M.card : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hlt
  have hfrac_pos : 0 < (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := div_pos hMpos h2pos
  have hsub_pos : 0 < 1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    rw [sub_pos, div_lt_one h2pos]; exact hltR
  obtain ⟨hmean, hsq⟩ := grover_moments M
  have hδV : quantumUncertainty (diagonalCostOp (groverCost M)) (uniformSuperposition n) =
      Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
        (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by
    rw [(typeII_moments_consequences hsq).2, hmean]
    congr 1
    ring
  refine ⟨hδV, ?_⟩
  rw [hδV]
  have hle : ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤
      (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by nlinarith
  have hsqrt_le : Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
        (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))) ≤
      Real.sqrt ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) := Real.sqrt_le_sqrt hle
  have hsqrt_pos : 0 < Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
      (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))) := Real.sqrt_pos.mpr (mul_pos hfrac_pos hsub_pos)
  calc Real.sqrt (((2 ^ n : ℕ) : ℝ) / (M.card : ℝ))
      = (Real.sqrt ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
    _ ≤ (Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
          (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))))⁻¹ :=
        inv_anti₀ hsqrt_pos hsqrt_le

/-- Two-sided `Θ(√(N / M))` bound whenever `0 < M ≤ N / 2` (`main.tex:588`). -/
theorem grover_inv_quantumUncertainty_le {n : ℕ} {M : Finset (Fin n → Bool)}
    (hpos : 0 < M.card) (hhalf : 2 * M.card ≤ 2 ^ n) :
    (quantumUncertainty (diagonalCostOp (groverCost M)) (uniformSuperposition n))⁻¹ ≤
      Real.sqrt 2 * Real.sqrt (((2 ^ n : ℕ) : ℝ) / (M.card : ℝ)) := by
  have hlt : M.card < 2 ^ n := by omega
  have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr hpos
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hhalfR : (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * (M.card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hhalf
    linarith
  rw [(grover_quantumUncertainty_and_bound hpos hlt).1]
  have hge : ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 / 2) ≤
      ((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
    gcongr; linarith
  have hpos1 : 0 < Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 / 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  calc (Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
          (1 - (M.card : ℝ) / ((2 ^ n : ℕ) : ℝ))))⁻¹
      ≤ (Real.sqrt (((M.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 / 2)))⁻¹ :=
        inv_anti₀ hpos1 (Real.sqrt_le_sqrt hge)
    _ = Real.sqrt 2 * Real.sqrt (((2 ^ n : ℕ) : ℝ) / (M.card : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), mul_inv, ← Real.sqrt_inv, ← Real.sqrt_inv,
          inv_div, one_div, inv_inv, mul_comm]

end AdiabaticGrover

section IsingChain

/-- Single-qubit Pauli `Z` operator induced by `Cslib.Quantum.pauliZ` (`main.tex:968-969`). -/
noncomputable def pauliZOp : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (pauliZ.mulVec v.ofLp)
      map_add' := fun x y => by ext b; cases b <;> simp [pauliZ_mulVec, add_comm]
      map_smul' := fun c x => by
        ext b; simp [pauliZ_mulVec, RingHom.id_apply] }

/-- `Z |+⟩ = |-⟩` (`main.tex:969`). -/
theorem pauliZOp_plusState : pauliZOp plusState = minusState := by
  ext b
  change (pauliZ.mulVec plusState.ofLp) b = minusState.ofLp b
  rw [pauliZ_mulVec, plusState_ofLp, minusState_ofLp]
  cases b <;> simp [signVal_false, signVal_true]

/-- `Z |-⟩ = |+⟩` (`main.tex:969`). -/
theorem pauliZOp_minusState : pauliZOp minusState = plusState := by
  ext b
  change (pauliZ.mulVec minusState.ofLp) b = plusState.ofLp b
  rw [pauliZ_mulVec, plusState_ofLp, minusState_ofLp]
  cases b <;> simp [signVal_false, signVal_true]

/-- Cyclic next site `(i + 1) mod n` on a periodic `n`-qubit ring. -/
def nextSite {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩

/-- Nearest-neighbor Ising bond operator `Z_i Z_{i+1}` realized via `Cslib.Quantum.pauliZPow`
(`main.tex:966`). -/
noncomputable def isingBond (n : ℕ) (i : Fin n) : QubitSpace n →L[ℂ] QubitSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2
        ((pauliZPow (Pi.single i true + Pi.single (nextSite i) true)).mulVec v.ofLp)
      map_add' := fun x y => by ext z; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext z; simp [Matrix.mulVec_smul] }

/-- Diagonal action of `isingBond n i`: multiplies `|z⟩` by `(-1)^{z_i} (-1)^{z_{i+1}}`. -/
theorem isingBond_ofLp {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (v : QubitSpace n)
    (z : Fin n → Bool) :
    (isingBond n i v).ofLp z =
      ((signVal (z i) * signVal (z (nextSite i)) : ℝ) : ℂ) * v.ofLp z := by
  change ((pauliZPow (Pi.single i true + Pi.single (nextSite i) true)).mulVec v.ofLp) z = _
  rw [Matrix.mulVec, dotProduct]
  have hne : nextSite i ≠ i := by
    intro heq
    have hval : (i.val + 1) % n = i.val := congrArg Fin.val heq
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hi : i.val + 1 = n := by omega
      rw [hi, Nat.mod_self] at hval
      omega
  have hterm : ∀ w : Fin n → Bool,
      pauliZPow (Pi.single i true + Pi.single (nextSite i) true) z w * v.ofLp w =
        if w = z then
          (signVal ((Pi.single i true + Pi.single (nextSite i) true) ⬝ᵥ z) : ℂ) * v.ofLp z
        else 0 := by
    intro w
    rw [pauliZPow_apply]
    by_cases hwz : w = z
    · subst hwz; simp
    · simp [Ne.symm hwz, hwz]
  simp_rw [hterm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  congr 1
  have hdot : (Pi.single i true + Pi.single (nextSite i) true) ⬝ᵥ z =
      xor (z i) (z (nextSite i)) := by
    rw [add_dotProduct]
    have h1 : (Pi.single i (true : Bool)) ⬝ᵥ z = z i := by
      rw [dotProduct, sum_eq_single i]
      · simp; cases z i <;> rfl
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (mem_univ i) hi
    have h2 : (Pi.single (nextSite i) (true : Bool)) ⬝ᵥ z = z (nextSite i) := by
      rw [dotProduct, sum_eq_single (nextSite i)]
      · simp; cases z (nextSite i) <;> rfl
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (mem_univ _) hi
    rw [h1, h2]
    rfl
  rw [hdot, signVal_xor]

/-- Periodic 1D Ising Hamiltonian `H₁ = -∑_{i=0}^{n-1} Z_i Z_{i+1}`
(Supplemental Material Section S2, `main.tex:964-968`). -/
noncomputable def isingHamiltonian (n : ℕ) : QubitSpace n →L[ℂ] QubitSpace n :=
  -∑ i : Fin n, isingBond n i

/-- `isingHamiltonian n` is self-adjoint (diagonal with real entries). -/
theorem isSelfAdjoint_isingHamiltonian {n : ℕ} (hn : 2 ≤ n) :
    IsSelfAdjoint (isingHamiltonian n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  unfold isingHamiltonian
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.inner_apply, PiLp.neg_apply, ofLp_sum, isingBond_ofLp hn, RCLike.inner_apply,
    map_neg, map_sum, map_mul, Complex.conj_ofReal]
  refine sum_congr rfl fun z _ => ?_
  rw [neg_mul, mul_neg, sum_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Helper: average of `(-1)^{z_a} (-1)^{z_b}` over `{0,1}^n` vanishes whenever `a ≠ b`. -/
private lemma sum_signVal_mul_eq_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∑ z : Fin n → Bool, signVal (z a) * signVal (z b) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z => Function.update z a (!z a)
      invFun := fun z => Function.update z a (!z a)
      left_inv := fun z => by
        ext j; by_cases h : j = a <;> simp [Function.update, h]
      right_inv := fun z => by
        ext j; by_cases h : j = a <;> simp [Function.update, h] }
  have hneg : ∑ z : Fin n → Bool, signVal (z a) * signVal (z b) =
      -(∑ z : Fin n → Bool, signVal (z a) * signVal (z b)) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hab.symm,
      signVal_not, neg_mul]
  linarith

/-- Helper: for `n ≥ 3` and two distinct ring bonds `i ≠ j`, the 4-spin average
`∑_z (-1)^{z_i} (-1)^{z_{i+1}} (-1)^{z_j} (-1)^{z_{j+1}}` vanishes. -/
private lemma sum_four_signVal_bonds_eq_zero {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∑ z : Fin n → Bool,
      (signVal (z i) * signVal (z (nextSite i))) *
        (signVal (z j) * signVal (z (nextSite j))) = 0 := by
  -- Find a site `k` appearing in `{i, nextSite i}` or `{j, nextSite j}` an odd number of times.
  have hnext_inj : Function.Injective (nextSite (n := n)) := by
    intro a b hab
    have hval : (a.val + 1) % n = (b.val + 1) % n := congrArg Fin.val hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha' : a.val + 1 < n <;> by_cases hb' : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval; omega
    · have hb1 : b.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha', hb1, Nat.mod_self] at hval; omega
    · have ha1 : a.val + 1 = n := by omega
      rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hval; omega
    · omega
  have hnext_ne : ∀ a : Fin n, nextSite a ≠ a := by
    intro a heq
    have hval : (a.val + 1) % n = a.val := congrArg Fin.val heq
    have ha := a.isLt
    by_cases hlt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : a.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hval; omega
  -- Since `n ≥ 3` and `i ≠ j`, we cannot have `nextSite i = j ∧ nextSite j = i`.
  have hnot_swap : ¬ (nextSite i = j ∧ nextSite j = i) := by
    rintro ⟨h1, h2⟩
    have hv1 : (i.val + 1) % n = j.val := congrArg Fin.val h1
    have hv2 : (j.val + 1) % n = i.val := congrArg Fin.val h2
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi1] at hv1; rw [Nat.mod_eq_of_lt hj1] at hv2; omega
    · have hj' : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi1] at hv1; rw [hj', Nat.mod_self] at hv2; omega
    · have hi' : i.val + 1 = n := by omega
      rw [hi', Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hj1] at hv2; omega
    · have hi' : i.val + 1 = n := by omega
      have hj' : j.val + 1 = n := by omega
      rw [hi', Nat.mod_self] at hv1; rw [hj', Nat.mod_self] at hv2; omega
  -- Therefore either `i ∉ {j, nextSite j}` or `nextSite i ∉ {j, nextSite j}`.
  have hex : ∃ k : Fin n,
      (k = i ∧ k ≠ nextSite i ∧ k ≠ j ∧ k ≠ nextSite j) ∨
      (k = nextSite i ∧ k ≠ i ∧ k ≠ j ∧ k ≠ nextSite j) := by
    by_cases h1 : i = nextSite j
    · refine ⟨nextSite i, Or.inr ⟨rfl, hnext_ne i, ?_, ?_⟩⟩
      · intro h2; exact hnot_swap ⟨h2, h1.symm⟩
      · intro h2; exact hij (hnext_inj h2)
    · exact ⟨i, Or.inl ⟨rfl, (hnext_ne i).symm, hij, h1⟩⟩
  obtain ⟨k, hk⟩ := hex
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z => Function.update z k (!z k)
      invFun := fun z => Function.update z k (!z k)
      left_inv := fun z => by ext a; by_cases h : a = k <;> simp [Function.update, h]
      right_inv := fun z => by ext a; by_cases h : a = k <;> simp [Function.update, h] }
  have hneg : ∑ z : Fin n → Bool,
        (signVal (z i) * signVal (z (nextSite i))) *
          (signVal (z j) * signVal (z (nextSite j))) =
      -(∑ z : Fin n → Bool,
        (signVal (z i) * signVal (z (nextSite i))) *
          (signVal (z j) * signVal (z (nextSite j)))) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases hk with ⟨rfl, hni, hkj, hknj⟩ | ⟨rfl, hni, hkj, hknj⟩
    · simp only [flip, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne hni.symm, Function.update_of_ne hkj.symm,
        Function.update_of_ne hknj.symm, signVal_not]
      ring
    · simp only [flip, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne hni.symm, Function.update_of_ne hkj.symm,
        Function.update_of_ne hknj.symm, signVal_not]
      ring
  linarith

/-- First moment `⟨Φ₀ | H₁ | Φ₀⟩ = 0` for the periodic 1D Ising chain (`main.tex:988-999`). -/
theorem ising_expectVal {n : ℕ} (hn : 2 ≤ n) :
    expectVal (isingHamiltonian n) (uniformSuperposition n) = 0 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [expectVal_eq_re_inner]
  unfold isingHamiltonian
  rw [PiLp.inner_apply, Complex.re_sum]
  have hterm : ∀ z : Fin n → Bool,
      (⟪(uniformSuperposition n).ofLp z,
        ((-∑ i : Fin n, isingBond n i) (uniformSuperposition n)).ofLp z⟫_ℂ).re =
        -((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, signVal (z i) * signVal (z (nextSite i)) := by
    intro z
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
      PiLp.neg_apply, ofLp_sum, isingBond_ofLp hn, uniformSuperposition_ofLp,
      RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]
    rw [neg_mul, Complex.neg_re, sum_mul, Complex.re_sum, neg_mul ((2 ^ n : ℕ) : ℝ)⁻¹, mul_sum]
    have hsq : (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ =
        ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h2pos.le]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    norm_cast
    calc signVal (z i) * signVal (z (nextSite i)) * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
            (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹
        = (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
            (signVal (z i) * signVal (z (nextSite i))) := by ring
      _ = ((2 ^ n : ℕ) : ℝ)⁻¹ * (signVal (z i) * signVal (z (nextSite i))) := by rw [hsq]
  simp_rw [hterm]
  rw [← mul_sum, sum_comm]
  have hzero : ∀ i : Fin n, ∑ z : Fin n → Bool, signVal (z i) * signVal (z (nextSite i)) = 0 := by
    intro i
    apply sum_signVal_mul_eq_zero
    intro heq
    have hval : i.val = (i.val + 1) % n := congrArg Fin.val heq
    have hi := i.isLt
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hval; omega
  simp [hzero]

/-- Second moment `⟨Φ₀ | H₁² | Φ₀⟩ = n` for the periodic 1D Ising chain with `n ≥ 3`
(`main.tex:1001-1019`). -/
theorem ising_expectVal_sq {n : ℕ} (hn : 3 ≤ n) :
    expectVal (isingHamiltonian n * isingHamiltonian n) (uniformSuperposition n) = (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [expectVal_mul_self (isSelfAdjoint_isingHamiltonian hn2), EuclideanSpace.norm_sq_eq]
  have hterm : ∀ z : Fin n → Bool,
      ‖(isingHamiltonian n (uniformSuperposition n)).ofLp z‖ ^ 2 =
        ((2 ^ n : ℕ) : ℝ)⁻¹ *
          (∑ i : Fin n, signVal (z i) * signVal (z (nextSite i))) ^ 2 := by
    intro z
    unfold isingHamiltonian
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
      PiLp.neg_apply, ofLp_sum, isingBond_ofLp hn2, uniformSuperposition_ofLp, norm_neg]
    rw [← sum_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt h2pos.le, mul_comm]
    congr 1
    have hcast : ∑ i : Fin n, ((signVal (z i) * signVal (z (nextSite i)) : ℝ) : ℂ) =
        ((∑ i : Fin n, signVal (z i) * signVal (z (nextSite i)) : ℝ) : ℂ) := by
      norm_cast
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← mul_sum]
  have hsum_sq : ∑ z : Fin n → Bool,
        (∑ i : Fin n, signVal (z i) * signVal (z (nextSite i))) ^ 2 =
      ((2 ^ n : ℕ) : ℝ) * (n : ℝ) := by
    have hexpand : ∀ z : Fin n → Bool,
        (∑ i : Fin n, signVal (z i) * signVal (z (nextSite i))) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            (signVal (z i) * signVal (z (nextSite i))) *
              (signVal (z j) * signVal (z (nextSite j))) := by
      intro z
      rw [sq, sum_mul_sum]
    simp_rw [hexpand]
    rw [sum_comm]
    have houter : ∀ i : Fin n,
        ∑ z : Fin n → Bool, ∑ j : Fin n,
          (signVal (z i) * signVal (z (nextSite i))) *
            (signVal (z j) * signVal (z (nextSite j))) = ((2 ^ n : ℕ) : ℝ) := by
      intro i
      rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
      have hdiag : ∑ z : Fin n → Bool,
            (signVal (z i) * signVal (z (nextSite i))) *
              (signVal (z i) * signVal (z (nextSite i))) = ((2 ^ n : ℕ) : ℝ) := by
        have h1 : ∀ z : Fin n → Bool,
            (signVal (z i) * signVal (z (nextSite i))) *
              (signVal (z i) * signVal (z (nextSite i))) = 1 := by
          intro z
          calc (signVal (z i) * signVal (z (nextSite i))) *
                (signVal (z i) * signVal (z (nextSite i)))
              = (signVal (z i) * signVal (z i)) *
                  (signVal (z (nextSite i)) * signVal (z (nextSite i))) := by ring
            _ = 1 * 1 := by rw [signVal_mul_self, signVal_mul_self]
            _ = 1 := one_mul 1
        simp [h1]
      have hoff : ∑ j ∈ univ.erase i, ∑ z : Fin n → Bool,
            (signVal (z i) * signVal (z (nextSite i))) *
              (signVal (z j) * signVal (z (nextSite j))) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        exact sum_four_signVal_bonds_eq_zero hn (mem_erase.mp hj).1.symm
      rw [hdiag, hoff, add_zero]
    simp_rw [houter]
    simp [mul_comm]
  rw [hsum_sq, inv_mul_cancel_left₀ h2pos.ne']

/-- Quantum uncertainty `δV_n = √n` for the periodic 1D Ising chain with `n ≥ 3`
(Supplemental Material Section S2, `main.tex:1022-1025`). -/
theorem ising_quantumUncertainty {n : ℕ} (hn : 3 ≤ n) :
    quantumUncertainty (isingHamiltonian n) (uniformSuperposition n) = Real.sqrt (n : ℝ) := by
  rw [quantumUncertainty_eq_sqrt_sub, ising_expectVal_sq hn, ising_expectVal (by omega)]
  simp

/-- Counterexample showing `3 ≤ n` is necessary in `ising_expectVal_sq` and
`ising_quantumUncertainty` (Supplemental Material Section S2, `main.tex:1001-1025`): on a periodic
`n = 2` ring, the two bonds `Z_0 Z_1` and `Z_1 Z_0` coincide, so `H₁ = -2 Z_0 Z_1`, giving
`⟨Φ₀ | H₁ | Φ₀⟩ = 0`, `⟨Φ₀ | H₁² | Φ₀⟩ = 4 ≠ 2`, and `δV_2 = 2 ≠ √2`. -/
theorem ising_two_site_counterexample :
    expectVal (isingHamiltonian 2) (uniformSuperposition 2) = 0 ∧
      expectVal (isingHamiltonian 2 * isingHamiltonian 2) (uniformSuperposition 2) = 4 ∧
      (4 : ℝ) ≠ 2 ∧
      quantumUncertainty (isingHamiltonian 2) (uniformSuperposition 2) = 2 ∧
      (2 : ℝ) ≠ Real.sqrt 2 := by
  have hexp1 : expectVal (isingHamiltonian 2) (uniformSuperposition 2) = 0 :=
    ising_expectVal (by norm_num)
  have hexp2 :
      expectVal (isingHamiltonian 2 * isingHamiltonian 2) (uniformSuperposition 2) = 4 := by
    have hn2 : 2 ≤ (2 : ℕ) := le_rfl
    have h2pos : (0 : ℝ) < ((2 ^ 2 : ℕ) : ℝ) := by positivity
    rw [expectVal_mul_self (isSelfAdjoint_isingHamiltonian hn2), EuclideanSpace.norm_sq_eq]
    have hterm : ∀ z : Fin 2 → Bool,
        ‖(isingHamiltonian 2 (uniformSuperposition 2)).ofLp z‖ ^ 2 = 1 := by
      intro z
      unfold isingHamiltonian
      simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
        PiLp.neg_apply, ofLp_sum, isingBond_ofLp hn2, uniformSuperposition_ofLp, norm_neg]
      rw [← sum_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt h2pos.le]
      have hsum : ∑ i : Fin 2, ((signVal (z i) * signVal (z (nextSite i)) : ℝ) : ℂ) =
          ((2 * (signVal (z 0) * signVal (z 1)) : ℝ) : ℂ) := by
        have hnext0 : nextSite (0 : Fin 2) = 1 := rfl
        have hnext1 : nextSite (1 : Fin 2) = 0 := rfl
        rw [Fin.sum_univ_two, hnext0, hnext1]
        push_cast
        ring
      rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq : (2 * (signVal (z 0) * signVal (z 1))) ^ 2 = 4 := by
        calc (2 * (signVal (z 0) * signVal (z 1))) ^ 2
            = 4 * ((signVal (z 0) * signVal (z 0)) * (signVal (z 1) * signVal (z 1))) := by
                ring
          _ = 4 * (1 * 1) := by rw [signVal_mul_self, signVal_mul_self]
          _ = 4 := by norm_num
      rw [hsq]
      norm_num
    simp_rw [hterm]
    simp
  have hunc : quantumUncertainty (isingHamiltonian 2) (uniformSuperposition 2) = 2 := by
    rw [quantumUncertainty_eq_sqrt_sub, hexp2, hexp1]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hexp1, hexp2, by norm_num, hunc, ?_⟩
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The inverse quantum uncertainty `1 / δV_n = 1 / √n → 0` as `n → ∞`, showing that the Ising
final Hamiltonian does not satisfy the asymptotic lower-bound condition
`eq: final Hamiltonian of projector like condition` (`main.tex:343-345`). -/
theorem ising_tendsto_inv_quantumUncertainty_zero :
    Tendsto
      (fun n => (quantumUncertainty (isingHamiltonian n) (uniformSuperposition n))⁻¹)
      atTop (nhds 0) := by
  have hev : (fun n => (quantumUncertainty (isingHamiltonian n) (uniformSuperposition n))⁻¹)
      =ᶠ[atTop] (fun n => (Real.sqrt (n : ℝ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [ising_quantumUncertainty hn]
  rw [tendsto_congr' hev]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end IsingChain

end Papers.arxiv_2207_01604
