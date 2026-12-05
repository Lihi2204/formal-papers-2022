module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# General Twisted Quantum Walk Model

Formalization of Section 2 (`sec:themodel`) and Annex preliminaries of Nicolas Jolly and
Giuseppe Di Molfetta, *Twisted quantum walks, generalised Dirac equation and Fermion doubling*
(`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.sigmaX`, `sigmaY`, `sigmaZ`: Pauli matrices via `TauCeti.pauli`.
- `Papers.arxiv_2212_13859.rotX`, `rotY`, `rotZ`: `SU(2)` single-axis rotation operators
  `R_a(θ) = exp(-i θ σ_a / 2)`.
- `Papers.arxiv_2212_13859.coinOp`: general `U(2)` coin operator
  `C(δ, θ, φ, ζ) = e^{iδ} R_z(ζ) R_y(θ) R_z(φ)`.
- `Papers.arxiv_2212_13859.massOp`, `shiftOp`: mass operator `exp(i μ σ_z)` and Fourier-space
  shift operator `S_x(k) = exp(i k σ_z) = R_z(-2k)`.
- `Papers.arxiv_2212_13859.latticeShift`, `latticeWalkG`, `fourierTransform`: position-space
  twisted quantum walk on `ℤ → Fin 2 → ℂ` and discrete Fourier transform intertwining with the
  momentum-space symbol.
- `Papers.arxiv_2212_13859.walkAlpha`, `walkBeta`, `twistedWalkG`, `twistedWalkU`: general
  twisted quantum walk evolution operators in momentum space.
- `Papers.arxiv_2212_13859.effectiveSpectrum`: effective quasi-energy eigenvalue
  `arccos(d_0) / (2 Δt)`.

## Main results

- `rotX_eq_exp`, `rotY_eq_exp`, `rotZ_eq_exp`: exponential representation of `R_x, R_y, R_z`.
- `coinOp_entries`, `coinOp_mem_unitaryGroup`, `det_coinOp`: explicit entries, unitarity, and
  determinant of the general `U(2)` coin.
- `fourierTransform_latticeWalkG`: exact Fourier intertwiner between position-space and
  momentum-space twisted quantum walk operators on finitely supported states.
- `su2_charpoly_roots`: characteristic polynomial roots `d_0 ± i √(1 - d_0²)` on the unit circle
  for any `U ∈ SU(2)`.
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Matrix

private theorem cexp_I_mul_ofReal (r : ℝ) :
    Complex.exp (I * (r : ℂ)) = (Real.cos r : ℂ) + I * (Real.sin r : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm _ I]

private theorem cexp_neg_I_mul_ofReal (r : ℝ) :
    Complex.exp (-I * (r : ℂ)) = (Real.cos r : ℂ) - I * (Real.sin r : ℂ) := by
  have h : -I * (r : ℂ) = I * ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [h, cexp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The Pauli `σ_x` matrix, instantiated via `TauCeti.pauli`. -/
noncomputable def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli `σ_y` matrix, instantiated via `TauCeti.pauli`. -/
noncomputable def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli `σ_z` matrix, instantiated via `TauCeti.pauli`. -/
noncomputable def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Explicit matrix entries of `sigmaX`. -/
theorem sigmaX_entries : sigmaX = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX, TauCeti.pauli_apply]

/-- Explicit matrix entries of `sigmaY`. -/
theorem sigmaY_entries : sigmaY = Matrix.of ![![(0 : ℂ), -I], ![I, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, TauCeti.pauli_apply]

/-- Explicit matrix entries of `sigmaZ`. -/
theorem sigmaZ_entries : sigmaZ = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ, TauCeti.pauli_apply]

/-- `sigmaX` is Hermitian. -/
theorem isHermitian_sigmaX : sigmaX.IsHermitian := TauCeti.isHermitian_pauli _

/-- `sigmaY` is Hermitian. -/
theorem isHermitian_sigmaY : sigmaY.IsHermitian := TauCeti.isHermitian_pauli _

/-- `sigmaZ` is Hermitian. -/
theorem isHermitian_sigmaZ : sigmaZ.IsHermitian := TauCeti.isHermitian_pauli _

/-- `sigmaX` is traceless. -/
@[simp] theorem trace_sigmaX : sigmaX.trace = 0 := TauCeti.trace_pauli _

/-- `sigmaY` is traceless. -/
@[simp] theorem trace_sigmaY : sigmaY.trace = 0 := TauCeti.trace_pauli _

/-- `sigmaZ` is traceless. -/
@[simp] theorem trace_sigmaZ : sigmaZ.trace = 0 := TauCeti.trace_pauli _

/-- `sigmaX² = 1`. -/
@[simp] theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  rw [sigmaX, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `sigmaY² = 1`. -/
@[simp] theorem sigmaY_mul_self : sigmaY * sigmaY = 1 := by
  rw [sigmaY, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `sigmaZ² = 1`. -/
@[simp] theorem sigmaZ_mul_self : sigmaZ * sigmaZ = 1 := by
  rw [sigmaZ, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `det(sigmaX) = -1`. -/
@[simp] theorem det_sigmaX : sigmaX.det = -1 := by
  rw [sigmaX, TauCeti.det_pauli]
  simp [dotProduct, Fin.sum_univ_three]

/-- `det(sigmaY) = -1`. -/
@[simp] theorem det_sigmaY : sigmaY.det = -1 := by
  rw [sigmaY, TauCeti.det_pauli]
  simp [dotProduct, Fin.sum_univ_three]

/-- `det(sigmaZ) = -1`. -/
@[simp] theorem det_sigmaZ : sigmaZ.det = -1 := by
  rw [sigmaZ, TauCeti.det_pauli]
  simp [dotProduct, Fin.sum_univ_three]

/-- `σ_x σ_y = i σ_z`. -/
theorem sigmaX_mul_sigmaY : sigmaX * sigmaY = I • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_y σ_x = -i σ_z`. -/
theorem sigmaY_mul_sigmaX : sigmaY * sigmaX = (-I) • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_y σ_z = i σ_x`. -/
theorem sigmaY_mul_sigmaZ : sigmaY * sigmaZ = I • sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_z σ_y = -i σ_x`. -/
theorem sigmaZ_mul_sigmaY : sigmaZ * sigmaY = (-I) • sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_z σ_x = i σ_y`. -/
theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = I • sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_x σ_z = -i σ_y`. -/
theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = (-I) • sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation `σ_x σ_y + σ_y σ_x = 0`. -/
theorem sigmaX_anticomm_sigmaY : sigmaX * sigmaY + sigmaY * sigmaX = 0 := by
  rw [sigmaX_mul_sigmaY, sigmaY_mul_sigmaX, ← add_smul]
  simp

/-- Anticommutation `σ_y σ_z + σ_z σ_y = 0`. -/
theorem sigmaY_anticomm_sigmaZ : sigmaY * sigmaZ + sigmaZ * sigmaY = 0 := by
  rw [sigmaY_mul_sigmaZ, sigmaZ_mul_sigmaY, ← add_smul]
  simp

/-- Anticommutation `σ_z σ_x + σ_x σ_z = 0`. -/
theorem sigmaZ_anticomm_sigmaX : sigmaZ * sigmaX + sigmaX * sigmaZ = 0 := by
  rw [sigmaZ_mul_sigmaX, sigmaX_mul_sigmaZ, ← add_smul]
  simp

/-- Expansion of `TauCeti.pauli x` as a linear combination of `sigmaX`, `sigmaY`, `sigmaZ`. -/
theorem pauli_eq_linear_comb (x : Fin 3 → ℝ) :
    TauCeti.pauli x = (x 0 : ℂ) • sigmaX + (x 1 : ℂ) • sigmaY + (x 2 : ℂ) • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, sigmaX_entries, sigmaY_entries, sigmaZ_entries, mul_comm,
      sub_eq_add_neg]

/-! ### `SU(2)` single-axis rotations -/

/-- `SU(2)` rotation around the `x`-axis: `R_x(θ) = cos(θ/2) I - i sin(θ/2) σ_x`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (I * (Real.sin (θ / 2) : ℂ)) • sigmaX

/-- `SU(2)` rotation around the `y`-axis: `R_y(θ) = cos(θ/2) I - i sin(θ/2) σ_y`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (I * (Real.sin (θ / 2) : ℂ)) • sigmaY

/-- Expansion of `rotY θ`. -/
theorem rotY_eq (θ : ℝ) :
    rotY θ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (I * (Real.sin (θ / 2) : ℂ)) • sigmaY := by rfl

/-- `SU(2)` rotation around the `z`-axis: `R_z(θ) = cos(θ/2) I - i sin(θ/2) σ_z`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (I * (Real.sin (θ / 2) : ℂ)) • sigmaZ

/-- Expansion of `rotZ θ`. -/
theorem rotZ_eq (θ : ℝ) :
    rotZ θ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (I * (Real.sin (θ / 2) : ℂ)) • sigmaZ := by rfl

/-- Explicit entries of `rotX θ`. -/
theorem rotX_entries (θ : ℝ) :
    rotX θ = Matrix.of
      ![![(Real.cos (θ / 2) : ℂ), -I * (Real.sin (θ / 2) : ℂ)],
        ![-I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, sigmaX_entries]

/-- Explicit entries of `rotY θ`. -/
theorem rotY_entries (θ : ℝ) :
    rotY θ = Matrix.of
      ![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
        ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [rotY, sigmaY_entries]
  · simp only [Fin.zero_eta, Fin.mk_one, rotY, sigmaY_entries, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, smul_eq_mul, mul_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub]
    calc -(I * (Real.sin (θ / 2) : ℂ) * -I) = (I ^ 2) * (Real.sin (θ / 2) : ℂ) := by ring
      _ = -(Real.sin (θ / 2) : ℂ) := by rw [I_sq]; ring
  · simp only [Fin.mk_one, Fin.zero_eta, rotY, sigmaY_entries, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_zero,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
    calc -(I * (Real.sin (θ / 2) : ℂ) * I) = -(I ^ 2) * (Real.sin (θ / 2) : ℂ) := by ring
      _ = (Real.sin (θ / 2) : ℂ) := by rw [I_sq]; ring
  · simp [rotY, sigmaY_entries]

/-- Explicit entries of `rotZ θ` in exponential form. -/
theorem rotZ_entries (θ : ℝ) :
    rotZ θ = Matrix.of
      ![![Complex.exp (-I * ((θ / 2 : ℝ) : ℂ)), 0],
        ![0, Complex.exp (I * ((θ / 2 : ℝ) : ℂ))]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, rotZ, sigmaZ_entries, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply, Matrix.cons_val_zero]
    exact (cexp_neg_I_mul_ofReal (θ / 2)).symm
  · simp [rotZ, sigmaZ_entries]
  · simp [rotZ, sigmaZ_entries]
  · simp only [Fin.mk_one, rotZ, sigmaZ_entries, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_neg, sub_neg_eq_add]
    exact (cexp_I_mul_ofReal (θ / 2)).symm

/-- General Euler formula `exp(i a P) = cos(a) I + i sin(a) P` for any involution `P² = 1`. -/
theorem exp_I_smul_involution {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = 1) (a : ℝ) :
    NormedSpace.exp ((I * (a : ℂ)) • P) =
      (Real.cos a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (I * (Real.sin a : ℂ)) • P := by
  let Ep : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (1 + P)
  let Em : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (1 - P)
  have hEpP : Ep * P = Ep := by
    simp only [Ep, Matrix.smul_mul, add_mul, one_mul, hP, add_comm]
  have hEmP : Em * P = -Em := by
    simp only [Em, Matrix.smul_mul, sub_mul, one_mul, hP, ← smul_neg, neg_sub]
  have hpow : ∀ n : ℕ, P ^ n = Ep + ((-1 : ℂ) ^ n) • Em := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_smul, Ep, Em, ← smul_add]
      ext i j; simp; ring
    | succ n ih =>
      rw [pow_succ, ih, add_mul, hEpP, Matrix.smul_mul, hEmP, smul_neg, ← neg_smul,
        pow_succ]
      congr 2; ring
  have hexp := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) ((I * (a : ℂ)) • P)
  rw [hexp]
  have hsum1 : HasSum (fun n : ℕ ↦ ((I * (a : ℂ)) ^ n / (n.factorial : ℂ)) • Ep)
      (Complex.exp (I * (a : ℂ)) • Ep) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (I * (a : ℂ))).smul_const Ep
  have hsum2 : HasSum (fun n : ℕ ↦ ((-I * (a : ℂ)) ^ n / (n.factorial : ℂ)) • Em)
      (Complex.exp (-I * (a : ℂ)) • Em) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-I * (a : ℂ))).smul_const Em
  have hterm : ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ • ((I * (a : ℂ)) • P) ^ n =
        ((I * (a : ℂ)) ^ n / (n.factorial : ℂ)) • Ep +
        ((-I * (a : ℂ)) ^ n / (n.factorial : ℂ)) • Em := by
    intro n
    rw [smul_pow, hpow n, smul_add, smul_add]
    have hneg : (-I * (a : ℂ)) ^ n = (-1 : ℂ) ^ n * (I * (a : ℂ)) ^ n := by
      rw [← mul_pow]; congr 1; ring
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hneg]
    ring
  rw [show (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((I * (a : ℂ)) • P) ^ n) =
      fun n : ℕ ↦ ((I * (a : ℂ)) ^ n / (n.factorial : ℂ)) • Ep +
        ((-I * (a : ℂ)) ^ n / (n.factorial : ℂ)) • Em from funext hterm]
  rw [(hsum1.add hsum2).tsum_eq, cexp_I_mul_ofReal, cexp_neg_I_mul_ofReal]
  simp only [Ep, Em]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- `R_x(θ) = exp(-i θ σ_x / 2)`. -/
theorem rotX_eq_exp (θ : ℝ) :
    rotX θ = NormedSpace.exp ((-I * ((θ / 2 : ℝ) : ℂ)) • sigmaX) := by
  have h := exp_I_smul_involution sigmaX_mul_self (-(θ / 2))
  have harg : (I * ((-(θ / 2) : ℝ) : ℂ)) = -I * ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Real.cos_neg, Real.sin_neg] at h
  rw [h, rotX]
  push_cast
  simp [sub_eq_add_neg, mul_neg]

/-- `R_y(θ) = exp(-i θ σ_y / 2)`. -/
theorem rotY_eq_exp (θ : ℝ) :
    rotY θ = NormedSpace.exp ((-I * ((θ / 2 : ℝ) : ℂ)) • sigmaY) := by
  have h := exp_I_smul_involution sigmaY_mul_self (-(θ / 2))
  have harg : (I * ((-(θ / 2) : ℝ) : ℂ)) = -I * ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Real.cos_neg, Real.sin_neg] at h
  rw [h, rotY]
  push_cast
  simp [sub_eq_add_neg, mul_neg]

/-- `R_z(θ) = exp(-i θ σ_z / 2)`. -/
theorem rotZ_eq_exp (θ : ℝ) :
    rotZ θ = NormedSpace.exp ((-I * ((θ / 2 : ℝ) : ℂ)) • sigmaZ) := by
  have h := exp_I_smul_involution sigmaZ_mul_self (-(θ / 2))
  have harg : (I * ((-(θ / 2) : ℝ) : ℂ)) = -I * ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Real.cos_neg, Real.sin_neg] at h
  rw [h, rotZ]
  push_cast
  simp [sub_eq_add_neg, mul_neg]

/-- `R_x(0) = 1`. -/
@[simp] theorem rotX_zero : rotX 0 = 1 := by simp [rotX]

/-- `R_y(0) = 1`. -/
@[simp] theorem rotY_zero : rotY 0 = 1 := by simp [rotY]

/-- `R_z(0) = 1`. -/
@[simp] theorem rotZ_zero : rotZ 0 = 1 := by simp [rotZ]

private theorem rot_mul_of_involution {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = 1)
    (θ₁ θ₂ : ℝ) :
    (((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (I * (Real.sin (θ₁ / 2) : ℂ)) • P) *
      (((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (I * (Real.sin (θ₂ / 2) : ℂ)) • P) =
    ((Real.cos ((θ₁ + θ₂) / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (I * (Real.sin ((θ₁ + θ₂) / 2) : ℂ)) • P := by
  rw [add_div, Real.cos_add, Real.sin_add]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hP, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination
    (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * I_sq

/-- Group law `R_x(θ₁) R_x(θ₂) = R_x(θ₁ + θ₂)`. -/
theorem rotX_mul (θ₁ θ₂ : ℝ) : rotX θ₁ * rotX θ₂ = rotX (θ₁ + θ₂) :=
  rot_mul_of_involution sigmaX_mul_self θ₁ θ₂

/-- Group law `R_y(θ₁) R_y(θ₂) = R_y(θ₁ + θ₂)`. -/
theorem rotY_mul (θ₁ θ₂ : ℝ) : rotY θ₁ * rotY θ₂ = rotY (θ₁ + θ₂) :=
  rot_mul_of_involution sigmaY_mul_self θ₁ θ₂

/-- Group law `R_z(θ₁) R_z(θ₂) = R_z(θ₁ + θ₂)`. -/
theorem rotZ_mul (θ₁ θ₂ : ℝ) : rotZ θ₁ * rotZ θ₂ = rotZ (θ₁ + θ₂) :=
  rot_mul_of_involution sigmaZ_mul_self θ₁ θ₂

/-- `R_x(θ)ᴴ = R_x(-θ)`. -/
@[simp] theorem rotX_conjTranspose (θ : ℝ) : (rotX θ)ᴴ = rotX (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, rotX_entries, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, Real.cos_neg, Real.sin_neg,
      RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  all_goals ring

/-- `R_y(θ)ᴴ = R_y(-θ)`. -/
@[simp] theorem rotY_conjTranspose (θ : ℝ) : (rotY θ)ᴴ = rotY (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, rotY_entries, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, Real.cos_neg, Real.sin_neg,
      RCLike.star_def, map_neg, Complex.conj_ofReal, Complex.ofReal_neg, neg_neg]

/-- `R_z(θ)ᴴ = R_z(-θ)`. -/
@[simp] theorem rotZ_conjTranspose (θ : ℝ) : (rotZ θ)ᴴ = rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, rotZ_entries, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, RCLike.star_def,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, map_zero]
  · congr 1; ring
  · congr 1; ring

/-- `R_x(θ) ∈ U(2)`. -/
theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    rotX_conjTranspose, rotX_mul, add_neg_cancel, rotX_zero]

/-- `R_y(θ) ∈ U(2)`. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    rotY_conjTranspose, rotY_mul, add_neg_cancel, rotY_zero]

/-- `R_z(θ) ∈ U(2)`. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    rotZ_conjTranspose, rotZ_mul, add_neg_cancel, rotZ_zero]

/-- `det(R_x(θ)) = 1`. -/
@[simp] theorem det_rotX (θ : ℝ) : (rotX θ).det = 1 := by
  rw [rotX_entries, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ / 2)
  have hc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast h
  calc (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
        (-I * (Real.sin (θ / 2) : ℂ)) * (-I * (Real.sin (θ / 2) : ℂ))
      = (Real.cos (θ / 2) : ℂ) ^ 2 - I ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
    _ = (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 := by rw [I_sq]; ring
    _ = 1 := hc

/-- `det(R_y(θ)) = 1`. -/
@[simp] theorem det_rotY (θ : ℝ) : (rotY θ).det = 1 := by
  rw [rotY_entries, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq (θ / 2)
  have hc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast h
  calc (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
        (-(Real.sin (θ / 2) : ℂ)) * (Real.sin (θ / 2) : ℂ)
      = (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
    _ = 1 := hc

/-- `det(R_z(θ)) = 1`. -/
@[simp] theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [rotZ_entries, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero, ← Complex.exp_add]
  simp

/-- Commutation and anticommutation of rotations with Pauli matrices (Annex, line 558):
`R_x(θ) σ_x = σ_x R_x(θ)`. -/
theorem rotX_mul_sigmaX (θ : ℝ) : rotX θ * sigmaX = sigmaX * rotX θ := by
  simp [rotX, mul_sub, sub_mul]

/-- `R_y(θ) σ_y = σ_y R_y(θ)`. -/
theorem rotY_mul_sigmaY (θ : ℝ) : rotY θ * sigmaY = sigmaY * rotY θ := by
  simp [rotY, mul_sub, sub_mul]

/-- `R_z(θ) σ_z = σ_z R_z(θ)`. -/
theorem rotZ_mul_sigmaZ (θ : ℝ) : rotZ θ * sigmaZ = sigmaZ * rotZ θ := by
  simp [rotZ, mul_sub, sub_mul]

/-- `R_x(θ) σ_y = σ_y R_x(-θ)`. -/
theorem rotX_mul_sigmaY (θ : ℝ) : rotX θ * sigmaY = sigmaY * rotX (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX_entries, sigmaY_entries, Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;> ring

/-- `R_x(θ) σ_z = σ_z R_x(-θ)`. -/
theorem rotX_mul_sigmaZ (θ : ℝ) : rotX θ * sigmaZ = sigmaZ * rotX (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- `R_y(θ) σ_x = σ_x R_y(-θ)`. -/
theorem rotY_mul_sigmaX (θ : ℝ) : rotY θ * sigmaX = sigmaX * rotY (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY_entries, sigmaX_entries, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- `R_y(θ) σ_z = σ_z R_y(-θ)`. -/
theorem rotY_mul_sigmaZ (θ : ℝ) : rotY θ * sigmaZ = sigmaZ * rotY (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY_entries, sigmaZ_entries, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- `R_z(θ) σ_x = σ_x R_z(-θ)`. -/
theorem rotZ_mul_sigmaX (θ : ℝ) : rotZ θ * sigmaX = sigmaX * rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, sigmaZ_entries, sigmaX_entries, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- `R_z(θ) σ_y = σ_y R_z(-θ)`. -/
theorem rotZ_mul_sigmaY (θ : ℝ) : rotZ θ * sigmaY = sigmaY * rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, sigmaZ_entries, sigmaY_entries, Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;>
    ring

/-- Conjugation of `σ_z` by `R_y(θ)`: `R_y(-θ) σ_z R_y(θ) = cos(θ) σ_z - sin(θ) σ_x`. -/
theorem rotY_neg_mul_sigmaZ_mul_rotY (θ : ℝ) :
    rotY (-θ) * sigmaZ * rotY θ =
      (Real.cos θ : ℂ) • sigmaZ - (Real.sin θ : ℂ) • sigmaX := by
  rw [rotY_mul_sigmaZ (-θ), neg_neg, Matrix.mul_assoc, rotY_mul]
  have harg : θ + θ = 2 * θ := by ring
  rw [harg, rotY]
  have hdiv : 2 * θ / 2 = θ := by ring
  rw [hdiv, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, sigmaZ_mul_sigmaY, smul_smul]
  have hcoeff : I * (Real.sin θ : ℂ) * -I = (Real.sin θ : ℂ) := by
    calc I * (Real.sin θ : ℂ) * -I = -(I ^ 2) * (Real.sin θ : ℂ) := by ring
      _ = (Real.sin θ : ℂ) := by rw [I_sq]; ring
  rw [hcoeff]

/-- Conjugation of `σ_z` by `R_x(θ)`: `R_x(-θ) σ_z R_x(θ) = cos(θ) σ_z + sin(θ) σ_y`. -/
theorem rotX_neg_mul_sigmaZ_mul_rotX (θ : ℝ) :
    rotX (-θ) * sigmaZ * rotX θ =
      (Real.cos θ : ℂ) • sigmaZ + (Real.sin θ : ℂ) • sigmaY := by
  rw [rotX_mul_sigmaZ (-θ), neg_neg, Matrix.mul_assoc, rotX_mul]
  have harg : θ + θ = 2 * θ := by ring
  rw [harg, rotX]
  have hdiv : 2 * θ / 2 = θ := by ring
  rw [hdiv, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, sigmaZ_mul_sigmaX, smul_smul]
  have hcoeff : I * (Real.sin θ : ℂ) * I = -(Real.sin θ : ℂ) := by
    calc I * (Real.sin θ : ℂ) * I = I ^ 2 * (Real.sin θ : ℂ) := by ring
      _ = -(Real.sin θ : ℂ) := by rw [I_sq]; ring
  rw [hcoeff, neg_smul, sub_neg_eq_add]

/-! ### General `U(2)` coin, shift, mass, and twisted walk operators -/

/-- General `U(2)` coin operator (Section 2, Eq. 122):
`C(δ, θ, φ, ζ) = e^{iδ} R_z(ζ) R_y(θ) R_z(φ)`. -/
noncomputable def coinOp (δ θ φ ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (I * (δ : ℂ)) • (rotZ ζ * rotY θ * rotZ φ)

/-- Expansion of `coinOp δ θ φ ζ`. -/
theorem coinOp_eq (δ θ φ ζ : ℝ) :
    coinOp δ θ φ ζ = Complex.exp (I * (δ : ℂ)) • (rotZ ζ * rotY θ * rotZ φ) := by rfl

/-- Explicit matrix entries of `coinOp` matching Section 2, Eq. 124-127. -/
theorem coinOp_entries (δ θ φ ζ : ℝ) :
    coinOp δ θ φ ζ = Complex.exp (I * (δ : ℂ)) • Matrix.of
      ![![(Real.cos (θ / 2) : ℂ) * Complex.exp (-I * (((φ + ζ) / 2 : ℝ) : ℂ)),
          -(Real.sin (θ / 2) : ℂ) * Complex.exp (I * (((φ - ζ) / 2 : ℝ) : ℂ))],
        ![(Real.sin (θ / 2) : ℂ) * Complex.exp (I * (((-φ + ζ) / 2 : ℝ) : ℂ)),
          (Real.cos (θ / 2) : ℂ) * Complex.exp (I * (((φ + ζ) / 2 : ℝ) : ℂ))]] := by
  rw [coinOp]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rotZ_entries, rotY_entries, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      mul_zero, zero_mul, add_zero, zero_add]
  · calc Complex.exp (-I * ((ζ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) *
          Complex.exp (-I * ((φ / 2 : ℝ) : ℂ))
        = (Real.cos (θ / 2) : ℂ) *
          (Complex.exp (-I * ((ζ / 2 : ℝ) : ℂ)) * Complex.exp (-I * ((φ / 2 : ℝ) : ℂ))) := by ring
      _ = (Real.cos (θ / 2) : ℂ) * Complex.exp (-I * (((φ + ζ) / 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  · calc Complex.exp (-I * ((ζ / 2 : ℝ) : ℂ)) * -(Real.sin (θ / 2) : ℂ) *
          Complex.exp (I * ((φ / 2 : ℝ) : ℂ))
        = -(Real.sin (θ / 2) : ℂ) *
          (Complex.exp (-I * ((ζ / 2 : ℝ) : ℂ)) * Complex.exp (I * ((φ / 2 : ℝ) : ℂ))) := by ring
      _ = -(Real.sin (θ / 2) : ℂ) * Complex.exp (I * (((φ - ζ) / 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  · calc Complex.exp (I * ((ζ / 2 : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ) *
          Complex.exp (-I * ((φ / 2 : ℝ) : ℂ))
        = (Real.sin (θ / 2) : ℂ) *
          (Complex.exp (I * ((ζ / 2 : ℝ) : ℂ)) * Complex.exp (-I * ((φ / 2 : ℝ) : ℂ))) := by ring
      _ = (Real.sin (θ / 2) : ℂ) * Complex.exp (I * (((-φ + ζ) / 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  · calc Complex.exp (I * ((ζ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) *
          Complex.exp (I * ((φ / 2 : ℝ) : ℂ))
        = (Real.cos (θ / 2) : ℂ) *
          (Complex.exp (I * ((ζ / 2 : ℝ) : ℂ)) * Complex.exp (I * ((φ / 2 : ℝ) : ℂ))) := by ring
      _ = (Real.cos (θ / 2) : ℂ) * Complex.exp (I * (((φ + ζ) / 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Every `coinOp δ θ φ ζ` belongs to `U(2)`. -/
theorem coinOp_mem_unitaryGroup (δ θ φ ζ : ℝ) :
    coinOp δ θ φ ζ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hphase : Complex.exp (I * (δ : ℂ)) * star (Complex.exp (I * (δ : ℂ))) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have : I * (δ : ℂ) + -I * (δ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hrot : rotZ ζ * rotY θ * rotZ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (rotZ_mem_unitaryGroup ζ) (rotY_mem_unitaryGroup θ))
      (rotZ_mem_unitaryGroup φ)
  rw [Matrix.mem_unitaryGroup_iff, coinOp, star_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star _), hphase, one_smul]
  exact Matrix.mem_unitaryGroup_iff.mp hrot

/-- Determinant of `coinOp`: `det(C(δ, θ, φ, ζ)) = e^{2iδ}`. -/
@[simp] theorem det_coinOp (δ θ φ ζ : ℝ) :
    (coinOp δ θ φ ζ).det = Complex.exp (2 * I * (δ : ℂ)) := by
  rw [coinOp, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    det_rotZ, det_rotY, det_rotZ, mul_one, mul_one, mul_one, sq, ← Complex.exp_add]
  congr 1; ring

/-- Mass operator `M(μ) = exp(i μ σ_z)` (Section 2, Eq. 139). -/
noncomputable def massOp (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * (μ : ℂ)) • sigmaZ)

/-- Explicit diagonal form of `massOp μ`. -/
theorem massOp_entries (μ : ℝ) :
    massOp μ = Matrix.of
      ![![Complex.exp (I * (μ : ℂ)), 0],
        ![0, Complex.exp (-I * (μ : ℂ))]] := by
  rw [massOp, exp_I_smul_involution sigmaZ_mul_self μ]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      sigmaZ_entries, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
    exact (cexp_I_mul_ofReal μ).symm
  · simp [sigmaZ_entries]
  · simp [sigmaZ_entries]
  · simp only [Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      sigmaZ_entries, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
      mul_one, mul_neg, ← sub_eq_add_neg]
    exact (cexp_neg_I_mul_ofReal μ).symm

/-- `massOp 0 = 1`. -/
@[simp] theorem massOp_zero : massOp 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [massOp_entries]

/-- `massOp μ = R_z(-2μ)`. -/
theorem massOp_eq_rotZ (μ : ℝ) : massOp μ = rotZ (-2 * μ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, massOp_entries, rotZ_entries, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- `massOp μ ∈ U(2)`. -/
theorem massOp_mem_unitaryGroup (μ : ℝ) : massOp μ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [massOp_eq_rotZ]
  exact rotZ_mem_unitaryGroup _

/-- `det(massOp μ) = 1`. -/
@[simp] theorem det_massOp (μ : ℝ) : (massOp μ).det = 1 := by
  rw [massOp_eq_rotZ]
  exact det_rotZ _

/-- Fourier-space conditional shift operator `S_x(k) = exp(i k σ_z)` (Annex, Eq. 508). -/
noncomputable def shiftOp (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * (k : ℂ)) • sigmaZ)

/-- `shiftOp k = cos k • 1 + (i sin k) • σ_z`. -/
theorem shiftOp_eq_cos_add_sin (k : ℝ) :
    shiftOp k = (Real.cos k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (I * (Real.sin k : ℂ)) • sigmaZ := by
  rw [shiftOp, exp_I_smul_involution sigmaZ_mul_self k]

/-- `shiftOp k = R_z(-2k)` (Annex, Eq. 508). -/
theorem shiftOp_eq_rotZ (k : ℝ) : shiftOp k = rotZ (-2 * k) :=
  massOp_eq_rotZ k

/-- Explicit diagonal entries of `shiftOp k`. -/
theorem shiftOp_entries (k : ℝ) :
    shiftOp k = Matrix.of
      ![![Complex.exp (I * (k : ℂ)), 0],
        ![0, Complex.exp (-I * (k : ℂ))]] :=
  massOp_entries k

/-- `shiftOp 0 = 1`. -/
@[simp] theorem shiftOp_zero : shiftOp 0 = 1 := massOp_zero

/-- `shiftOp k ∈ U(2)`. -/
theorem shiftOp_mem_unitaryGroup (k : ℝ) : shiftOp k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  massOp_mem_unitaryGroup k

/-- `det(shiftOp k) = 1`. -/
@[simp] theorem det_shiftOp (k : ℝ) : (shiftOp k).det = 1 := det_massOp k

/-- First substep `W_α = S_x(k) C_α` in momentum space (Section 2, Eq. 142). -/
noncomputable def walkAlpha (Cα : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  shiftOp k * Cα

/-- Twisted substep `W_β = Tᴴ S_x(k) T C_β` in momentum space (Section 2, Eq. 143).
For unitary `T`, `Tᴴ = T⁻¹`. -/
noncomputable def walkBeta (T Cβ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Tᴴ * shiftOp k * T * Cβ

/-- One-period twisted step `G_T = W_β W_α` in momentum space (Section 2, Eq. 140). -/
noncomputable def twistedWalkG (T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  walkBeta T Cβ k * walkAlpha Cα k

/-- Expansion of `walkAlpha` as `S_x(k) C_α`. -/
theorem walkAlpha_eq_mul (Cα : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) :
    walkAlpha Cα k = shiftOp k * Cα := by rfl

/-- Expansion of `walkBeta` as `Tᴴ S_x(k) T C_β`. -/
theorem walkBeta_eq_mul (T Cβ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) :
    walkBeta T Cβ k = Tᴴ * shiftOp k * T * Cβ := by rfl

/-- Expansion of `twistedWalkG` as `Tᴴ S_x(k) T C_β (S_x(k) C_α)`. -/
theorem twistedWalkG_eq_mul (T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) :
    twistedWalkG T Cα Cβ k = Tᴴ * shiftOp k * T * Cβ * (shiftOp k * Cα) := by rfl

/-- At `k = 0`, for any unitary twist `T`, `G_T(0) = C_β C_α`. -/
theorem twistedWalkG_zero {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 2) ℂ) (Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ) :
    twistedWalkG T Cα Cβ 0 = Cβ * Cα := by
  have hTT : Tᴴ * T = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hT
  simp only [twistedWalkG, walkBeta, walkAlpha, shiftOp_zero, Matrix.mul_one, Matrix.one_mul,
    hTT]

/-- General twisted quantum walk evolution operator `U_T = M(μ) G_T` (Section 2, Eq. 133). -/
noncomputable def twistedWalkU (μ : ℝ) (T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  massOp μ * twistedWalkG T Cα Cβ k

/-- `twistedWalkG` is unitary whenever `T`, `Cα`, `Cβ` are unitary. -/
theorem twistedWalkG_mem_unitaryGroup {T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hCα : Cα ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hCβ : Cβ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℝ) :
    twistedWalkG T Cα Cβ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hTstar : Tᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hT
  have hWa : walkAlpha Cα k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (shiftOp_mem_unitaryGroup k) hCα
  have hWb : walkBeta T Cβ k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hTstar (shiftOp_mem_unitaryGroup k)) hT) hCβ
  exact Submonoid.mul_mem _ hWb hWa

/-- `twistedWalkU` is unitary whenever `T`, `Cα`, `Cβ` are unitary. -/
theorem twistedWalkU_mem_unitaryGroup {T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hCα : Cα ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hCβ : Cβ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (μ k : ℝ) :
    twistedWalkU μ T Cα Cβ k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (massOp_mem_unitaryGroup μ) (twistedWalkG_mem_unitaryGroup hT hCα hCβ k)

/-- Determinant of `twistedWalkG` for unitary `T`: `det(G_T) = det(C_β) det(C_α)`. -/
theorem det_twistedWalkG {T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℝ) :
    (twistedWalkG T Cα Cβ k).det = Cβ.det * Cα.det := by
  have hTT : Tᴴ.det * T.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hT,
      Matrix.det_one]
  simp only [twistedWalkG, walkBeta, walkAlpha, Matrix.det_mul, det_shiftOp, mul_one, one_mul]
  calc Tᴴ.det * T.det * Cβ.det * Cα.det = 1 * Cβ.det * Cα.det := by rw [hTT]
    _ = Cβ.det * Cα.det := by ring

/-! ### Position-space 1D lattice quantum walk and Fourier intertwiner -/

/-- Position-space conditional shift on `ℤ → Fin 2 → ℂ`:
`(S_x ψ) l 0 = ψ (l + 1) 0` and `(S_x ψ) l 1 = ψ (l - 1) 1`, corresponding to
`S_x |+⟩|i⟩ = |+⟩|i - 1⟩` and `S_x |-⟩|i⟩ = |-⟩|i + 1⟩` (Section 2, line 119). -/
def latticeShift (ψ : ℤ → Fin 2 → ℂ) (l : ℤ) (v : Fin 2) : ℂ :=
  if v = 0 then ψ (l + 1) 0 else ψ (l - 1) 1

/-- Pointwise coin/twist action on lattice states `ℤ → Fin 2 → ℂ`. -/
def latticeLocalOp (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℤ → Fin 2 → ℂ) (l : ℤ) : Fin 2 → ℂ :=
  A.mulVec (ψ l)

/-- Position-space one-period twisted walk operator `G_T = Tᴴ S_x T C_β S_x C_α` on lattice
states `ℤ → Fin 2 → ℂ`. -/
def latticeWalkG (T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℤ → Fin 2 → ℂ) : ℤ → Fin 2 → ℂ :=
  latticeLocalOp Tᴴ
    (latticeShift
      (latticeLocalOp T
        (latticeLocalOp Cβ
          (latticeShift (latticeLocalOp Cα ψ)))))

/-- Discrete Fourier transform `ψ̂(k) = ∑_{l ∈ ℤ} e^{-ikl} ψ_l` on finitely supported lattice
states `ψ : ℤ →₀ (Fin 2 → ℂ)`. -/
noncomputable def fourierTransform (ψ : ℤ →₀ (Fin 2 → ℂ)) (k : ℝ) : Fin 2 → ℂ :=
  ψ.sum fun l v ↦ Complex.exp (-I * (k : ℂ) * (l : ℂ)) • v

/-- Helper lifting `latticeShift` to finitely supported states `ℤ →₀ (Fin 2 → ℂ)`. -/
noncomputable def latticeShiftFinsupp (ψ : ℤ →₀ (Fin 2 → ℂ)) : ℤ →₀ (Fin 2 → ℂ) :=
  Finsupp.onFinset (ψ.support.image (· - 1) ∪ ψ.support.image (· + 1)) (latticeShift ψ) <| by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_image, Finsupp.mem_support_iff]
    by_contra h
    push Not at h
    apply hl
    ext v
    fin_cases v
    · have h1 : ψ (l + 1) = 0 := by
        by_contra hne
        exact h.1 (l + 1) hne (by ring)
      simp [latticeShift, h1]
    · have h2 : ψ (l - 1) = 0 := by
        by_contra hne
        exact h.2 (l - 1) hne (by ring)
      simp [latticeShift, h2]

/-- Helper lifting `latticeLocalOp A` to finitely supported states `ℤ →₀ (Fin 2 → ℂ)`. -/
noncomputable def latticeLocalOpFinsupp (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ℤ →₀ (Fin 2 → ℂ)) : ℤ →₀ (Fin 2 → ℂ) :=
  Finsupp.onFinset ψ.support (latticeLocalOp A ψ) <| by
    intro l hl
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hl
    simp [latticeLocalOp, h0]

/-- Exact Fourier intertwiner for a local coin/twist operator `A`:
`ℱ(A ψ)(k) = A *ᵥ (ℱ ψ)(k)`. -/
theorem fourierTransform_latticeLocalOp (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ℤ →₀ (Fin 2 → ℂ)) (k : ℝ) :
    fourierTransform (latticeLocalOpFinsupp A ψ) k = A.mulVec (fourierTransform ψ k) := by
  have hsum : fourierTransform (latticeLocalOpFinsupp A ψ) k =
      ∑ l ∈ ψ.support, Complex.exp (-I * (k : ℂ) * (l : ℂ)) • A.mulVec (ψ l) := by
    rw [fourierTransform, latticeLocalOpFinsupp,
      Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [latticeLocalOp]
    · intro l _; simp
  rw [hsum, fourierTransform, Finsupp.sum]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact Fourier intertwiner for the conditional shift operator (Section 2 & Annex Eq. 508):
`ℱ(S_x ψ)(k) = shiftOp(k) *ᵥ (ℱ ψ)(k)`. -/
theorem fourierTransform_latticeShift (ψ : ℤ →₀ (Fin 2 → ℂ)) (k : ℝ) :
    fourierTransform (latticeShiftFinsupp ψ) k = (shiftOp k).mulVec (fourierTransform ψ k) := by
  let S : Finset ℤ := ψ.support.image (· - 1) ∪ ψ.support.image (· + 1)
  have hsum : fourierTransform (latticeShiftFinsupp ψ) k =
      ∑ l ∈ S, Complex.exp (-I * (k : ℂ) * (l : ℂ)) • latticeShift ψ l := by
    rw [fourierTransform, latticeShiftFinsupp,
      Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp
    · intro l _; simp
  rw [hsum, fourierTransform, Finsupp.sum]
  ext v
  fin_cases v
  · simp only [Fin.zero_eta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, latticeShift,
      ↓reduceIte, shiftOp_entries, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, zero_mul, Finset.sum_const_zero,
      add_zero, Finset.mul_sum]
    have hsub : ψ.support.image (· - 1) ⊆ S := Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sub_add_cancel, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · intro l _ hl
      have h0 : ψ (l + 1) = 0 := by
        by_contra hne
        exact hl (Finset.mem_image.mpr ⟨l + 1, Finsupp.mem_support_iff.mpr hne, by ring⟩)
      simp [h0]
  · simp only [Fin.mk_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, latticeShift,
      one_ne_zero, ↓reduceIte, shiftOp_entries, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, zero_mul, Finset.sum_const_zero,
      zero_add, Finset.mul_sum]
    have hsub : ψ.support.image (· + 1) ⊆ S := Finset.subset_union_right
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · intro l _ hl
      have h0 : ψ (l - 1) = 0 := by
        by_contra hne
        exact hl (Finset.mem_image.mpr ⟨l - 1, Finsupp.mem_support_iff.mpr hne, by ring⟩)
      simp [h0]

/-- Exact Fourier intertwiner for the full position-space twisted walk operator `G_T`:
`ℱ(G_T ψ)(k) = twistedWalkG T Cα Cβ k *ᵥ (ℱ ψ)(k)`. -/
theorem fourierTransform_latticeWalkG (T Cα Cβ : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ℤ →₀ (Fin 2 → ℂ)) (k : ℝ) :
    fourierTransform
      (latticeLocalOpFinsupp Tᴴ
        (latticeShiftFinsupp
          (latticeLocalOpFinsupp T
            (latticeLocalOpFinsupp Cβ
              (latticeShiftFinsupp (latticeLocalOpFinsupp Cα ψ)))))) k =
      (twistedWalkG T Cα Cβ k).mulVec (fourierTransform ψ k) := by
  simp only [fourierTransform_latticeLocalOp, fourierTransform_latticeShift,
    twistedWalkG, walkBeta, walkAlpha, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### `SU(2)` trace, characteristic polynomial, and effective quasi-energy spectrum -/

/-- For any `U ∈ SU(2)` (`U ∈ U(2)` and `det U = 1`), the trace is real and `d_0 = tr(U)/2` lies
in `[-1, 1]` (Section 3, lines 206-213). -/
theorem su2_trace_real_and_bound {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    (U.trace / 2).im = 0 ∧ (U.trace / 2).re ∈ Set.Icc (-1 : ℝ) 1 := by
  have hinv : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have h11 : U 1 1 = star (U 0 0) := by
    have h00 : (Uᴴ * U) 0 0 = 1 := by rw [hinv]; simp
    have h01 : (Uᴴ * U) 0 1 = 0 := by rw [hinv]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h00 h01
    rw [Matrix.det_fin_two] at hdet
    have hcalc : U 1 1 = U 1 1 * (star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0) := by
      rw [h00, mul_one]
    calc U 1 1
        = U 1 1 * (star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0) := hcalc
      _ = star (U 0 0) * (U 0 0 * U 1 1 - U 0 1 * U 1 0) +
          U 1 0 * (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) := by ring
      _ = star (U 0 0) := by rw [hdet, h01, mul_one, mul_zero, add_zero]
  have htr : U.trace = ((2 * (U 0 0).re : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, h11, RCLike.star_def]
    apply Complex.ext
    · simp; ring
    · simp
  have hhalf : U.trace / 2 = ((U 0 0).re : ℂ) := by
    rw [htr]; push_cast; ring
  rw [hhalf]
  refine ⟨by simp, ?_⟩
  have h00 : (Uᴴ * U) 0 0 = 1 := by rw [hinv]; simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h00
  have hre : (U 0 0).re ^ 2 + (U 0 0).im ^ 2 + ((U 1 0).re ^ 2 + (U 1 0).im ^ 2) = 1 := by
    have := congrArg Complex.re h00
    simp only [Complex.add_re, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add, Complex.one_re] at this
    linarith
  have hsq : (U 0 0).re ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (U 0 0).im, sq_nonneg (U 1 0).re, sq_nonneg (U 1 0).im]
  exact ⟨by simp; nlinarith, by simp; nlinarith⟩

/-- Characteristic polynomial factorization for any `U ∈ SU(2)` with `d_0 = Re(tr U / 2)`:
`ν = exp(±i arccos d_0)` satisfy `ν² - 2 d_0 ν + 1 = 0` and `det(U - ν I) = 0`
(Section 3, Eq. 207). -/
theorem su2_charpoly_roots {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let d0 : ℝ := (U.trace / 2).re
    let ν : ℂ := Complex.exp (I * ((s * Real.arccos d0 : ℝ) : ℂ))
    ν ^ 2 - 2 * (d0 : ℂ) * ν + 1 = 0 ∧ (U - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  intro d0 ν
  have ⟨him, hmem⟩ := su2_trace_real_and_bound hU hdet
  have htr : U.trace = 2 * (d0 : ℂ) := by
    have : U.trace / 2 = (d0 : ℂ) := Complex.ext rfl (by simpa using him)
    calc U.trace = 2 * (U.trace / 2) := by ring
      _ = 2 * (d0 : ℂ) := by rw [this]
  have hcos_d0 : Real.cos (Real.arccos d0) = d0 := Real.cos_arccos hmem.1 hmem.2
  have hcos : Real.cos (s * Real.arccos d0) = d0 := by
    rcases hs with rfl | rfl
    · simpa using hcos_d0
    · simpa [Real.cos_neg] using hcos_d0
  have hν_inv : ν + Complex.exp (-I * ((s * Real.arccos d0 : ℝ) : ℂ)) = 2 * (d0 : ℂ) := by
    change Complex.exp (I * ((s * Real.arccos d0 : ℝ) : ℂ)) +
      Complex.exp (-I * ((s * Real.arccos d0 : ℝ) : ℂ)) = 2 * (d0 : ℂ)
    rw [cexp_I_mul_ofReal, cexp_neg_I_mul_ofReal, hcos]
    ring
  have hprod : ν * Complex.exp (-I * ((s * Real.arccos d0 : ℝ) : ℂ)) = 1 := by
    change Complex.exp (I * ((s * Real.arccos d0 : ℝ) : ℂ)) *
      Complex.exp (-I * ((s * Real.arccos d0 : ℝ) : ℂ)) = 1
    rw [← Complex.exp_add]
    have : I * ((s * Real.arccos d0 : ℝ) : ℂ) + -I * ((s * Real.arccos d0 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hpoly : ν ^ 2 - 2 * (d0 : ℂ) * ν + 1 = 0 := by
    calc ν ^ 2 - 2 * (d0 : ℂ) * ν + 1
        = ν ^ 2 - (ν + Complex.exp (-I * ((s * Real.arccos d0 : ℝ) : ℂ))) * ν + 1 := by
          rw [hν_inv]
      _ = -(ν * Complex.exp (-I * ((s * Real.arccos d0 : ℝ) : ℂ))) + 1 := by ring
      _ = 0 := by rw [hprod]; ring
  refine ⟨hpoly, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, sub_zero]
  have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
    rwa [Matrix.det_fin_two] at hdet
  have htr' : U 0 0 + U 1 1 = 2 * (d0 : ℂ) := by
    rwa [Matrix.trace_fin_two] at htr
  calc (U 0 0 - ν) * (U 1 1 - ν) - U 0 1 * U 1 0
      = ν ^ 2 - (U 0 0 + U 1 1) * ν + (U 0 0 * U 1 1 - U 0 1 * U 1 0) := by ring
    _ = ν ^ 2 - 2 * (d0 : ℂ) * ν + 1 := by rw [htr', hdet']
    _ = 0 := hpoly

/-- Positive branch of the effective quasi-energy spectrum (Section 3, Eq. 212):
`λ_eff(U, Δt) = arccos(Re(tr U / 2)) / (2 Δt)`. -/
noncomputable def effectiveSpectrum (U : Matrix (Fin 2) (Fin 2) ℂ) (Δt : ℝ) : ℝ :=
  Real.arccos (U.trace / 2).re / (2 * Δt)

/-- Formula for `effectiveSpectrum` in terms of `arccos` and `tr(U)/2`. -/
theorem effectiveSpectrum_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (Δt : ℝ) :
    effectiveSpectrum U Δt = Real.arccos (U.trace / 2).re / (2 * Δt) := by rfl

/-- Non-negativity of the positive effective spectrum branch for `Δt > 0`. -/
theorem effectiveSpectrum_nonneg (U : Matrix (Fin 2) (Fin 2) ℂ) {Δt : ℝ} (hΔt : 0 < Δt) :
    0 ≤ effectiveSpectrum U Δt :=
  div_nonneg (Real.arccos_nonneg _) (by positivity)

end Papers.arxiv_2212_13859
