module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Quantum Gates, Pauli Strings, and Petz-Rényi Divergence

This module formalizes the foundational quantum computing primitives, single-qubit Pauli matrices,
Pauli rotation gates, $U3$ gates, multi-qubit Kronecker tensor products via `Matrix.piKronecker`,
$n$-qubit Pauli strings, density matrices via `Matrix.IsDensityMatrix`, the maximally mixed state
$\mathbbm{1} = I / 2^n$, and the Petz-Rényi quantum divergence from *Concentration of Data
Encoding in Parameterized Quantum Circuits* (`arXiv:2206.08273v1`, Section 1.1 and Supplementary
Material Sections A–B).

## Main declarations

- `Papers.arxiv_2206_08273.pauliI`, `Papers.arxiv_2206_08273.pauliZ`,
  `Papers.arxiv_2206_08273.pauliX`, `Papers.arxiv_2206_08273.pauliY`,
  `Papers.arxiv_2206_08273.pauliBasis`: single-qubit Pauli matrices $(I, Z, X, Y)$ and their
  bridges to `TauCeti.pauli`, Hermiticity, involutivity, and trace orthogonality.
- `Papers.arxiv_2206_08273.rotX`, `Papers.arxiv_2206_08273.rotY`,
  `Papers.arxiv_2206_08273.rotZ`, `Papers.arxiv_2206_08273.gateU3`: single-qubit Pauli rotation
  gates $R_P(\theta) = \mathrm{e}^{-i \theta P / 2}$ and
  $U3(\theta_1, \theta_2, \theta_3) = R_z(\theta_3) R_y(\theta_2) R_z(\theta_1)$, with angle
  additivity, unitarity, and Pauli conjugation identities.
- `Papers.arxiv_2206_08273.singleZeroState`, `Papers.arxiv_2206_08273.singleOneState`,
  `Papers.arxiv_2206_08273.rotY_singleZeroState_conjTranspose`,
  `Papers.arxiv_2206_08273.gateU3_singleZeroState_conjTranspose`: single-qubit computational basis
  states $|0\rangle\langle 0| = \frac{1}{2}(I + Z)$ and $|1\rangle\langle 1| = \frac{1}{2}(I - Z)$
  and the Pauli decompositions of $|0\rangle\langle 0|$ after $R_y(\theta)$ and
  $U3(\theta_1, \theta_2, \theta_3)$.
- `Papers.arxiv_2206_08273.QubitIndex`, `Papers.arxiv_2206_08273.zeroKet`,
  `Papers.arxiv_2206_08273.pureState`, `Papers.arxiv_2206_08273.zeroState`,
  `Papers.arxiv_2206_08273.maxMixedState`, `Papers.arxiv_2206_08273.evolveState`,
  `Papers.arxiv_2206_08273.observableExpectation`: $n$-qubit computational basis index space,
  $|0\rangle^{\otimes n}$, maximally mixed state $\mathbbm{1} = I / 2^n$, unitary evolution, and
  observable expectation value.
- `Papers.arxiv_2206_08273.pauliString`, `Papers.arxiv_2206_08273.pauliZero`,
  `Papers.arxiv_2206_08273.trace_pauliString_mul`, `Papers.arxiv_2206_08273.pauliExpand`,
  `Papers.arxiv_2206_08273.trace_pauliExpand_sq`: $n$-qubit Pauli strings, trace orthogonality
  $\mathrm{Tr}(P_\alpha P_\beta) = 2^n \delta_{\alpha, \beta}$, and Parseval's identity.
- `Papers.arxiv_2206_08273.log2`, `Papers.arxiv_2206_08273.petzRenyiD2`,
  `Papers.arxiv_2206_08273.petzRenyiDα`, `Papers.arxiv_2206_08273.petzRenyiD2_maxMixedState`:
  base-2 logarithm and Petz-Rényi quantum divergence
  $D_2(\rho \| \sigma) = \log_2 \mathrm{Tr}(\rho^2 \sigma^{-1})$.

## Source correspondence

- Section 1.1 (Quantum Basics & Quantum Divergence, Eq. (1)): `pauliX`, `pauliY`, `pauliZ`,
  `rotX`, `rotY`, `rotZ`, `gateU3`, `maxMixedState`, `evolveState`, `observableExpectation`,
  `petzRenyiD2`, `petzRenyiDα`.
- Section 2.1, Eq. (4): `rotY_singleZeroState_conjTranspose`.
- Appendix B, Eq. (S15): `gateU3_singleZeroState_conjTranspose`.
- Appendix B, Eqs. (S40), (S42): `trace_pauliExpand_sq`.
-/

public section

namespace Papers.arxiv_2206_08273

open Matrix
open scoped ComplexOrder

/-! ### Single-Qubit Pauli Matrices and Basis -/

/-- The single-qubit identity matrix $I = \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

theorem pauliI_def :
    pauliI = Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by rfl
@[simp, grind =] theorem pauliI_zero_zero : pauliI 0 0 = 1 := by rfl
@[simp, grind =] theorem pauliI_zero_one : pauliI 0 1 = 0 := by rfl
@[simp, grind =] theorem pauliI_one_zero : pauliI 1 0 = 0 := by rfl
@[simp, grind =] theorem pauliI_one_one : pauliI 1 1 = 1 := by rfl

/-- The single-qubit Pauli $I$ matrix coincides with the $2 \times 2$ identity matrix `1`. -/
theorem pauliI_eq_one : pauliI = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The single-qubit Pauli $Z$ matrix $Z = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

theorem pauliZ_def :
    pauliZ = Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by rfl
@[simp, grind =] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 := by rfl
@[simp, grind =] theorem pauliZ_zero_one : pauliZ 0 1 = 0 := by rfl
@[simp, grind =] theorem pauliZ_one_zero : pauliZ 1 0 = 0 := by rfl
@[simp, grind =] theorem pauliZ_one_one : pauliZ 1 1 = -1 := by rfl

/-- Compatibility between `pauliZ` and `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliZ_eq_tauCeti_pauli : pauliZ = TauCeti.pauli ![0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- The single-qubit Pauli $X$ matrix $X = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

theorem pauliX_def :
    pauliX = Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by rfl
@[simp, grind =] theorem pauliX_zero_zero : pauliX 0 0 = 0 := by rfl
@[simp, grind =] theorem pauliX_zero_one : pauliX 0 1 = 1 := by rfl
@[simp, grind =] theorem pauliX_one_zero : pauliX 1 0 = 1 := by rfl
@[simp, grind =] theorem pauliX_one_one : pauliX 1 1 = 0 := by rfl

/-- Compatibility between `pauliX` and `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauliX_eq_tauCeti_pauli : pauliX = TauCeti.pauli ![1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- The single-qubit Pauli $Y$ matrix $Y = \begin{bmatrix} 0 & -i \\ i & 0 \end{bmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0

theorem pauliY_def :
    pauliY = Matrix.of fun
      | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by rfl
@[simp, grind =] theorem pauliY_zero_zero : pauliY 0 0 = 0 := by rfl
@[simp, grind =] theorem pauliY_zero_one : pauliY 0 1 = -Complex.I := by rfl
@[simp, grind =] theorem pauliY_one_zero : pauliY 1 0 = Complex.I := by rfl
@[simp, grind =] theorem pauliY_one_one : pauliY 1 1 = 0 := by rfl

/-- Compatibility between `pauliY` and `TauCeti.pauli ![0, 1, 0]`. -/
theorem pauliY_eq_tauCeti_pauli : pauliY = TauCeti.pauli ![0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- The indexed single-qubit Pauli basis $(I, Z, X, Y)$ on `Fin 4`. -/
def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI | 1 => pauliZ | 2 => pauliX | 3 => pauliY

theorem pauliBasis_def (a : Fin 4) :
    pauliBasis a = match a with
      | 0 => pauliI | 1 => pauliZ | 2 => pauliX | 3 => pauliY := by rfl
@[simp, grind =] theorem pauliBasis_zero : pauliBasis 0 = pauliI := by rfl
@[simp, grind =] theorem pauliBasis_one : pauliBasis 1 = pauliZ := by rfl
@[simp, grind =] theorem pauliBasis_two : pauliBasis 2 = pauliX := by rfl
@[simp, grind =] theorem pauliBasis_three : pauliBasis 3 = pauliY := by rfl

@[simp, grind =] theorem pauliI_conjTranspose : pauliIᴴ = pauliI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem pauliY_conjTranspose : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem pauliBasis_conjTranspose (a : Fin 4) :
    (pauliBasis a)ᴴ = pauliBasis a := by fin_cases a <;> simp

/-- The single-qubit Pauli $I$ matrix is Hermitian. -/
theorem isHermitian_pauliI : pauliI.IsHermitian := pauliI_conjTranspose
/-- The single-qubit Pauli $Z$ matrix is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := pauliZ_conjTranspose
/-- The single-qubit Pauli $X$ matrix is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := pauliX_conjTranspose
/-- The single-qubit Pauli $Y$ matrix is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := pauliY_conjTranspose
/-- Every single-qubit Pauli basis matrix is Hermitian. -/
theorem isHermitian_pauliBasis (a : Fin 4) : (pauliBasis a).IsHermitian :=
  pauliBasis_conjTranspose a

theorem pauliI_mul (A : Matrix (Fin 2) (Fin 2) ℂ) : pauliI * A = A := by rw [pauliI_eq_one, one_mul]
theorem mul_pauliI (A : Matrix (Fin 2) (Fin 2) ℂ) : A * pauliI = A := by rw [pauliI_eq_one, mul_one]
@[simp, grind =] theorem pauliI_mul_pauliI : pauliI * pauliI = 1 := by rw [pauliI_eq_one, mul_one]

/-- The Pauli $Z$ matrix is involutive: $Z^2 = I$. -/
@[simp, grind =] theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- The Pauli $X$ matrix is involutive: $X^2 = I$. -/
@[simp, grind =] theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- The Pauli $Y$ matrix is involutive: $Y^2 = I$. -/
@[simp, grind =] theorem pauliY_mul_pauliY : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Every single-qubit Pauli basis matrix squares to the identity matrix. -/
@[simp, grind =] theorem pauliBasis_mul_self (a : Fin 4) : pauliBasis a * pauliBasis a = 1 := by
  fin_cases a <;> simp

theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The trace of the single-qubit identity matrix $I$ is $2$. -/
@[simp, grind =] theorem trace_pauliI : pauliI.trace = 2 := by
  simp [Matrix.trace, Fin.sum_univ_two]; norm_num
/-- The trace of the Pauli $Z$ matrix is $0$. -/
@[simp, grind =] theorem trace_pauliZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
/-- The trace of the Pauli $X$ matrix is $0$. -/
@[simp, grind =] theorem trace_pauliX : pauliX.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
/-- The trace of the Pauli $Y$ matrix is $0$. -/
@[simp, grind =] theorem trace_pauliY : pauliY.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
/-- The trace of the $a$-th Pauli basis matrix is $2$ for $a = 0$ and $0$ otherwise. -/
@[simp, grind =] theorem trace_pauliBasis (a : Fin 4) :
    (pauliBasis a).trace = if a = 0 then 2 else 0 := by fin_cases a <;> simp

/-- Single-qubit Pauli basis matrices are trace-orthogonal:
$\mathrm{Tr}(P_a P_b) = 2 \delta_{a, b}$. -/
@[simp, grind =] theorem trace_pauliBasis_mul (a b : Fin 4) :
    (pauliBasis a * pauliBasis b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Single-Qubit Pauli Rotation Gates and the $U3$ Gate -/

private lemma cos_half_sq_add_sin_half_sq (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)

private lemma cos_half_sq_sub_sin_half_sq (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) := by
  have h : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
  exact_mod_cast h.symm

private lemma two_mul_sin_half_mul_cos_half (θ : ℝ) :
    2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
  have h : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.sin_two_mul]
  exact_mod_cast h.symm

/-- The single-qubit $X$-rotation gate
$R_X(\theta) = \mathrm{e}^{-i \theta X / 2} = \cos(\theta / 2) I - i \sin(\theta / 2) X$. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • pauliI - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliX

theorem rotX_def (θ : ℝ) :
    rotX θ =
      (Real.cos (θ / 2) : ℂ) • pauliI - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliX := by rfl
@[simp, grind =] theorem rotX_zero_zero (θ : ℝ) : rotX θ 0 0 = (Real.cos (θ / 2) : ℂ) := by
  simp [rotX]
@[simp, grind =] theorem rotX_zero_one (θ : ℝ) :
    rotX θ 0 1 = -(Complex.I * (Real.sin (θ / 2) : ℂ)) := by simp [rotX]
@[simp, grind =] theorem rotX_one_zero (θ : ℝ) :
    rotX θ 1 0 = -(Complex.I * (Real.sin (θ / 2) : ℂ)) := by simp [rotX]
@[simp, grind =] theorem rotX_one_one (θ : ℝ) : rotX θ 1 1 = (Real.cos (θ / 2) : ℂ) := by
  simp [rotX]

/-- Explicit $2 \times 2$ matrix representation of $R_X(\theta)$. -/
theorem rotX_eq_of (θ : ℝ) :
    rotX θ = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -Complex.I * (Real.sin (θ / 2) : ℂ)
      | 1, 0 => -Complex.I * (Real.sin (θ / 2) : ℂ) | 1, 1 => (Real.cos (θ / 2) : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit $Y$-rotation gate
$R_Y(\theta) = \mathrm{e}^{-i \theta Y / 2} = \cos(\theta / 2) I - i \sin(\theta / 2) Y$. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • pauliI - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliY

theorem rotY_def (θ : ℝ) :
    rotY θ =
      (Real.cos (θ / 2) : ℂ) • pauliI - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliY := by rfl
@[simp, grind =] theorem rotY_zero_zero (θ : ℝ) : rotY θ 0 0 = (Real.cos (θ / 2) : ℂ) := by
  simp [rotY]
@[simp, grind =] theorem rotY_zero_one (θ : ℝ) : rotY θ 0 1 = -(Real.sin (θ / 2) : ℂ) := by
  simp [rotY, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
@[simp, grind =] theorem rotY_one_zero (θ : ℝ) : rotY θ 1 0 = (Real.sin (θ / 2) : ℂ) := by
  simp [rotY, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination -(Real.sin (θ / 2) : ℂ) * Complex.I_sq
@[simp, grind =] theorem rotY_one_one (θ : ℝ) : rotY θ 1 1 = (Real.cos (θ / 2) : ℂ) := by
  simp [rotY]

/-- Explicit $2 \times 2$ matrix representation of $R_Y(\theta)$. -/
theorem rotY_eq_of (θ : ℝ) :
    rotY θ = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Real.sin (θ / 2) : ℂ)
      | 1, 0 => (Real.sin (θ / 2) : ℂ) | 1, 1 => (Real.cos (θ / 2) : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit $Z$-rotation gate
$R_Z(\theta) = \mathrm{e}^{-i \theta Z / 2} = \cos(\theta / 2) I - i \sin(\theta / 2) Z$. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • pauliI - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliZ

theorem rotZ_def (θ : ℝ) :
    rotZ θ =
      (Real.cos (θ / 2) : ℂ) • pauliI - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliZ := by rfl
@[simp, grind =] theorem rotZ_zero_zero (θ : ℝ) :
    rotZ θ 0 0 = (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by simp [rotZ]
@[simp, grind =] theorem rotZ_zero_one (θ : ℝ) : rotZ θ 0 1 = 0 := by simp [rotZ]
@[simp, grind =] theorem rotZ_one_zero (θ : ℝ) : rotZ θ 1 0 = 0 := by simp [rotZ]
@[simp, grind =] theorem rotZ_one_one (θ : ℝ) :
    rotZ θ 1 1 = (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by simp [rotZ]

/-- Diagonal exponential matrix representation of $R_Z(\theta)$. -/
theorem rotZ_eq_of (θ : ℝ) :
    rotZ θ = Matrix.of fun
      | 0, 0 => Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, rotZ_zero_zero, of_apply]
    have h1 : -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, rotZ_one_one, of_apply]
    have h1 : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

@[simp, grind =] theorem rotX_zero : rotX 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem rotY_zero : rotY 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem rotZ_zero : rotZ 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle additivity for $R_Y$: $R_Y(\theta_1) R_Y(\theta_2) = R_Y(\theta_1 + \theta_2)$. -/
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY θ₁ * rotY θ₂ = rotY (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, Real.cos_add, Real.sin_add] <;> ring

/-- Angle additivity for $R_Z$: $R_Z(\theta_1) R_Z(\theta_2) = R_Z(\theta_1 + \theta_2)$. -/
theorem rotZ_add (θ₁ θ₂ : ℝ) : rotZ θ₁ * rotZ θ₂ = rotZ (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, Real.cos_add, Real.sin_add,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq
  · linear_combination (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq

/-- Angle additivity for $R_X$: $R_X(\theta_1) R_X(\theta_2) = R_X(\theta_1 + \theta_2)$. -/
theorem rotX_add (θ₁ θ₂ : ℝ) : rotX θ₁ * rotX θ₂ = rotX (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, Real.cos_add, Real.sin_add,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq
  · ring
  · ring
  · linear_combination (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq

/-- The conjugate transpose of $R_Y(\theta)$ is $R_Y(-\theta)$. -/
theorem rotY_conjTranspose (θ : ℝ) : (rotY θ)ᴴ = rotY (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The conjugate transpose of $R_Z(\theta)$ is $R_Z(-\theta)$. -/
theorem rotZ_conjTranspose (θ : ℝ) : (rotZ θ)ᴴ = rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [neg_div, sub_eq_add_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The conjugate transpose of $R_X(\theta)$ is $R_X(-\theta)$. -/
theorem rotX_conjTranspose (θ : ℝ) : (rotX θ)ᴴ = rotX (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Unitarity of $R_Y(\theta)$: $R_Y(\theta) R_Y(\theta)^\dagger = I$. -/
@[simp, grind =] theorem rotY_mul_conjTranspose (θ : ℝ) : rotY θ * (rotY θ)ᴴ = 1 := by
  rw [rotY_conjTranspose, rotY_add, add_neg_cancel, rotY_zero]
/-- Unitarity of $R_Y(\theta)$: $R_Y(\theta)^\dagger R_Y(\theta) = I$. -/
@[simp, grind =] theorem conjTranspose_mul_rotY (θ : ℝ) : (rotY θ)ᴴ * rotY θ = 1 := by
  rw [rotY_conjTranspose, rotY_add, neg_add_cancel, rotY_zero]
/-- Unitarity of $R_Z(\theta)$: $R_Z(\theta) R_Z(\theta)^\dagger = I$. -/
@[simp, grind =] theorem rotZ_mul_conjTranspose (θ : ℝ) : rotZ θ * (rotZ θ)ᴴ = 1 := by
  rw [rotZ_conjTranspose, rotZ_add, add_neg_cancel, rotZ_zero]
/-- Unitarity of $R_Z(\theta)$: $R_Z(\theta)^\dagger R_Z(\theta) = I$. -/
@[simp, grind =] theorem conjTranspose_mul_rotZ (θ : ℝ) : (rotZ θ)ᴴ * rotZ θ = 1 := by
  rw [rotZ_conjTranspose, rotZ_add, neg_add_cancel, rotZ_zero]
/-- Unitarity of $R_X(\theta)$: $R_X(\theta) R_X(\theta)^\dagger = I$. -/
@[simp, grind =] theorem rotX_mul_conjTranspose (θ : ℝ) : rotX θ * (rotX θ)ᴴ = 1 := by
  rw [rotX_conjTranspose, rotX_add, add_neg_cancel, rotX_zero]
/-- Unitarity of $R_X(\theta)$: $R_X(\theta)^\dagger R_X(\theta) = I$. -/
@[simp, grind =] theorem conjTranspose_mul_rotX (θ : ℝ) : (rotX θ)ᴴ * rotX θ = 1 := by
  rw [rotX_conjTranspose, rotX_add, neg_add_cancel, rotX_zero]

/-- The Euler-angle single-qubit gate
$U3(\theta_1, \theta_2, \theta_3) = R_Z(\theta_3) R_Y(\theta_2) R_Z(\theta_1)$. -/
noncomputable def gateU3 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotZ θ₃ * rotY θ₂ * rotZ θ₁

theorem gateU3_def (θ₁ θ₂ θ₃ : ℝ) :
    gateU3 θ₁ θ₂ θ₃ = rotZ θ₃ * rotY θ₂ * rotZ θ₁ := by rfl

theorem gateU3_conjTranspose (θ₁ θ₂ θ₃ : ℝ) :
    (gateU3 θ₁ θ₂ θ₃)ᴴ = rotZ (-θ₁) * rotY (-θ₂) * rotZ (-θ₃) := by
  simp [gateU3, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    rotZ_conjTranspose, rotY_conjTranspose]

/-- Unitarity of $U3(\theta_1, \theta_2, \theta_3)$:
$U3(\theta_1, \theta_2, \theta_3) U3(\theta_1, \theta_2, \theta_3)^\dagger = I$. -/
@[simp, grind =] theorem gateU3_mul_conjTranspose (θ₁ θ₂ θ₃ : ℝ) :
    gateU3 θ₁ θ₂ θ₃ * (gateU3 θ₁ θ₂ θ₃)ᴴ = 1 := by
  have h :
      gateU3 θ₁ θ₂ θ₃ * (gateU3 θ₁ θ₂ θ₃)ᴴ =
        rotZ θ₃ * (rotY θ₂ * (rotZ θ₁ * (rotZ θ₁)ᴴ) * (rotY θ₂)ᴴ) * (rotZ θ₃)ᴴ := by
    rw [gateU3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; noncomm_ring
  rw [h, rotZ_mul_conjTranspose, mul_one, rotY_mul_conjTranspose, mul_one, rotZ_mul_conjTranspose]

/-- Unitarity of $U3(\theta_1, \theta_2, \theta_3)$:
$U3(\theta_1, \theta_2, \theta_3)^\dagger U3(\theta_1, \theta_2, \theta_3) = I$. -/
@[simp, grind =] theorem conjTranspose_mul_gateU3 (θ₁ θ₂ θ₃ : ℝ) :
    (gateU3 θ₁ θ₂ θ₃)ᴴ * gateU3 θ₁ θ₂ θ₃ = 1 := by
  have h :
      (gateU3 θ₁ θ₂ θ₃)ᴴ * gateU3 θ₁ θ₂ θ₃ =
        (rotZ θ₁)ᴴ * ((rotY θ₂)ᴴ * ((rotZ θ₃)ᴴ * rotZ θ₃) * rotY θ₂) * rotZ θ₁ := by
    rw [gateU3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; noncomm_ring
  rw [h, conjTranspose_mul_rotZ, mul_one, conjTranspose_mul_rotY, mul_one, conjTranspose_mul_rotZ]

/-- Conjugation of $I$ by $R_Z(\theta)$ fixes $I$. -/
@[simp, grind =] theorem rotZ_mul_pauliI_mul_conjTranspose (θ : ℝ) :
    rotZ θ * pauliI * (rotZ θ)ᴴ = pauliI := by
  rw [mul_pauliI, rotZ_mul_conjTranspose, pauliI_eq_one]

/-- Conjugation of $Z$ by $R_Z(\theta)$ fixes $Z$. -/
@[simp, grind =] theorem rotZ_mul_pauliZ_mul_conjTranspose (θ : ℝ) :
    rotZ θ * pauliZ * (rotZ θ)ᴴ = pauliZ := by
  have h1 := cos_half_sq_add_sin_half_sq θ
  rw [rotZ_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination h1 - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination -h1 + (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Conjugation of $X$ by $R_Z(\theta)$:
$R_Z(\theta) X R_Z(\theta)^\dagger = \cos(\theta) X + \sin(\theta) Y$. -/
theorem rotZ_mul_pauliX_mul_conjTranspose (θ : ℝ) :
    rotZ θ * pauliX * (rotZ θ)ᴴ =
      (Real.cos θ : ℂ) • pauliX + (Real.sin θ : ℂ) • pauliY := by
  have hc := cos_half_sq_sub_sin_half_sq θ
  have hs := two_mul_sin_half_mul_cos_half θ
  rw [rotZ_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hc - Complex.I * hs + (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination hc + Complex.I * hs + (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Conjugation of $Y$ by $R_Z(\theta)$:
$R_Z(\theta) Y R_Z(\theta)^\dagger = -\sin(\theta) X + \cos(\theta) Y$. -/
theorem rotZ_mul_pauliY_mul_conjTranspose (θ : ℝ) :
    rotZ θ * pauliY * (rotZ θ)ᴴ =
      -(Real.sin θ : ℂ) • pauliX + (Real.cos θ : ℂ) • pauliY := by
  have hc := cos_half_sq_sub_sin_half_sq θ
  have hs := two_mul_sin_half_mul_cos_half θ
  rw [rotZ_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination -Complex.I * hc - hs +
      (2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) -
        Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2) * Complex.I_sq
  · linear_combination Complex.I * hc - hs +
      (2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
        Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2) * Complex.I_sq

/-- Conjugation of $I$ by $R_Y(\theta)$ fixes $I$. -/
@[simp, grind =] theorem rotY_mul_pauliI_mul_conjTranspose (θ : ℝ) :
    rotY θ * pauliI * (rotY θ)ᴴ = pauliI := by
  rw [mul_pauliI, rotY_mul_conjTranspose, pauliI_eq_one]

/-- Conjugation of $Z$ by $R_Y(\theta)$:
$R_Y(\theta) Z R_Y(\theta)^\dagger = \cos(\theta) Z + \sin(\theta) X$. -/
theorem rotY_mul_pauliZ_mul_conjTranspose (θ : ℝ) :
    rotY θ * pauliZ * (rotY θ)ᴴ =
      (Real.cos θ : ℂ) • pauliZ + (Real.sin θ : ℂ) • pauliX := by
  have hc := cos_half_sq_sub_sin_half_sq θ
  have hs := two_mul_sin_half_mul_cos_half θ
  rw [rotY_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hc
  · linear_combination hs
  · linear_combination hs
  · linear_combination -hc

/-- Conjugation of $X$ by $R_Y(\theta)$:
$R_Y(\theta) X R_Y(\theta)^\dagger = -\sin(\theta) Z + \cos(\theta) X$. -/
theorem rotY_mul_pauliX_mul_conjTranspose (θ : ℝ) :
    rotY θ * pauliX * (rotY θ)ᴴ =
      -(Real.sin θ : ℂ) • pauliZ + (Real.cos θ : ℂ) • pauliX := by
  have hc := cos_half_sq_sub_sin_half_sq θ
  have hs := two_mul_sin_half_mul_cos_half θ
  rw [rotY_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination -hs
  · linear_combination hc
  · linear_combination hc
  · linear_combination hs

/-- Conjugation of $Y$ by $R_Y(\theta)$ fixes $Y$. -/
@[simp, grind =] theorem rotY_mul_pauliY_mul_conjTranspose (θ : ℝ) :
    rotY θ * pauliY * (rotY θ)ᴴ = pauliY := by
  have h1 := cos_half_sq_add_sin_half_sq θ
  rw [rotY_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · ring
  · linear_combination -Complex.I * h1
  · linear_combination Complex.I * h1
  · ring

/-! ### Single-Qubit Computational Basis States -/

/-- The single-qubit computational zero pure state density matrix
$|0\rangle\langle 0| = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$. -/
def singleZeroState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

theorem singleZeroState_def :
    singleZeroState = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem singleZeroState_apply (i j : Fin 2) :
    singleZeroState i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- Pauli basis decomposition of $|0\rangle\langle 0| = \frac{1}{2}(I + Z)$. -/
theorem singleZeroState_eq_pauli :
    singleZeroState = ((1 / 2 : ℝ) : ℂ) • (pauliI + pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

@[simp, grind =] theorem singleZeroState_conjTranspose : singleZeroStateᴴ = singleZeroState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit computational one pure state density matrix
$|1\rangle\langle 1| = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$. -/
def singleOneState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

theorem singleOneState_def :
    singleOneState = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem singleOneState_apply (i j : Fin 2) :
    singleOneState i j = if i = 1 ∧ j = 1 then 1 else 0 := by rfl

/-- Pauli basis decomposition of $|1\rangle\langle 1| = \frac{1}{2}(I - Z)$. -/
theorem singleOneState_eq_pauli :
    singleOneState = ((1 / 2 : ℝ) : ℂ) • (pauliI - pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

@[simp, grind =] theorem singleOneState_conjTranspose : singleOneStateᴴ = singleOneState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem singleZeroState_add_singleOneState :
    singleZeroState + singleOneState = pauliI := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem singleZeroState_sub_singleOneState :
    singleZeroState - singleOneState = pauliZ := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem singleZeroState_mul_self :
    singleZeroState * singleZeroState = singleZeroState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
@[simp, grind =] theorem singleOneState_mul_self :
    singleOneState * singleOneState = singleOneState := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
@[simp, grind =] theorem singleZeroState_mul_singleOneState :
    singleZeroState * singleOneState = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
@[simp, grind =] theorem singleOneState_mul_singleZeroState :
    singleOneState * singleZeroState = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The single-qubit state $|0\rangle\langle 0|$ is positive semidefinite. -/
theorem posSemidef_singleZeroState : singleZeroState.PosSemidef := by
  have h : singleZeroState = singleZeroStateᴴ * singleZeroState := by
    rw [singleZeroState_conjTranspose, singleZeroState_mul_self]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self singleZeroState

/-- The trace of `singleZeroState` is $1$. -/
@[simp, grind =] theorem trace_singleZeroState : singleZeroState.trace = 1 := by
  simp [Matrix.trace]

/-- `singleZeroState` is a valid quantum density matrix. -/
theorem isDensityMatrix_singleZeroState : singleZeroState.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_singleZeroState, trace_singleZeroState⟩

@[simp, grind =] theorem rotZ_singleZeroState_conjTranspose (θ : ℝ) :
    rotZ θ * singleZeroState * (rotZ θ)ᴴ = singleZeroState := by
  rw [singleZeroState_eq_pauli]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    rotZ_mul_pauliI_mul_conjTranspose, rotZ_mul_pauliZ_mul_conjTranspose]

/-- Pauli decomposition of a single-qubit state $|0\rangle\langle 0|$ evolved under $R_Y(\theta)$:
$R_Y(\theta) |0\rangle\langle 0| R_Y(\theta)^\dagger =
\frac{1}{2}(I + \cos(\theta) Z + \sin(\theta) X)$. -/
theorem rotY_singleZeroState_conjTranspose (θ : ℝ) :
    rotY θ * singleZeroState * (rotY θ)ᴴ =
      ((1 / 2 : ℝ) : ℂ) •
        (pauliI + (Real.cos θ : ℂ) • pauliZ + (Real.sin θ : ℂ) • pauliX) := by
  rw [singleZeroState_eq_pauli]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    rotY_mul_pauliI_mul_conjTranspose, rotY_mul_pauliZ_mul_conjTranspose, add_assoc]

/-- Pauli decomposition of a single-qubit state $|0\rangle\langle 0|$ evolved under
$U3(\theta_1, \theta_2, \theta_3) = R_Z(\theta_3) R_Y(\theta_2) R_Z(\theta_1)$:
$U3(\theta_1, \theta_2, \theta_3) |0\rangle\langle 0| U3(\theta_1, \theta_2, \theta_3)^\dagger =
\frac{1}{2}(I + \cos(\theta_2) Z + \sin(\theta_2) \cos(\theta_3) X +
\sin(\theta_2) \sin(\theta_3) Y)$. -/
theorem gateU3_singleZeroState_conjTranspose (θ₁ θ₂ θ₃ : ℝ) :
    gateU3 θ₁ θ₂ θ₃ * singleZeroState * (gateU3 θ₁ θ₂ θ₃)ᴴ =
      ((1 / 2 : ℝ) : ℂ) •
        (pauliI + (Real.cos θ₂ : ℂ) • pauliZ +
          (Real.sin θ₂ * Real.cos θ₃ : ℂ) • pauliX +
          (Real.sin θ₂ * Real.sin θ₃ : ℂ) • pauliY) := by
  have h1 :
      gateU3 θ₁ θ₂ θ₃ * singleZeroState * (gateU3 θ₁ θ₂ θ₃)ᴴ =
        rotZ θ₃ * (rotY θ₂ * (rotZ θ₁ * singleZeroState * (rotZ θ₁)ᴴ) * (rotY θ₂)ᴴ) *
          (rotZ θ₃)ᴴ := by
    rw [gateU3_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; noncomm_ring
  rw [h1, rotZ_singleZeroState_conjTranspose, rotY_singleZeroState_conjTranspose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    rotZ_mul_pauliI_mul_conjTranspose, rotZ_mul_pauliZ_mul_conjTranspose,
    rotZ_mul_pauliX_mul_conjTranspose, smul_add, smul_smul, add_assoc]
  push_cast; rw [mul_assoc, mul_assoc]

/-! ### Multi-Qubit States, Tensor Products, Pauli Strings, and Maximally Mixed State -/

/-- The computational basis index type of an $n$-qubit register, represented as bitstrings
`Fin n → Fin 2`. -/
abbrev QubitIndex (n : ℕ) : Type := Fin n → Fin 2

/-- The dimension of the $n$-qubit Hilbert space indexed by `QubitIndex n` is $2^n$. -/
theorem card_qubitIndex (n : ℕ) : Fintype.card (QubitIndex n) = 2 ^ n := by simp

/-- The $n$-fold tensor product of `pauliI` via `Matrix.piKronecker` is the $n$-qubit identity
matrix. -/
@[simp, grind =] theorem piKronecker_pauliI (n : ℕ) :
    Matrix.piKronecker (fun _ : Fin n ↦ pauliI) = 1 := by
  simp only [pauliI_eq_one, Matrix.piKronecker_one]

/-- The $n$-fold Kronecker product of single-qubit density matrices is an $n$-qubit density matrix.
-/
theorem isDensityMatrix_piKronecker {n : ℕ} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ j : Fin n, (A j).IsDensityMatrix) :
    (Matrix.piKronecker A).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.piKronecker (fun j ↦ (hA j).posSemidef), ?_⟩
  rw [Matrix.trace_piKronecker]
  exact Finset.prod_eq_one fun j _ ↦ (hA j).trace

/-- The $n$-qubit computational zero state vector $|0\rangle^{\otimes n}$, equal to $1$ on the
all-zero bitstring and $0$ on all other computational basis bitstrings. -/
def zeroKet (n : ℕ) : QubitIndex n → ℂ := fun r ↦ if r = (fun _ ↦ 0) then 1 else 0

theorem zeroKet_def (n : ℕ) : zeroKet n = fun r ↦ if r = (fun _ ↦ 0) then 1 else 0 := by rfl
@[simp, grind =] theorem zeroKet_apply (n : ℕ) (r : QubitIndex n) :
    zeroKet n r = if r = (fun _ ↦ 0) then 1 else 0 := by rfl

/-- The rank-one density matrix $|\psi\rangle\langle\psi|$ associated with a state vector $\psi$. -/
def pureState {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)

theorem pureState_def {ι : Type*} (ψ : ι → ℂ) :
    pureState ψ = Matrix.vecMulVec ψ (star ψ) := by rfl
@[simp, grind =] theorem pureState_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureState ψ i j = ψ i * star (ψ j) := by rfl

/-- The $n$-qubit initial pure state density matrix
$(|0\rangle\langle 0|)^{\otimes n} = |0\rangle^{\otimes n}\langle 0|^{\otimes n}$. -/
def zeroState (n : ℕ) : Matrix (QubitIndex n) (QubitIndex n) ℂ := pureState (zeroKet n)

theorem zeroState_def (n : ℕ) : zeroState n = pureState (zeroKet n) := by rfl
@[simp, grind =] theorem zeroState_apply (n : ℕ) (r c : QubitIndex n) :
    zeroState n r c = if r = (fun _ ↦ 0) ∧ c = (fun _ ↦ 0) then 1 else 0 := by
  simp only [zeroState, pureState_apply, zeroKet_apply]
  by_cases hr : r = (fun _ ↦ 0) <;> by_cases hc : c = (fun _ ↦ 0) <;> simp [hr, hc]

/-- The $n$-qubit initial state `zeroState n` factors as the $n$-fold Kronecker product
`Matrix.piKronecker` of `singleZeroState`. -/
theorem zeroState_eq_piKronecker (n : ℕ) :
    zeroState n = Matrix.piKronecker (fun _ : Fin n ↦ singleZeroState) := by
  ext r c
  rw [zeroState_apply, Matrix.piKronecker_apply]
  by_cases h : r = (fun _ ↦ 0) ∧ c = (fun _ ↦ 0)
  · rcases h with ⟨hr, hc⟩; subst hr hc; simp
  · simp only [h, ↓reduceIte]
    have hnot : ¬ ∀ j : Fin n, r j = 0 ∧ c j = 0 := by
      intro hall; exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    have hrc : ¬ (r j = 0 ∧ c j = 0) := fun ⟨hrj, hcj⟩ ↦ hj hrj hcj
    simp [singleZeroState_apply, hrc]

/-- `zeroState n` is a valid quantum density matrix. -/
theorem isDensityMatrix_zeroState (n : ℕ) : (zeroState n).IsDensityMatrix := by
  rw [zeroState_eq_piKronecker]
  exact isDensityMatrix_piKronecker (fun _ ↦ isDensityMatrix_singleZeroState)

/-- The $n$-qubit maximally mixed state $\mathbbm{1} = \frac{1}{2^n} I$. -/
noncomputable def maxMixedState (n : ℕ) : Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  ((2 ^ n : ℝ)⁻¹) • (1 : Matrix (QubitIndex n) (QubitIndex n) ℂ)

theorem maxMixedState_def (n : ℕ) :
    maxMixedState n =
      ((2 ^ n : ℝ)⁻¹) • (1 : Matrix (QubitIndex n) (QubitIndex n) ℂ) := by rfl

/-- `maxMixedState n` coincides with the canonical maximally mixed state
`(Fintype.card (QubitIndex n) : ℝ)⁻¹ • 1`. -/
theorem maxMixedState_eq_inv_card_smul_one (n : ℕ) :
    maxMixedState n =
      ((Fintype.card (QubitIndex n) : ℝ)⁻¹ • (1 : Matrix (QubitIndex n) (QubitIndex n) ℂ)) := by
  rw [maxMixedState_def, card_qubitIndex, Nat.cast_pow, Nat.cast_ofNat]

/-- The maximally mixed state `maxMixedState n` is positive definite. -/
theorem posDef_maxMixedState (n : ℕ) : (maxMixedState n).PosDef := by
  rw [maxMixedState_eq_inv_card_smul_one]
  exact Matrix.posDef_inv_card_smul_one

/-- The maximally mixed state `maxMixedState n` is a valid quantum density matrix. -/
theorem isDensityMatrix_maxMixedState (n : ℕ) : (maxMixedState n).IsDensityMatrix := by
  rw [maxMixedState_eq_inv_card_smul_one]
  exact Matrix.isDensityMatrix_inv_card_smul_one

@[simp, grind =] theorem maxMixedState_trace (n : ℕ) : (maxMixedState n).trace = 1 :=
  (isDensityMatrix_maxMixedState n).trace

@[simp, grind =] theorem maxMixedState_conjTranspose (n : ℕ) :
    (maxMixedState n)ᴴ = maxMixedState n :=
  (isDensityMatrix_maxMixedState n).isHermitian

/-- Unitary evolution of a density matrix $\rho$ under a quantum gate or circuit $U$:
$\rho \mapsto U \rho U^\dagger$. -/
def evolveState {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * ρ * Uᴴ

theorem evolveState_def {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) :
    evolveState U ρ = U * ρ * Uᴴ := by rfl
@[simp, grind =] theorem evolveState_apply {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ)
    (i j : ι) : evolveState U ρ i j = (U * ρ * Uᴴ) i j := by rfl

/-- Unitary evolution `evolveState U ρ` preserves `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_evolveState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hρ : ρ.IsDensityMatrix) :
    (evolveState U ρ).IsDensityMatrix :=
  hρ.conj_of_conjTranspose_mul_self hU

/-- Expectation value $\langle H \rangle_\rho = \mathrm{Re}\,\mathrm{Tr}(H \rho)$ of an observable
$H$ in a quantum state $\rho$. -/
def observableExpectation {ι : Type*} [Fintype ι] (H ρ : Matrix ι ι ℂ) : ℝ := (H * ρ).trace.re

theorem observableExpectation_def {ι : Type*} [Fintype ι] (H ρ : Matrix ι ι ℂ) :
    observableExpectation H ρ = (H * ρ).trace.re := by rfl

/-- The $n$-qubit Pauli string $P_\alpha = \bigotimes_{j=0}^{n-1} P_{\alpha_j}$ indexed by
$\alpha \in \{0, 1, 2, 3\}^n$. -/
def pauliString {n : ℕ} (α : Fin n → Fin 4) : Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  Matrix.piKronecker (fun j ↦ pauliBasis (α j))

theorem pauliString_def {n : ℕ} (α : Fin n → Fin 4) :
    pauliString α = Matrix.piKronecker (fun j ↦ pauliBasis (α j)) := by rfl
@[simp, grind =] theorem pauliString_apply {n : ℕ} (α : Fin n → Fin 4) (r c : QubitIndex n) :
    pauliString α r c = ∏ j : Fin n, pauliBasis (α j) (r j) (c j) := by
  rw [pauliString_def, Matrix.piKronecker_apply]

/-- The all-zero Pauli multi-index $0^n \in \{0, 1, 2, 3\}^n$ corresponding to $I^{\otimes n}$. -/
def pauliZero (n : ℕ) : Fin n → Fin 4 := fun _ ↦ 0

theorem pauliZero_def (n : ℕ) : pauliZero n = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem pauliZero_apply (n : ℕ) (j : Fin n) : pauliZero n j = 0 := by rfl

/-- The Pauli string indexed by `pauliZero n` is the $n$-qubit identity matrix $I^{\otimes n}$. -/
@[simp, grind =] theorem pauliString_zero (n : ℕ) : pauliString (pauliZero n) = 1 := by
  simp [pauliString_def, pauliZero_def]
@[simp, grind =] theorem pauliString_conjTranspose {n : ℕ} (α : Fin n → Fin 4) :
    (pauliString α)ᴴ = pauliString α := by simp [pauliString_def]
/-- Every $n$-qubit Pauli string is Hermitian. -/
theorem isHermitian_pauliString {n : ℕ} (α : Fin n → Fin 4) :
    (pauliString α).IsHermitian := pauliString_conjTranspose α
/-- Every $n$-qubit Pauli string is involutive: $P_\alpha^2 = I^{\otimes n}$. -/
@[simp, grind =] theorem pauliString_mul_self {n : ℕ} (α : Fin n → Fin 4) :
    pauliString α * pauliString α = 1 := by simp [pauliString_def, Matrix.piKronecker_mul]

/-- Trace of a single $n$-qubit Pauli string: $2^n$ for $I^{\otimes n}$ and $0$ otherwise. -/
@[simp, grind =] theorem trace_pauliString {n : ℕ} (α : Fin n → Fin 4) :
    (pauliString α).trace = if α = pauliZero n then (2 : ℂ) ^ n else 0 := by
  rw [pauliString_def, Matrix.trace_piKronecker]
  by_cases h : α = pauliZero n
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin n, α j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Trace orthogonality of $n$-qubit Pauli strings:
$\mathrm{Tr}(P_\alpha P_\beta) = 2^n \delta_{\alpha, \beta}$. -/
@[simp, grind =] theorem trace_pauliString_mul {n : ℕ} (α β : Fin n → Fin 4) :
    (pauliString α * pauliString β).trace = if α = β then (2 : ℂ) ^ n else 0 := by
  rw [pauliString_def, pauliString_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  by_cases h : α = β
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [trace_pauliBasis_mul, hj])

/-- Linear combination $\sum_{\alpha \in \{0,1,2,3\}^n} \pi_\alpha P_\alpha$ of $n$-qubit Pauli
strings with real coefficients $\pi : (\mathrm{Fin}\,n \to \mathrm{Fin}\,4) \to \mathbb{R}$. -/
noncomputable def pauliExpand {n : ℕ} (π : (Fin n → Fin 4) → ℝ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  ∑ α : Fin n → Fin 4, (π α : ℂ) • pauliString α

theorem pauliExpand_def {n : ℕ} (π : (Fin n → Fin 4) → ℝ) :
    pauliExpand π = ∑ α : Fin n → Fin 4, (π α : ℂ) • pauliString α := by rfl

@[simp, grind =] theorem pauliExpand_conjTranspose {n : ℕ} (π : (Fin n → Fin 4) → ℝ) :
    (pauliExpand π)ᴴ = pauliExpand π := by
  simp [pauliExpand_def, conjTranspose_sum, conjTranspose_smul]

theorem isHermitian_pauliExpand {n : ℕ} (π : (Fin n → Fin 4) → ℝ) :
    (pauliExpand π).IsHermitian := pauliExpand_conjTranspose π

/-- Trace of a Pauli expansion equals $2^n \pi_{0^n}$. -/
@[simp, grind =] theorem trace_pauliExpand {n : ℕ} (π : (Fin n → Fin 4) → ℝ) :
    (pauliExpand π).trace = (2 : ℂ) ^ n * (π (pauliZero n) : ℂ) := by
  simp [pauliExpand_def, trace_sum, trace_smul, mul_comm]

/-- Trace of `pauliExpand π * pauliString β` extracts the `β`-th Pauli coefficient scaled by
$2^n$. -/
@[simp, grind =] theorem trace_pauliExpand_mul_pauliString {n : ℕ}
    (π : (Fin n → Fin 4) → ℝ) (β : Fin n → Fin 4) :
    (pauliExpand π * pauliString β).trace = (2 : ℂ) ^ n * (π β : ℂ) := by
  simp [pauliExpand_def, Finset.sum_mul, trace_sum, trace_smul, mul_comm]

/-- Parseval's identity for $n$-qubit Pauli expansions:
$\mathrm{Re}\,\mathrm{Tr}\!\left(\left(\sum_\alpha \pi_\alpha P_\alpha\right)^2\right) =
2^n \sum_\alpha \pi_\alpha^2$. -/
theorem trace_pauliExpand_sq {n : ℕ} (π : (Fin n → Fin 4) → ℝ) :
    ((pauliExpand π * pauliExpand π).trace).re =
      (2 : ℝ) ^ n * ∑ α : Fin n → Fin 4, (π α) ^ 2 := by
  have htrace :
      (pauliExpand π * pauliExpand π).trace =
        ((2 : ℝ) ^ n * ∑ α : Fin n → Fin 4, (π α) ^ 2 : ℝ) := by
    simp only [pauliExpand_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_sum, trace_smul, trace_pauliString_mul, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast; refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [htrace, Complex.ofReal_re]

/-! ### Petz-Rényi Quantum Divergence -/

/-- Base-2 logarithm $\log_2 x$. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

theorem log2_def (x : ℝ) : log2 x = Real.logb 2 x := by rfl
@[simp, grind =] theorem log2_one : log2 1 = 0 := Real.logb_one
@[simp, grind =] theorem log2_two : log2 2 = 1 := by rw [log2_def, Real.logb_self_eq_one one_lt_two]

theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := Real.logb_mul hx hy

theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y := Real.logb_le_logb_of_le one_lt_two hx hxy

/-- The Petz-Rényi $2$-divergence
$D_2(\rho \| \sigma) = \log_2 \mathrm{Re}\,\mathrm{Tr}(\rho^2 \sigma^{-1})$. -/
noncomputable def petzRenyiD2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ := log2 ((ρ * ρ * σ⁻¹).trace).re

theorem petzRenyiD2_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : petzRenyiD2 ρ σ = log2 ((ρ * ρ * σ⁻¹).trace).re := by rfl

/-- The general order-$\alpha$ Petz-Rényi quantum divergence
$D_\alpha(\rho \| \sigma) = \frac{1}{\alpha - 1} \log_2 \mathrm{Re}\,\mathrm{Tr}(\rho^\alpha
\sigma^{1 - \alpha})$, defined via the Hermitian continuous functional calculus `cfc`. -/
noncomputable def petzRenyiDα {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (1 / (α - 1)) *
    log2 ((cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).trace).re

theorem petzRenyiDα_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (ρ σ : Matrix ι ι ℂ) :
    petzRenyiDα α ρ σ =
      (1 / (α - 1)) *
        log2 ((cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).trace).re := by rfl

/-- The matrix inverse of the $n$-qubit maximally mixed state $\mathbbm{1} = \frac{1}{2^n} I$ is
$2^n I$. -/
@[simp, grind =] theorem maxMixedState_inv (n : ℕ) :
    (maxMixedState n)⁻¹ =
      (((2 : ℝ) ^ n : ℝ) : ℂ) • (1 : Matrix (QubitIndex n) (QubitIndex n) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [maxMixedState_def, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    ← IsScalarTower.algebraMap_smul ℂ ((2 : ℝ) ^ n)⁻¹, smul_smul, Complex.coe_algebraMap]
  have h2 : (((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ n : ℝ) : ℂ)) = 1 := by
    exact_mod_cast inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0)
  rw [h2, one_smul]

/-- The Petz-Rényi $2$-divergence of an $n$-qubit state $\rho$ with respect to the maximally mixed
state $\mathbbm{1} = I / 2^n$ simplifies to
$D_2(\rho \| \mathbbm{1}) = \log_2(2^n \mathrm{Re}\,\mathrm{Tr}(\rho^2))$. -/
theorem petzRenyiD2_maxMixedState {n : ℕ}
    (ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    petzRenyiD2 ρ (maxMixedState n) = log2 ((2 : ℝ) ^ n * ((ρ * ρ).trace).re) := by
  rw [petzRenyiD2_def, maxMixedState_inv]
  have h :
      ((ρ * ρ * ((((2 : ℝ) ^ n : ℝ) : ℂ) • 1)).trace).re =
        (2 : ℝ) ^ n * ((ρ * ρ).trace).re := by
    rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [h]

/-- For an $n$-qubit state $\rho = \sum_\alpha \pi_\alpha P_\alpha$ expanded in the $n$-qubit Pauli
basis with real coefficients $\pi$, the Petz-Rényi $2$-divergence with respect to the maximally
mixed state $\mathbbm{1} = I / 2^n$ is
$D_2(\rho \| \mathbbm{1}) = \log_2\!\left(4^n \sum_\alpha \pi_\alpha^2\right)$. -/
theorem petzRenyiD2_pauliExpand_maxMixedState {n : ℕ}
    (π : (Fin n → Fin 4) → ℝ) :
    petzRenyiD2 (pauliExpand π) (maxMixedState n) =
      log2 ((4 : ℝ) ^ n * ∑ α : Fin n → Fin 4, (π α) ^ 2) := by
  rw [petzRenyiD2_maxMixedState, trace_pauliExpand_sq, ← mul_assoc]
  have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [h4]

end Papers.arxiv_2206_08273
