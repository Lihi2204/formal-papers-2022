module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Fourier-Based Quantum Signal Processing

This module defines the fundamental single-qubit gates, Pauli exponentials, Hermitian functional
calculus, real-time evolution Hamiltonian oracles (Definition 1, `def:real_t_or`), block
encodings (Definition 2, `def:block_enc`), finite complex/real Fourier series, and parameterized
QSP rotation sequences from Thais de Lima Silva, Lucas Borges, and Leandro Aolita,
*Fourier-based quantum signal processing* (`arXiv:2206.02826`).

## Main definitions

- `Papers.arxiv_2206_02826.pauliX`, `pauliY`, `pauliZ`: single-qubit Pauli matrices via
  `TauCeti.pauli`.
- `Papers.arxiv_2206_02826.expPauliX`, `expPauliY`, `expPauliZ`: Pauli rotation unitaries
  defined via `NormedSpace.exp` with closed-form matrix evaluations.
- `Papers.arxiv_2206_02826.hermitianFunc`: spectral functional calculus
  $f[H] = \sum_\lambda f(\lambda) |\lambda\rangle\langle\lambda|$ for Hermitian matrices.
- `Papers.arxiv_2206_02826.realTimeOracle`: controlled-$e^{-itH}$ oracle
  (Definition 1, `def:real_t_or`).
- `Papers.arxiv_2206_02826.IsBlockEncoding`, `IsBlockEncodingAt`, `IsPerfectBlockEncodingAt`:
  $(\varepsilon, \alpha)$-block-encodings with spectral norm (Definition 2, `def:block_enc`).
- `Papers.arxiv_2206_02826.fourierSeries`: truncated complex Fourier series
  $\tilde{g}_q(x) = \sum_{m=-q/2}^{q/2} c_m e^{imx}$.
- `Papers.arxiv_2206_02826.PulseParams`, `qspGate`, `qspSeq`: single-qubit QSP gate
  $R(x, \omega, \boldsymbol{\xi})$ and product
  $\mathcal{R}(x, \boldsymbol{\omega}, \boldsymbol{\Phi})$.
-/

public section

namespace Papers.arxiv_2206_02826

open scoped Matrix ComplexOrder Kronecker

/-! ### Pauli matrices, projectors, and Hadamard gate -/

/-- The Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ via `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli $Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ via `TauCeti.pauli`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli $Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ via `TauCeti.pauli`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Rank-one projector $|0\rangle\langle 0|$ on a single qubit (`Fin 2`). -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Rank-one projector $|1\rangle\langle 1|$ on a single qubit (`Fin 2`). -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- The single-qubit Hadamard gate $M = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$ used in Appendix A (`app:proofFourier`). -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    ((Real.sqrt 2 : ℂ)⁻¹) * (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1)

theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by
  unfold pauliX
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem pauliY_apply (i j : Fin 2) :
    pauliY i j =
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 := by
  unfold pauliY
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  unfold pauliZ
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem proj0_apply (i j : Fin 2) :
    proj0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  unfold proj0; rfl

theorem proj1_apply (i j : Fin 2) :
    proj1 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  unfold proj1; rfl

theorem hadamardGate_apply (i j : Fin 2) :
    hadamardGate i j =
      ((Real.sqrt 2 : ℂ)⁻¹) * (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1) := by
  unfold hadamardGate; rfl

theorem pauliX_isHermitian : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli ![1, 0, 0]

theorem pauliY_isHermitian : pauliY.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 1, 0]

theorem pauliZ_isHermitian : pauliZ.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 0, 1]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  unfold pauliX
  rw [TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  unfold pauliY
  rw [TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  unfold pauliZ
  rw [TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem proj0_add_proj1 : proj0 + proj1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj0_apply, proj1_apply]

theorem proj0_mul_proj0 : proj0 * proj0 = proj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, proj0_apply]

theorem proj1_mul_proj1 : proj1 * proj1 = proj1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, proj1_apply]

theorem proj0_mul_proj1 : proj0 * proj1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, proj0_apply, proj1_apply]

theorem proj1_mul_proj0 : proj1 * proj0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, proj0_apply, proj1_apply]

theorem proj0_conjTranspose : proj0ᴴ = proj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj0_apply]

theorem proj1_conjTranspose : proj1ᴴ = proj1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj1_apply]

theorem hadamardGate_conjTranspose : hadamardGateᴴ = hadamardGate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardGate_apply]

theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardGate_apply, Matrix.one_apply] <;>
    norm_num <;>
    ring_nf <;>
    rw [hsq] <;>
    norm_num

theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardGate_conjTranspose]
  exact hadamardGate_mul_self

theorem hadamardGate_conj_pauliZ : hadamardGate * pauliZ * hadamardGate = pauliX := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardGate_apply, pauliZ_apply,
      pauliX_apply] <;>
    norm_num <;>
    ring_nf <;>
    rw [hsq] <;>
    norm_num

/-! ### Matrix exponentials of Pauli operators -/

/-- General closed form for $\exp(i \theta P) = \cos\theta \, I + i\sin\theta \, P$ when $P^2 = I$.
-/
theorem exp_I_smul_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      (Complex.cos θ : ℂ) • (1 : Matrix n n ℂ) + (Complex.I * Complex.sin θ) • P := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.instL2OpNormedAlgebra
  set Pplus : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (1 + P)
  set Pminus : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (1 - P)
  have hsum : Pplus + Pminus = 1 := by
    ext i j; simp only [Pplus, Pminus, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hdiff : Pplus - Pminus = P := by
    ext i j; simp only [Pplus, Pminus, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]; ring
  have hpp : Pplus * Pplus = Pplus := by
    simp only [Pplus, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hP]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hmm : Pminus * Pminus = Pminus := by
    simp only [Pminus, smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hP]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hpm : Pplus * Pminus = 0 := by
    simp only [Pplus, Pminus, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hP]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hmp : Pminus * Pplus = 0 := by
    simp only [Pplus, Pminus, smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hP]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hpow : ∀ k : ℕ, ((Complex.I * (θ : ℂ)) • P) ^ k =
      ((Complex.I * (θ : ℂ)) ^ k) • Pplus + ((-(Complex.I * (θ : ℂ))) ^ k) • Pminus := by
    intro k
    induction k with
    | zero => simpa using hsum.symm
    | succ k ih =>
      have hPP : ∀ a b : ℂ, (a • Pplus) * (b • Pplus) = (a * b) • Pplus := fun a b ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpp]
      have hMM : ∀ a b : ℂ, (a • Pminus) * (b • Pminus) = (a * b) • Pminus := fun a b ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmm]
      have hPM : ∀ a b : ℂ, (a • Pplus) * (b • Pminus) = 0 := fun a b ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpm, smul_zero]
      have hMP : ∀ a b : ℂ, (a • Pminus) * (b • Pplus) = 0 := fun a b ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmp, smul_zero]
      rw [pow_succ, ih, ← hdiff, smul_sub, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
        hPP, hMM, hPM, hMP]
      simp only [sub_zero, zero_sub, pow_succ, mul_neg, neg_smul]
  have hexp_pos : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * (Complex.I * (θ : ℂ)) ^ k)
      (Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (Complex.I * (θ : ℂ))).hasSum
  have hexp_neg : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * (-(Complex.I * (θ : ℂ))) ^ k)
      (Complex.exp (-(Complex.I * (θ : ℂ)))) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (-(Complex.I * (θ : ℂ)))).hasSum
  have hcomb : HasSum
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((Complex.I * (θ : ℂ)) • P) ^ k)
      (Complex.exp (Complex.I * (θ : ℂ)) • Pplus +
        Complex.exp (-(Complex.I * (θ : ℂ))) • Pminus) := by
    refine ((hexp_pos.smul_const Pplus).add (hexp_neg.smul_const Pminus)).congr_fun fun k ↦ ?_
    rw [hpow k, smul_add]
    congr 1 <;> rw [smul_smul]
  have hexp : HasSum
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((Complex.I * (θ : ℂ)) • P) ^ k)
      (NormedSpace.exp ((Complex.I * (θ : ℂ)) • P)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((Complex.I * (θ : ℂ)) • P)).hasSum
  rw [hexp.unique hcomb]
  ext i j
  simp only [Pplus, Pminus, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Complex.cos, Complex.sin]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have he1 : Complex.exp (Complex.I * ↑θ) = Complex.exp (↑θ * Complex.I) := by rw [mul_comm]
  have he2 : Complex.exp (-(Complex.I * ↑θ)) = Complex.exp (-(↑θ * Complex.I)) := by
    congr 1; ring
  rw [he1, he2]
  field_simp
  ring_nf
  rw [hI]
  ring

/-- Single-qubit $X$-rotation $e^{i \theta X}$. -/
noncomputable def expPauliX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliX)

/-- Single-qubit $Y$-rotation $e^{i \theta Y}$. -/
noncomputable def expPauliY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliY)

/-- Single-qubit $Z$-rotation $e^{i \theta Z}$. -/
noncomputable def expPauliZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliZ)

theorem expPauliX_eq (θ : ℝ) :
    expPauliX θ = Matrix.of fun i j ↦
      if i = j then Complex.cos θ else Complex.I * Complex.sin θ := by
  unfold expPauliX
  rw [exp_I_smul_of_sq_eq_one pauliX_sq θ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX_apply]

theorem expPauliY_eq (θ : ℝ) :
    expPauliY θ = Matrix.of fun i j ↦
      if i = j then Complex.cos θ
      else if i = 0 ∧ j = 1 then Complex.sin θ
      else -Complex.sin θ := by
  unfold expPauliY
  rw [exp_I_smul_of_sq_eq_one pauliY_sq θ]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pauliY_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliY_apply,
      Matrix.of_apply, smul_eq_mul]
    norm_num
    rw [mul_assoc, mul_comm (Complex.sin ↑θ), ← mul_assoc, Complex.I_mul_I]; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliY_apply,
      Matrix.of_apply, smul_eq_mul]
    norm_num
    rw [mul_assoc, mul_comm (Complex.sin ↑θ), ← mul_assoc, Complex.I_mul_I]; ring
  · simp [pauliY_apply]

theorem expPauliY_neg_eq (θ : ℝ) :
    expPauliY (-θ) = Matrix.of fun i j ↦
      if i = j then Complex.cos θ
      else if i = 0 ∧ j = 1 then -Complex.sin θ
      else Complex.sin θ := by
  rw [expPauliY_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.cos_neg, Complex.sin_neg]

theorem expPauliZ_eq (θ : ℝ) :
    expPauliZ θ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then Complex.exp (Complex.I * θ)
      else if i = 1 ∧ j = 1 then Complex.exp (-(Complex.I * θ))
      else 0 := by
  unfold expPauliZ
  rw [exp_I_smul_of_sq_eq_one pauliZ_sq θ]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ_apply,
      Matrix.of_apply, smul_eq_mul]
    norm_num
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    ring
  · simp [pauliZ_apply]
  · simp [pauliZ_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ_apply,
      Matrix.of_apply, smul_eq_mul]
    norm_num
    rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring

/-- The $2 \times 2$ $SU(2)$-shaped matrix $\begin{pmatrix} g & h \\ -h^* & g^* \end{pmatrix}$
from Eq. `eq:single_U` / Eq. `eq:RFourier1`. -/
def su2Matrix (g h : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then g
    else if i = 0 ∧ j = 1 then h
    else if i = 1 ∧ j = 0 then -(star h)
    else star g

theorem su2Matrix_apply_00 (g h : ℂ) : su2Matrix g h 0 0 = g := by unfold su2Matrix; rfl
theorem su2Matrix_apply_01 (g h : ℂ) : su2Matrix g h 0 1 = h := by unfold su2Matrix; rfl
theorem su2Matrix_apply_10 (g h : ℂ) : su2Matrix g h 1 0 = -(star h) := by unfold su2Matrix; rfl
theorem su2Matrix_apply_11 (g h : ℂ) : su2Matrix g h 1 1 = star g := by unfold su2Matrix; rfl

/-- Characterization of $SU(2)$ membership for `su2Matrix g h` (Eq. `eq:unitarity2`). -/
theorem su2Matrix_mem_specialUnitaryGroup_iff (g h : ℂ) :
    su2Matrix g h ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖g‖ ^ 2 + ‖h‖ ^ 2 = 1 := by
  have hnorm : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm' : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [mul_comm, hnorm]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · rintro ⟨_, hdet⟩
    rw [Matrix.det_fin_two] at hdet
    simp only [su2Matrix_apply_00, su2Matrix_apply_01, su2Matrix_apply_10, su2Matrix_apply_11,
      mul_neg, sub_neg_eq_add, Complex.star_def, hnorm] at hdet
    exact_mod_cast hdet
  · intro hgh
    have hghC : ((‖g‖ ^ 2 : ℝ) : ℂ) + ((‖h‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hgh
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply,
          Fin.isValue] <;>
        norm_num [su2Matrix_apply_00, su2Matrix_apply_01, su2Matrix_apply_10, su2Matrix_apply_11]
      · rw [hnorm, hnorm]; exact hghC
      · ring
      · ring
      · rw [hnorm', hnorm', add_comm]; exact hghC
    · rw [Matrix.det_fin_two]
      simp only [su2Matrix_apply_00, su2Matrix_apply_01, su2Matrix_apply_10, su2Matrix_apply_11,
        mul_neg, sub_neg_eq_add, Complex.star_def, hnorm]
      exact hghC

/-- Every element of $SU(2)$ has the canonical form `su2Matrix (U 0 0) (U 0 1)`. -/
theorem eq_su2Matrix_of_mem_specialUnitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U = su2Matrix (U 0 0) (U 0 1) := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hU
  rcases hU with ⟨hunit, hdet⟩
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hunit
  have hadj : U⁻¹ = U.adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have hstar : star U = U.adjugate := hinv.symm.trans hadj
  have h00 := congr_fun (congr_fun hstar 0) 0
  have h01 := congr_fun (congr_fun hstar 0) 1
  simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  ext i j
  fin_cases i <;> fin_cases j
  · exact (su2Matrix_apply_00 _ _).symm
  · exact (su2Matrix_apply_01 _ _).symm
  · change U 1 0 = su2Matrix (U 0 0) (U 0 1) 1 0
    rw [su2Matrix_apply_10]
    have h10 := congr_arg star h01
    rw [star_star, star_neg] at h10
    exact h10
  · change U 1 1 = su2Matrix (U 0 0) (U 0 1) 1 1
    rw [su2Matrix_apply_11]
    exact h00.symm

theorem expPauliX_mem_specialUnitaryGroup (θ : ℝ) :
    expPauliX θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have heq : expPauliX θ = su2Matrix (Complex.cos θ) (Complex.I * Complex.sin θ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [expPauliX_eq, su2Matrix, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [heq, su2Matrix_mem_specialUnitaryGroup_iff]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq θ

theorem expPauliY_mem_specialUnitaryGroup (θ : ℝ) :
    expPauliY θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have heq : expPauliY θ = su2Matrix (Complex.cos θ) (Complex.sin θ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [expPauliY_eq, su2Matrix, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [heq, su2Matrix_mem_specialUnitaryGroup_iff]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact Real.cos_sq_add_sin_sq θ

theorem expPauliZ_mem_specialUnitaryGroup (θ : ℝ) :
    expPauliZ θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have heq : expPauliZ θ = su2Matrix (Complex.exp (Complex.I * θ)) 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [expPauliZ_eq, su2Matrix]
    · simp [expPauliZ_eq, su2Matrix]
    · simp [expPauliZ_eq, su2Matrix]
    · change expPauliZ θ 1 1 = su2Matrix (Complex.exp (Complex.I * ↑θ)) 0 1 1
      rw [expPauliZ_eq, su2Matrix_apply_11, Complex.star_def, ← Complex.exp_conj]
      simp [mul_comm]
  rw [heq, su2Matrix_mem_specialUnitaryGroup_iff]
  simp [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]

theorem expPauliZ_add (α β : ℝ) : expPauliZ (α + β) = expPauliZ α * expPauliZ β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expPauliZ_eq, Matrix.mul_apply, ← Complex.exp_add] <;>
    congr 1 <;> ring

theorem expPauliZ_zero : expPauliZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expPauliZ_eq]

theorem expPauliY_zero : expPauliY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expPauliY_eq]

theorem expPauliX_zero : expPauliX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expPauliX_eq]

theorem expPauliZ_neg (θ : ℝ) : expPauliZ (-θ) = star (expPauliZ θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expPauliZ_eq, Matrix.star_apply, ← Complex.exp_conj]

theorem expPauliY_neg (θ : ℝ) : expPauliY (-θ) = star (expPauliY θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expPauliY_eq, Matrix.star_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem expPauliX_neg (θ : ℝ) : expPauliX (-θ) = star (expPauliX θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expPauliX_eq, Matrix.star_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem hadamardGate_conj_expPauliZ (θ : ℝ) :
    hadamardGate * expPauliZ θ * hadamardGate = expPauliX θ := by
  have h1 : expPauliZ θ = (Complex.cos θ : ℂ) • 1 + (Complex.I * Complex.sin θ) • pauliZ :=
    exp_I_smul_of_sq_eq_one pauliZ_sq θ
  have h2 : expPauliX θ = (Complex.cos θ : ℂ) • 1 + (Complex.I * Complex.sin θ) • pauliX :=
    exp_I_smul_of_sq_eq_one pauliX_sq θ
  rw [h1, h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hadamardGate_mul_self, hadamardGate_conj_pauliZ]

/-! ### Hermitian spectral functional calculus and Definition 1 (`def:real_t_or`) -/

section SpectralCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral functional calculus $f[H] = \sum_\lambda f(\lambda) |\lambda\rangle\langle\lambda|$
for a Hermitian matrix $H$ and any function $f : \mathbb{R} \to \mathbb{C}$, defined via the
spectral decomposition `Matrix.IsHermitian.eigenvectorUnitary`. -/
noncomputable def hermitianFunc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (f ∘ hH.eigenvalues) *
    star (hH.eigenvectorUnitary : Matrix ι ι ℂ)

/-- Rank-one eigenprojector $|\lambda_i\rangle\langle\lambda_i|$ associated to the $i$-th
eigenvector of `hH.eigenvectorBasis`. -/
noncomputable def eigProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    Matrix ι ι ℂ :=
  Matrix.vecMulVec (hH.eigenvectorBasis i) (star ⇑(hH.eigenvectorBasis i))

/-- Expansion $f[H] = \sum_i f(\lambda_i) |\lambda_i\rangle\langle\lambda_i|$ matching the paper's
definition in Section 2 (`sec:Preliminaries`). -/
theorem hermitianFunc_eq_sum_eigProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    hermitianFunc hH f = ∑ i : ι, f (hH.eigenvalues i) • eigProj hH i := by
  ext a b
  simp only [hermitianFunc, eigProj, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Function.comp_apply,
    Pi.star_apply]
  trans ∑ x : ι, (hH.eigenvectorUnitary : Matrix ι ι ℂ) a x * f (hH.eigenvalues x) *
      star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) b x)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hH.eigenvectorUnitary_apply, hH.eigenvectorUnitary_apply]
    ring

theorem sum_eigProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∑ i : ι, eigProj hH i = 1 := by
  have h1 := hermitianFunc_eq_sum_eigProj hH (fun _ ↦ 1)
  simp only [one_smul] at h1
  rw [← h1, hermitianFunc]
  have hdiag : Matrix.diagonal ((fun _ : ℝ ↦ (1 : ℂ)) ∘ hH.eigenvalues) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2

theorem eigProj_mul_eigProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i j : ι) :
    eigProj hH i * eigProj hH j = if i = j then eigProj hH i else 0 := by
  have hortho : dotProduct (star ⇑(hH.eigenvectorBasis i)) ⇑(hH.eigenvectorBasis j) =
      if i = j then 1 else 0 := by
    have hinner : @inner ℂ (EuclideanSpace ℂ ι) _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) =
        if i = j then 1 else 0 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hinner
  ext a b
  simp only [eigProj, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  calc
    ∑ x : ι, hH.eigenvectorBasis i a * star (hH.eigenvectorBasis i x) *
        (hH.eigenvectorBasis j x * star (hH.eigenvectorBasis j b))
      = hH.eigenvectorBasis i a *
          (∑ x : ι, star (hH.eigenvectorBasis i x) * hH.eigenvectorBasis j x) *
          star (hH.eigenvectorBasis j b) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = hH.eigenvectorBasis i a * (if i = j then 1 else 0) * star (hH.eigenvectorBasis j b) := by
          rw [show (∑ x : ι, star (hH.eigenvectorBasis i x) * hH.eigenvectorBasis j x) =
            dotProduct (star ⇑(hH.eigenvectorBasis i)) ⇑(hH.eigenvectorBasis j) from rfl, hortho]
    _ = (if i = j then Matrix.vecMulVec (hH.eigenvectorBasis i)
            (star ⇑(hH.eigenvectorBasis i)) else 0) a b := by
          split_ifs with h
          · subst h; simp [Matrix.vecMulVec_apply]
          · simp

theorem hermitianFunc_add {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f g : ℝ → ℂ) :
    hermitianFunc hH (fun x ↦ f x + g x) = hermitianFunc hH f + hermitianFunc hH g := by
  simp only [hermitianFunc_eq_sum_eigProj, add_smul, Finset.sum_add_distrib]

theorem hermitianFunc_sub {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f g : ℝ → ℂ) :
    hermitianFunc hH (fun x ↦ f x - g x) = hermitianFunc hH f - hermitianFunc hH g := by
  simp only [hermitianFunc_eq_sum_eigProj, sub_smul, Finset.sum_sub_distrib]

theorem hermitianFunc_smul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) (f : ℝ → ℂ) :
    hermitianFunc hH (fun x ↦ c * f x) = c • hermitianFunc hH f := by
  simp only [hermitianFunc_eq_sum_eigProj, Finset.smul_sum, smul_smul]

/-- Operator exponential $e^{-itH}$ coincides with the spectral functional calculus applied to
$\lambda \mapsto e^{-it\lambda}$. -/
theorem exp_neg_I_smul_eq_hermitianFunc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) =
      hermitianFunc hH (fun lam ↦ Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2,
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2⟩, rfl⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv
    (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hspec : H = U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hsmul : (-(Complex.I * (t : ℂ))) • H =
      U * Matrix.diagonal (fun i ↦ -(Complex.I * (t : ℂ)) * (hH.eigenvalues i : ℂ)) * U⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  unfold hermitianFunc
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def, Function.comp_apply, Complex.exp_eq_exp_ℂ]
    congr 1
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Unitarity of $e^{-itH}$ for Hermitian $H$ and real $t$. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [exp_neg_I_smul_eq_hermitianFunc hH t, hermitianFunc]
  set U : Matrix ι ι ℂ := ↑hH.eigenvectorUnitary
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  set d : ι → ℂ := (fun lam : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))) ∘ hH.eigenvalues
  have hdd : Matrix.diagonal d * star (Matrix.diagonal d) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, d, Function.comp_apply, Complex.star_def, ← Complex.exp_conj,
          map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        have h0 : -(Complex.I * ↑t * ↑(hH.eigenvalues i)) +
            -(-Complex.I * ↑t * ↑(hH.eigenvalues i)) = 0 := by ring
        rw [h0, Complex.exp_zero]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
        Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : i = k
      · subst hki; simp [Ne.symm hij]
      · simp [hki]
  rw [Matrix.mem_unitaryGroup_iff, star_mul, star_mul, star_star]
  calc
    U * Matrix.diagonal d * star U * (U * (star (Matrix.diagonal d) * star U))
      = U * (Matrix.diagonal d * ((star U * U) * star (Matrix.diagonal d))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * star (Matrix.diagonal d)) * star U := by
          rw [hU2, Matrix.one_mul]
    _ = U * star U := by rw [hdd, Matrix.mul_one]
    _ = 1 := hU1

/-- **Definition 1** (`def:real_t_or`, `main.tex:135-137`): Real-time evolution Hamiltonian oracle
$O = \mathds{1} \otimes |0\rangle\langle 0| + e^{-itH} \otimes |1\rangle\langle 1|$ on
$\mathbb{H}_{\mathcal{S}} \otimes \mathbb{H}_{\mathcal{A}}$ for a single-qubit ancilla. -/
noncomputable def realTimeOracle (H : Matrix ι ι ℂ) (t : ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ proj0 + NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ⊗ₖ proj1

theorem realTimeOracle_eq (H : Matrix ι ι ℂ) (t : ℝ) :
    realTimeOracle H t =
      (1 : Matrix ι ι ℂ) ⊗ₖ proj0 + NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ⊗ₖ proj1 := by
  unfold realTimeOracle; rfl

private lemma kronecker_conjTranspose {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.conjTranspose_apply]

/-- The real-time evolution oracle for any Hermitian $H$ is unitary. -/
theorem realTimeOracle_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    realTimeOracle H t ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  set E := NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)
  have hE : E * Eᴴ = 1 := by
    simpa [E, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (exp_neg_I_smul_mem_unitaryGroup hH t)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, realTimeOracle,
    Matrix.conjTranspose_add, kronecker_conjTranspose, kronecker_conjTranspose,
    Matrix.conjTranspose_one, proj0_conjTranspose, proj1_conjTranspose]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h00 : ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) * ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) =
      (1 : Matrix ι ι ℂ) ⊗ₖ proj0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj0_mul_proj0]
  have h01 : ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) * (Eᴴ ⊗ₖ proj1) = 0 := by
    rw [← Matrix.mul_kronecker_mul, proj0_mul_proj1, Matrix.kronecker_zero]
  have h10 : (E ⊗ₖ proj1) * ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) = 0 := by
    rw [← Matrix.mul_kronecker_mul, proj1_mul_proj0, Matrix.kronecker_zero]
  have h11 : (E ⊗ₖ proj1) * (Eᴴ ⊗ₖ proj1) = (1 : Matrix ι ι ℂ) ⊗ₖ proj1 := by
    rw [← Matrix.mul_kronecker_mul, hE, proj1_mul_proj1]
  rw [h00, h01, h10, h11, add_zero, zero_add, ← Matrix.kronecker_add, proj0_add_proj1,
    Matrix.one_kronecker_one]

/-- Spectral decomposition of the real-time evolution oracle (Eq. `eq:epecOracle`, `main.tex:550`):
$O = \sum_\lambda |\lambda\rangle\langle\lambda| \otimes (|0\rangle\langle 0| + e^{-i\lambda t}
|1\rangle\langle 1|)$. -/
theorem realTimeOracle_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    realTimeOracle H t = ∑ i : ι, eigProj hH i ⊗ₖ
      (proj0 + Complex.exp (-(Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) • proj1) := by
  rw [realTimeOracle, exp_neg_I_smul_eq_hermitianFunc hH t, hermitianFunc_eq_sum_eigProj,
    ← sum_eigProj hH]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Phase-factored spectral decomposition of the real-time evolution oracle (`main.tex:552`):
$O = \sum_\lambda e^{-i x_\lambda / 2} |\lambda\rangle\langle\lambda| \otimes e^{i (x_\lambda/2) Z}$
with $x_\lambda = \lambda t$. -/
theorem realTimeOracle_spectral_pauliZ {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    realTimeOracle H t = ∑ i : ι,
      Complex.exp (-(Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ))) •
        (eigProj hH i ⊗ₖ expPauliZ (hH.eigenvalues i * t / 2)) := by
  rw [realTimeOracle_spectral hH t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.kronecker_smul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [Matrix.add_apply, Matrix.smul_apply, proj0_apply, proj1_apply, expPauliZ_eq,
      Matrix.of_apply, smul_eq_mul]
    norm_num
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · simp [proj0_apply, proj1_apply, expPauliZ_eq]
  · simp [proj0_apply, proj1_apply, expPauliZ_eq]
  · simp only [Matrix.add_apply, Matrix.smul_apply, proj0_apply, proj1_apply, expPauliZ_eq,
      Matrix.of_apply, smul_eq_mul]
    norm_num
    rw [← Complex.exp_add]
    congr 1
    ring

/-- Phase-factored spectral decomposition of $O^\dagger$ (`main.tex:556-558`):
$O^\dagger = \sum_\lambda e^{+i x_\lambda / 2} |\lambda\rangle\langle\lambda| \otimes
e^{-i (x_\lambda/2) Z}$. -/
theorem realTimeOracle_conjTranspose_spectral_pauliZ {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    (realTimeOracle H t)ᴴ = ∑ i : ι,
      Complex.exp (Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ)) •
        (eigProj hH i ⊗ₖ expPauliZ (-(hH.eigenvalues i * t / 2))) := by
  rw [realTimeOracle_spectral_pauliZ hH t, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, kronecker_conjTranspose]
  have hproj : (eigProj hH i)ᴴ = eigProj hH i := by
    ext a b
    simp [eigProj, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  rw [hproj, ← Matrix.star_eq_conjTranspose, ← expPauliZ_neg]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [mul_comm, map_ofNat]

end SpectralCalculus

/-! ### Block encodings (Definition 2, `def:block_enc`) and spectral norm bounds -/

section BlockEncodings

open scoped Matrix.Norms.L2Operator

/-- The projected system operator $\langle v | U | v \rangle$ on $\mathbb{H}_{\mathcal{S}}$
obtained by initializing and post-selecting the ancilla register $\mathcal{A}$ in state $v$. -/
def ancillaBlock {ι α : Type*} [Fintype α] (U : Matrix (ι × α) (ι × α) ℂ)
    (v : EuclideanSpace ℂ α) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∑ a : α, ∑ b : α, star (v a) * U (i, a) (j, b) * v b

/-- The computational-basis block $\langle a_0 | U | a_0 \rangle$ on $\mathbb{H}_{\mathcal{S}}$. -/
def blockAt {ι α : Type*} (U : Matrix (ι × α) (ι × α) ℂ) (a₀ : α) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ U (i, a₀) (j, a₀)

theorem blockAt_apply {ι α : Type*} (U : Matrix (ι × α) (ι × α) ℂ) (a₀ : α) (i j : ι) :
    blockAt U a₀ i j = U (i, a₀) (j, a₀) := by
  unfold blockAt; rfl

theorem ancillaBlock_single {ι α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix (ι × α) (ι × α) ℂ) (a₀ : α) :
    ancillaBlock U (EuclideanSpace.single a₀ 1) = blockAt U a₀ := by
  ext i j
  simp only [ancillaBlock, blockAt, Matrix.of_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single a₀]
    · simp [EuclideanSpace.single]
    · intro b _ hb; simp [EuclideanSpace.single, hb]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [EuclideanSpace.single, ha]
  · intro h; exact (h (Finset.mem_univ a₀)).elim

theorem blockAt_kronecker {ι α : Type*} (A : Matrix ι ι ℂ) (B : Matrix α α ℂ) (a₀ : α) :
    blockAt (A ⊗ₖ B) a₀ = B a₀ a₀ • A := by
  ext i j
  simp [blockAt, mul_comm]

theorem blockAt_sum {ι α κ : Type*} (s : Finset κ) (F : κ → Matrix (ι × α) (ι × α) ℂ) (a₀ : α) :
    blockAt (∑ k ∈ s, F k) a₀ = ∑ k ∈ s, blockAt (F k) a₀ := by
  ext i j
  simp [blockAt, Matrix.sum_apply]

section NormedBlocks

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **Definition 2** (`def:block_enc`, `main.tex:142-147`): $U_A$ on
$\mathbb{H}_{\mathcal{S}} \otimes \mathbb{H}_{\mathcal{A}}$ is an $(\varepsilon, \alpha)$-block-
encoding of $A$ at ancilla state $|a_0\rangle$ if $U_A$ is unitary, $0 \le \alpha \le 1$,
$0 \le \varepsilon$, and $\|\alpha A - \langle a_0 | U_A | a_0 \rangle\| \le \varepsilon$ in the
spectral ($L^2$ operator) norm. -/
def IsBlockEncodingAt (U : Matrix (ι × α) (ι × α) ℂ) (a₀ : α) (ε αSub : ℝ)
    (A : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ι × α) ℂ ∧
    0 ≤ αSub ∧ αSub ≤ 1 ∧ 0 ≤ ε ∧
    ‖(αSub : ℂ) • A - blockAt U a₀‖ ≤ ε

/-- **Definition 2** (`def:block_enc`, existential ancilla state form): there exists a normalized
ancilla state $|0\rangle \in \mathbb{H}_{\mathcal{A}}$ realizing the
$(\varepsilon, \alpha)$-block-encoding. -/
def IsBlockEncoding (U : Matrix (ι × α) (ι × α) ℂ) (ε αSub : ℝ) (A : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ι × α) ℂ ∧
    0 ≤ αSub ∧ αSub ≤ 1 ∧ 0 ≤ ε ∧
    ∃ v : EuclideanSpace ℂ α, ‖v‖ = 1 ∧ ‖(αSub : ℂ) • A - ancillaBlock U v‖ ≤ ε

/-- Shorthand from Definition 2 (`main.tex:145`): perfect $\alpha$-block-encoding
($\varepsilon = 0$) at computational basis state $|a_0\rangle$. -/
def IsPerfectAlphaBlockEncodingAt (U : Matrix (ι × α) (ι × α) ℂ) (a₀ : α) (αSub : ℝ)
    (A : Matrix ι ι ℂ) : Prop :=
  IsBlockEncodingAt U a₀ 0 αSub A

/-- Shorthand from Definition 2 (`main.tex:145`): perfect block-encoding
($(\varepsilon, \alpha) = (0, 1)$) at computational basis state $|a_0\rangle$. -/
def IsPerfectBlockEncodingAt (U : Matrix (ι × α) (ι × α) ℂ) (a₀ : α)
    (A : Matrix ι ι ℂ) : Prop :=
  IsBlockEncodingAt U a₀ 0 1 A

theorem IsBlockEncodingAt.isBlockEncoding {U : Matrix (ι × α) (ι × α) ℂ} {a₀ : α}
    {ε αSub : ℝ} {A : Matrix ι ι ℂ} (h : IsBlockEncodingAt U a₀ ε αSub A) :
    IsBlockEncoding U ε αSub A := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, EuclideanSpace.single a₀ 1, ?_, ?_⟩
  · simp [EuclideanSpace.single, PiLp.norm_single]
  · rw [ancillaBlock_single]
    exact h.2.2.2.2

theorem isBlockEncodingAt_iff {U : Matrix (ι × α) (ι × α) ℂ} {a₀ : α}
    {ε αSub : ℝ} {A : Matrix ι ι ℂ} :
    IsBlockEncodingAt U a₀ ε αSub A ↔
      U ∈ Matrix.unitaryGroup (ι × α) ℂ ∧
        0 ≤ αSub ∧ αSub ≤ 1 ∧ 0 ≤ ε ∧
        ‖(αSub : ℂ) • A - blockAt U a₀‖ ≤ ε := Iff.rfl

theorem isBlockEncoding_iff {U : Matrix (ι × α) (ι × α) ℂ}
    {ε αSub : ℝ} {A : Matrix ι ι ℂ} :
    IsBlockEncoding U ε αSub A ↔
      U ∈ Matrix.unitaryGroup (ι × α) ℂ ∧
        0 ≤ αSub ∧ αSub ≤ 1 ∧ 0 ≤ ε ∧
        ∃ v : EuclideanSpace ℂ α, ‖v‖ = 1 ∧ ‖(αSub : ℂ) • A - ancillaBlock U v‖ ≤ ε := Iff.rfl

theorem isPerfectAlphaBlockEncodingAt_iff {U : Matrix (ι × α) (ι × α) ℂ} {a₀ : α}
    {αSub : ℝ} {A : Matrix ι ι ℂ} :
    IsPerfectAlphaBlockEncodingAt U a₀ αSub A ↔
      U ∈ Matrix.unitaryGroup (ι × α) ℂ ∧
        0 ≤ αSub ∧ αSub ≤ 1 ∧ blockAt U a₀ = (αSub : ℂ) • A := by
  unfold IsPerfectAlphaBlockEncodingAt IsBlockEncodingAt
  constructor
  · rintro ⟨hU, hα0, hα1, -, hnorm⟩
    refine ⟨hU, hα0, hα1, ?_⟩
    have h0 : ‖(αSub : ℂ) • A - blockAt U a₀‖ = 0 := le_antisymm hnorm (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  · rintro ⟨hU, hα0, hα1, hblk⟩
    refine ⟨hU, hα0, hα1, le_rfl, ?_⟩
    rw [hblk, sub_self, norm_zero]

theorem isPerfectBlockEncodingAt_iff {U : Matrix (ι × α) (ι × α) ℂ} {a₀ : α}
    {A : Matrix ι ι ℂ} :
    IsPerfectBlockEncodingAt U a₀ A ↔
      U ∈ Matrix.unitaryGroup (ι × α) ℂ ∧ blockAt U a₀ = A := by
  unfold IsPerfectBlockEncodingAt IsBlockEncodingAt
  constructor
  · rintro ⟨hU, -, -, -, hnorm⟩
    refine ⟨hU, ?_⟩
    have h0 : ‖(1 : ℂ) • A - blockAt U a₀‖ = 0 := le_antisymm hnorm (norm_nonneg _)
    rw [one_smul, norm_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  · rintro ⟨hU, hblk⟩
    refine ⟨hU, zero_le_one, le_rfl, le_rfl, ?_⟩
    simp [hblk]

end NormedBlocks

/-- Spectral norm of `hermitianFunc hH f` is bounded by any uniform bound `ε` on the eigenvalues
of `H` (`main.tex:151`). -/
theorem l2_opNorm_hermitianFunc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ i : ι, ‖f (hH.eigenvalues i)‖ ≤ ε) :
    ‖hermitianFunc hH f‖ ≤ ε := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU_le : ‖U‖ ≤ 1 := by
    have h1 : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := Matrix.l2_opNorm_conjTranspose_mul_self U
    have h2 : Uᴴ * U = 1 := by
      have hm := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose] at hm
    rw [h2] at h1
    have h1_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUs_le : ‖star U‖ ≤ 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hU_le
  have hdiag : ‖Matrix.diagonal (f ∘ hH.eigenvalues)‖ ≤ ε := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hε).mpr hf
  calc
    ‖hermitianFunc hH f‖ = ‖U * Matrix.diagonal (f ∘ hH.eigenvalues) * star U‖ := rfl
    _ ≤ ‖U * Matrix.diagonal (f ∘ hH.eigenvalues)‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (f ∘ hH.eigenvalues)‖) * ‖star U‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ε) * 1 := by
        refine mul_le_mul (mul_le_mul hU_le hdiag (norm_nonneg _) zero_le_one) hUs_le
          (norm_nonneg _) (by positivity)
    _ = ε := by ring

/-- Eigenvalues of a Hermitian matrix with $\|H\| \le M$ lie in $[-M, M]$ (`main.tex:131`). -/
theorem abs_eigenvalues_le_of_l2_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {M : ℝ}
    (hM : ‖H‖ ≤ M) (i : ι) : |hH.eigenvalues i| ≤ M := by
  have heq : ‖H‖ = ‖hH.eigenvalues‖ := hH.l2_opNorm_eq_norm_eigenvalues
  have hi : ‖hH.eigenvalues i‖ ≤ ‖hH.eigenvalues‖ := norm_le_pi_norm hH.eigenvalues i
  rw [Real.norm_eq_abs] at hi
  linarith

end BlockEncodings

/-! ### Finite Fourier series and single-qubit QSP gate sequence -/

/-- Truncated complex Fourier series of order $d = q/2$ (`main.tex:160, 171`):
$\tilde{g}_{2d}(x) = \sum_{m=-d}^{d} c_m e^{imx}$. -/
noncomputable def fourierSeries (d : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))

theorem fourierSeries_eq (d : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierSeries d c x =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
  unfold fourierSeries; rfl

/-- Truncated real trigonometric Fourier series of order $d = q/2$ (`main.tex:666`):
$\tilde{g}_{2d}(x) = b_0 + \sum_{k=1}^{d} (b_k \cos(kx) + a_k \sin(kx))$. -/
noncomputable def realFourierSeries (d : ℕ) (b a : ℕ → ℝ) (x : ℝ) : ℝ :=
  b 0 + ∑ k ∈ Finset.Icc 1 d, (b k * Real.cos (k * x) + a k * Real.sin (k * x))

theorem realFourierSeries_eq (d : ℕ) (b a : ℕ → ℝ) (x : ℝ) :
    realFourierSeries d b a x =
      b 0 + ∑ k ∈ Finset.Icc 1 d, (b k * Real.cos (k * x) + a k * Real.sin (k * x)) := by
  unfold realFourierSeries; rfl

/-- Four real pulse parameters $\boldsymbol{\xi} = (\zeta, \eta, \varphi, \kappa)$ of the
single-qubit QSP gate $R(x, \omega, \boldsymbol{\xi})$ (`main.tex:169`). -/
@[ext]
structure PulseParams where
  /-- Outer/inner $Z$-phase parameter $\zeta$. -/
  zeta : ℝ
  /-- Relative $Z$-phase parameter $\eta$. -/
  eta : ℝ
  /-- First $Y$-rotation angle $\varphi$. -/
  varphi : ℝ
  /-- Second $Y$-rotation angle $\kappa$. -/
  kappa : ℝ

/-- The $SU(2)$ Euler-angle gate $e^{i\frac{\zeta+\eta}{2} Z} e^{-i\varphi Y}
e^{i\frac{\zeta-\eta}{2} Z}$ appearing in $R(x, \omega, \boldsymbol{\xi})$ and
Eqs. `eq:vphiRT`–`eq:WinRT`. -/
noncomputable def zyzGate (ζ η φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  expPauliZ ((ζ + η) / 2) * expPauliY (-φ) * expPauliZ ((ζ - η) / 2)

/-- Basic single-qubit QSP gate $R(x, \omega, \boldsymbol{\xi}) =
e^{i\frac{\zeta+\eta}{2} Z} e^{-i\varphi Y} e^{i\frac{\zeta-\eta}{2} Z}
e^{i\omega x Z} e^{-i\kappa Y}$ (`main.tex:169, 460`). -/
noncomputable def qspGate (x ω : ℝ) (ξ : PulseParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  zyzGate ξ.zeta ξ.eta ξ.varphi * expPauliZ (ω * x) * expPauliY (-ξ.kappa)

theorem qspGate_eq (x ω : ℝ) (ξ : PulseParams) :
    qspGate x ω ξ = zyzGate ξ.zeta ξ.eta ξ.varphi * expPauliZ (ω * x) * expPauliY (-ξ.kappa) := by
  unfold qspGate; rfl

/-- Right-to-left ordered single-qubit gate sequence
$\mathcal{R}(x, \boldsymbol{\omega}, \boldsymbol{\Phi}) =
R(x, \omega_q, \boldsymbol{\xi}_q) \cdots R(x, \omega_1, \boldsymbol{\xi}_1)
R(x, \omega_0, \boldsymbol{\xi}_0)$ (`main.tex:169, 478, 485`). -/
noncomputable def qspSeq (x : ℝ) :
    (q : ℕ) → (Fin (q + 1) → ℝ) → (Fin (q + 1) → PulseParams) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, ω, Φ => qspGate x (ω 0) (Φ 0)
  | q + 1, ω, Φ =>
      qspGate x (ω (Fin.last (q + 1))) (Φ (Fin.last (q + 1))) *
        qspSeq x q (fun i ↦ ω i.castSucc) (fun i ↦ Φ i.castSucc)

theorem qspSeq_zero (x : ℝ) (ω : Fin 1 → ℝ) (Φ : Fin 1 → PulseParams) :
    qspSeq x 0 ω Φ = qspGate x (ω 0) (Φ 0) := by
  unfold qspSeq; rfl

theorem qspSeq_succ (x : ℝ) (q : ℕ) (ω : Fin (q + 2) → ℝ) (Φ : Fin (q + 2) → PulseParams) :
    qspSeq x (q + 1) ω Φ =
      qspGate x (ω (Fin.last (q + 1))) (Φ (Fin.last (q + 1))) *
        qspSeq x q (fun i ↦ ω i.castSucc) (fun i ↦ Φ i.castSucc) := by
  conv_lhs => unfold qspSeq

/-- Canonical alternating frequency schedule from Theorem 1 (`lem:qsp2`, `main.tex:171`):
$\omega_0 = 0$ and $\omega_k = (-1)^k / 2$ for $1 \le k \le q$. -/
noncomputable def altFreq (q : ℕ) (k : Fin (q + 1)) : ℝ :=
  if (k : ℕ) = 0 then 0 else ((-1 : ℝ) ^ (k : ℕ)) / 2

theorem altFreq_eq (q : ℕ) (k : Fin (q + 1)) :
    altFreq q k = if (k : ℕ) = 0 then 0 else ((-1 : ℝ) ^ (k : ℕ)) / 2 := by
  unfold altFreq; rfl

/-- Alternating frequency schedule matching Algorithm 1 / Theorem 2 (`main.tex:536`):
$\omega_0 = 0$ and $\omega_k = (-1)^{k-1} / 2$ for $1 \le k \le q$. -/
noncomputable def altFreqOp (q : ℕ) (k : Fin (q + 1)) : ℝ :=
  if (k : ℕ) = 0 then 0 else ((-1 : ℝ) ^ ((k : ℕ) - 1)) / 2

theorem altFreqOp_eq (q : ℕ) (k : Fin (q + 1)) :
    altFreqOp q k = if (k : ℕ) = 0 then 0 else ((-1 : ℝ) ^ ((k : ℕ) - 1)) / 2 := by
  unfold altFreqOp; rfl

theorem zyzGate_eq_su2Matrix (ζ η φ : ℝ) :
    zyzGate ζ η φ =
      su2Matrix ((Real.cos φ : ℂ) * Complex.exp (Complex.I * ζ))
        (-(Real.sin φ : ℂ) * Complex.exp (Complex.I * η)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change zyzGate ζ η φ 0 0 = su2Matrix _ _ 0 0
    rw [su2Matrix_apply_00]
    simp only [zyzGate, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliY_neg_eq,
      Matrix.of_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    rw [show Complex.exp (Complex.I * ((↑ζ + ↑η) / 2)) * Complex.cos ↑φ *
        Complex.exp (Complex.I * ((↑ζ - ↑η) / 2)) =
      Complex.cos ↑φ * (Complex.exp (Complex.I * ((↑ζ + ↑η) / 2)) *
        Complex.exp (Complex.I * ((↑ζ - ↑η) / 2))) by ring, ← Complex.exp_add]
    congr 2; ring
  · change zyzGate ζ η φ 0 1 = su2Matrix _ _ 0 1
    rw [su2Matrix_apply_01]
    simp only [zyzGate, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliY_neg_eq,
      Matrix.of_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    rw [show Complex.exp (Complex.I * ((↑ζ + ↑η) / 2)) * Complex.sin ↑φ *
        Complex.exp (-(Complex.I * ((↑ζ - ↑η) / 2))) =
      Complex.sin ↑φ * (Complex.exp (Complex.I * ((↑ζ + ↑η) / 2)) *
        Complex.exp (-(Complex.I * ((↑ζ - ↑η) / 2)))) by ring, ← Complex.exp_add]
    congr 2; ring
  · change zyzGate ζ η φ 1 0 = su2Matrix _ _ 1 0
    rw [su2Matrix_apply_10]
    simp only [zyzGate, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliY_neg_eq,
      Matrix.of_apply, star_neg, star_mul, Complex.star_def, ← Complex.exp_conj,
      Complex.conj_ofReal, map_mul, Complex.conj_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    rw [show Complex.exp (-(Complex.I * ((↑ζ + ↑η) / 2))) * Complex.sin ↑φ *
        Complex.exp (Complex.I * ((↑ζ - ↑η) / 2)) =
      Complex.sin ↑φ * (Complex.exp (-(Complex.I * ((↑ζ + ↑η) / 2))) *
        Complex.exp (Complex.I * ((↑ζ - ↑η) / 2))) by ring, ← Complex.exp_add]
    rw [mul_comm (Complex.exp (-(Complex.I * ↑η)))]
    congr 2; ring
  · change zyzGate ζ η φ 1 1 = su2Matrix _ _ 1 1
    rw [su2Matrix_apply_11]
    simp only [zyzGate, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliY_neg_eq,
      Matrix.of_apply, star_mul, Complex.star_def, ← Complex.exp_conj,
      Complex.conj_ofReal, map_mul, Complex.conj_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    rw [show Complex.exp (-(Complex.I * ((↑ζ + ↑η) / 2))) * Complex.cos ↑φ *
        Complex.exp (-(Complex.I * ((↑ζ - ↑η) / 2))) =
      Complex.cos ↑φ * (Complex.exp (-(Complex.I * ((↑ζ + ↑η) / 2))) *
        Complex.exp (-(Complex.I * ((↑ζ - ↑η) / 2)))) by ring, ← Complex.exp_add]
    rw [mul_comm (Complex.exp (-(Complex.I * ↑ζ)))]
    congr 2; ring

theorem zyzGate_mem_specialUnitaryGroup (ζ η φ : ℝ) :
    zyzGate ζ η φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold zyzGate
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (expPauliZ_mem_specialUnitaryGroup _)
      (expPauliY_mem_specialUnitaryGroup _))
    (expPauliZ_mem_specialUnitaryGroup _)

/-- Explicit matrix representation of $R(x, \omega, \boldsymbol{\xi})$ matching
Eqs. (462)–(474) (`eq:amais`, `main.tex:462-474`). -/
theorem qspGate_eq_su2Matrix (x ω : ℝ) (ξ : PulseParams) :
    let aPlus : ℂ := (Real.cos ξ.varphi : ℂ) * (Real.cos ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.zeta)
    let aMinus : ℂ := -((Real.sin ξ.varphi : ℂ) * (Real.sin ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.eta))
    let bPlus : ℂ := -((Real.cos ξ.varphi : ℂ) * (Real.sin ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.zeta))
    let bMinus : ℂ := -((Real.sin ξ.varphi : ℂ) * (Real.cos ξ.kappa : ℂ) *
      Complex.exp (Complex.I * ξ.eta))
    qspGate x ω ξ = su2Matrix
      (aPlus * Complex.exp (Complex.I * (ω * x : ℝ)) +
        aMinus * Complex.exp (-(Complex.I * (ω * x : ℝ))))
      (bPlus * Complex.exp (Complex.I * (ω * x : ℝ)) +
        bMinus * Complex.exp (-(Complex.I * (ω * x : ℝ)))) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j
  · change qspGate x ω ξ 0 0 = su2Matrix _ _ 0 0
    rw [su2Matrix_apply_00]
    simp only [qspGate, zyzGate_eq_su2Matrix, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq,
      expPauliY_neg_eq, su2Matrix_apply_00, su2Matrix_apply_01, Matrix.of_apply,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    ring
  · change qspGate x ω ξ 0 1 = su2Matrix _ _ 0 1
    rw [su2Matrix_apply_01]
    simp only [qspGate, zyzGate_eq_su2Matrix, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq,
      expPauliY_neg_eq, su2Matrix_apply_00, su2Matrix_apply_01, Matrix.of_apply,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    ring
  · change qspGate x ω ξ 1 0 = su2Matrix _ _ 1 0
    rw [su2Matrix_apply_10]
    simp only [qspGate, zyzGate_eq_su2Matrix, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq,
      expPauliY_neg_eq, su2Matrix_apply_10, su2Matrix_apply_11, Matrix.of_apply,
      star_add, star_neg, star_mul, Complex.star_def, ← Complex.exp_conj,
      Complex.conj_ofReal, map_mul, Complex.conj_I, map_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    ring
  · change qspGate x ω ξ 1 1 = su2Matrix _ _ 1 1
    rw [su2Matrix_apply_11]
    simp only [qspGate, zyzGate_eq_su2Matrix, Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq,
      expPauliY_neg_eq, su2Matrix_apply_10, su2Matrix_apply_11, Matrix.of_apply,
      star_add, star_neg, star_mul, Complex.star_def, ← Complex.exp_conj,
      Complex.conj_ofReal, map_mul, Complex.conj_I, map_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num
    ring

theorem qspGate_mem_specialUnitaryGroup (x ω : ℝ) (ξ : PulseParams) :
    qspGate x ω ξ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold qspGate
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (zyzGate_mem_specialUnitaryGroup _ _ _)
      (expPauliZ_mem_specialUnitaryGroup _))
    (expPauliY_mem_specialUnitaryGroup _)

theorem qspSeq_mem_specialUnitaryGroup (x : ℝ) (q : ℕ)
    (ω : Fin (q + 1) → ℝ) (Φ : Fin (q + 1) → PulseParams) :
    qspSeq x q ω Φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  induction q with
  | zero => exact qspGate_mem_specialUnitaryGroup x (ω 0) (Φ 0)
  | succ q ih =>
      exact Submonoid.mul_mem _ (qspGate_mem_specialUnitaryGroup _ _ _) (ih _ _)

/-- Unitarity bound $|\langle 0 | \mathcal{R}(x, \boldsymbol{\omega}, \boldsymbol{\Phi}) | 0
\rangle| \le 1$ (forward direction of Theorem 1, `lem:qsp2`). -/
theorem norm_qspSeq_zero_zero_le_one (x : ℝ) (q : ℕ)
    (ω : Fin (q + 1) → ℝ) (Φ : Fin (q + 1) → PulseParams) :
    ‖qspSeq x q ω Φ 0 0‖ ≤ 1 := by
  have hmem := Matrix.specialUnitaryGroup_le_unitaryGroup
    (qspSeq_mem_specialUnitaryGroup x q ω Φ)
  exact entry_norm_bound_of_unitary hmem 0 0

end Papers.arxiv_2206_02826
