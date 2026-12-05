module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghoon Lee, Doga Murat Kurkcuoglu,
   Gabriel Nathan Perdue, "Some aspects of noise in binary classification with quantum
   circuits", arXiv:2211.06492, https://arxiv.org/abs/2211.06492. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.LinearAlgebra.Matrix.Pauli
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Quantum Circuit, Measurement, Pauli, and Noise Definitions (`arXiv:2211.06492`)

This module defines the multi-qubit Hilbert space operators, first-qubit measurement probability,
centered binary classifier readout, Pauli matrices (reusing `PaperLib.LinearAlgebra.Matrix.Pauli`),
iterated single-qubit tensor products (reusing `PaperLib.LinearAlgebra.Matrix.WalshHadamard`),
single-qubit Pauli rotation gates via the matrix exponential `NormedSpace.exp`, and the
depolarizing Pauli noise distribution used throughout Lee, Kurkcuoglu, and Perdue
(`arXiv:2211.06492`, Sections 2–3).

## Main definitions

* `Papers.arxiv_2211_06492.firstQubitEquiv`, `Papers.arxiv_2211_06492.firstQubitKronecker`,
  `Papers.arxiv_2211_06492.firstQubitOnly`: splitting `Fin (2 ^ (n + 1))` into the first qubit
  and remaining `n` qubits, matching `Matrix.qubitTensor (n + 1)`.
* `Papers.arxiv_2211_06492.topBlock`, `Papers.arxiv_2211_06492.botBlock`: block decomposition
  `ψ = [Φ₁; Φ₂]` of an `(n + 1)`-qubit state vector in `EuclideanSpace ℂ (Fin (2 ^ (n + 1)))`.
* `Papers.arxiv_2211_06492.measOp`, `Papers.arxiv_2211_06492.measProb`,
  `Papers.arxiv_2211_06492.centeredMeas`, `Papers.arxiv_2211_06492.expectedMeasProb`,
  `Papers.arxiv_2211_06492.expectedCenteredMeas`: measurement operator $M_1$, probability
  $\mathbb{P}_\psi\{m^1 = 1\} = \langle \psi | M_1 | \psi \rangle$, centered readout
  $m(x) = \mathbb{P}\{m^1 = 1\} - 1/2$, and expected readouts under random noise.
* `Papers.arxiv_2211_06492.pauliMat`, `Papers.arxiv_2211_06492.pauliRotation`: standard Pauli
  matrices $\sigma_0, \sigma_1, \sigma_2, \sigma_3$ and coherent rotation gates
  $e^{-i (\theta/2) \sigma_j}$.
* `Papers.arxiv_2211_06492.pauliProb`, `Papers.arxiv_2211_06492.HasPauliLaw`: the depolarizing
  Pauli index distribution with probabilities $(1 - 3p, p, p, p)$.
-/

public section

namespace Papers.arxiv_2211_06492

open scoped Kronecker Matrix ComplexOrder

section MatrixAction

/-- Apply a square complex matrix `A` to a Euclidean state vector
`ψ : EuclideanSpace ℂ (Fin d)`. -/
def applyMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (A *ᵥ ψ.ofLp)

@[simp]
theorem applyMat_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d))
    (i : Fin d) :
    applyMat A ψ i = (A *ᵥ ψ.ofLp) i := by
  unfold applyMat
  rfl

@[simp]
theorem applyMat_one {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    applyMat (1 : Matrix (Fin d) (Fin d) ℂ) ψ = ψ := by
  ext i
  simp [applyMat]

@[simp]
theorem applyMat_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    applyMat (A * B) ψ = applyMat A (applyMat B ψ) := by
  ext i
  simp [applyMat, Matrix.mulVec_mulVec]

@[simp]
theorem applyMat_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ψ φ : EuclideanSpace ℂ (Fin d)) :
    applyMat A (ψ + φ) = applyMat A ψ + applyMat A φ := by
  ext i
  simp [applyMat, Matrix.mulVec_add]

@[simp]
theorem applyMat_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    applyMat A (c • ψ) = c • applyMat A ψ := by
  ext i
  simp [applyMat, Matrix.mulVec_smul]

/-- Adjoint identity $\langle A\psi, \varphi \rangle = \langle \psi, A^\dagger \varphi \rangle$
for Euclidean state vectors. -/
theorem inner_applyMat_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (applyMat A ψ) φ = inner ℂ ψ (applyMat Aᴴ φ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, applyMat]
  change φ.ofLp ⬝ᵥ star (A *ᵥ ψ.ofLp) = (Aᴴ *ᵥ φ.ofLp) ⬝ᵥ star ψ.ofLp
  rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Unitary matrices preserve inner products on `EuclideanSpace ℂ (Fin d)`. -/
theorem inner_applyMat_of_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ψ φ : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (applyMat U ψ) (applyMat U φ) = inner ℂ ψ φ := by
  rw [inner_applyMat_left, ← applyMat_mul]
  have hmul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hmul, applyMat_one]

/-- Unitary matrices preserve Euclidean norms on `EuclideanSpace ℂ (Fin d)`. -/
theorem norm_applyMat_of_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖applyMat U ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyMat U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 : RCLike.re (inner ℂ (applyMat U ψ) (applyMat U ψ)) = RCLike.re (inner ℂ ψ ψ) :=
      congr_arg RCLike.re (inner_applyMat_of_mem_unitaryGroup hU ψ ψ)
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at h1
    exact h1
  nlinarith [norm_nonneg (applyMat U ψ), norm_nonneg ψ]

/-- `applyMat A` is continuous in `ψ`. -/
@[fun_prop]
theorem continuous_applyMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (applyMat A) := by
  unfold applyMat
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℂ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

end MatrixAction

section FirstQubitSplit

/-- Canonical equivalence splitting a `2 ^ (n + 1)`-state index into the first qubit bit
(`Fin 2`) and the remaining `n`-qubit index (`Fin (2 ^ n)`), ordered big-endian. -/
def firstQubitEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ' (m := 2) (n := n)).symm)

@[simp]
theorem firstQubitEquiv_val (n : ℕ) (x : Fin 2 × Fin (2 ^ n)) :
    (firstQubitEquiv n x : ℕ) = x.1.val * 2 ^ n + x.2.val := by
  dsimp [firstQubitEquiv, finProdFinEquiv]
  ring

/-- Compatibility of `firstQubitEquiv` with `Matrix.bitsEquiv` from
`PaperLib.LinearAlgebra.Matrix.WalshHadamard`. -/
theorem firstQubitEquiv_bitsEquiv (n : ℕ) (b : Fin 2) (ρ : Fin n → Fin 2) :
    firstQubitEquiv n (b, Matrix.bitsEquiv n ρ) = Matrix.bitsEquiv (n + 1) (Fin.cons b ρ) := by
  apply Fin.ext
  rw [firstQubitEquiv_val, Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitsEquiv_val_eq_bitIndex,
    Matrix.bitIndex_def, Matrix.bitIndex_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.sub_zero, add_tsub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : n - j.succ.val = n - 1 - j.val := by
    simp only [Fin.val_succ]
    omega
  rw [hj]

/-- Top block $\Phi_1 \in \mathbb{C}^{2^n}$ (first qubit $|0\rangle$) of an `(n + 1)`-qubit
state vector. -/
def topBlock {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    EuclideanSpace ℂ (Fin (2 ^ n)) :=
  WithLp.toLp 2 fun k ↦ ψ (firstQubitEquiv n (0, k))

/-- Bottom block $\Phi_2 \in \mathbb{C}^{2^n}$ (first qubit $|1\rangle$) of an `(n + 1)`-qubit
state vector. -/
def botBlock {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    EuclideanSpace ℂ (Fin (2 ^ n)) :=
  WithLp.toLp 2 fun k ↦ ψ (firstQubitEquiv n (1, k))

@[simp]
theorem topBlock_apply {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) (k : Fin (2 ^ n)) :
    topBlock ψ k = ψ (firstQubitEquiv n (0, k)) := by
  unfold topBlock
  rfl

@[simp]
theorem botBlock_apply {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) (k : Fin (2 ^ n)) :
    botBlock ψ k = ψ (firstQubitEquiv n (1, k)) := by
  unfold botBlock
  rfl

/-- Squared Euclidean norm decomposes into the sum of squared norms of the top and bottom
blocks: $\|\psi\|^2 = \|\Phi_1\|^2 + \|\Phi_2\|^2$. -/
theorem norm_sq_eq_norm_sq_topBlock_add_botBlock {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    ‖ψ‖ ^ 2 = ‖topBlock ψ‖ ^ 2 + ‖botBlock ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp (firstQubitEquiv n), Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

/-- Kronecker product $A \otimes B$ of a single-qubit $2 \times 2$ matrix `A` on qubit 1 and an
`n`-qubit $2^n \times 2^n$ matrix `B` on qubits $2, \dots, n + 1$, reindexed to
`Fin (2 ^ (n + 1))`. -/
def firstQubitKronecker {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  (A ⊗ₖ B).reindex (firstQubitEquiv n) (firstQubitEquiv n)

@[simp]
theorem firstQubitKronecker_apply_equiv {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin 2 × Fin (2 ^ n)) :
    firstQubitKronecker A B (firstQubitEquiv n i) (firstQubitEquiv n j) =
      A i.1 j.1 * B i.2 j.2 := by
  simp [firstQubitKronecker]

@[simp]
theorem firstQubitKronecker_one {n : ℕ} :
    firstQubitKronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      1 := by
  rw [firstQubitKronecker, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

/-- Multiplicativity of `firstQubitKronecker`: $(A_1 \otimes B_1)(A_2 \otimes B_2) =
(A_1 A_2) \otimes (B_1 B_2)$. -/
theorem firstQubitKronecker_mul {n : ℕ} (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (B₁ B₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    firstQubitKronecker (A₁ * A₂) (B₁ * B₂) =
      firstQubitKronecker A₁ B₁ * firstQubitKronecker A₂ B₂ := by
  simp only [firstQubitKronecker, Matrix.mul_kronecker_mul, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

@[simp]
theorem firstQubitKronecker_conjTranspose {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (firstQubitKronecker A B)ᴴ = firstQubitKronecker Aᴴ Bᴴ := by
  ext i j
  obtain ⟨i', rfl⟩ := (firstQubitEquiv n).surjective i
  obtain ⟨j', rfl⟩ := (firstQubitEquiv n).surjective j
  simp [Matrix.conjTranspose_apply]

/-- Tensor product of unitary matrices is unitary. -/
theorem firstQubitKronecker_mem_unitaryGroup {n : ℕ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    firstQubitKronecker A B ∈ Matrix.unitaryGroup (Fin (2 ^ (n + 1))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    firstQubitKronecker_conjTranspose, ← firstQubitKronecker_mul]
  have hA' : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  have hB' : Bᴴ * B = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hB
  rw [hA', hB', firstQubitKronecker_one]

/-- Iterated qubit tensor product `Matrix.qubitTensor (n + 1) M` splits at the first qubit as
`firstQubitKronecker (M 0) (Matrix.qubitTensor n (fun j ↦ M j.succ))`. -/
theorem qubitTensor_succ_eq_firstQubitKronecker (n : ℕ)
    (M : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.qubitTensor (n + 1) M =
      firstQubitKronecker (M 0) (Matrix.qubitTensor n (fun j ↦ M j.succ)) := by
  ext i j
  obtain ⟨⟨bi, ki⟩, rfl⟩ := (firstQubitEquiv n).surjective i
  obtain ⟨⟨bj, kj⟩, rfl⟩ := (firstQubitEquiv n).surjective j
  obtain ⟨ρ, rfl⟩ := (Matrix.bitsEquiv n).surjective ki
  obtain ⟨σ, rfl⟩ := (Matrix.bitsEquiv n).surjective kj
  rw [firstQubitKronecker_apply_equiv, firstQubitEquiv_bitsEquiv, firstQubitEquiv_bitsEquiv,
    Matrix.qubitTensor_bitsEquiv_apply, Matrix.qubitTensor_bitsEquiv_apply, Fin.prod_univ_succ]
  simp

/-- Tensor product of single-qubit unitary gates is unitary. -/
theorem qubitTensor_mem_unitaryGroup {n : ℕ} {U : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.qubitTensor n U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.qubitTensor_conjTranspose, ← Matrix.qubitTensor_mul]
  have h1 : (fun i ↦ (U i)ᴴ * U i) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU i)
  rw [h1, Matrix.qubitTensor_one]

/-- First-qubit-only operator $A \otimes I_2 \otimes \cdots \otimes I_2 = A \otimes I_{2^n}$. -/
def firstQubitOnly {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  firstQubitKronecker A 1

/-- Expansion of `firstQubitOnly A` as `firstQubitKronecker A 1`. -/
theorem firstQubitOnly_eq_firstQubitKronecker {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) :
    firstQubitOnly (n := n) A = firstQubitKronecker A 1 := by
  unfold firstQubitOnly
  rfl

/-- `firstQubitOnly A` equals the iterated tensor product `A ⊗ I₂ ⊗ ⋯ ⊗ I₂`. -/
theorem firstQubitOnly_eq_qubitTensor {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) :
    firstQubitOnly (n := n) A =
      Matrix.qubitTensor (n + 1) (Fin.cons A fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [qubitTensor_succ_eq_firstQubitKronecker]
  simp [firstQubitOnly]

@[simp]
theorem firstQubitOnly_one {n : ℕ} :
    firstQubitOnly (n := n) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  firstQubitKronecker_one

theorem firstQubitOnly_mul {n : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    firstQubitOnly (n := n) (A * B) = firstQubitOnly A * firstQubitOnly B := by
  simpa [firstQubitOnly] using firstQubitKronecker_mul A B (1 : Matrix (Fin (2 ^ n)) _ ℂ) 1

@[simp]
theorem firstQubitOnly_conjTranspose {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (firstQubitOnly (n := n) A)ᴴ = firstQubitOnly Aᴴ := by
  simp [firstQubitOnly]

theorem firstQubitOnly_mem_unitaryGroup {n : ℕ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    firstQubitOnly (n := n) A ∈ Matrix.unitaryGroup (Fin (2 ^ (n + 1))) ℂ :=
  firstQubitKronecker_mem_unitaryGroup hA (Submonoid.one_mem _)

/-- Action of $A \otimes B$ on the top block $\Phi_1$. -/
theorem topBlock_applyMat_firstQubitKronecker {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    topBlock (applyMat (firstQubitKronecker A B) ψ) =
      A 0 0 • applyMat B (topBlock ψ) + A 0 1 • applyMat B (botBlock ψ) := by
  ext k
  simp only [topBlock_apply, applyMat_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (firstQubitEquiv n), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [firstQubitKronecker_apply_equiv, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Action of $A \otimes B$ on the bottom block $\Phi_2$. -/
theorem botBlock_applyMat_firstQubitKronecker {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    botBlock (applyMat (firstQubitKronecker A B) ψ) =
      A 1 0 • applyMat B (topBlock ψ) + A 1 1 • applyMat B (botBlock ψ) := by
  ext k
  simp only [botBlock_apply, applyMat_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (firstQubitEquiv n), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [firstQubitKronecker_apply_equiv, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Action of $A \otimes I_{2^n}$ on the top block $\Phi_1$. -/
theorem topBlock_applyMat_firstQubitOnly {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    topBlock (applyMat (firstQubitOnly A) ψ) =
      A 0 0 • topBlock ψ + A 0 1 • botBlock ψ := by
  rw [firstQubitOnly_eq_firstQubitKronecker, topBlock_applyMat_firstQubitKronecker,
    applyMat_one, applyMat_one]

/-- Action of $A \otimes I_{2^n}$ on the bottom block $\Phi_2$. -/
theorem botBlock_applyMat_firstQubitOnly {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    botBlock (applyMat (firstQubitOnly A) ψ) =
      A 1 0 • topBlock ψ + A 1 1 • botBlock ψ := by
  rw [firstQubitOnly_eq_firstQubitKronecker, botBlock_applyMat_firstQubitKronecker,
    applyMat_one, applyMat_one]

end FirstQubitSplit

section Measurement

/-- Single-qubit computational-basis excited-state projector
$|1\rangle\langle 1| = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$. -/
def projOne : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

@[simp]
theorem projOne_apply (i j : Fin 2) :
    projOne i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  unfold projOne
  rfl

theorem projOne_isHermitian : projOne.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem projOne_mul_self : projOne * projOne = projOne := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- First-qubit measurement operator
$M_1 = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix} \otimes I_2 \otimes \cdots \otimes I_2$
(`arXiv:2211.06492`, Section 2.1). -/
def measOp (n : ℕ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  firstQubitOnly projOne

/-- `measOp n` acts as `projOne` on the first qubit and identity on the remaining `n` qubits. -/
theorem measOp_eq_firstQubitOnly (n : ℕ) :
    measOp n = firstQubitOnly (n := n) projOne := by
  unfold measOp
  rfl

/-- Block-tensor representation of $M_1$ via `Matrix.qubitTensor`. -/
theorem measOp_eq_qubitTensor (n : ℕ) :
    measOp n =
      Matrix.qubitTensor (n + 1) (Fin.cons projOne fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  firstQubitOnly_eq_qubitTensor projOne

theorem measOp_isHermitian (n : ℕ) : (measOp n).IsHermitian := by
  rw [Matrix.IsHermitian, measOp, firstQubitOnly_conjTranspose, projOne_isHermitian]

theorem measOp_mul_self (n : ℕ) : measOp n * measOp n = measOp n := by
  rw [measOp, ← firstQubitOnly_mul, projOne_mul_self]

/-- Probability $\mathbb{P}_\psi\{m^1 = 1\} = \langle \psi | M_1 | \psi \rangle$ of measuring
$|1\rangle$ on the first qubit of state $\psi$. -/
noncomputable def measProb {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) : ℝ :=
  (inner ℂ ψ (applyMat (measOp n) ψ)).re

/-- Block norm formula $\mathbb{P}_\psi\{m^1 = 1\} = \|\Phi_2\|^2$. -/
theorem measProb_eq_norm_sq_botBlock {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    measProb ψ = ‖botBlock ψ‖ ^ 2 := by
  have htop : topBlock (applyMat (measOp n) ψ) = 0 := by
    rw [measOp, firstQubitOnly, topBlock_applyMat_firstQubitKronecker]
    simp
  have hbot : botBlock (applyMat (measOp n) ψ) = botBlock ψ := by
    rw [measOp, firstQubitOnly, botBlock_applyMat_firstQubitKronecker]
    simp
  have hinner : inner ℂ ψ (applyMat (measOp n) ψ) =
      inner ℂ (botBlock ψ) (botBlock ψ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [← Equiv.sum_comp (firstQubitEquiv n), Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ x : Fin (2 ^ n),
        applyMat (measOp n) ψ (firstQubitEquiv n (0, x)) *
          star (ψ (firstQubitEquiv n (0, x))) =
        0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : applyMat (measOp n) ψ (firstQubitEquiv n (0, k)) = 0 := by
        simpa [topBlock_apply] using congr_fun (congr_arg WithLp.ofLp htop) k
      rw [hk, zero_mul]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : applyMat (measOp n) ψ (firstQubitEquiv n (1, k)) = botBlock ψ k := by
      simpa [botBlock_apply] using congr_fun (congr_arg WithLp.ofLp hbot) k
    rw [hk]
    rfl
  rw [measProb, hinner]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (botBlock ψ)

/-- Quadratic-form identity
$\mathbb{P}_{A\psi}\{m^1 = 1\} = \mathrm{Re}\,\langle \psi | A^\dagger M_1 A | \psi \rangle$. -/
theorem measProb_applyMat_eq_inner {n : ℕ}
    (A : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    measProb (applyMat A ψ) = (inner ℂ ψ (applyMat (Aᴴ * measOp n * A) ψ)).re := by
  rw [measProb, inner_applyMat_left, ← applyMat_mul, ← applyMat_mul, Matrix.mul_assoc]

theorem measProb_nonneg {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    0 ≤ measProb ψ := by
  rw [measProb_eq_norm_sq_botBlock]
  exact sq_nonneg _

theorem measProb_le_norm_sq {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    measProb ψ ≤ ‖ψ‖ ^ 2 := by
  rw [measProb_eq_norm_sq_botBlock, norm_sq_eq_norm_sq_topBlock_add_botBlock]
  linarith [sq_nonneg ‖topBlock ψ‖]

/-- `measProb` is continuous on `EuclideanSpace ℂ (Fin (2 ^ (n + 1)))`. -/
@[fun_prop]
theorem continuous_measProb {n : ℕ} :
    Continuous (measProb (n := n)) := by
  unfold measProb
  exact Complex.continuous_re.comp (continuous_id.inner (continuous_applyMat (measOp n)))

/-- Centered first-qubit readout
$m(\psi) = \mathbb{P}_{W\psi}\{m^1 = 1\} - \frac{1}{2}$ (`arXiv:2211.06492`, Section 2.1). -/
noncomputable def centeredMeas {n : ℕ}
    (W : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) : ℝ :=
  measProb (applyMat W ψ) - 1 / 2

/-- Relation between `centeredMeas` and `measProb`. -/
theorem centeredMeas_eq_sub {n : ℕ}
    (W : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    centeredMeas W ψ = measProb (applyMat W ψ) - 1 / 2 := by
  unfold centeredMeas
  rfl

/-- For any unitary circuit `W` and unit state `ψ`, `centeredMeas W ψ ∈ [-1/2, 1/2]`. -/
theorem centeredMeas_mem_Icc {n : ℕ}
    {W : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin (2 ^ (n + 1))) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) :
    centeredMeas W ψ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have h0 : 0 ≤ measProb (applyMat W ψ) := measProb_nonneg _
  have h1 : measProb (applyMat W ψ) ≤ 1 := by
    calc measProb (applyMat W ψ) ≤ ‖applyMat W ψ‖ ^ 2 := measProb_le_norm_sq _
      _ = ‖ψ‖ ^ 2 := by rw [norm_applyMat_of_mem_unitaryGroup hW]
      _ = 1 := by rw [hψ]; norm_num
  constructor <;> simp only [centeredMeas] <;> linarith

/-- `centeredMeas W` is continuous in `ψ`. -/
@[fun_prop]
theorem continuous_centeredMeas {n : ℕ}
    (W : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) :
    Continuous (centeredMeas W) := by
  unfold centeredMeas
  exact (continuous_measProb.comp (continuous_applyMat W)).sub continuous_const

/-- Expected measurement probability $\mathbb{P}_{\psi_{\mathrm{rand}}}\{m^1 = 1\} =
\mathbb{E}[\mathbb{P}_{\psi_{\mathrm{rand}}}\{m^1 = 1 \mid \text{noise}\}]$ under random
noise. -/
noncomputable def expectedMeasProb {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ}
    (ψ : Ω → EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) : ℝ :=
  ∫ ω, measProb (ψ ω) ∂P

/-- Integral characterization of `expectedMeasProb`. -/
theorem expectedMeasProb_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ}
    (ψ : Ω → EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    expectedMeasProb P ψ = ∫ ω, measProb (ψ ω) ∂P := by
  unfold expectedMeasProb
  rfl

/-- Expected centered readout
$\tilde{m} = \mathbb{P}_{\psi_{\mathrm{rand}}}\{m^1 = 1\} - \frac{1}{2}$ under random noise
(`arXiv:2211.06492`, Section 2.2). -/
noncomputable def expectedCenteredMeas {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ}
    (ψ : Ω → EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) : ℝ :=
  expectedMeasProb P ψ - 1 / 2

/-- Relation between `expectedCenteredMeas` and `expectedMeasProb`. -/
theorem expectedCenteredMeas_eq_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ}
    (ψ : Ω → EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    expectedCenteredMeas P ψ = expectedMeasProb P ψ - 1 / 2 := by
  unfold expectedCenteredMeas
  rfl

end Measurement

section PauliGates

/-- Standard $2 \times 2$ Pauli matrices indexed by `Fin 4`: $\sigma_0 = I_2$, $\sigma_1 = X$,
$\sigma_2 = Y$, $\sigma_3 = Z$, reusing `PaperLib.LinearAlgebra.Matrix.Pauli`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => Matrix.pauliXFin ℂ
  | 2 => Matrix.pauliYFin
  | 3 => Matrix.pauliZFin ℂ

@[simp]
theorem pauliMat_zero : pauliMat 0 = 1 := by
  unfold pauliMat
  rfl

@[simp]
theorem pauliMat_one : pauliMat 1 = Matrix.pauliXFin ℂ := by
  unfold pauliMat
  rfl

@[simp]
theorem pauliMat_two : pauliMat 2 = Matrix.pauliYFin := by
  unfold pauliMat
  rfl

@[simp]
theorem pauliMat_three : pauliMat 3 = Matrix.pauliZFin ℂ := by
  unfold pauliMat
  rfl

@[simp]
theorem pauliMat_mul_self (j : Fin 4) : pauliMat j * pauliMat j = 1 := by
  fin_cases j
  · exact Matrix.one_mul 1
  · exact Matrix.pauliXFin_mul_pauliXFin ℂ
  · exact Matrix.pauliYFin_mul_pauliYFin
  · exact Matrix.pauliZFin_mul_pauliZFin ℂ

theorem pauliMat_isHermitian (j : Fin 4) : (pauliMat j).IsHermitian := by
  fin_cases j
  · exact Matrix.isHermitian_one
  · exact Matrix.isHermitian_pauliXFin ℂ
  · exact Matrix.isHermitian_pauliYFin
  · exact Matrix.isHermitian_pauliZFin ℂ

theorem pauliMat_mem_unitaryGroup (j : Fin 4) :
    pauliMat j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliMat_isHermitian j,
    pauliMat_mul_self j]

/-- Pauli twirling / depolarizing identity:
$\sum_{j=0}^3 \sigma_j B \sigma_j = 2\,\mathrm{tr}(B)\,I_2$ for any $2 \times 2$ complex matrix
`B`. -/
theorem sum_pauliMat_conj (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ j : Fin 4, pauliMat j * B * pauliMat j = (2 * B.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i k
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;>
    simp [pauliMat, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
  · linear_combination -B 1 1 * Complex.I_sq
  · linear_combination B 1 0 * Complex.I_sq
  · linear_combination B 0 1 * Complex.I_sq
  · linear_combination -B 0 0 * Complex.I_sq

/-- Single-qubit coherent rotation gate $e^{-i \frac{\theta}{2} \sigma_j}$ defined via the
matrix exponential `NormedSpace.exp` (`arXiv:2211.06492`, Equation (3)). -/
noncomputable def pauliRotation (j : Fin 4) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliMat j)

private theorem exp_neg_I_mul_real (α : ℝ) :
    NormedSpace.exp (-Complex.I * (α : ℂ)) = (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
  have h1 : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.exp_eq_exp_ℂ.symm, h1, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem exp_pos_I_mul_real (α : ℝ) :
    NormedSpace.exp (Complex.I * (α : ℂ)) = (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ.symm, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

private theorem exp_neg_I_smul_diag_one_neg_one (α : ℝ) :
    NormedSpace.exp ((-Complex.I * (α : ℂ)) • Matrix.diagonal (![1, -1] : Fin 2 → ℂ)) =
      (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin α : ℂ)) • Matrix.diagonal (![1, -1] : Fin 2 → ℂ) := by
  have hsmul : (-Complex.I * (α : ℂ)) • Matrix.diagonal (![1, -1] : Fin 2 → ℂ) =
      Matrix.diagonal ![-Complex.I * (α : ℂ), Complex.I * (α : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal]
  have h0 : NormedSpace.exp (-(Complex.I * (α : ℂ))) =
      (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
    simpa [neg_mul] using exp_neg_I_mul_real α
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pi.exp_def, h0, exp_pos_I_mul_real]

private theorem exp_conj_helper (P Q : Matrix (Fin 2) (Fin 2) ℂ) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (P * A * Q) = P * NormedSpace.exp A * Q := by
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  simpa [u] using Matrix.exp_units_conj u A

private theorem exp_conj_pauli (P Q A : Matrix (Fin 2) (Fin 2) ℂ) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (hA : A = P * Matrix.diagonal (![1, -1] : Fin 2 → ℂ) * Q) (α : ℝ) :
    NormedSpace.exp ((-Complex.I * (α : ℂ)) • A) =
      (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin α : ℂ)) • A := by
  have hsmul : (-Complex.I * (α : ℂ)) • A =
      P * ((-Complex.I * (α : ℂ)) • Matrix.diagonal (![1, -1] : Fin 2 → ℂ)) * Q := by
    rw [hA, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul, exp_conj_helper P Q hPQ hQP, exp_neg_I_smul_diag_one_neg_one α,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ,
    Matrix.mul_smul, Matrix.smul_mul, ← hA]

/-- Closed-form Euler formula for `pauliRotation`:
$e^{-i \frac{\theta}{2} \sigma_j} = \cos(\theta/2) I_2 - i \sin(\theta/2) \sigma_j$ for every
$j \in \{0, 1, 2, 3\}$. -/
theorem pauliRotation_eq (j : Fin 4) (θ : ℝ) :
    pauliRotation j θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliMat j := by
  unfold pauliRotation
  set α : ℝ := θ / 2
  fin_cases j
  · change NormedSpace.exp ((-Complex.I * (α : ℂ)) • pauliMat 0) =
      (Real.cos α : ℂ) • 1 - (Complex.I * (Real.sin α : ℂ)) • pauliMat 0
    have h1 : (-Complex.I * (α : ℂ)) • pauliMat 0 =
        Matrix.diagonal ![-Complex.I * (α : ℂ), -Complex.I * (α : ℂ)] := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [pauliMat]
    have h0 : NormedSpace.exp (-(Complex.I * (α : ℂ))) =
        (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
      simpa [neg_mul] using exp_neg_I_mul_real α
    rw [h1, Matrix.exp_diagonal]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [pauliMat, Pi.exp_def, h0]
  · change NormedSpace.exp ((-Complex.I * (α : ℂ)) • pauliMat 1) =
      (Real.cos α : ℂ) • 1 - (Complex.I * (Real.sin α : ℂ)) • pauliMat 1
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k ↦ if i = 1 ∧ k = 1 then -1 else 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • P
    refine exp_conj_pauli P Q (pauliMat 1) ?_ ?_ ?_ α
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [pauliMat, P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · change NormedSpace.exp ((-Complex.I * (α : ℂ)) • pauliMat 2) =
      (Real.cos α : ℂ) • 1 - (Complex.I * (Real.sin α : ℂ)) • pauliMat 2
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i k ↦ if i = 0 then 1 else if k = 0 then Complex.I else -Complex.I
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      ((2 : ℂ)⁻¹) • Matrix.of fun i k ↦
        if k = 0 then 1 else if i = 0 then -Complex.I else Complex.I
    refine exp_conj_pauli P Q (pauliMat 2) ?_ ?_ ?_ α
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Complex.I_sq] <;> norm_num
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp [pauliMat, P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  · change NormedSpace.exp ((-Complex.I * (α : ℂ)) • pauliMat 3) =
      (Real.cos α : ℂ) • 1 - (Complex.I * (Real.sin α : ℂ)) • pauliMat 3
    have hz : pauliMat 3 = Matrix.diagonal (![1, -1] : Fin 2 → ℂ) := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [pauliMat]
    rw [hz, exp_neg_I_smul_diag_one_neg_one α]

@[simp]
theorem pauliRotation_conjTranspose (j : Fin 4) (θ : ℝ) :
    (pauliRotation j θ)ᴴ = pauliRotation j (-θ) := by
  rw [pauliRotation_eq, pauliRotation_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, pauliMat_isHermitian j]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul]

theorem pauliRotation_mem_unitaryGroup (j : Fin 4) (θ : ℝ) :
    pauliRotation j θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliRotation_conjTranspose,
    pauliRotation_eq, pauliRotation_eq]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add]
  have hmul :
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliMat j) *
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliMat j) =
      (((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, pauliMat_mul_self]
    ext i k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(Real.sin (θ / 2) : ℂ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i k *
      Complex.I_sq
  rw [hmul]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [htrig, one_smul]

/-- `pauliRotation j` is continuous in the angle `θ`. -/
@[fun_prop]
theorem continuous_pauliRotation (j : Fin 4) : Continuous (pauliRotation j) := by
  have hfun : pauliRotation j = fun θ ↦
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliMat j :=
    funext (pauliRotation_eq j)
  rw [hfun]
  have h1 : Continuous fun θ : ℝ ↦ (Real.cos (θ / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.div_const 2))
  have h2 : Continuous fun θ : ℝ ↦ Complex.I * (Real.sin (θ / 2) : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.div_const 2)))
  exact (h1.smul continuous_const).sub (h2.smul continuous_const)

end PauliGates

section DepolarizingLaw

/-- Depolarizing Pauli error probabilities $(1 - 3p, p, p, p)$ on `Fin 4`
(`arXiv:2211.06492`, Equations (2), (3), and Assumption 1). -/
def pauliProb (p : ℝ) : Fin 4 → ℝ :=
  fun j ↦ if j = 0 then 1 - 3 * p else p

@[simp]
theorem pauliProb_zero (p : ℝ) : pauliProb p 0 = 1 - 3 * p := by
  unfold pauliProb
  rfl

@[simp]
theorem pauliProb_one (p : ℝ) : pauliProb p 1 = p := by
  unfold pauliProb
  rfl

@[simp]
theorem pauliProb_two (p : ℝ) : pauliProb p 2 = p := by
  unfold pauliProb
  rfl

@[simp]
theorem pauliProb_three (p : ℝ) : pauliProb p 3 = p := by
  unfold pauliProb
  rfl

theorem sum_pauliProb (p : ℝ) : ∑ j : Fin 4, pauliProb p j = 1 := by
  rw [Fin.sum_univ_four]
  simp only [pauliProb_zero, pauliProb_one, pauliProb_two, pauliProb_three]
  ring

/-- A `Fin 4`-valued random variable `C` has the depolarizing Pauli distribution with parameter `p`
under measure `P` if $\mathbb{P}\{C = 0\} = 1 - 3p$ and $\mathbb{P}\{C = j\} = p$ for
$j \in \{1, 2, 3\}$. -/
def HasPauliLaw {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (C : Ω → Fin 4) (p : ℝ) : Prop :=
  ∀ j : Fin 4, P.real (C ⁻¹' {j}) = pauliProb p j

/-- Pointwise evaluation of a `HasPauliLaw` hypothesis on `j : Fin 4`. -/
theorem HasPauliLaw.apply {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {C : Ω → Fin 4} {p : ℝ} (h : HasPauliLaw P C p) (j : Fin 4) :
    P.real (C ⁻¹' {j}) = pauliProb p j :=
  h j

/-- Constructing `HasPauliLaw` from pointwise probabilities on `Fin 4`. -/
theorem hasPauliLaw_of_forall {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {C : Ω → Fin 4} {p : ℝ} (h : ∀ j : Fin 4, P.real (C ⁻¹' {j}) = pauliProb p j) :
    HasPauliLaw P C p :=
  h

theorem HasPauliLaw.nonneg {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {C : Ω → Fin 4} {p : ℝ} (h : HasPauliLaw P C p) :
    0 ≤ p := by
  have h1 := h 1
  rw [pauliProb_one] at h1
  rw [← h1]
  exact MeasureTheory.measureReal_nonneg

theorem HasPauliLaw.le_one_third {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {C : Ω → Fin 4} {p : ℝ} (h : HasPauliLaw P C p) :
    p ≤ 1 / 3 := by
  have h0 := h 0
  rw [pauliProb_zero] at h0
  have hnn : 0 ≤ P.real (C ⁻¹' {0}) := MeasureTheory.measureReal_nonneg
  linarith

/-- Explicit depolarizing Pauli measure on `Fin 4` assigning mass `1 - 3p` to `0` and mass `p` to
each of `1, 2, 3`. -/
noncomputable def pauliMeasure (p : ℝ) : MeasureTheory.Measure (Fin 4) :=
  MeasureTheory.Measure.sum fun j : Fin 4 ↦
    ENNReal.ofReal (pauliProb p j) • MeasureTheory.Measure.dirac j

theorem pauliMeasure_singleton (p : ℝ) (j : Fin 4) :
    pauliMeasure p {j} = ENNReal.ofReal (pauliProb p j) := by
  rw [pauliMeasure, MeasureTheory.Measure.sum_apply _ (MeasurableSet.singleton j),
    tsum_eq_single j]
  · simp
  · intro i hi
    simp [hi.symm]

theorem pauliMeasure_univ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    pauliMeasure p Set.univ = 1 := by
  rw [pauliMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hnn : ∀ j : Fin 4, 0 ≤ pauliProb p j := fun j ↦ by
    fin_cases j <;> simp [pauliProb_zero, pauliProb_one, pauliProb_two, pauliProb_three] <;>
      linarith
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), sum_pauliProb p, ENNReal.ofReal_one]

theorem isProbabilityMeasure_pauliMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    MeasureTheory.IsProbabilityMeasure (pauliMeasure p) :=
  ⟨pauliMeasure_univ p hp0 hp1⟩

end DepolarizingLaw

end Papers.arxiv_2211_06492
