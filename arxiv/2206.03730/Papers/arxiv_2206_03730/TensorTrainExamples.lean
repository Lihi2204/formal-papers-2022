module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Papers.arxiv_2206_03730.TimeOrderedDiscretization

/-!
# Time-Dependent and NMR Benchmark Generators and Exact Tensor Train Ranks

This file formalizes the remaining non-autonomous matrix and nuclear magnetic resonance (NMR)
Hamiltonian benchmarks of `arXiv:2206.03730v1` (Sections 5.2.2, 5.3.2, and 5.3.3), bridges 4-mode
tensors `Tensor4` to `TensorTrain.TTDecomposition` (Section 5.4), formalizes nonzero counts and
Tensor Train compression factors, and proves that every time-separable `S`-term matrix ODE
generator yields an exact 4-mode Tensor Train representation of bond ranks `(1, N, S, M, 1)`
independent of oscillation frequencies, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.timeDepExampleMatrix`,
  `Papers.arxiv_2206_03730.timeDepExampleMatrix_eq_sum_smul`,
  `Papers.arxiv_2206_03730.continuous_timeDepExampleMatrix`: the `5 × 5` non-autonomous benchmark
  generator of Section 5.2.2, its 3-term time-separable decomposition, and continuity.
* `Papers.arxiv_2206_03730.masStrongHamiltonian`,
  `Papers.arxiv_2206_03730.continuous_masStrongHamiltonian`,
  `Papers.arxiv_2206_03730.pulseWaveHamiltonian`,
  `Papers.arxiv_2206_03730.continuous_pulseWaveHamiltonian`: strong-coupling magic-angle spinning
  (MAS) and pulse-wave NMR Hamiltonians (Sections 5.3.2–5.3.3) and continuity of their Schrödinger
  ODE generators.
* `Papers.arxiv_2206_03730.tensor4ModeShape`, `Papers.arxiv_2206_03730.tensor4ToTTArray`,
  `Papers.arxiv_2206_03730.ttEval_four_eq_slice_mul`,
  `Papers.arxiv_2206_03730.storageCount_four`,
  `Papers.arxiv_2206_03730.storageCount_four_le_four_mul_sq`,
  `Papers.arxiv_2206_03730.tensor4Nnz`, `Papers.arxiv_2206_03730.ttCompressionFactor`:
  4-mode Tensor Train array bridge, 4-core matrix-chain evaluation formula, storage count bounds,
  nonzero entry count `nnz(𝒜)`, and compression factor.
* `Papers.arxiv_2206_03730.admitsTTWithRanks_discretizeMatrixODE_sum`,
  `Papers.arxiv_2206_03730.admitsTTWithRanks_discretizeMatrixODE_const`,
  `Papers.arxiv_2206_03730.admitsTTWithRanks_constExampleMatrix`,
  `Papers.arxiv_2206_03730.admitsTTWithRanks_timeDepExampleMatrix`,
  `Papers.arxiv_2206_03730.admitsTTWithRanks_masWeakHamiltonian`,
  `Papers.arxiv_2206_03730.admitsTTWithRanks_masStrongHamiltonian`,
  `Papers.arxiv_2206_03730.admitsTTWithRanks_pulseWaveHamiltonian`,
  `Papers.arxiv_2206_03730.storageCount_four_spin_rank_two`,
  `Papers.arxiv_2206_03730.masWeak_four_spin_tt_compression`: exact low-rank Tensor Train
  decompositions for time-separable discretized ODEs, benchmark instantiations, and exact storage
  and compression-factor verification for the four-spin MAS weak-coupling tensor.

## Source correspondence

* Section 5.2.2 (lines 746–760 in `arXiv:2206.03730v1`): `timeDepExampleMatrix`,
  `timeDepCoeff`, `timeDepBasisMatrix`, `timeDepExampleMatrix_eq_sum_smul`,
  `continuous_timeDepExampleMatrix`.
* Section 5.3.2 (lines 889–895 in `arXiv:2206.03730v1`): `masStrongHamiltonian`,
  `continuous_masStrongHamiltonian`, `continuous_schrodingerGenerator_masStrongHamiltonian`,
  `masWeakHamiltonian_eq_masStrongHamiltonian`.
* Section 5.3.3 (lines 922–928 in `arXiv:2206.03730v1`): `pulseWaveHamiltonian`,
  `continuous_pulseWaveHamiltonian`, `continuous_schrodingerGenerator_pulseWaveHamiltonian`.
* Section 5.4 (`sec:TT_ranks`, `eq:TT_format_4`, Tables `table:expA`–`table:expC`, lines 958–1078
  in `arXiv:2206.03730v1`): `tensor4ModeShape`, `tensor4ToTTArray`, `ttEval_four_eq_slice_mul`,
  `storageCount_four`, `storageCount_four_le_four_mul_sq`, `tensor4Nnz`, `tensor4Nnz_pos_iff`,
  `ttCompressionFactor`, `admitsTTWithRanks_discretizeMatrixODE_sum`,
  `admitsTTWithRanks_discretizeMatrixODE_const`, `admitsTTWithRanks_constExampleMatrix`,
  `admitsTTWithRanks_timeDepExampleMatrix`, `admitsTTWithRanks_masWeakHamiltonian`,
  `admitsTTWithRanks_masWeakHamiltonian_zero_gamma`, `admitsTTWithRanks_masStrongHamiltonian`,
  `admitsTTWithRanks_pulseWaveHamiltonian`, `storageCount_four_spin_rank_two`,
  `tensor4Nnz_discretizeMatrixODE_of_isDiag`, `masWeak_four_spin_tt_compression`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### 1. Time-Dependent and NMR Benchmark Generators -/

section BenchmarkGenerators

/-- The `5 × 5` non-autonomous benchmark matrix path `Ã(t)` with entries formed from constants,
linear multiples of `t`, and `cos t` along the main diagonal. -/
noncomputable def timeDepExampleMatrix (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of ![![(Real.cos t : ℂ), 0, 1, 2, 1],
    ![0, ((Real.cos t - t : ℝ) : ℂ), ((1 - 3 * t : ℝ) : ℂ), (t : ℂ), 0],
    ![0, (t : ℂ), ((2 * t + Real.cos t : ℝ) : ℂ), 0, 0],
    ![0, 1, ((2 * t + 1 : ℝ) : ℂ), ((t + Real.cos t : ℝ) : ℂ), (t : ℂ)],
    ![(t : ℂ), ((-t - 1 : ℝ) : ℂ), ((-6 * t - 1 : ℝ) : ℂ), ((1 - 2 * t : ℝ) : ℂ),
      ((Real.cos t - 2 * t : ℝ) : ℂ)]]

theorem timeDepExampleMatrix_def (t : ℝ) :
    timeDepExampleMatrix t = Matrix.of ![![(Real.cos t : ℂ), 0, 1, 2, 1],
      ![0, ((Real.cos t - t : ℝ) : ℂ), ((1 - 3 * t : ℝ) : ℂ), (t : ℂ), 0],
      ![0, (t : ℂ), ((2 * t + Real.cos t : ℝ) : ℂ), 0, 0],
      ![0, 1, ((2 * t + 1 : ℝ) : ℂ), ((t + Real.cos t : ℝ) : ℂ), (t : ℂ)],
      ![(t : ℂ), ((-t - 1 : ℝ) : ℂ), ((-6 * t - 1 : ℝ) : ℂ), ((1 - 2 * t : ℝ) : ℂ),
        ((Real.cos t - 2 * t : ℝ) : ℂ)]] := by rfl

/-- Scalar basis functions `(1, t, cos t)` for the 3-term separable expansion of
`timeDepExampleMatrix`. -/
noncomputable def timeDepCoeff (s : Fin 3) (t : ℝ) : ℂ := ![1, (t : ℂ), (Real.cos t : ℂ)] s

@[simp, grind =] theorem timeDepCoeff_zero (t : ℝ) : timeDepCoeff 0 t = 1 := by rfl
@[simp, grind =] theorem timeDepCoeff_one (t : ℝ) : timeDepCoeff 1 t = (t : ℂ) := by rfl
@[simp, grind =] theorem timeDepCoeff_two (t : ℝ) : timeDepCoeff 2 t = (Real.cos t : ℂ) := by rfl

/-- Constant `5 × 5` coefficient matrices `(B₀, B₁, I₅)` corresponding to `(1, t, cos t)` in the
separable expansion of `timeDepExampleMatrix`. -/
def timeDepBasisMatrix (s : Fin 3) : Matrix (Fin 5) (Fin 5) ℂ :=
  ![Matrix.of ![![0, 0, 1, 2, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0], ![0, -1, -1, 1, 0]],
    Matrix.of ![![0, 0, 0, 0, 0], ![0, -1, -3, 1, 0], ![0, 1, 2, 0, 0],
      ![0, 0, 2, 1, 1], ![1, -1, -6, -2, -2]],
    (1 : Matrix (Fin 5) (Fin 5) ℂ)] s

/-- Exact 3-term time-separable decomposition `timeDepExampleMatrix t = ∑ s, f_s(t) • B_s`. -/
theorem timeDepExampleMatrix_eq_sum_smul (t : ℝ) :
    timeDepExampleMatrix t = ∑ s : Fin 3, timeDepCoeff s t • timeDepBasisMatrix s := by
  ext i j; rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [timeDepExampleMatrix, timeDepCoeff, timeDepBasisMatrix, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

/-- Continuity of the `5 × 5` time-dependent benchmark matrix path `timeDepExampleMatrix`. -/
theorem continuous_timeDepExampleMatrix : Continuous timeDepExampleMatrix := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> (dsimp [timeDepExampleMatrix]; fun_prop)

/-- Continuity of `schrodingerGenerator H` whenever the Hamiltonian path `H` is continuous. -/
theorem continuous_schrodingerGenerator {N : ℕ} {H : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hH : Continuous H) : Continuous (schrodingerGenerator H) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [schrodingerGenerator_apply]
  exact continuous_const.mul (hH.matrix_elem j k)

/-- Strong-coupling magic-angle spinning (MAS) NMR Hamiltonian
`H(t) = diag(α) + cos(2π ν t) • B + cos(4π ν t) • C` for `α : Fin N → ℝ` and real coupling
matrices `B, C : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def masStrongHamiltonian {N : ℕ} (α : Fin N → ℝ)
    (B C : Matrix (Fin N) (Fin N) ℝ) (ν t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ (α k : ℂ)) +
    (Real.cos (2 * Real.pi * ν * t) : ℂ) • B.map Complex.ofReal +
    (Real.cos (4 * Real.pi * ν * t) : ℂ) • C.map Complex.ofReal

theorem masStrongHamiltonian_def {N : ℕ} (α : Fin N → ℝ) (B C : Matrix (Fin N) (Fin N) ℝ)
    (ν t : ℝ) :
    masStrongHamiltonian α B C ν t =
      Matrix.diagonal (fun k ↦ (α k : ℂ)) +
        (Real.cos (2 * Real.pi * ν * t) : ℂ) • B.map Complex.ofReal +
        (Real.cos (4 * Real.pi * ν * t) : ℂ) • C.map Complex.ofReal := by rfl

@[simp, grind =]
theorem masStrongHamiltonian_apply {N : ℕ} (α : Fin N → ℝ) (B C : Matrix (Fin N) (Fin N) ℝ)
    (ν t : ℝ) (j k : Fin N) :
    masStrongHamiltonian α B C ν t j k =
      (if j = k then (α j : ℂ) else 0) +
        (Real.cos (2 * Real.pi * ν * t) : ℂ) * (B j k : ℂ) +
        (Real.cos (4 * Real.pi * ν * t) : ℂ) * (C j k : ℂ) := by
  simp [masStrongHamiltonian, Matrix.diagonal_apply]

/-- The diagonal weak-coupling MAS Hamiltonian is the special case of `masStrongHamiltonian` with
diagonal coupling matrices `Matrix.diagonal β` and `Matrix.diagonal γ`. -/
theorem masWeakHamiltonian_eq_masStrongHamiltonian {N : ℕ} (α β γ : Fin N → ℝ) (ν t : ℝ) :
    masWeakHamiltonian α β γ ν t =
      masStrongHamiltonian α (Matrix.diagonal β) (Matrix.diagonal γ) ν t := by
  ext j k; rw [masWeakHamiltonian_def, masStrongHamiltonian_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [Matrix.diagonal_apply_eq, ↓reduceIte]; push_cast; ring
  · simp [hjk]

/-- Continuity of `t ↦ masStrongHamiltonian α B C ν t`. -/
theorem continuous_masStrongHamiltonian {N : ℕ} (α : Fin N → ℝ)
    (B C : Matrix (Fin N) (Fin N) ℝ) (ν : ℝ) :
    Continuous (masStrongHamiltonian α B C ν) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [masStrongHamiltonian_apply]; fun_prop

/-- Continuity of the Schrödinger ODE generator associated with `masStrongHamiltonian`. -/
theorem continuous_schrodingerGenerator_masStrongHamiltonian {N : ℕ} (α : Fin N → ℝ)
    (B C : Matrix (Fin N) (Fin N) ℝ) (ν : ℝ) :
    Continuous (schrodingerGenerator (masStrongHamiltonian α B C ν)) :=
  continuous_schrodingerGenerator (continuous_masStrongHamiltonian α B C ν)

/-- NMR Hamiltonian for uncoupled spins driven by a multi-frequency pulse wave:
`H(t) = diag(α) + (1/2 + cos(4t) + sin(10t) - (2/5) sin(16t)) • B +
(sin(4t) + cos(8t) + 2 sin(12t)) • C` with real `B` and complex `C`. -/
noncomputable def pulseWaveHamiltonian {N : ℕ} (α : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (C : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ (α k : ℂ)) +
    ((1 / 2 + Real.cos (4 * t) + Real.sin (10 * t) - (2 / 5) * Real.sin (16 * t) : ℝ) : ℂ) •
      B.map Complex.ofReal +
    ((Real.sin (4 * t) + Real.cos (8 * t) + 2 * Real.sin (12 * t) : ℝ) : ℂ) • C

theorem pulseWaveHamiltonian_def {N : ℕ} (α : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (C : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    pulseWaveHamiltonian α B C t =
      Matrix.diagonal (fun k ↦ (α k : ℂ)) +
        ((1 / 2 + Real.cos (4 * t) + Real.sin (10 * t) - (2 / 5) * Real.sin (16 * t) : ℝ) : ℂ) •
          B.map Complex.ofReal +
        ((Real.sin (4 * t) + Real.cos (8 * t) + 2 * Real.sin (12 * t) : ℝ) : ℂ) • C := by rfl

@[simp, grind =]
theorem pulseWaveHamiltonian_apply {N : ℕ} (α : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (C : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (j k : Fin N) :
    pulseWaveHamiltonian α B C t j k =
      (if j = k then (α j : ℂ) else 0) +
        ((1 / 2 + Real.cos (4 * t) + Real.sin (10 * t) - (2 / 5) * Real.sin (16 * t) : ℝ) : ℂ) *
          (B j k : ℂ) +
        ((Real.sin (4 * t) + Real.cos (8 * t) + 2 * Real.sin (12 * t) : ℝ) : ℂ) * C j k := by
  simp [pulseWaveHamiltonian, Matrix.diagonal_apply]

/-- Continuity of `t ↦ pulseWaveHamiltonian α B C t`. -/
theorem continuous_pulseWaveHamiltonian {N : ℕ} (α : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (pulseWaveHamiltonian α B C) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [pulseWaveHamiltonian_apply]; fun_prop

/-- Continuity of the Schrödinger ODE generator associated with `pulseWaveHamiltonian`. -/
theorem continuous_schrodingerGenerator_pulseWaveHamiltonian {N : ℕ} (α : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (schrodingerGenerator (pulseWaveHamiltonian α B C)) :=
  continuous_schrodingerGenerator (continuous_pulseWaveHamiltonian α B C)

end BenchmarkGenerators

/-! ### 2. 4-Mode Tensor Train Bridge, Storage Count, and Compression Factor -/

section TensorTrainBridge

/-- Mode-dimension tuple `![N₁, N₂, M, M]` of a 4-mode tensor `Tensor4 R N₁ N₂ M`. -/
@[expose]
def tensor4ModeShape (N₁ N₂ M : ℕ) : Fin 4 → ℕ := ![N₁, N₂, M, M]

theorem tensor4ModeShape_def (N₁ N₂ M : ℕ) : tensor4ModeShape N₁ N₂ M = ![N₁, N₂, M, M] := by rfl
@[simp, grind =] theorem tensor4ModeShape_zero (N₁ N₂ M : ℕ) : tensor4ModeShape N₁ N₂ M 0 = N₁ :=
  rfl
@[simp, grind =] theorem tensor4ModeShape_one (N₁ N₂ M : ℕ) : tensor4ModeShape N₁ N₂ M 1 = N₂ :=
  rfl
@[simp, grind =] theorem tensor4ModeShape_two (N₁ N₂ M : ℕ) : tensor4ModeShape N₁ N₂ M 2 = M := rfl
@[simp, grind =] theorem tensor4ModeShape_three (N₁ N₂ M : ℕ) : tensor4ModeShape N₁ N₂ M 3 = M :=
  rfl

/-- Reindexes a 4-mode tensor `𝒜 : Tensor4 R N₁ N₂ M` as a multi-index array on
`tensor4ModeShape N₁ N₂ M` for `TensorTrain.TTDecomposition` and `TensorTrain.AdmitsTTWithRanks`. -/
def tensor4ToTTArray {R : Type*} {N₁ N₂ M : ℕ} (𝒜 : Tensor4 R N₁ N₂ M)
    (i : (p : Fin 4) → Fin (tensor4ModeShape N₁ N₂ M p)) : R :=
  𝒜 (i 0) (i 1) (i 2) (i 3)

@[simp, grind =]
theorem tensor4ToTTArray_apply {R : Type*} {N₁ N₂ M : ℕ} (𝒜 : Tensor4 R N₁ N₂ M)
    (i : (p : Fin 4) → Fin (tensor4ModeShape N₁ N₂ M p)) :
    tensor4ToTTArray 𝒜 i = 𝒜 (i 0) (i 1) (i 2) (i 3) := by rfl

/-- Four-core matrix-chain evaluation formula for a 4-mode Tensor Train decomposition:
`T.eval i = (G_0(i_0) * G_1(i_1) * G_2(i_2) * G_3(i_3))_{0, 0}`. -/
theorem ttEval_four_eq_slice_mul {R : Type*} [Semiring R] {n : Fin 4 → ℕ} {r : Fin 5 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 4))] (T : TensorTrain.TTDecomposition 4 n r R)
    (i : (p : Fin 4) → Fin (n p)) :
    T.eval i =
      (T.slice ⟨0, Nat.zero_lt_succ 3⟩ (i 0) *
        T.slice ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ (i 1) *
        T.slice ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩ (i 2) *
        T.slice ⟨3, Nat.lt_succ_self 3⟩ (i 3))
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last 4))⟩ := by
  rw [TensorTrain.TTDecomposition.eval_def]
  simp only [TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul]
  rfl

/-- Explicit 4-term sum expansion of `TensorTrain.storageCount 4 n r`. -/
theorem storageCount_four (n : Fin 4 → ℕ) (r : Fin 5 → ℕ) :
    TensorTrain.storageCount 4 n r =
      r 0 * n 0 * r 1 + r 1 * n 1 * r 2 + r 2 * n 2 * r 3 + r 3 * n 3 * r 4 := by
  rw [TensorTrain.storageCount_def, Fin.sum_univ_four]; rfl

/-- Uniform upper bound `storageCount 4 n r ≤ 4 * nMax * rMax ^ 2` when all mode sizes are bounded
by `nMax` and all TT ranks are bounded by `rMax`. -/
theorem storageCount_four_le_four_mul_sq {n : Fin 4 → ℕ} {r : Fin 5 → ℕ} {nMax rMax : ℕ}
    (hn : ∀ p : Fin 4, n p ≤ nMax) (hr : ∀ k : Fin 5, r k ≤ rMax) :
    TensorTrain.storageCount 4 n r ≤ 4 * nMax * rMax ^ 2 :=
  TensorTrain.storageCount_le_mul_sq hn hr

/-- Number of nonzero scalar entries `nnz(𝒜)` of a 4-mode tensor `𝒜 : Tensor4 R N₁ N₂ M`. -/
noncomputable def tensor4Nnz {R : Type*} [Zero R] {N₁ N₂ M : ℕ} (𝒜 : Tensor4 R N₁ N₂ M) : ℕ :=
  Nat.card { idx : Fin N₁ × Fin N₂ × Fin M × Fin M | 𝒜 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 ≠ 0 }

theorem tensor4Nnz_def {R : Type*} [Zero R] {N₁ N₂ M : ℕ} (𝒜 : Tensor4 R N₁ N₂ M) :
    tensor4Nnz 𝒜 =
      Nat.card { idx : Fin N₁ × Fin N₂ × Fin M × Fin M |
        𝒜 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 ≠ 0 } := by rfl

@[simp, grind =]
theorem tensor4Nnz_zero {R : Type*} [Zero R] {N₁ N₂ M : ℕ} :
    tensor4Nnz (0 : Tensor4 R N₁ N₂ M) = 0 := by simp [tensor4Nnz]

/-- The nonzero entry count `tensor4Nnz 𝒜` is strictly positive if and only if `𝒜 ≠ 0`. -/
theorem tensor4Nnz_pos_iff {R : Type*} [Zero R] {N₁ N₂ M : ℕ} (𝒜 : Tensor4 R N₁ N₂ M) :
    0 < tensor4Nnz 𝒜 ↔ 𝒜 ≠ 0 := by
  rw [tensor4Nnz_def, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨i₁, i₂, j₁, j₂⟩, hne⟩, -⟩ hzero
    rw [hzero] at hne; exact hne rfl
  · intro hne
    refine ⟨?_, inferInstance⟩
    by_contra hempty; apply hne; ext i₁ i₂ j₁ j₂; by_contra hij
    exact hempty ⟨⟨i₁, i₂, j₁, j₂⟩, hij⟩

/-- Compression Factor `(∑_{p=0}^3 r_p n_p r_{p+1}) / nnz(𝒜)` of a 4-mode tensor `𝒜` with respect
to a Tensor Train rank profile `r : Fin 5 → ℕ`. -/
noncomputable def ttCompressionFactor {R : Type*} [Zero R] {N₁ N₂ M : ℕ}
    (𝒜 : Tensor4 R N₁ N₂ M) (r : Fin 5 → ℕ) : ℝ :=
  (TensorTrain.storageCount 4 (tensor4ModeShape N₁ N₂ M) r : ℝ) / (tensor4Nnz 𝒜 : ℝ)

theorem ttCompressionFactor_def {R : Type*} [Zero R] {N₁ N₂ M : ℕ}
    (𝒜 : Tensor4 R N₁ N₂ M) (r : Fin 5 → ℕ) :
    ttCompressionFactor 𝒜 r =
      (TensorTrain.storageCount 4 (tensor4ModeShape N₁ N₂ M) r : ℝ) / (tensor4Nnz 𝒜 : ℝ) := by rfl

end TensorTrainBridge

/-! ### 3. Exact Low TT-Rank Theorems for Discretized ODE Tensors and Benchmarks -/

section ExactTTRanks

/-- Explicit 4-core Tensor Train decomposition of bond ranks `![1, N, S, M, 1]` representing the
discretized 4-mode ODE tensor of a time-separable generator `∑ s : Fin S, f s t • B s`. -/
private noncomputable def separableDiscretizedTT {N S M : ℕ} (f : Fin S → ℝ → ℂ)
    (B : Fin S → Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) :
    TensorTrain.TTDecomposition 4 (tensor4ModeShape N N M) ![1, N, S, M, 1] ℂ where
  cores
    | ⟨0, _⟩ => fun _ i₀ α ↦ if α.1 = i₀.1 then 1 else 0
    | ⟨1, _⟩ => fun α i₁ s ↦ B ⟨s.1, s.2⟩ ⟨α.1, α.2⟩ ⟨i₁.1, i₁.2⟩
    | ⟨2, _⟩ => fun s i₂ β ↦
        if β.1 = i₂.1 then
          f ⟨s.1, s.2⟩ (equispacedMesh a b M ⟨i₂.1, i₂.2⟩) * (meshStep a b M : ℂ)
        else 0
    | ⟨3, _⟩ => fun β i₃ _ ↦ if i₃.1 ≤ β.1 then 1 else 0
    | ⟨n + 4, h⟩ => absurd h (by omega)

/-- Every `S`-term time-separable matrix path `A(t) = ∑ s : Fin S, f_s(t) • B_s` has an exact
4-mode Tensor Train discretization `discretizeMatrixODE A a b M` of bond ranks `![1, N, S, M, 1]`.
-/
theorem admitsTTWithRanks_discretizeMatrixODE_sum {N S M : ℕ} {f : Fin S → ℝ → ℂ}
    {B : Fin S → Matrix (Fin N) (Fin N) ℂ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ t, A t = ∑ s : Fin S, f s t • B s) (a b : ℝ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, S, M, 1]
      (tensor4ToTTArray (discretizeMatrixODE A a b M)) := by
  let r : Fin 5 → ℕ := ![1, N, S, M, 1]
  have : NeZero (r 0) := ⟨by simp [r]⟩
  have : NeZero (r (Fin.last 4)) := ⟨by simp [r]⟩
  rw [TensorTrain.admitsTTWithRanks_iff_eval]
  set T := separableDiscretizedTT (M := M) f B a b
  refine ⟨rfl, rfl, T, ?_⟩
  ext i
  rw [ttEval_four_eq_slice_mul]
  let i₀ : Fin N := ⟨(i 0).1, (i 0).2⟩
  let i₁ : Fin N := ⟨(i 1).1, (i 1).2⟩
  let i₂ : Fin M := ⟨(i 2).1, (i 2).2⟩
  let i₃ : Fin M := ⟨(i 3).1, (i 3).2⟩
  have h01 : ∀ α₀ s, (T.slice ⟨0, Nat.zero_lt_succ 3⟩ (i 0) *
      T.slice ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ (i 1)) α₀ s =
        B ⟨s.1, s.2⟩ i₀ i₁ := by
    intro α₀ s
    simp only [Matrix.mul_apply, TensorTrain.TTDecomposition.slice_apply]
    have hr1 : r ⟨1, by omega⟩ = N := by simp [r]
    refine ((finCongr hr1).symm.sum_comp _).symm.trans ?_
    simp only [finCongr_symm_apply, T, separableDiscretizedTT, Fin.val_cast, Fin.eta, ite_mul,
      one_mul, zero_mul]
    have hi₀ : ∀ α : Fin N, (α.1 = (i 0).1) = (α = i₀) := fun α ↦ propext Fin.ext_iff.symm
    simp [hi₀, i₀, i₁]
  have h012 : ∀ α₀ β, (T.slice ⟨0, Nat.zero_lt_succ 3⟩ (i 0) *
      T.slice ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ (i 1) *
      T.slice ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩ (i 2)) α₀ β =
        if β.1 = i₂.1 then
          A (equispacedMesh a b M i₂) i₀ i₁ * (meshStep a b M : ℂ)
        else 0 := by
    intro α₀ β
    simp only [Matrix.mul_apply, h01, TensorTrain.TTDecomposition.slice_apply]
    have hr2 : r ⟨2, by omega⟩ = S := by simp [r]
    refine ((finCongr hr2).symm.sum_comp _).symm.trans ?_
    simp only [finCongr_symm_apply, T, separableDiscretizedTT, Fin.val_cast, Fin.eta]
    by_cases hβ : β.1 = i₂.1
    · have hβ' : β.1 = (i 2).1 := hβ
      simp only [hβ', ↓reduceIte, hA (equispacedMesh a b M i₂), Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, i₂]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    · have hβ' : β.1 ≠ (i 2).1 := hβ
      simp [hβ, hβ']
  simp only [Matrix.mul_apply, h012, TensorTrain.TTDecomposition.slice_apply]
  have hr3 : r ⟨3, by omega⟩ = M := by simp [r]
  refine ((finCongr hr3).symm.sum_comp _).symm.trans ?_
  simp only [finCongr_symm_apply, T, separableDiscretizedTT, Fin.val_cast]
  have hi₂ : ∀ β : Fin M, (β.1 = i₂.1) = (β = i₂) := fun β ↦ propext Fin.ext_iff.symm
  have hgoal : tensor4ToTTArray (discretizeMatrixODE A a b M) i =
      if i₃.1 ≤ i₂.1 then A (equispacedMesh a b M i₂) i₀ i₁ * (meshStep a b M : ℂ) else 0 := by
    rw [tensor4ToTTArray_apply]
    exact discretizeMatrixODE_apply A a b M i₀ i₁ i₂ i₃
  rw [hgoal]
  simp only [hi₂, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i₂]
  · simp [i₃]
  · intro β _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Every time-independent matrix `B : Matrix (Fin N) (Fin N) ℂ` has an exact 4-mode Tensor Train
ODE discretization `discretizeMatrixODE (fun _ ↦ B) a b M` of bond ranks `![1, N, 1, M, 1]`. -/
theorem admitsTTWithRanks_discretizeMatrixODE_const {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (a b : ℝ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, 1, M, 1]
      (tensor4ToTTArray (discretizeMatrixODE (fun _ ↦ B) a b M)) := by
  refine admitsTTWithRanks_discretizeMatrixODE_sum
    (f := fun _ _ ↦ 1) (B := fun _ ↦ B) (fun _ ↦ ?_) a b
  rw [Fin.sum_univ_one, one_smul]

private lemma admitsTTWithRanks_schrodinger_three_term {N M : ℕ} (f₀ f₁ f₂ : ℝ → ℂ)
    (B₀ B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) {H : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ t, H t = f₀ t • B₀ + f₁ t • B₁ + f₂ t • B₂) (a b : ℝ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, 3, M, 1]
      (tensor4ToTTArray (discretizeMatrixODE (schrodingerGenerator H) a b M)) := by
  let c : ℂ := -(2 * Real.pi : ℝ) * Complex.I
  refine admitsTTWithRanks_discretizeMatrixODE_sum
    (f := ![fun t ↦ c * f₀ t, fun t ↦ c * f₁ t, fun t ↦ c * f₂ t])
    (B := ![B₀, B₁, B₂]) (fun t ↦ ?_) a b
  rw [schrodingerGenerator_def, hH t, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add,
    smul_smul, c]

/-- The constant `3 × 3` benchmark `constExampleMatrix` admits an exact Tensor Train discretization
of bond ranks `![1, 3, 1, M, 1]`. -/
theorem admitsTTWithRanks_constExampleMatrix (a b : ℝ) (M : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, 3, 1, M, 1]
      (tensor4ToTTArray (discretizeMatrixODE (fun _ ↦ constExampleMatrix) a b M)) :=
  admitsTTWithRanks_discretizeMatrixODE_const constExampleMatrix a b

/-- The time-dependent `5 × 5` benchmark `timeDepExampleMatrix` admits an exact Tensor Train
discretization of bond ranks `![1, 5, 3, M, 1]`. -/
theorem admitsTTWithRanks_timeDepExampleMatrix (a b : ℝ) (M : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, 5, 3, M, 1]
      (tensor4ToTTArray (discretizeMatrixODE timeDepExampleMatrix a b M)) :=
  admitsTTWithRanks_discretizeMatrixODE_sum timeDepExampleMatrix_eq_sum_smul a b

/-- The strong-coupling MAS NMR Schrödinger generator admits an exact Tensor Train discretization
of bond ranks `![1, N, 3, M, 1]` uniformly for all spinning frequencies `ν : ℝ`. -/
theorem admitsTTWithRanks_masStrongHamiltonian {N : ℕ} (α : Fin N → ℝ)
    (B C : Matrix (Fin N) (Fin N) ℝ) (ν a b : ℝ) (M : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, 3, M, 1]
      (tensor4ToTTArray
        (discretizeMatrixODE (schrodingerGenerator (masStrongHamiltonian α B C ν)) a b M)) := by
  refine admitsTTWithRanks_schrodinger_three_term (fun _ ↦ 1)
    (fun t ↦ (Real.cos (2 * Real.pi * ν * t) : ℂ))
    (fun t ↦ (Real.cos (4 * Real.pi * ν * t) : ℂ))
    (Matrix.diagonal fun k ↦ (α k : ℂ)) (B.map Complex.ofReal) (C.map Complex.ofReal)
    (fun t ↦ ?_) a b
  rw [masStrongHamiltonian_def, one_smul]

/-- The weak-coupling MAS NMR Schrödinger generator admits an exact Tensor Train discretization of
bond ranks `![1, N, 3, M, 1]` uniformly for all spinning frequencies `ν : ℝ`. -/
theorem admitsTTWithRanks_masWeakHamiltonian {N : ℕ} (α β γ : Fin N → ℝ) (ν a b : ℝ) (M : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, 3, M, 1]
      (tensor4ToTTArray
        (discretizeMatrixODE (schrodingerGenerator (masWeakHamiltonian α β γ ν)) a b M)) := by
  have heq : masWeakHamiltonian α β γ ν =
      masStrongHamiltonian α (Matrix.diagonal β) (Matrix.diagonal γ) ν :=
    funext (masWeakHamiltonian_eq_masStrongHamiltonian α β γ ν)
  rw [heq]
  exact admitsTTWithRanks_masStrongHamiltonian α (Matrix.diagonal β) (Matrix.diagonal γ) ν a b M

/-- When the second-harmonic coefficient `γ` vanishes (`γ = 0`), the weak-coupling MAS NMR
Schrödinger generator admits an exact Tensor Train discretization of bond ranks `![1, N, 2, M, 1]`
for all spinning frequencies `ν : ℝ`. -/
theorem admitsTTWithRanks_masWeakHamiltonian_zero_gamma {N : ℕ} (α β : Fin N → ℝ) (ν a b : ℝ)
    (M : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, 2, M, 1]
      (tensor4ToTTArray
        (discretizeMatrixODE (schrodingerGenerator (masWeakHamiltonian α β 0 ν)) a b M)) := by
  let c : ℂ := -(2 * Real.pi : ℝ) * Complex.I
  refine admitsTTWithRanks_discretizeMatrixODE_sum
    (f := ![fun _ ↦ c, fun t ↦ c * (Real.cos (2 * Real.pi * ν * t) : ℂ)])
    (B := ![Matrix.diagonal fun k ↦ (α k : ℂ), Matrix.diagonal fun k ↦ (β k : ℂ)])
    (fun t ↦ ?_) a b
  rw [Fin.sum_univ_two, schrodingerGenerator_def, masWeakHamiltonian_eq_masStrongHamiltonian,
    masStrongHamiltonian_def]
  ext j k; by_cases hjk : j = k
  · subst hjk
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.map_apply, Pi.zero_apply,
      Complex.ofReal_zero, mul_zero, smul_eq_mul, add_zero, c]; ring
  · simp [Matrix.diagonal_apply_ne _ hjk]

/-- The multi-frequency pulse-wave NMR Schrödinger generator admits an exact Tensor Train
discretization of bond ranks `![1, N, 3, M, 1]`. -/
theorem admitsTTWithRanks_pulseWaveHamiltonian {N : ℕ} (α : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) (M : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, N, 3, M, 1]
      (tensor4ToTTArray
        (discretizeMatrixODE (schrodingerGenerator (pulseWaveHamiltonian α B C)) a b M)) := by
  refine admitsTTWithRanks_schrodinger_three_term (fun _ ↦ 1)
    (fun t ↦ ((1 / 2 + Real.cos (4 * t) + Real.sin (10 * t) - (2 / 5) * Real.sin (16 * t) : ℝ) : ℂ))
    (fun t ↦ ((Real.sin (4 * t) + Real.cos (8 * t) + 2 * Real.sin (12 * t) : ℝ) : ℂ))
    (Matrix.diagonal fun k ↦ (α k : ℂ)) (B.map Complex.ofReal) C (fun t ↦ ?_) a b
  rw [pulseWaveHamiltonian_def, one_smul]

/-! ### 4. Four-Spin NMR Storage Count and Compression Factor Verification -/

/-- Exact Tensor Train parameter count `768 + 3 * M ^ 2` for a `16 × 16 × M × M` four-spin tensor
with TT bond ranks `![1, 16, 2, M, 1]`. -/
theorem storageCount_four_spin_rank_two_of_mesh (M : ℕ) :
    TensorTrain.storageCount 4 (tensor4ModeShape 16 16 M) ![1, 16, 2, M, 1] = 768 + 3 * M ^ 2 := by
  rw [storageCount_four]
  simp only [tensor4ModeShape_zero, tensor4ModeShape_one, tensor4ModeShape_two,
    tensor4ModeShape_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact Tensor Train parameter count `750768` for `N = 16, M = 500` and bond ranks
`![1, 16, 2, 500, 1]`. -/
theorem storageCount_four_spin_rank_two :
    TensorTrain.storageCount 4 (tensor4ModeShape 16 16 500) ![1, 16, 2, 500, 1] = 750768 := by
  rw [storageCount_four_spin_rank_two_of_mesh]; norm_num

private lemma card_lowerTriangular (M : ℕ) :
    (∑ i : Fin M, ∑ j : Fin M, if j ≤ i then (1 : ℕ) else 0) = M * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ k : Fin M, ∑ j : Fin (M + 1), if j ≤ k.castSucc then (1 : ℕ) else 0) =
        ∑ k : Fin M, ∑ l : Fin M, if l ≤ k then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ Fin.last M ≤ k.castSucc := by
        simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc, not_le]; exact k.isLt
      simp only [Fin.castSucc_le_castSucc_iff, hlast, ↓reduceIte, add_zero]
    have htop : (∑ j : Fin (M + 1), if j ≤ Fin.last M then (1 : ℕ) else 0) = M + 1 := by
      simp [Fin.le_last]
    rw [hinit, ih, htop]
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self M
    have hq' : M * (M + 1) = 2 * q := by omega
    have hsucc : (M + 1) * (M + 1 + 1) = 2 * (q + M + 1) := by
      calc (M + 1) * (M + 1 + 1) = M * (M + 1) + 2 * (M + 1) := by ring
        _ = 2 * (q + M + 1) := by omega
    rw [hq', hsucc]; omega

/-- For any diagonal matrix path `A` whose diagonal entries never vanish at the `M` equispaced mesh
nodes on `[a, b]` with `meshStep a b M ≠ 0`, the discretized 4-mode ODE tensor has exactly
`N * (M * (M + 1) / 2)` nonzero entries. -/
theorem tensor4Nnz_discretizeMatrixODE_of_isDiag {N M : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {a b : ℝ} (hoff : ∀ t (k l : Fin N), k ≠ l → A t k l = 0)
    (hdiag : ∀ (i : Fin M) (k : Fin N), A (equispacedMesh a b M i) k k ≠ 0)
    (hstep : meshStep a b M ≠ 0) :
    tensor4Nnz (discretizeMatrixODE A a b M) = N * (M * (M + 1) / 2) := by
  classical
  let 𝒜 := discretizeMatrixODE A a b M
  have hstepC : (meshStep a b M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hstep
  have hiff : ∀ (k l : Fin N) (i j : Fin M), 𝒜 k l i j ≠ 0 ↔ k = l ∧ j ≤ i := by
    intro k l i j; dsimp only [𝒜]; rw [discretizeMatrixODE_apply]
    by_cases hkl : k = l
    · subst hkl; by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte, true_and, iff_true]; exact mul_ne_zero (hdiag i k) hstepC
      · simp [hji]
    · simp [hkl, hoff _ k l hkl]
  rw [tensor4Nnz_def, Nat.card_eq_fintype_card, Fintype.card_ofFinset
    (Finset.univ.filter fun idx : Fin N × Fin N × Fin M × Fin M ↦
      𝒜 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 ≠ 0)
    (fun idx ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ idx, h⟩⟩),
    Finset.card_filter, Fintype.sum_prod_type]
  dsimp only
  have hrow : ∀ k : Fin N,
      (∑ y : Fin N × Fin M × Fin M, if 𝒜 k y.1 y.2.1 y.2.2 ≠ 0 then (1 : ℕ) else 0) =
        M * (M + 1) / 2 := by
    intro k; rw [Fintype.sum_prod_type]; dsimp only; rw [Finset.sum_eq_single k]
    · rw [Fintype.sum_prod_type]; dsimp only
      have hrw : ∀ i j, (if 𝒜 k k i j ≠ 0 then (1 : ℕ) else 0) = if j ≤ i then 1 else 0 :=
        fun i j ↦ if_congr ((hiff k k i j).trans (and_iff_right rfl)) rfl rfl
      simp only [hrw]; exact card_lowerTriangular M
    · intro l _ hlk; rw [Fintype.sum_prod_type]; dsimp only
      have hrw : ∀ i j, (if 𝒜 k l i j ≠ 0 then (1 : ℕ) else 0) = 0 := fun i j ↦
        ite_eq_right_iff.2 fun h ↦ False.elim (hlk ((hiff k l i j).1 h).1.symm)
      simp [hrw]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [Finset.sum_congr rfl fun k _ ↦ hrow k, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Concrete four-spin (`N = 16`, `M = 500`, `ν = 10000`, `[a, b] = [0, 5 × 10⁻⁵]`) MAS
weak-coupling instance realizing the exact nonzero count `nnz(𝒜) = 2004000`, exact TT bond ranks
`![1, 16, 2, 500, 1]`, and compression factor `750768 / 2004000 ∈ (10⁻³, 0.5)`. -/
theorem masWeak_four_spin_tt_compression :
    let α : Fin 16 → ℝ := fun _ ↦ 1
    let β : Fin 16 → ℝ := fun _ ↦ 1 / 2
    let 𝒜 : Tensor4 ℂ 16 16 500 :=
      discretizeMatrixODE (schrodingerGenerator (masWeakHamiltonian α β 0 10000)) 0 (5e-5) 500
    tensor4Nnz 𝒜 = 2004000 ∧
    TensorTrain.AdmitsTTWithRanks ![1, 16, 2, 500, 1] (tensor4ToTTArray 𝒜) ∧
    ttCompressionFactor 𝒜 ![1, 16, 2, 500, 1] ∈ Set.Ioo (1e-3 : ℝ) 0.5 := by
  dsimp only
  set α : Fin 16 → ℝ := fun _ ↦ 1
  set β : Fin 16 → ℝ := fun _ ↦ 1 / 2
  set 𝒜 : Tensor4 ℂ 16 16 500 :=
    discretizeMatrixODE (schrodingerGenerator (masWeakHamiltonian α β 0 10000)) 0 (5e-5) 500
  have hnnz : tensor4Nnz 𝒜 = 2004000 := by
    have hcalc : tensor4Nnz 𝒜 = 16 * (500 * (500 + 1) / 2) := by
      refine tensor4Nnz_discretizeMatrixODE_of_isDiag (fun t k l hkl ↦ ?_) (fun i k ↦ ?_) ?_
      · rw [schrodingerGenerator_apply, masWeakHamiltonian_def, Matrix.diagonal_apply_ne _ hkl,
          mul_zero]
      · rw [schrodingerGenerator_apply, masWeakHamiltonian_apply_same]
        have hc : -(2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))) Complex.I_ne_zero
        have hpos : (0 : ℝ) < α k + β k *
            Real.cos (2 * Real.pi * 10000 * equispacedMesh 0 (5e-5) 500 i) +
            (0 : Fin 16 → ℝ) k *
            Real.cos (4 * Real.pi * 10000 * equispacedMesh 0 (5e-5) 500 i) := by
          have hcos := Real.neg_one_le_cos (2 * Real.pi * 10000 * equispacedMesh 0 (5e-5) 500 i)
          dsimp [α, β]; linarith
        exact mul_ne_zero hc (Complex.ofReal_ne_zero.2 hpos.ne')
      · exact meshStep_ne_zero (by norm_num) (by norm_num)
    rw [hcalc]
  refine ⟨hnnz, admitsTTWithRanks_masWeakHamiltonian_zero_gamma α β 10000 0 (5e-5) 500, ?_⟩
  rw [ttCompressionFactor_def, storageCount_four_spin_rank_two, hnnz]; norm_num

end ExactTTRanks

end Papers.arxiv_2206_03730
