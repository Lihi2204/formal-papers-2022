module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Papers.arxiv_2212_10710.ContinuousEvolution

import Mathlib.Analysis.Matrix.PosDef

/-!
# Karlin–McGregor Duality, Sign-Gauge Hamiltonians, and Pauli XX Spin Chains

Formalization of Section 6 of `arXiv:2212.10710` (`arXiv:2212.10710v1`),
covering the Karlin–McGregor dual orthogonal-polynomial representation of continuous-time birth
and death processes, the Grünbaum–Vinet–Zhedanov sign-gauge similarity transformation `ℋ'` with
nonnegative matrix elements, and the `(N + 1)`-qubit Pauli XX/XY spin-chain Hamiltonian
`ℋ'^{spin}` on `QuantumInformation.QubitSpace (N + 1)` whose single-excitation sector reproduces
`ℋ'`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.finDiffOp_eq_iff_three_term_recurrence`,
  `Papers.arxiv_2212_10710.natDiffOp_eq_iff_three_term_recurrence`,
  `Papers.arxiv_2212_10710.finDualMode_three_term_recurrence`,
  `Papers.arxiv_2212_10710.finKMSpectralWeight`,
  `Papers.arxiv_2212_10710.finDualMode_km_orthogonality`,
  `Papers.arxiv_2212_10710.finDualMode_km_orthogonality_of_ne`,
  `Papers.arxiv_2212_10710.finClassicalTransition_eq_karlin_mcgregor`: Karlin–McGregor
  three-term recurrence, discrete spectral weight `ψ(n)`, dual polynomial orthogonality, and
  transition probability representation
  `𝒫(i, j; t) = π(i) ∑_n e^{-ℰ(n) t} Q_i(ℰ(n)) Q_j(ℰ(n)) ψ(n)`.
* `Papers.arxiv_2212_10710.finSignGauge`,
  `Papers.arxiv_2212_10710.finGVZHamiltonian`,
  `Papers.arxiv_2212_10710.finGVZEigenmode`: Grünbaum–Vinet–Zhedanov sign-gauge matrix
  `diag((-1)^x)`, positive-entry tridiagonal Hamiltonian `ℋ'_{x,y} = (-1)^x ℋ_{x,y} (-1)^y`,
  positivity and positive semi-definiteness theorems, and orthonormal eigenmodes.
* `Papers.arxiv_2212_10710.pauli_e1_eq_pauliXMat`,
  `Papers.arxiv_2212_10710.pauli_e2_eq_pauliYMat`,
  `Papers.arxiv_2212_10710.pauli_e3_eq_pauliZMat`,
  `Papers.arxiv_2212_10710.spinChainHamiltonian`,
  `Papers.arxiv_2212_10710.spinVacuumConfig`,
  `Papers.arxiv_2212_10710.singleExcitationConfig`,
  `Papers.arxiv_2212_10710.singleExcitationKet`,
  `Papers.arxiv_2212_10710.singleExcitationSubspace`,
  `Papers.arxiv_2212_10710.spinChainEigenstate`: 2×2 `TauCeti.pauli` bridge, `(N + 1)`-qubit
  Pauli XX/XY spin-chain Hamiltonian `ℋ'^{spin}`, vacuum annihilation, single-excitation sector
  invariance and matrix elements `⟨1_x | ℋ'^{spin} | 1_y⟩ = ℋ'_{x,y}`, and exact orthonormal
  spin-chain eigenstates.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`), Section 6:
  - `main.tex:1264–1285`, `(\cite{KarMcG}.2.4)`, `(\cite{KarMcG}.1.7)`:
    `finDiffOp_eq_iff_three_term_recurrence`, `natDiffOp_eq_iff_three_term_recurrence`,
    `finDualMode_three_term_recurrence`, `finKMSpectralWeight`,
    `finDualMode_km_orthogonality`, `finDualMode_km_orthogonality_of_ne`,
    `finClassicalTransition_eq_karlin_mcgregor`.
  - `main.tex:1286–1292`: `finSignGauge`, `finGVZHamiltonian`, `finGVZHamiltonian_eq_conj`,
    `finGVZHamiltonian_isSymm`, `finGVZHamiltonian_posSemidef`,
    `finGVZHamiltonian_eq_tridiagonal`, `finGVZHamiltonian_nonneg`,
    `finGVZHamiltonian_pos_iff`, `finGVZEigenmode`,
    `finGVZEigenmode_orthonormal`, `finGVZHamiltonian_mulVec_finGVZEigenmode`.
  - `main.tex:1293–1305`, `(\cite{grunbaum}.3.2)`: `pauli_e1_eq_pauliXMat`,
    `pauli_e2_eq_pauliYMat`, `pauli_e3_eq_pauliZMat`, `spinChainHamiltonian`,
    `spinChainHamiltonian_vacuum`, `inner_singleExcitationKet`,
    `spinChainHamiltonian_singleExcitationKet`, `inner_singleExcitationKet_spinChainHamiltonian`,
    `spinChainEigenstate`, `inner_spinChainEigenstate`,
    `isNormalizedState_spinChainEigenstate`, `spinChainHamiltonian_spinChainEigenstate`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset
open scoped BigOperators Matrix InnerProductSpace

/-! ### Section 1: Karlin–McGregor Dual Representation -/

/-- Equivalence between the finite BD difference equation `(ℋ̃ P)(x) = E P(x)` and the
Karlin–McGregor three-term recurrence
`-E P(x) = D(x) P(x - 1) - (B(x) + D(x)) P(x) + B(x) P(x + 1)` on `Fin (N + 1)`. -/
theorem finDiffOp_eq_iff_three_term_recurrence {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (P : Fin (N + 1) → ℝ) (E : ℝ) (x : Fin (N + 1)) :
    finDiffOp B D P x = E * P x ↔
      -E * P x =
        (if 0 < x.1 then D x * P ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ else 0) -
          (B x + D x) * P x +
          if hx : x.1 < N then B x * P ⟨x.1 + 1, Nat.succ_lt_succ hx⟩ else 0 := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨_, hBN, hD0, _⟩
  have hneg : -finDiffOp B D P x =
      (if 0 < x.1 then D x * P ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ else 0) -
        (B x + D x) * P x +
        if hx : x.1 < N then B x * P ⟨x.1 + 1, Nat.succ_lt_succ hx⟩ else 0 := by
    rw [finDiffOp_apply]
    split_ifs with hx h0
    · ring
    · have hDx : D x = 0 := by
        rw [show x = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hD0]
      rw [hDx]; ring
    · have hBx : B x = 0 := by
        rw [show x = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := x.2; omega), hBN]
      rw [hBx]; ring
    · have hDx : D x = 0 := by
        rw [show x = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hD0]
      have hBx : B x = 0 := by
        rw [show x = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := x.2; omega), hBN]
      rw [hDx, hBx]; ring
  rw [← hneg]
  constructor <;> intro h <;> linarith

/-- Equivalence between the semi-infinite BD difference equation `(ℋ̃ P)(x) = E P(x)` and the
Karlin–McGregor three-term recurrence
`-E P(x) = D(x) P(x - 1) - (B(x) + D(x)) P(x) + B(x) P(x + 1)` on `ℕ`. -/
theorem natDiffOp_eq_iff_three_term_recurrence {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D) (P : ℕ → ℝ) (E : ℝ) (x : ℕ) :
    natDiffOp B D P x = E * P x ↔
      -E * P x =
        (if 0 < x then D x * P (x - 1) else 0) - (B x + D x) * P x + B x * P (x + 1) := by
  rcases (isNatBirthDeathRates_iff B D).mp hBD with ⟨_, hD0, _⟩
  rcases x with _ | k
  · simp only [natDiffOp_apply, lt_self_iff_false, ↓reduceIte, hD0]
    constructor <;> intro h <;> linarith
  · simp only [natDiffOp_apply, Nat.succ_ne_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    constructor <;> intro h <;> linarith

/-- Karlin–McGregor three-term recurrence satisfied by the unit-normalized dual eigenmodes
`Q_x(ℰ(n)) = finDualMode B D hBD n x` on `Fin (N + 1)`. -/
theorem finDualMode_three_term_recurrence {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n x : Fin (N + 1)) :
    -finEigenvalue B D hBD n * finDualMode B D hBD n x =
      (if 0 < x.1 then
          D x * finDualMode B D hBD n ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩
        else 0) -
        (B x + D x) * finDualMode B D hBD n x +
        if hx : x.1 < N then
          B x * finDualMode B D hBD n ⟨x.1 + 1, Nat.succ_lt_succ hx⟩
        else 0 :=
  (finDiffOp_eq_iff_three_term_recurrence hBD (finDualMode B D hBD n)
    (finEigenvalue B D hBD n) x).mp (finDiffOp_finDualMode hBD n x)

/-- Ground dual mode identity `Q_x(ℰ(0)) = v₀(x) = 1` for all `x ∈ Fin (N + 1)`. -/
theorem finDualMode_zero_left {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    finDualMode B D hBD 0 x = 1 := by
  rw [finDualMode_apply, finPhiHat_zero_apply hBD x, finPhiHat_zero_apply hBD 0, finPhi0_zero,
    mul_one, div_self (mul_ne_zero (finNormConst0_pos B D).ne' (finPhi0_pos hBD x).ne')]

/-- Factorization `φ̂_n(x) = φ̂_n(0) φ₀(x) v_n(x)` relating normalized eigenvectors of `ℋ` to the
unit-normalized Karlin–McGregor dual modes `v_n(x) = Q_x(ℰ(n))`. -/
theorem finPhiHat_eq_mul_finDualMode {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n x : Fin (N + 1)) :
    finPhiHat B D hBD n x =
      finPhiHat B D hBD n 0 * finPhi0 B D x * finDualMode B D hBD n x := by
  rw [finDualMode_apply, mul_div_cancel₀ _
    (mul_ne_zero (finPhiHat_zero_coord_pos hBD n).ne' (finPhi0_pos hBD x).ne')]

/-- Discrete Karlin–McGregor spectral weight `ψ(n) = (φ̂_n(0) / d₀)²` associated with eigenvalue
`ℰ(n)` on `Fin (N + 1)`. -/
def finKMSpectralWeight {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n : Fin (N + 1)) : ℝ :=
  (finPhiHat B D hBD n 0 / finNormConst0 B D) ^ 2

/-- Unapplied definitional expansion of `finKMSpectralWeight`. -/
theorem finKMSpectralWeight_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D) :
    finKMSpectralWeight B D hBD = fun n ↦ (finPhiHat B D hBD n 0 / finNormConst0 B D) ^ 2 := by
  rfl

/-- Pointwise evaluation of `finKMSpectralWeight`. -/
@[simp]
theorem finKMSpectralWeight_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n : Fin (N + 1)) :
    finKMSpectralWeight B D hBD n = (finPhiHat B D hBD n 0 / finNormConst0 B D) ^ 2 := by
  rfl

/-- Strict positivity `ψ(n) > 0` of every discrete Karlin–McGregor spectral weight. -/
theorem finKMSpectralWeight_pos {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    0 < finKMSpectralWeight B D hBD n := by
  rw [finKMSpectralWeight_apply]
  exact sq_pos_of_pos (div_pos (finPhiHat_zero_coord_pos hBD n) (finNormConst0_pos B D))

/-- Unit ground weight `ψ(0) = 1` at `ℰ(0) = 0`. -/
theorem finKMSpectralWeight_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finKMSpectralWeight B D hBD 0 = 1 := by
  rw [finKMSpectralWeight_apply, finPhiHat_zero_apply hBD 0, finPhi0_zero, mul_one,
    div_self (finNormConst0_pos B D).ne', one_pow]

/-- Total spectral mass `∑_n ψ(n) = d₀⁻² = π(0)⁻¹` of the discrete Karlin–McGregor measure. -/
theorem finKMSpectralWeight_sum {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    (∑ n : Fin (N + 1), finKMSpectralWeight B D hBD n) = (finNormConst0 B D ^ 2)⁻¹ ∧
      (∑ n : Fin (N + 1), finKMSpectralWeight B D hBD n) = (finStationaryDist B D 0)⁻¹ := by
  have hsum : (∑ n : Fin (N + 1), finKMSpectralWeight B D hBD n) = (finNormConst0 B D ^ 2)⁻¹ := by
    simp_rw [finKMSpectralWeight_apply, div_pow, div_eq_mul_inv, ← Finset.sum_mul, sq]
    have hcomp := finPhiHat_complete hBD 0 0
    simp only [↓reduceIte] at hcomp
    rw [hcomp, one_mul]
  refine ⟨hsum, ?_⟩
  rw [hsum, finStationaryDist_apply, finPhi0_zero, one_pow, mul_one]

/-- Full dual orthogonality `∑_n ψ(n) Q_i(ℰ(n)) Q_j(ℰ(n)) = π(i)⁻¹ δ_{i,j}` of the
Karlin–McGregor dual modes on `Fin (N + 1)`. -/
theorem finDualMode_km_orthogonality {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (i j : Fin (N + 1)) :
    (∑ n : Fin (N + 1),
        finKMSpectralWeight B D hBD n * finDualMode B D hBD n i * finDualMode B D hBD n j) =
      if i = j then (finStationaryDist B D i)⁻¹ else 0 := by
  have hd0 : finNormConst0 B D ≠ 0 := (finNormConst0_pos B D).ne'
  have hpi : finPhi0 B D i ≠ 0 := (finPhi0_pos hBD i).ne'
  have hpj : finPhi0 B D j ≠ 0 := (finPhi0_pos hBD j).ne'
  have hterm : ∀ n : Fin (N + 1),
      finKMSpectralWeight B D hBD n * finDualMode B D hBD n i * finDualMode B D hBD n j =
        (finNormConst0 B D ^ 2 * finPhi0 B D i * finPhi0 B D j)⁻¹ *
          (finPhiHat B D hBD n i * finPhiHat B D hBD n j) := fun n ↦ by
    have hn0 : finPhiHat B D hBD n 0 ≠ 0 := (finPhiHat_zero_coord_pos hBD n).ne'
    rw [finKMSpectralWeight_apply, finDualMode_apply, finDualMode_apply]
    field_simp [hd0, hpi, hpj, hn0]
  simp_rw [hterm, ← Finset.mul_sum, finPhiHat_complete hBD i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, finStationaryDist_apply]
    ring
  · simp [hij]

/-- Off-diagonal Karlin–McGregor orthogonality `∑_n ψ(n) Q_i(ℰ(n)) Q_j(ℰ(n)) = 0` for `i ≠ j`
(`(\cite{KarMcG}.2.4)`). -/
theorem finDualMode_km_orthogonality_of_ne {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {i j : Fin (N + 1)} (hij : i ≠ j) :
    (∑ n : Fin (N + 1),
        finKMSpectralWeight B D hBD n * finDualMode B D hBD n i * finDualMode B D hBD n j) = 0 := by
  rw [finDualMode_km_orthogonality hBD i j]
  simp only [hij, ↓reduceIte]

/-- Karlin–McGregor spectral representation of the transition probabilities
`𝒫(i, j; t) = π(i) ∑_n e^{-ℰ(n) t} Q_i(ℰ(n)) Q_j(ℰ(n)) ψ(n)` (`(\cite{KarMcG}.1.7)`). -/
theorem finClassicalTransition_eq_karlin_mcgregor {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (i j : Fin (N + 1)) :
    finClassicalTransition B D t i j =
      finStationaryDist B D i *
        ∑ n : Fin (N + 1),
          Real.exp (-finEigenvalue B D hBD n * t) * finDualMode B D hBD n i *
            finDualMode B D hBD n j * finKMSpectralWeight B D hBD n := by
  have hd0 : finNormConst0 B D ≠ 0 := (finNormConst0_pos B D).ne'
  have hpj : finPhi0 B D j ≠ 0 := (finPhi0_pos hBD j).ne'
  rw [finClassicalTransition_eq_spectral hBD t i j, finPhiHat_zero_apply hBD i,
    finPhiHat_zero_apply hBD j, finStationaryDist_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [finPhiHat_eq_mul_finDualMode hBD n i, finPhiHat_eq_mul_finDualMode hBD n j,
    finKMSpectralWeight_apply]
  field_simp [hd0, hpj]

/-! ### Section 2: Grünbaum–Vinet–Zhedanov Sign-Gauge Hamiltonian `ℋ'` -/

/-- Diagonal alternating-sign gauge matrix `S = diag((-1)^x)` on `Fin (N + 1)`. -/
def finSignGauge (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun x : Fin (N + 1) ↦ (-1 : ℝ) ^ x.1

/-- Definitional expansion of `finSignGauge`. -/
theorem finSignGauge_def (N : ℕ) :
    finSignGauge N = Matrix.diagonal fun x : Fin (N + 1) ↦ (-1 : ℝ) ^ x.1 := by
  rfl

/-- Matrix-entry evaluation of `finSignGauge`. -/
@[simp]
theorem finSignGauge_apply (N : ℕ) (x y : Fin (N + 1)) :
    finSignGauge N x y = if x = y then (-1 : ℝ) ^ x.1 else 0 := by
  simp [finSignGauge, Matrix.diagonal]

/-- Symmetry `(finSignGauge N)ᵀ = finSignGauge N` of the diagonal sign gauge. -/
@[simp]
theorem finSignGauge_transpose (N : ℕ) :
    (finSignGauge N)ᵀ = finSignGauge N := by
  rw [finSignGauge_def, Matrix.diagonal_transpose]

/-- Involutive property `S² = 1` of `finSignGauge N`. -/
@[simp]
theorem finSignGauge_mul_self (N : ℕ) :
    finSignGauge N * finSignGauge N = 1 := by
  rw [finSignGauge_def, Matrix.diagonal_mul_diagonal]
  have hsq : (fun x : Fin (N + 1) ↦ (-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.1) = fun _ ↦ 1 := by
    ext x
    rw [← mul_pow]; norm_num
  rw [hsq, Matrix.diagonal_one]

/-- Grünbaum–Vinet–Zhedanov sign-gauge Hamiltonian `ℋ'_{x,y} = (-1)^x ℋ_{x,y} (-1)^y`
on `Fin (N + 1)`. -/
def finGVZHamiltonian {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦ (-1 : ℝ) ^ x.1 * finQuantumHamiltonian B D x y * (-1 : ℝ) ^ y.1

/-- Unapplied definitional expansion of `finGVZHamiltonian`. -/
theorem finGVZHamiltonian_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finGVZHamiltonian B D =
      Matrix.of fun x y ↦ (-1 : ℝ) ^ x.1 * finQuantumHamiltonian B D x y * (-1 : ℝ) ^ y.1 := by
  rfl

/-- Matrix-entry evaluation of `finGVZHamiltonian`. -/
@[simp]
theorem finGVZHamiltonian_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finGVZHamiltonian B D x y =
      (-1 : ℝ) ^ x.1 * finQuantumHamiltonian B D x y * (-1 : ℝ) ^ y.1 := by
  rfl

/-- Orthogonal similarity relation `ℋ' = S ℋ S` with `S = finSignGauge N`. -/
theorem finGVZHamiltonian_eq_conj {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finGVZHamiltonian B D = finSignGauge N * finQuantumHamiltonian B D * finSignGauge N := by
  ext x y
  simp [finSignGauge_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Inverse similarity relation `ℋ = S ℋ' S`. -/
theorem finQuantumHamiltonian_eq_conj_gvz {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finQuantumHamiltonian B D = finSignGauge N * finGVZHamiltonian B D * finSignGauge N := by
  rw [finGVZHamiltonian_eq_conj,
    ← Matrix.mul_assoc (finSignGauge N) (finSignGauge N * finQuantumHamiltonian B D)
      (finSignGauge N),
    ← Matrix.mul_assoc (finSignGauge N) (finSignGauge N) (finQuantumHamiltonian B D),
    finSignGauge_mul_self, Matrix.one_mul, Matrix.mul_assoc, finSignGauge_mul_self, Matrix.mul_one]

/-- Symmetry `(ℋ')ᵀ = ℋ'` of the sign-gauge Hamiltonian. -/
theorem finGVZHamiltonian_isSymm {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    (finGVZHamiltonian B D).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, finGVZHamiltonian_apply, finGVZHamiltonian_apply,
    ← Matrix.transpose_apply (finQuantumHamiltonian B D), (finQuantumHamiltonian_isSymm B D).eq]
  ring

/-- Hermitian property of the real sign-gauge Hamiltonian `ℋ'`. -/
theorem finGVZHamiltonian_isHermitian {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    (finGVZHamiltonian B D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact finGVZHamiltonian_isSymm B D

/-- Positive semi-definiteness of the sign-gauge Hamiltonian `ℋ'`. -/
theorem finGVZHamiltonian_posSemidef {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    (finGVZHamiltonian B D).PosSemidef := by
  have h := (finQuantumHamiltonian_posSemidef hBD).conjTranspose_mul_mul_same (finSignGauge N)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, finSignGauge_transpose,
    ← finGVZHamiltonian_eq_conj] at h

/-- Explicit positive-off-diagonal tridiagonal formula for `finGVZHamiltonian`:
`ℋ'_{x,x} = B(x) + D(x)`, `ℋ'_{y+1,y} = +√(B(y) D(y + 1))`, `ℋ'_{x,x+1} = +√(B(x) D(x + 1))`,
and `0` outside the tridiagonal band. -/
theorem finGVZHamiltonian_eq_tridiagonal {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (x y : Fin (N + 1)) :
    finGVZHamiltonian B D x y =
      if x.1 = y.1 then B x + D x
      else if x.1 = y.1 + 1 then √(B y * D x)
      else if y.1 = x.1 + 1 then √(B x * D y)
      else 0 := by
  have hsq : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k ↦ by
    rw [← mul_pow]; norm_num
  rw [finGVZHamiltonian_apply, finQuantumHamiltonian_apply]
  split_ifs with h1 h2 h3
  · rw [h1]
    calc (-1 : ℝ) ^ y.1 * (B x + D x) * (-1 : ℝ) ^ y.1
        = ((-1 : ℝ) ^ y.1 * (-1 : ℝ) ^ y.1) * (B x + D x) := by ring
      _ = B x + D x := by rw [hsq y.1, one_mul]
  · rw [h2, pow_succ]
    calc ((-1 : ℝ) ^ y.1 * -1) * -√(B y * D x) * (-1 : ℝ) ^ y.1
        = ((-1 : ℝ) ^ y.1 * (-1 : ℝ) ^ y.1) * √(B y * D x) := by ring
      _ = √(B y * D x) := by rw [hsq y.1, one_mul]
  · rw [h3, pow_succ]
    calc (-1 : ℝ) ^ x.1 * -√(B x * D y) * ((-1 : ℝ) ^ x.1 * -1)
        = ((-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.1) * √(B x * D y) := by ring
      _ = √(B x * D y) := by rw [hsq x.1, one_mul]
  · ring

/-- Diagonal entries `ℋ'_{x,x} = B(x) + D(x)`. -/
theorem finGVZHamiltonian_diag {N : ℕ} (B D : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finGVZHamiltonian B D x x = B x + D x := by
  rw [finGVZHamiltonian_eq_tridiagonal]; simp

/-- Sub-diagonal entries `ℋ'_{x,y} = +√(B(y) D(x))` for `x = y + 1`. -/
theorem finGVZHamiltonian_subdiag {N : ℕ} (B D : Fin (N + 1) → ℝ) {x y : Fin (N + 1)}
    (hxy : x.1 = y.1 + 1) :
    finGVZHamiltonian B D x y = √(B y * D x) := by
  rw [finGVZHamiltonian_eq_tridiagonal]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Super-diagonal entries `ℋ'_{x,y} = +√(B(x) D(y))` for `y = x + 1`. -/
theorem finGVZHamiltonian_superdiag {N : ℕ} (B D : Fin (N + 1) → ℝ) {x y : Fin (N + 1)}
    (hyx : y.1 = x.1 + 1) :
    finGVZHamiltonian B D x y = √(B x * D y) := by
  rw [finGVZHamiltonian_eq_tridiagonal]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Off-tridiagonal entries of `ℋ'` vanish whenever `|x - y| ≥ 2`. -/
theorem finGVZHamiltonian_of_dist_ge_two {N : ℕ} (B D : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hxy : 2 ≤ |(x.1 : ℤ) - (y.1 : ℤ)|) :
    finGVZHamiltonian B D x y = 0 := by
  rw [finGVZHamiltonian_apply, finQuantumHamiltonian_of_dist_ge_two B D hxy]; ring

/-- Every entry of `finGVZHamiltonian B D` is nonnegative under `IsFinBirthDeathRates B D`. -/
theorem finGVZHamiltonian_nonneg {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    0 ≤ finGVZHamiltonian B D x y := by
  rw [finGVZHamiltonian_eq_tridiagonal]
  split_ifs
  · exact add_nonneg (hBD.B_nonneg x) (hBD.D_nonneg x)
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Exact strict-positivity characterization for `finGVZHamiltonian B D` when `0 < N`:
`0 < ℋ'_{x,y}` holds if and only if `(x, y)` lies on the tridiagonal band `|x - y| ≤ 1`. -/
theorem finGVZHamiltonian_pos_iff {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (hN : 0 < N) (x y : Fin (N + 1)) :
    0 < finGVZHamiltonian B D x y ↔ |(x.1 : ℤ) - (y.1 : ℤ)| ≤ 1 := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨hBpos, _, _, hDpos⟩
  constructor
  · intro hpos
    by_contra hgt
    have hge : 2 ≤ |(x.1 : ℤ) - (y.1 : ℤ)| := by omega
    rw [finGVZHamiltonian_of_dist_ge_two B D hge] at hpos
    exact lt_irrefl 0 hpos
  · intro hle
    have hcases := abs_le.mp hle
    rw [finGVZHamiltonian_eq_tridiagonal]
    split_ifs with h1 h2 h3
    · rcases Nat.eq_zero_or_pos x.1 with hx0 | hxpos
      · exact add_pos_of_pos_of_nonneg (hBpos x (by omega)) (hBD.D_nonneg x)
      · exact add_pos_of_nonneg_of_pos (hBD.B_nonneg x) (hDpos x hxpos)
    · exact Real.sqrt_pos.mpr (mul_pos (hBpos y (by have := x.2; omega)) (hDpos x (by omega)))
    · exact Real.sqrt_pos.mpr (mul_pos (hBpos x (by have := y.2; omega)) (hDpos y (by omega)))
    · exfalso; omega

/-- Sign-gauged orthonormal eigenmodes `φ̂'_n(x) = (-1)^x φ̂_n(x)` of `finGVZHamiltonian B D`. -/
def finGVZEigenmode {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n x : Fin (N + 1)) : ℝ :=
  (-1 : ℝ) ^ x.1 * finPhiHat B D hBD n x

/-- Unapplied definitional expansion of `finGVZEigenmode`. -/
theorem finGVZEigenmode_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D) :
    finGVZEigenmode B D hBD = fun n x ↦ (-1 : ℝ) ^ x.1 * finPhiHat B D hBD n x := by
  rfl

/-- Coordinate evaluation of `finGVZEigenmode`. -/
@[simp]
theorem finGVZEigenmode_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n x : Fin (N + 1)) :
    finGVZEigenmode B D hBD n x = (-1 : ℝ) ^ x.1 * finPhiHat B D hBD n x := by
  rfl

/-- Matrix-vector form `φ̂'_n = S φ̂_n` of the sign-gauged eigenmodes. -/
theorem finGVZEigenmode_eq_mulVec {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    finGVZEigenmode B D hBD n = finSignGauge N *ᵥ finPhiHat B D hBD n := by
  ext x
  simp [finSignGauge_def, Matrix.mulVec_diagonal]

/-- Orthonormality `∑_x φ̂'_n(x) φ̂'_m(x) = δ_{n,m}` of the sign-gauged eigenmodes. -/
theorem finGVZEigenmode_orthonormal {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finGVZEigenmode B D hBD n x * finGVZEigenmode B D hBD m x) =
      if n = m then 1 else 0 := by
  have hterm : ∀ x : Fin (N + 1),
      finGVZEigenmode B D hBD n x * finGVZEigenmode B D hBD m x =
        finPhiHat B D hBD n x * finPhiHat B D hBD m x := fun x ↦ by
    rw [finGVZEigenmode_apply, finGVZEigenmode_apply]
    have hsq : (-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.1 = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ x.1 * finPhiHat B D hBD n x * ((-1 : ℝ) ^ x.1 * finPhiHat B D hBD m x)
        = ((-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.1) *
            (finPhiHat B D hBD n x * finPhiHat B D hBD m x) := by ring
      _ = finPhiHat B D hBD n x * finPhiHat B D hBD m x := by rw [hsq, one_mul]
  simp_rw [hterm]
  exact finPhiHat_orthonormal hBD n m

/-- Completeness `∑_n φ̂'_n(x) φ̂'_n(y) = δ_{x,y}` of the sign-gauged eigenmodes. -/
theorem finGVZEigenmode_complete {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    (∑ n : Fin (N + 1), finGVZEigenmode B D hBD n x * finGVZEigenmode B D hBD n y) =
      if x = y then 1 else 0 := by
  have hterm : ∀ n : Fin (N + 1),
      finGVZEigenmode B D hBD n x * finGVZEigenmode B D hBD n y =
        ((-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ y.1) *
          (finPhiHat B D hBD n x * finPhiHat B D hBD n y) := fun n ↦ by
    simp only [finGVZEigenmode_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum, finPhiHat_complete hBD x y]
  by_cases hxy : x = y
  · subst hxy
    have hsq : (-1 : ℝ) ^ x.1 * (-1 : ℝ) ^ x.1 = 1 := by rw [← mul_pow]; norm_num
    simp [hsq]
  · simp [hxy]

/-- Eigenvalue equation `ℋ' φ̂'_n = ℰ(n) φ̂'_n` for `finGVZHamiltonian B D`. -/
theorem finGVZHamiltonian_mulVec_finGVZEigenmode {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    finGVZHamiltonian B D *ᵥ finGVZEigenmode B D hBD n =
      finEigenvalue B D hBD n • finGVZEigenmode B D hBD n := by
  rw [finGVZHamiltonian_eq_conj, finGVZEigenmode_eq_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, finSignGauge_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    finQuantumHamiltonian_mulVec_finPhiHat hBD n, Matrix.mulVec_smul]

/-! ### Section 3: `(N + 1)`-Qubit Pauli XX/XY Spin Chain `ℋ'^{spin}` -/

/-- Bridge identifying `TauCeti.pauli ![1, 0, 0]` (`σ¹`) with the complexified
`QuantumInformation.pauliXMat`. -/
theorem pauli_e1_eq_pauliXMat :
    TauCeti.pauli ![1, 0, 0] = QuantumInformation.pauliXMat.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Bridge identifying `TauCeti.pauli ![0, 1, 0]` (`σ²`) with `QuantumInformation.pauliYMat`. -/
theorem pauli_e2_eq_pauliYMat :
    TauCeti.pauli ![0, 1, 0] = QuantumInformation.pauliYMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Bridge identifying `TauCeti.pauli ![0, 0, 1]` (`σ³`) with the complexified
`QuantumInformation.pauliZMat`. -/
theorem pauli_e3_eq_pauliZMat :
    TauCeti.pauli ![0, 0, 1] = QuantumInformation.pauliZMat.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

private lemma bitSpin_not (b : Bool) :
    QuantumInformation.bitSpin (!b) = -QuantumInformation.bitSpin b := by
  cases b <;> simp

private lemma bitFlip_eq_iff {n : ℕ} (i : Fin n) (w s : Fin n → Bool) :
    QuantumInformation.bitFlip i w = s ↔ w = QuantumInformation.bitFlip i s := by
  constructor <;> rintro rfl <;> simp

private lemma pauliZOp_ket {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    QuantumInformation.pauliZOp i (QuantumInformation.ket s) =
      (QuantumInformation.bitSpin (s i) : ℂ) • QuantumInformation.ket s := by
  ext w
  by_cases hw : w = s
  · subst hw; simp
  · simp [hw]

private lemma pauliXOp_ket {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    QuantumInformation.pauliXOp i (QuantumInformation.ket s) =
      QuantumInformation.ket (QuantumInformation.bitFlip i s) := by
  ext w
  simp [bitFlip_eq_iff]

private lemma pauliYOp_ket {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    QuantumInformation.pauliYOp i (QuantumInformation.ket s) =
      (Complex.I * (QuantumInformation.bitSpin (s i) : ℂ)) •
        QuantumInformation.ket (QuantumInformation.bitFlip i s) := by
  ext w
  simp only [QuantumInformation.pauliYOp_apply, QuantumInformation.ket_apply, PiLp.smul_apply,
    smul_eq_mul, bitFlip_eq_iff]
  split_ifs with hw
  · subst hw
    simp only [QuantumInformation.bitFlip_same, bitSpin_not, Complex.ofReal_neg, mul_one]
    ring
  · ring

private lemma pauliXX_add_pauliYY_ket {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (s : Fin n → Bool) :
    (QuantumInformation.pauliXOp i ∘ₗ QuantumInformation.pauliXOp j +
        QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j)
        (QuantumInformation.ket s) =
      (1 - (QuantumInformation.bitSpin (s i) : ℂ) * (QuantumInformation.bitSpin (s j) : ℂ)) •
        QuantumInformation.ket (QuantumInformation.bitFlip i (QuantumInformation.bitFlip j s)) := by
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, pauliXOp_ket, pauliXOp_ket,
    pauliYOp_ket, map_smul, pauliYOp_ket, QuantumInformation.bitFlip_ne s hij, smul_smul]
  have hcoeff :
      (Complex.I * (QuantumInformation.bitSpin (s j) : ℂ)) *
          (Complex.I * (QuantumInformation.bitSpin (s i) : ℂ)) =
        -((QuantumInformation.bitSpin (s i) : ℂ) * (QuantumInformation.bitSpin (s j) : ℂ)) := by
    calc (Complex.I * (QuantumInformation.bitSpin (s j) : ℂ)) *
            (Complex.I * (QuantumInformation.bitSpin (s i) : ℂ))
        = Complex.I ^ 2 *
            ((QuantumInformation.bitSpin (s i) : ℂ) *
              (QuantumInformation.bitSpin (s j) : ℂ)) := by ring
      _ = -((QuantumInformation.bitSpin (s i) : ℂ) *
            (QuantumInformation.bitSpin (s j) : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hcoeff, sub_smul, one_smul, neg_smul, sub_eq_add_neg]

/-- Grünbaum–Vinet–Zhedanov `(N + 1)`-qubit Pauli XX/XY spin-chain Hamiltonian
(`(\cite{grunbaum}.3.2)`):
`ℋ'^{spin} = (1/2) ∑_{x < N} √(B(x) D(x + 1)) (σ¹_x σ¹_{x+1} + σ²_x σ²_{x+1}) +
(1/2) ∑_x (B(x) + D(x)) (σ³_x + 1)`. -/
def spinChainHamiltonian {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (N + 1) :=
  (1 / 2 : ℂ) • ∑ x : Fin N, (√(B x.castSucc * D x.succ) : ℂ) •
      (QuantumInformation.pauliXOp x.castSucc ∘ₗ QuantumInformation.pauliXOp x.succ +
        QuantumInformation.pauliYOp x.castSucc ∘ₗ QuantumInformation.pauliYOp x.succ) +
    (1 / 2 : ℂ) • ∑ x : Fin (N + 1), (B x + D x : ℂ) •
      (QuantumInformation.pauliZOp x + LinearMap.id)

/-- Definitional expansion of `spinChainHamiltonian`. -/
theorem spinChainHamiltonian_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    spinChainHamiltonian B D =
      (1 / 2 : ℂ) • ∑ x : Fin N, (√(B x.castSucc * D x.succ) : ℂ) •
          (QuantumInformation.pauliXOp x.castSucc ∘ₗ QuantumInformation.pauliXOp x.succ +
            QuantumInformation.pauliYOp x.castSucc ∘ₗ QuantumInformation.pauliYOp x.succ) +
        (1 / 2 : ℂ) • ∑ x : Fin (N + 1), (B x + D x : ℂ) •
          (QuantumInformation.pauliZOp x + LinearMap.id) := by
  rfl

/-- All-spin-down (`σ³_x = -1`) ferromagnetic vacuum configuration `|true, …, true⟩` on `N + 1`
qubits. -/
def spinVacuumConfig (N : ℕ) : Fin (N + 1) → Bool :=
  fun _ ↦ true

/-- Unapplied definitional expansion of `spinVacuumConfig`. -/
theorem spinVacuumConfig_def (N : ℕ) :
    spinVacuumConfig N = fun _ ↦ true := by
  rfl

/-- Coordinate evaluation of `spinVacuumConfig`. -/
@[simp]
theorem spinVacuumConfig_apply (N : ℕ) (x : Fin (N + 1)) :
    spinVacuumConfig N x = true := by
  rfl

/-- Single-excitation bitstring configuration with `false` (`σ³_y = +1`) at site `y` and `true`
(`σ³_x = -1`) at all other sites `x ≠ y`. -/
def singleExcitationConfig {N : ℕ} (y : Fin (N + 1)) : Fin (N + 1) → Bool :=
  Function.update (spinVacuumConfig N) y false

/-- Definitional expansion of `singleExcitationConfig`. -/
theorem singleExcitationConfig_def {N : ℕ} (y : Fin (N + 1)) :
    singleExcitationConfig y = Function.update (spinVacuumConfig N) y false := by
  rfl

/-- Coordinate evaluation of `singleExcitationConfig y` at an arbitrary site `x`. -/
theorem singleExcitationConfig_apply {N : ℕ} (y x : Fin (N + 1)) :
    singleExcitationConfig y x = if x = y then false else true := by
  simp [singleExcitationConfig, Function.update_apply]

/-- At the excited site `y`, `singleExcitationConfig y y = false`. -/
@[simp]
theorem singleExcitationConfig_same {N : ℕ} (y : Fin (N + 1)) :
    singleExcitationConfig y y = false := by
  simp [singleExcitationConfig]

/-- Away from the excited site (`x ≠ y`), `singleExcitationConfig y x = true`. -/
theorem singleExcitationConfig_of_ne {N : ℕ} {y x : Fin (N + 1)} (hx : x ≠ y) :
    singleExcitationConfig y x = true := by
  simp [singleExcitationConfig, hx]

/-- Injectivity of `singleExcitationConfig`: distinct sites yield distinct bitstrings. -/
theorem singleExcitationConfig_injective (N : ℕ) :
    Function.Injective (singleExcitationConfig (N := N)) := by
  intro x y hxy
  by_contra hne
  have h := congr_fun hxy x
  rw [singleExcitationConfig_same, singleExcitationConfig_of_ne hne] at h
  cases h

/-- Single-excitation computational basis ket `|1_y⟩` on `QuantumInformation.QubitSpace (N + 1)`. -/
def singleExcitationKet {N : ℕ} (y : Fin (N + 1)) : QuantumInformation.QubitSpace (N + 1) :=
  QuantumInformation.ket (singleExcitationConfig y)

/-- Definitional expansion of `singleExcitationKet`. -/
theorem singleExcitationKet_def {N : ℕ} (y : Fin (N + 1)) :
    singleExcitationKet y = QuantumInformation.ket (singleExcitationConfig y) := by
  rfl

/-- Single-excitation `(N + 1)`-dimensional subspace spanned by `{|1_y⟩}_{y ∈ Fin (N + 1)}`. -/
def singleExcitationSubspace (N : ℕ) : Submodule ℂ (QuantumInformation.QubitSpace (N + 1)) :=
  Submodule.span ℂ (Set.range (singleExcitationKet (N := N)))

/-- Definitional expansion of `singleExcitationSubspace`. -/
theorem singleExcitationSubspace_def (N : ℕ) :
    singleExcitationSubspace N = Submodule.span ℂ (Set.range (singleExcitationKet (N := N))) := by
  rfl

/-- The ferromagnetic vacuum ket `|true, …, true⟩` is a zero-energy eigenstate of
`spinChainHamiltonian B D`. -/
theorem spinChainHamiltonian_vacuum {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    spinChainHamiltonian B D (QuantumInformation.ket (spinVacuumConfig N)) = 0 := by
  rw [spinChainHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  have hxy : ∑ x : Fin N,
      ((√(B x.castSucc * D x.succ) : ℂ) •
        (QuantumInformation.pauliXOp x.castSucc ∘ₗ QuantumInformation.pauliXOp x.succ +
          QuantumInformation.pauliYOp x.castSucc ∘ₗ QuantumInformation.pauliYOp x.succ))
        (QuantumInformation.ket (spinVacuumConfig N)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : x.castSucc ≠ x.succ := fun h ↦ by
      have hv := congr_arg Fin.val h; simp at hv
    rw [LinearMap.smul_apply, pauliXX_add_pauliYY_ket hne]
    simp
  have hz : ∑ x : Fin (N + 1),
      ((B x + D x : ℂ) •
        (QuantumInformation.pauliZOp x +
          (LinearMap.id : QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ]
            QuantumInformation.QubitSpace (N + 1))))
        (QuantumInformation.ket (spinVacuumConfig N)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.add_apply, pauliZOp_ket, LinearMap.id_apply]
    simp [neg_smul]
  rw [hxy, hz, smul_zero, add_zero]

/-- Orthonormality `⟨1_x | 1_y⟩ = δ_{x,y}` of the single-excitation basis kets. -/
theorem inner_singleExcitationKet {N : ℕ} (x y : Fin (N + 1)) :
    ⟪singleExcitationKet x, singleExcitationKet y⟫_ℂ = if x = y then 1 else 0 := by
  rw [singleExcitationKet_def, singleExcitationKet_def, QuantumInformation.inner_ket_left,
    QuantumInformation.ket_apply]
  simp [(singleExcitationConfig_injective N).eq_iff]

/-- Every single-excitation ket `singleExcitationKet y` is a normalized quantum state. -/
theorem isNormalizedState_singleExcitationKet {N : ℕ} (y : Fin (N + 1)) :
    QuantumInformation.IsNormalizedState (singleExcitationKet y) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖singleExcitationKet y‖ ^ 2 = 1 ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, one_pow]
    simpa using congr_arg RCLike.re (inner_singleExcitationKet y y)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma bitFlip_pair_singleExcitationConfig_left {N : ℕ} {i j : Fin (N + 1)}
    (hij : i ≠ j) :
    QuantumInformation.bitFlip i (QuantumInformation.bitFlip j (singleExcitationConfig i)) =
      singleExcitationConfig j := by
  ext z
  by_cases hzi : z = i
  · subst hzi; simp [QuantumInformation.bitFlip_eval, singleExcitationConfig_apply, hij]
  · by_cases hzj : z = j
    · subst hzj; simp [QuantumInformation.bitFlip_eval, singleExcitationConfig_apply, hij.symm]
    · simp [QuantumInformation.bitFlip_eval, singleExcitationConfig_apply, hzi, hzj]

private lemma bitFlip_pair_singleExcitationConfig_right {N : ℕ} {i j : Fin (N + 1)}
    (hij : i ≠ j) :
    QuantumInformation.bitFlip i (QuantumInformation.bitFlip j (singleExcitationConfig j)) =
      singleExcitationConfig i := by
  ext z
  by_cases hzi : z = i
  · subst hzi; simp [QuantumInformation.bitFlip_eval, singleExcitationConfig_apply, hij]
  · by_cases hzj : z = j
    · subst hzj; simp [QuantumInformation.bitFlip_eval, singleExcitationConfig_apply, hij.symm]
    · simp [QuantumInformation.bitFlip_eval, singleExcitationConfig_apply, hzi, hzj]

private lemma sum_fin_castSucc_eq {N : ℕ} {M : Type*} [AddCommMonoid M] (y : Fin (N + 1))
    (f : Fin N → M) :
    (∑ k : Fin N, if k.castSucc = y then f k else 0) =
      if hy : y.1 < N then f ⟨y.1, hy⟩ else 0 := by
  split_ifs with hy
  · rw [Finset.sum_eq_single (⟨y.1, hy⟩ : Fin N)]
    · have heq : (⟨y.1, hy⟩ : Fin N).castSucc = y := Fin.ext rfl
      simp [heq]
    · intro k _ hne
      have hne' : k.castSucc ≠ y := fun h ↦ hne (Fin.ext (by simpa using congr_arg Fin.val h))
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.castSucc ≠ y := fun h ↦ hy (h ▸ k.2)
    simp [hne]

private lemma sum_fin_succ_eq {N : ℕ} {M : Type*} [AddCommMonoid M] (y : Fin (N + 1))
    (f : Fin N → M) :
    (∑ k : Fin N, if k.succ = y then f k else 0) =
      if hy0 : 0 < y.1 then f ⟨y.1 - 1, by have := y.2; omega⟩ else 0 := by
  split_ifs with hy0
  · rw [Finset.sum_eq_single (⟨y.1 - 1, by have := y.2; omega⟩ : Fin N)]
    · have heq : (⟨y.1 - 1, by have := y.2; omega⟩ : Fin N).succ = y :=
        Fin.ext (Nat.sub_add_cancel hy0)
      simp [heq]
    · intro k _ hne
      have hne' : k.succ ≠ y := fun h ↦ hne (Fin.ext (by
        have hv := congr_arg Fin.val h; simp at hv; dsimp; omega))
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.succ ≠ y := fun h ↦ by
      have hv := congr_arg Fin.val h; simp at hv; omega
    simp [hne]

/-- Exact action of `spinChainHamiltonian B D` on single-excitation basis kets:
`ℋ'^{spin} |1_y⟩ = ∑_x ℋ'_{x,y} |1_x⟩`. -/
theorem spinChainHamiltonian_singleExcitationKet {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (y : Fin (N + 1)) :
    spinChainHamiltonian B D (singleExcitationKet y) =
      ∑ x : Fin (N + 1), (finGVZHamiltonian B D x y : ℂ) • singleExcitationKet x := by
  rw [spinChainHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum, Finset.smul_sum]
  have hc_pm : ∀ r : ℂ, (1 / 2 : ℂ) * r * (1 - (1 : ℝ) * (-1 : ℝ)) = r := fun r ↦ by
    push_cast; ring
  have hc_mp : ∀ r : ℂ, (1 / 2 : ℂ) * r * (1 - (-1 : ℝ) * (1 : ℝ)) = r := fun r ↦ by
    push_cast; ring
  have hc_mm : ∀ r : ℂ, (1 / 2 : ℂ) * r * (1 - (-1 : ℝ) * (-1 : ℝ)) = 0 := fun r ↦ by
    push_cast; ring
  have hxy_term : ∀ k : Fin N,
      (1 / 2 : ℂ) • ((√(B k.castSucc * D k.succ) : ℂ) •
        (QuantumInformation.pauliXOp k.castSucc ∘ₗ QuantumInformation.pauliXOp k.succ +
          QuantumInformation.pauliYOp k.castSucc ∘ₗ QuantumInformation.pauliYOp k.succ))
        (singleExcitationKet y) =
      (if k.castSucc = y then
          (√(B y * D k.succ) : ℂ) • singleExcitationKet k.succ else 0) +
        (if k.succ = y then
          (√(B k.castSucc * D y) : ℂ) • singleExcitationKet k.castSucc else 0) := fun k ↦ by
    have hne : k.castSucc ≠ k.succ := fun h ↦ by
      have hv := congr_arg Fin.val h; simp at hv
    rw [singleExcitationKet_def, LinearMap.smul_apply, pauliXX_add_pauliYY_ket hne, smul_smul,
      smul_smul]
    by_cases h1 : k.castSucc = y
    · subst h1
      have h2 : k.succ ≠ k.castSucc := hne.symm
      rw [bitFlip_pair_singleExcitationConfig_left hne, singleExcitationConfig_same,
        singleExcitationConfig_of_ne h2, QuantumInformation.bitSpin_false,
        QuantumInformation.bitSpin_true, hc_pm, ← singleExcitationKet_def]
      simp only [↓reduceIte, h2, add_zero]
    · by_cases h2 : k.succ = y
      · subst h2
        rw [bitFlip_pair_singleExcitationConfig_right hne, singleExcitationConfig_of_ne hne,
          singleExcitationConfig_same, QuantumInformation.bitSpin_true,
          QuantumInformation.bitSpin_false, hc_mp, ← singleExcitationKet_def]
        simp only [h1, ↓reduceIte, zero_add]
      · rw [singleExcitationConfig_of_ne h1, singleExcitationConfig_of_ne h2,
          QuantumInformation.bitSpin_true, hc_mm, zero_smul]
        simp only [h1, h2, ↓reduceIte, add_zero]
  have hz_term : ∀ x : Fin (N + 1),
      (1 / 2 : ℂ) • ((B x + D x : ℂ) •
        (QuantumInformation.pauliZOp x +
          (LinearMap.id : QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ]
            QuantumInformation.QubitSpace (N + 1))))
        (singleExcitationKet y) =
      if x = y then (B y + D y : ℂ) • singleExcitationKet y else 0 := fun x ↦ by
    rw [singleExcitationKet_def, LinearMap.smul_apply, LinearMap.add_apply, pauliZOp_ket,
      LinearMap.id_apply]
    by_cases hxy : x = y
    · subst hxy
      have hc : (1 / 2 : ℂ) * (B x + D x : ℂ) * (2 : ℂ) = (B x + D x : ℂ) := by ring
      rw [singleExcitationConfig_same, QuantumInformation.bitSpin_false, Complex.ofReal_one,
        one_smul, ← two_smul ℂ, smul_smul, smul_smul, hc, ← singleExcitationKet_def]
      simp only [↓reduceIte]
    · rw [singleExcitationConfig_of_ne hxy, QuantumInformation.bitSpin_true,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_add_cancel, smul_zero, smul_zero]
      simp only [hxy, ↓reduceIte]
  simp_rw [hxy_term, hz_term, Finset.sum_add_distrib, sum_fin_castSucc_eq, sum_fin_succ_eq]
  rw [Finset.sum_ite_eq' Finset.univ y]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hrhs : ∀ x : Fin (N + 1),
      (finGVZHamiltonian B D x y : ℂ) • singleExcitationKet x =
        (if x = y then (B y + D y : ℂ) • singleExcitationKet y else 0) +
          (if x.1 = y.1 + 1 then (√(B y * D x) : ℂ) • singleExcitationKet x else 0) +
          (if y.1 = x.1 + 1 then (√(B x * D y) : ℂ) • singleExcitationKet x else 0) := fun x ↦ by
    rw [finGVZHamiltonian_eq_tridiagonal]
    by_cases h1 : x = y
    · subst h1; simp
    · have hv1 : x.1 ≠ y.1 := fun h ↦ h1 (Fin.ext h)
      simp only [h1, hv1, ↓reduceIte, zero_add]
      split_ifs with h2 h3
      · exfalso; omega
      · simp
      · simp
      · simp
  simp_rw [hrhs, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ y]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsub_sum :
      (∑ x : Fin (N + 1),
          if x.1 = y.1 + 1 then (√(B y * D x) : ℂ) • singleExcitationKet x else 0) =
        if hy : y.1 < N then
          (√(B y * D (⟨y.1, hy⟩ : Fin N).succ) : ℂ) •
            singleExcitationKet (⟨y.1, hy⟩ : Fin N).succ
        else 0 := by
    split_ifs with hy
    · rw [Finset.sum_eq_single (⟨y.1, hy⟩ : Fin N).succ]
      · simp
      · intro x _ hne
        have hv : x.1 ≠ y.1 + 1 := fun h ↦ hne (Fin.ext h)
        simp [hv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hv : x.1 ≠ y.1 + 1 := by have := x.2; omega
      simp [hv]
  have hsup_sum :
      (∑ x : Fin (N + 1),
          if y.1 = x.1 + 1 then (√(B x * D y) : ℂ) • singleExcitationKet x else 0) =
        if hy0 : 0 < y.1 then
          (√(B (⟨y.1 - 1, by have := y.2; omega⟩ : Fin N).castSucc * D y) : ℂ) •
            singleExcitationKet (⟨y.1 - 1, by have := y.2; omega⟩ : Fin N).castSucc
        else 0 := by
    split_ifs with hy0
    · rw [Finset.sum_eq_single (⟨y.1 - 1, by have := y.2; omega⟩ : Fin N).castSucc]
      · simp [Nat.sub_add_cancel hy0]
      · intro x _ hne
        have hv : y.1 ≠ x.1 + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
        simp [hv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hv : y.1 ≠ x.1 + 1 := by omega
      simp [hv]
  rw [hsub_sum, hsup_sum]
  abel

/-- Invariance of `singleExcitationSubspace N` under `spinChainHamiltonian B D`. -/
theorem spinChainHamiltonian_mem_singleExcitationSubspace {N : ℕ} (B D : Fin (N + 1) → ℝ)
    {ψ : QuantumInformation.QubitSpace (N + 1)} (hψ : ψ ∈ singleExcitationSubspace N) :
    spinChainHamiltonian B D ψ ∈ singleExcitationSubspace N := by
  rw [singleExcitationSubspace_def] at hψ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨y, rfl⟩
    rw [spinChainHamiltonian_singleExcitationKet]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

/-- Single-excitation matrix elements of `spinChainHamiltonian B D` reproduce `finGVZHamiltonian`:
`⟨1_x | ℋ'^{spin} | 1_y⟩ = ℋ'_{x,y}`. -/
theorem inner_singleExcitationKet_spinChainHamiltonian {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (x y : Fin (N + 1)) :
    ⟪singleExcitationKet x, spinChainHamiltonian B D (singleExcitationKet y)⟫_ℂ =
      (finGVZHamiltonian B D x y : ℂ) := by
  rw [spinChainHamiltonian_singleExcitationKet, inner_sum]
  simp_rw [inner_smul_right, inner_singleExcitationKet]
  simp

/-- Exact `(N + 1)`-qubit single-excitation eigenstates
`|Ψ_n⟩ = ∑_x φ̂'_n(x) |1_x⟩` of `spinChainHamiltonian B D`. -/
def spinChainEigenstate {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n : Fin (N + 1)) : QuantumInformation.QubitSpace (N + 1) :=
  ∑ x : Fin (N + 1), (finGVZEigenmode B D hBD n x : ℂ) • singleExcitationKet x

/-- Definitional expansion of `spinChainEigenstate`. -/
theorem spinChainEigenstate_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n : Fin (N + 1)) :
    spinChainEigenstate B D hBD n =
      ∑ x : Fin (N + 1), (finGVZEigenmode B D hBD n x : ℂ) • singleExcitationKet x := by
  rfl

/-- Every `spinChainEigenstate B D hBD n` lies in `singleExcitationSubspace N`. -/
theorem spinChainEigenstate_mem_singleExcitationSubspace {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    spinChainEigenstate B D hBD n ∈ singleExcitationSubspace N := by
  rw [spinChainEigenstate_def, singleExcitationSubspace_def]
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Orthonormality `⟨Ψ_m | Ψ_n⟩ = δ_{m,n}` of the spin-chain single-excitation eigenstates. -/
theorem inner_spinChainEigenstate {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (m n : Fin (N + 1)) :
    ⟪spinChainEigenstate B D hBD m, spinChainEigenstate B D hBD n⟫_ℂ =
      if m = n then 1 else 0 := by
  rw [spinChainEigenstate_def, spinChainEigenstate_def, sum_inner]
  simp_rw [inner_smul_left, inner_sum, inner_smul_right, inner_singleExcitationKet,
    Complex.conj_ofReal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, finGVZEigenmode_orthonormal hBD m n]
  split_ifs <;> simp

/-- Every spin-chain eigenstate `spinChainEigenstate B D hBD n` is normalized (`‖Ψ_n‖ = 1`). -/
theorem isNormalizedState_spinChainEigenstate {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    QuantumInformation.IsNormalizedState (spinChainEigenstate B D hBD n) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖spinChainEigenstate B D hBD n‖ ^ 2 = 1 ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, one_pow]
    simpa using congr_arg RCLike.re (inner_spinChainEigenstate hBD n n)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Exact spin-chain eigenvalue equation `ℋ'^{spin} |Ψ_n⟩ = ℰ(n) |Ψ_n⟩` on
`QuantumInformation.QubitSpace (N + 1)`. -/
theorem spinChainHamiltonian_spinChainEigenstate {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    spinChainHamiltonian B D (spinChainEigenstate B D hBD n) =
      (finEigenvalue B D hBD n : ℂ) • spinChainEigenstate B D hBD n := by
  rw [spinChainEigenstate_def, map_sum, Finset.smul_sum]
  simp_rw [map_smul, spinChainHamiltonian_singleExcitationKet, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hmul :
      ∑ y : Fin (N + 1),
          (finGVZEigenmode B D hBD n y : ℂ) * (finGVZHamiltonian B D x y : ℂ) =
        (((finGVZHamiltonian B D *ᵥ finGVZEigenmode B D hBD n) x : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]
  rw [hmul, finGVZHamiltonian_mulVec_finGVZEigenmode hBD n]
  simp

/-- Inverse basis expansion `|1_y⟩ = ∑_n φ̂'_n(y) |Ψ_n⟩` expressing each single-excitation site
ket in the spin-chain eigenstate basis. -/
theorem singleExcitationKet_eq_sum_spinChainEigenstate {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (y : Fin (N + 1)) :
    singleExcitationKet y =
      ∑ n : Fin (N + 1), (finGVZEigenmode B D hBD n y : ℂ) • spinChainEigenstate B D hBD n := by
  simp_rw [spinChainEigenstate_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcoeff : ∀ x : Fin (N + 1),
      (∑ n : Fin (N + 1),
          (finGVZEigenmode B D hBD n y : ℂ) * (finGVZEigenmode B D hBD n x : ℂ)) =
        if y = x then 1 else 0 := fun x ↦ by
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, finGVZEigenmode_complete hBD y x]
    split_ifs <;> simp
  simp_rw [← Finset.sum_smul, hcoeff, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Papers.arxiv_2212_10710
