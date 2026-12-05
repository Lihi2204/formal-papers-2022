module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Hao, Xuxin Huang, Chunjing Jia,
   Cheng Peng, "A quantum-inspired tensor network method for constrained combinatorial
   optimization problems", arXiv:2203.15246, https://arxiv.org/abs/2203.15246, DOI:
   https://doi.org/10.3389/fphy.2022.906590. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Hamiltonians and Penalty-Free Postselection Projector

Formalizes Sections 2.1 and 2.2 (`main.tex:85-127`, Eqs. 1–7) of Tianyi Hao, Xuxin Huang,
Chunjing Jia, and Cheng Peng, *A quantum-inspired tensor network method for constrained
combinatorial optimization problems* (`arXiv:2203.15246`).

## Main definitions

- `Papers.arxiv_2203_15246.diagHamiltonian`: diagonal problem Hamiltonian
  `H = ∑ x, a x |x⟩⟨x|` (Eq. 1) acting on `EuclideanSpace ℂ (V → Bool)`.
- `Papers.arxiv_2203_15246.pauliZOp`: single-qubit Pauli-`Z` operator `Z_i` placed on variable
  `i : V`, lifted from `Cslib.Quantum.pauliZ`.
- `Papers.arxiv_2203_15246.linearHamiltonianEq4`: the paper's Eq. (4) Hamiltonian
  `∑ i, (w i / 2) (Z_i - I)` (whose eigenvalue on `|x⟩` is `-w^T x`).
- `Papers.arxiv_2203_15246.linearHamiltonianPos`: the sign-opposite Hamiltonian
  `∑ i, (w i / 2) (I - Z_i)` (Fig. 4 caption, whose eigenvalue on `|x⟩` is `+w^T x`).
- `Papers.arxiv_2203_15246.feasibleProjector`: orthogonal projector `P = ∑_{x ∈ S} |x⟩⟨x|`
  onto the feasible subspace `S` (Eq. 5).

## Main results

- `Papers.arxiv_2203_15246.linearHamiltonianEq4_eq_diag` and
  `Papers.arxiv_2203_15246.linearHamiltonianPos_eq_diag`: exact eigenvalue identities, plus
  `Papers.arxiv_2203_15246.linearHamiltonianEq4_sign_note_witness` documenting the sign
  difference between Eq. (3) (`min w^T x`) and Eq. (4) (`max w^T x` / `min (-w^T x)`).
- `Papers.arxiv_2203_15246.min_le_rayleighQuotient_diagHamiltonian` and
  `Papers.arxiv_2203_15246.rayleighQuotient_diagHamiltonian_eq_min_iff`: Rayleigh-quotient
  ground-state equivalence for unconstrained binary optimization.
- `Papers.arxiv_2203_15246.feasibleProjector_idempotent`,
  `Papers.arxiv_2203_15246.projected_rayleighQuotient_eq`, and
  `Papers.arxiv_2203_15246.projected_min_le_rayleighQuotient`: exact equivalence between
  constrained optimization on `S` and the projected Rayleigh quotient (Eqs. 5–7).
- `Papers.arxiv_2203_15246.php_min_le_rayleighQuotient_of_min_nonpos`,
  `Papers.arxiv_2203_15246.php_minimizer_in_range_of_min_neg`, and
  `Papers.arxiv_2203_15246.php_groundState_infeasible_witness_of_pos`: sharp spectral
  criterion for when normalized ground states of `P H P` stay inside the feasible subspace.
-/

public section

namespace Papers.arxiv_2203_15246

open scoped ComplexOrder InnerProductSpace
open Cslib.Quantum Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real `0`/`1` encoding of a Boolean decision variable (`false ↦ 0`, `true ↦ 1`). -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
theorem bitVal_false : bitVal false = 0 := by
  simp [bitVal]

@[simp]
theorem bitVal_true : bitVal true = 1 := by
  simp [bitVal]

/-- Nonnegativity of `bitVal`. -/
theorem bitVal_nonneg (b : Bool) : 0 ≤ bitVal b := by
  cases b <;> simp

/-- Upper bound `bitVal b ≤ 1`. -/
theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> simp

/-- Linear binary objective `w^T x = ∑ i, w i * x_i` (`main.tex:96`, Eq. 3). -/
def linearObj (w : V → ℝ) (x : V → Bool) : ℝ :=
  ∑ i : V, w i * bitVal (x i)

omit [DecidableEq V] in
/-- Formula for `linearObj w x` as a finite sum over `V`. -/
theorem linearObj_eq_sum (w : V → ℝ) (x : V → Bool) :
    linearObj w x = ∑ i : V, w i * bitVal (x i) := by
  unfold linearObj
  rfl

/-- The diagonal matrix `diag(a)` in the computational basis `V → Bool` (Eq. 1, `main.tex:88`). -/
noncomputable def diagHamiltonianMatrix (a : (V → Bool) → ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal fun x ↦ (a x : ℂ)

/-- Diagonal problem Hamiltonian `H = ∑ x, a x |x⟩⟨x|` acting as a bounded linear operator on
the `|V|`-qubit Hilbert space `EuclideanSpace ℂ (V → Bool)` (Eq. 1, `main.tex:88`). -/
noncomputable def diagHamiltonian (a : (V → Bool) → ℝ) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (diagHamiltonianMatrix a)

/-- Identification of `diagHamiltonian a` with the `Matrix.toEuclideanCLM` of `Matrix.diagonal`. -/
theorem diagHamiltonian_eq_toEuclideanCLM (a : (V → Bool) → ℝ) :
    diagHamiltonian a =
      Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (Matrix.diagonal fun x ↦ (a x : ℂ)) := by
  unfold diagHamiltonian diagHamiltonianMatrix
  rfl

/-- Coordinate action of `diagHamiltonian a` on an arbitrary state `ψ`. -/
@[simp]
theorem diagHamiltonian_apply_ofLp (a : (V → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (V → Bool)) (x : V → Bool) :
    (diagHamiltonian a ψ).ofLp x = (a x : ℂ) * ψ.ofLp x := by
  rw [diagHamiltonian, Matrix.ofLp_toEuclideanCLM, diagHamiltonianMatrix, Matrix.mulVec_diagonal]

/-- Computational basis state `|x⟩` is an eigenstate of `diagHamiltonian a` with eigenvalue
`a x`. -/
@[simp]
theorem diagHamiltonian_ket (a : (V → Bool) → ℝ) (x : V → Bool) :
    diagHamiltonian a (ket x) = (a x : ℂ) • ket x := by
  ext y
  rw [diagHamiltonian_apply_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Explicit outer-product expansion `H |ψ⟩ = ∑ x, a x ⟨x | ψ⟩ |x⟩` (Eq. 1, `main.tex:88`). -/
theorem diagHamiltonian_eq_sum_outer (a : (V → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    diagHamiltonian a ψ = ∑ x : V → Bool, ((a x : ℂ) * ⟪ket x, ψ⟫_ℂ) • ket x := by
  have hinner : ∀ x : V → Bool, ⟪ket x, ψ⟫_ℂ = ψ.ofLp x := by
    intro x
    rw [PiLp.inner_apply, Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro y _ hyx
      simp [ket_apply, hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  ext y
  rw [diagHamiltonian_apply_ofLp, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · simp [hinner, ket_apply]
  · intro x _ hxy
    simp [ket_apply, Ne.symm hxy]
  · intro hy; exact (hy (Finset.mem_univ y)).elim

omit [DecidableEq V] in
/-- `diagHamiltonianMatrix a` is Hermitian for any real diagonal `a`. -/
theorem diagHamiltonianMatrix_isHermitian (a : (V → Bool) → ℝ) :
    (diagHamiltonianMatrix a).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, diagHamiltonianMatrix, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · have h' : x ≠ y := fun heq ↦ h heq.symm
    simp [h, h']

/-- Every real diagonal problem Hamiltonian is self-adjoint. -/
theorem diagHamiltonian_isSelfAdjoint (a : (V → Bool) → ℝ) :
    IsSelfAdjoint (diagHamiltonian a) := by
  rw [IsSelfAdjoint, diagHamiltonian, ← map_star]
  congr 1
  exact diagHamiltonianMatrix_isHermitian a

/-- Any two diagonal Hamiltonians commute. -/
theorem diagHamiltonian_commute (a b : (V → Bool) → ℝ) :
    Commute (diagHamiltonian a) (diagHamiltonian b) := by
  rw [Commute, SemiconjBy, diagHamiltonian, diagHamiltonian, ← map_mul, ← map_mul]
  congr 1
  simp only [diagHamiltonianMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

/-- Linearity: sum of diagonal Hamiltonians is the diagonal Hamiltonian of the sum. -/
theorem diagHamiltonian_add (a b : (V → Bool) → ℝ) :
    diagHamiltonian a + diagHamiltonian b = diagHamiltonian (fun x ↦ a x + b x) := by
  rw [diagHamiltonian, diagHamiltonian, diagHamiltonian, ← map_add]
  congr 1
  ext x y
  simp only [Matrix.add_apply, diagHamiltonianMatrix, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Negation of a diagonal Hamiltonian negates its diagonal energies. -/
theorem diagHamiltonian_neg (a : (V → Bool) → ℝ) :
    -diagHamiltonian a = diagHamiltonian (fun x ↦ -a x) := by
  rw [diagHamiltonian, diagHamiltonian, ← map_neg]
  congr 1
  ext x y
  simp only [Matrix.neg_apply, diagHamiltonianMatrix, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Product of two diagonal Hamiltonians multiplies their diagonal energies. -/
theorem diagHamiltonian_mul (a b : (V → Bool) → ℝ) :
    diagHamiltonian a * diagHamiltonian b = diagHamiltonian (fun x ↦ a x * b x) := by
  rw [diagHamiltonian, diagHamiltonian, diagHamiltonian, ← map_mul]
  congr 1
  simp only [diagHamiltonianMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  simp

/-- Real scalar multiplication of a diagonal Hamiltonian scales its diagonal energies. -/
theorem diagHamiltonian_smul (c : ℝ) (a : (V → Bool) → ℝ) :
    (c : ℂ) • diagHamiltonian a = diagHamiltonian (fun x ↦ c * a x) := by
  rw [diagHamiltonian, diagHamiltonian, ← map_smul]
  congr 1
  ext x y
  simp only [Matrix.smul_apply, diagHamiltonianMatrix, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Finite sum of diagonal Hamiltonians. -/
theorem sum_diagHamiltonian {ι : Type*} (s : Finset ι) (f : ι → (V → Bool) → ℝ) :
    ∑ i ∈ s, diagHamiltonian (f i) = diagHamiltonian (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ψ x
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, diagHamiltonian_add]
    congr 1
    funext x
    rw [Finset.sum_insert ha]

/-! ### Pauli-`Z` operators and linear binary Hamiltonians -/

/-- Matrix of the single-qubit Pauli-`Z` operator acting on qubit `i : V`, lifted from
`Cslib.Quantum.pauliZ` (`main.tex:90`). -/
noncomputable def pauliZMatrix (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal fun x ↦ Cslib.Quantum.pauliZ (x i) (x i)

/-- Single-qubit Pauli-`Z` operator `Z_i = |0⟩⟨0| - |1⟩⟨1|` on qubit `i : V` (`main.tex:90`). -/
noncomputable def pauliZOp (i : V) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (pauliZMatrix i)

/-- `pauliZOp i` is the diagonal Hamiltonian with eigenvalue `1 - 2 * bitVal (x i)`. -/
theorem pauliZOp_eq_diagHamiltonian (i : V) :
    pauliZOp i = diagHamiltonian (fun x ↦ 1 - 2 * bitVal (x i)) := by
  rw [pauliZOp, diagHamiltonian]
  congr 1
  ext x y
  simp only [pauliZMatrix, diagHamiltonianMatrix, Matrix.diagonal_apply, pauliZ_apply]
  by_cases hxy : x = y
  · subst hxy
    cases hxi : x i <;> norm_num [bitVal]
  · simp [hxy]

/-- Action of `pauliZOp i` on a computational basis vector `|x⟩`. -/
@[simp]
theorem pauliZOp_ket (i : V) (x : V → Bool) :
    pauliZOp i (ket x) = (if x i then (-1 : ℂ) else 1) • ket x := by
  rw [pauliZOp_eq_diagHamiltonian, diagHamiltonian_ket]
  cases h : x i
  · simp
  · norm_num

/-- `pauliZOp i` is self-adjoint. -/
theorem pauliZOp_isSelfAdjoint (i : V) : IsSelfAdjoint (pauliZOp i) := by
  rw [pauliZOp_eq_diagHamiltonian]
  exact diagHamiltonian_isSelfAdjoint _

/-- `Z_i^2 = I` on the multi-qubit register. -/
theorem pauliZOp_mul_self (i : V) : pauliZOp i * pauliZOp i = 1 := by
  rw [pauliZOp_eq_diagHamiltonian, diagHamiltonian_mul]
  ext ψ x
  rw [diagHamiltonian_apply_ofLp, one_apply_eq_self]
  cases h : x i <;> norm_num

/-- Pauli-`Z` operators on different (or identical) qubits commute. -/
theorem pauliZOp_commute (i j : V) : Commute (pauliZOp i) (pauliZOp j) := by
  rw [pauliZOp_eq_diagHamiltonian, pauliZOp_eq_diagHamiltonian]
  exact diagHamiltonian_commute _ _

/-- Every Pauli-`Z` operator commutes with every diagonal Hamiltonian. -/
theorem pauliZOp_commute_diagHamiltonian (i : V) (a : (V → Bool) → ℝ) :
    Commute (pauliZOp i) (diagHamiltonian a) := by
  rw [pauliZOp_eq_diagHamiltonian]
  exact diagHamiltonian_commute _ _

/-- Single-qubit Pauli-`Z` as a 1-qubit `Cslib.Quantum.Gate 1`. -/
noncomputable def pauliZGate : Cslib.Quantum.Gate 1 :=
  ⟨Matrix.reindex (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm
      Cslib.Quantum.pauliZ, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply,
      Equiv.symm_symm, Equiv.funUnique_apply, Fin.default_eq_zero, pauliZ_apply]
    have hsum :
        (∑ k : Fin 1 → Bool,
          (if y 0 = k 0 then if y 0 = true then (-1 : ℂ) else 1 else 0) *
            star (if x 0 = k 0 then if x 0 = true then (-1 : ℂ) else 1 else 0)) =
          if y 0 = x 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (fun _ ↦ y 0)]
      · cases hy : y 0 <;> cases hx : x 0 <;> simp
      · intro k _ hk
        have hne : y 0 ≠ k 0 := fun heq ↦ hk (funext fun j ↦ by
          rw [Subsingleton.elim j 0]; exact heq.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]
    have hiff : (y = x) ↔ (y 0 = x 0) :=
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h⟩
    simp [hiff]⟩

/-- Embedding of a single wire `i : Fin n` as a `Fin 1 ↪ Fin n`. -/
def wireEmbedding {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

@[simp]
theorem wireEmbedding_apply {n : ℕ} (i : Fin n) (k : Fin 1) : wireEmbedding i k = i := by
  unfold wireEmbedding
  rfl

/-- Placing `pauliZGate` on wire `i : Fin n` via `Cslib.Quantum.place` reproduces
`pauliZMatrix i` on `Qubits n`. -/
theorem pauliZMatrix_eq_place {n : ℕ} (i : Fin n) :
    pauliZMatrix i =
      (Cslib.Quantum.place (wireEmbedding i) pauliZGate :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [pauliZMatrix, Matrix.diagonal_apply, Cslib.Quantum.place_apply]
  simp only [pauliZGate, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.funUnique_apply, Fin.default_eq_zero, Function.comp_apply, pauliZ_apply,
    wireEmbedding_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp only [hyx, ↓reduceIte]
    have hbot :
        (∀ j : Fin n, (¬∃ _ : Fin 1, i = j) → y j = x j) → y i = x i → False := by
      intro hother heq
      apply hyx
      funext j
      by_cases hij : i = j
      · subst hij; exact heq
      · exact hother j (by rintro ⟨_, h⟩; exact hij h)
    split_ifs with hother heq
    · exact (hbot hother heq).elim
    · exact (hbot hother heq).elim
    · rfl
    · rfl

/-- The linear binary Hamiltonian written in Eq. (4) (`main.tex:101`):
`H = ∑ i, (w i / 2) (Z_i - I)`. Its eigenvalue on `|x⟩` is `-w^T x`. -/
noncomputable def linearHamiltonianEq4 (w : V → ℝ) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  ∑ i : V, ((w i / 2 : ℝ) : ℂ) • (pauliZOp i - 1)

/-- The sign-flipped linear binary Hamiltonian from the Fig. 4 caption (`main.tex:256`):
`H_+ = ∑ i, (w i / 2) (I - Z_i)`. Its eigenvalue on `|x⟩` is `+w^T x`. -/
noncomputable def linearHamiltonianPos (w : V → ℝ) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  ∑ i : V, ((w i / 2 : ℝ) : ℂ) • (1 - pauliZOp i)

/-- Single-site term `(w_i / 2)(Z_i - I)` equals `diag(x ↦ -w_i x_i)`. -/
theorem linearHamiltonianEq4_term_eq_diag (w : V → ℝ) (i : V) :
    ((w i / 2 : ℝ) : ℂ) • (pauliZOp i - 1) =
      diagHamiltonian (fun x ↦ -(w i * bitVal (x i))) := by
  ext ψ x
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, one_apply_eq_self,
    pauliZOp_eq_diagHamiltonian, diagHamiltonian_apply_ofLp, WithLp.ofLp_smul, WithLp.ofLp_sub,
    smul_eq_mul]
  cases x i
  · simp
  · simp; ring

/-- Single-site term `(w_i / 2)(I - Z_i)` equals `diag(x ↦ w_i x_i)`. -/
theorem linearHamiltonianPos_term_eq_diag (w : V → ℝ) (i : V) :
    ((w i / 2 : ℝ) : ℂ) • (1 - pauliZOp i) =
      diagHamiltonian (fun x ↦ w i * bitVal (x i)) := by
  ext ψ x
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, one_apply_eq_self,
    pauliZOp_eq_diagHamiltonian, diagHamiltonian_apply_ofLp, WithLp.ofLp_smul, WithLp.ofLp_sub,
    smul_eq_mul]
  cases x i
  · simp
  · simp; ring

/-- Eq. (4) Hamiltonian `∑ i, (w i / 2)(Z_i - I)` is diagonal with eigenvalues `-w^T x`
(so its ground state maximizes `w^T x`, matching Section 2.1 maximization and Section 3 profit
maximization). -/
theorem linearHamiltonianEq4_eq_diag (w : V → ℝ) :
    linearHamiltonianEq4 w = diagHamiltonian (fun x ↦ -linearObj w x) := by
  unfold linearHamiltonianEq4
  have h1 :
      (∑ i : V, ((w i / 2 : ℝ) : ℂ) • (pauliZOp i - 1)) =
        ∑ i : V, diagHamiltonian (fun x ↦ -(w i * bitVal (x i))) :=
    Finset.sum_congr rfl fun i _ ↦ linearHamiltonianEq4_term_eq_diag w i
  rw [h1, sum_diagHamiltonian]
  congr 1
  funext x
  simp [linearObj, Finset.sum_neg_distrib]

/-- Fig. 4 caption Hamiltonian `∑ i, (w i / 2)(I - Z_i)` is diagonal with eigenvalues `+w^T x`
(so its ground state minimizes `w^T x`, matching Eq. 3). -/
theorem linearHamiltonianPos_eq_diag (w : V → ℝ) :
    linearHamiltonianPos w = diagHamiltonian (linearObj w) := by
  unfold linearHamiltonianPos
  have h1 :
      (∑ i : V, ((w i / 2 : ℝ) : ℂ) • (1 - pauliZOp i)) =
        ∑ i : V, diagHamiltonian (fun x ↦ w i * bitVal (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ linearHamiltonianPos_term_eq_diag w i
  rw [h1, sum_diagHamiltonian]
  rfl

/-- Eigenvalue of `linearHamiltonianEq4 w` on basis state `|x⟩` is `-w^T x`. -/
@[simp]
theorem linearHamiltonianEq4_ket (w : V → ℝ) (x : V → Bool) :
    linearHamiltonianEq4 w (ket x) = (-linearObj w x : ℂ) • ket x := by
  rw [linearHamiltonianEq4_eq_diag, diagHamiltonian_ket]
  simp

/-- Eigenvalue of `linearHamiltonianPos w` on basis state `|x⟩` is `+w^T x`. -/
@[simp]
theorem linearHamiltonianPos_ket (w : V → ℝ) (x : V → Bool) :
    linearHamiltonianPos w (ket x) = (linearObj w x : ℂ) • ket x := by
  rw [linearHamiltonianPos_eq_diag, diagHamiltonian_ket]

/-! ### Rayleigh quotient energy and unconstrained ground-state equivalence -/

/-- Exact formula for `re ⟪H ψ, ψ⟫` of a diagonal Hamiltonian. -/
theorem reApplyInnerSelf_diagHamiltonian (a : (V → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    (diagHamiltonian a).reApplyInnerSelf ψ = ∑ x : V → Bool, a x * ‖ψ.ofLp x‖ ^ 2 := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, PiLp.inner_apply, RCLike.re_to_complex,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [diagHamiltonian_apply_ofLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x) = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    norm_cast
  have hmul :
      ψ.ofLp x * ((a x : ℂ) * starRingEnd ℂ (ψ.ofLp x)) =
        ((a x * ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ψ.ofLp x * ((a x : ℂ) * starRingEnd ℂ (ψ.ofLp x))
          = (a x : ℂ) * (ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x)) := by ring
      _ = ((a x * ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, Complex.ofReal_mul]
  rw [hmul, Complex.ofReal_re]

/-- Exact inner product `⟪ψ, H ψ⟫_ℂ` of a diagonal Hamiltonian is real and equals
`∑ x, a x * ‖ψ x‖^2`. -/
theorem inner_diagHamiltonian (a : (V → Bool) → ℝ) (ψ : EuclideanSpace ℂ (V → Bool)) :
    ⟪ψ, diagHamiltonian a ψ⟫_ℂ = ((∑ x : V → Bool, a x * ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [diagHamiltonian_apply_ofLp, RCLike.inner_apply]
  have hsq : ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x) = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    norm_cast
  calc
    (a x : ℂ) * ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x)
        = (a x : ℂ) * (ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x)) := by ring
    _ = ((a x * ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, Complex.ofReal_mul]

/-- Exact formula for the Rayleigh quotient `E(|ψ⟩) = ⟨ψ|H|ψ⟩ / ⟨ψ|ψ⟩` (`main.tex:105`). -/
theorem rayleighQuotient_diagHamiltonian (a : (V → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    (diagHamiltonian a).rayleighQuotient ψ =
      (∑ x : V → Bool, a x * ‖ψ.ofLp x‖ ^ 2) / ‖ψ‖ ^ 2 := by
  rw [ContinuousLinearMap.rayleighQuotient, reApplyInnerSelf_diagHamiltonian]

/-- The Rayleigh quotient of `diagHamiltonian a` at computational basis state `|x⟩` is `a x`. -/
@[simp]
theorem rayleighQuotient_diagHamiltonian_ket (a : (V → Bool) → ℝ) (x : V → Bool) :
    (diagHamiltonian a).rayleighQuotient (ket x) = a x := by
  rw [rayleighQuotient_diagHamiltonian, norm_ket, one_pow, div_one]
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hyx
    simp [ket_apply, hyx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Variational lower bound: for any nonzero state `ψ`, the Rayleigh quotient of
`diagHamiltonian a` is at least the minimum diagonal energy `min_x a x` (`main.tex:105-106`). -/
theorem min_le_rayleighQuotient_diagHamiltonian (a : (V → Bool) → ℝ)
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ψ ≠ 0) :
    Finset.univ.inf' Finset.univ_nonempty a ≤ (diagHamiltonian a).rayleighQuotient ψ := by
  rw [rayleighQuotient_diagHamiltonian]
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [le_div_iff₀ hnorm_pos, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le a (Finset.mem_univ x)) (sq_nonneg _)

/-- Exact characterization of unconstrained ground states of `diagHamiltonian a`: a nonzero state
`ψ` attains the minimum energy `min_x a x` iff every basis component in its support minimizes `a`.
In particular, every optimal basis state `|x⋆⟩` is a normalized ground state (`main.tex:105-106`).
-/
theorem rayleighQuotient_diagHamiltonian_eq_min_iff (a : (V → Bool) → ℝ)
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ψ ≠ 0) :
    (diagHamiltonian a).rayleighQuotient ψ = Finset.univ.inf' Finset.univ_nonempty a ↔
      ∀ x : V → Bool, ψ.ofLp x ≠ 0 → a x = Finset.univ.inf' Finset.univ_nonempty a := by
  set E0 := Finset.univ.inf' Finset.univ_nonempty a
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [rayleighQuotient_diagHamiltonian, div_eq_iff hnorm_pos.ne', EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  have hdiff :
      (∑ x : V → Bool, a x * ‖ψ.ofLp x‖ ^ 2 = ∑ x : V → Bool, E0 * ‖ψ.ofLp x‖ ^ 2) ↔
        ∑ x : V → Bool, (a x - E0) * ‖ψ.ofLp x‖ ^ 2 = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun x _ ↦ by ring))
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h x hx
      have hterm := h x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm with ha | hzero
      · linarith
      · exact (hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).elim
    · intro h x _
      by_cases hx : ψ.ofLp x = 0
      · simp [hx]
      · rw [h x hx, sub_self, zero_mul]
  · intro x _
    exact mul_nonneg (sub_nonneg.mpr (Finset.inf'_le a (Finset.mem_univ x))) (sq_nonneg _)

/-- Sign-convention witness (`## Formalization Notes`, `main.tex:96,101`): for `n = 1` and `w = 1`,
the Eq. (4) Hamiltonian `∑ (w_i / 2)(Z_i - I)` has ground energy `-1` attained at `x = 1`
(maximizing `w^T x`), whereas `min_{x ∈ {0,1}} w^T x = 0` is attained at `x = 0` and encoded by
`linearHamiltonianPos` (`∑ (w_i / 2)(I - Z_i)`). -/
theorem linearHamiltonianEq4_sign_note_witness :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let x0 : Fin 1 → Bool := fun _ ↦ false
    let x1 : Fin 1 → Bool := fun _ ↦ true
    linearObj w x0 = 0 ∧ linearObj w x1 = 1 ∧
      (linearHamiltonianEq4 w).rayleighQuotient (ket x1) = -1 ∧
      (linearHamiltonianEq4 w).rayleighQuotient (ket x1) <
        (linearHamiltonianEq4 w).rayleighQuotient (ket x0) ∧
      (linearHamiltonianPos w).rayleighQuotient (ket x0) = 0 ∧
      (linearHamiltonianPos w).rayleighQuotient (ket x0) <
        (linearHamiltonianPos w).rayleighQuotient (ket x1) := by
  intro w x0 x1
  rw [linearHamiltonianEq4_eq_diag, linearHamiltonianPos_eq_diag,
    rayleighQuotient_diagHamiltonian_ket, rayleighQuotient_diagHamiltonian_ket,
    rayleighQuotient_diagHamiltonian_ket, rayleighQuotient_diagHamiltonian_ket]
  have h0 : linearObj w x0 = 0 := by simp [w, x0, linearObj]
  have h1 : linearObj w x1 = 1 := by simp [w, x1, linearObj]
  rw [h0, h1]
  norm_num

/-! ### Postselection projector `P` and projected ground states (Section 2.2, Eqs. 5–7) -/

/-- Matrix of the postselection projector `P = ∑_{x ∈ S} |x⟩⟨x|` onto feasible set `S`
(Eq. 5, `main.tex:114`). -/
noncomputable def feasibleProjectorMatrix (S : Finset (V → Bool)) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x ∈ S then (1 : ℂ) else 0

/-- Orthogonal postselection projector `P = ∑_{x ∈ S} |x⟩⟨x|` onto the feasible subspace `S`
(Eq. 5, `main.tex:114`). -/
noncomputable def feasibleProjector (S : Finset (V → Bool)) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (feasibleProjectorMatrix S)

/-- `feasibleProjector S` is a `0`/`1` diagonal Hamiltonian. -/
theorem feasibleProjector_eq_diagHamiltonian (S : Finset (V → Bool)) :
    feasibleProjector S = diagHamiltonian (fun x ↦ if x ∈ S then 1 else 0) := by
  rw [feasibleProjector, diagHamiltonian]
  congr 1
  ext x y
  simp only [feasibleProjectorMatrix, diagHamiltonianMatrix, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Coordinate action of `feasibleProjector S` on a state `ψ`. -/
@[simp]
theorem feasibleProjector_apply_ofLp (S : Finset (V → Bool))
    (ψ : EuclideanSpace ℂ (V → Bool)) (x : V → Bool) :
    (feasibleProjector S ψ).ofLp x = if x ∈ S then ψ.ofLp x else 0 := by
  rw [feasibleProjector_eq_diagHamiltonian, diagHamiltonian_apply_ofLp]
  split_ifs <;> simp

/-- Action of `feasibleProjector S` on a computational basis state `|x⟩`. -/
@[simp]
theorem feasibleProjector_ket (S : Finset (V → Bool)) (x : V → Bool) :
    feasibleProjector S (ket x) = if x ∈ S then ket x else 0 := by
  rw [feasibleProjector_eq_diagHamiltonian, diagHamiltonian_ket]
  split_ifs <;> simp

/-- Outer-product expansion `P |ψ⟩ = ∑_{x ∈ S} ⟨x | ψ⟩ |x⟩` (Eq. 5, `main.tex:114`). -/
theorem feasibleProjector_eq_sum_outer (S : Finset (V → Bool))
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    feasibleProjector S ψ = ∑ x ∈ S, ⟪ket x, ψ⟫_ℂ • ket x := by
  rw [feasibleProjector_eq_diagHamiltonian, diagHamiltonian_eq_sum_outer]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [hx]
  · intro x _ hx
    simp [hx]

/-- Idempotence `P^2 = P` (`main.tex:116`). -/
theorem feasibleProjector_idempotent (S : Finset (V → Bool)) :
    feasibleProjector S * feasibleProjector S = feasibleProjector S := by
  rw [feasibleProjector_eq_diagHamiltonian, diagHamiltonian_mul]
  congr 1
  funext x
  split_ifs <;> simp

/-- Self-adjointness `P† = P`. -/
theorem feasibleProjector_isSelfAdjoint (S : Finset (V → Bool)) :
    IsSelfAdjoint (feasibleProjector S) := by
  rw [feasibleProjector_eq_diagHamiltonian]
  exact diagHamiltonian_isSelfAdjoint _

/-- `P` commutes with any diagonal Hamiltonian `H`. -/
theorem feasibleProjector_commute_diagHamiltonian (S : Finset (V → Bool))
    (a : (V → Bool) → ℝ) :
    Commute (feasibleProjector S) (diagHamiltonian a) := by
  rw [feasibleProjector_eq_diagHamiltonian]
  exact diagHamiltonian_commute _ _

/-- `P H P` is the diagonal Hamiltonian zeroed outside the feasible set `S`. -/
theorem feasibleProjector_mul_diagHamiltonian_mul (S : Finset (V → Bool))
    (a : (V → Bool) → ℝ) :
    feasibleProjector S * diagHamiltonian a * feasibleProjector S =
      diagHamiltonian (fun x ↦ if x ∈ S then a x else 0) := by
  rw [feasibleProjector_eq_diagHamiltonian, diagHamiltonian_mul, diagHamiltonian_mul]
  congr 1
  funext x
  split_ifs <;> simp

/-- The squared norm of the projected state `P |ψ⟩` equals `⟨ψ | P | ψ⟩` and `measureProb ψ S`. -/
theorem norm_sq_feasibleProjector (S : Finset (V → Bool)) (ψ : EuclideanSpace ℂ (V → Bool)) :
    ‖feasibleProjector S ψ‖ ^ 2 = Cslib.Quantum.measureProb ψ S := by
  rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [hx]
  · intro x _ hx
    simp [hx]

/-- `⟨ψ | P | ψ⟩ = ‖P ψ‖^2` (`main.tex:119`). -/
theorem inner_feasibleProjector_self (S : Finset (V → Bool))
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    ⟪ψ, feasibleProjector S ψ⟫_ℂ = ((‖feasibleProjector S ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [feasibleProjector_eq_diagHamiltonian, inner_diagHamiltonian, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx <;> simp [hx]

/-- `⟨P ψ | H | P ψ⟩ = ⟨ψ | P H P | ψ⟩` (`main.tex:119`). -/
theorem inner_diagHamiltonian_feasibleProjector (S : Finset (V → Bool))
    (a : (V → Bool) → ℝ) (ψ : EuclideanSpace ℂ (V → Bool)) :
    ⟪feasibleProjector S ψ, diagHamiltonian a (feasibleProjector S ψ)⟫_ℂ =
      ⟪ψ, (feasibleProjector S * diagHamiltonian a * feasibleProjector S) ψ⟫_ℂ := by
  rw [feasibleProjector_mul_diagHamiltonian_mul, inner_diagHamiltonian, inner_diagHamiltonian]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- Exact Rayleigh-quotient identity of Eq. (7) (`main.tex:119`):
`E(|ψ_v⟩) = ⟨ψ_v | H | ψ_v⟩ / ⟨ψ_v | ψ_v⟩ = ⟨ψ | P H P | ψ⟩ / ⟨ψ | P | ψ⟩`. -/
theorem projected_rayleighQuotient_eq (S : Finset (V → Bool)) (a : (V → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    (diagHamiltonian a).rayleighQuotient (feasibleProjector S ψ) =
      (feasibleProjector S * diagHamiltonian a * feasibleProjector S).reApplyInnerSelf ψ /
        (feasibleProjector S).reApplyInnerSelf ψ := by
  rw [ContinuousLinearMap.rayleighQuotient, feasibleProjector_mul_diagHamiltonian_mul,
    reApplyInnerSelf_diagHamiltonian, reApplyInnerSelf_diagHamiltonian,
    feasibleProjector_eq_diagHamiltonian, reApplyInnerSelf_diagHamiltonian,
    EuclideanSpace.norm_sq_eq]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]

/-- Constrained variational lower bound (Eqs. 6–7, `main.tex:118-121`): for any state `ψ` with
nonzero feasible projection `P ψ ≠ 0`, the projected energy is at least `min_{x ∈ S} a x`. -/
theorem projected_min_le_rayleighQuotient {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {ψ : EuclideanSpace ℂ (V → Bool)}
    (hψ : feasibleProjector S ψ ≠ 0) :
    S.inf' hS a ≤ (diagHamiltonian a).rayleighQuotient (feasibleProjector S ψ) := by
  rw [rayleighQuotient_diagHamiltonian]
  have hnorm_pos : 0 < ‖feasibleProjector S ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [le_div_iff₀ hnorm_pos, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp only [feasibleProjector_apply_ofLp, hx, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le a hx) (sq_nonneg _)
  · simp [hx]

/-- Exact characterization of constrained ground states under postselection (Eqs. 6–7):
`P ψ ≠ 0` attains the constrained minimum `min_{x ∈ S} a x` iff every feasible basis state in the
support of `P ψ` minimizes `a` over `S`. Every optimal feasible basis state `|x⋆⟩` (`x⋆ ∈ S`) is
a normalized product state satisfying `⟨x⋆ | P | x⋆⟩ = 1` (`main.tex:124`). -/
theorem projected_rayleighQuotient_eq_min_iff {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {ψ : EuclideanSpace ℂ (V → Bool)}
    (hψ : feasibleProjector S ψ ≠ 0) :
    (diagHamiltonian a).rayleighQuotient (feasibleProjector S ψ) = S.inf' hS a ↔
      ∀ x ∈ S, ψ.ofLp x ≠ 0 → a x = S.inf' hS a := by
  set E0 := S.inf' hS a
  have hnorm_pos : 0 < ‖feasibleProjector S ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [rayleighQuotient_diagHamiltonian, div_eq_iff hnorm_pos.ne', EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  have hdiff :
      (∑ x : V → Bool, a x * ‖(feasibleProjector S ψ).ofLp x‖ ^ 2 =
        ∑ x : V → Bool, E0 * ‖(feasibleProjector S ψ).ofLp x‖ ^ 2) ↔
        ∑ x : V → Bool, (a x - E0) * ‖(feasibleProjector S ψ).ofLp x‖ ^ 2 = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun x _ ↦ by ring))
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h x hxS hx0
      have hterm := h x (Finset.mem_univ x)
      simp only [feasibleProjector_apply_ofLp, hxS, ↓reduceIte] at hterm
      rcases mul_eq_zero.mp hterm with ha | hzero
      · linarith
      · exact (hx0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).elim
    · intro h x _
      by_cases hxS : x ∈ S
      · by_cases hx0 : ψ.ofLp x = 0
        · simp [hxS, hx0]
        · simp [hxS, h x hxS hx0]
      · simp [hxS]
  · intro x _
    by_cases hxS : x ∈ S
    · simp only [feasibleProjector_apply_ofLp, hxS, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr (Finset.inf'_le a hxS)) (sq_nonneg _)
    · simp [hxS]

/-- Every feasible optimal basis state `|x⋆⟩` satisfies `‖|x⋆⟩‖ = 1`, `⟨x⋆ | P | x⋆⟩ = 1`, and
attains the constrained minimum energy `S.inf' hS a`. -/
theorem feasible_optimal_ket_is_groundState {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {xstar : V → Bool} (hxS : xstar ∈ S)
    (hopt : a xstar = S.inf' hS a) :
    ‖ket xstar‖ = 1 ∧ ⟪ket xstar, feasibleProjector S (ket xstar)⟫_ℂ = 1 ∧
      (diagHamiltonian a).rayleighQuotient (feasibleProjector S (ket xstar)) = S.inf' hS a := by
  refine ⟨norm_ket xstar, ?_, ?_⟩
  · rw [inner_feasibleProjector_self, feasibleProjector_ket,
      ite_eq_left_iff.mpr fun h ↦ (h hxS).elim, norm_ket]
    simp
  · rw [feasibleProjector_ket, ite_eq_left_iff.mpr fun h ↦ (h hxS).elim,
      rayleighQuotient_diagHamiltonian_ket, hopt]

/-- Sharp condition for unconstrained minimization of `P H P` (`main.tex:124`): when the
constrained minimum energy is nonpositive (`min_{x ∈ S} a x ≤ 0`), minimizing the Rayleigh
quotient of `P H P` over all nonzero states achieves the exact constrained minimum
`min_{x ∈ S} a x`. -/
theorem php_min_le_rayleighQuotient_of_min_nonpos {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) (hnonpos : S.inf' hS a ≤ 0)
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ψ ≠ 0) :
    S.inf' hS a ≤
      (feasibleProjector S * diagHamiltonian a * feasibleProjector S).rayleighQuotient ψ := by
  rw [feasibleProjector_mul_diagHamiltonian_mul, rayleighQuotient_diagHamiltonian]
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [le_div_iff₀ hnorm_pos, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le a hx) (sq_nonneg _)
  · simp only [hx, ↓reduceIte, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hnonpos (sq_nonneg _)

/-- When the constrained minimum energy is strictly negative (`min_{x ∈ S} a x < 0`), every
minimizer of `P H P` automatically lies in the feasible subspace (`P ψ = ψ`), and if normalized
satisfies `⟨ψ | P | ψ⟩ = 1` (`main.tex:124`). -/
theorem php_minimizer_in_range_of_min_neg {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) (hneg : S.inf' hS a < 0)
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ψ ≠ 0)
    (hmin : (feasibleProjector S * diagHamiltonian a * feasibleProjector S).rayleighQuotient ψ =
      S.inf' hS a) :
    feasibleProjector S ψ = ψ ∧
      (‖ψ‖ = 1 → ⟪ψ, feasibleProjector S ψ⟫_ℂ = 1) := by
  set E0 := S.inf' hS a
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [feasibleProjector_mul_diagHamiltonian_mul, rayleighQuotient_diagHamiltonian,
    div_eq_iff hnorm_pos.ne', EuclideanSpace.norm_sq_eq, Finset.mul_sum] at hmin
  have hzero_sum :
      ∑ x : V → Bool, ((if x ∈ S then a x else 0) - E0) * ‖ψ.ofLp x‖ ^ 2 = 0 := by
    have hsub :
        ∑ x : V → Bool, ((if x ∈ S then a x else 0) - E0) * ‖ψ.ofLp x‖ ^ 2 =
          (∑ x : V → Bool, (if x ∈ S then a x else 0) * ‖ψ.ofLp x‖ ^ 2) -
            ∑ x : V → Bool, E0 * ‖ψ.ofLp x‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsub, hmin, sub_self]
  have hterm_zero : ∀ x : V → Bool,
      ((if x ∈ S then a x else 0) - E0) * ‖ψ.ofLp x‖ ^ 2 = 0 := by
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
      by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        exact mul_nonneg (sub_nonneg.mpr (Finset.inf'_le a hy)) (sq_nonneg _)
      · simp only [hy, ↓reduceIte]
        exact mul_nonneg (by linarith) (sq_nonneg _)).mp hzero_sum x (Finset.mem_univ x)
  have hPψ : feasibleProjector S ψ = ψ := by
    ext x
    rw [feasibleProjector_apply_ofLp]
    by_cases hx : x ∈ S
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have ht := hterm_zero x
      simp only [hx, ↓reduceIte, zero_sub] at ht
      have hne : -E0 ≠ 0 := by linarith
      have hsq : ‖ψ.ofLp x‖ ^ 2 = 0 := (mul_eq_zero.mp ht).resolve_left hne
      exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  refine ⟨hPψ, fun h1 ↦ ?_⟩
  rw [inner_feasibleProjector_self, hPψ, h1]
  simp

/-- Counterexample witness (`## Formalization Notes`, `main.tex:124`): if `min_{x ∈ S} a x > 0`
and `S` is a proper subset of `{0,1}^n`, then an infeasible state has strictly lower `P H P` energy
(`0`) than every feasible state (`1`), with `⟨ψ | P | ψ⟩ = 0`. -/
theorem php_groundState_infeasible_witness_of_pos :
    let x0 : Fin 1 → Bool := fun _ ↦ false
    let x1 : Fin 1 → Bool := fun _ ↦ true
    let S : Finset (Fin 1 → Bool) := {x1}
    let a : (Fin 1 → Bool) → ℝ := fun _ ↦ 1
    let P := feasibleProjector S
    let H := diagHamiltonian a
    (P * H * P).rayleighQuotient (ket x0) = 0 ∧
      (P * H * P).rayleighQuotient (ket x1) = 1 ∧
      ⟪ket x0, P (ket x0)⟫_ℂ = 0 := by
  intro x0 x1 S a P H
  have hne : x0 ≠ x1 := fun h ↦ by
    have := congrFun h 0
    simp [x0, x1] at this
  have h0S : x0 ∉ S := by simp [S, hne]
  have h1S : x1 ∈ S := by simp [S]
  dsimp only [P, H]
  rw [feasibleProjector_mul_diagHamiltonian_mul, rayleighQuotient_diagHamiltonian_ket,
    rayleighQuotient_diagHamiltonian_ket, inner_feasibleProjector_self, feasibleProjector_ket]
  simp [h0S, h1S, a]

end Papers.arxiv_2203_15246
