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

public import Papers.arxiv_2206_08273.Defs

/-!
# Two-Qubit Pauli Conjugation and General $n$-Qubit Pauli Transition Matrices

Formalizes two-qubit tensor products, `CNOT`/`CZ` gates and their Pauli-basis conjugation,
two-qubit gate embeddings into $n$-qubit registers, Pauli basis completeness for Hermitian
matrices, real $n$-qubit Pauli transition matrices with orthogonality and Kronecker
factorization, and $(4^n - 1) \times (4^n - 1)$ traceless subblocks from *Concentration of Data
Encoding in Parameterized Quantum Circuits* (`arXiv:2206.08273v1`, Supplementary Material
Section B), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_08273.twoQubitTensor`, `Papers.arxiv_2206_08273.cnotGate`,
  `Papers.arxiv_2206_08273.czGate`: two-qubit Kronecker product and `CNOT`/`CZ` gates.
- `Papers.arxiv_2206_08273.cnotPauliPerm`, `Papers.arxiv_2206_08273.cnotPauliSign`,
  `Papers.arxiv_2206_08273.czPauliPerm`, `Papers.arxiv_2206_08273.czPauliSign`,
  `Papers.arxiv_2206_08273.cnotGate_conj_twoQubitTensor`,
  `Papers.arxiv_2206_08273.czGate_conj_twoQubitTensor`: signed Pauli conjugation tables.
- `Papers.arxiv_2206_08273.embedTwoQubit`: two-qubit gate embedding at distinct qubits `p ≠ q`.
- `Papers.arxiv_2206_08273.pauliCoords`, `Papers.arxiv_2206_08273.isHermitian_eq_pauliExpand`,
  `Papers.arxiv_2206_08273.pauliTransition1`, `Papers.arxiv_2206_08273.pauliTransition`,
  `Papers.arxiv_2206_08273.evolveState_pauliExpand`,
  `Papers.arxiv_2206_08273.pauliTransition_mul`,
  `Papers.arxiv_2206_08273.pauliTransition_mul_transpose`,
  `Papers.arxiv_2206_08273.transpose_mul_pauliTransition`,
  `Papers.arxiv_2206_08273.pauliTransition_piKronecker`: Pauli completeness and transition
  matrices.
- `Papers.arxiv_2206_08273.TracelessPauli`, `Papers.arxiv_2206_08273.tracelessSubmatrix`,
  `Papers.arxiv_2206_08273.tracelessSubmatrix_pauliTransition_mul_transpose`,
  `Papers.arxiv_2206_08273.transpose_mul_tracelessSubmatrix_pauliTransition`: $(4^n - 1)$-dim
  traceless Pauli subblock and orthogonality.

## Source correspondence

- Appendix B, Table 1 (`arXiv_v1.tex` lines 716–739):
  `twoQubitTensor`, `cnotGate`, `czGate`, `cnotPauliPerm`, `cnotPauliSign`, `czPauliPerm`,
  `czPauliSign`, `cnotGate_conj_twoQubitTensor`, `czGate_conj_twoQubitTensor`.
- Appendix B, Eqs. (S19)–(S41) (`arXiv_v1.tex` lines 741–868): `pauliCoords`,
  `isHermitian_eq_pauliExpand`, `pauliTransition1`, `pauliTransition`, `evolveState_pauliExpand`,
  `pauliTransition_mul`, `TracelessPauli`, `tracelessSubmatrix`,
  `tracelessSubmatrix_pauliTransition_mul_transpose`,
  `transpose_mul_tracelessSubmatrix_pauliTransition`, `pauliTransition_piKronecker`.
-/

public section

namespace Papers.arxiv_2206_08273

open Matrix

/-! ### Two-Qubit Tensor Products and Entangling Gates -/

/-- Two-qubit Kronecker tensor product $A \otimes B$ on `QubitIndex 2 = Fin 2 → Fin 2`. -/
def twoQubitTensor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitIndex 2) (QubitIndex 2) ℂ := Matrix.piKronecker ![A, B]
theorem twoQubitTensor_def (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitTensor A B = Matrix.piKronecker ![A, B] := by rfl
@[simp, grind =] theorem twoQubitTensor_apply (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (r c : QubitIndex 2) : twoQubitTensor A B r c = A (r 0) (c 0) * B (r 1) (c 1) := by
  simp [twoQubitTensor_def, Matrix.piKronecker_apply, Fin.prod_univ_two]
theorem twoQubitTensor_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitTensor A B * twoQubitTensor C D = twoQubitTensor (A * C) (B * D) := by
  rw [twoQubitTensor_def, twoQubitTensor_def, twoQubitTensor_def, Matrix.piKronecker_mul]
  congr 1; ext j; fin_cases j <;> rfl
@[simp, grind =] theorem twoQubitTensor_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitTensor A B)ᴴ = twoQubitTensor Aᴴ Bᴴ := by
  rw [twoQubitTensor_def, twoQubitTensor_def, Matrix.piKronecker_conjTranspose]
  congr 1; ext j; fin_cases j <;> rfl
@[simp, grind =] theorem twoQubitTensor_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitTensor A B).trace = A.trace * B.trace := by
  rw [twoQubitTensor_def, Matrix.trace_piKronecker, Fin.prod_univ_two]; rfl
theorem twoQubitTensor_pauliBasis (a b : Fin 4) :
    twoQubitTensor (pauliBasis a) (pauliBasis b) = pauliString ![a, b] := by
  rw [twoQubitTensor_def, pauliString_def]; congr 1; ext j; fin_cases j <;> rfl

private lemma fin2_add_cancel_self (x y : Fin 2) : x + (x + y) = y := by
  fin_cases x <;> fin_cases y <;> rfl
private lemma qubitIndex2_eta (u : QubitIndex 2) : ![u 0, u 1] = u := by
  funext j; fin_cases j <;> rfl
private lemma qubitIndex2_ext {A B : Matrix (QubitIndex 2) (QubitIndex 2) ℂ}
    (h : ∀ r0 r1 c0 c1 : Fin 2, A ![r0, r1] ![c0, c1] = B ![r0, r1] ![c0, c1]) : A = B := by
  ext r c; rw [← qubitIndex2_eta r, ← qubitIndex2_eta c]; exact h (r 0) (r 1) (c 0) (c 1)

/-- The two-qubit `CNOT` gate with qubit `0` as control and qubit `1` as target. -/
def cnotGate : Matrix (QubitIndex 2) (QubitIndex 2) ℂ :=
  Matrix.of fun r c ↦ if r 0 = c 0 ∧ r 1 = c 0 + c 1 then 1 else 0
theorem cnotGate_def :
    cnotGate = Matrix.of fun r c ↦ if r 0 = c 0 ∧ r 1 = c 0 + c 1 then 1 else 0 := by rfl
@[simp, grind =] theorem cnotGate_apply (r c : QubitIndex 2) :
    cnotGate r c = if r 0 = c 0 ∧ r 1 = c 0 + c 1 then 1 else 0 := by rfl
@[simp, grind =] theorem cnotGate_conjTranspose : cnotGateᴴ = cnotGate :=
  qubitIndex2_ext fun r0 r1 c0 c1 ↦ by
    fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;> simp
theorem isHermitian_cnotGate : cnotGate.IsHermitian := cnotGate_conjTranspose

private lemma cnotGate_mul_apply_left (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ)
    (r c : QubitIndex 2) : (cnotGate * M) r c = M ![r 0, r 0 + r 1] c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ![r 0, r 0 + r 1]]
  · simp [cnotGate_apply, fin2_add_cancel_self]
  · intro k hk; by_cases h : r 0 = k 0 ∧ r 1 = k 0 + k 1
    · exact False.elim (hk (funext fun j ↦ by
        fin_cases j; exacts [h.1.symm, by simp [← h.1, h.2, fin2_add_cancel_self]]))
    · simp [cnotGate_apply, h]

private lemma mul_cnotGate_apply_right (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ)
    (r c : QubitIndex 2) : (M * cnotGate) r c = M r ![c 0, c 0 + c 1] := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ![c 0, c 0 + c 1]]
  · simp [cnotGate_apply]
  · intro k hk; by_cases h : k 0 = c 0 ∧ k 1 = c 0 + c 1
    · exact False.elim (hk (funext fun j ↦ by fin_cases j <;> simp [h.1, h.2]))
    · simp [cnotGate_apply, h]

@[simp, grind =] theorem cnotGate_mul_self : cnotGate * cnotGate = 1 :=
  qubitIndex2_ext fun r0 r1 c0 c1 ↦ by
    rw [cnotGate_mul_apply_left, cnotGate_apply, Matrix.one_apply]
    fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;> simp
theorem cnotGate_mul_conjTranspose : cnotGate * cnotGateᴴ = 1 := by
  rw [cnotGate_conjTranspose, cnotGate_mul_self]
theorem conjTranspose_mul_cnotGate : cnotGateᴴ * cnotGate = 1 := by
  rw [cnotGate_conjTranspose, cnotGate_mul_self]

/-- The two-qubit controlled-Z (`CZ`) gate `diag(1, 1, 1, -1)` on `QubitIndex 2`. -/
def czGate : Matrix (QubitIndex 2) (QubitIndex 2) ℂ :=
  Matrix.of fun r c ↦ if r = c then (if r 0 = 1 ∧ r 1 = 1 then -1 else 1) else 0
theorem czGate_def : czGate =
    Matrix.of fun r c ↦ if r = c then (if r 0 = 1 ∧ r 1 = 1 then -1 else 1) else 0 := by rfl
@[simp, grind =] theorem czGate_apply (r c : QubitIndex 2) :
    czGate r c = if r = c then (if r 0 = 1 ∧ r 1 = 1 then -1 else 1) else 0 := by rfl
@[simp, grind =] theorem czGate_conjTranspose : czGateᴴ = czGate := by
  ext r c; simp only [Matrix.conjTranspose_apply, czGate_apply]
  by_cases hrc : r = c; · subst hrc; split_ifs <;> simp
  · simp [hrc, Ne.symm hrc]
theorem isHermitian_czGate : czGate.IsHermitian := czGate_conjTranspose

private lemma czGate_mul_apply_left (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ)
    (r c : QubitIndex 2) :
    (czGate * M) r c = (if r 0 = 1 ∧ r 1 = 1 then (-1 : ℂ) else 1) * M r c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single r]; · simp [czGate_apply]
  · exact fun k hk ↦ by simp [czGate_apply, hk.symm]
private lemma mul_czGate_apply_right (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ)
    (r c : QubitIndex 2) :
    (M * czGate) r c = M r c * (if c 0 = 1 ∧ c 1 = 1 then (-1 : ℂ) else 1) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single c]; · simp [czGate_apply]
  · exact fun k hk ↦ by simp [czGate_apply, hk]

@[simp, grind =] theorem czGate_mul_self : czGate * czGate = 1 := by
  ext r c; rw [czGate_mul_apply_left, czGate_apply, Matrix.one_apply]
  by_cases hrc : r = c; · subst hrc; split_ifs <;> norm_num
  · simp [hrc]
theorem czGate_mul_conjTranspose : czGate * czGateᴴ = 1 := by
  rw [czGate_conjTranspose, czGate_mul_self]
theorem conjTranspose_mul_czGate : czGateᴴ * czGate = 1 := by
  rw [czGate_conjTranspose, czGate_mul_self]

/-- Permutation on pairs of single-qubit Pauli indices `(I=0, Z=1, X=2, Y=3)` under `CNOT`. -/
def cnotPauliPerm (x : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  match x.1, x.2 with
  | 0, 0 => (0, 0) | 0, 1 => (1, 1) | 0, 2 => (0, 2) | 0, 3 => (1, 3)
  | 1, 0 => (1, 0) | 1, 1 => (0, 1) | 1, 2 => (1, 2) | 1, 3 => (0, 3)
  | 2, 0 => (2, 2) | 2, 1 => (3, 3) | 2, 2 => (2, 0) | 2, 3 => (3, 1)
  | 3, 0 => (3, 2) | 3, 1 => (2, 3) | 3, 2 => (3, 0) | 3, 3 => (2, 1)
theorem cnotPauliPerm_def (x : Fin 4 × Fin 4) :
    cnotPauliPerm x = match x.1, x.2 with
      | 0, 0 => (0, 0) | 0, 1 => (1, 1) | 0, 2 => (0, 2) | 0, 3 => (1, 3)
      | 1, 0 => (1, 0) | 1, 1 => (0, 1) | 1, 2 => (1, 2) | 1, 3 => (0, 3)
      | 2, 0 => (2, 2) | 2, 1 => (3, 3) | 2, 2 => (2, 0) | 2, 3 => (3, 1)
      | 3, 0 => (3, 2) | 3, 1 => (2, 3) | 3, 2 => (3, 0) | 3, 3 => (2, 1) := by rfl

/-- Phase sign (`±1`) on pairs of single-qubit Pauli indices under `CNOT` conjugation. -/
def cnotPauliSign (x : Fin 4 × Fin 4) : ℝ :=
  match x.1, x.2 with | 2, 1 => -1 | 3, 3 => -1 | _, _ => 1
theorem cnotPauliSign_def (x : Fin 4 × Fin 4) :
    cnotPauliSign x = match x.1, x.2 with | 2, 1 => -1 | 3, 3 => -1 | _, _ => 1 := by rfl
theorem cnotPauliPerm_involutive : Function.Involutive cnotPauliPerm := by
  rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
theorem cnotPauliPerm_bijective : Function.Bijective cnotPauliPerm :=
  cnotPauliPerm_involutive.bijective
@[simp, grind =] theorem cnotPauliPerm_zero_zero : cnotPauliPerm (0, 0) = (0, 0) := by rfl
@[simp, grind =] theorem cnotPauliSign_zero_zero : cnotPauliSign (0, 0) = 1 := by rfl
theorem cnotPauliSign_sq (x : Fin 4 × Fin 4) : cnotPauliSign x ^ 2 = 1 := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num [cnotPauliSign]

/-- Permutation on pairs of single-qubit Pauli indices `(I=0, Z=1, X=2, Y=3)` under `CZ`. -/
def czPauliPerm (x : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  match x.1, x.2 with
  | 0, 0 => (0, 0) | 0, 1 => (0, 1) | 0, 2 => (1, 2) | 0, 3 => (1, 3)
  | 1, 0 => (1, 0) | 1, 1 => (1, 1) | 1, 2 => (0, 2) | 1, 3 => (0, 3)
  | 2, 0 => (2, 1) | 2, 1 => (2, 0) | 2, 2 => (3, 3) | 2, 3 => (3, 2)
  | 3, 0 => (3, 1) | 3, 1 => (3, 0) | 3, 2 => (2, 3) | 3, 3 => (2, 2)
theorem czPauliPerm_def (x : Fin 4 × Fin 4) :
    czPauliPerm x = match x.1, x.2 with
      | 0, 0 => (0, 0) | 0, 1 => (0, 1) | 0, 2 => (1, 2) | 0, 3 => (1, 3)
      | 1, 0 => (1, 0) | 1, 1 => (1, 1) | 1, 2 => (0, 2) | 1, 3 => (0, 3)
      | 2, 0 => (2, 1) | 2, 1 => (2, 0) | 2, 2 => (3, 3) | 2, 3 => (3, 2)
      | 3, 0 => (3, 1) | 3, 1 => (3, 0) | 3, 2 => (2, 3) | 3, 3 => (2, 2) := by rfl

/-- Phase sign (`±1`) on pairs of single-qubit Pauli indices under `CZ` conjugation. -/
def czPauliSign (x : Fin 4 × Fin 4) : ℝ :=
  match x.1, x.2 with | 2, 3 => -1 | 3, 2 => -1 | _, _ => 1
theorem czPauliSign_def (x : Fin 4 × Fin 4) :
    czPauliSign x = match x.1, x.2 with | 2, 3 => -1 | 3, 2 => -1 | _, _ => 1 := by rfl
theorem czPauliPerm_involutive : Function.Involutive czPauliPerm := by
  rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
theorem czPauliPerm_bijective : Function.Bijective czPauliPerm := czPauliPerm_involutive.bijective
@[simp, grind =] theorem czPauliPerm_zero_zero : czPauliPerm (0, 0) = (0, 0) := by rfl
@[simp, grind =] theorem czPauliSign_zero_zero : czPauliSign (0, 0) = 1 := by rfl
theorem czPauliSign_sq (x : Fin 4 × Fin 4) : czPauliSign x ^ 2 = 1 := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num [czPauliSign]

/-- Conjugation of $P_a \otimes P_b$ by `CNOT` equals `cnotPauliSign (a, b)` times the Pauli
tensor product at `cnotPauliPerm (a, b)`. -/
theorem cnotGate_conj_twoQubitTensor (a b : Fin 4) :
    cnotGate * twoQubitTensor (pauliBasis a) (pauliBasis b) * cnotGateᴴ =
      (cnotPauliSign (a, b) : ℂ) • twoQubitTensor (pauliBasis (cnotPauliPerm (a, b)).1)
        (pauliBasis (cnotPauliPerm (a, b)).2) :=
  qubitIndex2_ext fun r0 r1 c0 c1 ↦ by
    rw [cnotGate_conjTranspose, mul_cnotGate_apply_right, cnotGate_mul_apply_left]
    fin_cases a <;> fin_cases b <;> fin_cases r0 <;> fin_cases r1 <;>
      fin_cases c0 <;> fin_cases c1 <;> simp [cnotPauliPerm, cnotPauliSign, pauliBasis_def]

/-- Conjugation of $P_a \otimes P_b$ by `CZ` equals `czPauliSign (a, b)` times the Pauli
tensor product at `czPauliPerm (a, b)`. -/
theorem czGate_conj_twoQubitTensor (a b : Fin 4) :
    czGate * twoQubitTensor (pauliBasis a) (pauliBasis b) * czGateᴴ =
      (czPauliSign (a, b) : ℂ) • twoQubitTensor (pauliBasis (czPauliPerm (a, b)).1)
        (pauliBasis (czPauliPerm (a, b)).2) :=
  qubitIndex2_ext fun r0 r1 c0 c1 ↦ by
    rw [czGate_conjTranspose, mul_czGate_apply_right, czGate_mul_apply_left]
    fin_cases a <;> fin_cases b <;> fin_cases r0 <;> fin_cases r1 <;>
      fin_cases c0 <;> fin_cases c1 <;> simp [czPauliPerm, czPauliSign, pauliBasis_def]

/-! ### Embedding Two-Qubit Gates into $n$-Qubit Registers -/

/-- Embedding of a two-qubit gate `G` acting on distinct qubits `p ≠ q` in $n$ qubits. -/
def embedTwoQubit {n : ℕ} (p q : Fin n) (_hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) : Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  Matrix.of fun r c ↦ if ∀ j, j ≠ p → j ≠ q → r j = c j then G ![r p, r q] ![c p, c q] else 0
theorem embedTwoQubit_def {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) : embedTwoQubit p q hpq G = Matrix.of fun r c ↦
      if ∀ j, j ≠ p → j ≠ q → r j = c j then G ![r p, r q] ![c p, c q] else 0 := by rfl
@[simp, grind =] theorem embedTwoQubit_apply {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) (r c : QubitIndex n) :
    embedTwoQubit p q hpq G r c =
      if ∀ j, j ≠ p → j ≠ q → r j = c j then G ![r p, r q] ![c p, c q] else 0 := by rfl

@[simp, grind =] theorem embedTwoQubit_one {n : ℕ} (p q : Fin n) (hpq : p ≠ q) :
    embedTwoQubit p q hpq 1 = 1 := by
  ext r c; rw [embedTwoQubit_apply, Matrix.one_apply]
  by_cases hrc : r = c; · subst hrc; simp
  · by_cases hr : ∀ j, j ≠ p → j ≠ q → r j = c j
    · have hne : ![r p, r q] ≠ ![c p, c q] := fun h ↦ hrc (funext fun j ↦ by
        by_cases hjp : j = p; · subst hjp; exact congrArg (· 0) h
        · by_cases hjq : j = q; · subst hjq; exact congrArg (· 1) h
          · exact hr j hjp hjq)
      simp [hrc, hne]
    · simp [hrc, hr]

private lemma forall_ne_pair_comm {n : ℕ} (p q : Fin n) (r c : QubitIndex n) :
    (∀ j, j ≠ p → j ≠ q → c j = r j) ↔ (∀ j, j ≠ p → j ≠ q → r j = c j) :=
  ⟨fun h j hp hq ↦ (h j hp hq).symm, fun h j hp hq ↦ (h j hp hq).symm⟩
@[simp, grind =] theorem embedTwoQubit_conjTranspose {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    (embedTwoQubit p q hpq G)ᴴ = embedTwoQubit p q hpq Gᴴ := by
  ext r c; simp only [Matrix.conjTranspose_apply, embedTwoQubit_apply, forall_ne_pair_comm]
  split_ifs <;> simp

private def patchQubits {n : ℕ} (p q : Fin n) (r : QubitIndex n) (u : QubitIndex 2) :
    QubitIndex n := fun j ↦ if j = p then u 0 else if j = q then u 1 else r j
private lemma patchQubits_left {n : ℕ} (p q : Fin n) (r : QubitIndex n) (u : QubitIndex 2) :
    patchQubits p q r u p = u 0 := by simp [patchQubits]
private lemma patchQubits_right {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (r : QubitIndex n)
    (u : QubitIndex 2) : patchQubits p q r u q = u 1 := by simp [patchQubits, hpq.symm]
private lemma patchQubits_ne {n : ℕ} (p q : Fin n) (r : QubitIndex n) (u : QubitIndex 2)
    {j : Fin n} (hjp : j ≠ p) (hjq : j ≠ q) : patchQubits p q r u j = r j := by
  simp [patchQubits, hjp, hjq]

private lemma sum_embedTwoQubit_left {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) (r : QubitIndex n) (f : QubitIndex n → ℂ) :
    ∑ k : QubitIndex n, embedTwoQubit p q hpq G r k * f k =
      ∑ u : QubitIndex 2, G ![r p, r q] u * f (patchQubits p q r u) := by
  classical
  simp_rw [embedTwoQubit_apply, ite_mul, zero_mul, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun u _ ↦ patchQubits p q r u) ?_ ?_ ?_ fun u _ ↦ ?_).symm
  · exact fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j hjp hjq ↦ (patchQubits_ne p q r u hjp hjq).symm⟩
  · intro u₁ _ u₂ _ heq; funext i; fin_cases i
    · simpa [patchQubits_left] using congrFun heq p
    · simpa [patchQubits_right p q hpq] using congrFun heq q
  · intro k hk; refine ⟨![k p, k q], Finset.mem_univ _, funext fun j ↦ ?_⟩
    by_cases hjp : j = p; · subst hjp; simp [patchQubits]
    · by_cases hjq : j = q; · subst hjq; simp [patchQubits, hpq.symm]
      · simp [patchQubits, hjp, hjq, ((Finset.mem_filter.mp hk).2 j hjp hjq).symm]
  · rw [patchQubits_left, patchQubits_right p q hpq, qubitIndex2_eta]

private lemma sum_embedTwoQubit_conjTranspose_right {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) (c : QubitIndex n) (f : QubitIndex n → ℂ) :
    ∑ k : QubitIndex n, f k * (embedTwoQubit p q hpq G)ᴴ k c =
      ∑ v : QubitIndex 2, f (patchQubits p q c v) * Gᴴ v ![c p, c q] := by
  have h : ∀ k : QubitIndex n,
      f k * (embedTwoQubit p q hpq G)ᴴ k c = embedTwoQubit p q hpq (Gᴴ)ᵀ c k * f k := fun k ↦ by
    simp only [embedTwoQubit_conjTranspose, embedTwoQubit_apply, forall_ne_pair_comm]
    rw [mul_comm]; split_ifs <;> simp
  simp_rw [h, sum_embedTwoQubit_left, mul_comm (f _), Matrix.transpose_apply]

/-- Multiplicativity of two-qubit gate embedding on the same pair of distinct qubits `p ≠ q`. -/
theorem embedTwoQubit_mul {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G H : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    embedTwoQubit p q hpq G * embedTwoQubit p q hpq H = embedTwoQubit p q hpq (G * H) := by
  ext r c; rw [Matrix.mul_apply, sum_embedTwoQubit_left, embedTwoQubit_apply]
  by_cases hrc : ∀ j, j ≠ p → j ≠ q → r j = c j
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hrc)), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [embedTwoQubit_apply, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn fun j hjp hjq ↦
        (patchQubits_ne p q r u hjp hjq).trans (hrc j hjp hjq))),
      patchQubits_left, patchQubits_right p q hpq, qubitIndex2_eta]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hrc hy))]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [embedTwoQubit_apply, ite_eq_right_iff.mpr (fun hy ↦ False.elim (hrc fun j hjp hjq ↦
      (patchQubits_ne p q r u hjp hjq) ▸ hy j hjp hjq)), mul_zero]

/-- Two-qubit gate embedding preserves `G * Gᴴ = 1`. -/
theorem embedTwoQubit_mul_conjTranspose {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    {G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ} (hG : G * Gᴴ = 1) :
    embedTwoQubit p q hpq G * (embedTwoQubit p q hpq G)ᴴ = 1 := by
  rw [embedTwoQubit_conjTranspose, embedTwoQubit_mul, hG, embedTwoQubit_one]
/-- Two-qubit gate embedding preserves `Gᴴ * G = 1`. -/
theorem conjTranspose_mul_embedTwoQubit {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    {G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ} (hG : Gᴴ * G = 1) :
    (embedTwoQubit p q hpq G)ᴴ * embedTwoQubit p q hpq G = 1 := by
  rw [embedTwoQubit_conjTranspose, embedTwoQubit_mul, hG, embedTwoQubit_one]

private lemma piKronecker_patchQubits {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (r c : QubitIndex n) (u v : QubitIndex 2) :
    Matrix.piKronecker M (patchQubits p q r u) (patchQubits p q c v) =
      twoQubitTensor (M p) (M q) u v * ∏ j ∈ (Finset.univ \ {p}) \ {q}, M j (r j) (c j) := by
  rw [Matrix.piKronecker_apply, Finset.prod_eq_mul_prod_sdiff_singleton p _ (by simp),
    Finset.prod_eq_mul_prod_sdiff_singleton q _ (by simp [hpq.symm]), patchQubits_left,
    patchQubits_left, patchQubits_right p q hpq, patchQubits_right p q hpq,
    twoQubitTensor_apply, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by simp_all [patchQubits_ne]

private lemma evolveState_embedTwoQubit_piKronecker {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (G : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : G * twoQubitTensor (M p) (M q) * Gᴴ = s • twoQubitTensor A B) :
    evolveState (embedTwoQubit p q hpq G) (Matrix.piKronecker M) =
      s • Matrix.piKronecker (Function.update (Function.update M p A) q B) := by
  ext r c; rw [evolveState_apply, Matrix.mul_apply, sum_embedTwoQubit_conjTranspose_right]
  have hstep : ∑ v : QubitIndex 2, (embedTwoQubit p q hpq G * Matrix.piKronecker M) r
        (patchQubits p q c v) * Gᴴ v ![c p, c q] =
      (G * twoQubitTensor (M p) (M q) * Gᴴ) ![r p, r q] ![c p, c q] *
        ∏ j ∈ (Finset.univ \ {p}) \ {q}, M j (r j) (c j) := by
    simp only [Matrix.mul_apply, sum_embedTwoQubit_left, piKronecker_patchQubits p q hpq,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hstep, hG]
  simp only [Matrix.smul_apply, smul_eq_mul, twoQubitTensor_apply, Matrix.piKronecker_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
  congr 1; conv_rhs =>
    rw [Finset.prod_eq_mul_prod_sdiff_singleton p _ (by simp),
      Finset.prod_eq_mul_prod_sdiff_singleton q _ (by simp [hpq.symm])]
  simp only [Function.update_of_ne hpq, Function.update_self]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by simp_all [Function.update_of_ne]

private lemma pauliString_update_two {n : ℕ} (α : Fin n → Fin 4) (p q : Fin n) (a b : Fin 4) :
    pauliString (Function.update (Function.update α p a) q b) =
      Matrix.piKronecker (Function.update (Function.update
        (fun j ↦ pauliBasis (α j)) p (pauliBasis a)) q (pauliBasis b)) := by
  rw [pauliString_def]; congr 1; funext j
  by_cases hjq : j = q; · subst hjq; simp
  · by_cases hjp : j = p; · subst hjp; simp [hjq]
    · simp [hjq, hjp]

/-- Evolution of an $n$-qubit Pauli string under an embedded `CNOT` gate at qubits `p ≠ q`. -/
theorem evolveState_embedTwoQubit_cnotGate_pauliString {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (α : Fin n → Fin 4) : evolveState (embedTwoQubit p q hpq cnotGate) (pauliString α) =
      (cnotPauliSign (α p, α q) : ℂ) • pauliString (Function.update
        (Function.update α p (cnotPauliPerm (α p, α q)).1) q (cnotPauliPerm (α p, α q)).2) := by
  rw [pauliString_update_two, pauliString_def]
  exact evolveState_embedTwoQubit_piKronecker p q hpq cnotGate (fun j ↦ pauliBasis (α j))
    (cnotPauliSign (α p, α q) : ℂ) (pauliBasis (cnotPauliPerm (α p, α q)).1)
    (pauliBasis (cnotPauliPerm (α p, α q)).2) (cnotGate_conj_twoQubitTensor (α p) (α q))
/-- Evolution of an $n$-qubit Pauli string under an embedded `CZ` gate at qubits `p ≠ q`. -/
theorem evolveState_embedTwoQubit_czGate_pauliString {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (α : Fin n → Fin 4) : evolveState (embedTwoQubit p q hpq czGate) (pauliString α) =
      (czPauliSign (α p, α q) : ℂ) • pauliString (Function.update
        (Function.update α p (czPauliPerm (α p, α q)).1) q (czPauliPerm (α p, α q)).2) := by
  rw [pauliString_update_two, pauliString_def]
  exact evolveState_embedTwoQubit_piKronecker p q hpq czGate (fun j ↦ pauliBasis (α j))
    (czPauliSign (α p, α q) : ℂ) (pauliBasis (czPauliPerm (α p, α q)).1)
    (pauliBasis (czPauliPerm (α p, α q)).2) (czGate_conj_twoQubitTensor (α p) (α q))

/-! ### Pauli Basis Completeness and $n$-Qubit Pauli Transition Matrices -/

private lemma re_two_pow_complex (n : ℕ) : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
  rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by norm_cast, Complex.ofReal_re]
private lemma trace_mul_eq_ofReal_re_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (((A * B).trace.re : ℝ) : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm; change star (A * B).trace = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

/-- Real Pauli-basis coordinates $\frac{1}{2^n} \mathrm{Re}\,\mathrm{Tr}(H P_\alpha)$ of `H`. -/
noncomputable def pauliCoords {n : ℕ} (H : Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (α : Fin n → Fin 4) : ℝ := ((2 : ℝ) ^ n)⁻¹ * ((H * pauliString α).trace).re
theorem pauliCoords_def {n : ℕ} (H : Matrix (QubitIndex n) (QubitIndex n) ℂ) (α : Fin n → Fin 4) :
    pauliCoords H α = ((2 : ℝ) ^ n)⁻¹ * ((H * pauliString α).trace).re := by rfl
theorem pauliCoords_apply {n : ℕ} (H : Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (α : Fin n → Fin 4) : pauliCoords H α = ((2 : ℝ) ^ n)⁻¹ * ((H * pauliString α).trace).re :=
  by rfl
@[simp, grind =] theorem pauliCoords_pauliExpand {n : ℕ} (π : (Fin n → Fin 4) → ℝ)
    (α : Fin n → Fin 4) : pauliCoords (pauliExpand π) α = π α := by
  rw [pauliCoords_apply, trace_pauliExpand_mul_pauliString]; simp [re_two_pow_complex]
@[simp, grind =] theorem pauliCoords_pauliString {n : ℕ} (α β : Fin n → Fin 4) :
    pauliCoords (pauliString α) β = if α = β then 1 else 0 := by
  rw [pauliCoords_apply, trace_pauliString_mul]
  by_cases h : α = β <;> simp [h, re_two_pow_complex]

private noncomputable def pauliSpanMap (n : ℕ) :
    ((Fin n → Fin 4) → ℂ) →ₗ[ℂ] Matrix (QubitIndex n) (QubitIndex n) ℂ where
  toFun c := ∑ α : Fin n → Fin 4, c α • pauliString α
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]
private lemma pauliSpanMap_injective (n : ℕ) : Function.Injective (pauliSpanMap n) := by
  rw [injective_iff_map_eq_zero]; intro c hc; ext β
  have htr : ((pauliSpanMap n c) * pauliString β).trace = 0 := by rw [hc, zero_mul, trace_zero]
  simp only [pauliSpanMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Matrix.smul_mul,
    trace_sum, trace_smul, trace_pauliString_mul, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero n (by norm_num))
private lemma pauliSpanMap_surjective (n : ℕ) : Function.Surjective (pauliSpanMap n) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (pauliSpanMap_injective n)
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix, Module.finrank_self, mul_one,
    card_qubitIndex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]; norm_num

/-- Every Hermitian $n$-qubit matrix equals the Pauli expansion of its real Pauli coordinates. -/
theorem isHermitian_eq_pauliExpand {n : ℕ} {H : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hH : H.IsHermitian) : H = pauliExpand (pauliCoords H) := by
  obtain ⟨c, rfl⟩ := pauliSpanMap_surjective n H; rw [pauliExpand_def]
  change pauliSpanMap n c = pauliSpanMap n (fun α ↦ (pauliCoords (pauliSpanMap n c) α : ℂ))
  congr 1; ext α; have h2c : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [pauliCoords_apply]; apply mul_right_cancel₀ h2c
  conv_lhs =>
    rw [show c α * (2 : ℂ) ^ n = ((pauliSpanMap n c) * pauliString α).trace by
        simp [pauliSpanMap, Finset.sum_mul, trace_sum, trace_smul],
      trace_mul_eq_ofReal_re_of_isHermitian hH (isHermitian_pauliString α)]
  push_cast; rw [mul_right_comm, inv_mul_cancel₀ h2c, one_mul]
/-- Injectivity of `pauliExpand` on real coefficient vectors. -/
theorem pauliExpand_injective {n : ℕ} : Function.Injective (pauliExpand (n := n)) := by
  intro π₁ π₂ h; ext α; rw [← pauliCoords_pauliExpand π₁ α, h, pauliCoords_pauliExpand]

/-- Single-qubit $4 \times 4$ real Pauli transition matrix of a $2 \times 2$ matrix `M`. -/
noncomputable def pauliTransition1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦ (2 : ℝ)⁻¹ * ((M * pauliBasis a * Mᴴ * pauliBasis b).trace).re
theorem pauliTransition1_def (M : Matrix (Fin 2) (Fin 2) ℂ) : pauliTransition1 M =
    Matrix.of fun a b ↦ (2 : ℝ)⁻¹ * ((M * pauliBasis a * Mᴴ * pauliBasis b).trace).re := by rfl
theorem pauliTransition1_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 4) :
    pauliTransition1 M a b = (2 : ℝ)⁻¹ * ((M * pauliBasis a * Mᴴ * pauliBasis b).trace).re :=
  by rfl

/-- General $n$-qubit $4^n \times 4^n$ real Pauli transition matrix of an operator `U`. -/
noncomputable def pauliTransition {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℝ :=
  Matrix.of fun α β ↦ ((2 : ℝ) ^ n)⁻¹ * ((U * pauliString α * Uᴴ * pauliString β).trace).re
theorem pauliTransition_def {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    pauliTransition U = Matrix.of fun α β ↦
      ((2 : ℝ) ^ n)⁻¹ * ((U * pauliString α * Uᴴ * pauliString β).trace).re := by rfl
theorem pauliTransition_apply {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (α β : Fin n → Fin 4) : pauliTransition U α β =
      ((2 : ℝ) ^ n)⁻¹ * ((U * pauliString α * Uᴴ * pauliString β).trace).re := by rfl

/-- Conjugating $P_\alpha$ by `U` expands in the Pauli basis via row $\alpha$ of
`pauliTransition U`. -/
theorem evolveState_pauliString_eq_pauliExpand {n : ℕ}
    (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) (α : Fin n → Fin 4) :
    evolveState U (pauliString α) = pauliExpand (fun β ↦ pauliTransition U α β) := by
  have hcoord : pauliCoords (evolveState U (pauliString α)) = fun β ↦ pauliTransition U α β := by
    ext β; rw [pauliCoords_apply, pauliTransition_apply, evolveState_def]
  rw [← hcoord]; exact isHermitian_eq_pauliExpand (by
    rw [IsHermitian, evolveState_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      pauliString_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc])

/-- Evolution of a Pauli-expanded matrix under `evolveState U` multiplies the Pauli coefficient
row vector on the right by `pauliTransition U`. -/
theorem evolveState_pauliExpand {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (π : (Fin n → Fin 4) → ℝ) : evolveState U (pauliExpand π) =
      pauliExpand (fun β ↦ ∑ α : Fin n → Fin 4, π α * pauliTransition U α β) := by
  rw [evolveState_def, pauliExpand_def, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← evolveState_def,
    evolveState_pauliString_eq_pauliExpand, pauliExpand_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.sum_smul]; congr 1; push_cast; rfl

@[simp, grind =] theorem pauliTransition_one (n : ℕ) :
    pauliTransition (1 : Matrix (QubitIndex n) (QubitIndex n) ℂ) = 1 := by
  ext α β; rw [pauliTransition_apply, one_mul, conjTranspose_one, mul_one,
    trace_pauliString_mul, Matrix.one_apply]
  by_cases h : α = β <;> simp [h, re_two_pow_complex]

/-- Composition reverses Pauli transition matrix multiplication:
`pauliTransition (U * V) = pauliTransition V * pauliTransition U`. -/
theorem pauliTransition_mul {n : ℕ} (U V : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    pauliTransition (U * V) = pauliTransition V * pauliTransition U := by
  ext α β
  have hev : evolveState (U * V) (pauliString α) =
      evolveState U (evolveState V (pauliString α)) := by
    simp [evolveState_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [evolveState_pauliString_eq_pauliExpand, evolveState_pauliString_eq_pauliExpand,
    evolveState_pauliExpand] at hev
  exact congrFun (pauliExpand_injective hev) β
@[simp, grind =] theorem pauliTransition_conjTranspose {n : ℕ}
    (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    pauliTransition Uᴴ = (pauliTransition U)ᵀ := by
  ext α β; rw [pauliTransition_apply, Matrix.transpose_apply, pauliTransition_apply,
    conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Uᴴ,
    Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc (pauliString α), Matrix.mul_assoc (pauliString α),
    Matrix.trace_mul_comm (pauliString α)]
theorem mul_conjTranspose_eq_one_iff {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    U * Uᴴ = 1 ↔ Uᴴ * U = 1 := Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (QubitIndex n))
theorem pauliTransition_mul_transpose {n : ℕ} {U : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hU : Uᴴ * U = 1) : pauliTransition U * (pauliTransition U)ᵀ = 1 := by
  rw [← pauliTransition_conjTranspose, ← pauliTransition_mul, hU, pauliTransition_one]
theorem transpose_mul_pauliTransition {n : ℕ} {U : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hU : U * Uᴴ = 1) : (pauliTransition U)ᵀ * pauliTransition U = 1 := by
  rw [← pauliTransition_conjTranspose, ← pauliTransition_mul, hU, pauliTransition_one]
theorem pauliTransition_zero_left {n : ℕ} {U : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hU : U * Uᴴ = 1) (β : Fin n → Fin 4) :
    pauliTransition U (pauliZero n) β = if β = pauliZero n then 1 else 0 := by
  rw [pauliTransition_apply, pauliString_zero, mul_one, hU, one_mul, trace_pauliString]
  by_cases hβ : β = pauliZero n <;> simp [hβ, re_two_pow_complex]
theorem pauliTransition_zero_right {n : ℕ} {U : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hU : Uᴴ * U = 1) (α : Fin n → Fin 4) :
    pauliTransition U α (pauliZero n) = if α = pauliZero n then 1 else 0 := by
  rw [pauliTransition_apply, pauliString_zero, mul_one,
    Matrix.trace_conj_of_conjTranspose_mul_self hU, trace_pauliString]
  by_cases hα : α = pauliZero n <;> simp [hα, re_two_pow_complex]

private lemma pauliTransition_of_evolve_smul {n : ℕ}
    {U : Matrix (QubitIndex n) (QubitIndex n) ℂ} {α α' β : Fin n → Fin 4} {s : ℝ}
    (h : evolveState U (pauliString α) = (s : ℂ) • pauliString α') :
    pauliTransition U α β = if α' = β then s else 0 := by
  rw [pauliTransition_apply, ← evolveState_def, h, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_pauliString_mul]
  split_ifs
  · have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [Complex.re_ofReal_mul, re_two_pow_complex, mul_left_comm, inv_mul_cancel₀ h2, mul_one]
  · simp
theorem pauliTransition_embedTwoQubit_cnotGate {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (α β : Fin n → Fin 4) : pauliTransition (embedTwoQubit p q hpq cnotGate) α β =
      if Function.update (Function.update α p (cnotPauliPerm (α p, α q)).1) q
          (cnotPauliPerm (α p, α q)).2 = β then cnotPauliSign (α p, α q) else 0 :=
  pauliTransition_of_evolve_smul (evolveState_embedTwoQubit_cnotGate_pauliString p q hpq α)
theorem pauliTransition_embedTwoQubit_czGate {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (α β : Fin n → Fin 4) : pauliTransition (embedTwoQubit p q hpq czGate) α β =
      if Function.update (Function.update α p (czPauliPerm (α p, α q)).1) q
          (czPauliPerm (α p, α q)).2 = β then czPauliSign (α p, α q) else 0 :=
  pauliTransition_of_evolve_smul (evolveState_embedTwoQubit_czGate_pauliString p q hpq α)

/-! ### Traceless Pauli Subblock and Kronecker Factorization -/

/-- The type of nonzero (traceless) $n$-qubit Pauli multi-indices `α ≠ pauliZero n`. -/
abbrev TracelessPauli (n : ℕ) : Type := {α : Fin n → Fin 4 // α ≠ pauliZero n}
/-- There are $4^n - 1$ traceless $n$-qubit Pauli strings. -/
theorem card_tracelessPauli (n : ℕ) : Fintype.card (TracelessPauli n) = 4 ^ n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [Fintype.card_eq_one_iff.mpr ⟨⟨pauliZero n, rfl⟩, fun ⟨_, hα⟩ ↦ Subtype.ext hα⟩]

/-- Restriction of a Pauli-indexed matrix to its $(4^n - 1)$-dim traceless subblock. -/
def tracelessSubmatrix {n : ℕ} {R : Type*} (T : Matrix (Fin n → Fin 4) (Fin n → Fin 4) R) :
    Matrix (TracelessPauli n) (TracelessPauli n) R := T.submatrix Subtype.val Subtype.val
theorem tracelessSubmatrix_def {n : ℕ} {R : Type*}
    (T : Matrix (Fin n → Fin 4) (Fin n → Fin 4) R) :
    tracelessSubmatrix T = T.submatrix Subtype.val Subtype.val := by rfl
@[simp, grind =] theorem tracelessSubmatrix_apply {n : ℕ} {R : Type*}
    (T : Matrix (Fin n → Fin 4) (Fin n → Fin 4) R) (α β : TracelessPauli n) :
    tracelessSubmatrix T α β = T α.1 β.1 := by rfl
@[simp, grind =] theorem tracelessSubmatrix_one (n : ℕ) {R : Type*} [Zero R] [One R] :
    tracelessSubmatrix (1 : Matrix (Fin n → Fin 4) (Fin n → Fin 4) R) = 1 := by
  ext α β; simp [Matrix.one_apply, Subtype.ext_iff]
@[simp, grind =] theorem tracelessSubmatrix_transpose {n : ℕ} {R : Type*}
    (T : Matrix (Fin n → Fin 4) (Fin n → Fin 4) R) :
    tracelessSubmatrix Tᵀ = (tracelessSubmatrix T)ᵀ := by rfl

/-- When `A` has zero `pauliZero n` column away from `(0, 0)` and `B` has zero `pauliZero n` row
away from `(0, 0)`, `tracelessSubmatrix` commutes with matrix multiplication. -/
theorem tracelessSubmatrix_mul_of_zero_row_col {n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin n → Fin 4) (Fin n → Fin 4) R)
    (hA : ∀ α : Fin n → Fin 4, α ≠ pauliZero n → A α (pauliZero n) = 0)
    (hB : ∀ β : Fin n → Fin 4, β ≠ pauliZero n → B (pauliZero n) β = 0) :
    tracelessSubmatrix (A * B) = tracelessSubmatrix A * tracelessSubmatrix B := by
  ext α β; simp only [tracelessSubmatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (pauliZero n)), hA α.1 α.2, hB β.1 β.2,
    zero_mul, add_zero]
  exact Finset.sum_subtype (Finset.univ.erase (pauliZero n)) (fun γ ↦ by simp) _

/-- Right-orthogonality of the traceless subblock of `pauliTransition U` for `Uᴴ * U = 1`. -/
theorem tracelessSubmatrix_pauliTransition_mul_transpose {n : ℕ}
    {U : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hU : Uᴴ * U = 1) :
    tracelessSubmatrix (pauliTransition U) * (tracelessSubmatrix (pauliTransition U))ᵀ = 1 := by
  rw [← tracelessSubmatrix_transpose, ← tracelessSubmatrix_mul_of_zero_row_col]
  · rw [pauliTransition_mul_transpose hU, tracelessSubmatrix_one]
  · exact fun α hα ↦ by simp [pauliTransition_zero_right hU, hα]
  · exact fun β hβ ↦ by simp [pauliTransition_zero_right hU, hβ]
/-- Left-orthogonality of the traceless subblock of `pauliTransition U` for `U * Uᴴ = 1`. -/
theorem transpose_mul_tracelessSubmatrix_pauliTransition {n : ℕ}
    {U : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hU : U * Uᴴ = 1) :
    (tracelessSubmatrix (pauliTransition U))ᵀ * tracelessSubmatrix (pauliTransition U) = 1 := by
  rw [← tracelessSubmatrix_transpose, ← tracelessSubmatrix_mul_of_zero_row_col]
  · rw [transpose_mul_pauliTransition hU, tracelessSubmatrix_one]
  · exact fun α hα ↦ by simp [pauliTransition_zero_left hU, hα]
  · exact fun β hβ ↦ by simp [pauliTransition_zero_left hU, hβ]

/-- The Pauli transition matrix of an $n$-fold Kronecker product equals the $n$-fold Kronecker
product of the single-qubit Pauli transition matrices. -/
theorem pauliTransition_piKronecker {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliTransition (Matrix.piKronecker U) =
      Matrix.piKronecker (fun j ↦ pauliTransition1 (U j)) := by
  ext α β; rw [pauliTransition_apply, pauliString_def, pauliString_def,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul, Matrix.trace_piKronecker, Matrix.piKronecker_apply]
  have hprod : ∏ j : Fin n, (U j * pauliBasis (α j) * (U j)ᴴ * pauliBasis (β j)).trace =
      ((∏ j : Fin n,
        ((U j * pauliBasis (α j) * (U j)ᴴ * pauliBasis (β j)).trace).re : ℝ) : ℂ) := by
    conv_lhs => arg 2; ext j; rw [trace_mul_eq_ofReal_re_of_isHermitian (by
      rw [IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        pauliBasis_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc])
      (isHermitian_pauliBasis (β j))]
    push_cast; rfl
  rw [hprod, Complex.ofReal_re, ← inv_pow,
    show ((2 : ℝ)⁻¹) ^ n = ∏ _j : Fin n, (2 : ℝ)⁻¹ by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ (pauliTransition1_apply (U j) (α j) (β j)).symm
end Papers.arxiv_2206_08273
