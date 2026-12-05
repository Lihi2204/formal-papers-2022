module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipe Chagas Ferraz, "Quantum Algorithm
   based on Quantum Fourier Transform for Register-by-Constant Addition", arXiv:2207.05309,
   https://arxiv.org/abs/2207.05309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2207_05309.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kronecker Product, Diagonal Matrix, and Quantum Circuit Equivalence

This module proves the core structural equivalence of Section 4.2 (`main.tex`, Proposition
`eq:prop`, Eqs. (5), (13), and (17)–(21)) and connects it directly to the `N`-gate single-qubit
quantum circuit specified by Algorithm 1 (`alg:reg-by-const-adder`, lines 140–142).

## Main definitions

* `Papers.arxiv_2207_05309.kroneckerFin`: inductive `N`-fold Kronecker product of single-qubit
  `Bool × Bool` matrices on `Fin (2 ^ N)` via `Matrix.kronecker` (`⊗ₖ`).
* `Papers.arxiv_2207_05309.kroneckerRz`: the tensor product
  `U_{φ(+)}(c) = ⨂_{τ=1}^N R_z(cπ / 2 ^ (N - t))` (`main.tex`, Section 3, Eq. (5)).
* `Papers.arxiv_2207_05309.fourierAddDiag`: the diagonal unitary matrix `diag(ω ^ (j * c))` on
  `ZMod (2 ^ N)` (`main.tex`, Section 4, Eq. (13)).
* `Papers.arxiv_2207_05309.fourierAdderCircuit`: the `Cslib.Quantum.Circuit N` consisting of
  the `N` single-qubit gates `R_z(cπ / 2 ^ (N - t))` on qubits `q_1, …, q_N` (Algorithm 1).

## Main results

* `Papers.arxiv_2207_05309.kroneckerRz_one`, `Papers.arxiv_2207_05309.kroneckerRz_two`:
  explicit `N = 1` and `N = 2` expansions (`eq:step1`, `eq:step2`).
* `Papers.arxiv_2207_05309.kroneckerRz_succ_step`: the inductive Kronecker block step from `N`
  to `N + 1` (`eq:step3`).
* `Papers.arxiv_2207_05309.kroneckerRz_eq_diagonal` and
  `Papers.arxiv_2207_05309.kroneckerRz_int_eq_fourierAddDiag`: full inductive proof of
  `eq:prop` establishing equivalence between Eqs. (5) and (13) for all `N` and `c`.
* `Papers.arxiv_2207_05309.fourierAdderCircuit_length`,
  `Papers.arxiv_2207_05309.fourierAdderCircuit_arity`: Algorithm 1's Fourier-domain phase layer
  uses exactly `N` single-qubit gates.
* `Papers.arxiv_2207_05309.fourierAdderCircuit_matrix_eq_kroneckerRz` and
  `Papers.arxiv_2207_05309.fourierAdderCircuit_matrix_eq_fourierAddDiag`: exact matrix equality
  between Algorithm 1's circuit, Eq. (5)'s Kronecker product, and Eq. (13)'s diagonal matrix.
-/

public section

namespace Papers.arxiv_2207_05309

open Matrix Finset Cslib.Quantum
open scoped Kronecker Real

/-! ### Inductive Kronecker product on `Fin (2 ^ N)` (Section 3 Eq. (5) & Section 4.2) -/

/-- Inductive `N`-fold Kronecker product `M 0 ⊗ₖ M 1 ⊗ₖ ⋯ ⊗ₖ M (N - 1)` of `2 × 2` single-qubit
matrices, indexed by `Fin (2 ^ N)` in standard big-endian block order. -/
noncomputable def kroneckerFin :
    ∀ {N : ℕ}, (Fin N → Matrix Bool Bool ℂ) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ
  | 0, _ => 1
  | N + 1, M =>
    Matrix.reindex (boolProdFinEquiv N) (boolProdFinEquiv N)
      (M 0 ⊗ₖ kroneckerFin (fun i : Fin N ↦ M i.succ))

/-- Base equation `kroneckerFin` at `N = 0`. -/
@[simp]
theorem kroneckerFin_zero (M : Fin 0 → Matrix Bool Bool ℂ) : kroneckerFin M = 1 := by
  rfl

/-- Step equation `kroneckerFin` at `N + 1`. -/
theorem kroneckerFin_succ {N : ℕ} (M : Fin (N + 1) → Matrix Bool Bool ℂ) :
    kroneckerFin M =
      Matrix.reindex (boolProdFinEquiv N) (boolProdFinEquiv N)
        (M 0 ⊗ₖ kroneckerFin (fun i : Fin N ↦ M i.succ)) := by
  rfl

/-- Entry formula for `kroneckerFin` reindexed along `bigEndianEquiv N`: the `(y, x)` entry is the
product of the single-qubit entries `M i (y i) (x i)` across all wires `i : Fin N`. -/
theorem kroneckerFin_submatrix_bigEndianEquiv {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ)
    (y x : Fin N → Bool) :
    kroneckerFin M (bigEndianEquiv N y) (bigEndianEquiv N x) = ∏ i : Fin N, M i (y i) (x i) := by
  induction N with
  | zero =>
    have hyx : bigEndianEquiv 0 y = bigEndianEquiv 0 x := Fin.ext (by omega)
    simp [kroneckerFin_zero, hyx]
  | succ N ih =>
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hy, hx, bigEndianEquiv_cons, bigEndianEquiv_cons, kroneckerFin_succ,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [ih (fun i : Fin N ↦ M i.succ) (Fin.tail y) (Fin.tail x)]

/-- Kronecker product of `R_z(cπ / 2 ^ (N - t))` for `τ = 1, …, N` with `t = N - (τ - 1)`
(`main.tex`, Section 3, Eq. (5) `eq:uphiplus1`), generalized to real `c : ℝ`. -/
noncomputable def kroneckerRz (N : ℕ) (c : ℝ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  kroneckerFin fun i : Fin N ↦ rzMatrix (c * π / (2 ^ (i : ℕ) : ℝ))

/-- Recurrence relating `kroneckerRz (N + 1) c` to `rzMatrix (c * π) ⊗ₖ kroneckerRz N (c / 2)`. -/
theorem kroneckerRz_succ_recurrence (N : ℕ) (c : ℝ) :
    kroneckerRz (N + 1) c =
      Matrix.reindex (boolProdFinEquiv N) (boolProdFinEquiv N)
        (rzMatrix (c * π) ⊗ₖ kroneckerRz N (c / 2)) := by
  rw [kroneckerRz, kroneckerFin_succ]
  congr 1
  have h0 : c * π / (2 ^ (0 : ℕ) : ℝ) = c * π := by simp
  have htail : (fun i : Fin N ↦ rzMatrix (c * π / (2 ^ ((i.succ : Fin (N + 1)) : ℕ) : ℝ))) =
      (fun i : Fin N ↦ rzMatrix ((c / 2) * π / (2 ^ (i : ℕ) : ℝ))) := by
    funext i
    congr 1
    simp only [Fin.val_succ, pow_succ]
    ring
  rw [Fin.val_zero, h0, htail, ← kroneckerRz]

/-- Block-Kronecker product of two diagonal matrices indexed by `Bool` and `Fin (2 ^ N)` is the
concatenated diagonal matrix on `Fin (2 ^ (N + 1))`. -/
private theorem reindex_kronecker_diagonal (N : ℕ) (d₀ : Bool → ℂ) (d₁ : Fin (2 ^ N) → ℂ) :
    Matrix.reindex (boolProdFinEquiv N) (boolProdFinEquiv N)
        (Matrix.diagonal d₀ ⊗ₖ Matrix.diagonal d₁) =
      Matrix.diagonal fun k : Fin (2 ^ (N + 1)) ↦
        d₀ ((boolProdFinEquiv N).symm k).1 * d₁ ((boolProdFinEquiv N).symm k).2 := by
  ext y x
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have hiff : y = x ↔ ((boolProdFinEquiv N).symm y).1 = ((boolProdFinEquiv N).symm x).1 ∧
      ((boolProdFinEquiv N).symm y).2 = ((boolProdFinEquiv N).symm x).2 := by
    rw [← Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    by_cases h1 : ((boolProdFinEquiv N).symm y).1 = ((boolProdFinEquiv N).symm x).1
    · have h2 : ((boolProdFinEquiv N).symm y).2 ≠ ((boolProdFinEquiv N).symm x).2 :=
        fun h2 ↦ hyx (hiff.mpr ⟨h1, h2⟩)
      simp [h1, h2]
    · simp [h1]

/-- **Section 4.2 inductive step (`main.tex`, Eq. (21) `eq:step3`)**: tensoring
`diag(1, ω_{N+1} ^ (2 ^ N * c))` on the left with `diag(ω_{N+1} ^ (j_n * c))` yields
`diag(ω_{N+1} ^ (j_m * c))` on `Fin (2 ^ (N + 1))`. -/
theorem kroneckerRz_succ_step (N : ℕ) (c : ℤ) :
    Matrix.reindex (boolProdFinEquiv N) (boolProdFinEquiv N)
        ((Matrix.diagonal fun b : Bool ↦
            if b then qftOmega (N + 1) ^ (((2 ^ N : ℕ) : ℤ) * c) else 1) ⊗ₖ
          (Matrix.diagonal fun jn : Fin (2 ^ N) ↦
            qftOmega (N + 1) ^ ((jn.val : ℤ) * c))) =
      Matrix.diagonal fun jm : Fin (2 ^ (N + 1)) ↦
        qftOmega (N + 1) ^ ((jm.val : ℤ) * c) := by
  rw [reindex_kronecker_diagonal]
  congr 1
  funext jm
  have hval : (jm.val : ℤ) =
      (if ((boolProdFinEquiv N).symm jm).1 then ((2 ^ N : ℕ) : ℤ) else 0) +
        (((boolProdFinEquiv N).symm jm).2.val : ℤ) := by
    have h := congrArg Fin.val ((boolProdFinEquiv N).apply_symm_apply jm)
    rw [val_boolProdFinEquiv] at h
    cases hb : ((boolProdFinEquiv N).symm jm).1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
      at h ⊢ <;> omega
  cases hb : ((boolProdFinEquiv N).symm jm).1
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [hb] at hval
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval
    rw [hval]
  · simp only [↓reduceIte]
    rw [hb] at hval
    simp only [↓reduceIte] at hval
    rw [← zpow_add₀ (qftOmega_ne_zero (N + 1)), hval, add_mul]

/-- **Section 4.2 Proposition (`main.tex`, `eq:prop`) for all real `c : ℝ`**:
`kroneckerRz N c = diag(exp(2πi · j · c / 2 ^ N))`. Proved by mathematical induction on `N`
mirroring Section 4.2 (`eq:step1`–`eq:step3`). -/
theorem kroneckerRz_eq_diagonal (N : ℕ) (c : ℝ) :
    kroneckerRz N c =
      Matrix.diagonal fun j : Fin (2 ^ N) ↦
        Complex.exp (2 * π * Complex.I * (j.val : ℂ) * (c : ℂ) / (2 ^ N : ℕ)) := by
  induction N generalizing c with
  | zero =>
    ext y x
    have hy : y = 0 := Fin.ext (by omega)
    have hx : x = 0 := Fin.ext (by omega)
    subst hy; subst hx
    simp [kroneckerRz]
  | succ N ih =>
    rw [kroneckerRz_succ_recurrence, ih (c / 2)]
    have hdiag : rzMatrix (c * π) =
        Matrix.diagonal fun b : Bool ↦
          if b then Complex.exp (Complex.I * ((c * π : ℝ) : ℂ)) else 1 := by
      ext b₁ b₂
      cases b₁ <;> cases b₂ <;> simp [rzMatrix_apply]
    rw [hdiag, reindex_kronecker_diagonal]
    congr 1
    funext k
    have hval : (k.val : ℂ) =
        (if ((boolProdFinEquiv N).symm k).1 then ((2 ^ N : ℕ) : ℂ) else 0) +
          (((boolProdFinEquiv N).symm k).2.val : ℂ) := by
      have h := congrArg Fin.val ((boolProdFinEquiv N).apply_symm_apply k)
      rw [val_boolProdFinEquiv] at h
      cases hb : ((boolProdFinEquiv N).symm k).1 <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        exact_mod_cast h.symm
    have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    cases hb : ((boolProdFinEquiv N).symm k).1
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [hb] at hval
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval
      rw [hval]
      congr 1
      push_cast
      field_simp [h2N]
      ring
    · simp only [↓reduceIte, ← Complex.exp_add]
      rw [hb] at hval
      simp only [↓reduceIte] at hval
      rw [hval]
      congr 1
      push_cast
      field_simp [h2N]
      ring

/-- Diagonal unitary matrix `U_{φ(+)}(c) = diag(ω ^ (j * c))` on `ZMod (2 ^ N)`
(`main.tex`, Section 4, Eq. (13) `eq:uphiplus2`). -/
noncomputable def fourierAddDiag (N : ℕ) (c : ℤ) : unitaryGroup (ZMod (2 ^ N)) ℂ :=
  ⟨Matrix.diagonal fun j : ZMod (2 ^ N) ↦ qftOmega N ^ ((j.val : ℤ) * c), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    simp only [Pi.star_apply, Complex.star_def, qftOmega_zpow, ← Complex.exp_conj,
      ← Complex.exp_add]
    have h0 : 2 * (π : ℂ) * Complex.I * (((j.val : ℤ) * c : ℤ) : ℂ) / ((2 ^ N : ℕ) : ℂ) +
        (starRingEnd ℂ)
          (2 * (π : ℂ) * Complex.I * (((j.val : ℤ) * c : ℤ) : ℂ) / ((2 ^ N : ℕ) : ℂ)) = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast]
      ring
    rw [h0, Complex.exp_zero]⟩

/-- Entry characterization of `fourierAddDiag N c` matching `main.tex`, Eq. (13). -/
theorem fourierAddDiag_apply (N : ℕ) (c : ℤ) (j k : ZMod (2 ^ N)) :
    (fourierAddDiag N c : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ) j k =
      if j = k then qftOmega N ^ ((j.val : ℤ) * c) else 0 := by
  simp only [fourierAddDiag, Matrix.diagonal_apply]

/-- **Section 4.2 base case `N = 1` (`main.tex`, Eq. (19) `eq:step1`)**:
`kroneckerRz 1 c = diag(1, ω ^ c)`. -/
theorem kroneckerRz_one (c : ℤ) :
    kroneckerRz 1 (c : ℝ) =
      Matrix.diagonal fun j : Fin (2 ^ 1) ↦ qftOmega 1 ^ ((j.val : ℤ) * c) := by
  rw [kroneckerRz_eq_diagonal]
  congr 1
  funext j
  rw [qftOmega_zpow]
  congr 1
  push_cast
  ring

/-- **Section 4.2 explicit `N = 2` expansion (`main.tex`, Eq. (20) `eq:step2`)**:
`kroneckerRz 2 c = diag(1, ω ^ c, ω ^ (2 * c), ω ^ (3 * c))`. -/
theorem kroneckerRz_two (c : ℤ) :
    kroneckerRz 2 (c : ℝ) =
      Matrix.diagonal fun j : Fin (2 ^ 2) ↦ qftOmega 2 ^ ((j.val : ℤ) * c) := by
  rw [kroneckerRz_eq_diagonal]
  congr 1
  funext j
  rw [qftOmega_zpow]
  congr 1
  push_cast
  ring

/-- **Section 4.2 Proposition (`main.tex`, `eq:prop`)**: exact equivalence between the Kronecker
product definition Eq. (5) (`kroneckerRz`) and the diagonal matrix definition Eq. (13)
(`fourierAddDiag`) for every `N : ℕ` and every integer `c : ℤ`. -/
theorem kroneckerRz_int_eq_fourierAddDiag (N : ℕ) (c : ℤ) :
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    kroneckerRz N (c : ℝ) =
      (fourierAddDiag N c : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ).submatrix
        (ZMod.finEquiv (2 ^ N)) (ZMod.finEquiv (2 ^ N)) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  rw [kroneckerRz_eq_diagonal]
  ext j k
  rw [Matrix.submatrix_apply, Matrix.diagonal_apply, fourierAddDiag_apply]
  have hiff : j = k ↔ ZMod.finEquiv (2 ^ N) j = ZMod.finEquiv (2 ^ N) k :=
    (ZMod.finEquiv (2 ^ N)).injective.eq_iff.symm
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rw [ZMod.val_finEquiv, qftOmega_zpow]
    congr 1
    push_cast
    ring
  · rfl

/-! ### Quantum circuit for Algorithm 1's Fourier-domain phase layer (Section 3) -/

/-- The single-wire embedding `Fin 1 ↪ Fin N` selecting wire `q : Fin N`. -/
def singleQubitWire (N : ℕ) (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ q, fun a b _ ↦ Subsingleton.elim a b⟩

/-- `singleQubitWire N q` maps the unique index `0 : Fin 1` to `q`. -/
@[simp]
theorem singleQubitWire_apply (N : ℕ) (q : Fin N) (i : Fin 1) :
    singleQubitWire N q i = q := by
  rfl

/-- The single-qubit placed gate `R_z(θ)` acting on wire `q : Fin N`. -/
noncomputable def placedRz (N : ℕ) (q : Fin N) (θ : ℝ) : PlacedGate N :=
  ⟨1, rzGate θ, singleQubitWire N q⟩

/-- Entry characterization of `placedRz N q θ`: a diagonal matrix multiplying `|x⟩` by
`exp(iθ)` when `x q = true` and by `1` when `x q = false`. -/
theorem placedRz_matrix_eq_diagonal (N : ℕ) (q : Fin N) (θ : ℝ) :
    ((placedRz N q θ).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      Matrix.diagonal fun x : Fin N → Bool ↦
        if x q then Complex.exp (Complex.I * θ) else 1 := by
  ext y x
  rw [PlacedGate.matrix_apply, Matrix.diagonal_apply]
  have h1 : ∀ i : Fin (placedRz N q θ).arity, (placedRz N q θ).wires i = q := fun _ ↦ rfl
  have h2 : ((placedRz N q θ).gate : Matrix _ _ ℂ) (y ∘ (placedRz N q θ).wires)
      (x ∘ (placedRz N q θ).wires) =
      if y q = x q then (if x q then Complex.exp (Complex.I * θ) else 1) else 0 := by
    change (rzGate θ : Matrix _ _ ℂ) (y ∘ singleQubitWire N q) (x ∘ singleQubitWire N q) = _
    rw [rzGate_apply]
    rfl
  rw [h2]
  simp only [h1]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    rw [ite_eq_right_iff]
    intro hcond
    rw [ite_eq_right_iff]
    intro hq
    exfalso
    apply hyx
    funext j
    by_cases hj : q = j
    · subst hj; exact hq
    · exact hcond j fun ⟨_, h⟩ ↦ hj h

/-- Exact `Cslib.Quantum.Circuit N` for Algorithm 1's loop (`main.tex`, lines 140–142):
for `t = 1, …, N`, place `R_z(cπ / 2 ^ (N - t))` on target qubit `q_t` (big-endian wire
`Fin.rev ⟨t - 1, _⟩`). -/
noncomputable def fourierAdderCircuit (N : ℕ) (c : ℤ) : Circuit N :=
  (List.finRange N).map fun k : Fin N ↦
    placedRz N (Fin.rev k) ((c : ℝ) * π / (2 ^ (N - 1 - (k : ℕ)) : ℝ))

/-- Algorithm 1 places exactly `N` gates between QFT and IQFT (`main.tex`, Section 3, line 200). -/
@[simp]
theorem fourierAdderCircuit_length (N : ℕ) (c : ℤ) :
    (fourierAdderCircuit N c).length = N := by
  simp [fourierAdderCircuit]

/-- Every gate in Algorithm 1's Fourier-domain phase layer is a single-qubit (`arity = 1`) gate
(`main.tex`, Section 3, line 200). -/
theorem fourierAdderCircuit_arity (N : ℕ) (c : ℤ) {g : PlacedGate N}
    (hg : g ∈ fourierAdderCircuit N c) : g.arity = 1 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
  rfl

/-- Matrix of a list of `placedRz` gates on pairwise distinct wires is the diagonal product over
those wires. -/
private theorem circuit_matrix_map_placedRz (N : ℕ) (θ : Fin N → ℝ) (L : List (Fin N))
    (hL : L.Nodup) :
    (Circuit.matrix (L.map fun q ↦ placedRz N q (θ q)) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      Matrix.diagonal fun x : Fin N → Bool ↦
        ∏ q ∈ L.toFinset, if x q then Complex.exp (Complex.I * θ q) else 1 := by
  induction L with
  | nil =>
    simp [Matrix.diagonal_one]
  | cons q L ih =>
    obtain ⟨hq, hnd⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, ih hnd, placedRz_matrix_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hq), mul_comm]

/-- **Algorithm 1 circuit vs. Kronecker product (Eq. (5))**: the unitary matrix of the `N`-gate
circuit `fourierAdderCircuit N c` equals `kroneckerRz N c` reindexed along `bigEndianEquiv N`. -/
theorem fourierAdderCircuit_matrix_eq_kroneckerRz (N : ℕ) (c : ℤ) :
    (Circuit.matrix (fourierAdderCircuit N c) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (kroneckerRz N (c : ℝ)).submatrix (bigEndianEquiv N) (bigEndianEquiv N) := by
  let θ : Fin N → ℝ := fun q ↦ (c : ℝ) * π / (2 ^ (q : ℕ) : ℝ)
  have hcirc : fourierAdderCircuit N c =
      ((List.finRange N).map Fin.rev).map fun q ↦ placedRz N q (θ q) := by
    rw [fourierAdderCircuit, List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, θ, Fin.val_rev]
    have hsub : N - 1 - (k : ℕ) = N - ((k : ℕ) + 1) := by omega
    rw [hsub]
  have hnd : ((List.finRange N).map Fin.rev).Nodup :=
    (List.nodup_finRange N).map Fin.rev_injective
  have hfinset : ((List.finRange N).map Fin.rev).toFinset = Finset.univ := by
    ext q
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    exact ⟨Fin.rev q, Fin.rev_rev q⟩
  rw [hcirc, circuit_matrix_map_placedRz N θ _ hnd, hfinset]
  ext y x
  rw [Matrix.diagonal_apply, Matrix.submatrix_apply, kroneckerRz,
    kroneckerFin_submatrix_bigEndianEquiv]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [rzMatrix_apply, θ]
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin N, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    obtain ⟨i, hi⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rzMatrix_apply, hi])

/-- **Algorithm 1 circuit vs. diagonal Fourier matrix (Eq. (13))**: the unitary matrix of
`fourierAdderCircuit N c` equals `fourierAddDiag N c` reindexed along `bigEndianZModEquiv N`. -/
theorem fourierAdderCircuit_matrix_eq_fourierAddDiag (N : ℕ) (c : ℤ) :
    (Circuit.matrix (fourierAdderCircuit N c) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (fourierAddDiag N c : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ).submatrix
        (bigEndianZModEquiv N) (bigEndianZModEquiv N) := by
  rw [fourierAdderCircuit_matrix_eq_kroneckerRz, kroneckerRz_int_eq_fourierAddDiag]
  ext y x
  simp only [Matrix.submatrix_apply, bigEndianZModEquiv_apply]

end Papers.arxiv_2207_05309
