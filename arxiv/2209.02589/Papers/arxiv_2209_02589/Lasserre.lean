module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Lasserre SDP Hierarchy for Quantum Max-Cut and EPR (`arXiv:2209.02589`, Section 3)

This module formalizes the Lasserre SDP relaxation from Section 3 of Robbie King, *An Improved
Approximation Algorithm for Quantum Max-Cut* (`arXiv:2209.02589`):

- The Pauli operator basis `PauliBasis V d` (`\mathcal{P}^{(d)}_n`) of weight at most `d`, its
  Hilbert-Schmidt orthogonality, and its polynomial-in-`n` cardinality bound `(3n + 1)^d`.
- Definition `SDP` (`LasserreFeasible`) for the level-`d` Lasserre SDP relaxations
  `lasserreQmcValue` (`Lasserre_d(H)`) and `lasserreEprValue` (`Lasserre_d(G)`).
- The relaxation upper-bound theorem (`norm_qmcHamiltonian_le_lasserreQmcValue`,
  `norm_eprHamiltonian_le_lasserreEprValue`) and compactness / attainment of optimal SDP solutions
  (`exists_optimal_lasserreQmc`, `exists_optimal_lasserreEpr`).
- Edge variables `xVal` (`x_{ij}`), `yVal` (`y_{ij}`), and `M(\mathbbm{1}, P_i P_j) = M(P_i, P_j)`.
-/

public section

open Matrix Complex Finset
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_02589

/-! ### Pauli operator basis `\mathcal{P}^{(d)}_n` -/

/-- Single-qubit Pauli labels `I, X, Y, Z`. -/
inductive PauliLabel : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Equivalence between `PauliLabel` and `Fin 4`. -/
def PauliLabel.toFin4 : PauliLabel ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype PauliLabel :=
  Fintype.ofEquiv (Fin 4) PauliLabel.toFin4.symm

theorem PauliLabel.card : Fintype.card PauliLabel = 4 := by
  rw [Fintype.card_congr PauliLabel.toFin4, Fintype.card_fin]

/-- Single-qubit `2 × 2` Pauli matrix corresponding to a `PauliLabel`. -/
noncomputable def PauliLabel.matrix : PauliLabel → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

theorem PauliLabel.matrix_I : PauliLabel.I.matrix = 1 := by rfl
theorem PauliLabel.matrix_X : PauliLabel.X.matrix = pauliX := by rfl
theorem PauliLabel.matrix_Y : PauliLabel.Y.matrix = pauliY := by rfl
theorem PauliLabel.matrix_Z : PauliLabel.Z.matrix = pauliZ := by rfl

theorem PauliLabel.matrix_isHermitian (l : PauliLabel) : l.matrix.IsHermitian := by
  cases l
  · exact isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

theorem PauliLabel.matrix_mul_self (l : PauliLabel) : l.matrix * l.matrix = 1 := by
  cases l
  · exact mul_one 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

theorem PauliLabel.trace_matrix (l : PauliLabel) :
    l.matrix.trace = if l = .I then 2 else 0 := by
  cases l
  · simp [PauliLabel.matrix, Matrix.trace]
  · simp [PauliLabel.matrix, pauliX_trace]
  · simp [PauliLabel.matrix, pauliY_trace]
  · simp [PauliLabel.matrix, pauliZ_trace]

theorem PauliLabel.trace_matrix_mul (a b : PauliLabel) :
    (a.matrix * b.matrix).trace = if a = b then 2 else 0 := by
  cases a <;> cases b <;>
    simp [PauliLabel.matrix, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self,
      pauliX_mul_pauliY, pauliY_mul_pauliX, pauliY_mul_pauliZ, pauliZ_mul_pauliY,
      pauliZ_mul_pauliX, pauliX_mul_pauliZ, Matrix.trace_smul, pauliX_trace, pauliY_trace,
      pauliZ_trace]

/-- Any two single-qubit Pauli matrices either commute or anticommute. -/
theorem PauliLabel.matrix_comm_or_anticomm (a b : PauliLabel) :
    a.matrix * b.matrix = b.matrix * a.matrix ∨
      a.matrix * b.matrix = -(b.matrix * a.matrix) := by
  cases a <;> cases b <;>
    simp [PauliLabel.matrix, pauliX_mul_pauliY, pauliY_mul_pauliX,
      pauliY_mul_pauliZ, pauliZ_mul_pauliY, pauliZ_mul_pauliX, pauliX_mul_pauliZ]

/-- An `n`-qubit Pauli string indexed by vertex set `V`. -/
abbrev PauliString (V : Type*) := V → PauliLabel

/-- The weight (number of non-identity sites) of a Pauli string. -/
def PauliString.weight {V : Type*} [Fintype V] (P : PauliString V) : ℕ :=
  (Finset.univ.filter fun k ↦ P k ≠ .I).card

/-- The `n`-qubit Pauli operator associated to a `PauliString`. -/
noncomputable def PauliString.toMatrix {V : Type*} [Fintype V] (P : PauliString V) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  kronFamily fun k ↦ (P k).matrix

theorem PauliString.toMatrix_eq_kronFamily {V : Type*} [Fintype V] (P : PauliString V) :
    P.toMatrix = kronFamily fun k ↦ (P k).matrix := by
  rfl

theorem PauliString.toMatrix_isHermitian {V : Type*} [Fintype V] (P : PauliString V) :
    P.toMatrix.IsHermitian :=
  kronFamily_isHermitian fun k ↦ (P k).matrix_isHermitian

/-- The basis `\mathcal{P}^{(d)}_n` of `n`-qubit Pauli strings of weight at most `d`. -/
abbrev PauliBasis (V : Type*) [Fintype V] (d : ℕ) :=
  { P : PauliString V // P.weight ≤ d }

/-- The identity Pauli string `\mathbbm{1} \in \mathcal{P}^{(d)}_n`. -/
def pauliId (V : Type*) [Fintype V] (d : ℕ) : PauliBasis V d :=
  ⟨fun _ ↦ .I, by simp [PauliString.weight]⟩

section PauliBasisSec

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem PauliString.toMatrix_mul_self (P : PauliString V) :
    P.toMatrix * P.toMatrix = 1 := by
  rw [PauliString.toMatrix_eq_kronFamily, kronFamily_mul]
  have h : (fun k ↦ (P k).matrix * (P k).matrix) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext k
    exact (P k).matrix_mul_self
  rw [h, kronFamily_one]

/-- Hilbert-Schmidt orthogonality of Pauli strings
(`\mathrm{Tr}(P^\dagger Q) = 2^n \delta_{P,Q}`). -/
theorem PauliString.trace_toMatrix_mul (P Q : PauliString V) :
    (P.toMatrixᴴ * Q.toMatrix).trace = if P = Q then (2 : ℂ) ^ Fintype.card V else 0 := by
  rw [P.toMatrix_isHermitian.eq, PauliString.toMatrix_eq_kronFamily,
    PauliString.toMatrix_eq_kronFamily, kronFamily_mul, kronFamily_trace]
  by_cases hPQ : P = Q
  · subst hPQ
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp [PauliLabel.trace_matrix_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPQ]
    have hne : ∃ k : V, P k ≠ Q k := by
      by_contra hall
      push Not at hall
      exact hPQ (funext hall)
    rcases hne with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [PauliLabel.trace_matrix_mul, hk])

/-- The product of two Pauli strings is always either Hermitian or skew-Hermitian. -/
theorem PauliString.mul_isHermitian_or_skew (P Q : PauliString V) :
    (P.toMatrixᴴ * Q.toMatrix).IsHermitian ∨
      (P.toMatrixᴴ * Q.toMatrix)ᴴ = -(P.toMatrixᴴ * Q.toMatrix) := by
  have hcomm (k : V) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Q k).matrix * (P k).matrix = s • ((P k).matrix * (Q k).matrix) := by
    rcases PauliLabel.matrix_comm_or_anticomm (Q k) (P k) with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  choose s hs hmul using hcomm
  have hprod_sign : (∏ k : V, s k) = 1 ∨ (∏ k : V, s k) = -1 := by
    refine Finset.prod_induction s (fun x : ℂ ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) (fun k _ ↦ hs k)
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  have hconj : (P.toMatrixᴴ * Q.toMatrix)ᴴ = (∏ k : V, s k) • (P.toMatrixᴴ * Q.toMatrix) := by
    rw [P.toMatrix_isHermitian.eq, Matrix.conjTranspose_mul, P.toMatrix_isHermitian.eq,
      Q.toMatrix_isHermitian.eq, PauliString.toMatrix_eq_kronFamily,
      PauliString.toMatrix_eq_kronFamily, kronFamily_mul, kronFamily_mul]
    ext x y
    simp only [kronFamily_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∏ k : V, ((Q k).matrix * (P k).matrix) (x k) (y k) =
          ∏ k : V, (s k * ((P k).matrix * (Q k).matrix) (x k) (y k)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [hmul k, Matrix.smul_apply, smul_eq_mul]
      _ = (∏ k : V, s k) * ∏ k : V, ((P k).matrix * (Q k).matrix) (x k) (y k) :=
        Finset.prod_mul_distrib
  rcases hprod_sign with h1 | hm1
  · left
    exact hconj.trans (by rw [h1, one_smul])
  · right
    rw [hconj, hm1, neg_one_smul]

/-- Polynomial-in-`n` cardinality bound `|\mathcal{P}^{(d)}_n| ≤ (3n + 1)^d`. -/
theorem card_pauliBasis_le (d : ℕ) :
    Fintype.card (PauliBasis V d) ≤ (3 * Fintype.card V + 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero]
    have hsub : Subsingleton (PauliBasis V 0) := by
      refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ Subtype.ext (funext fun k ↦ ?_)⟩
      have hP0 : (Finset.univ.filter fun j ↦ P j ≠ .I) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
      have hQ0 : (Finset.univ.filter fun j ↦ Q j ≠ .I) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hQ)
      have hPk : P k = .I := by
        by_contra h
        have : k ∈ Finset.univ.filter fun j ↦ P j ≠ .I :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩
        rw [hP0] at this
        exact Finset.notMem_empty k this
      have hQk : Q k = .I := by
        by_contra h
        have : k ∈ Finset.univ.filter fun j ↦ Q j ≠ .I :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩
        rw [hQ0] at this
        exact Finset.notMem_empty k this
      change P k = Q k
      rw [hPk, hQk]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ d ih =>
    let NonI := { l : PauliLabel // l ≠ .I }
    have hNonI : Fintype.card NonI = 3 := by
      have hbij : NonI ≃ Fin 3 :=
        { toFun := fun ⟨l, hl⟩ ↦ match l, hl with
            | .I, h => absurd rfl h
            | .X, _ => 0
            | .Y, _ => 1
            | .Z, _ => 2
          invFun := fun i ↦ match i with
            | ⟨0, _⟩ => ⟨.X, by decide⟩
            | ⟨1, _⟩ => ⟨.Y, by decide⟩
            | ⟨2, _⟩ => ⟨.Z, by decide⟩
          left_inv := fun ⟨l, hl⟩ ↦ by cases l <;> [exact absurd rfl hl; rfl; rfl; rfl]
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      rw [Fintype.card_congr hbij, Fintype.card_fin]
    let f : PauliBasis V (d + 1) → Unit ⊕ (V × NonI × PauliBasis V d) := fun P ↦
      if h : ∃ k : V, P.1 k ≠ .I then
        let k := Classical.choose h
        let hk : P.1 k ≠ .I := Classical.choose_spec h
        let Q : PauliString V := Function.update P.1 k .I
        have hQ : Q.weight ≤ d := by
          have hsub : (Finset.univ.filter fun j ↦ Q j ≠ .I) =
              (Finset.univ.filter fun j ↦ P.1 j ≠ .I).erase k := by
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [Q]
            · simp [Q, hjk]
          have hkmem : k ∈ Finset.univ.filter fun j ↦ P.1 j ≠ .I :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          have hcard : Q.weight + 1 = P.1.weight := by
            unfold PauliString.weight
            rw [hsub, Finset.card_erase_add_one hkmem]
          omega
        Sum.inr (k, ⟨P.1 k, hk⟩, ⟨Q, hQ⟩)
      else
        Sum.inl ()
    have hfinj : Function.Injective f := by
      intro P₁ P₂ heq
      by_cases h1 : ∃ k : V, P₁.1 k ≠ .I <;> by_cases h2 : ∃ k : V, P₂.1 k ≠ .I
      · simp only [f, h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at heq
        rcases heq with ⟨hk, hl, hQ⟩
        have hl' : P₁.1 (Classical.choose h1) = P₂.1 (Classical.choose h2) :=
          congrArg Subtype.val hl
        apply Subtype.ext
        funext j
        by_cases hjk : j = Classical.choose h1
        · subst hjk
          rw [hl', hk]
        · have hj2 : j ≠ Classical.choose h2 := by rwa [← hk]
          have := congrFun hQ j
          simpa [Function.update_of_ne hjk, Function.update_of_ne hj2] using this
      · simp [f, h1, h2] at heq
      · simp [f, h1, h2] at heq
      · push Not at h1 h2
        exact Subtype.ext (funext fun k ↦ by rw [h1 k, h2 k])
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hNonI] at hcard
    have hpos : 1 ≤ (3 * Fintype.card V + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    calc
      Fintype.card (PauliBasis V (d + 1)) ≤
          1 + Fintype.card V * (3 * Fintype.card (PauliBasis V d)) := hcard
      _ ≤ (3 * Fintype.card V + 1) ^ d +
          3 * Fintype.card V * (3 * Fintype.card V + 1) ^ d := by
        have hmul : Fintype.card V * (3 * Fintype.card (PauliBasis V d)) =
            3 * Fintype.card V * Fintype.card (PauliBasis V d) := by ring
        rw [hmul]
        exact Nat.add_le_add hpos (Nat.mul_le_mul_left _ ih)
      _ = (3 * Fintype.card V + 1) ^ (d + 1) := by ring

omit [DecidableEq V] in
theorem pauliId_toMatrix (d : ℕ) :
    (pauliId V d).1.toMatrix = 1 := by
  simpa [pauliId, PauliString.toMatrix_eq_kronFamily, PauliLabel.matrix_I] using
    kronFamily_one (V := V)

/-- A single-site Pauli string `P_k \in \mathcal{P}^{(d)}_n` for `1 ≤ d`. -/
def pauliSingle {d : ℕ} (k : V) (l : PauliLabel) (hd : 1 ≤ d) : PauliBasis V d :=
  ⟨Function.update (fun _ ↦ .I) k l, by
    have hsub : (Finset.univ.filter fun j ↦ Function.update (fun _ : V ↦ PauliLabel.I) k l j ≠ .I) ⊆
        {k} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_singleton]
      by_contra hjk
      exact hj.2 (by simp [Function.update_of_ne hjk])
    exact le_trans (Finset.card_le_card hsub) (by simpa using hd)⟩

theorem pauliSingle_toMatrix {d : ℕ} (k : V) (l : PauliLabel) (hd : 1 ≤ d) :
    (pauliSingle k l hd).1.toMatrix = singleQubitOp k l.matrix := by
  rw [PauliString.toMatrix_eq_kronFamily, singleQubitOp_eq_kronFamily]
  congr 1
  funext j
  by_cases hjk : j = k
  · subst hjk; simp [pauliSingle]
  · simp [pauliSingle, Function.update_of_ne hjk, PauliLabel.matrix_I]

/-- A two-site Pauli string `P_i Q_j \in \mathcal{P}^{(d)}_n` for `2 ≤ d`. -/
def pauliPair {d : ℕ} (i j : V) (l₁ l₂ : PauliLabel) (hd : 2 ≤ d) : PauliBasis V d :=
  ⟨Function.update (Function.update (fun _ ↦ .I) i l₁) j l₂, by
    have hsub : (Finset.univ.filter fun k ↦
        Function.update (Function.update (fun _ : V ↦ PauliLabel.I) i l₁) j l₂ k ≠ .I) ⊆
        {i, j} := by
      intro k hk
      rw [Finset.mem_filter] at hk
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      exact hk.2 (by simp [Function.update_of_ne hmem.1, Function.update_of_ne hmem.2])
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_le_two) hd)⟩

theorem pauliPair_symm {d : ℕ} (i j : V) (l : PauliLabel) (hd : 2 ≤ d) :
    pauliPair i j l l hd = pauliPair j i l l hd := by
  apply Subtype.ext
  funext k
  by_cases hkj : k = j
  · subst hkj
    by_cases hji : k = i
    · subst hji; simp [pauliPair]
    · simp [pauliPair, Function.update_of_ne hji]
  · by_cases hki : k = i
    · subst hki; simp [pauliPair, Function.update_of_ne hkj]
    · simp [pauliPair, Function.update_of_ne hkj, Function.update_of_ne hki]

theorem pauliPair_toMatrix {d : ℕ} {i j : V} (hij : i ≠ j) (l₁ l₂ : PauliLabel) (hd : 2 ≤ d) :
    (pauliPair i j l₁ l₂ hd).1.toMatrix = twoQubitOp i j l₁.matrix l₂.matrix := by
  rw [PauliString.toMatrix_eq_kronFamily, twoQubitOp_eq_mul, singleQubitOp_eq_kronFamily,
    singleQubitOp_eq_kronFamily, kronFamily_mul]
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj
    simp [pauliPair, Function.update_of_ne hij.symm]
  · by_cases hki : k = i
    · subst hki
      simp [pauliPair, Function.update_of_ne hij]
    · simp [pauliPair, Function.update_of_ne hkj, Function.update_of_ne hki, PauliLabel.matrix_I]

theorem pauliPair_toMatrix_mul_same {d : ℕ} {i j : V} (hij : i ≠ j)
    (a b c : PauliLabel) (hab : a.matrix * b.matrix = I • c.matrix) (hd : 2 ≤ d) :
    (pauliPair i j a a hd).1.toMatrixᴴ * (pauliPair i j b b hd).1.toMatrix =
      -((pauliId V d).1.toMatrixᴴ * (pauliPair i j c c hd).1.toMatrix) := by
  rw [(pauliPair i j a a hd).1.toMatrix_isHermitian.eq, pauliId_toMatrix, conjTranspose_one,
    one_mul, pauliPair_toMatrix hij, pauliPair_toMatrix hij, pauliPair_toMatrix hij,
    twoQubitOp_eq_mul, twoQubitOp_eq_mul, twoQubitOp_eq_mul]
  calc
    singleQubitOp i a.matrix * singleQubitOp j a.matrix *
        (singleQubitOp i b.matrix * singleQubitOp j b.matrix) =
        (singleQubitOp i a.matrix * singleQubitOp i b.matrix) *
        (singleQubitOp j a.matrix * singleQubitOp j b.matrix) := by
      rw [mul_assoc, ← mul_assoc (singleQubitOp j a.matrix), singleQubitOp_comm hij.symm,
        mul_assoc, ← mul_assoc]
    _ = singleQubitOp i (I • c.matrix) * singleQubitOp j (I • c.matrix) := by
      rw [singleQubitOp_mul_same, singleQubitOp_mul_same, hab]
    _ = (I * I) • (singleQubitOp i c.matrix * singleQubitOp j c.matrix) := by
      rw [singleQubitOp_smul, singleQubitOp_smul, smul_mul_smul_comm]
    _ = -(singleQubitOp i c.matrix * singleQubitOp j c.matrix) := by
      rw [I_mul_I, neg_one_smul]

/-! ### Definition `SDP` (`main.tex:161-174`) -/

/-- Feasibility of a real matrix `M` for the level-`d` Lasserre SDP relaxation
(Definition `SDP`, `main.tex:161-174`). -/
structure LasserreFeasible (d : ℕ)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) : Prop where
  /-- Positive semidefiniteness `M ⪰ 0`. -/
  posSemidef : M.PosSemidef
  /-- Algebraic equality constraint `M(A, B) = M(A', B')` whenever `A† B = A'† B'`. -/
  alg_eq : ∀ A B A' B' : PauliBasis V d,
    A.1.toMatrixᴴ * B.1.toMatrix = A'.1.toMatrixᴴ * B'.1.toMatrix → M A B = M A' B'
  /-- Algebraic sign constraint `M(A, B) = -M(A', B')` whenever `A† B = -A'† B'`. -/
  alg_neg : ∀ A B A' B' : PauliBasis V d,
    A.1.toMatrixᴴ * B.1.toMatrix = -(A'.1.toMatrixᴴ * B'.1.toMatrix) → M A B = -M A' B'
  /-- Skew-Hermitian vanishing constraint `M(A, B) = 0` whenever `A† B` is not Hermitian. -/
  not_herm : ∀ A B : PauliBasis V d,
    ¬ (A.1.toMatrixᴴ * B.1.toMatrix).IsHermitian → M A B = 0
  /-- Normalization `M(A, A) = 1` for all `A ∈ \mathcal{P}^{(d)}_n`. -/
  diag_one : ∀ A : PauliBasis V d, M A A = 1

theorem LasserreFeasible.symm {d : ℕ}
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (A B : PauliBasis V d) : M A B = M B A := by
  have h := congrFun (congrFun hM.posSemidef.isHermitian.eq B) A
  simpa [conjTranspose_apply] using h

theorem LasserreFeasible.quadForm_nonneg {d : ℕ}
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (v : PauliBasis V d → ℝ) : 0 ≤ dotProduct v (M *ᵥ v) := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.posSemidef).2 v
  simpa using h

private lemma single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A B : ι) :
    dotProduct (Pi.single A (1 : ℝ)) (M *ᵥ Pi.single B (1 : ℝ)) = M A B := by
  simp [dotProduct, mulVec, Pi.single_apply]

theorem LasserreFeasible.abs_apply_le_one {d : ℕ}
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (A B : PauliBasis V d) : |M A B| ≤ 1 := by
  have hplus := hM.quadForm_nonneg (Pi.single A (1 : ℝ) + Pi.single B (1 : ℝ))
  have hminus := hM.quadForm_nonneg (Pi.single A (1 : ℝ) - Pi.single B (1 : ℝ))
  have hexp (s : ℝ) :
      dotProduct (Pi.single A (1 : ℝ) + s • Pi.single B (1 : ℝ))
        (M *ᵥ (Pi.single A (1 : ℝ) + s • Pi.single B (1 : ℝ))) =
        1 + 2 * s * M A B + s ^ 2 := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single, hM.diag_one, hM.symm B A]
    ring
  have h1 : 0 ≤ 1 + 2 * 1 * M A B + 1 ^ 2 := by
    rw [← hexp 1, one_smul]
    exact hplus
  have h2 : 0 ≤ 1 + 2 * (-1) * M A B + (-1) ^ 2 := by
    rw [← hexp (-1), neg_one_smul, ← sub_eq_add_neg]
    exact hminus
  rw [abs_le]
  constructor <;> linarith

/-- The real-symmetrized moment matrix `M(A, B) = Re Tr(ρ A† B)` induced by a density matrix `ρ`. -/
noncomputable def densityMatrixMoment (d : ℕ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix (PauliBasis V d) (PauliBasis V d) ℝ :=
  Matrix.of fun A B ↦ (ρ * (A.1.toMatrixᴴ * B.1.toMatrix)).trace.re

theorem densityMatrixMoment_apply (d : ℕ) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (A B : PauliBasis V d) :
    densityMatrixMoment d ρ A B = (ρ * (A.1.toMatrixᴴ * B.1.toMatrix)).trace.re := by
  rfl

/-- Any density matrix induces a feasible level-`d` Lasserre moment matrix (`main.tex:153, 180`). -/
theorem densityMatrixMoment_feasible (d : ℕ)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    LasserreFeasible d (densityMatrixMoment d ρ) := by
  have hρH : ρᴴ = ρ := hρ.1.isHermitian.eq
  have hsymm : (densityMatrixMoment d ρ).IsHermitian := by
    ext A B
    simp only [conjTranspose_apply, star_trivial, densityMatrixMoment_apply]
    have htr : star (ρ * (B.1.toMatrixᴴ * A.1.toMatrix)).trace =
        (ρ * (A.1.toMatrixᴴ * B.1.toMatrix)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        conjTranspose_conjTranspose, hρH, Matrix.trace_mul_comm]
    have := congrArg Complex.re htr
    simpa [Complex.star_def, conj_re] using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun c ↦ ?_⟩
    let O : Matrix (V → Fin 2) (V → Fin 2) ℂ := ∑ A : PauliBasis V d, (c A : ℂ) • A.1.toMatrix
    have hO : (Oᴴ * O).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self O
    have htr_nonneg : 0 ≤ (ρ * (Oᴴ * O)).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg hρ.1 hO)).1
    have hquad : dotProduct (star c) (densityMatrixMoment d ρ *ᵥ c) =
        (ρ * (Oᴴ * O)).trace.re := by
      have hOH : Oᴴ = ∑ A : PauliBasis V d, (c A : ℂ) • A.1.toMatrixᴴ := by
        simp [O, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      have hOO : ρ * (Oᴴ * O) =
          ∑ A : PauliBasis V d, ∑ B : PauliBasis V d,
            ((c A : ℂ) * (c B : ℂ)) • (ρ * (A.1.toMatrixᴴ * B.1.toMatrix)) := by
        rw [hOH]
        simp only [O, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
        rw [mul_comm (c A : ℂ) (c B : ℂ)]
      rw [hOO, Matrix.trace_sum]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero, sub_zero]
      simp only [dotProduct, mulVec, star_trivial, densityMatrixMoment_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      ring
    rw [hquad]
    exact htr_nonneg
  · intro A B A' B' h
    simp [densityMatrixMoment_apply, h]
  · intro A B A' B' h
    simp [densityMatrixMoment_apply, h]
  · intro A B hnh
    rcases PauliString.mul_isHermitian_or_skew A.1 B.1 with hh | hskew
    · exact absurd hh hnh
    · have htr : star (ρ * (A.1.toMatrixᴴ * B.1.toMatrix)).trace =
          -(ρ * (A.1.toMatrixᴴ * B.1.toMatrix)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hskew, hρH,
          Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
      have := congrArg Complex.re htr
      simp only [Complex.star_def, conj_re, Complex.neg_re] at this
      rw [densityMatrixMoment_apply]
      linarith
  · intro A
    simp only [densityMatrixMoment_apply, A.1.toMatrix_isHermitian.eq,
      A.1.toMatrix_mul_self, mul_one, hρ.2, Complex.one_re]

/-- The identity matrix is always feasible for `LasserreFeasible d`. -/
theorem one_lasserreFeasible (d : ℕ) :
    LasserreFeasible d (1 : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) := by
  let scale : ℝ := ((2 : ℝ) ^ Fintype.card V)⁻¹
  let ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
    (scale : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hscale0 : 0 ≤ scale := inv_nonneg.mpr (le_of_lt hpos)
  have hne : ((2 : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hscale_mul : (scale : ℂ) * (2 : ℂ) ^ Fintype.card V = 1 := by
    simp only [scale, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact inv_mul_cancel₀ hne
  have hρ : Cslib.Quantum.IsDensityMatrix ρ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_one, Complex.star_def,
          Complex.conj_ofReal]
      · simp only [ρ, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        have hx : 0 ≤ star x ⬝ᵥ x := by
          have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
            (Matrix.PosSemidef.one (n := V → Fin 2) (R := ℂ))).2 x
          simpa only [one_mulVec] using this
        exact mul_nonneg (Complex.zero_le_real.mpr hscale0) hx
    · simp only [ρ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hscale_mul
  have hEq : densityMatrixMoment d ρ = 1 := by
    ext A B
    simp only [densityMatrixMoment_apply, ρ, Matrix.smul_mul, one_mul,
      Matrix.trace_smul, smul_eq_mul, PauliString.trace_toMatrix_mul, Matrix.one_apply]
    by_cases hAB : A = B
    · subst hAB
      simp only [ite_true]
      rw [hscale_mul, Complex.one_re]
    · have hne1 : A.1 ≠ B.1 := fun h ↦ hAB (Subtype.ext h)
      simp [hne1, hAB]
  rw [← hEq]
  exact densityMatrixMoment_feasible d hρ

/-! ### Edge variables `x_{ij}`, `y_{ij}` and SDP objectives (`main.tex:164-195`) -/

/-- The edge variable `x_{ij}` extracted from a level-`d` (`d ≥ 2`) Lasserre solution
(Eq. `x_values`, `main.tex:184`). -/
noncomputable def xVal {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i j : V) : ℝ :=
  -(1 / 2 : ℝ) * (1 + M (pauliId V d) (pauliPair i j .X .X hd) +
    M (pauliId V d) (pauliPair i j .Y .Y hd) + M (pauliId V d) (pauliPair i j .Z .Z hd))

/-- The edge variable `y_{ij}` extracted from a level-`d` (`d ≥ 2`) Lasserre solution
(Eq. `y_values`, `main.tex:185`). -/
noncomputable def yVal {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i j : V) : ℝ :=
  (1 / 2 : ℝ) * (-1 + M (pauliId V d) (pauliPair i j .X .X hd) -
    M (pauliId V d) (pauliPair i j .Y .Y hd) + M (pauliId V d) (pauliPair i j .Z .Z hd))

theorem one_add_xVal {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i j : V) :
    1 + xVal hd M i j = (1 / 2 : ℝ) * (1 - M (pauliId V d) (pauliPair i j .X .X hd) -
      M (pauliId V d) (pauliPair i j .Y .Y hd) - M (pauliId V d) (pauliPair i j .Z .Z hd)) := by
  unfold xVal; ring

theorem one_add_yVal {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i j : V) :
    1 + yVal hd M i j = (1 / 2 : ℝ) * (1 + M (pauliId V d) (pauliPair i j .X .X hd) -
      M (pauliId V d) (pauliPair i j .Y .Y hd) + M (pauliId V d) (pauliPair i j .Z .Z hd)) := by
  unfold yVal; ring

theorem xVal_symm {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i j : V) :
    xVal hd M i j = xVal hd M j i := by
  simp only [xVal, pauliPair_symm i j _ hd]

theorem yVal_symm {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i j : V) :
    yVal hd M i j = yVal hd M j i := by
  simp only [yVal, pauliPair_symm i j _ hd]

/-- By the algebraic constraint `(\mathbbm{1})^\dagger (P_i P_j) = P_i^\dagger P_j`,
`M(\mathbbm{1}, P_i P_j) = M(P_i, P_j)` (`main.tex:339`). -/
theorem LasserreFeasible.apply_id_pauliPair_eq_single {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) (l : PauliLabel) :
    M (pauliId V d) (pauliPair i j l l hd) =
      M (pauliSingle i l (le_trans (by decide) hd))
        (pauliSingle j l (le_trans (by decide) hd)) := by
  apply hM.alg_eq
  rw [pauliId_toMatrix, conjTranspose_one, one_mul, pauliPair_toMatrix hij,
    (pauliSingle i l _).1.toMatrix_isHermitian.eq, pauliSingle_toMatrix, pauliSingle_toMatrix,
    twoQubitOp_eq_mul]

/-- Lifted QMC edge objective `(1 + x_{ij})` on unordered vertex pairs (zero on diagonals). -/
noncomputable def qmcEdgeVal {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else 1 + xVal hd M i j, fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, xVal_symm]⟩

/-- Lifted EPR edge objective `(1 + y_{ij})` on unordered vertex pairs (zero on diagonals). -/
noncomputable def eprEdgeVal {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else 1 + yVal hd M i j, fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, yVal_symm]⟩

theorem qmcEdgeVal_mk {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) {i j : V} (hij : i ≠ j) :
    qmcEdgeVal hd M s(i, j) = 1 + xVal hd M i j := by
  simp [qmcEdgeVal, hij]

theorem eprEdgeVal_mk {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) {i j : V} (hij : i ≠ j) :
    eprEdgeVal hd M s(i, j) = 1 + yVal hd M i j := by
  simp [eprEdgeVal, hij]

theorem qmcEdgeVal_diag {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i : V) :
    qmcEdgeVal hd M s(i, i) = 0 := by
  simp [qmcEdgeVal]

theorem eprEdgeVal_diag {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) (i : V) :
    eprEdgeVal hd M s(i, i) = 0 := by
  simp [eprEdgeVal]

/-- The level-`d` Lasserre QMC SDP objective value (Eq. `SDP_objective_QMC`, `main.tex:164`). -/
noncomputable def lasserreQmcObj (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) : ℝ :=
  ∑ e : Sym2 V, W.weight e * qmcEdgeVal hd M e

/-- The level-`d` Lasserre EPR SDP objective value (Eq. `SDP_objective_EPR`, `main.tex:165`). -/
noncomputable def lasserreEprObj (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) : ℝ :=
  ∑ e : Sym2 V, W.weight e * eprEdgeVal hd M e

theorem lasserreQmcObj_eq_sum (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) :
    lasserreQmcObj W hd M = ∑ e : Sym2 V, W.weight e * qmcEdgeVal hd M e := by
  rfl

theorem lasserreEprObj_eq_sum (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) :
    lasserreEprObj W hd M = ∑ e : Sym2 V, W.weight e * eprEdgeVal hd M e := by
  rfl

/-- Optimal value `\text{Lasserre}_d(H)` of the level-`d` QMC SDP (`main.tex:164`). -/
noncomputable def lasserreQmcValue (W : WeightedGraph V) (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  sSup { r : ℝ | ∃ M, LasserreFeasible d M ∧ r = lasserreQmcObj W hd M }

/-- Optimal value `\text{Lasserre}_d(G)` of the level-`d` EPR SDP (`main.tex:165`). -/
noncomputable def lasserreEprValue (W : WeightedGraph V) (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  sSup { r : ℝ | ∃ M, LasserreFeasible d M ∧ r = lasserreEprObj W hd M }

/-- On the moment matrix of a density matrix `ρ`, `1 + x_{ij} = Re Tr(ρ h_{ij})`. -/
theorem one_add_xVal_densityMatrixMoment {d : ℕ} (hd : 2 ≤ d)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {i j : V} (hij : i ≠ j) :
    1 + xVal hd (densityMatrixMoment d ρ) i j = (ρ * qmcTerm i j).trace.re := by
  rw [one_add_xVal, qmcTerm_eq_pauli_comb]
  simp only [densityMatrixMoment_apply, pauliId_toMatrix, conjTranspose_one, one_mul,
    pauliPair_toMatrix hij, PauliLabel.matrix_X, PauliLabel.matrix_Y, PauliLabel.matrix_Z]
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, mul_one,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hρ.2]
  simp only [smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.one_re]
  have hhalf : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by
    constructor <;> norm_num
  rw [hhalf.1, hhalf.2]
  ring

/-- On the moment matrix of a density matrix `ρ`, `1 + y_{ij} = Re Tr(ρ g_{ij})`. -/
theorem one_add_yVal_densityMatrixMoment {d : ℕ} (hd : 2 ≤ d)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {i j : V} (hij : i ≠ j) :
    1 + yVal hd (densityMatrixMoment d ρ) i j = (ρ * eprTerm i j).trace.re := by
  rw [one_add_yVal, eprTerm_eq_pauli_comb]
  simp only [densityMatrixMoment_apply, pauliId_toMatrix, conjTranspose_one, one_mul,
    pauliPair_toMatrix hij, PauliLabel.matrix_X, PauliLabel.matrix_Y, PauliLabel.matrix_Z]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, mul_one,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, hρ.2]
  simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re]
  have hhalf : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by
    constructor <;> norm_num
  rw [hhalf.1, hhalf.2]
  ring

theorem lasserreQmcObj_densityMatrixMoment (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    lasserreQmcObj W hd (densityMatrixMoment d ρ) = (ρ * qmcHamiltonian W).trace.re := by
  rw [lasserreQmcObj_eq_sum, qmcHamiltonian_eq_sum, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      simp [qmcEdgeVal_diag, qmcEdgeOp_diag]
    · rw [qmcEdgeVal_mk hd _ hij, qmcEdgeOp_mk hij, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        one_add_xVal_densityMatrixMoment hd hρ hij]

theorem lasserreEprObj_densityMatrixMoment (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    lasserreEprObj W hd (densityMatrixMoment d ρ) = (ρ * eprHamiltonian W).trace.re := by
  rw [lasserreEprObj_eq_sum, eprHamiltonian_eq_sum, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      simp [eprEdgeVal_diag, eprEdgeOp_diag]
    · rw [eprEdgeVal_mk hd _ hij, eprEdgeOp_mk hij, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        one_add_yVal_densityMatrixMoment hd hρ hij]

private theorem continuous_finset_sum_real {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous fun x ↦ ∑ b ∈ t, f b x :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (h1.add h2).congr fun x ↦ by
      change f a x + ∑ b ∈ t, f b x = ∑ b ∈ insert a t, f b x
      exact (Finset.sum_insert (f := fun b ↦ f b x) ha).symm

omit [DecidableEq V] in
private theorem continuous_matrix_entry {d : ℕ} (A B : PauliBasis V d) :
    Continuous fun M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ ↦ M A B :=
  (continuous_apply B).comp (continuous_apply A)

omit [DecidableEq V] in
private theorem continuous_neg_matrix_entry {d : ℕ} (A B : PauliBasis V d) :
    Continuous fun M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ ↦ -M A B :=
  (continuous_matrix_entry A B).neg

/-- Compactness of the Lasserre feasible region. -/
theorem isCompact_lasserreFeasible (d : ℕ) :
    IsCompact { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | LasserreFeasible d M } := by
  let S := { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | LasserreFeasible d M }
  let box : Set (Matrix (PauliBasis V d) (PauliBasis V d) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : S ⊆ box := by
    intro M hM A _ B _
    exact abs_le.mp (hM.abs_apply_le_one A B)
  have hclosed : IsClosed S := by
    have h1 : IsClosed { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | M.PosSemidef } := by
      have hEq : { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | M.PosSemidef } =
          (⋂ A, ⋂ B, { M | M A B = M B A }) ∩
          (⋂ x : PauliBasis V d → ℝ, { M | 0 ≤ dotProduct x (M *ᵥ x) }) := by
        ext M
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          Matrix.posSemidef_iff_dotProduct_mulVec]
        constructor
        · rintro ⟨hH, hq⟩
          refine ⟨fun A B ↦ ?_, fun x ↦ by simpa using hq x⟩
          have := congrFun (congrFun hH.eq A) B
          simpa [conjTranspose_apply] using this.symm
        · rintro ⟨hs, hq⟩
          refine ⟨?_, fun x ↦ by simpa using hq x⟩
          ext A B
          simpa [conjTranspose_apply] using hs B A
      rw [hEq]
      refine IsClosed.inter ?_ ?_
      · refine isClosed_iInter fun A ↦ isClosed_iInter fun B ↦
          isClosed_eq (continuous_matrix_entry A B) (continuous_matrix_entry B A)
      · refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
        have hcont : Continuous fun M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ ↦
            ∑ A, ∑ B, x A * M A B * x B := by
          refine continuous_finset_sum_real _ _ fun A _ ↦
            continuous_finset_sum_real _ _ fun B _ ↦ ?_
          exact (continuous_const.mul (continuous_matrix_entry A B)).mul continuous_const
        convert hcont using 1
        funext M
        simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    have h2 : IsClosed { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ |
        ∀ A B A' B' : PauliBasis V d,
          A.1.toMatrixᴴ * B.1.toMatrix = A'.1.toMatrixᴴ * B'.1.toMatrix → M A B = M A' B' } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun A' ↦
          isClosed_iInter fun B' ↦ isClosed_iInter fun _ ↦
            isClosed_eq (continuous_matrix_entry A B) (continuous_matrix_entry A' B')
    have h3 : IsClosed { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ |
        ∀ A B A' B' : PauliBasis V d,
          A.1.toMatrixᴴ * B.1.toMatrix = -(A'.1.toMatrixᴴ * B'.1.toMatrix) →
          M A B = -M A' B' } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun A' ↦
          isClosed_iInter fun B' ↦ isClosed_iInter fun _ ↦
            isClosed_eq (continuous_matrix_entry A B) (continuous_neg_matrix_entry A' B')
    have h4 : IsClosed { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ |
        ∀ A B : PauliBasis V d, ¬ (A.1.toMatrixᴴ * B.1.toMatrix).IsHermitian → M A B = 0 } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_matrix_entry A B) continuous_const
    have h5 : IsClosed { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ |
        ∀ A : PauliBasis V d, M A A = 1 } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun A ↦
          isClosed_eq (continuous_matrix_entry A A) continuous_const
    have hS : S =
        { M | M.PosSemidef } ∩
        ({ M | ∀ A B A' B' : PauliBasis V d,
            A.1.toMatrixᴴ * B.1.toMatrix = A'.1.toMatrixᴴ * B'.1.toMatrix → M A B = M A' B' } ∩
         ({ M | ∀ A B A' B' : PauliBasis V d,
            A.1.toMatrixᴴ * B.1.toMatrix = -(A'.1.toMatrixᴴ * B'.1.toMatrix) → M A B = -M A' B' } ∩
          ({ M | ∀ A B : PauliBasis V d,
            ¬ (A.1.toMatrixᴴ * B.1.toMatrix).IsHermitian → M A B = 0 } ∩
           { M | ∀ A : PauliBasis V d, M A A = 1 }))) := by
      ext M
      constructor
      · intro hM
        exact ⟨hM.posSemidef, hM.alg_eq, hM.alg_neg, hM.not_herm, hM.diag_one⟩
      · rintro ⟨a, b, c, d', e⟩
        exact ⟨a, b, c, d', e⟩
    rw [hS]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact hbox.of_isClosed_subset hclosed hsub

private theorem continuous_lasserreQmcObj (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d) :
    Continuous (lasserreQmcObj W hd) := by
  unfold lasserreQmcObj
  refine continuous_finset_sum_real _ _ fun e _ ↦ continuous_const.mul ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      simpa [qmcEdgeVal_diag] using continuous_const
    · simp only [qmcEdgeVal_mk hd _ hij, one_add_xVal]
      exact continuous_const.mul (((continuous_const.sub (continuous_matrix_entry _ _)).sub
        (continuous_matrix_entry _ _)).sub (continuous_matrix_entry _ _))

private theorem continuous_lasserreEprObj (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d) :
    Continuous (lasserreEprObj W hd) := by
  unfold lasserreEprObj
  refine continuous_finset_sum_real _ _ fun e _ ↦ continuous_const.mul ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      simpa [eprEdgeVal_diag] using continuous_const
    · simp only [eprEdgeVal_mk hd _ hij, one_add_yVal]
      exact continuous_const.mul (((continuous_const.add (continuous_matrix_entry _ _)).sub
        (continuous_matrix_entry _ _)).add (continuous_matrix_entry _ _))

theorem lasserreQmcObj_le_value (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) :
    lasserreQmcObj W hd M ≤ lasserreQmcValue W d hd := by
  let S := { N : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | LasserreFeasible d N }
  have hbdd : BddAbove { r : ℝ | ∃ N, LasserreFeasible d N ∧ r = lasserreQmcObj W hd N } := by
    have hImg : { r : ℝ | ∃ N, LasserreFeasible d N ∧ r = lasserreQmcObj W hd N } =
        lasserreQmcObj W hd '' S := by
      ext r; simp [S, eq_comm]
    rw [hImg]
    exact ((isCompact_lasserreFeasible d).image (continuous_lasserreQmcObj W hd)).bddAbove
  exact le_csSup hbdd ⟨M, hM, rfl⟩

theorem lasserreEprObj_le_value (W : WeightedGraph V) {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) :
    lasserreEprObj W hd M ≤ lasserreEprValue W d hd := by
  let S := { N : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | LasserreFeasible d N }
  have hbdd : BddAbove { r : ℝ | ∃ N, LasserreFeasible d N ∧ r = lasserreEprObj W hd N } := by
    have hImg : { r : ℝ | ∃ N, LasserreFeasible d N ∧ r = lasserreEprObj W hd N } =
        lasserreEprObj W hd '' S := by
      ext r; simp [S, eq_comm]
    rw [hImg]
    exact ((isCompact_lasserreFeasible d).image (continuous_lasserreEprObj W hd)).bddAbove
  exact le_csSup hbdd ⟨M, hM, rfl⟩

/-- Existence of an optimal solution to `\text{Lasserre}_d(H)`. -/
theorem exists_optimal_lasserreQmc (W : WeightedGraph V) (d : ℕ) (hd : 2 ≤ d) :
    ∃ M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ,
      LasserreFeasible d M ∧ lasserreQmcObj W hd M = lasserreQmcValue W d hd := by
  let S := { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | LasserreFeasible d M }
  have hcomp : IsCompact S := isCompact_lasserreFeasible d
  have hne : S.Nonempty := ⟨1, one_lasserreFeasible d⟩
  obtain ⟨M, hM, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_lasserreQmcObj W hd).continuousOn
  refine ⟨M, hM, le_antisymm (lasserreQmcObj_le_value W hd hM) ?_⟩
  refine csSup_le ⟨lasserreQmcObj W hd M, M, hM, rfl⟩ ?_
  rintro r ⟨N, hN, rfl⟩
  exact hmax hN

/-- Existence of an optimal solution to `\text{Lasserre}_d(G)`. -/
theorem exists_optimal_lasserreEpr (W : WeightedGraph V) (d : ℕ) (hd : 2 ≤ d) :
    ∃ M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ,
      LasserreFeasible d M ∧ lasserreEprObj W hd M = lasserreEprValue W d hd := by
  let S := { M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ | LasserreFeasible d M }
  have hcomp : IsCompact S := isCompact_lasserreFeasible d
  have hne : S.Nonempty := ⟨1, one_lasserreFeasible d⟩
  obtain ⟨M, hM, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_lasserreEprObj W hd).continuousOn
  refine ⟨M, hM, le_antisymm (lasserreEprObj_le_value W hd hM) ?_⟩
  refine csSup_le ⟨lasserreEprObj W hd M, M, hM, rfl⟩ ?_
  rintro r ⟨N, hN, rfl⟩
  exact hmax hN

/-- **Theorem (`main.tex:176-178`)**: `\text{Lasserre}_d(H)` upper bounds `‖H‖` for `d ≥ 2`. -/
theorem norm_qmcHamiltonian_le_lasserreQmcValue (W : WeightedGraph V) (d : ℕ) (hd : 2 ≤ d) :
    ‖qmcHamiltonian W‖ ≤ lasserreQmcValue W d hd := by
  obtain ⟨ψ, hψ, hnorm⟩ := exists_unit_stateEnergy_eq_norm (qmcHamiltonian_posSemidef W)
  rw [← hnorm, stateEnergy_eq_trace_pureState,
    ← lasserreQmcObj_densityMatrixMoment W hd (Cslib.Quantum.isDensityMatrix_pureState hψ)]
  exact lasserreQmcObj_le_value W hd
    (densityMatrixMoment_feasible d (Cslib.Quantum.isDensityMatrix_pureState hψ))

/-- **Theorem (`main.tex:176-178`)**: `\text{Lasserre}_d(G)` upper bounds `‖G‖` for `d ≥ 2`. -/
theorem norm_eprHamiltonian_le_lasserreEprValue (W : WeightedGraph V) (d : ℕ) (hd : 2 ≤ d) :
    ‖eprHamiltonian W‖ ≤ lasserreEprValue W d hd := by
  obtain ⟨ψ, hψ, hnorm⟩ := exists_unit_stateEnergy_eq_norm (eprHamiltonian_posSemidef W)
  rw [← hnorm, stateEnergy_eq_trace_pureState,
    ← lasserreEprObj_densityMatrixMoment W hd (Cslib.Quantum.isDensityMatrix_pureState hψ)]
  exact lasserreEprObj_le_value W hd
    (densityMatrixMoment_feasible d (Cslib.Quantum.isDensityMatrix_pureState hψ))

end PauliBasisSec

end Papers.arxiv_2209_02589
