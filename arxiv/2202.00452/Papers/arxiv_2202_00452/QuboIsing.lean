module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Ide, Masayuki Ohzeki, "Sparse Signal
   Reconstruction with QUBO Formulation in l0-regularized Linear Regression", arXiv:2202.00452,
   https://arxiv.org/abs/2202.00452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2202_00452.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO–Ising Equivalence and Binary $\ell_1 / \ell_0$ Coincidence (Sections I & II.A)

This module formalizes the foundational optimization equivalences from Sections I and II.A of
Naoki Ide and Masayuki Ohzeki, *"Sparse Signal Reconstruction with QUBO Formulation in
$l_0$-regularized Linear Regression"* (`arXiv:2202.00452`), under standard Lean axioms:

* **QUBO-to-Ising reduction (Eqs. (2)–(3))**: explicit Ising coupling matrix
  `isingCouplingOfQubo`, local field vector `isingFieldOfQubo`, and additive constant
  `isingOffsetOfQubo` proving `quboObj_eq_isingObj_add_const` under the spin substitution
  $b = (1 - s) / 2$, together with exact global-minimizer equivalence
  `isMinOn_quboObj_iff_isMinOn_isingObj` and `isMinOn_quboObj_iff_isMinOn_isingObj_spinOfBit`.
* **Equivalence on arbitrary finite index types**: `quboObj_reindex` transporting any
  `Fintype ι` QUBO to `Fin (Fintype.card ι)` and thence to an Ising Hamiltonian.
* **Binary $\ell_1 / \ell_0$ coincidence (Section II.A, line 70)**:
  `vecL1Norm_eq_vecL0_of_isBinary` and `l1RegObj_eq_l0RegObj_of_isBinary`, showing that for
  binarized vectors $z \in \{0, 1\}^M$ there is no difference between the $\ell_1$-norm and the
  $\ell_0$-norm.
* **Non-degenerate `Fin 3` witness**: `quboIsing_fin3_witness`.
-/

public section

namespace Papers.arxiv_2202_00452

open PaperLib

/-! ### 1. Explicit Ising parameters from a QUBO matrix (Eqs. (2)–(3)) -/

section QuboToIsing

/-- Ising coupling matrix $J_{ij} = -(Q_{ij} + Q_{ji}) / 4$ obtained by substituting
$b = (1 - s) / 2$ into $b^T Q b$ (Section II.A, Eq. (3)). -/
noncomputable def isingCouplingOfQubo {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ -(Q i j + Q j i) / 4

/-- Ising local magnetic field $h_k = \frac{1}{4}\sum_{j=1}^n (Q_{kj} + Q_{jk})$ obtained by
substituting $b = (1 - s) / 2$ into $b^T Q b$ (Section II.A, Eq. (3)). -/
noncomputable def isingFieldOfQubo {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun k ↦ (∑ j : Fin n, (Q k j + Q j k)) / 4

/-- Constant energy offset $C_0(Q) = \frac{1}{4}\sum_{i,j} Q_{ij} + \frac{1}{4}\sum_i Q_{ii}$
linking `quboObj Q ((1 - s) / 2)` to `isingObj J h s`. -/
noncomputable def isingOffsetOfQubo {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, Q i j + ∑ i : Fin n, Q i i) / 4

/-- Entrywise evaluation of `isingCouplingOfQubo`. -/
lemma isingCouplingOfQubo_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    isingCouplingOfQubo Q i j = -(Q i j + Q j i) / 4 := by rfl

/-- Entrywise evaluation of `isingFieldOfQubo`. -/
lemma isingFieldOfQubo_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    isingFieldOfQubo Q k = (∑ j : Fin n, (Q k j + Q j k)) / 4 := by rfl

/-- Evaluation of `isingOffsetOfQubo`. -/
lemma isingOffsetOfQubo_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    isingOffsetOfQubo Q = (∑ i : Fin n, ∑ j : Fin n, Q i j + ∑ i : Fin n, Q i i) / 4 := by rfl

private lemma sum_off_diag_split {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ i : Fin n, f i i +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), (f i j + f j i) := by
  have htrich : ∀ i : Fin n, ∑ j : Fin n, f i j =
      f i i + ∑ j ∈ Finset.univ.filter (· < i), f i j +
        ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    intro i
    have h1 : ∑ j : Fin n, f i j =
        ∑ j ∈ Finset.univ.filter (· = i), f i j +
          ∑ j ∈ Finset.univ.filter (· ≠ i), f i j := by
      exact (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (· = i) (f i)).symm
    have h2 : ∑ j ∈ Finset.univ.filter (· = i), f i j = f i i := by
      rw [Finset.sum_filter]
      simp
    have h3 : ∑ j ∈ Finset.univ.filter (· ≠ i), f i j =
        ∑ j ∈ Finset.univ.filter (· < i), f i j +
          ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact lt_asymm hj1 hj2
    linarith
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f j i := by
    have hlhs : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), f p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    have hrhs : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f j i =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1), f p.2 p.1 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      rfl
  calc
    ∑ i : Fin n, ∑ j : Fin n, f i j
      = ∑ i : Fin n, (f i i + ∑ j ∈ Finset.univ.filter (· < i), f i j +
          ∑ j ∈ Finset.univ.filter (i < ·), f i j) := Finset.sum_congr rfl fun i _ ↦ htrich i
    _ = ∑ i : Fin n, f i i + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i j +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i : Fin n, f i i + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i j +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f j i := by rw [hswap]
    _ = ∑ i : Fin n, f i i +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), (f i j + f j i) := by
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib]

/-- **QUBO-to-Ising identity (Eqs. (2)–(3))**: under the spin-to-binary transformation
$b = (1 - s) / 2$ for $s \in \{-1, 1\}^n$, the QUBO objective $L(b) = b^T Q b$ equals the Ising
Hamiltonian $H(s) = -\sum_i \sum_{j < i} J_{ij} s_i s_j - \sum_k h_k s_k$ plus the constant
`isingOffsetOfQubo Q`. -/
theorem quboObj_eq_isingObj_add_const {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {s : Fin n → ℝ} (hs : IsSpin s) :
    quboObj Q (bitOfSpin s) =
      isingObj (isingCouplingOfQubo Q) (isingFieldOfQubo Q) s + isingOffsetOfQubo Q := by
  rw [quboObj_eq_sum, isingObj_eq, isingOffsetOfQubo_eq]
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, Q i j * bitOfSpin s i * bitOfSpin s j =
      (∑ i : Fin n, ∑ j : Fin n, Q i j) / 4 -
        (∑ i : Fin n, ∑ j : Fin n, Q i j * s i) / 4 -
        (∑ i : Fin n, ∑ j : Fin n, Q i j * s j) / 4 +
        (∑ i : Fin n, ∑ j : Fin n, Q i j * s i * s j) / 4 := by
    have hterm : ∀ i j : Fin n, Q i j * bitOfSpin s i * bitOfSpin s j =
        Q i j / 4 - Q i j * s i / 4 - Q i j * s j / 4 + Q i j * s i * s j / 4 := by
      intro i j
      rw [bitOfSpin_apply, bitOfSpin_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
  have hlin : (∑ i : Fin n, ∑ j : Fin n, Q i j * s i) / 4 +
      (∑ i : Fin n, ∑ j : Fin n, Q i j * s j) / 4 =
      ∑ k : Fin n, isingFieldOfQubo Q k * s k := by
    have hswap : ∑ i : Fin n, ∑ j : Fin n, Q i j * s j =
        ∑ k : Fin n, ∑ j : Fin n, Q j k * s k := Finset.sum_comm
    rw [hswap, ← add_div, ← Finset.sum_add_distrib]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [isingFieldOfQubo_apply, ← Finset.sum_add_distrib]
    have hpull : ∑ j : Fin n, (Q k j * s k + Q j k * s k) =
        (∑ j : Fin n, (Q k j + Q j k)) * s k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, div_mul_eq_mul_div]
  have hquad : (∑ i : Fin n, ∑ j : Fin n, Q i j * s i * s j) / 4 =
      (∑ i : Fin n, Q i i) / 4 -
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), isingCouplingOfQubo Q i j * s i * s j := by
    rw [sum_off_diag_split (fun i j ↦ Q i j * s i * s j)]
    have hdiag : ∑ i : Fin n, Q i i * s i * s i = ∑ i : Fin n, Q i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ((isSpin_iff.mp hs) i).mul_self, mul_one]
    have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          (Q i j * s i * s j + Q j i * s j * s i)) / 4 =
        -(∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          isingCouplingOfQubo Q i j * s i * s j) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [isingCouplingOfQubo_apply]
      ring
    rw [hdiag, add_div, hoff, sub_eq_add_neg]
  rw [hexpand, hquad]
  linarith

/-- **QUBO–Ising minimizer equivalence (spin form, Section II.A, Eq. (3))**: a spin configuration
$s^* \in \{-1, 1\}^n$ minimizes the Ising Hamiltonian $H(s)$ over $\{-1, 1\}^n$ if and only if
$b^* = (1 - s^*) / 2$ minimizes the QUBO objective $L(b) = b^T Q b$ over $\{0, 1\}^n$. -/
theorem isMinOn_quboObj_iff_isMinOn_isingObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {sStar : Fin n → ℝ} (hsStar : IsSpin sStar) :
    IsMinOn (quboObj Q) {b | IsBinary b} (bitOfSpin sStar) ↔
      IsMinOn (isingObj (isingCouplingOfQubo Q) (isingFieldOfQubo Q)) {s | IsSpin s} sStar := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin s hs
    have hle := hmin (bitOfSpin s) (isBinary_bitOfSpin hs)
    rw [quboObj_eq_isingObj_add_const Q hsStar, quboObj_eq_isingObj_add_const Q hs] at hle
    linarith
  · intro hmin b hb
    have hs : IsSpin (spinOfBit b) := isSpin_spinOfBit hb
    have hle := hmin (spinOfBit b) hs
    have h1 := quboObj_eq_isingObj_add_const Q hsStar
    have h2 := quboObj_eq_isingObj_add_const Q hs
    rw [bitOfSpin_spinOfBit] at h2
    linarith

/-- **QUBO–Ising minimizer equivalence (binary form, Section II.A, Eq. (3))**: a binary vector
$b^* \in \{0, 1\}^n$ minimizes `quboObj Q` over $\{0, 1\}^n$ iff $s^* = 1 - 2 b^*$ minimizes the
corresponding Ising Hamiltonian over $\{-1, 1\}^n$. -/
theorem isMinOn_quboObj_iff_isMinOn_isingObj_spinOfBit {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {bStar : Fin n → ℝ} (hbStar : IsBinary bStar) :
    IsMinOn (quboObj Q) {b | IsBinary b} bStar ↔
      IsMinOn (isingObj (isingCouplingOfQubo Q) (isingFieldOfQubo Q))
        {s | IsSpin s} (spinOfBit bStar) := by
  have h := isMinOn_quboObj_iff_isMinOn_isingObj Q (isSpin_spinOfBit hbStar)
  simpa only [bitOfSpin_spinOfBit] using h

/-- Reindexing a QUBO matrix across an equivalence `e : ι ≃ κ` preserves `quboObj`. -/
theorem quboObj_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (Q : Matrix ι ι ℝ) (b : ι → ℝ) :
    quboObj (Matrix.reindex e e Q) (b ∘ e.symm) = quboObj Q b := by
  rw [quboObj_eq_sum, quboObj_eq_sum]
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Transporting global QUBO minimality across an index equivalence `e : ι ≃ Fin n` into Ising
minimality via `isingCouplingOfQubo` and `isingFieldOfQubo`. -/
theorem isMinOn_quboObj_iff_isMinOn_isingObj_equiv {ι : Type*} [Fintype ι] {n : ℕ}
    (e : ι ≃ Fin n) (Q : Matrix ι ι ℝ) {bStar : ι → ℝ} (hbStar : IsBinary bStar) :
    IsMinOn (quboObj Q) {b | IsBinary b} bStar ↔
      IsMinOn
        (isingObj (isingCouplingOfQubo (Matrix.reindex e e Q))
          (isingFieldOfQubo (Matrix.reindex e e Q)))
        {s | IsSpin s} (spinOfBit (bStar ∘ e.symm)) := by
  have hbStar' : IsBinary (bStar ∘ e.symm) :=
    isBinary_iff.mpr fun k ↦ (isBinary_iff.mp hbStar) (e.symm k)
  rw [← isMinOn_quboObj_iff_isMinOn_isingObj_spinOfBit (Matrix.reindex e e Q) hbStar',
    isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin b' hb'
    have hb : IsBinary (b' ∘ e) := isBinary_iff.mpr fun i ↦ (isBinary_iff.mp hb') (e i)
    have hle := hmin (b' ∘ e) hb
    have h1 := quboObj_reindex e Q bStar
    have h2 := quboObj_reindex e Q (b' ∘ e)
    have hcomp : (b' ∘ e) ∘ e.symm = b' := by ext k; simp
    rw [hcomp] at h2
    linarith
  · intro hmin b hb
    have hb' : IsBinary (b ∘ e.symm) := isBinary_iff.mpr fun k ↦ (isBinary_iff.mp hb) (e.symm k)
    have hle := hmin (b ∘ e.symm) hb'
    rw [quboObj_reindex e Q bStar, quboObj_reindex e Q b] at hle
    exact hle

end QuboToIsing

/-! ### 2. Binary $\ell_1 / \ell_0$ coincidence (Section II.A, line 70) -/

section BinaryL1L0

/-- For any binary vector $z \in \{0, 1\}^\iota$, the $\ell_1$-norm and $\ell_0$-norm coincide:
$\|z\|_1 = \|z\|_0$ (Section II.A, line 70). -/
theorem vecL1Norm_eq_vecL0_of_isBinary {ι : Type*} [Fintype ι]
    {z : ι → ℝ} (hz : IsBinary z) :
    Matrix.vecL1Norm z = (vecL0 z : ℝ) := by
  classical
  rw [Matrix.vecL1Norm_def, vecL0_eq_card, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases isBit_iff.mp ((isBinary_iff.mp hz) i) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For binary vectors $z \in \{0, 1\}^M$, the $\ell_1$-regularized and $\ell_0$-regularized
linear regression objectives with equal regularization parameter $\gamma$ coincide identically
(Section II.A, line 70). -/
theorem l1RegObj_eq_l0RegObj_of_isBinary {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x : Fin N → ℝ) (γ : ℝ) {z : Fin M → ℝ} (hz : IsBinary z) :
    l1RegObj A x γ z = l0RegObj A x γ z := by
  rw [l1RegObj_real_eq, l0RegObj_eq, vecL2Sq_eq_vecL2NormSq, vecL1Norm_eq_vecL0_of_isBinary hz]

end BinaryL1L0

/-! ### 3. Non-degenerate `Fin 3` witness -/

section Witness

/-- Non-degenerate `Fin 3` QUBO–Ising witness confirming exact energy equality and global
minimality on a non-diagonal asymmetric $3 \times 3$ QUBO matrix. -/
theorem quboIsing_fin3_witness :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (sStar : Fin 3 → ℝ),
      IsSpin sStar ∧
      Q ≠ 0 ∧
      quboObj Q (bitOfSpin sStar) =
        isingObj (isingCouplingOfQubo Q) (isingFieldOfQubo Q) sStar + isingOffsetOfQubo Q ∧
      IsMinOn (quboObj Q) {b | IsBinary b} (bitOfSpin sStar) ∧
      IsMinOn (isingObj (isingCouplingOfQubo Q) (isingFieldOfQubo Q)) {s | IsSpin s} sStar := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = j then (if i = 0 then -2 else 1) else if i.1 < j.1 then 1 else 0
  let sStar : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else 1
  have hsStar : IsSpin sStar := by
    rw [isSpin_iff]
    intro i
    fin_cases i <;> simp [sStar, isSpinVal_iff]
  have hQne : Q ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [Q] at h0
  have hminQ : IsMinOn (quboObj Q) {b | IsBinary b} (bitOfSpin sStar) := by
    rw [isMinOn_iff]
    intro b hb
    have h0 := isBit_iff.mp ((isBinary_iff.mp hb) 0)
    have h1 := isBit_iff.mp ((isBinary_iff.mp hb) 1)
    have h2 := isBit_iff.mp ((isBinary_iff.mp hb) 2)
    have hval : quboObj Q (bitOfSpin sStar) = -2 := by
      rw [quboObj_eq_sum]
      simp [Q, sStar, bitOfSpin_apply, Fin.sum_univ_three]
    have hgen : quboObj Q b =
        -2 * b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 0 * b 1 + b 0 * b 2 + b 1 * b 2 := by
      rw [quboObj_eq_sum]
      simp [Q, Fin.sum_univ_three]
      ring
    rw [hval, hgen]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h0, h1, h2] <;> norm_num
  refine ⟨Q, sStar, hsStar, hQne, quboObj_eq_isingObj_add_const Q hsStar, hminQ,
    (isMinOn_quboObj_iff_isMinOn_isingObj Q hsStar).mp hminQ⟩

end Witness

end Papers.arxiv_2202_00452
