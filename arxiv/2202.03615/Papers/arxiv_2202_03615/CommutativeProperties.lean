module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Third-order
   $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties",
   arXiv:2202.03615 (v1), https://arxiv.org/abs/2202.03615. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03615.MatrixSequences

/-!
# Commutative and Multiplicative Properties of Third-Order $k$-Jacobsthal Matrix Sequences

This module formalizes Section 2 ("Other demonstrations for the commutative properties") of
Gamaliel Cerda-Morales, *"Third-order $k$-Jacobsthal matrix sequence: Another way of demonstrating
their properties"* (`arXiv:2202.03615v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_03615.kJacobsthalMatrix_natCast_eq_seq`,
  `kJacobsthalLucasMatrix_natCast_eq_seq`,
  `kJacobsthalMatrix_natCast_eq_entryMatrix`,
  `kJacobsthalLucasMatrix_natCast_eq_entryMatrix`,
  `kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm`: bridges identifying $\mathrm{J}_n(k)$ and
  $\mathrm{j}_n(k)$ with the matrix sequences $\mathrm{M}_{k,n}^{(3)}$, $\mathrm{N}_{k,n}^{(3)}$
  and their entrywise $3 \times 3$ generating matrices, together with commutation of
  $\mathrm{N}_{k,0}^{(3)}$ and $(\mathrm{M}_{k,1}^{(3)})^n$.
* `Papers.arxiv_2202_03615.kJacobsthalMatrix_natCast_add`,
  `kJacobsthalMatrix_natCast_mul_comm`,
  `kJacobsthalMatrix_natCast_add_and_comm`,
  `kJacobsthalLucasMatrix_natCast_mul_comm`,
  `kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_natCast_comm`: addition and commutativity laws for
  $\mathrm{J}_m(k)$ and $\mathrm{j}_n(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalLucasMatrix_natCast_eq_comb_sub_two`,
  `kJacobsthalLucasMatrix_natCast_eq_comb_int_sub`,
  `kJacobsthalLucasMatrix_natCast_eq_laurent_comb`,
  `kJacobsthalLucasMatrix_natCast_eq_laurent_comb_int`,
  `kJacobsthalLucasMatrix_natCast_comb_and_laurent`: three-term linear and Laurent decompositions
  expressing $\mathrm{j}_n(k)$ in terms of shifted matrices $\mathrm{J}_m(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalLucasMatrix_succ_sq`,
  `kJacobsthalLucasMatrix_two_mul_add_one`: square and odd-index factorization identities
  $(\mathrm{j}_{n+1}(k))^2 = (\mathrm{j}_1(k))^2 \mathrm{J}_{2n}(k)$ and
  $\mathrm{j}_{2n+1}(k) = \mathrm{J}_n(k) \mathrm{j}_{n+1}(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalLucasMatrix_natCast_add`,
  `kJacobsthalLucasMatrix_natCast_add_eq_rev`,
  `kJacobsthalLucasMatrix_natCast_add_and_comm`: mixed addition-product identities
  $\mathrm{j}_{m+n}(k) = \mathrm{j}_m(k) \mathrm{J}_n(k) = \mathrm{J}_m(k) \mathrm{j}_n(k)$.

## Source correspondence

* Section 2 opening definitions (`main.tex` lines 357–358): `kJacobsthalMatrix_natCast_eq_seq`,
  `kJacobsthalLucasMatrix_natCast_eq_seq`, `kJacobsthalMatrix_natCast_eq_entryMatrix`,
  `kJacobsthalLucasMatrix_natCast_eq_entryMatrix`,
  `kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm`.
* Section 2, first theorem, Equations (7)–(9) (`main.tex` lines 362–388):
  `kJacobsthalMatrix_natCast_add`, `kJacobsthalMatrix_natCast_mul_comm`,
  `kJacobsthalMatrix_natCast_add_and_comm`, `kJacobsthalLucasMatrix_natCast_mul_comm`,
  `kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_natCast_comm`.
* Section 2, Proposition 2.2, Equations (10)–(11) (`main.tex` lines 390–440):
  `kJacobsthalLucasMatrix_natCast_eq_comb_sub_two`,
  `kJacobsthalLucasMatrix_natCast_eq_comb_int_sub`,
  `kJacobsthalLucasMatrix_natCast_eq_laurent_comb`,
  `kJacobsthalLucasMatrix_natCast_eq_laurent_comb_int`,
  `kJacobsthalLucasMatrix_natCast_comb_and_laurent`.
* Section 2, second theorem, Equations (12)–(13) (`main.tex` lines 442–469):
  `kJacobsthalLucasMatrix_succ_sq`, `kJacobsthalLucasMatrix_two_mul_add_one`.
* Section 2, third theorem (`main.tex` lines 470–475):
  `kJacobsthalLucasMatrix_natCast_add`, `kJacobsthalLucasMatrix_natCast_add_eq_rev`,
  `kJacobsthalLucasMatrix_natCast_add_and_comm`.
-/

public section

namespace Papers.arxiv_2202_03615

/-! ### Bridges to matrix sequences, entrywise matrices, and generator powers -/

/-- For every $k \in \mathbb{R}$ and $n \in \mathbb{N}$, the matrix $\mathrm{J}_n(k)$ agrees with
the $n$-th term $\mathrm{M}_{k,n}^{(3)}$ of the third-order $k$-Jacobsthal matrix sequence. -/
theorem kJacobsthalMatrix_natCast_eq_seq (k : ℝ) (n : ℕ) :
    kJacobsthalMatrix k (n : ℤ) = kJacobsthalMatrixSeq k n := by
  rw [kJacobsthalMatrix_natCast, ← kJacobsthalMatrixSeq_eq_one_pow]

/-- For $0 < k$ and $n \in \mathbb{N}$, the matrix $\mathrm{j}_n(k)$ agrees with the $n$-th term
$\mathrm{N}_{k,n}^{(3)}$ of the third-order $k$-Jacobsthal--Lucas matrix sequence. -/
theorem kJacobsthalLucasMatrix_natCast_eq_seq {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k (n : ℤ) = kJacobsthalLucasMatrixSeq k n := by
  rw [kJacobsthalLucasMatrix_natCast, ← kJacobsthalLucasMatrixSeq_eq_zero_mul_pow hk]

/-- For $0 < k$ and $n \in \mathbb{N}$, the matrix $\mathrm{J}_n(k)$ coincides with the entrywise
$3 \times 3$ $k$-Jacobsthal generating matrix at index $n$. -/
theorem kJacobsthalMatrix_natCast_eq_entryMatrix {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalMatrix k (n : ℤ) = kJacobsthalEntryMatrix k (n : ℤ) := by
  rw [kJacobsthalMatrix_natCast, kJacobsthalMatrixSeq_one_pow_eq_entryMatrix hk]

/-- For $0 < k$ and $n \in \mathbb{N}$, the matrix $\mathrm{j}_n(k)$ coincides with the entrywise
$3 \times 3$ $k$-Jacobsthal--Lucas generating matrix at index $n$. -/
theorem kJacobsthalLucasMatrix_natCast_eq_entryMatrix {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k (n : ℤ) = kJacobsthalLucasEntryMatrix k (n : ℤ) := by
  rw [kJacobsthalLucasMatrix_natCast, kJacobsthalLucasMatrixSeq_zero_mul_pow_eq_entryMatrix hk]

/-- For $0 < k$ and $n \in \mathbb{N}$, the initial matrix $\mathrm{N}_{k,0}^{(3)}$ commutes with
$(\mathrm{M}_{k,1}^{(3)})^n$. -/
theorem kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ n =
      (kJacobsthalMatrixSeq k 1) ^ n * kJacobsthalLucasMatrixSeq k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, kJacobsthalLucasMatrixSeq_zero_mul_one_comm hk,
      ← mul_assoc]

/-! ### Commutative properties of $\mathrm{J}_m(k)$ and $\mathrm{j}_n(k)$ -/

/-- Addition law $\mathrm{J}_{m+n}(k) = \mathrm{J}_m(k) \mathrm{J}_n(k)$ for nonnegative indices
$m, n \in \mathbb{N}$. -/
theorem kJacobsthalMatrix_natCast_add (k : ℝ) (m n : ℕ) :
    kJacobsthalMatrix k ((m + n : ℕ) : ℤ) =
      kJacobsthalMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) := by
  rw [kJacobsthalMatrix_natCast, kJacobsthalMatrix_natCast, kJacobsthalMatrix_natCast, pow_add]

/-- Commutativity $\mathrm{J}_m(k) \mathrm{J}_n(k) = \mathrm{J}_n(k) \mathrm{J}_m(k)$ for
nonnegative indices $m, n \in \mathbb{N}$. -/
theorem kJacobsthalMatrix_natCast_mul_comm (k : ℝ) (m n : ℕ) :
    kJacobsthalMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) =
      kJacobsthalMatrix k (n : ℤ) * kJacobsthalMatrix k (m : ℤ) := by
  rw [← kJacobsthalMatrix_natCast_add, ← kJacobsthalMatrix_natCast_add, add_comm]

/-- Combined addition and commutativity identity
$\mathrm{J}_{m+n}(k) = \mathrm{J}_m(k) \mathrm{J}_n(k) = \mathrm{J}_n(k) \mathrm{J}_m(k)$ for
$m, n \in \mathbb{N}$. -/
theorem kJacobsthalMatrix_natCast_add_and_comm (k : ℝ) (m n : ℕ) :
    kJacobsthalMatrix k ((m + n : ℕ) : ℤ) =
        kJacobsthalMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) ∧
      kJacobsthalMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) =
        kJacobsthalMatrix k (n : ℤ) * kJacobsthalMatrix k (m : ℤ) :=
  ⟨kJacobsthalMatrix_natCast_add k m n, kJacobsthalMatrix_natCast_mul_comm k m n⟩

/-- For $0 < k$ and $m, n \in \mathbb{N}$, the $k$-Jacobsthal--Lucas matrices commute:
$\mathrm{j}_m(k) \mathrm{j}_n(k) = \mathrm{j}_n(k) \mathrm{j}_m(k)$. -/
theorem kJacobsthalLucasMatrix_natCast_mul_comm {k : ℝ} (hk : 0 < k) (m n : ℕ) :
    kJacobsthalLucasMatrix k (m : ℤ) * kJacobsthalLucasMatrix k (n : ℤ) =
      kJacobsthalLucasMatrix k (n : ℤ) * kJacobsthalLucasMatrix k (m : ℤ) := by
  calc kJacobsthalLucasMatrix k (m : ℤ) * kJacobsthalLucasMatrix k (n : ℤ)
      = kJacobsthalLucasMatrixSeq k 0 *
          ((kJacobsthalMatrixSeq k 1) ^ m * kJacobsthalLucasMatrixSeq k 0) *
          (kJacobsthalMatrixSeq k 1) ^ n := by
        simp only [kJacobsthalLucasMatrix_natCast, mul_assoc]
    _ = kJacobsthalLucasMatrixSeq k 0 *
          (kJacobsthalLucasMatrixSeq k 0 *
            ((kJacobsthalMatrixSeq k 1) ^ m * (kJacobsthalMatrixSeq k 1) ^ n)) := by
        rw [← kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm hk m]
        simp only [mul_assoc]
    _ = kJacobsthalLucasMatrixSeq k 0 *
          (kJacobsthalLucasMatrixSeq k 0 *
            ((kJacobsthalMatrixSeq k 1) ^ n * (kJacobsthalMatrixSeq k 1) ^ m)) := by
        rw [← pow_add, ← pow_add, add_comm]
    _ = kJacobsthalLucasMatrixSeq k 0 *
          ((kJacobsthalMatrixSeq k 1) ^ n * kJacobsthalLucasMatrixSeq k 0) *
          (kJacobsthalMatrixSeq k 1) ^ m := by
        rw [← kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm hk n]
        simp only [mul_assoc]
    _ = kJacobsthalLucasMatrix k (n : ℤ) * kJacobsthalLucasMatrix k (m : ℤ) := by
        simp only [kJacobsthalLucasMatrix_natCast, mul_assoc]

/-- For $0 < k$ and $m, n \in \mathbb{N}$, the $k$-Jacobsthal and $k$-Jacobsthal--Lucas matrices
commute: $\mathrm{J}_m(k) \mathrm{j}_n(k) = \mathrm{j}_n(k) \mathrm{J}_m(k)$. -/
theorem kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_natCast_comm {k : ℝ} (hk : 0 < k)
    (m n : ℕ) :
    kJacobsthalMatrix k (m : ℤ) * kJacobsthalLucasMatrix k (n : ℤ) =
      kJacobsthalLucasMatrix k (n : ℤ) * kJacobsthalMatrix k (m : ℤ) := by
  calc kJacobsthalMatrix k (m : ℤ) * kJacobsthalLucasMatrix k (n : ℤ)
      = ((kJacobsthalMatrixSeq k 1) ^ m * kJacobsthalLucasMatrixSeq k 0) *
          (kJacobsthalMatrixSeq k 1) ^ n := by
        rw [kJacobsthalMatrix_natCast, kJacobsthalLucasMatrix_natCast, mul_assoc]
    _ = kJacobsthalLucasMatrixSeq k 0 *
          ((kJacobsthalMatrixSeq k 1) ^ m * (kJacobsthalMatrixSeq k 1) ^ n) := by
        rw [← kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm hk m, mul_assoc]
    _ = kJacobsthalLucasMatrixSeq k 0 *
          ((kJacobsthalMatrixSeq k 1) ^ n * (kJacobsthalMatrixSeq k 1) ^ m) := by
        rw [← pow_add, ← pow_add, add_comm]
    _ = kJacobsthalLucasMatrix k (n : ℤ) * kJacobsthalMatrix k (m : ℤ) := by
        rw [kJacobsthalLucasMatrix_natCast, kJacobsthalMatrix_natCast, mul_assoc]

/-! ### Linear and Laurent decompositions of $\mathrm{j}_n(k)$ in terms of $\mathrm{J}_m(k)$ -/

/-- For $0 < k$ and $n \in \mathbb{N}$, the matrix $\mathrm{j}_n(k)$ decomposes as the linear
combination $(k - 1) \mathrm{J}_n(k) + 2k \mathrm{J}_{n-1}(k) + 2k \mathrm{J}_{n-2}(k)$ with
integer-shifted indices. -/
theorem kJacobsthalLucasMatrix_natCast_eq_comb_int_sub {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k (n : ℤ) =
      (k - 1) • kJacobsthalMatrix k (n : ℤ) +
        (2 * k) • kJacobsthalMatrix k ((n : ℤ) - 1) +
        (2 * k) • kJacobsthalMatrix k ((n : ℤ) - 2) := by
  have hu : IsUnit (kJacobsthalMatrixSeq k 1).det := isUnit_det_kJacobsthalMatrixSeq_one hk
  have hm0 : kJacobsthalMatrix k (n : ℤ) =
      (kJacobsthalMatrixSeq k 1) ^ n * (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [kJacobsthalMatrix_natCast, mul_one]
  have hm1 : kJacobsthalMatrix k ((n : ℤ) - 1) =
      (kJacobsthalMatrixSeq k 1) ^ n * (kJacobsthalMatrixSeq k 1)⁻¹ := by
    rw [kJacobsthalMatrix_def, Matrix.zpow_sub_one hu, zpow_natCast]
  have hm2 : kJacobsthalMatrix k ((n : ℤ) - 2) =
      (kJacobsthalMatrixSeq k 1) ^ n * (((kJacobsthalMatrixSeq k 1)⁻¹) ^ 2) := by
    have hsub : (n : ℤ) - 2 = (n : ℤ) - 1 - 1 := by omega
    rw [kJacobsthalMatrix_def, hsub, Matrix.zpow_sub_one hu, Matrix.zpow_sub_one hu, zpow_natCast,
      mul_assoc, ← sq]
  rw [hm0, hm1, hm2, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add,
    ← mul_add, kJacobsthalLucasMatrixSeq_zero_eq_inv_comb hk,
    ← kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm hk, kJacobsthalLucasMatrix_natCast]

/-- For $0 < k$ and $n \ge 2$, the matrix $\mathrm{j}_n(k)$ equals
$(k - 1) \mathrm{J}_n(k) + 2k \mathrm{J}_{n-1}(k) + 2k \mathrm{J}_{n-2}(k)$. -/
theorem kJacobsthalLucasMatrix_natCast_eq_comb_sub_two {k : ℝ} (hk : 0 < k) {n : ℕ}
    (hn : 2 ≤ n) :
    kJacobsthalLucasMatrix k (n : ℤ) =
      (k - 1) • kJacobsthalMatrix k (n : ℤ) +
        (2 * k) • kJacobsthalMatrix k ((n - 1 : ℕ) : ℤ) +
        (2 * k) • kJacobsthalMatrix k ((n - 2 : ℕ) : ℤ) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  rw [Nat.cast_sub hn1, Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]
  exact kJacobsthalLucasMatrix_natCast_eq_comb_int_sub hk n

/-- For $0 < k$ and $n \in \mathbb{N}$, the matrix $\mathrm{j}_n(k)$ decomposes as the Laurent
combination $2 \mathrm{J}_{n+1}(k) + (1 - k) \mathrm{J}_n(k) + 2 \mathrm{J}_{n-1}(k)$ with
integer-shifted indices. -/
theorem kJacobsthalLucasMatrix_natCast_eq_laurent_comb_int {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k (n : ℤ) =
      (2 : ℝ) • kJacobsthalMatrix k ((n : ℤ) + 1) +
        (1 - k) • kJacobsthalMatrix k (n : ℤ) +
        (2 : ℝ) • kJacobsthalMatrix k ((n : ℤ) - 1) := by
  have hu : IsUnit (kJacobsthalMatrixSeq k 1).det := isUnit_det_kJacobsthalMatrixSeq_one hk
  have hp1 : kJacobsthalMatrix k ((n : ℤ) + 1) =
      (kJacobsthalMatrixSeq k 1) ^ n * kJacobsthalMatrixSeq k 1 := by
    rw [kJacobsthalMatrix_def, Matrix.zpow_add_one hu, zpow_natCast]
  have hm0 : kJacobsthalMatrix k (n : ℤ) =
      (kJacobsthalMatrixSeq k 1) ^ n * (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [kJacobsthalMatrix_natCast, mul_one]
  have hm1 : kJacobsthalMatrix k ((n : ℤ) - 1) =
      (kJacobsthalMatrixSeq k 1) ^ n * (kJacobsthalMatrixSeq k 1)⁻¹ := by
    rw [kJacobsthalMatrix_def, Matrix.zpow_sub_one hu, zpow_natCast]
  rw [hp1, hm0, hm1, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add,
    ← mul_add, kJacobsthalLucasMatrixSeq_zero_eq_laurent_comb hk,
    ← kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm hk, kJacobsthalLucasMatrix_natCast]

/-- For $0 < k$ and $n \ge 1$, the matrix $\mathrm{j}_n(k)$ equals
$2 \mathrm{J}_{n+1}(k) + (1 - k) \mathrm{J}_n(k) + 2 \mathrm{J}_{n-1}(k)$. -/
theorem kJacobsthalLucasMatrix_natCast_eq_laurent_comb {k : ℝ} (hk : 0 < k) {n : ℕ}
    (hn : 1 ≤ n) :
    kJacobsthalLucasMatrix k (n : ℤ) =
      (2 : ℝ) • kJacobsthalMatrix k ((n + 1 : ℕ) : ℤ) +
        (1 - k) • kJacobsthalMatrix k (n : ℤ) +
        (2 : ℝ) • kJacobsthalMatrix k ((n - 1 : ℕ) : ℤ) := by
  rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
  exact kJacobsthalLucasMatrix_natCast_eq_laurent_comb_int hk n

/-- Combined three-term decompositions of $\mathrm{j}_n(k)$ in terms of
$(\mathrm{J}_n(k), \mathrm{J}_{n-1}(k), \mathrm{J}_{n-2}(k))$ and
$(\mathrm{J}_{n+1}(k), \mathrm{J}_n(k), \mathrm{J}_{n-1}(k))$ for $0 < k$ and $n \ge 2$. -/
theorem kJacobsthalLucasMatrix_natCast_comb_and_laurent {k : ℝ} (hk : 0 < k) {n : ℕ}
    (hn : 2 ≤ n) :
    kJacobsthalLucasMatrix k (n : ℤ) =
        (k - 1) • kJacobsthalMatrix k (n : ℤ) +
          (2 * k) • kJacobsthalMatrix k ((n - 1 : ℕ) : ℤ) +
          (2 * k) • kJacobsthalMatrix k ((n - 2 : ℕ) : ℤ) ∧
      kJacobsthalLucasMatrix k (n : ℤ) =
        (2 : ℝ) • kJacobsthalMatrix k ((n + 1 : ℕ) : ℤ) +
          (1 - k) • kJacobsthalMatrix k (n : ℤ) +
          (2 : ℝ) • kJacobsthalMatrix k ((n - 1 : ℕ) : ℤ) :=
  ⟨kJacobsthalLucasMatrix_natCast_eq_comb_sub_two hk hn,
    kJacobsthalLucasMatrix_natCast_eq_laurent_comb hk (le_trans (by decide) hn)⟩

/-! ### Square, odd-index, and mixed addition identities -/

/-- For $0 < k$ and $n \in \mathbb{N}$, the square of $\mathrm{j}_{n+1}(k)$ satisfies
$(\mathrm{j}_{n+1}(k))^2 = (\mathrm{j}_1(k))^2 \mathrm{J}_{2n}(k)$. -/
theorem kJacobsthalLucasMatrix_succ_sq {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (kJacobsthalLucasMatrix k ((n + 1 : ℕ) : ℤ)) ^ 2 =
      (kJacobsthalLucasMatrix k 1) ^ 2 * kJacobsthalMatrix k ((2 * n : ℕ) : ℤ) := by
  have hj1 : kJacobsthalLucasMatrix k 1 = kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) := by norm_cast
  have hstep : kJacobsthalLucasMatrix k ((n + 1 : ℕ) : ℤ) =
      kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) * kJacobsthalMatrix k (n : ℤ) := by
    rw [kJacobsthalLucasMatrix_natCast, kJacobsthalLucasMatrix_natCast, kJacobsthalMatrix_natCast,
      add_comm n 1, pow_add, pow_one, mul_assoc]
  rw [hj1, hstep, sq, sq]
  calc (kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) * kJacobsthalMatrix k (n : ℤ)) *
        (kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) * kJacobsthalMatrix k (n : ℤ))
      = kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) *
          (kJacobsthalMatrix k (n : ℤ) * kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ)) *
          kJacobsthalMatrix k (n : ℤ) := by
        simp only [mul_assoc]
    _ = (kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) * kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ)) *
          (kJacobsthalMatrix k (n : ℤ) * kJacobsthalMatrix k (n : ℤ)) := by
        rw [kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_natCast_comm hk n 1]
        simp only [mul_assoc]
    _ = (kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ) * kJacobsthalLucasMatrix k ((1 : ℕ) : ℤ)) *
          kJacobsthalMatrix k ((2 * n : ℕ) : ℤ) := by
        rw [← kJacobsthalMatrix_natCast_add, two_mul]

/-- For $0 < k$ and $n \in \mathbb{N}$, the odd-index $k$-Jacobsthal--Lucas matrix factors as
$\mathrm{j}_{2n+1}(k) = \mathrm{J}_n(k) \mathrm{j}_{n+1}(k)$. -/
theorem kJacobsthalLucasMatrix_two_mul_add_one {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k ((2 * n + 1 : ℕ) : ℤ) =
      kJacobsthalMatrix k (n : ℤ) * kJacobsthalLucasMatrix k ((n + 1 : ℕ) : ℤ) := by
  have hidx : 2 * n + 1 = n + (n + 1) := by omega
  calc kJacobsthalLucasMatrix k ((2 * n + 1 : ℕ) : ℤ)
      = kJacobsthalLucasMatrixSeq k 0 *
          ((kJacobsthalMatrixSeq k 1) ^ n * (kJacobsthalMatrixSeq k 1) ^ (n + 1)) := by
        rw [kJacobsthalLucasMatrix_natCast, hidx, pow_add]
    _ = ((kJacobsthalMatrixSeq k 1) ^ n * kJacobsthalLucasMatrixSeq k 0) *
          (kJacobsthalMatrixSeq k 1) ^ (n + 1) := by
        rw [← mul_assoc, kJacobsthalLucasMatrixSeq_zero_mul_one_pow_comm hk n]
    _ = kJacobsthalMatrix k (n : ℤ) * kJacobsthalLucasMatrix k ((n + 1 : ℕ) : ℤ) := by
        rw [kJacobsthalMatrix_natCast, kJacobsthalLucasMatrix_natCast, mul_assoc]

/-- Right-multiplication addition law $\mathrm{j}_{m+n}(k) = \mathrm{j}_m(k) \mathrm{J}_n(k)$ for
all $k \in \mathbb{R}$ and $m, n \in \mathbb{N}$. -/
theorem kJacobsthalLucasMatrix_natCast_add (k : ℝ) (m n : ℕ) :
    kJacobsthalLucasMatrix k ((m + n : ℕ) : ℤ) =
      kJacobsthalLucasMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) := by
  rw [kJacobsthalLucasMatrix_natCast, kJacobsthalLucasMatrix_natCast, kJacobsthalMatrix_natCast,
    pow_add, mul_assoc]

/-- Left-multiplication addition law $\mathrm{j}_{m+n}(k) = \mathrm{J}_m(k) \mathrm{j}_n(k)$ for
$0 < k$ and $m, n \in \mathbb{N}$. -/
theorem kJacobsthalLucasMatrix_natCast_add_eq_rev {k : ℝ} (hk : 0 < k) (m n : ℕ) :
    kJacobsthalLucasMatrix k ((m + n : ℕ) : ℤ) =
      kJacobsthalMatrix k (m : ℤ) * kJacobsthalLucasMatrix k (n : ℤ) := by
  rw [kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_natCast_comm hk m n,
    ← kJacobsthalLucasMatrix_natCast_add, add_comm]

/-- Combined mixed addition-product identity
$\mathrm{j}_{m+n}(k) = \mathrm{j}_m(k) \mathrm{J}_n(k) = \mathrm{J}_m(k) \mathrm{j}_n(k)$ for
$0 < k$ and $m, n \in \mathbb{N}$. -/
theorem kJacobsthalLucasMatrix_natCast_add_and_comm {k : ℝ} (hk : 0 < k) (m n : ℕ) :
    kJacobsthalLucasMatrix k ((m + n : ℕ) : ℤ) =
        kJacobsthalLucasMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) ∧
      kJacobsthalLucasMatrix k (m : ℤ) * kJacobsthalMatrix k (n : ℤ) =
        kJacobsthalMatrix k (m : ℤ) * kJacobsthalLucasMatrix k (n : ℤ) := by
  refine ⟨kJacobsthalLucasMatrix_natCast_add k m n, ?_⟩
  rw [← kJacobsthalLucasMatrix_natCast_add, kJacobsthalLucasMatrix_natCast_add_eq_rev hk]

end Papers.arxiv_2202_03615
