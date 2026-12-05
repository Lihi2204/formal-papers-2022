module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Milan Janjić, "Cassini, d'Ocagne, and Vajda
identities for n-step Fibonacci numbers", arXiv:2201.06269 (v1), https://arxiv.org/abs/2201.06269.
Original paper copyright (c) 2022 Milan Janjić, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2201_06269.CassiniDocagne

/-!
# Vajda and Catalan Identities for $n$-Step Fibonacci Numbers

This module formalizes Section 4 of Milan Janjić, *Cassini, d'Ocagne, and Vajda identities for
$n$-step Fibonacci numbers* (`arXiv:2201.06269v1`), under standard Lean axioms.

Starting from Section 3's d'Ocagne matrix, we form its transpose $B$
(`Matrix.nStepDocagneTransposeMatrix`) and reverse its columns via `Fin.rev` to obtain the matrix
$C$ (`Matrix.nStepReversedDocagneMatrix`), proving the general column-reversal determinant formula
`Matrix.det_submatrix_finRev` ($\det C = (-1)^{\lfloor n/2 \rfloor} \det B$). Because the columns of
$C$ satisfy the $n$-step linear recurrence, applying Section 1's generalized d'Ocagne identity
(`Matrix.generalized_docagne_identity`) yields Proposition 6
(`Matrix.det_nStepVajdaMatrix_nStepFib`, the $n$-step Vajda identity) for $p \ge 2$, with $p = 1$
given directly by $C$ and all remaining integer values $p \in \mathbb{Z}$ obtained by
multilinearity of the determinant in the final column.
Setting $q = p$ yields Corollary 3 (`Matrix.det_nStepCatalanMatrix_nStepFib`, the $n$-step Catalan
identity), and specializing to $n = 2$ and $n = 3$ gives the Fibonacci and Tribonacci Vajda and
Catalan identities of Examples 3 and 4.

## Main declarations

* `Matrix.nStepDocagneTransposeMatrix`, `Matrix.nStepReversedDocagneMatrix`,
  `Matrix.det_submatrix_finRev`, `Matrix.det_nStepReversedDocagneMatrix_nStepFib`: the Section 4
  transposed and column-reversed d'Ocagne matrices $B$ and $C$ and their determinants.
* `Matrix.nStepVajdaMatrix`, `Matrix.det_nStepVajdaMatrix_nStepFib_nat`,
  `Matrix.det_nStepVajdaMatrix_nStepFib`, `Matrix.det_nStepVajdaMatrix_detNStepFib_nat`,
  `Matrix.det_nStepVajdaMatrix_detNStepFib`, `Matrix.not_det_nStepVajdaMatrix_janjicDetFib`,
  `Matrix.not_det_nStepVajdaMatrix_detNStepFib_paper`: the $n$-step Vajda matrix and identities.
* `Matrix.nStepCatalanMatrix`, `Matrix.det_nStepCatalanMatrix_nStepFib_nat`,
  `Matrix.det_nStepCatalanMatrix_nStepFib`, `Matrix.det_nStepCatalanMatrix_detNStepFib_nat`,
  `Matrix.det_nStepCatalanMatrix_detNStepFib`,
  `Matrix.not_det_nStepCatalanMatrix_detNStepFib_paper`,
  `Matrix.not_det_nStepCatalanMatrix_unbound_s`: the $n$-step Catalan matrix, identities, and
  discrepancy counterexamples.
* `Matrix.det_fib_vajda`, `Matrix.det_intFib_vajda`, `Matrix.det_fib_catalan`,
  `Matrix.det_intFib_catalan`, `Matrix.not_det_fib_catalan_paper_sign`: Fibonacci Vajda and Catalan
  identities (Example 3).
* `Matrix.det_tribonacci_vajda`, `Matrix.det_tribonacci_catalan`,
  `Matrix.not_det_janjicDetFib_three_vajda`, `Matrix.not_det_janjicDetFib_three_catalan`:
  Tribonacci Vajda and Catalan identities and index-shift counterexamples (Example 4).

## Source correspondence

* `arXiv:2201.06269v1`, Section 4, matrices $B$ and $C$ and column-reversal sign (`lines 192–217`,
  equations `\label{trokg}`): `Matrix.nStepDocagneTransposeMatrix`,
  `Matrix.det_nStepDocagneTransposeMatrix_nStepFib_nat`,
  `Matrix.det_nStepDocagneTransposeMatrix_nStepFib`, `Matrix.nStepReversedDocagneMatrix`,
  `Matrix.det_submatrix_finRev`, `Matrix.det_nStepReversedDocagneMatrix_nStepFib_nat`,
  `Matrix.det_nStepReversedDocagneMatrix_nStepFib`.
* `arXiv:2201.06269v1`, Section 4, Proposition 6 (`lines 219–230`, Vajda identity):
  `Matrix.nStepVajdaMatrix`, `Matrix.det_nStepVajdaMatrix_nStepFib_nat`,
  `Matrix.det_nStepVajdaMatrix_nStepFib`, `Matrix.det_nStepVajdaMatrix_detNStepFib_nat`,
  `Matrix.det_nStepVajdaMatrix_detNStepFib`.
* `arXiv:2201.06269v1`, Section 4, Corollary 3 (`lines 232–243`, Catalan identity):
  `Matrix.nStepCatalanMatrix`, `Matrix.det_nStepCatalanMatrix_nStepFib_nat`,
  `Matrix.det_nStepCatalanMatrix_nStepFib`, `Matrix.det_nStepCatalanMatrix_detNStepFib_nat`,
  `Matrix.det_nStepCatalanMatrix_detNStepFib`.
* `arXiv:2201.06269v1`, Section 4, Example 3, Identity 1 (`lines 246–251`) and Identity 2
  (`lines 253–258`): `Matrix.det_fib_vajda`, `Matrix.det_intFib_vajda`, `Matrix.det_fib_catalan`,
  `Matrix.det_intFib_catalan`, `Matrix.not_det_fib_catalan_paper_sign`.
* `arXiv:2201.06269v1`, Section 4, Example 4, Identity 3 (`lines 264–271`) and Identity 4
  (`lines 273–280`): `Matrix.det_tribonacci_vajda`, `Matrix.det_tribonacci_catalan`,
  `Matrix.not_det_janjicDetFib_three_vajda`, `Matrix.not_det_janjicDetFib_three_catalan`.
-/

public section

namespace Papers.arxiv_2201_06269

namespace Matrix

/-! ### 1. Transpose matrix $B$ and column-reversed matrix $C$ -/

/-- The transpose $B = A^T$ of the $n$-step d'Ocagne matrix `nStepDocagneMatrix f n r s`. -/
def nStepDocagneTransposeMatrix {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) :
    Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.transpose (nStepDocagneMatrix f n r s)

/-- Explicit definition of `Matrix.nStepDocagneTransposeMatrix`. -/
theorem nStepDocagneTransposeMatrix_def {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) :
    nStepDocagneTransposeMatrix f n r s = _root_.Matrix.transpose (nStepDocagneMatrix f n r s) := by
  rfl

@[simp, grind =]
theorem nStepDocagneTransposeMatrix_apply {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ)
    (i j : Fin n) :
    nStepDocagneTransposeMatrix f n r s i j =
      if i.1 + 1 < n then f (r + 1 - (j : ℤ) + (i : ℤ))
      else f (r + (n : ℤ) + s - 1 - (j : ℤ)) := by
  rw [nStepDocagneTransposeMatrix_def, _root_.Matrix.transpose_apply, nStepDocagneMatrix_apply]

/-- Determinant of the transposed d'Ocagne matrix $B$ for `Int.nStepFib` at `r : ℕ` and `s : ℤ`. -/
theorem det_nStepDocagneTransposeMatrix_nStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (s : ℤ) :
    (nStepDocagneTransposeMatrix (Int.nStepFib n) n (r : ℤ) s).det =
      (-1 : ℤ) ^ ((n - 1) * r) * Int.nStepFib n s := by
  rw [nStepDocagneTransposeMatrix_def, _root_.Matrix.det_transpose,
    det_nStepDocagneMatrix_nStepFib_nat hn r s]

/-- Determinant of the transposed d'Ocagne matrix $B$ for `Int.nStepFib` at arbitrary `r s : ℤ`. -/
theorem det_nStepDocagneTransposeMatrix_nStepFib {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    (nStepDocagneTransposeMatrix (Int.nStepFib n) n r s).det =
      ((((n : ℤ) - 1) * r).negOnePow : ℤ) * Int.nStepFib n s := by
  rw [nStepDocagneTransposeMatrix_def, _root_.Matrix.det_transpose,
    det_nStepDocagneMatrix_nStepFib hn r s]

/-- The column-reversed d'Ocagne transpose matrix $C$, obtained from
`nStepDocagneTransposeMatrix f n r s` by reversing column order via `Fin.rev`. -/
def nStepReversedDocagneMatrix {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) :
    Matrix (Fin n) (Fin n) R :=
  (nStepDocagneTransposeMatrix f n r s).submatrix id Fin.rev

/-- Explicit definition of `Matrix.nStepReversedDocagneMatrix`. -/
theorem nStepReversedDocagneMatrix_def {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) :
    nStepReversedDocagneMatrix f n r s =
      (nStepDocagneTransposeMatrix f n r s).submatrix id Fin.rev := by
  rfl

@[simp, grind =]
theorem nStepReversedDocagneMatrix_apply {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ)
    (i j : Fin n) :
    nStepReversedDocagneMatrix f n r s i j =
      if i.1 + 1 < n then f (r - (n : ℤ) + 2 + (i : ℤ) + (j : ℤ))
      else f (r + s + (j : ℤ)) := by
  rw [nStepReversedDocagneMatrix_def, Matrix.submatrix_apply, id_eq,
    nStepDocagneTransposeMatrix_apply]
  have hrev : ((j.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by
    rw [Fin.val_rev]
    have hj : j.1 + 1 ≤ n := j.2
    omega
  rw [hrev]
  split_ifs <;> (congr 1; ring)

private lemma sign_finRevPerm_int (n : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n / 2) := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm
  have hsign :
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
        ∏ y : Fin n, ∏ x ∈ Finset.Iio y, (if σ x < σ y then (1 : ℤ) else -1) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    push_cast
    refine Finset.prod_congr rfl fun y _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs <;> rfl
  have hinner : ∀ y : Fin n,
      (∏ x ∈ Finset.Iio y, (if σ x < σ y then (1 : ℤ) else -1)) = (-1 : ℤ) ^ y.1 := by
    intro y
    have hneg : ∀ x ∈ Finset.Iio y, (if σ x < σ y then (1 : ℤ) else -1) = -1 := by
      intro x hx
      have hxy : x < y := Finset.mem_Iio.mp hx
      have hnot : ¬ σ x < σ y := not_lt_of_gt (Fin.rev_lt_rev.mpr hxy)
      simp [hnot]
    rw [Finset.prod_congr rfl hneg, Finset.prod_const, Fin.card_Iio]
  rw [hsign]
  simp_rw [hinner]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]
  have heven : Even (n * (n - 1) / 2 + n / 2) := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases m with _ | m'
      · simp
      · have hdiv1 : 2 * (m' + 1) * (2 * (m' + 1) - 1) / 2 =
            (m' + 1) * (2 * (m' + 1) - 1) := by
          rw [mul_assoc]
          exact Nat.mul_div_right _ (by positivity)
        have hdiv2 : 2 * (m' + 1) / 2 = m' + 1 := Nat.mul_div_right _ (by positivity)
        rw [hdiv1, hdiv2]
        refine ⟨(m' + 1) * (m' + 1), ?_⟩
        have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [hsub]
        ring
    · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      have hdiv1 : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by
        rw [show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring]
        exact Nat.mul_div_right _ (by positivity)
      have hdiv2 : (2 * m + 1) / 2 = m := by omega
      rw [hsub, hdiv1, hdiv2]
      refine ⟨m * (m + 1), ?_⟩
      ring
  obtain ⟨k, hk⟩ := heven
  have hprod : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n / 2) = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul]
    norm_num
  have hsq : (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℤ) ^ (n * (n - 1) / 2)
        = (-1 : ℤ) ^ (n * (n - 1) / 2) * ((-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2)) := by
          rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n / 2)) * (-1 : ℤ) ^ (n / 2) := by ring
    _ = (-1 : ℤ) ^ (n / 2) := by rw [hprod, one_mul]

/-- Reversing the columns of an $n \times n$ matrix via `Fin.rev` multiplies its determinant by
$(-1)^{\lfloor n/2 \rfloor}$. -/
theorem det_submatrix_finRev {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    (M.submatrix id Fin.rev).det = (-1 : R) ^ (n / 2) * M.det := by
  change (M.submatrix id (Fin.revPerm : Equiv.Perm (Fin n))).det = _
  rw [Matrix.det_permute']
  congr 1
  have hcast := congrArg (Int.castRingHom R) (sign_finRevPerm_int n)
  simpa using hcast

/-- Determinant of the column-reversed d'Ocagne matrix $C$ for `Int.nStepFib` at `r : ℕ` and
`s : ℤ`. -/
theorem det_nStepReversedDocagneMatrix_nStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (s : ℤ) :
    (nStepReversedDocagneMatrix (Int.nStepFib n) n (r : ℤ) s).det =
      (-1 : ℤ) ^ ((n - 1) * r + n / 2) * Int.nStepFib n s := by
  rw [nStepReversedDocagneMatrix_def, det_submatrix_finRev,
    det_nStepDocagneTransposeMatrix_nStepFib_nat hn r s, ← mul_assoc, ← pow_add,
    add_comm (n / 2)]

/-- Determinant of the column-reversed d'Ocagne matrix $C$ for `Int.nStepFib` at arbitrary
`r s : ℤ`. -/
theorem det_nStepReversedDocagneMatrix_nStepFib {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    (nStepReversedDocagneMatrix (Int.nStepFib n) n r s).det =
      ((((n : ℤ) - 1) * r + (n / 2 : ℕ)).negOnePow : ℤ) * Int.nStepFib n s := by
  rw [nStepReversedDocagneMatrix_def, det_submatrix_finRev,
    det_nStepDocagneTransposeMatrix_nStepFib hn r s, Int.negOnePow_add, Units.val_mul,
    Int.coe_negOnePow_natCast]
  ring

/-! ### 2. Vajda identity for $n$-step Fibonacci numbers -/

/-- The $n \times n$ Vajda matrix associated to a bilateral sequence `f : ℤ → R` at parameters
`r p q : ℤ`: rows $0, \dots, n - 2$ have entries `f (r - n + 2 + i + j)` in columns
$0, \dots, n - 2$ and `f (p + r + i)` in column $n - 1$, while row $n - 1$ has entries
`f (q + r + j)` in columns $0, \dots, n - 2$ and `f (p + q + r + n - 2)` in column $n - 1$. -/
def nStepVajdaMatrix {R : Type*} (f : ℤ → R) (n : ℕ) (r p q : ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.1 + 1 < n then
      if j.1 + 1 < n then f (r - (n : ℤ) + 2 + (i : ℤ) + (j : ℤ)) else f (p + r + (i : ℤ))
    else
      if j.1 + 1 < n then f (q + r + (j : ℤ)) else f (p + q + r + (n : ℤ) - 2)

/-- Explicit definition of `Matrix.nStepVajdaMatrix`. -/
theorem nStepVajdaMatrix_def {R : Type*} (f : ℤ → R) (n : ℕ) (r p q : ℤ) :
    nStepVajdaMatrix f n r p q =
      Matrix.of fun (i j : Fin n) ↦
        if i.1 + 1 < n then
          if j.1 + 1 < n then f (r - (n : ℤ) + 2 + (i : ℤ) + (j : ℤ)) else f (p + r + (i : ℤ))
        else
          if j.1 + 1 < n then f (q + r + (j : ℤ)) else f (p + q + r + (n : ℤ) - 2) := by
  rfl

@[simp, grind =]
theorem nStepVajdaMatrix_apply {R : Type*} (f : ℤ → R) (n : ℕ) (r p q : ℤ) (i j : Fin n) :
    nStepVajdaMatrix f n r p q i j =
      if i.1 + 1 < n then
        if j.1 + 1 < n then f (r - (n : ℤ) + 2 + (i : ℤ) + (j : ℤ)) else f (p + r + (i : ℤ))
      else
        if j.1 + 1 < n then f (q + r + (j : ℤ)) else f (p + q + r + (n : ℤ) - 2) := by
  rfl

/-- Top-left $(n - 1) \times (n - 1)$ block entry of `nStepVajdaMatrix`. -/
theorem nStepVajdaMatrix_apply_of_lt_of_lt {R : Type*} (f : ℤ → R) {n : ℕ} (r p q : ℤ)
    {i j : Fin n} (hi : i.1 + 1 < n) (hj : j.1 + 1 < n) :
    nStepVajdaMatrix f n r p q i j = f (r - (n : ℤ) + 2 + (i : ℤ) + (j : ℤ)) := by
  simp [hi, hj]

/-- Top-right column entry of `nStepVajdaMatrix` (`i.1 + 1 < n`, `j.1 + 1 = n`). -/
theorem nStepVajdaMatrix_apply_of_lt_of_eq {R : Type*} (f : ℤ → R) {n : ℕ} (r p q : ℤ)
    {i j : Fin n} (hi : i.1 + 1 < n) (hj : j.1 + 1 = n) :
    nStepVajdaMatrix f n r p q i j = f (p + r + (i : ℤ)) := by
  have hnotj : ¬ j.1 + 1 < n := by omega
  simp [hi, hnotj]

/-- Bottom-left row entry of `nStepVajdaMatrix` (`i.1 + 1 = n`, `j.1 + 1 < n`). -/
theorem nStepVajdaMatrix_apply_of_eq_of_lt {R : Type*} (f : ℤ → R) {n : ℕ} (r p q : ℤ)
    {i j : Fin n} (hi : i.1 + 1 = n) (hj : j.1 + 1 < n) :
    nStepVajdaMatrix f n r p q i j = f (q + r + (j : ℤ)) := by
  have hnoti : ¬ i.1 + 1 < n := by omega
  simp [hnoti, hj]

/-- Bottom-right corner entry of `nStepVajdaMatrix` (`i.1 + 1 = n`, `j.1 + 1 = n`). -/
theorem nStepVajdaMatrix_apply_of_eq_of_eq {R : Type*} (f : ℤ → R) {n : ℕ} (r p q : ℤ)
    {i j : Fin n} (hi : i.1 + 1 = n) (hj : j.1 + 1 = n) :
    nStepVajdaMatrix f n r p q i j = f (p + q + r + (n : ℤ) - 2) := by
  have hnoti : ¬ i.1 + 1 < n := by omega
  have hnotj : ¬ j.1 + 1 < n := by omega
  simp [hnoti, hnotj]

/-- Mapping `nStepVajdaMatrix` entrywise by `g` composes `g` with `f`. -/
@[simp]
theorem nStepVajdaMatrix_map {R S : Type*} (g : R → S) (f : ℤ → R) (n : ℕ) (r p q : ℤ) :
    (nStepVajdaMatrix f n r p q).map g = nStepVajdaMatrix (g ∘ f) n r p q := by
  ext i j
  simp only [Matrix.map_apply, nStepVajdaMatrix_apply, Function.comp_apply]
  split_ifs <;> rfl

private lemma recurrenceBlockMatrix_nStepReversedDocagneMatrix_apply {n k : ℕ} (hn : 0 < n)
    (r q : ℤ) (row : Fin n) (col : Fin (n + k)) :
    recurrenceBlockMatrix k (nStepReversedDocagneMatrix (Int.nStepFib n) n r q) row col =
      if row.1 + 1 < n then Int.nStepFib n (r - (n : ℤ) + 2 + (row : ℤ) + (col : ℤ))
      else Int.nStepFib n (r + q + (col : ℤ)) := by
  suffices ∀ c (hc : c < n + k),
      recurrenceBlockMatrix k (nStepReversedDocagneMatrix (Int.nStepFib n) n r q) row ⟨c, hc⟩ =
        if row.1 + 1 < n then Int.nStepFib n (r - (n : ℤ) + 2 + (row : ℤ) + (c : ℤ))
        else Int.nStepFib n (r + q + (c : ℤ)) from
    this col.1 col.2
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc
    by_cases hcn : c < n
    · rw [recurrenceBlockMatrix_apply_of_lt k _ row ⟨c, hc⟩ hcn, nStepReversedDocagneMatrix_apply]
    · let j : Fin k := ⟨c - n, by omega⟩
      have hcol : (⟨c, hc⟩ : Fin (n + k)) = ⟨n + j.1, by omega⟩ := by
        ext; dsimp [j]; omega
      rw [hcol, recurrenceBlockMatrix_apply_add hn _ row j]
      have hsum :
          (∑ m : Fin n,
            recurrenceBlockMatrix k (nStepReversedDocagneMatrix (Int.nStepFib n) n r q) row
              ⟨j.1 + m.1, by omega⟩) =
            ∑ m : Fin n,
              (if row.1 + 1 < n then
                Int.nStepFib n ((r - (n : ℤ) + 2 + (row : ℤ) + (j.1 : ℤ)) + (m : ℤ))
              else
                Int.nStepFib n ((r + q + (j.1 : ℤ)) + (m : ℤ))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm_lt : j.1 + m.1 < c := by have := m.2; dsimp [j]; omega
        rw [ih (j.1 + m.1) hm_lt (by omega)]
        split_ifs <;> (congr 1; push_cast; ring)
      rw [hsum]
      split_ifs with hrow
      · rw [← Int.nStepFib_add_eq_sum hn]
        congr 1; dsimp [j]; omega
      · rw [← Int.nStepFib_add_eq_sum hn]
        congr 1; dsimp [j]; omega

private lemma det_updateCol_finset_sum_vajda {m ι : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] (M : Matrix m m R) (j : m) (s : Finset ι) (v : ι → m → R) :
    (M.updateCol j (∑ k ∈ s, v k)).det = ∑ k ∈ s, (M.updateCol j (v k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul, zero_mul] using
      Matrix.det_updateCol_smul M j (0 : R) (fun _ ↦ 0)
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Matrix.det_updateCol_add, ih, Finset.sum_insert hat]

private lemma det_nStepVajdaMatrix_add_eq_sum {n : ℕ} (hn : 0 < n) (r p q : ℤ) :
    (nStepVajdaMatrix (Int.nStepFib n) n r (p + n) q).det =
      ∑ k : Fin n, (nStepVajdaMatrix (Int.nStepFib n) n r (p + (k : ℤ)) q).det := by
  let M₀ := nStepVajdaMatrix (Int.nStepFib n) n r 0 q
  let colLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let lastVec : ℤ → Fin n → ℤ := fun t i ↦
    if i.1 + 1 < n then Int.nStepFib n (t + r + (i : ℤ))
    else Int.nStepFib n (t + q + r + (n : ℤ) - 2)
  have hupd : ∀ t : ℤ,
      nStepVajdaMatrix (Int.nStepFib n) n r t q = M₀.updateCol colLast (lastVec t) := by
    intro t
    ext i j
    by_cases hj : j = colLast
    · subst hj
      have heq : colLast.1 + 1 = n := by dsimp [colLast]; omega
      have hnotj : ¬ colLast.1 + 1 < n := by omega
      rw [Matrix.updateCol_self, nStepVajdaMatrix_apply]
      simp [lastVec, hnotj]
    · have hlt : j.1 + 1 < n := by
        have hj_ne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        have := j.2
        omega
      rw [Matrix.updateCol_ne hj, nStepVajdaMatrix_apply]
      change _ = nStepVajdaMatrix (Int.nStepFib n) n r 0 q i j
      rw [nStepVajdaMatrix_apply]
      simp [hlt]
  have hcol_sum : lastVec (p + n) = ∑ k : Fin n, lastVec (p + (k : ℤ)) := by
    ext i
    rw [Finset.sum_apply]
    dsimp only [lastVec]
    split_ifs with hi
    · have hidx : p + (n : ℤ) + r + (i : ℤ) = (p + r + (i : ℤ)) + n := by ring
      rw [hidx, Int.nStepFib_add_eq_sum hn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
    · have hidx : p + (n : ℤ) + q + r + (n : ℤ) - 2 =
          (p + q + r + (n : ℤ) - 2) + n := by ring
      rw [hidx, Int.nStepFib_add_eq_sum hn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
  rw [hupd (p + n), hcol_sum, det_updateCol_finset_sum_vajda]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hupd (p + (k : ℤ))]

private lemma det_nStepVajdaMatrix_nStepFib_pos {n : ℕ} (hn : 0 < n) (r q : ℤ)
    {p : ℕ} (hp : 1 ≤ p) :
    (nStepVajdaMatrix (Int.nStepFib n) n r (p : ℤ) q).det =
      ((((n : ℤ) - 1) * r + (n / 2 : ℕ)).negOnePow : ℤ) * Int.nStepFib n (p : ℤ) *
        Int.nStepFib n q := by
  let C := nStepReversedDocagneMatrix (Int.nStepFib n) n r q
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h1 : nStepVajdaMatrix (Int.nStepFib n) n r 1 q = C := by
      ext i j
      dsimp only [C]
      rw [nStepVajdaMatrix_apply, nStepReversedDocagneMatrix_apply]
      split_ifs with hi hj hj
      · rfl
      · have hj_eq : j.1 + 1 = n := by have := j.2; omega
        congr 1; omega
      · congr 1; ring
      · have hj_eq : j.1 + 1 = n := by have := j.2; omega
        congr 1; omega
    rw [Nat.cast_one, h1, det_nStepReversedDocagneMatrix_nStepFib hn r q, Int.nStepFib_one hn,
      mul_one]
  · have hk : 0 < p - 1 := by omega
    have hsub :
        (recurrenceBlockMatrix (p - 1) C).submatrix id (docagneCols n (p - 1) hn hk) =
          nStepVajdaMatrix (Int.nStepFib n) n r (p : ℤ) q := by
      ext i j
      dsimp only [Matrix.submatrix_apply, id_eq, C]
      rw [recurrenceBlockMatrix_nStepReversedDocagneMatrix_apply hn r q, nStepVajdaMatrix_apply]
      by_cases hj : j.1 + 1 < n
      · have hj' : j.1 < n - 1 := by omega
        have hcol : (docagneCols n (p - 1) hn hk j).1 = j.1 := by
          simp [docagneCols_apply_val, hj']
        rw [hcol]
        split_ifs with hi
        · rfl
        · congr 1; ring
      · have hj' : ¬ j.1 < n - 1 := by omega
        have hcol : (docagneCols n (p - 1) hn hk j).1 = n + (p - 1) - 1 := by
          simp [docagneCols_apply_val, hj']
        rw [hcol]
        split_ifs with hi <;> (congr 1; omega)
    have hdoc := generalized_docagne_identity hn hk C
    rw [recurrenceMinor_def, hsub, janjicDetFib_eq_nStepFib_add_one hn (p - 1),
      det_nStepReversedDocagneMatrix_nStepFib hn r q] at hdoc
    have hp_idx : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
    rw [hp_idx, Int.cast_id] at hdoc
    rw [hdoc]
    ring

/-- Bilateral Vajda identity for $n$-step Fibonacci numbers: for $n > 0$ and all
$r, p, q \in \mathbb{Z}$, the determinant of `nStepVajdaMatrix (Int.nStepFib n) n r p q` equals
$(-1)^{(n - 1)r + \lfloor n/2 \rfloor} \cdot F^{(n)}_p \cdot F^{(n)}_q$. -/
theorem det_nStepVajdaMatrix_nStepFib {n : ℕ} (hn : 0 < n) (r p q : ℤ) :
    (nStepVajdaMatrix (Int.nStepFib n) n r p q).det =
      ((((n : ℤ) - 1) * r + (n / 2 : ℕ)).negOnePow : ℤ) * Int.nStepFib n p *
        Int.nStepFib n q := by
  let c : ℤ := ((((n : ℤ) - 1) * r + (n / 2 : ℕ)).negOnePow : ℤ)
  change _ = c * Int.nStepFib n p * Int.nStepFib n q
  by_cases hp : 1 ≤ p
  · have hcast : p = ((p.toNat : ℕ) : ℤ) := by omega
    rw [hcast]
    exact det_nStepVajdaMatrix_nStepFib_pos hn r q (by omega)
  · suffices ∀ t : ℕ,
        (nStepVajdaMatrix (Int.nStepFib n) n r (1 - (t : ℤ)) q).det =
          c * Int.nStepFib n (1 - (t : ℤ)) * Int.nStepFib n q by
      have ht : p = 1 - (((1 - p).toNat : ℕ) : ℤ) := by omega
      rw [ht]
      exact this (1 - p).toNat
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa [c] using det_nStepVajdaMatrix_nStepFib_pos hn r q le_rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        let p₀ : ℤ := 1 - (t : ℤ)
        have hrecL := det_nStepVajdaMatrix_add_eq_sum (Nat.succ_pos m) r p₀ q
        have hrecR := Int.nStepFib_add_eq_sum (Nat.succ_pos m) p₀
        rw [Fin.sum_univ_succ] at hrecL hrecR
        have hval : ∀ x : ℤ, 1 - (t : ℤ) < x →
            (nStepVajdaMatrix (Int.nStepFib (m + 1)) (m + 1) r x q).det =
              c * Int.nStepFib (m + 1) x * Int.nStepFib (m + 1) q := by
          intro x hx
          by_cases hx1 : 1 ≤ x
          · have hxc : x = ((x.toNat : ℕ) : ℤ) := by omega
            rw [hxc]
            exact det_nStepVajdaMatrix_nStepFib_pos (Nat.succ_pos m) r q (by omega)
          · have hxt : x = 1 - (((1 - x).toNat : ℕ) : ℤ) := by omega
            have hlt : (1 - x).toNat < t := by omega
            rw [hxt]
            exact ih (1 - x).toNat hlt
        have htop := hval (p₀ + ((m + 1 : ℕ) : ℤ)) (by dsimp [p₀]; omega)
        have hrest :
            (∑ i : Fin m,
              (nStepVajdaMatrix (Int.nStepFib (m + 1)) (m + 1) r (p₀ + (i.succ : ℤ)) q).det) =
              c * (∑ i : Fin m, Int.nStepFib (m + 1) (p₀ + (i.succ : ℤ))) *
                Int.nStepFib (m + 1) q := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ hval _ ?_
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          dsimp [p₀]
          omega
        simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hrecL hrecR
        rw [htop, hrest, hrecR] at hrecL
        linarith

/-- Vajda identity for $n$-step Fibonacci numbers at natural index `r : ℕ` and integer shifts
`p q : ℤ`: for $n > 0$, the determinant equals
$(-1)^{(n - 1)r + \lfloor n/2 \rfloor} \cdot F^{(n)}_p \cdot F^{(n)}_q$. -/
theorem det_nStepVajdaMatrix_nStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (p q : ℤ) :
    (nStepVajdaMatrix (Int.nStepFib n) n (r : ℤ) p q).det =
      (-1 : ℤ) ^ ((n - 1) * r + n / 2) * Int.nStepFib n p * Int.nStepFib n q := by
  rw [det_nStepVajdaMatrix_nStepFib hn (r : ℤ) p q]
  congr 2
  have hcast : (((n : ℤ) - 1) * (r : ℤ) + (n / 2 : ℕ)) =
      (((n - 1) * r + n / 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [hcast, Int.coe_negOnePow_natCast]

private lemma nStepVajdaMatrix_detNStepFib_eq (n : ℕ) (r p q : ℤ) :
    nStepVajdaMatrix (Int.detNStepFib n) n r p q =
      nStepVajdaMatrix (Int.nStepFib n) n (r + 1) p q := by
  ext i j
  simp only [nStepVajdaMatrix_apply, Int.detNStepFib_eq_nStepFib_add_one]
  split_ifs <;> (congr 1; ring)

/-- Shifted Vajda identity for `Int.detNStepFib` at `r : ℕ` and `p q : ℤ`. -/
theorem det_nStepVajdaMatrix_detNStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (p q : ℤ) :
    (nStepVajdaMatrix (Int.detNStepFib n) n (r : ℤ) p q).det =
      (-1 : ℤ) ^ ((n - 1) * (r + 1) + n / 2) * Int.detNStepFib n (p - 1) *
        Int.detNStepFib n (q - 1) := by
  rw [nStepVajdaMatrix_detNStepFib_eq, ← Nat.cast_add_one,
    det_nStepVajdaMatrix_nStepFib_nat hn (r + 1) p q, Int.detNStepFib_eq_nStepFib_add_one,
    Int.detNStepFib_eq_nStepFib_add_one, sub_add_cancel, sub_add_cancel]

/-- Shifted bilateral Vajda identity for `Int.detNStepFib` at `r p q : ℤ`. -/
theorem det_nStepVajdaMatrix_detNStepFib {n : ℕ} (hn : 0 < n) (r p q : ℤ) :
    (nStepVajdaMatrix (Int.detNStepFib n) n r p q).det =
      ((((n : ℤ) - 1) * (r + 1) + (n / 2 : ℕ)).negOnePow : ℤ) * Int.detNStepFib n (p - 1) *
        Int.detNStepFib n (q - 1) := by
  rw [nStepVajdaMatrix_detNStepFib_eq, det_nStepVajdaMatrix_nStepFib hn (r + 1) p q,
    Int.detNStepFib_eq_nStepFib_add_one, Int.detNStepFib_eq_nStepFib_add_one, sub_add_cancel,
    sub_add_cancel]

/-- Counterexample at $n = 2$, $r = 2$, $p = 2$, $q = 2$: evaluating the $2 \times 2$ Vajda matrix
on `janjicDetFib 2` (`janjicDetFib 2 2 = 2`, `janjicDetFib 2 4 = 5`, `janjicDetFib 2 6 = 13`)
gives determinant `1` rather than the unshifted product `(-1) ^ 3 * 2 * 2 = -4`. -/
theorem not_det_nStepVajdaMatrix_janjicDetFib :
    (Matrix.of ![![janjicDetFib 2 2, janjicDetFib 2 4],
      ![janjicDetFib 2 4, janjicDetFib 2 6]]).det ≠
      (-1 : ℤ) ^ ((2 - 1) * 2 + 2 / 2) * janjicDetFib 2 2 * janjicDetFib 2 2 := by
  have h2 : janjicDetFib 2 2 = 2 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 3).trans (by decide)
  have h4 : janjicDetFib 2 4 = 5 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 5).trans (by decide)
  have h6 : janjicDetFib 2 6 = 13 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 7).trans (by decide)
  rw [Matrix.det_fin_two_of, h2, h4, h6]
  norm_num

/-- Counterexample showing that `nStepVajdaMatrix (Int.detNStepFib 2) 2 2 2 2` has determinant `1`
rather than the unshifted value `(-1) ^ ((2 - 1) * 2 + 2 / 2) * 2 * 2 = -4`. -/
theorem not_det_nStepVajdaMatrix_detNStepFib_paper :
    (nStepVajdaMatrix (Int.detNStepFib 2) 2 2 2 2).det ≠
      (-1 : ℤ) ^ ((2 - 1) * 2 + 2 / 2) * Int.detNStepFib 2 2 * Int.detNStepFib 2 2 := by
  have hd := det_nStepVajdaMatrix_detNStepFib_nat (by decide : 0 < 2) 2 2 2
  have h1 : Int.detNStepFib 2 1 = 1 := Int.detNStepFib_one (by decide)
  have h2 : Int.detNStepFib 2 (2 : ℕ) = 2 :=
    Int.detNStepFib_eq_two_pow (by decide) (by decide) (by decide)
  norm_num [h1] at hd
  norm_num at h2
  rw [hd, h2]
  norm_num

/-! ### 3. Catalan identity for $n$-step Fibonacci numbers -/

/-- The $n \times n$ Catalan matrix associated to `f : ℤ → R` at parameters `r p : ℤ`, obtained as
the diagonal specialization `q = p` of `nStepVajdaMatrix f n r p p`. -/
def nStepCatalanMatrix {R : Type*} (f : ℤ → R) (n : ℕ) (r p : ℤ) : Matrix (Fin n) (Fin n) R :=
  nStepVajdaMatrix f n r p p

/-- Explicit definition of `Matrix.nStepCatalanMatrix` as `nStepVajdaMatrix f n r p p`. -/
theorem nStepCatalanMatrix_def {R : Type*} (f : ℤ → R) (n : ℕ) (r p : ℤ) :
    nStepCatalanMatrix f n r p = nStepVajdaMatrix f n r p p := by
  rfl

@[simp, grind =]
theorem nStepCatalanMatrix_apply {R : Type*} (f : ℤ → R) (n : ℕ) (r p : ℤ) (i j : Fin n) :
    nStepCatalanMatrix f n r p i j =
      if i.1 + 1 < n then
        if j.1 + 1 < n then f (r - (n : ℤ) + 2 + (i : ℤ) + (j : ℤ)) else f (p + r + (i : ℤ))
      else
        if j.1 + 1 < n then f (p + r + (j : ℤ)) else f (2 * p + r + (n : ℤ) - 2) := by
  rw [nStepCatalanMatrix_def, nStepVajdaMatrix_apply]
  split_ifs <;> try rfl
  congr 1
  ring

/-- Mapping `nStepCatalanMatrix` entrywise by `g` composes `g` with `f`. -/
@[simp]
theorem nStepCatalanMatrix_map {R S : Type*} (g : R → S) (f : ℤ → R) (n : ℕ) (r p : ℤ) :
    (nStepCatalanMatrix f n r p).map g = nStepCatalanMatrix (g ∘ f) n r p := by
  rw [nStepCatalanMatrix_def, nStepCatalanMatrix_def, nStepVajdaMatrix_map]

/-- Catalan identity for $n$-step Fibonacci numbers at `r : ℕ` and `p : ℤ`. -/
theorem det_nStepCatalanMatrix_nStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (p : ℤ) :
    (nStepCatalanMatrix (Int.nStepFib n) n (r : ℤ) p).det =
      (-1 : ℤ) ^ ((n - 1) * r + n / 2) * (Int.nStepFib n p) ^ 2 := by
  rw [nStepCatalanMatrix_def, det_nStepVajdaMatrix_nStepFib_nat hn r p p]
  ring

/-- Bilateral Catalan identity for $n$-step Fibonacci numbers at arbitrary `r p : ℤ`. -/
theorem det_nStepCatalanMatrix_nStepFib {n : ℕ} (hn : 0 < n) (r p : ℤ) :
    (nStepCatalanMatrix (Int.nStepFib n) n r p).det =
      ((((n : ℤ) - 1) * r + (n / 2 : ℕ)).negOnePow : ℤ) * (Int.nStepFib n p) ^ 2 := by
  rw [nStepCatalanMatrix_def, det_nStepVajdaMatrix_nStepFib hn r p p]
  ring

/-- Shifted Catalan identity for `Int.detNStepFib` at `r : ℕ` and `p : ℤ`. -/
theorem det_nStepCatalanMatrix_detNStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (p : ℤ) :
    (nStepCatalanMatrix (Int.detNStepFib n) n (r : ℤ) p).det =
      (-1 : ℤ) ^ ((n - 1) * (r + 1) + n / 2) * (Int.detNStepFib n (p - 1)) ^ 2 := by
  rw [nStepCatalanMatrix_def, det_nStepVajdaMatrix_detNStepFib_nat hn r p p]
  ring

/-- Shifted bilateral Catalan identity for `Int.detNStepFib` at arbitrary `r p : ℤ`. -/
theorem det_nStepCatalanMatrix_detNStepFib {n : ℕ} (hn : 0 < n) (r p : ℤ) :
    (nStepCatalanMatrix (Int.detNStepFib n) n r p).det =
      ((((n : ℤ) - 1) * (r + 1) + (n / 2 : ℕ)).negOnePow : ℤ) *
        (Int.detNStepFib n (p - 1)) ^ 2 := by
  rw [nStepCatalanMatrix_def, det_nStepVajdaMatrix_detNStepFib hn r p p]
  ring

/-- Counterexample showing that `nStepCatalanMatrix (Int.detNStepFib 2) 2 2 2` has determinant `1`
rather than the unshifted value `(-1) ^ ((2 - 1) * 2 + 2 / 2) * 2 ^ 2 = -4`. -/
theorem not_det_nStepCatalanMatrix_detNStepFib_paper :
    (nStepCatalanMatrix (Int.detNStepFib 2) 2 2 2).det ≠
      (-1 : ℤ) ^ ((2 - 1) * 2 + 2 / 2) * (Int.detNStepFib 2 2) ^ 2 := by
  rw [nStepCatalanMatrix_def, sq, ← mul_assoc]
  exact not_det_nStepVajdaMatrix_detNStepFib_paper

/-- Counterexample for the typographical unbound subscript `s ≠ n` in entry `(n, n - 1)` of the
Catalan matrix: for $n = 3, r = 2, p = 2, s = 4$, replacing `Int.nStepFib 3 5` (`r + p + n - 2`)
with `Int.nStepFib 3 6` (`r + p + s - 2`) yields determinant `-19` instead of `-1`. -/
theorem not_det_nStepCatalanMatrix_unbound_s :
    (Matrix.of ![![Int.nStepFib 3 1, Int.nStepFib 3 2, Int.nStepFib 3 4],
      ![Int.nStepFib 3 2, Int.nStepFib 3 3, Int.nStepFib 3 5],
      ![Int.nStepFib 3 4, Int.nStepFib 3 6, Int.nStepFib 3 7]]).det ≠
      (-1 : ℤ) ^ ((3 - 1) * 2 + 3 / 2) * (Int.nStepFib 3 2) ^ 2 := by
  simp_rw [Int.nStepFib_three_eq_tribonacci]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
    Int.tribonacci_one, Int.tribonacci_two,
    Int.tribonacci_three, Int.tribonacci_four, Int.tribonacci_five, Int.tribonacci_six,
    Int.tribonacci_seven]
  norm_num

/-! ### 4. Fibonacci Vajda and Catalan identities -/

/-- Bilateral Vajda identity for Fibonacci numbers `Int.intFib`:
$\det \begin{pmatrix} F_r & F_{p+r} \\ F_{r+q} & F_{p+r+q} \end{pmatrix} = (-1)^{r+1} F_p F_q$ for
all $r, p, q \in \mathbb{Z}$. -/
theorem det_intFib_vajda (r p q : ℤ) :
    (Matrix.of ![![Int.intFib r, Int.intFib (p + r)],
      ![Int.intFib (r + q), Int.intFib (p + r + q)]]).det =
      ((r + 1).negOnePow : ℤ) * Int.intFib p * Int.intFib q := by
  have hmat :
      Matrix.of ![![Int.intFib r, Int.intFib (p + r)],
        ![Int.intFib (r + q), Int.intFib (p + r + q)]] =
        nStepVajdaMatrix (Int.nStepFib 2) 2 r p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one,
        nStepVajdaMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.reduceAdd, (by decide : 1 < 2), lt_self_iff_false, ↓reduceIte,
        Int.intFib_def] <;>
      congr 1 <;> ring
  rw [hmat, det_nStepVajdaMatrix_nStepFib (by decide : 0 < 2) r p q, Int.nStepFib_two_eq_intFib,
    Int.nStepFib_two_eq_intFib]
  have hexp : (((2 : ℕ) : ℤ) - 1) * r + ((2 / 2 : ℕ) : ℤ) = r + 1 := by norm_num
  rw [hexp]

/-- Vajda identity for natural-indexed Fibonacci numbers `Nat.fib` at `r p q : ℕ`. -/
theorem det_fib_vajda (r p q : ℕ) :
    (Matrix.of ![![(Nat.fib r : ℤ), (Nat.fib (p + r) : ℤ)],
      ![(Nat.fib (r + q) : ℤ), (Nat.fib (p + r + q) : ℤ)]]).det =
      (-1 : ℤ) ^ (r + 1) * (Nat.fib p : ℤ) * (Nat.fib q : ℤ) := by
  simp_rw [← Int.intFib_natCast]
  have hmat :
      Matrix.of ![![Int.intFib (r : ℤ), Int.intFib ((p + r : ℕ) : ℤ)],
        ![Int.intFib ((r + q : ℕ) : ℤ), Int.intFib ((p + r + q : ℕ) : ℤ)]] =
        Matrix.of ![![Int.intFib (r : ℤ), Int.intFib ((p : ℤ) + (r : ℤ))],
          ![Int.intFib ((r : ℤ) + (q : ℤ)), Int.intFib ((p : ℤ) + (r : ℤ) + (q : ℤ))]] := by
    push_cast
    rfl
  have hexp : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hmat, det_intFib_vajda (r : ℤ) (p : ℤ) (q : ℤ), hexp, Int.coe_negOnePow_natCast]

/-- Bilateral Catalan identity for Fibonacci numbers `Int.intFib`:
$\det \begin{pmatrix} F_{r-p} & F_r \\ F_r & F_{p+r} \end{pmatrix} = (-1)^{r-p+1} F_p^2$ for all
$r, p \in \mathbb{Z}$. -/
theorem det_intFib_catalan (r p : ℤ) :
    (Matrix.of ![![Int.intFib (r - p), Int.intFib r],
      ![Int.intFib r, Int.intFib (p + r)]]).det =
      ((r - p + 1).negOnePow : ℤ) * (Int.intFib p) ^ 2 := by
  have hmat :
      Matrix.of ![![Int.intFib (r - p), Int.intFib r],
        ![Int.intFib r, Int.intFib (p + r)]] =
        Matrix.of ![![Int.intFib (r - p), Int.intFib (p + (r - p))],
          ![Int.intFib ((r - p) + p), Int.intFib (p + (r - p) + p)]] := by
    congr 2 <;> ring_nf
  rw [hmat, det_intFib_vajda (r - p) p p]
  ring

/-- Catalan identity for natural-indexed Fibonacci numbers `Nat.fib` when `p ≤ r`:
$\det \begin{pmatrix} F_{r-p} & F_r \\ F_r & F_{p+r} \end{pmatrix} = (-1)^{r-p+1} F_p^2$. -/
theorem det_fib_catalan {r p : ℕ} (hpr : p ≤ r) :
    (Matrix.of ![![(Nat.fib (r - p) : ℤ), (Nat.fib r : ℤ)],
      ![(Nat.fib r : ℤ), (Nat.fib (p + r) : ℤ)]]).det =
      (-1 : ℤ) ^ (r - p + 1) * (Nat.fib p : ℤ) ^ 2 := by
  simp_rw [← Int.intFib_natCast]
  have hmat :
      Matrix.of ![![Int.intFib ((r - p : ℕ) : ℤ), Int.intFib (r : ℤ)],
        ![Int.intFib (r : ℤ), Int.intFib ((p + r : ℕ) : ℤ)]] =
        Matrix.of ![![Int.intFib ((r : ℤ) - (p : ℤ)), Int.intFib (r : ℤ)],
          ![Int.intFib (r : ℤ), Int.intFib ((p : ℤ) + (r : ℤ))]] := by
    rw [Nat.cast_sub hpr, Nat.cast_add]
  have hexp : (r : ℤ) - (p : ℤ) + 1 = ((r - p + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hpr, Nat.cast_one]
  rw [hmat, det_intFib_catalan (r : ℤ) (p : ℤ), hexp, Int.coe_negOnePow_natCast]

/-- Counterexample showing that at $r = 3, p = 1$, $F_2 F_4 - F_3^2 = -1$, refuting the unshifted
sign $(-1)^{r - p} F_p^2 = 1$ in favor of $(-1)^{r - p + 1} F_p^2 = -1$. -/
theorem not_det_fib_catalan_paper_sign :
    (Matrix.of ![![(Nat.fib (3 - 1) : ℤ), (Nat.fib 3 : ℤ)],
      ![(Nat.fib 3 : ℤ), (Nat.fib (1 + 3) : ℤ)]]).det ≠
      (-1 : ℤ) ^ (3 - 1) * (Nat.fib 1 : ℤ) ^ 2 := by
  rw [Matrix.det_fin_two_of]
  decide

/-! ### 5. Tribonacci Vajda and Catalan identities -/

/-- Bilateral Vajda identity for Tribonacci numbers `Int.tribonacci`: for all
$r, p, q \in \mathbb{Z}$, the $3 \times 3$ Tribonacci Vajda determinant equals
$- (T_p \cdot T_q)$. -/
theorem det_tribonacci_vajda (r p q : ℤ) :
    (Matrix.of ![![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (p + r)],
      ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (p + r + 1)],
      ![Int.tribonacci (r + q), Int.tribonacci (r + q + 1),
        Int.tribonacci (p + r + q + 1)]]).det =
      -(Int.tribonacci p * Int.tribonacci q) := by
  have hmat :
      Matrix.of ![![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (p + r)],
        ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (p + r + 1)],
        ![Int.tribonacci (r + q), Int.tribonacci (r + q + 1),
          Int.tribonacci (p + r + q + 1)]] =
        nStepVajdaMatrix (Int.nStepFib 3) 3 r p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
        nStepVajdaMatrix_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, (by decide : 1 < 3),
        (by decide : 2 < 3), lt_self_iff_false, ↓reduceIte, Int.tribonacci_def] <;>
      congr 1 <;> ring
  rw [hmat, det_nStepVajdaMatrix_nStepFib (by decide : 0 < 3) r p q,
    Int.nStepFib_three_eq_tribonacci, Int.nStepFib_three_eq_tribonacci]
  have hexp : (((3 : ℕ) : ℤ) - 1) * r + ((3 / 2 : ℕ) : ℤ) = 2 * r + 1 := by norm_num
  rw [hexp, Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one]
  ring

/-- Bilateral Catalan identity for Tribonacci numbers `Int.tribonacci`: for all
$r, p \in \mathbb{Z}$, the $3 \times 3$ Tribonacci Catalan determinant equals $- T_p^2$. -/
theorem det_tribonacci_catalan (r p : ℤ) :
    (Matrix.of ![![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (p + r)],
      ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (p + r + 1)],
      ![Int.tribonacci (r + p), Int.tribonacci (r + p + 1),
        Int.tribonacci (2 * p + r + 1)]]).det =
      -(Int.tribonacci p) ^ 2 := by
  have hidx : 2 * p + r + 1 = p + r + p + 1 := by ring
  rw [hidx, det_tribonacci_vajda r p p, sq]

/-- Counterexample showing that under the unshifted sequence `janjicDetFib 3` (`1, 2, 4, 7, 13, …`)
at $r = 2, p = 2, q = 2$, the $3 \times 3$ Tribonacci Vajda determinant is `-1` rather than
`- (2 * 2) = -4`. -/
theorem not_det_janjicDetFib_three_vajda :
    (Matrix.of ![![janjicDetFib 3 1, janjicDetFib 3 2, janjicDetFib 3 4],
      ![janjicDetFib 3 2, janjicDetFib 3 3, janjicDetFib 3 5],
      ![janjicDetFib 3 4, janjicDetFib 3 5, janjicDetFib 3 7]]).det ≠
      -(janjicDetFib 3 2 * janjicDetFib 3 2) := by
  have hj : ∀ k : ℕ, janjicDetFib 3 k = Int.tribonacci ((k : ℤ) + 1) := fun k ↦ by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_three_eq_tribonacci]
  have h8 : Int.tribonacci 8 = 44 := by
    simpa using Int.tribonacci_add_three 5
  simp_rw [hj]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
    Nat.cast_one, Nat.cast_ofNat,
    Int.reduceAdd, Int.tribonacci_two, Int.tribonacci_three, Int.tribonacci_four,
    Int.tribonacci_five, Int.tribonacci_six, h8]
  norm_num

/-- Counterexample showing that under the unshifted sequence `janjicDetFib 3` (`1, 2, 4, 7, 13, …`)
at $r = 2, p = 2$, the $3 \times 3$ Tribonacci Catalan determinant is `-1` rather than
`- 2 ^ 2 = -4`. -/
theorem not_det_janjicDetFib_three_catalan :
    (Matrix.of ![![janjicDetFib 3 1, janjicDetFib 3 2, janjicDetFib 3 4],
      ![janjicDetFib 3 2, janjicDetFib 3 3, janjicDetFib 3 5],
      ![janjicDetFib 3 4, janjicDetFib 3 5, janjicDetFib 3 7]]).det ≠
      -(janjicDetFib 3 2) ^ 2 := by
  rw [sq]
  exact not_det_janjicDetFib_three_vajda

end Matrix

end Papers.arxiv_2201_06269
