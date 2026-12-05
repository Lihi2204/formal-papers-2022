module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Milan Janjić, "Cassini, d'Ocagne, and Vajda
identities for n-step Fibonacci numbers", arXiv:2201.06269 (v1), https://arxiv.org/abs/2201.06269.
Original paper copyright (c) 2022 Milan Janjić, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Ring.NegOnePow
public import Papers.arxiv_2201_06269.NStepFibonacci
public import Papers.arxiv_2201_06269.RecurrenceMinor

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Cassini and d'Ocagne Identities for $n$-Step Fibonacci Numbers

This module formalizes Sections 2 and 3 of Milan Janjić, *Cassini, d'Ocagne, and Vajda identities
for $n$-step Fibonacci numbers* (`arXiv:2201.06269v1`), under standard Lean axioms, together with
the exact bridge between Section 1's determinant sequence `Matrix.janjicDetFib` and the bilateral
`ℤ`-indexed sequences `Int.detNStepFib` and `Int.nStepFib`.

In Section 2, we construct the unit-determinant upper-triangular seed matrix
`Matrix.nStepSeedMatrix` with entries $F^{(n)}_{j - i + 1}$ on and above the main diagonal,
identify all columns of its extended recurrence block matrix $A_{n+r}$ with shifted values of
`Int.nStepFib`, and deduce the $n$-step Cassini determinant identity (`\label{cas}`) for `r : ℕ`
directly from Section 1's minor factorization (`Matrix.recurrenceMinor_of_disjoint_eq`), extending
it to all `r : ℤ` via the companion column-shift matrix and specializing to Fibonacci (`Nat.fib`,
`Int.intFib`) and Tribonacci (`Int.tribonacci`) numbers.

In Section 3, we define the $n$-step d'Ocagne matrix `Matrix.nStepDocagneMatrix` (`\label{okag}`),
derive the $n$-step d'Ocagne identity for `s ≥ 2` directly from Section 1's generalized d'Ocagne
identity (`Matrix.generalized_docagne_identity`) applied to the Cassini matrix, extend it to all
`s : ℤ` via multilinearity of the determinant in the final column, and specialize to Fibonacci and
Tribonacci numbers.

## Main declarations

* `Matrix.janjicDetFib_eq_detNStepFib`, `Matrix.janjicDetFib_eq_nStepFib_add_one`: bridge between
  `Matrix.janjicDetFib`, `Int.detNStepFib`, and `Int.nStepFib`.
* `Matrix.nStepSeedMatrix`, `Matrix.nStepSeedMatrix_apply_eq_nStepFib`,
  `Matrix.det_nStepSeedMatrix`, `Matrix.recurrenceBlockMatrix_nStepSeedMatrix_apply`: the Section 2
  upper-triangular seed matrix and its extended recurrence block columns.
* `Matrix.nStepCassiniMatrix`, `Matrix.det_nStepCassiniMatrix_nStepFib_nat`,
  `Matrix.det_nStepCassiniMatrix_nStepFib`, `Matrix.det_nStepCassiniMatrix_detNStepFib_nat`,
  `Matrix.det_nStepCassiniMatrix_detNStepFib`,
  `Matrix.not_det_nStepCassiniMatrix_janjicDetFib`,
  `Matrix.not_det_nStepCassiniMatrix_detNStepFib_paper`: the $n$-step Cassini matrix, bilateral and
  natural-indexed Cassini identities, shifted determinant-sequence versions, and $n = 2, r = 2$
  counterexamples for the unshifted determinant sequence.
* `Matrix.det_fib_cassini`, `Matrix.det_intFib_cassini`, `Matrix.det_tribonacci_cassini`:
  Fibonacci and Tribonacci Cassini identities.
* `Matrix.nStepDocagneMatrix`, `Matrix.det_nStepDocagneMatrix_nStepFib_nat`,
  `Matrix.det_nStepDocagneMatrix_nStepFib`, `Matrix.det_nStepDocagneMatrix_detNStepFib_nat`,
  `Matrix.det_nStepDocagneMatrix_detNStepFib`,
  `Matrix.not_det_nStepDocagneMatrix_janjicDetFib`,
  `Matrix.not_det_nStepDocagneMatrix_detNStepFib_paper`: the $n$-step d'Ocagne matrix, bilateral
  and natural-indexed d'Ocagne identities, shifted determinant-sequence versions, and
  $n = r = s = 2$ counterexamples for the unshifted determinant sequence.
* `Matrix.det_fib_docagne`, `Matrix.det_intFib_docagne`, `Matrix.det_tribonacci_docagne`:
  Fibonacci and Tribonacci d'Ocagne identities.

## Source correspondence

* `arXiv:2201.06269v1`, Section 1 to Sections 2–3 sequence bridge (`lines 84–93` vs `112–190`):
  `Matrix.janjicDetFib_eq_detNStepFib`, `Matrix.janjicDetFib_eq_nStepFib_add_one`.
* `arXiv:2201.06269v1`, Section 2, seed matrix $A$ and $\det A = 1$ (`lines 112–123`):
  `Matrix.nStepSeedMatrix`, `Matrix.det_nStepSeedMatrix`,
  `Matrix.recurrenceBlockMatrix_nStepSeedMatrix_apply`.
* `arXiv:2201.06269v1`, Section 2, Proposition 4 (`\label{cas}`, `lines 124–136`):
  `Matrix.nStepCassiniMatrix`, `Matrix.det_nStepCassiniMatrix_nStepFib_nat`,
  `Matrix.det_nStepCassiniMatrix_nStepFib`, `Matrix.det_nStepCassiniMatrix_detNStepFib_nat`,
  `Matrix.det_nStepCassiniMatrix_detNStepFib`.
* `arXiv:2201.06269v1`, Section 2, Corollary 1 (`lines 137–144`) and Corollary 2 (`lines 145–153`):
  `Matrix.det_fib_cassini`, `Matrix.det_intFib_cassini`, `Matrix.det_tribonacci_cassini`.
* `arXiv:2201.06269v1`, Section 3, Proposition 5 (`\label{okag}`, `lines 154–173`):
  `Matrix.nStepDocagneMatrix`, `Matrix.det_nStepDocagneMatrix_nStepFib_nat`,
  `Matrix.det_nStepDocagneMatrix_nStepFib`, `Matrix.det_nStepDocagneMatrix_detNStepFib_nat`,
  `Matrix.det_nStepDocagneMatrix_detNStepFib`.
* `arXiv:2201.06269v1`, Section 3, Example 1 (`lines 174–181`) and Example 2 (`lines 182–190`):
  `Matrix.det_fib_docagne`, `Matrix.det_intFib_docagne`, `Matrix.det_tribonacci_docagne`.
-/

public section

namespace Papers.arxiv_2201_06269

namespace Matrix

/-! ### 1. Bridge between `janjicDetFib`, `Int.detNStepFib`, and `Int.nStepFib` -/

/-- For $n > 0$ and every $r \in \mathbb{N}$, the determinant sequence `janjicDetFib n r`
coincides with `Int.detNStepFib n r`. -/
theorem janjicDetFib_eq_detNStepFib {n : ℕ} (hn : 0 < n) (r : ℕ) :
    janjicDetFib n r = Int.detNStepFib n (r : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [janjicDetFib_zero hn, Nat.cast_zero, Int.detNStepFib_zero hn]
  · exact Int.eq_detNStepFib_of_two_pow_of_rec hn (janjicDetFib n)
      (fun k hk1 hkn ↦ janjicDetFib_eq_two_pow hn hk1 hkn)
      (fun k hnk ↦ janjicDetFib_recurrence hn hnk) hr

/-- For $n > 0$ and every $r \in \mathbb{N}$, `janjicDetFib n r` equals the shifted standard
$n$-step Fibonacci number `Int.nStepFib n (r + 1)`. -/
theorem janjicDetFib_eq_nStepFib_add_one {n : ℕ} (hn : 0 < n) (r : ℕ) :
    janjicDetFib n r = Int.nStepFib n ((r : ℤ) + 1) := by
  rw [janjicDetFib_eq_detNStepFib hn r, Int.detNStepFib_eq_nStepFib_add_one]

/-! ### 2. Seed matrix and Cassini identity for $n$-step Fibonacci numbers -/

/-- The $n \times n$ upper-triangular seed matrix with entry `Int.nStepFib n (j - i + 1)` for
`i ≤ j` and `0` strictly below the main diagonal. -/
def nStepSeedMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i ≤ j then Int.nStepFib n ((j : ℤ) - (i : ℤ) + 1) else 0

/-- Explicit definition of `Matrix.nStepSeedMatrix`. -/
theorem nStepSeedMatrix_def (n : ℕ) :
    nStepSeedMatrix n =
      Matrix.of fun (i j : Fin n) ↦
        if i ≤ j then Int.nStepFib n ((j : ℤ) - (i : ℤ) + 1) else 0 := by
  rfl

@[simp, grind =]
theorem nStepSeedMatrix_apply (n : ℕ) (i j : Fin n) :
    nStepSeedMatrix n i j =
      if i ≤ j then Int.nStepFib n ((j : ℤ) - (i : ℤ) + 1) else 0 := by
  rfl

/-- Because `Int.nStepFib n` vanishes on `2 - n ≤ k ≤ 0`, every entry `(i, j)` of
`nStepSeedMatrix n` (above, on, and below the diagonal) equals `Int.nStepFib n (j - i + 1)`. -/
theorem nStepSeedMatrix_apply_eq_nStepFib {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    nStepSeedMatrix n i j = Int.nStepFib n ((j : ℤ) - (i : ℤ) + 1) := by
  rw [nStepSeedMatrix_apply]
  split_ifs with hij
  · rfl
  · have hlt : j.1 < i.1 := Fin.lt_def.mp (lt_of_not_ge hij)
    have hi_lt := i.2
    symm
    exact Int.nStepFib_eq_zero_of_init hn (by omega) (by omega)

/-- The upper-triangular seed matrix `nStepSeedMatrix n` has unit diagonal and determinant `1`. -/
@[simp]
theorem det_nStepSeedMatrix (n : ℕ) : (nStepSeedMatrix n).det = 1 := by
  have htri : (nStepSeedMatrix n).IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    simp [not_le_of_gt hji']
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hn : 0 < n := Nat.zero_lt_of_lt i.2
  simp [Int.nStepFib_one hn]

/-- The $n \times n$ Cassini matrix associated to a bilateral sequence `f : ℤ → R` at index
`r : ℤ`, with `(i, j)`-entry `f (r + 1 - i + j)`. -/
def nStepCassiniMatrix {R : Type*} (f : ℤ → R) (n : ℕ) (r : ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ f (r + 1 - (i : ℤ) + (j : ℤ))

/-- Explicit definition of `Matrix.nStepCassiniMatrix`. -/
theorem nStepCassiniMatrix_def {R : Type*} (f : ℤ → R) (n : ℕ) (r : ℤ) :
    nStepCassiniMatrix f n r =
      Matrix.of fun (i j : Fin n) ↦ f (r + 1 - (i : ℤ) + (j : ℤ)) := by
  rfl

@[simp, grind =]
theorem nStepCassiniMatrix_apply {R : Type*} (f : ℤ → R) (n : ℕ) (r : ℤ) (i j : Fin n) :
    nStepCassiniMatrix f n r i j = f (r + 1 - (i : ℤ) + (j : ℤ)) := by
  rfl

/-- Mapping `nStepCassiniMatrix` entrywise by `g` composes `g` with the underlying sequence `f`. -/
@[simp]
theorem nStepCassiniMatrix_map {R S : Type*} (g : R → S) (f : ℤ → R) (n : ℕ) (r : ℤ) :
    (nStepCassiniMatrix f n r).map g = nStepCassiniMatrix (g ∘ f) n r := by
  ext i j
  rfl

private lemma nStepSeedMatrix_eq_cassini_zero {n : ℕ} (hn : 0 < n) :
    nStepSeedMatrix n = nStepCassiniMatrix (Int.nStepFib n) n 0 := by
  ext i j
  rw [nStepSeedMatrix_apply_eq_nStepFib hn, nStepCassiniMatrix_apply]
  congr 1
  ring

private lemma recurrenceBlockMatrix_nStepCassiniMatrix_apply {n k : ℕ} (hn : 0 < n) (r : ℤ)
    (row : Fin n) (col : Fin (n + k)) :
    recurrenceBlockMatrix k (nStepCassiniMatrix (Int.nStepFib n) n r) row col =
      Int.nStepFib n (r + 1 - (row : ℤ) + (col : ℤ)) := by
  suffices ∀ c (hc : c < n + k),
      recurrenceBlockMatrix k (nStepCassiniMatrix (Int.nStepFib n) n r) row ⟨c, hc⟩ =
        Int.nStepFib n (r + 1 - (row : ℤ) + (c : ℤ)) from
    this col.1 col.2
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc
    by_cases hcn : c < n
    · rw [recurrenceBlockMatrix_apply_of_lt k _ row ⟨c, hc⟩ hcn, nStepCassiniMatrix_apply]
    · let j : Fin k := ⟨c - n, by omega⟩
      have hcol : (⟨c, hc⟩ : Fin (n + k)) = ⟨n + j.1, by omega⟩ := by
        ext; dsimp [j]; omega
      rw [hcol, recurrenceBlockMatrix_apply_add hn _ row j]
      have hsum :
          (∑ m : Fin n,
            recurrenceBlockMatrix k (nStepCassiniMatrix (Int.nStepFib n) n r) row
              ⟨j.1 + m.1, by omega⟩) =
            ∑ m : Fin n, Int.nStepFib n ((r + 1 - (row : ℤ) + (j.1 : ℤ)) + (m : ℤ)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm_lt : j.1 + m.1 < c := by have := m.2; dsimp [j]; omega
        rw [ih (j.1 + m.1) hm_lt (by omega)]
        congr 1
        push_cast
        ring
      rw [hsum, ← Int.nStepFib_add_eq_sum hn (r + 1 - (row : ℤ) + (j.1 : ℤ))]
      congr 1
      dsimp [j]
      omega

/-- Every entry `(row, col)` of the extended recurrence block matrix `A_{n+r}` formed from
`nStepSeedMatrix n` (for $n > 0$) equals `Int.nStepFib n (col - row + 1)`. -/
theorem recurrenceBlockMatrix_nStepSeedMatrix_apply {n r : ℕ} (hn : 0 < n)
    (row : Fin n) (col : Fin (n + r)) :
    recurrenceBlockMatrix r (nStepSeedMatrix n) row col =
      Int.nStepFib n ((col : ℤ) - (row : ℤ) + 1) := by
  rw [nStepSeedMatrix_eq_cassini_zero hn, recurrenceBlockMatrix_nStepCassiniMatrix_apply hn 0]
  congr 1
  ring

/-- Cassini identity for $n$-step Fibonacci numbers at nonnegative integer indices `r : ℕ`:
for $n > 0$, $\det(F^{(n)}_{r + 1 - i + j})_{0 \le i, j < n} = (-1)^{(n - 1)r}$. -/
theorem det_nStepCassiniMatrix_nStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (nStepCassiniMatrix (Int.nStepFib n) n (r : ℤ)).det = (-1 : ℤ) ^ ((n - 1) * r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, ← nStepSeedMatrix_eq_cassini_zero hn, det_nStepSeedMatrix, mul_zero,
      pow_zero]
  · let iEmb : Fin (n - 1) ↪o Fin (n + r - 1) :=
      OrderEmbedding.ofStrictMono (fun a ↦ ⟨r + a.1, by omega⟩)
        (fun _ _ hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_left hab r))
    let cols : Fin n → Fin (n + r) := fun k ↦ ⟨r + k.1, by omega⟩
    have hdisj : Disjoint (Set.range iEmb) (Set.range (headRowEmb hn)) := by
      rw [Set.disjoint_left]
      rintro x ⟨a, rfl⟩ ⟨c, hxc⟩
      have hv : c.1 = r + a.1 := by
        have hval := congrArg Fin.val hxc
        rw [headRowEmb_apply_val] at hval
        exact hval
      exact absurd c.2 (by omega)
    have hsub :
        (recurrenceBlockMatrix r (nStepSeedMatrix n)).submatrix id cols =
          nStepCassiniMatrix (Int.nStepFib n) n (r : ℤ) := by
      ext row k
      simp only [Matrix.submatrix_apply, id_eq, recurrenceBlockMatrix_nStepSeedMatrix_apply hn,
        nStepCassiniMatrix_apply, cols]
      congr 1
      push_cast
      ring
    have hminor := recurrenceMinor_of_disjoint_eq hn hr (nStepSeedMatrix n) iEmb (headRowEmb hn)
      hdisj cols (fun _ _ ↦ rfl) (by dsimp [cols]; omega)
    rw [recurrenceMinor_def, hsub, minorSign_headRowEmb hn hr,
      det_recurrenceSubmatrix_headRowEmb hn ℤ, det_nStepSeedMatrix] at hminor
    simpa using hminor

private def companionStepMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun k j ↦
    if j.1 < m then (if k.1 = j.1 + 1 then 1 else 0) else 1

private lemma det_companionStepMatrix (m : ℕ) :
    (companionStepMatrix m).det = (-1 : ℤ) ^ m := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  have hinit :
      (∑ j : Fin m,
        (-1 : ℤ) ^ (j.castSucc : ℕ) * companionStepMatrix m 0 j.castSucc *
          ((companionStepMatrix m).submatrix Fin.succ j.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : companionStepMatrix m 0 j.castSucc = 0 := by
      simp [companionStepMatrix, j.2]
    rw [h0, mul_zero, zero_mul]
  have htop : companionStepMatrix m 0 (Fin.last m) = 1 := by
    simp [companionStepMatrix]
  have hsub :
      (companionStepMatrix m).submatrix Fin.succ (Fin.last m).succAbove =
        (1 : Matrix (Fin m) (Fin m) ℤ) := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, companionStepMatrix, Matrix.of_apply,
      Fin.val_castSucc, b.2, ↓reduceIte, Fin.val_succ, add_left_inj, Matrix.one_apply, Fin.ext_iff]
  rw [hinit, zero_add, Fin.val_last, htop, hsub, Matrix.det_one, mul_one, mul_one]

private lemma nStepCassiniMatrix_add_one_eq_mul (m : ℕ) (r : ℤ) :
    nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) (r + 1) =
      nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) r * companionStepMatrix m := by
  ext i j
  rw [Matrix.mul_apply, nStepCassiniMatrix_apply]
  by_cases hj : j.1 < m
  · have hsum :
        (∑ k : Fin (m + 1),
          nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) r i k * companionStepMatrix m k j) =
          nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) r i ⟨j.1 + 1, by omega⟩ := by
      have hterm : ∀ k : Fin (m + 1),
          nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) r i k * companionStepMatrix m k j =
            if k = ⟨j.1 + 1, by omega⟩ then
              nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) r i ⟨j.1 + 1, by omega⟩
            else 0 := by
        intro k
        simp only [nStepCassiniMatrix_apply, companionStepMatrix, Matrix.of_apply, hj, ↓reduceIte,
          Fin.ext_iff]
        split_ifs with hk
        · rw [hk, mul_one]
        · rw [mul_zero]
      simp_rw [hterm]
      simp
    rw [hsum, nStepCassiniMatrix_apply]
    congr 1
    push_cast
    ring
  · have hj_eq : j.1 = m := by have := j.2; omega
    have hones : ∀ k : Fin (m + 1), companionStepMatrix m k j = 1 := fun k ↦ by
      simp [companionStepMatrix, hj]
    simp_rw [hones, mul_one, nStepCassiniMatrix_apply]
    rw [← Int.nStepFib_add_eq_sum (Nat.succ_pos m) (r + 1 - (i : ℤ)), hj_eq]
    congr 1
    push_cast
    ring

/-- Bilateral Cassini identity for $n$-step Fibonacci numbers: for $n > 0$ and every integer
$r \in \mathbb{Z}$, $\det(F^{(n)}_{r + 1 - i + j})_{0 \le i, j < n} = (-1)^{(n - 1)r}$. -/
theorem det_nStepCassiniMatrix_nStepFib {n : ℕ} (hn : 0 < n) (r : ℤ) :
    (nStepCassiniMatrix (Int.nStepFib n) n r).det = ((((n : ℤ) - 1) * r).negOnePow : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hstep_det : ∀ l : ℤ,
      (nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) (l + 1)).det =
        (nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) l).det * (-1 : ℤ) ^ m := fun l ↦ by
    rw [nStepCassiniMatrix_add_one_eq_mul, Matrix.det_mul, det_companionStepMatrix]
  have hstep_rhs : ∀ l : ℤ,
      (((((m + 1 : ℕ) : ℤ) - 1) * (l + 1)).negOnePow : ℤ) =
        (((((m + 1 : ℕ) : ℤ) - 1) * l).negOnePow : ℤ) * (-1 : ℤ) ^ m := by
    intro l
    have hexp : (((m + 1 : ℕ) : ℤ) - 1) * (l + 1) =
        (((m + 1 : ℕ) : ℤ) - 1) * l + (m : ℤ) := by
      push_cast
      ring
    rw [hexp, Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
  induction r using Int.induction_on with
  | zero =>
    simpa using det_nStepCassiniMatrix_nStepFib_nat (Nat.succ_pos m) 0
  | succ k ih =>
    rw [hstep_det k, hstep_rhs k, ih]
  | pred k ih =>
    have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hd := hstep_det (-(k : ℤ) - 1)
    have hr := hstep_rhs (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hd hr
    calc
      (nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) (-(k : ℤ) - 1)).det
          = (nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) (-(k : ℤ) - 1)).det *
              ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) := by rw [hsq, mul_one]
      _ = ((nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) (-(k : ℤ) - 1)).det *
            (-1 : ℤ) ^ m) * (-1 : ℤ) ^ m := by ring
      _ = (nStepCassiniMatrix (Int.nStepFib (m + 1)) (m + 1) (-(k : ℤ))).det * (-1 : ℤ) ^ m := by
            rw [← hd]
      _ = (((((m + 1 : ℕ) : ℤ) - 1) * -(k : ℤ)).negOnePow : ℤ) * (-1 : ℤ) ^ m := by rw [ih]
      _ = (((((m + 1 : ℕ) : ℤ) - 1) * (-(k : ℤ) - 1)).negOnePow : ℤ) *
            ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) := by rw [hr]; ring
      _ = (((((m + 1 : ℕ) : ℤ) - 1) * (-(k : ℤ) - 1)).negOnePow : ℤ) := by rw [hsq, mul_one]

private lemma nStepCassiniMatrix_detNStepFib_eq (n : ℕ) (r : ℤ) :
    nStepCassiniMatrix (Int.detNStepFib n) n r =
      nStepCassiniMatrix (Int.nStepFib n) n (r + 1) := by
  ext i j
  simp only [nStepCassiniMatrix_apply, Int.detNStepFib_eq_nStepFib_add_one]
  congr 1
  ring

/-- Shifted Cassini identity for the determinant sequence `Int.detNStepFib` at `r : ℕ`:
for $n > 0$, the determinant equals $(-1)^{(n - 1)(r + 1)}$. -/
theorem det_nStepCassiniMatrix_detNStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (nStepCassiniMatrix (Int.detNStepFib n) n (r : ℤ)).det = (-1 : ℤ) ^ ((n - 1) * (r + 1)) := by
  rw [nStepCassiniMatrix_detNStepFib_eq, ← Nat.cast_add_one,
    det_nStepCassiniMatrix_nStepFib_nat hn (r + 1)]

/-- Shifted bilateral Cassini identity for `Int.detNStepFib`: for $n > 0$ and all
$r \in \mathbb{Z}$, the determinant equals $(-1)^{(n - 1)(r + 1)}$. -/
theorem det_nStepCassiniMatrix_detNStepFib {n : ℕ} (hn : 0 < n) (r : ℤ) :
    (nStepCassiniMatrix (Int.detNStepFib n) n r).det =
      ((((n : ℤ) - 1) * (r + 1)).negOnePow : ℤ) := by
  rw [nStepCassiniMatrix_detNStepFib_eq, det_nStepCassiniMatrix_nStepFib hn (r + 1)]

/-- Counterexample at $n = 2$, $r = 2$: evaluating the $2 \times 2$ Cassini matrix on
`janjicDetFib 2` (`janjicDetFib 2 2 = 2`, `janjicDetFib 2 3 = 3`, `janjicDetFib 2 4 = 5`) gives
determinant `-1` rather than the unshifted sign `(-1) ^ ((2 - 1) * 2) = 1`. -/
theorem not_det_nStepCassiniMatrix_janjicDetFib :
    (Matrix.of ![![janjicDetFib 2 3, janjicDetFib 2 4],
      ![janjicDetFib 2 2, janjicDetFib 2 3]]).det ≠ (-1 : ℤ) ^ ((2 - 1) * 2) := by
  have h2 : janjicDetFib 2 2 = 2 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 3).trans (by decide)
  have h3 : janjicDetFib 2 3 = 3 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 4).trans (by decide)
  have h4 : janjicDetFib 2 4 = 5 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 5).trans (by decide)
  rw [Matrix.det_fin_two_of, h2, h3, h4]
  norm_num

/-- Counterexample showing that `nStepCassiniMatrix (Int.detNStepFib 2) 2 2` has determinant `-1`
rather than the unshifted sign `(-1) ^ ((2 - 1) * 2) = 1`. -/
theorem not_det_nStepCassiniMatrix_detNStepFib_paper :
    (nStepCassiniMatrix (Int.detNStepFib 2) 2 2).det ≠ (-1 : ℤ) ^ ((2 - 1) * 2) := by
  have hd := det_nStepCassiniMatrix_detNStepFib_nat (by decide : 0 < 2) 2
  norm_num at hd ⊢
  omega

/-- Bilateral Cassini identity for Fibonacci numbers `Int.intFib`:
$\det \begin{pmatrix} F_{r+1} & F_{r+2} \\ F_r & F_{r+1} \end{pmatrix} = (-1)^r$ for all
$r \in \mathbb{Z}$. -/
theorem det_intFib_cassini (r : ℤ) :
    (Matrix.of ![![Int.intFib (r + 1), Int.intFib (r + 2)],
      ![Int.intFib r, Int.intFib (r + 1)]]).det = (r.negOnePow : ℤ) := by
  have hmat :
      Matrix.of ![![Int.intFib (r + 1), Int.intFib (r + 2)],
        ![Int.intFib r, Int.intFib (r + 1)]] =
        nStepCassiniMatrix (Int.nStepFib 2) 2 r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one,
        nStepCassiniMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, Int.intFib_def] <;>
      congr 1 <;> ring
  rw [hmat, det_nStepCassiniMatrix_nStepFib (by decide : 0 < 2) r]
  have hexp : (((2 : ℕ) : ℤ) - 1) * r = r := by ring
  rw [hexp]

/-- Cassini identity for natural-indexed Fibonacci numbers `Nat.fib`:
$\det \begin{pmatrix} F_{r+1} & F_{r+2} \\ F_r & F_{r+1} \end{pmatrix} = (-1)^r$ for all
$r \in \mathbb{N}$. -/
theorem det_fib_cassini (r : ℕ) :
    (Matrix.of ![![(Nat.fib (r + 1) : ℤ), (Nat.fib (r + 2) : ℤ)],
      ![(Nat.fib r : ℤ), (Nat.fib (r + 1) : ℤ)]]).det = (-1 : ℤ) ^ r := by
  simp_rw [← Int.intFib_natCast]
  have hmat :
      Matrix.of ![![Int.intFib ((r + 1 : ℕ) : ℤ), Int.intFib ((r + 2 : ℕ) : ℤ)],
        ![Int.intFib (r : ℤ), Int.intFib ((r + 1 : ℕ) : ℤ)]] =
        Matrix.of ![![Int.intFib ((r : ℤ) + 1), Int.intFib ((r : ℤ) + 2)],
          ![Int.intFib (r : ℤ), Int.intFib ((r : ℤ) + 1)]] := by
    push_cast
    rfl
  rw [hmat, det_intFib_cassini (r : ℤ), Int.coe_negOnePow_natCast]

/-- Bilateral Cassini identity for Tribonacci numbers `Int.tribonacci`: for all $r \in \mathbb{Z}$,
the $3 \times 3$ Tribonacci Cassini determinant equals `1`. -/
theorem det_tribonacci_cassini (r : ℤ) :
    (Matrix.of ![![Int.tribonacci (r + 1), Int.tribonacci (r + 2), Int.tribonacci (r + 3)],
      ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (r + 2)],
      ![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (r + 1)]]).det = 1 := by
  have hmat :
      Matrix.of ![![Int.tribonacci (r + 1), Int.tribonacci (r + 2), Int.tribonacci (r + 3)],
        ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (r + 2)],
        ![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (r + 1)]] =
        nStepCassiniMatrix (Int.nStepFib 3) 3 r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
        nStepCassiniMatrix_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.tribonacci_def] <;>
      congr 1 <;> ring
  rw [hmat, det_nStepCassiniMatrix_nStepFib (by decide : 0 < 3) r]
  have hexp : (((3 : ℕ) : ℤ) - 1) * r = 2 * r := by ring
  rw [hexp, Int.negOnePow_two_mul, Units.val_one]

/-! ### 3. d'Ocagne identity for $n$-step Fibonacci numbers -/

/-- The $n \times n$ d'Ocagne matrix associated to a bilateral sequence `f : ℤ → R` at parameters
`r s : ℤ`: its first $n - 1$ columns agree with `nStepCassiniMatrix f n r`, and its final column has
`i`-th entry `f (r + n + s - 1 - i)`. -/
def nStepDocagneMatrix {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then f (r + 1 - (i : ℤ) + (j : ℤ))
    else f (r + (n : ℤ) + s - 1 - (i : ℤ))

/-- Explicit definition of `Matrix.nStepDocagneMatrix`. -/
theorem nStepDocagneMatrix_def {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) :
    nStepDocagneMatrix f n r s =
      Matrix.of fun (i j : Fin n) ↦
        if j.1 + 1 < n then f (r + 1 - (i : ℤ) + (j : ℤ))
        else f (r + (n : ℤ) + s - 1 - (i : ℤ)) := by
  rfl

@[simp, grind =]
theorem nStepDocagneMatrix_apply {R : Type*} (f : ℤ → R) (n : ℕ) (r s : ℤ) (i j : Fin n) :
    nStepDocagneMatrix f n r s i j =
      if j.1 + 1 < n then f (r + 1 - (i : ℤ) + (j : ℤ))
      else f (r + (n : ℤ) + s - 1 - (i : ℤ)) := by
  rfl

/-- Below the final column (`j.1 + 1 < n`), `nStepDocagneMatrix f n r s` has entry
`f (r + 1 - i + j)`. -/
theorem nStepDocagneMatrix_apply_of_lt {R : Type*} (f : ℤ → R) {n : ℕ} (r s : ℤ)
    (i : Fin n) {j : Fin n} (hj : j.1 + 1 < n) :
    nStepDocagneMatrix f n r s i j = f (r + 1 - (i : ℤ) + (j : ℤ)) := by
  simp [hj]

/-- In the final column (`j.1 + 1 = n`), `nStepDocagneMatrix f n r s` has entry
`f (r + n + s - 1 - i)`. -/
theorem nStepDocagneMatrix_apply_of_eq {R : Type*} (f : ℤ → R) {n : ℕ} (r s : ℤ)
    (i : Fin n) {j : Fin n} (hj : j.1 + 1 = n) :
    nStepDocagneMatrix f n r s i j = f (r + (n : ℤ) + s - 1 - (i : ℤ)) := by
  have hnot : ¬ j.1 + 1 < n := by omega
  simp [hnot]

/-- Mapping `nStepDocagneMatrix` entrywise by `g` composes `g` with `f`. -/
@[simp]
theorem nStepDocagneMatrix_map {R S : Type*} (g : R → S) (f : ℤ → R) (n : ℕ) (r s : ℤ) :
    (nStepDocagneMatrix f n r s).map g = nStepDocagneMatrix (g ∘ f) n r s := by
  ext i j
  simp only [Matrix.map_apply, nStepDocagneMatrix_apply, Function.comp_apply]
  split_ifs <;> rfl

private lemma det_updateCol_finset_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] (M : Matrix m m R) (j : m) (s : Finset ι) (v : ι → m → R) :
    (M.updateCol j (∑ k ∈ s, v k)).det = ∑ k ∈ s, (M.updateCol j (v k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul, zero_mul] using
      Matrix.det_updateCol_smul M j (0 : R) (fun _ ↦ 0)
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Matrix.det_updateCol_add, ih, Finset.sum_insert hat]

private lemma det_nStepDocagneMatrix_add_eq_sum {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    (nStepDocagneMatrix (Int.nStepFib n) n r (s + n)).det =
      ∑ k : Fin n, (nStepDocagneMatrix (Int.nStepFib n) n r (s + (k : ℤ))).det := by
  let M₀ := nStepDocagneMatrix (Int.nStepFib n) n r 0
  let colLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hupd : ∀ t : ℤ,
      nStepDocagneMatrix (Int.nStepFib n) n r t =
        M₀.updateCol colLast (fun i ↦ Int.nStepFib n (r + (n : ℤ) + t - 1 - (i : ℤ))) := by
    intro t
    ext i j
    by_cases hj : j = colLast
    · subst hj
      have heq : colLast.1 + 1 = n := by dsimp [colLast]; omega
      rw [nStepDocagneMatrix_apply_of_eq _ r t i heq, Matrix.updateCol_self]
    · have hlt : j.1 + 1 < n := by
        have hj_ne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        have := j.2
        omega
      rw [Matrix.updateCol_ne hj, nStepDocagneMatrix_apply_of_lt _ r t i hlt]
      exact (nStepDocagneMatrix_apply_of_lt _ r 0 i hlt).symm
  have hcol_sum :
      (fun i : Fin n ↦ Int.nStepFib n (r + (n : ℤ) + (s + n) - 1 - (i : ℤ))) =
        ∑ k : Fin n, fun i : Fin n ↦
          Int.nStepFib n (r + (n : ℤ) + (s + (k : ℤ)) - 1 - (i : ℤ)) := by
    ext i
    rw [Finset.sum_apply]
    have hidx : r + (n : ℤ) + (s + n) - 1 - (i : ℤ) =
        (r + (n : ℤ) + s - 1 - (i : ℤ)) + n := by ring
    rw [hidx, Int.nStepFib_add_eq_sum hn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  rw [hupd (s + n), hcol_sum, det_updateCol_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hupd (s + (k : ℤ))]

private lemma det_nStepDocagneMatrix_nStepFib_pos {n : ℕ} (hn : 0 < n) (r : ℤ)
    {s : ℕ} (hs : 1 ≤ s) :
    (nStepDocagneMatrix (Int.nStepFib n) n r (s : ℤ)).det =
      ((((n : ℤ) - 1) * r).negOnePow : ℤ) * Int.nStepFib n (s : ℤ) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have h1 :
        nStepDocagneMatrix (Int.nStepFib n) n r 1 = nStepCassiniMatrix (Int.nStepFib n) n r := by
      ext i j
      rw [nStepDocagneMatrix_apply, nStepCassiniMatrix_apply]
      split_ifs with hj
      · rfl
      · have hj_eq : j.1 + 1 = n := by have := j.2; omega
        congr 1
        omega
    rw [Nat.cast_one, h1, det_nStepCassiniMatrix_nStepFib hn r, Int.nStepFib_one hn, mul_one]
  · have hk : 0 < s - 1 := by omega
    let A := nStepCassiniMatrix (Int.nStepFib n) n r
    have hsub :
        (recurrenceBlockMatrix (s - 1) A).submatrix id (docagneCols n (s - 1) hn hk) =
          nStepDocagneMatrix (Int.nStepFib n) n r (s : ℤ) := by
      ext i j
      dsimp only [Matrix.submatrix_apply, id_eq, A]
      rw [recurrenceBlockMatrix_nStepCassiniMatrix_apply hn r, nStepDocagneMatrix_apply]
      split_ifs with hj
      · have hj' : j.1 < n - 1 := by omega
        simp [docagneCols_apply_val, hj']
      · have hj' : ¬ j.1 < n - 1 := by omega
        have hcol : (docagneCols n (s - 1) hn hk j).1 = n + (s - 1) - 1 := by
          simp [docagneCols_apply_val, hj']
        rw [hcol]
        congr 1
        omega
    have hdoc := generalized_docagne_identity hn hk A
    rw [recurrenceMinor_def, hsub, janjicDetFib_eq_nStepFib_add_one hn (s - 1),
      det_nStepCassiniMatrix_nStepFib hn r] at hdoc
    have hs_idx : ((s - 1 : ℕ) : ℤ) + 1 = (s : ℤ) := by omega
    rw [hs_idx, mul_comm] at hdoc
    exact hdoc

/-- Bilateral d'Ocagne identity for $n$-step Fibonacci numbers: for $n > 0$ and all
$r, s \in \mathbb{Z}$, the determinant of `nStepDocagneMatrix (Int.nStepFib n) n r s` equals
$(-1)^{(n - 1)r} \cdot F^{(n)}_s$. -/
theorem det_nStepDocagneMatrix_nStepFib {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    (nStepDocagneMatrix (Int.nStepFib n) n r s).det =
      ((((n : ℤ) - 1) * r).negOnePow : ℤ) * Int.nStepFib n s := by
  by_cases hs : 1 ≤ s
  · have hcast : s = ((s.toNat : ℕ) : ℤ) := by omega
    rw [hcast]
    exact det_nStepDocagneMatrix_nStepFib_pos hn r (by omega)
  · suffices ∀ t : ℕ,
        (nStepDocagneMatrix (Int.nStepFib n) n r (1 - (t : ℤ))).det =
          ((((n : ℤ) - 1) * r).negOnePow : ℤ) * Int.nStepFib n (1 - (t : ℤ)) by
      have ht : s = 1 - (((1 - s).toNat : ℕ) : ℤ) := by omega
      rw [ht]
      exact this (1 - s).toNat
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa using det_nStepDocagneMatrix_nStepFib_pos hn r le_rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        let s₀ : ℤ := 1 - (t : ℤ)
        have hrecL := det_nStepDocagneMatrix_add_eq_sum (Nat.succ_pos m) r s₀
        have hrecR := Int.nStepFib_add_eq_sum (Nat.succ_pos m) s₀
        rw [Fin.sum_univ_succ] at hrecL hrecR
        have hval : ∀ x : ℤ, 1 - (t : ℤ) < x →
            (nStepDocagneMatrix (Int.nStepFib (m + 1)) (m + 1) r x).det =
              (((((m + 1 : ℕ) : ℤ) - 1) * r).negOnePow : ℤ) * Int.nStepFib (m + 1) x := by
          intro x hx
          by_cases hx1 : 1 ≤ x
          · have hxc : x = ((x.toNat : ℕ) : ℤ) := by omega
            rw [hxc]
            exact det_nStepDocagneMatrix_nStepFib_pos (Nat.succ_pos m) r (by omega)
          · have hxt : x = 1 - (((1 - x).toNat : ℕ) : ℤ) := by omega
            have hlt : (1 - x).toNat < t := by omega
            rw [hxt]
            exact ih (1 - x).toNat hlt
        have htop :
            (nStepDocagneMatrix (Int.nStepFib (m + 1)) (m + 1) r (s₀ + ((m + 1 : ℕ) : ℤ))).det =
              (((((m + 1 : ℕ) : ℤ) - 1) * r).negOnePow : ℤ) *
                Int.nStepFib (m + 1) (s₀ + ((m + 1 : ℕ) : ℤ)) :=
          hval _ (by dsimp [s₀]; omega)
        have hrest :
            (∑ i : Fin m,
              (nStepDocagneMatrix (Int.nStepFib (m + 1)) (m + 1) r (s₀ + (i.succ : ℤ))).det) =
              (((((m + 1 : ℕ) : ℤ) - 1) * r).negOnePow : ℤ) *
                ∑ i : Fin m, Int.nStepFib (m + 1) (s₀ + (i.succ : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ hval _ ?_
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          dsimp [s₀]
          omega
        simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hrecL hrecR
        rw [htop, hrest, hrecR, mul_add] at hrecL
        linarith

/-- d'Ocagne identity for $n$-step Fibonacci numbers at natural index `r : ℕ` and integer shift
`s : ℤ`: for $n > 0$, the determinant equals $(-1)^{(n - 1)r} \cdot F^{(n)}_s$. -/
theorem det_nStepDocagneMatrix_nStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (s : ℤ) :
    (nStepDocagneMatrix (Int.nStepFib n) n (r : ℤ) s).det =
      (-1 : ℤ) ^ ((n - 1) * r) * Int.nStepFib n s := by
  rw [det_nStepDocagneMatrix_nStepFib hn (r : ℤ) s]
  congr 1
  have hcast : (((n : ℤ) - 1) * (r : ℤ)) = (((n - 1) * r : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [hcast, Int.coe_negOnePow_natCast]

private lemma nStepDocagneMatrix_detNStepFib_eq (n : ℕ) (r s : ℤ) :
    nStepDocagneMatrix (Int.detNStepFib n) n r s =
      nStepDocagneMatrix (Int.nStepFib n) n (r + 1) s := by
  ext i j
  simp only [nStepDocagneMatrix_apply, Int.detNStepFib_eq_nStepFib_add_one]
  split_ifs <;> (congr 1; ring)

/-- Shifted d'Ocagne identity for `Int.detNStepFib` at `r : ℕ` and `s : ℤ`: for $n > 0$, the
determinant equals $(-1)^{(n - 1)(r + 1)} \cdot \mathrm{detNStepFib}\, n\, (s - 1)$. -/
theorem det_nStepDocagneMatrix_detNStepFib_nat {n : ℕ} (hn : 0 < n) (r : ℕ) (s : ℤ) :
    (nStepDocagneMatrix (Int.detNStepFib n) n (r : ℤ) s).det =
      (-1 : ℤ) ^ ((n - 1) * (r + 1)) * Int.detNStepFib n (s - 1) := by
  rw [nStepDocagneMatrix_detNStepFib_eq, ← Nat.cast_add_one,
    det_nStepDocagneMatrix_nStepFib_nat hn (r + 1) s, Int.detNStepFib_eq_nStepFib_add_one,
    sub_add_cancel]

/-- Shifted bilateral d'Ocagne identity for `Int.detNStepFib` at `r s : ℤ`: for $n > 0$, the
determinant equals $(-1)^{(n - 1)(r + 1)} \cdot \mathrm{detNStepFib}\, n\, (s - 1)$. -/
theorem det_nStepDocagneMatrix_detNStepFib {n : ℕ} (hn : 0 < n) (r s : ℤ) :
    (nStepDocagneMatrix (Int.detNStepFib n) n r s).det =
      ((((n : ℤ) - 1) * (r + 1)).negOnePow : ℤ) * Int.detNStepFib n (s - 1) := by
  rw [nStepDocagneMatrix_detNStepFib_eq, det_nStepDocagneMatrix_nStepFib hn (r + 1) s,
    Int.detNStepFib_eq_nStepFib_add_one, sub_add_cancel]

/-- Counterexample at $n = 2$, $r = 2$, $s = 2$: evaluating the $2 \times 2$ d'Ocagne matrix on
`janjicDetFib 2` (`janjicDetFib 2 2 = 2`, `janjicDetFib 2 3 = 3`, `janjicDetFib 2 4 = 5`,
`janjicDetFib 2 5 = 8`) gives determinant `-1` rather than the unshifted value
`(-1) ^ 2 * 2 = 2`. -/
theorem not_det_nStepDocagneMatrix_janjicDetFib :
    (Matrix.of ![![janjicDetFib 2 3, janjicDetFib 2 5],
      ![janjicDetFib 2 2, janjicDetFib 2 4]]).det ≠
      (-1 : ℤ) ^ ((2 - 1) * 2) * janjicDetFib 2 2 := by
  have h2 : janjicDetFib 2 2 = 2 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 3).trans (by decide)
  have h3 : janjicDetFib 2 3 = 3 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 4).trans (by decide)
  have h4 : janjicDetFib 2 4 = 5 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 5).trans (by decide)
  have h5 : janjicDetFib 2 5 = 8 := by
    rw [janjicDetFib_eq_nStepFib_add_one (by decide), Int.nStepFib_two_eq_intFib]
    exact (Int.intFib_natCast 6).trans (by decide)
  rw [Matrix.det_fin_two_of, h2, h3, h4, h5]
  norm_num

/-- Counterexample showing that `nStepDocagneMatrix (Int.detNStepFib 2) 2 2 2` has determinant `-1`
rather than the unshifted value `(-1) ^ ((2 - 1) * 2) * Int.detNStepFib 2 2 = 2`. -/
theorem not_det_nStepDocagneMatrix_detNStepFib_paper :
    (nStepDocagneMatrix (Int.detNStepFib 2) 2 2 2).det ≠
      (-1 : ℤ) ^ ((2 - 1) * 2) * Int.detNStepFib 2 2 := by
  have hd := det_nStepDocagneMatrix_detNStepFib_nat (by decide : 0 < 2) 2 2
  have h2 : Int.detNStepFib 2 (2 : ℕ) = 2 :=
    Int.detNStepFib_eq_two_pow (by decide) (by decide) (by decide)
  norm_num at hd h2 ⊢
  omega

/-- Bilateral d'Ocagne identity for Fibonacci numbers `Int.intFib`:
$\det \begin{pmatrix} F_{r+1} & F_{r+s+1} \\ F_r & F_{r+s} \end{pmatrix} = (-1)^r F_s$ for all
$r, s \in \mathbb{Z}$. -/
theorem det_intFib_docagne (r s : ℤ) :
    (Matrix.of ![![Int.intFib (r + 1), Int.intFib (r + s + 1)],
      ![Int.intFib r, Int.intFib (r + s)]]).det = (r.negOnePow : ℤ) * Int.intFib s := by
  have hmat :
      Matrix.of ![![Int.intFib (r + 1), Int.intFib (r + s + 1)],
        ![Int.intFib r, Int.intFib (r + s)]] =
        nStepDocagneMatrix (Int.nStepFib 2) 2 r s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one,
        nStepDocagneMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, Nat.one_lt_ofNat, lt_self_iff_false,
        ↓reduceIte, Int.intFib_def] <;>
      congr 1 <;> ring
  rw [hmat, det_nStepDocagneMatrix_nStepFib (by decide : 0 < 2) r s, Int.nStepFib_two_eq_intFib]
  have hexp : (((2 : ℕ) : ℤ) - 1) * r = r := by ring
  rw [hexp]

/-- d'Ocagne identity for natural-indexed Fibonacci numbers `Nat.fib`:
$\det \begin{pmatrix} F_{r+1} & F_{r+s+1} \\ F_r & F_{r+s} \end{pmatrix} = (-1)^r F_s$ for all
$r, s \in \mathbb{N}$. -/
theorem det_fib_docagne (r s : ℕ) :
    (Matrix.of ![![(Nat.fib (r + 1) : ℤ), (Nat.fib (r + s + 1) : ℤ)],
      ![(Nat.fib r : ℤ), (Nat.fib (r + s) : ℤ)]]).det = (-1 : ℤ) ^ r * (Nat.fib s : ℤ) := by
  simp_rw [← Int.intFib_natCast]
  have hmat :
      Matrix.of ![![Int.intFib ((r + 1 : ℕ) : ℤ), Int.intFib ((r + s + 1 : ℕ) : ℤ)],
        ![Int.intFib (r : ℤ), Int.intFib ((r + s : ℕ) : ℤ)]] =
        Matrix.of ![![Int.intFib ((r : ℤ) + 1), Int.intFib ((r : ℤ) + (s : ℤ) + 1)],
          ![Int.intFib (r : ℤ), Int.intFib ((r : ℤ) + (s : ℤ))]] := by
    push_cast
    rfl
  rw [hmat, det_intFib_docagne (r : ℤ) (s : ℤ), Int.coe_negOnePow_natCast]

/-- Bilateral d'Ocagne identity for Tribonacci numbers `Int.tribonacci`: for all
$r, s \in \mathbb{Z}$, the $3 \times 3$ Tribonacci d'Ocagne determinant equals
`Int.tribonacci s`. -/
theorem det_tribonacci_docagne (r s : ℤ) :
    (Matrix.of ![![Int.tribonacci (r + 1), Int.tribonacci (r + 2), Int.tribonacci (r + s + 2)],
      ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (r + s + 1)],
      ![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (r + s)]]).det =
      Int.tribonacci s := by
  have hmat :
      Matrix.of ![![Int.tribonacci (r + 1), Int.tribonacci (r + 2), Int.tribonacci (r + s + 2)],
        ![Int.tribonacci r, Int.tribonacci (r + 1), Int.tribonacci (r + s + 1)],
        ![Int.tribonacci (r - 1), Int.tribonacci r, Int.tribonacci (r + s)]] =
        nStepDocagneMatrix (Int.nStepFib 3) 3 r s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
        nStepDocagneMatrix_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, (by decide : 1 < 3),
        (by decide : 2 < 3), lt_self_iff_false, ↓reduceIte, Int.tribonacci_def] <;>
      congr 1 <;> ring
  rw [hmat, det_nStepDocagneMatrix_nStepFib (by decide : 0 < 3) r s,
    Int.nStepFib_three_eq_tribonacci]
  have hexp : (((3 : ℕ) : ℤ) - 1) * r = 2 * r := by ring
  rw [hexp, Int.negOnePow_two_mul, Units.val_one, one_mul]

end Matrix

end Papers.arxiv_2201_06269
