module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajendra Bhatia, Rajesh Sharma, "Extensions
   of the Schur majorisation inequalities", arXiv:2204.11299v1, https://arxiv.org/abs/2204.11299.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11299.Defs

/-!
# Two-by-Two Cauchy Interlacing Bounds and Theorem 3

For finite Hermitian matrices over `[RCLike 𝕜]` (`ℝ` and `ℂ`), this module formalizes the `2 × 2`
principal submatrix eigenvalue formulas and the resulting Cauchy interlacing strengthenings of
Schur's majorization inequalities from Rajendra Bhatia and Rajesh Sharma, "Extensions of the Schur
majorisation inequalities" (`arXiv:2204.11299v1`), proved under standard Lean axioms:

1. **Principal `2 × 2` submatrix embedding and spectrum**: `principalTwoByTwoEmbed` together with
   `principalTwoByTwo_eigenvalues`, giving closed-form expressions for `minEigenvalue` and
   `maxEigenvalue` of any `2 × 2` principal submatrix.
2. **General and last-coordinate `λ_max` lower bounds**: `diag_add_half_sqrt_diff_le_maxEigenvalue`
   and `diag_last_add_half_sqrt_diff_le_maxEigenvalue` on `Fin n`.
3. **Trace-complement `(n - 1)`-prefix and general `r`-prefix bounds (`Theorem 3`)**:
   `sum_eigenvaluesInc_init_le_sum_diag_sub_half_sqrt_diff`, the `(r + 1) × (r + 1)` principal
   submatrix estimate `submatrix_sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff`, and Theorem 3
   (`sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff`).

## Main declarations

- `principalTwoByTwoEmbed`, `principalTwoByTwoEmbed_def`, `principalTwoByTwoEmbed_zero`,
  `principalTwoByTwoEmbed_one`
- `principalTwoByTwo_eigenvalues`
- `diag_add_half_sqrt_diff_le_maxEigenvalue`
- `diag_last_add_half_sqrt_diff_le_maxEigenvalue`
- `sum_eigenvaluesInc_init_le_sum_diag_sub_half_sqrt_diff`
- `submatrix_sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff`
- `sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff`

## Source correspondence

`main.tex`:
- Section 2.3, line 161 (`2 × 2` principal submatrix eigenvalues): `principalTwoByTwoEmbed`,
  `principalTwoByTwo_eigenvalues`.
- Section 2.3, line 163 (general coordinate `2 × 2` Cauchy interlacing lower bound):
  `diag_add_half_sqrt_diff_le_maxEigenvalue`.
-  (eq. `(2.10)`): `diag_last_add_half_sqrt_diff_le_maxEigenvalue`.
-  (eq. `(2.11)`): `sum_eigenvaluesInc_init_le_sum_diag_sub_half_sqrt_diff`.
-  (eq. `(2.12)`): `submatrix_sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff`.
- ,  (Theorem 3, eq. `(1.10)`):
  `sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff`.
-/

public section

namespace Papers.arxiv_2204_11299

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Principal `2 × 2` Submatrix Embedding and Eigenvalues -/

/-- Principal `2 × 2` coordinate embedding `Fin 2 ↪ m` sending `0 ↦ k` and `1 ↦ j` for `k ≠ j`. -/
@[expose] def principalTwoByTwoEmbed {m : Type*} (k j : m) (hkj : k ≠ j) : Fin 2 ↪ m where
  toFun i := if i = 0 then k else j
  inj' a b hab := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hkj
    · exact absurd hab.symm hkj
    · rfl

theorem principalTwoByTwoEmbed_def {m : Type*} (k j : m) (hkj : k ≠ j) (i : Fin 2) :
    principalTwoByTwoEmbed k j hkj i = if i = 0 then k else j := rfl

@[simp, grind =]
theorem principalTwoByTwoEmbed_zero {m : Type*} (k j : m) (hkj : k ≠ j) :
    principalTwoByTwoEmbed k j hkj 0 = k := rfl

@[simp, grind =]
theorem principalTwoByTwoEmbed_one {m : Type*} (k j : m) (hkj : k ≠ j) :
    principalTwoByTwoEmbed k j hkj 1 = j := rfl

/-- Exact formulas for the minimum and maximum eigenvalues of the `2 × 2` principal submatrix
determined by distinct coordinates `k ≠ j` of a Hermitian matrix `A`. -/
theorem principalTwoByTwo_eigenvalues {m : Type*} {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {k j : m} (hkj : k ≠ j) :
    let M := A.submatrix (principalTwoByTwoEmbed k j hkj) (principalTwoByTwoEmbed k j hkj)
    let hM : M.IsHermitian := hA.submatrix (principalTwoByTwoEmbed k j hkj)
    hM.minEigenvalue =
      (RCLike.re (A k k) + RCLike.re (A j j) -
        Real.sqrt ((RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2)) / 2 ∧
    hM.maxEigenvalue =
      (RCLike.re (A k k) + RCLike.re (A j j) +
        Real.sqrt ((RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2)) / 2 ∧
    hM.maxEigenvalue =
      RCLike.re (A j j) +
        (Real.sqrt ((RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2) -
          (RCLike.re (A j j) - RCLike.re (A k k))) / 2 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) 𝕜 :=
    A.submatrix (principalTwoByTwoEmbed k j hkj) (principalTwoByTwoEmbed k j hkj)
  set hM : M.IsHermitian := hA.submatrix (principalTwoByTwoEmbed k j hkj)
  have htr : RCLike.re M.trace = RCLike.re (A k k) + RCLike.re (A j j) := by
    simp only [M, Matrix.trace_fin_two, Matrix.submatrix_apply,
      principalTwoByTwoEmbed_zero, principalTwoByTwoEmbed_one, map_add]
  have hdet : RCLike.re M.det =
      RCLike.re (A k k) * RCLike.re (A j j) - ‖A j k‖ ^ 2 := by
    have hk_diag : A k k = (RCLike.re (A k k) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (hA.apply k k)).symm
    have hj_diag : A j j = (RCLike.re (A j j) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (hA.apply j j)).symm
    have hkj_mul : A k j * A j k = ((‖A j k‖ ^ 2 : ℝ) : 𝕜) := by
      have hkj_star : A k j = star (A j k) := (hA.apply k j).symm
      rw [hkj_star, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    have hMdet : M.det =
        ((RCLike.re (A k k) * RCLike.re (A j j) - ‖A j k‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [M, Matrix.det_fin_two, Matrix.submatrix_apply,
        principalTwoByTwoEmbed_zero, principalTwoByTwoEmbed_one]
      conv_lhs => rw [hk_diag, hj_diag, hkj_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub]
    rw [hMdet, RCLike.ofReal_re]
  have hdisc : (RCLike.re M.trace) ^ 2 - 4 * RCLike.re M.det =
      (RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2 := by
    rw [htr, hdet]
    ring
  have hmin : hM.minEigenvalue =
      (RCLike.re (A k k) + RCLike.re (A j j) -
        Real.sqrt ((RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2)) / 2 := by
    rw [hM.minEigenvalue_fin_two, hdisc, htr]
  have hmax : hM.maxEigenvalue =
      (RCLike.re (A k k) + RCLike.re (A j j) +
        Real.sqrt ((RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2)) / 2 := by
    rw [hM.maxEigenvalue_fin_two, hdisc, htr]
  refine ⟨hmin, hmax, ?_⟩
  rw [hmax]
  ring

/-! ### General Coordinate and Last-Coordinate `2 × 2` Interlacing Bounds -/

/-- Lower `2 × 2` Cauchy interlacing bound on `λ_max(A)` from any distinct coordinates `k ≠ j`:
`re (A j j) + (√((re (A j j) - re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2) -`
`(re (A j j) - re (A k k))) / 2 ≤ λ_max(A)`. -/
theorem diag_add_half_sqrt_diff_le_maxEigenvalue {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) {k j : m} (hkj : k ≠ j) :
    RCLike.re (A j j) +
        (Real.sqrt ((RCLike.re (A j j) - RCLike.re (A k k)) ^ 2 + 4 * ‖A j k‖ ^ 2) -
          (RCLike.re (A j j) - RCLike.re (A k k))) / 2 ≤
      hA.maxEigenvalue := by
  let g := principalTwoByTwoEmbed k j hkj
  let hM := hA.submatrix g
  have hinter := cauchy_interlacing_submatrix hA g
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card m := hinter.card_le
  have hmax_le : hM.maxEigenvalue ≤ hA.maxEigenvalue := by
    have h1 := hinter.eigenvaluesInc_le ⟨1, by rw [Fintype.card_fin]; omega⟩
    have hMlast : hM.maxEigenvalue =
        hM.eigenvaluesInc ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
      rw [hM.maxEigenvalue_eq_eigenvaluesInc_last]
      exact congrArg hM.eigenvaluesInc (Fin.ext (by simp))
    have hAlast : hA.eigenvaluesInc ⟨1 + (Fintype.card m - Fintype.card (Fin 2)), by
          rw [Fintype.card_fin] at hcard ⊢; omega⟩ = hA.maxEigenvalue := by
      rw [hA.maxEigenvalue_eq_eigenvaluesInc_last]
      exact congrArg hA.eigenvaluesInc (Fin.ext (by
        simp only [Fintype.card_fin] at hcard ⊢; omega))
    exact hMlast ▸ (h1.trans_eq hAlast)
  exact (principalTwoByTwo_eigenvalues hA hkj).2.2 ▸ hmax_le

/-- Specialization of `diag_add_half_sqrt_diff_le_maxEigenvalue` to `k : Fin (n - 1)` and the last
coordinate `n - 1`. -/
theorem diag_last_add_half_sqrt_diff_le_maxEigenvalue {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin (n - 1)) :
    RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) +
        (Real.sqrt ((RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            RCLike.re (A ⟨k.1, by omega⟩ ⟨k.1, by omega⟩)) ^ 2 +
            4 * ‖A ⟨k.1, by omega⟩ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩‖ ^ 2) -
          (RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            RCLike.re (A ⟨k.1, by omega⟩ ⟨k.1, by omega⟩))) / 2 ≤
      hA.maxEigenvalue := by
  have hne : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    have := k.2
    omega
  have hnorm :
      ‖A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ⟨k.1, by omega⟩‖ =
        ‖A ⟨k.1, by omega⟩ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩‖ := by
    have hconj : A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ⟨k.1, by omega⟩ =
        star (A ⟨k.1, by omega⟩ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) :=
      (hA.apply _ _).symm
    rw [hconj, norm_star]
  simpa only [hnorm] using diag_add_half_sqrt_diff_le_maxEigenvalue hA hne

/-- The `2 × 2` Cauchy interlacing strengthening of the `(n - 1)`-prefix Schur inequality. -/
theorem sum_eigenvaluesInc_init_le_sum_diag_sub_half_sqrt_diff {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin (n - 1)) :
    ∑ i : Fin (n - 1), hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin (n - 1), RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (Real.sqrt ((RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            RCLike.re (A ⟨k.1, by omega⟩ ⟨k.1, by omega⟩)) ^ 2 +
            4 * ‖A ⟨k.1, by omega⟩ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩‖ ^ 2) -
          (RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) -
            RCLike.re (A ⟨k.1, by omega⟩ ⟨k.1, by omega⟩))) / 2 := by
  have htr := re_trace_eq_sum_diag_init_add_last A
  have hlam := maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init hA
  have hmax := diag_last_add_half_sqrt_diff_le_maxEigenvalue hA k
  linarith

/-! ### Principal Submatrix Prefix Bound and Prefix Interlacing Inequality -/

/-- Principal-submatrix `2 × 2` Cauchy interlacing prefix bound for `{0, ..., r - 1, t}`. -/
theorem submatrix_sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (r : ℕ) (k t : Fin n)
    (hk : k.1 < r) (ht : r ≤ t.1) :
    ∑ i : Fin r, (hA.submatrix (principalPrefixInsertEmbed t ht)).eigenvaluesInc
        ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (Real.sqrt ((RCLike.re (A t t) - RCLike.re (A k k)) ^ 2 + 4 * ‖A t k‖ ^ 2) -
          (RCLike.re (A t t) - RCLike.re (A k k))) / 2 := by
  set f := principalPrefixInsertEmbed t ht
  have hP : (A.submatrix f f).IsHermitian := hA.submatrix f
  have h211 := sum_eigenvaluesInc_init_le_sum_diag_sub_half_sqrt_diff hP
    (⟨k.1, hk⟩ : Fin ((r + 1) - 1))
  have hlhs : ∑ i : Fin r, hP.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ =
      ∑ i : Fin (r + 1 - 1), hP.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ := by
    refine Finset.sum_congr rfl fun _ _ ↦ rfl
  have hlast : (A.submatrix f f) ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩
      ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩ = A t t := by
    have hidx : (⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩ : Fin (r + 1)) =
        Fin.last r := Fin.ext rfl
    rw [hidx, submatrix_apply, principalPrefixInsertEmbed_last]
  have hkdiag : (A.submatrix f f) ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ = A k k := by
    have hidx : (⟨k.1, by omega⟩ : Fin (r + 1)) = (⟨k.1, hk⟩ : Fin r).castSucc := Fin.ext rfl
    rw [submatrix_apply, hidx, principalPrefixInsertEmbed_castSucc]
  have hnorm : ‖(A.submatrix f f) ⟨k.1, by omega⟩
      ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩‖ = ‖A t k‖ := by
    have hidxk : (⟨k.1, by omega⟩ : Fin (r + 1)) = (⟨k.1, hk⟩ : Fin r).castSucc := Fin.ext rfl
    have hidxt : (⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩ : Fin (r + 1)) =
        Fin.last r := Fin.ext rfl
    rw [submatrix_apply, hidxk, hidxt, principalPrefixInsertEmbed_castSucc,
      principalPrefixInsertEmbed_last]
    have hkt : (⟨k.1, by omega⟩ : Fin n) = k := Fin.ext rfl
    rw [hkt]
    have hconj : A k t = star (A t k) := (hA.apply k t).symm
    rw [hconj, norm_star]
  rw [hlhs]
  rw [sum_diag_submatrix_principalPrefix A t ht, hlast, hkdiag, hnorm] at h211
  exact h211

/-- Prefix Schur majorization strengthening via `2 × 2` Cauchy interlacing: for any `k t : Fin n`
with `k.1 < r` and `r ≤ t.1`,
`∑_{i < r} λ_i↑(A) ≤ ∑_{i < r} re a_{ii} -`
`(√((re a_{tt} - re a_{kk})^2 + 4‖a_{tk}‖^2) - (re a_{tt} - re a_{kk})) / 2`. -/
theorem sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (r : ℕ) (k t : Fin n)
    (hk : k.1 < r) (ht : r ≤ t.1) :
    ∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (Real.sqrt ((RCLike.re (A t t) - RCLike.re (A k k)) ^ 2 + 4 * ‖A t k‖ ^ 2) -
          (RCLike.re (A t t) - RCLike.re (A k k))) / 2 :=
  (sum_eigenvaluesInc_prefix_le_submatrix hA t ht).trans
    (submatrix_sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff hA r k t hk ht)

end Papers.arxiv_2204_11299
