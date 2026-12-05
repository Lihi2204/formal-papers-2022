module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2209_10124.PeirceUpperTriangular

import Mathlib.Tactic.FinCases

/-!
# `2 × 2` Upper-Triangular Matrix Core and Pseudo-Core Inverses (Lemma 2.5(1))

Lean 4 formalization under standard Lean axioms of Xu's `2 × 2` upper-triangular matrix
core-invertibility criterion (`[XS, Thm 2.5]`) and Lemma 2.5(1) of Huanyin Chen and Marjan
Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications*
(`arXiv:2209.10124v1`, `main.tex`), proved across arbitrary unital
`StarRing`s on `upperTriMatrix` from `Papers.arxiv_2209_10124.Defs` by specializing
`Papers.arxiv_2209_10124.PeirceUpperTriangular`.

## Main declarations

- `Papers.arxiv_2209_10124.isCoreInvertible_matrix_upper_iff`: `2 × 2` upper-triangular matrix
  core-invertibility criterion (`[XS, Thm 2.5]`).
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_matrix_upper_iff`: `2 × 2` upper-triangular
  matrix pseudo-core invertibility criterion (Lemma 2.5(1)).

## Source correspondence

- `main.tex`:
  - Section 2, cited `[XS, Thm 2.5]` (lines 148, 156): `isCoreInvertible_matrix_upper_iff`.
  - Section 2, Lemma 2.5(1) (lines 107–117, 125–168): `isPseudoCoreInvertible_matrix_upper_iff`.

## Formalization Notes

None (minor proof typo `i(b)` for `i(d)` on line 150 of `main.tex` does not affect the statements).
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing StarProjectionCorner

section MatrixUpperTriangular

section UpperTriMatrixPow

variable {A : Type*} [Ring A]

private lemma upperTriMatrix_pow_left (a : A) :
    ∀ {r : ℕ}, 1 ≤ r → (upperTriMatrix a 0 0) ^ r = upperTriMatrix (a ^ r) 0 0
  | 0, hr => absurd hr (by decide)
  | 1, _ => by simp
  | r + 2, _ => by
    rw [pow_succ, upperTriMatrix_pow_left a (Nat.succ_pos r)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ]

private lemma upperTriMatrix_pow_right (d : A) :
    ∀ {r : ℕ}, 1 ≤ r → (upperTriMatrix 0 0 d) ^ r = upperTriMatrix 0 0 (d ^ r)
  | 0, hr => absurd hr (by decide)
  | 1, _ => by simp
  | r + 2, _ => by
    rw [pow_succ, upperTriMatrix_pow_right d (Nat.succ_pos r)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ]

end UpperTriMatrixPow

variable {A : Type*} [Ring A] [StarRing A]

private lemma isStarProjection_upperTriProj :
    IsStarProjection (upperTriMatrix (1 : A) 0 0) where
  isIdempotentElem := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  isSelfAdjoint := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private def cornerUpperEquiv :
    StarProjectionCorner (isStarProjection_upperTriProj (A := A)) ≃⋆+* A where
  toFun m := m.val 0 0
  invFun a := compress isStarProjection_upperTriProj (upperTriMatrix a 0 0)
  left_inv m := val_injective <| by
    have h01 : m.val 0 1 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1) m.val_mul_proj).symm
    have h10 : m.val 1 0 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 1 0) m.mul_val).symm
    have h11 : m.val 1 1 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 1 1) m.mul_val).symm
    rw [val_compress]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h01, h10, h11]
  right_inv _ := by simp [Matrix.mul_apply]
  map_mul' m n := by
    have hn10 : n.val 1 0 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 1 0) n.mul_val).symm
    change (m * n).val 0 0 = m.val 0 0 * n.val 0 0
    rw [val_mul, Matrix.mul_apply, Fin.sum_univ_two, hn10, mul_zero, add_zero]
  map_add' _ _ := by simp
  map_star' _ := by simp [Matrix.star_apply]

private def cornerLowerEquiv :
    StarProjectionCorner (isStarProjection_upperTriProj (A := A)).one_sub ≃⋆+* A where
  toFun m := m.val 1 1
  invFun d := compress isStarProjection_upperTriProj.one_sub (upperTriMatrix 0 0 d)
  left_inv m := val_injective <| by
    have h00 : m.val 0 0 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 0) m.mul_val).symm
    have h01 : m.val 0 1 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1) m.mul_val).symm
    have h10 : m.val 1 0 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 1 0) m.val_mul_proj).symm
    rw [val_compress]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h00, h01, h10]
  right_inv _ := by simp [Matrix.mul_apply]
  map_mul' m n := by
    have hn01 : n.val 0 1 = 0 := by
      simpa [Matrix.mul_apply] using
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1) n.mul_val).symm
    change (m * n).val 1 1 = m.val 1 1 * n.val 1 1
    rw [val_mul, Matrix.mul_apply, Fin.sum_univ_two, hn01, mul_zero, zero_add]
  map_add' _ _ := by simp
  map_star' _ := by simp [Matrix.star_apply]

omit [StarRing A] in
private lemma one_sub_upperTriProj_mul_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) A) :
    (1 - upperTriMatrix (1 : A) 0 0) * M * upperTriMatrix (1 : A) 0 0 = 0 ↔ M 1 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Matrix.mul_apply] using congrArg (fun N : Matrix (Fin 2) (Fin 2) A ↦ N 1 0) h
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h]

private lemma drazinInverse_upperTriMatrix_left (a : A) :
    drazinInverse (upperTriMatrix a 0 0) = upperTriMatrix (drazinInverse a) 0 0 := by
  have hp := isStarProjection_upperTriProj (A := A)
  have hcomp : ∀ x : A, (compress hp (upperTriMatrix x 0 0)).val = upperTriMatrix x 0 0 := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hmap := (cornerUpperEquiv (A := A)).symm.toRingEquiv.map_drazinInverse a
  change compress hp (upperTriMatrix (drazinInverse a) 0 0) =
    drazinInverse (compress hp (upperTriMatrix a 0 0)) at hmap
  calc drazinInverse (upperTriMatrix a 0 0)
      = drazinInverse (compress hp (upperTriMatrix a 0 0)).val := by rw [hcomp a]
    _ = (drazinInverse (compress hp (upperTriMatrix a 0 0))).val :=
        (val_drazinInverse_corner hp _).symm
    _ = (compress hp (upperTriMatrix (drazinInverse a) 0 0)).val :=
        congrArg val hmap.symm
    _ = upperTriMatrix (drazinInverse a) 0 0 := hcomp (drazinInverse a)

/-- `2 × 2` upper-triangular core-invertibility criterion over any unital `StarRing`:
`x = upperTriMatrix a b d` is core invertible with `(coreInverse x) 1 0 = 0` if and only if `a` and
`d` are core invertible and `drazinSpectralIdempotent a * b = 0`. -/
theorem isCoreInvertible_matrix_upper_iff (a b d : A) :
    (IsCoreInvertible (upperTriMatrix a b d) ∧
        coreInverse (upperTriMatrix a b d) 1 0 = 0) ↔
      (IsCoreInvertible a ∧ IsCoreInvertible d ∧ drazinSpectralIdempotent a * b = 0) := by
  set p := upperTriMatrix (1 : A) 0 0
  have hp := isStarProjection_upperTriProj (A := A)
  set x := upperTriMatrix a b d
  have hx_tri : (1 - p) * x * p = 0 :=
    (one_sub_upperTriProj_mul_eq_zero_iff x).mpr (upperTriMatrix_apply_one_zero a b d)
  have hpeirce := isCoreInvertible_peirce_upper_iff hp hx_tri
  rw [one_sub_upperTriProj_mul_eq_zero_iff] at hpeirce
  have hea : (cornerUpperEquiv (A := A)) (compress hp x) = a := by
    change (compress hp x).val 0 0 = a
    rw [val_compress]
    simp [x, Matrix.mul_apply]
  have hed : (cornerLowerEquiv (A := A)) (compress hp.one_sub x) = d := by
    change (compress hp.one_sub x).val 1 1 = d
    rw [val_compress]
    simp [x, Matrix.mul_apply]
  have h_core_a : IsCoreInvertible (compress hp x) ↔ IsCoreInvertible a := by
    rw [← hea]; exact (isCoreInvertible_starRingEquiv_iff (cornerUpperEquiv (A := A))).symm
  have h_core_d : IsCoreInvertible (compress hp.one_sub x) ↔
      IsCoreInvertible d := by
    rw [← hed]; exact (isCoreInvertible_starRingEquiv_iff (cornerLowerEquiv (A := A))).symm
  have h_api : drazinSpectralIdempotent (compress hp x).val * (p * x * (1 - p)) = 0 ↔
      drazinSpectralIdempotent a * b = 0 := by
    have hcomp_eq : (compress hp x).val = upperTriMatrix a 0 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply]
    have hpbq : p * x * (1 - p) = upperTriMatrix 0 b 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [p, x, Matrix.mul_apply]
    have hprod_eq :
        drazinSpectralIdempotent (compress hp x).val * (p * x * (1 - p)) =
          upperTriMatrix 0 (drazinSpectralIdempotent a * b) 0 := by
      rw [hcomp_eq, hpbq, drazinSpectralIdempotent_def, drazinSpectralIdempotent_def,
        drazinInverse_upperTriMatrix_left]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sub_mul]
    rw [hprod_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1) h
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  rw [hpeirce, h_core_a, h_core_d, h_api]

/-- `2 × 2` upper-triangular pseudo-core invertibility criterion over any unital `StarRing`:
`x = upperTriMatrix a b d` is pseudo-core invertible with `(pseudoCoreInverse x) 1 0 = 0` if and
only if `a` and `d` are pseudo-core invertible and
`∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i) = 0`
for some `m ≥ posDrazinIndex a`. -/
theorem isPseudoCoreInvertible_matrix_upper_iff (a b d : A) :
    (IsPseudoCoreInvertible (upperTriMatrix a b d) ∧
        pseudoCoreInverse (upperTriMatrix a b d) 1 0 = 0) ↔
      (IsPseudoCoreInvertible a ∧ IsPseudoCoreInvertible d ∧
        ∃ m : ℕ, posDrazinIndex a ≤ m ∧
          ∑ i ∈ Finset.Icc 1 m,
            a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i) = 0) := by
  set p := upperTriMatrix (1 : A) 0 0
  have hp := isStarProjection_upperTriProj (A := A)
  set x := upperTriMatrix a b d
  have hx_tri : (1 - p) * x * p = 0 :=
    (one_sub_upperTriProj_mul_eq_zero_iff x).mpr (upperTriMatrix_apply_one_zero a b d)
  have hpeirce := isPseudoCoreInvertible_peirce_upper_iff hp hx_tri
  rw [one_sub_upperTriProj_mul_eq_zero_iff] at hpeirce
  have hea : (cornerUpperEquiv (A := A)) (compress hp x) = a := by
    change (compress hp x).val 0 0 = a
    rw [val_compress]
    simp [x, Matrix.mul_apply]
  have hed : (cornerLowerEquiv (A := A)) (compress hp.one_sub x) = d := by
    change (compress hp.one_sub x).val 1 1 = d
    rw [val_compress]
    simp [x, Matrix.mul_apply]
  have h_pc_a : IsPseudoCoreInvertible (compress hp x) ↔
      IsPseudoCoreInvertible a := by
    rw [← hea]; exact (isPseudoCoreInvertible_starRingEquiv_iff (cornerUpperEquiv (A := A))).symm
  have h_pc_d : IsPseudoCoreInvertible (compress hp.one_sub x) ↔
      IsPseudoCoreInvertible d := by
    rw [← hed]; exact (isPseudoCoreInvertible_starRingEquiv_iff (cornerLowerEquiv (A := A))).symm
  have h_idx_a : posDrazinIndex (compress hp x) = posDrazinIndex a := by
    rw [← hea]; exact (posDrazinIndex_starRingEquiv (cornerUpperEquiv (A := A)) _).symm
  have h_sum_iff : ∀ m : ℕ,
      (∑ i ∈ Finset.Icc 1 m,
          (compress hp x).val ^ (i - 1) *
            drazinSpectralIdempotent (compress hp x).val *
            (p * x * (1 - p)) *
            (compress hp.one_sub x).val ^ (m - i) = 0) ↔
        (∑ i ∈ Finset.Icc 1 m,
          a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i) = 0) := fun m ↦ by
    have hcomp_a : (compress hp x).val = upperTriMatrix a 0 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply]
    have hcomp_d : (compress hp.one_sub x).val = upperTriMatrix 0 0 d := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply]
    have hpbq : p * x * (1 - p) = upperTriMatrix 0 b 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [p, x, Matrix.mul_apply]
    have hterm : ∀ i : ℕ,
        (compress hp x).val ^ (i - 1) *
          drazinSpectralIdempotent (compress hp x).val *
          (p * x * (1 - p)) *
          (compress hp.one_sub x).val ^ (m - i) =
        upperTriMatrix 0 (a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i)) 0 := by
      intro i
      rw [hcomp_a, hcomp_d, hpbq, drazinSpectralIdempotent_def, drazinSpectralIdempotent_def,
        drazinInverse_upperTriMatrix_left]
      have hleft : (upperTriMatrix a 0 0) ^ (i - 1) *
          (1 - upperTriMatrix a 0 0 * upperTriMatrix (drazinInverse a) 0 0) *
          upperTriMatrix 0 b 0 =
          upperTriMatrix 0 (a ^ (i - 1) * (1 - a * drazinInverse a) * b) 0 := by
        rcases hi_sub : i - 1 with _ | k
        · ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, sub_mul]
        · rw [upperTriMatrix_pow_left a (Nat.succ_pos k)]
          ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, sub_mul, mul_sub]
      rw [hleft]
      rcases hm_sub : m - i with _ | r
      · ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply]
      · rw [upperTriMatrix_pow_right d (Nat.succ_pos r)]
        ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply]
    have hsum_mat :
        (∑ i ∈ Finset.Icc 1 m,
          (compress hp x).val ^ (i - 1) *
            drazinSpectralIdempotent (compress hp x).val *
            (p * x * (1 - p)) *
            (compress hp.one_sub x).val ^ (m - i)) =
          upperTriMatrix 0 (∑ i ∈ Finset.Icc 1 m,
            a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i)) 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      induction Finset.Icc 1 m using Finset.induction_on with
      | empty => ext u v; fin_cases u <;> fin_cases v <;> simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
        ext u v; fin_cases u <;> fin_cases v <;> simp
    rw [hsum_mat]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1) h
    · ext u v; fin_cases u <;> fin_cases v <;> simp [h]
  rw [hpeirce, h_pc_a, h_pc_d, h_idx_a]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun m ↦ and_congr_right fun _ ↦ h_sum_iff m

end MatrixUpperTriangular

end Papers.arxiv_2209_10124
