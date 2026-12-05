module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On the principal minors of
   the powers of a matrix", arXiv:2204.07885, https://arxiv.org/abs/2204.07885. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_07885.SubmatrixPowerSeries

import PaperLib.LinearAlgebra.Matrix.VanishingPrincipalMinor

/-!
# Off-Diagonal Entries of Matrix Powers and Quasiprincipal Minors

This module formalizes the off-diagonal counterpart of the principal-minor power theorem from
Section 5 of Darij Grinberg's *On the principal minors of the powers of a matrix*
(`arXiv:2204.07885v1`) under standard Lean axioms:

1. **Row-modified resolvent adjugate expansion**:
   For an `n × n` matrix `A : Matrix (Fin n) (Fin n) R` over a commutative ring `R` and distinct
   indices `i ≠ j` in `Fin n`, replacing the `j`-th row of the resolvent matrix
   `B = resolventPowerSeries A` ($I_n - t A$) by the standard basis vector `Pi.single i 1` produces
   a matrix `B'` satisfying `(resolventPowerSeries A).adjugate i j = B'.det`. Decomposing
   `B' = A' + I'` into the row-modified matrix `A'` of `-t A` plus the `j`-deficient identity
   diagonal matrix `I'`, applying `det_add_diagonal_compl`, eliminating vanishing rows when
   `i ∉ P`, and performing Laplace expansion along the `j`-th row on each surviving subset `P` with
   `i ∈ P` and `j ∈ P` expresses `B'.det` as a signed formal power series combination of
   `(i, j)`-quasiprincipal minors $\det(\mathrm{sub}_{P \setminus \{j\}}^{P \setminus \{i\}} A)$.
   Consequently, every formal power series coefficient of `(resolventPowerSeries A).adjugate i j`
   lies in `quasiprincipalMinorSubmodule A i j` ($\mathcal{K}_{i,j}$).
2. **Off-diagonal entries of `A ^ m` in $\mathcal{P} \cdot \mathcal{K}_{i,j}$**:
   Combining `(resolventPowerSeries A)⁻¹ i j = (Ring.inverse (resolventPowerSeries A).det) *
   ((resolventPowerSeries A).adjugate i j)` with closure of
   `Ring.inverse (resolventPowerSeries A).det` over `principalMinorSubring A` ($\mathcal{P}$)
   proves that `(A ^ m) i j` belongs to the `ℤ`-submodule product
   `Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
   quasiprincipalMinorSubmodule A i j`, which coincides as a subset of `R` (and as a `ℤ`-submodule
   via restriction of scalars) with
   `Submodule.span (principalMinorSubring A) (quasiprincipalMinors A i j)`.
3. **Asymmetric `3 × 3` integral witness and sharpness of $\mathcal{K}_{i,j}$**:
   A concrete nonsingular asymmetric `3 × 3` matrix over `ℤ` with `A 0 1 = 2` and `(A ^ 2) 0 1 = 9`
   witnesses the theorem on a non-degenerate matrix while showing that `(A ^ 2) 0 1` does not lie
   in the `principalMinorSubring A`-submodule spanned by the `1 × 1` entry `A 0 1` alone, so
   higher-order `(0, 1)`-quasiprincipal minors are genuinely required.

## Main declarations

All declarations live in `namespace Papers.arxiv_2204_07885`:

* `adjugate_resolventPowerSeries_eq_det_submatrix`,
  `adjugate_resolventPowerSeries_eq_det_updateRow`,
  `coeff_adjugate_resolventPowerSeries_offDiag_mem`
* `pow_apply_offDiag_mem_mul_quasiprincipalMinorSubmodule`
* `restrictScalars_span_quasiprincipalMinors_eq_mul`,
  `coe_mul_quasiprincipalMinorSubmodule_eq_span`,
  `pow_apply_offDiag_mem_span_quasiprincipalMinors`
* `offDiag_pow_fin_three_int_witness`

## Source correspondence

* Section 5 (`main.tex`, lines 665–822):
  - Equation  (lines 699–702):
    `adjugate_resolventPowerSeries_eq_det_submatrix`.
  - Equation  and row-modified resolvent adjugate proof
    (lines 708–821):
    `adjugate_resolventPowerSeries_eq_det_updateRow`,
    `coeff_adjugate_resolventPowerSeries_offDiag_mem`.
  - Theorem 5.1 /  (lines 665–688 & 820–822):
    `pow_apply_offDiag_mem_mul_quasiprincipalMinorSubmodule`,
    `restrictScalars_span_quasiprincipalMinors_eq_mul`,
    `coe_mul_quasiprincipalMinorSubmodule_eq_span`,
    `pow_apply_offDiag_mem_span_quasiprincipalMinors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07885

open Matrix

/-! ### Row-modified resolvent Laplace and diagonal-perturbation expansion -/

section RowModifiedResolvent

/-- Cofactor submatrix formula for the `(i, j)`-th entry of the adjugate of
`resolventPowerSeries A` on `Fin (n + 1)`. -/
theorem adjugate_resolventPowerSeries_eq_det_submatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    (resolventPowerSeries A).adjugate i j =
      (-1) ^ (j + i : ℕ) * ((resolventPowerSeries A).submatrix j.succAbove i.succAbove).det :=
  adjugate_fin_succ_eq_det_submatrix (resolventPowerSeries A) i j

/-- Row-replacement determinant identity for `(resolventPowerSeries A).adjugate i j`: replacing
the `j`-th row of `resolventPowerSeries A` by `Pi.single i 1` has determinant equal to
`(resolventPowerSeries A).adjugate i j`. -/
theorem adjugate_resolventPowerSeries_eq_det_updateRow {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (resolventPowerSeries A).adjugate i j =
      ((resolventPowerSeries A).updateRow j (Pi.single i 1)).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  rw [adjugate_resolventPowerSeries_eq_det_submatrix, det_succ_row _ j]
  simp only [updateRow_self, submatrix_updateRow_succAbove]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro c hci
    rw [Pi.single_eq_of_ne hci, mul_zero, zero_mul]

private noncomputable def rowModNegTA {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : Matrix (Fin n) (Fin n) (PowerSeries R) :=
  (-A.map fun a ↦ PowerSeries.C a * PowerSeries.X).updateRow j (Pi.single i 1)

private noncomputable def rowModDiag {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    Matrix (Fin n) (Fin n) (PowerSeries R) :=
  diagonal fun k : Fin n ↦ if k = j then 0 else 1

private noncomputable def rowModResolvent {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : Matrix (Fin n) (Fin n) (PowerSeries R) :=
  (resolventPowerSeries A).updateRow j (Pi.single i 1)

private lemma rowModResolvent_eq_add {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rowModResolvent A i j = rowModNegTA A i j + rowModDiag j := by
  refine Matrix.ext fun u v ↦ ?_
  by_cases huj : u = j
  · subst huj
    by_cases hv : v = u
    · subst hv
      simp [rowModResolvent, rowModNegTA, rowModDiag]
    · simp [rowModResolvent, rowModNegTA, rowModDiag, diagonal_apply_ne _ (Ne.symm hv)]
  · by_cases huv : u = v
    · subst huv
      simp only [rowModResolvent, rowModNegTA, rowModDiag, Matrix.add_apply, updateRow_ne huj,
        resolventPowerSeries_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.one_apply_eq,
        diagonal_apply_eq, ite_eq_right huj]
      ring
    · simp only [rowModResolvent, rowModNegTA, rowModDiag, Matrix.add_apply, updateRow_ne huj,
        resolventPowerSeries_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.one_apply_ne huv,
        diagonal_apply_ne _ huv]
      ring

private lemma det_rowModResolvent_eq_sum_filter {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (rowModResolvent A i j).det =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Fin n) ↦ i ∈ P ∧ j ∈ P),
        (rowModNegTA A i j).principalMinor P := by
  rw [rowModResolvent_eq_add, rowModDiag, det_add_diagonal_compl]
  have hsub : Finset.univ.filter (fun P : Finset (Fin n) ↦ i ∈ P ∧ j ∈ P) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hjP : j ∈ P := (Finset.mem_filter.mp hP).2.2
    have hprod : (∏ k ∈ Pᶜ, (if k = j then (0 : PowerSeries R) else 1)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ Finset.mem_compl.mp hk (h ▸ hjP)
      exact ite_eq_right hkj
    rw [hprod, mul_one]
  · intro P _ hPnot
    by_cases hjP : j ∈ P
    · have hiP : i ∉ P := fun hiP ↦ hPnot (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hiP, hjP⟩)
      have hpm : (rowModNegTA A i j).principalMinor P = 0 := by
        refine principalMinor_eq_zero_of_row_eq_zero hjP fun v hv ↦ ?_
        have hvi : v ≠ i := fun h ↦ hiP (h ▸ hv)
        simp [rowModNegTA, Pi.single_eq_of_ne hvi]
      rw [hpm, zero_mul]
    · have hprod : (∏ k ∈ Pᶜ, (if k = j then (0 : PowerSeries R) else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hjP) (ite_eq_left rfl)
      rw [hprod, mul_zero]

private lemma principalMinor_rowModNegTA_eq {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n}
    {P : Finset (Fin n)} (hiP : i ∈ P) (hjP : j ∈ P) :
    ∃ s : ℕ,
      (rowModNegTA A i j).principalMinor P =
        (-1 : PowerSeries R) ^ s *
          ((-PowerSeries.X) ^ (P.card - 1) *
            PowerSeries.C ((orderedSquareSubmatrix A (P.erase j) (P.erase i)
              (by rw [Finset.card_erase_of_mem hjP, Finset.card_erase_of_mem hiP])).det)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨j, hjP⟩).ne'
  let eP : Fin (r + 1) ↪o Fin n := P.orderEmbOfFin hr
  let rj : Fin (r + 1) := (P.orderIsoOfFin hr).symm ⟨j, hjP⟩
  let ci : Fin (r + 1) := (P.orderIsoOfFin hr).symm ⟨i, hiP⟩
  have hrj : eP rj = j := by
    dsimp only [eP, rj]
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp
  have hci : eP ci = i := by
    dsimp only [eP, ci]
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp
  refine ⟨(rj : ℕ) + (ci : ℕ), ?_⟩
  rw [← det_orderedSquareSubmatrix_self, orderedSquareSubmatrix_def]
  let castP : Fin (r + 1) ≃ Fin P.card := finCongr hr.symm
  have hsubP :
      ((rowModNegTA A i j).submatrix (P.orderEmbOfFin rfl) (P.orderEmbOfFin rfl)).submatrix
        castP castP = (rowModNegTA A i j).submatrix eP eP := by
    refine Matrix.ext fun x y ↦ ?_
    simp only [submatrix_apply]
    congr 1
  rw [← det_submatrix_equiv_self castP, hsubP, det_succ_row _ rj, Fintype.sum_eq_single ci]
  · have hentry : (rowModNegTA A i j).submatrix eP eP rj ci = 1 := by
      simp [rowModNegTA, hrj, hci]
    rw [hentry, mul_one, submatrix_submatrix]
    have hj_card : (P.erase j).card = r := by rw [Finset.card_erase_of_mem hjP, hr]; rfl
    have hi_card : (P.erase i).card = r := by rw [Finset.card_erase_of_mem hiP, hr]; rfl
    have hrow : (eP ∘ rj.succAbove : Fin r → Fin n) = (P.erase j).orderEmbOfFin hj_card := by
      refine Finset.orderEmbOfFin_unique hj_card (fun x ↦ ?_)
        (eP.strictMono.comp (Fin.strictMono_succAbove rj))
      refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem P hr (rj.succAbove x)⟩
      rw [← hrj]
      exact eP.injective.ne (Fin.succAbove_ne rj x)
    have hcol : (eP ∘ ci.succAbove : Fin r → Fin n) = (P.erase i).orderEmbOfFin hi_card := by
      refine Finset.orderEmbOfFin_unique hi_card (fun y ↦ ?_)
        (eP.strictMono.comp (Fin.strictMono_succAbove ci))
      refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem P hr (ci.succAbove y)⟩
      rw [← hci]
      exact eP.injective.ne (Fin.succAbove_ne ci y)
    rw [hrow, hcol]
    have hcard : (P.erase j).card = (P.erase i).card :=
      by rw [Finset.card_erase_of_mem hjP, Finset.card_erase_of_mem hiP]
    let castR : Fin r ≃ Fin (P.erase j).card := finCongr hj_card.symm
    have hsubR :
        (orderedSquareSubmatrix ((-PowerSeries.X : PowerSeries R) • A.map PowerSeries.C)
          (P.erase j) (P.erase i) hcard).submatrix castR castR =
          (rowModNegTA A i j).submatrix
            ((P.erase j).orderEmbOfFin hj_card) ((P.erase i).orderEmbOfFin hi_card) := by
      refine Matrix.ext fun x y ↦ ?_
      simp only [submatrix_apply, orderedSquareSubmatrix_apply]
      have hx : (P.erase j).orderEmbOfFin rfl (castR x) =
          (P.erase j).orderEmbOfFin hj_card x :=
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [castR])
      have hy : (P.erase i).orderEmbOfFin hcard.symm (castR y) =
          (P.erase i).orderEmbOfFin hi_card y :=
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [castR])
      rw [hx, hy]
      have hxj : (P.erase j).orderEmbOfFin hj_card x ≠ j :=
        Finset.ne_of_mem_erase (Finset.orderEmbOfFin_mem (P.erase j) hj_card x)
      simp only [rowModNegTA, updateRow_ne hxj, Matrix.neg_apply, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    congr 1
    rw [← hsubR, det_submatrix_equiv_self castR, orderedSquareSubmatrix_smul,
      orderedSquareSubmatrix_map, det_smul, Fintype.card_fin]
    congr 1
    · rw [Finset.card_erase_of_mem hjP]
    · rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  · intro c hci_ne
    have hceP : eP c ≠ i := by
      rw [← hci]
      exact eP.injective.ne hci_ne
    have hentry : (rowModNegTA A i j).submatrix eP eP rj c = 0 := by
      simp [rowModNegTA, hrj, Pi.single_eq_of_ne hceP]
    rw [hentry, mul_zero, zero_mul]

/-- For distinct indices `i ≠ j` in `Fin n`, every formal power series coefficient of the
`(i, j)`-th entry of `(resolventPowerSeries A).adjugate` belongs to
`quasiprincipalMinorSubmodule A i j`. -/
theorem coeff_adjugate_resolventPowerSeries_offDiag_mem {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    PowerSeries.coeff k ((resolventPowerSeries A).adjugate i j) ∈
      quasiprincipalMinorSubmodule A i j := by
  rw [adjugate_resolventPowerSeries_eq_det_updateRow, ← show rowModResolvent A i j =
      (resolventPowerSeries A).updateRow j (Pi.single i 1) from rfl,
    det_rowModResolvent_eq_sum_filter, map_sum]
  refine (quasiprincipalMinorSubmodule A i j).sum_mem fun P hP ↦ ?_
  obtain ⟨hiP, hjP⟩ := (Finset.mem_filter.mp hP).2
  obtain ⟨s, hs⟩ := principalMinor_rowModNegTA_eq A hiP hjP
  have hIJ : IsQuasiprincipalMinorPair i j (P.erase j) (P.erase i) :=
    (isQuasiprincipalMinorPair_iff_exists_erase hij _ _).mpr ⟨P, hiP, hjP, rfl, rfl⟩
  have hmem : (orderedSquareSubmatrix A (P.erase j) (P.erase i) hIJ.2.2.1).det ∈
      quasiprincipalMinorSubmodule A i j :=
    det_orderedSquareSubmatrix_mem_quasiprincipalMinorSubmodule A hIJ
  let d : R := (orderedSquareSubmatrix A (P.erase j) (P.erase i) hIJ.2.2.1).det
  have hterm :
      (-1 : PowerSeries R) ^ s * ((-PowerSeries.X) ^ (P.card - 1) * PowerSeries.C d) =
        PowerSeries.C ((-1 : R) ^ (s + (P.card - 1)) * d) * PowerSeries.X ^ (P.card - 1) := by
    rw [pow_add, map_mul, map_mul, map_pow, map_pow, map_neg, map_one]
    ring
  rw [hs]
  change PowerSeries.coeff k ((-1 : PowerSeries R) ^ s *
      ((-PowerSeries.X) ^ (P.card - 1) * PowerSeries.C d)) ∈ quasiprincipalMinorSubmodule A i j
  rw [hterm, PowerSeries.coeff_C_mul_X_pow]
  split_ifs
  · have hsmul : (-1 : R) ^ (s + (P.card - 1)) * d = ((-1 : ℤ) ^ (s + (P.card - 1))) • d := by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hsmul]
    exact (quasiprincipalMinorSubmodule A i j).smul_mem _ hmem
  · exact (quasiprincipalMinorSubmodule A i j).zero_mem

end RowModifiedResolvent

/-! ### Off-diagonal entries of matrix powers in $\mathcal{P} \cdot \mathcal{K}_{i,j}$ -/

section OffDiagonalPowers

/-- Every off-diagonal entry `(A ^ m) i j` (`i ≠ j`) of the `m`-th power of an `n × n` matrix `A`
over a commutative ring `R` belongs to the `ℤ`-submodule product of `principalMinorSubring A` and
`quasiprincipalMinorSubmodule A i j`. -/
theorem pow_apply_offDiag_mem_mul_quasiprincipalMinorSubmodule {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (A ^ m) i j ∈
      Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
        quasiprincipalMinorSubmodule A i j := by
  rw [← coeff_inv_resolventPowerSeries A m i j,
    inv_resolventPowerSeries_apply_eq_ringInverse_det_mul_adjugate A i j, PowerSeries.coeff_mul]
  refine (Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
      quasiprincipalMinorSubmodule A i j).sum_mem fun p _ ↦ ?_
  refine Submodule.mul_mem_mul ?_ (coeff_adjugate_resolventPowerSeries_offDiag_mem A hij p.2)
  rw [Subalgebra.mem_toSubmodule, mem_subalgebraOfSubring]
  exact coeff_ringInverse_det_resolventPowerSeries_mem_principalMinorSubring A p.1

/-- Restricting scalars to `ℤ` identifies the `principalMinorSubring A`-submodule spanned by
`quasiprincipalMinors A i j` with the `ℤ`-submodule product
`Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
quasiprincipalMinorSubmodule A i j`. -/
theorem restrictScalars_span_quasiprincipalMinors_eq_mul {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Submodule.span (principalMinorSubring A) (quasiprincipalMinors A i j)).restrictScalars ℤ =
      Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
        quasiprincipalMinorSubmodule A i j := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro s hs
      rw [← one_mul s]
      exact Submodule.mul_mem_mul
        (by
          rw [Subalgebra.mem_toSubmodule, mem_subalgebraOfSubring]
          exact (principalMinorSubring A).one_mem)
        (subset_quasiprincipalMinorSubmodule A i j hs)
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      exact Submodule.add_mem _ hy hz
    · intro p y _ hy
      change (p : R) * y ∈ _
      refine Submodule.mul_induction_on hy (fun q hq k hk ↦ ?_) (fun u v hu hv ↦ ?_)
      · rw [← mul_assoc]
        refine Submodule.mul_mem_mul ?_ hk
        rw [Subalgebra.mem_toSubmodule, mem_subalgebraOfSubring] at hq ⊢
        exact (principalMinorSubring A).mul_mem p.2 hq
      · rw [mul_add]
        exact Submodule.add_mem _ hu hv
  · refine Submodule.mul_le.mpr fun p hp k hk ↦ ?_
    rw [Subalgebra.mem_toSubmodule, mem_subalgebraOfSubring] at hp
    have hk_span : k ∈ Submodule.span (principalMinorSubring A) (quasiprincipalMinors A i j) := by
      have hle : quasiprincipalMinorSubmodule A i j ≤
          (Submodule.span (principalMinorSubring A)
            (quasiprincipalMinors A i j)).restrictScalars ℤ := by
        rw [quasiprincipalMinorSubmodule_def]
        exact Submodule.span_le.mpr fun s hs ↦ Submodule.subset_span hs
      exact hle hk
    rw [Submodule.restrictScalars_mem]
    exact (Submodule.span (principalMinorSubring A) (quasiprincipalMinors A i j)).smul_mem
      ⟨p, hp⟩ hk_span

/-- Underlying-set equality between the `ℤ`-submodule product
`Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
quasiprincipalMinorSubmodule A i j` and the `principalMinorSubring A`-submodule spanned by
`quasiprincipalMinors A i j`. -/
theorem coe_mul_quasiprincipalMinorSubmodule_eq_span {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
        quasiprincipalMinorSubmodule A i j : Submodule ℤ R) : Set R) =
      (Submodule.span (principalMinorSubring A) (quasiprincipalMinors A i j) : Set R) := by
  rw [← restrictScalars_span_quasiprincipalMinors_eq_mul A i j]
  rfl

/-- Every off-diagonal entry `(A ^ m) i j` (`i ≠ j`) of the `m`-th power of an `n × n` matrix `A`
over a commutative ring `R` belongs to the `principalMinorSubring A`-submodule spanned by
`quasiprincipalMinors A i j`. -/
theorem pow_apply_offDiag_mem_span_quasiprincipalMinors {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (A ^ m) i j ∈ Submodule.span (principalMinorSubring A) (quasiprincipalMinors A i j) := by
  rw [← SetLike.mem_coe, ← coe_mul_quasiprincipalMinorSubmodule_eq_span A i j, SetLike.mem_coe]
  exact pow_apply_offDiag_mem_mul_quasiprincipalMinorSubmodule A m hij

end OffDiagonalPowers

/-! ### Asymmetric `3 × 3` integral witness and sharpness of $\mathcal{K}_{i,j}$ -/

section Witness

private def offDiagWitnessMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2

/-- Concrete nonsingular asymmetric `3 × 3` matrix `A` over `ℤ` demonstrating non-vacuity of the
off-diagonal power inclusion and sharpness of the full quasiprincipal-minor generating set:
`A` satisfies `Aᵀ ≠ A`, `A.det = 4`, `A 0 1 = 2`, and `(A ^ 2) 0 1 = 9`, so `(A ^ 2) 0 1` lies in
`Submodule.span (principalMinorSubring A) (quasiprincipalMinors A 0 1)` by
`pow_apply_offDiag_mem_span_quasiprincipalMinors`, yet does not lie in the
`principalMinorSubring A`-submodule spanned by `A 0 1` alone. -/
theorem offDiag_pow_fin_three_int_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      Aᵀ ≠ A ∧
      A.det = 4 ∧
      A 0 1 = 2 ∧
      (A ^ 2) 0 1 = 9 ∧
      (A ^ 2) 0 1 ∈
        Subalgebra.toSubmodule (subalgebraOfSubring (principalMinorSubring A)) *
          quasiprincipalMinorSubmodule A 0 1 ∧
      (A ^ 2) 0 1 ∈ Submodule.span (principalMinorSubring A) (quasiprincipalMinors A 0 1) ∧
      (A ^ 2) 0 1 ∉ Submodule.span (principalMinorSubring A) ({A 0 1} : Set ℤ) := by
  let A := offDiagWitnessMatrix
  have hne : (0 : Fin 3) ≠ 1 := by decide
  have asymm : Aᵀ ≠ A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, offDiagWitnessMatrix] at h01
  have hdet : A.det = 4 := by
    rw [det_fin_three]
    norm_num [A, offDiagWitnessMatrix]
  have h01 : A 0 1 = 2 := rfl
  have hsq : (A ^ 2) 0 1 = 9 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [A, offDiagWitnessMatrix]
  have hnot_single :
      (A ^ 2) 0 1 ∉ Submodule.span (principalMinorSubring A) ({A 0 1} : Set ℤ) := by
    intro hmem
    have hdvd :
        ∀ x ∈ Submodule.span (principalMinorSubring A) ({A 0 1} : Set ℤ), (2 : ℤ) ∣ x := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro s hs
        rw [Set.mem_singleton_iff.mp hs, h01]
      · exact dvd_zero 2
      · intro u v _ _ hu hv
        exact dvd_add hu hv
      · intro p u _ hu
        exact dvd_mul_of_dvd_right hu (p : ℤ)
    have h9 : (2 : ℤ) ∣ 9 := hsq ▸ hdvd _ hmem
    omega
  exact ⟨A, asymm, hdet, h01, hsq,
    pow_apply_offDiag_mem_mul_quasiprincipalMinorSubmodule A 2 hne,
    pow_apply_offDiag_mem_span_quasiprincipalMinors A 2 hne,
    hnot_single⟩

end Witness

end Papers.arxiv_2204_07885
