module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2204_00066.BorodinRecursion

import Papers.arxiv_2204_00066.LowestPower

/-!
# Quotient Polynomials $R_\lambda(q)$, Degree, Corner Recursion, and Strict Positivity

This module formalizes Section 5 (`Theorem 5.1`, `Theorem 5.2`, `Corollary 5.3`, the repaired
line 404 example, and Erratum 6) and the strict positivity part of `Proposition 3.3(b)` for
$R_\lambda(q)$ of `main.tex` (`arXiv:2204.00066v1`).

## Main declarations

- **Unification of `dVal` and `dStat` and uniqueness of `rPoly`**:
  `dVal_eq_dStat`, `X_pow_dStat_mul_rPoly`, `pPoly_eq_X_pow_dStat_mul_qPoly_pow_mul_rPoly`,
  `rPoly_eq_pPoly_divByMonic_dStat`, `eq_dStat_eStat_rPoly_of_factor`.
- **Degree of `rPoly`**: `natDegree_rPoly`, `degree_rPoly`.
- **Corner recursion for `rPoly`**: `rTerm`, `rTerm_def`, `parts_count_zero_eq_zero`,
  `rPoly_eq_sum_rTerm`, `rPoly_recursion`, `rPoly_recursion_sortedCorners`,
  `one_sub_X_mul_rPoly_eq`, `algebraMap_rPoly_eq_sum_ratFunc`,
  `algebraMap_rPoly_eq_sum_ratFunc_sortedCorners`.
- **Strict positivity of all coefficients up to degree**:
  `coeff_rPoly_pos_of_le_degRStat`, `coeff_rPoly_pos_of_le_natDegree`,
  `coeff_rPoly_pos_iff_le_natDegree`, `coeff_rPoly_pos_iff_le_degRStat`.
- **Constant term**: `eval_zero_rPoly`, `coeff_zero_rPoly`.
- **Two-row-width example and Erratum 6 witness**:
  `twoPowOnePow`, `twoPowOnePow_parts`, `rPoly_twoPowOnePow`, `rPoly_twoPowOnePow_zero_left`,
  `rPoly_twoPowOnePow_zero_right`, `rPoly_twoPowOnePow_one_one`, `rPoly_twoPowOnePow_one_three`,
  `rPoly_twoPowOnePow_two_one`, `rPoly_twoPowOnePow_two_two`, `erratum_line404_two_sq_one_sq`.

## Source correspondence

Source file: `main.tex`:

- Section 3 (, line 322): `Proposition 3.3(b)` strict positivity for
  `rPoly lam` (`coeff_rPoly_pos_of_le_degRStat`, `coeff_rPoly_pos_of_le_natDegree`,
  `coeff_rPoly_pos_iff_le_natDegree`).
- Section 5 (, lines 394–420):
  - `Theorem 5.1` (, Eq. `(8)`): `natDegree_rPoly`, `degree_rPoly`.
  - `Theorem 5.2` (, Eq. `(9)`): `rTerm`, `rPoly_eq_sum_rTerm`,
    `rPoly_recursion`, `rPoly_recursion_sortedCorners`, `one_sub_X_mul_rPoly_eq`,
    `algebraMap_rPoly_eq_sum_ratFunc`, `algebraMap_rPoly_eq_sum_ratFunc_sortedCorners`.
  - `Corollary 5.3`: `eval_zero_rPoly`, `coeff_zero_rPoly`.
  - Line 404 Example (repaired): `twoPowOnePow`, `rPoly_twoPowOnePow`,
    `erratum_line404_two_sq_one_sq`.

## Formalization Notes

One statement discrepancy in Section 5 of `main.tex` is
documented and disproved here:

- **Erratum 6 (line 404)**: The printed example for $\lambda = 2^\alpha 1^\beta$ states
  $R_{2^\alpha 1^\beta} = q^\alpha R_{2^\alpha 1^{\beta - 1}} +
  (1 + q + \dots + q^\beta) R_{2^{\alpha - 1} 1^{\beta - 1}}$,
  erroneously writing $2^{\alpha - 1} 1^{\beta - 1}$ (of size $2\alpha + \beta - 3$) instead of
  $2^{\alpha - 1} 1^{\beta + 1}$ (of size $2\alpha + \beta - 1$) when a box is removed from a
  row of length $2$. Witnessed at $\alpha = \beta = 2$ by `erratum_line404_two_sq_one_sq`, where the
  repaired formula recovers $R_{2^2 1^2} = 1 + 3q + 7q^2 + 12q^3 + 13q^4 + 9q^5$ while the printed
  expression gives $1 + 3q + 4q^2 + 5q^3 + 6q^4 + 5q^5 \ne R_{2^2 1^2}$.
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

/-! ### Unification of `dVal` and `dStat`, and Uniqueness of `rPoly` -/

section Unification

/-- The $q$-valuation `dVal lam` of `pPoly lam` equals `dStat lam`. -/
theorem dVal_eq_dStat {n : ℕ} (lam : n.Partition) : dVal lam = dStat lam := by
  rw [dVal_def, pPoly_def, rootMultiplicity_zero_strictUpperJordanPoly]

/-- Factorization `Polynomial.X ^ dStat lam * rPoly lam = pDivQPow lam`. -/
theorem X_pow_dStat_mul_rPoly {n : ℕ} (lam : n.Partition) :
    Polynomial.X ^ dStat lam * rPoly lam = pDivQPow lam := by
  rw [← dVal_eq_dStat lam, X_pow_dVal_mul_rPoly]

/-- Exact factorization `pPoly lam = Polynomial.X ^ dStat lam * qPoly ^ eStat lam * rPoly lam`. -/
theorem pPoly_eq_X_pow_dStat_mul_qPoly_pow_mul_rPoly {n : ℕ} (lam : n.Partition) :
    pPoly lam = Polynomial.X ^ dStat lam * qPoly ^ eStat lam * rPoly lam := by
  rw [← dVal_eq_dStat lam, pPoly_eq_X_pow_mul_qPoly_pow_mul_rPoly]

/-- Expresses `rPoly lam` as the monic quotient
`pPoly lam /ₘ (Polynomial.X ^ dStat lam * qPoly ^ eStat lam)`. -/
theorem rPoly_eq_pPoly_divByMonic_dStat {n : ℕ} (lam : n.Partition) :
    rPoly lam = pPoly lam /ₘ (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) := by
  rw [← dVal_eq_dStat lam, rPoly_eq_pPoly_divByMonic]

/-- Uniqueness of the factorization $P_\lambda(q) = q^d Q^e R(q)$ under the non-vanishing
conditions $R(0) \ne 0$ and $R(1) \ne 0$. -/
theorem eq_dStat_eStat_rPoly_of_factor {n : ℕ} {lam : n.Partition} {d e : ℕ}
    {R : Polynomial ℤ} (hfac : pPoly lam = Polynomial.X ^ d * qPoly ^ e * R)
    (hR0 : R.eval 0 ≠ 0) (hR1 : R.eval 1 ≠ 0) :
    d = dStat lam ∧ e = eStat lam ∧ R = rPoly lam := by
  have hR_ne : R ≠ 0 := fun h ↦ hR0 (by simp [h])
  have hqe_ne : qPoly ^ e * R ≠ 0 := mul_ne_zero (pow_ne_zero _ qPoly_ne_zero) hR_ne
  have hqe_eval0 : (qPoly ^ e * R).eval 0 ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, qPoly_eval, zero_sub]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hR0
  have hd : d = dStat lam := by
    have hP0 : pPoly lam = (qPoly ^ e * R) * (Polynomial.X - Polynomial.C (0 : ℤ)) ^ d := by
      rw [hfac, Polynomial.C_0, sub_zero]
      ring
    have hmul := congrArg (fun p : Polynomial ℤ ↦ p.rootMultiplicity 0) hP0
    rw [← dVal_def, dVal_eq_dStat,
      Polynomial.rootMultiplicity_mul_X_sub_C_pow hqe_ne,
      Polynomial.rootMultiplicity_eq_zero hqe_eval0, zero_add] at hmul
    exact hmul.symm
  have hxR_ne : Polynomial.X ^ d * R ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hR_ne
  have hxR_eval1 : (Polynomial.X ^ d * R).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul]
    exact hR1
  have he : e = eStat lam := by
    have hP1 : pPoly lam = (Polynomial.X ^ d * R) * (Polynomial.X - Polynomial.C (1 : ℤ)) ^ e := by
      rw [hfac, ← qPoly_eq_X_sub_C]
      ring
    have hmul := congrArg (fun p : Polynomial ℤ ↦ p.rootMultiplicity 1) hP1
    rw [rootMultiplicity_one_pPoly lam,
      Polynomial.rootMultiplicity_mul_X_sub_C_pow hxR_ne,
      Polynomial.rootMultiplicity_eq_zero hxR_eval1, zero_add] at hmul
    exact hmul.symm
  have hR : R = rPoly lam := by
    have hmon : (Polynomial.X ^ dStat lam * qPoly ^ eStat lam : Polynomial ℤ).Monic :=
      (Polynomial.monic_X_pow _).mul (qPoly_monic.pow _)
    rw [rPoly_eq_pPoly_divByMonic_dStat, hfac, hd, he,
      Polynomial.mul_divByMonic_cancel_left R hmon]
  exact ⟨hd, he, hR⟩

end Unification

/-! ### Degree of $R_\lambda$ -/

section DegreeOfR

/-- The natural degree of `rPoly lam` equals `degRStat lam`. -/
theorem natDegree_rPoly {n : ℕ} (lam : n.Partition) : (rPoly lam).natDegree = degRStat lam := by
  have h1 := dVal_add_eStat_add_natDegree_rPoly lam
  have h2 := degPStat_eq_dStat_add_eStat_add_degRStat lam
  rw [dVal_eq_dStat] at h1
  omega

/-- The `WithBot ℕ` degree of `rPoly lam` equals `(degRStat lam : WithBot ℕ)`. -/
theorem degree_rPoly {n : ℕ} (lam : n.Partition) :
    (rPoly lam).degree = (degRStat lam : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (rPoly_ne_zero lam), natDegree_rPoly]

end DegreeOfR

/-! ### Corner Recursion for $R_\lambda$ -/

section RecursionForR

/-- The corner summand in the recursion for `rPoly lam`:
$q^{\lambda'_{c.2 + 2}} (1 + q + \dots + q^{\alpha_{c.2}}) R_{\lambda \downarrow_c}(q)$. -/
noncomputable def rTerm {n : ℕ} (lam : (n + 1).Partition)
    (c : (YoungDiagram.ofPartition lam).corners) : Polynomial ℤ :=
  Polynomial.X ^ colLen lam (c.1.2 + 1) *
    (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
    rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition

/-- Definitional unfolding of `rTerm`. -/
theorem rTerm_def {n : ℕ} (lam : (n + 1).Partition)
    (c : (YoungDiagram.ofPartition lam).corners) :
    rTerm lam c =
      Polynomial.X ^ colLen lam (c.1.2 + 1) *
        (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
        rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := rfl

/-- Every part of a partition is positive, so `0` has multiplicity `0` in `lam.parts`. -/
theorem parts_count_zero_eq_zero {n : ℕ} (lam : n.Partition) : lam.parts.count 0 = 0 :=
  Nat.Partition.count_parts_zero lam

private theorem borodinWeight_mul_pPoly_eq_mul_rTerm {n : ℕ} (lam : (n + 1).Partition)
    (c : (YoungDiagram.ofPartition lam).corners) :
    Matrix.borodinWeight lam c.1 * pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition =
      (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) * rTerm lam c := by
  have hc : (YoungDiagram.ofPartition lam).IsCorner c.1 := YoungDiagram.mem_corners.mp c.2
  rw [pPoly_eq_X_pow_dStat_mul_qPoly_pow_mul_rPoly hc.erasePartition, rTerm_def]
  rcases Nat.eq_zero_or_pos c.1.2 with hc2 | hc2
  · have he := eStat_erasePartition_of_zero hc hc2
    have hd := dStat_erasePartition_of_zero hc hc2
    have hle := card_parts_pred_add_colLen_one_le hc hc2
    have hN_le := lam.card_parts_le
    have hpos_card : 0 < lam.parts.card := by
      rw [← colLen_zero]
      have := ((isCorner_iff_colLen lam c.1).mp hc).1
      simpa [hc2] using this
    have hexp : ((n + 1) - colLen lam 0) + dStat hc.erasePartition = dStat lam + colLen lam 1 := by
      rw [colLen_zero]
      omega
    rw [borodinWeight_eq_colLen, ite_eq_left hc2, hc2, parts_count_zero_eq_zero,
      zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    calc
      Polynomial.X ^ ((n + 1) - colLen lam 0) *
          (Polynomial.X ^ dStat hc.erasePartition * qPoly ^ eStat hc.erasePartition *
            rPoly hc.erasePartition)
        = Polynomial.X ^ (((n + 1) - colLen lam 0) + dStat hc.erasePartition) *
            qPoly ^ eStat hc.erasePartition * rPoly hc.erasePartition := by rw [pow_add]; ring
      _ = Polynomial.X ^ (dStat lam + colLen lam 1) * qPoly ^ eStat lam *
            rPoly hc.erasePartition := by rw [hexp, he]
      _ = (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) *
            (Polynomial.X ^ colLen lam 1 * rPoly hc.erasePartition) := by rw [pow_add]; ring
  · have he := eStat_erasePartition_of_pos hc hc2
    have hd := dStat_erasePartition_of_pos hc hc2
    have hle := colLen_pred_add_colLen_succ_le hc hc2
    have hcol := colLen_eq_colLen_succ_add_count lam (c.1.2 - 1)
    rw [Nat.sub_add_cancel hc2] at hcol
    have hcnt : colLen lam (c.1.2 - 1) - colLen lam c.1.2 = lam.parts.count c.1.2 := by omega
    have hexp :
        (n - colLen lam (c.1.2 - 1)) + dStat hc.erasePartition =
          dStat lam + colLen lam (c.1.2 + 1) := by
      omega
    rw [borodinWeight_eq_qPoly_mul hc hc2, hcnt]
    calc
      qPoly * (Polynomial.X ^ (n - colLen lam (c.1.2 - 1)) *
          ∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
          (Polynomial.X ^ dStat hc.erasePartition * qPoly ^ eStat hc.erasePartition *
            rPoly hc.erasePartition)
        = Polynomial.X ^ ((n - colLen lam (c.1.2 - 1)) + dStat hc.erasePartition) *
            qPoly ^ (eStat hc.erasePartition + 1) *
            (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
            rPoly hc.erasePartition := by rw [pow_add, pow_succ]; ring
      _ = Polynomial.X ^ (dStat lam + colLen lam (c.1.2 + 1)) *
            qPoly ^ eStat lam *
            (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
            rPoly hc.erasePartition := by rw [hexp, he]
      _ = (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) *
            (Polynomial.X ^ colLen lam (c.1.2 + 1) *
              (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
              rPoly hc.erasePartition) := by rw [pow_add]; ring

/-- Corner recursion for `rPoly lam` expressed as the sum of `rTerm lam c` over corners. -/
theorem rPoly_eq_sum_rTerm {n : ℕ} (lam : (n + 1).Partition) :
    rPoly lam = ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, rTerm lam c := by
  have hfac_ne : (Polynomial.X ^ dStat lam * qPoly ^ eStat lam : Polynomial ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ qPoly_ne_zero)
  refine mul_left_cancel₀ hfac_ne ?_
  calc
    (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) * rPoly lam
      = pPoly lam := (pPoly_eq_X_pow_dStat_mul_qPoly_pow_mul_rPoly lam).symm
    _ = ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          Matrix.borodinWeight lam c.1 *
            pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := pPoly_succ lam
    _ = ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) * rTerm lam c :=
        Finset.sum_congr rfl fun c _ ↦ borodinWeight_mul_pPoly_eq_mul_rTerm lam c
    _ = (Polynomial.X ^ dStat lam * qPoly ^ eStat lam) *
          ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, rTerm lam c :=
        (Finset.mul_sum _ _ _).symm

/-- Corner recursion for `rPoly lam` over `(YoungDiagram.ofPartition lam).corners.attach`. -/
theorem rPoly_recursion {n : ℕ} (lam : (n + 1).Partition) :
    rPoly lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        Polynomial.X ^ colLen lam (c.1.2 + 1) *
          (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
          rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition :=
  rPoly_eq_sum_rTerm lam

/-- Corner recursion for `rPoly lam` indexed by the ordered corner list `sortedCorners lam`. -/
theorem rPoly_recursion_sortedCorners {n : ℕ} (lam : (n + 1).Partition) :
    rPoly lam =
      ∑ r : Fin (sortedCorners lam).length,
        Polynomial.X ^ colLen lam ((sortedCorners lam)[r].2 + 1) *
          (∑ i ∈ Finset.range (lam.parts.count (sortedCorners lam)[r].2 + 1), Polynomial.X ^ i) *
          rPoly (mem_sortedCorners.mp (List.getElem_mem r.isLt)).erasePartition := by
  rw [rPoly_recursion]
  symm
  refine Finset.sum_bij
    (fun r _ ↦ ⟨(sortedCorners lam)[r], YoungDiagram.mem_corners.mpr
      (mem_sortedCorners.mp (List.getElem_mem r.isLt))⟩) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_attach _ _
  · intro r₁ _ r₂ _ h
    have hval := congrArg Subtype.val h
    dsimp only at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff (sortedCorners_nodup lam)).mp hval)
  · intro c _
    obtain ⟨r, hr, hrc⟩ :=
      List.getElem_of_mem (mem_sortedCorners.mpr (YoungDiagram.mem_corners.mp c.2))
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, Subtype.ext hrc⟩
  · intro r _
    rfl

/-- Cleared-denominator corner recursion for `(1 - Polynomial.X) * rPoly lam`. -/
theorem one_sub_X_mul_rPoly_eq {n : ℕ} (lam : (n + 1).Partition) :
    (1 - Polynomial.X) * rPoly lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        Polynomial.X ^ colLen lam (c.1.2 + 1) *
          (1 - Polynomial.X ^ (lam.parts.count c.1.2 + 1)) *
          rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by
  rw [rPoly_recursion lam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hgeom : ((1 : Polynomial ℤ) - Polynomial.X) *
      (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) =
      1 - Polynomial.X ^ (lam.parts.count c.1.2 + 1) := by
    rw [← neg_sub (Polynomial.X : Polynomial ℤ) 1, neg_mul, mul_geom_sum, neg_sub]
  calc
    (1 - Polynomial.X) * (Polynomial.X ^ colLen lam (c.1.2 + 1) *
        (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
        rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition)
      = Polynomial.X ^ colLen lam (c.1.2 + 1) *
          (((1 : Polynomial ℤ) - Polynomial.X) *
            (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i)) *
          rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by ring
    _ = Polynomial.X ^ colLen lam (c.1.2 + 1) *
          (1 - Polynomial.X ^ (lam.parts.count c.1.2 + 1)) *
          rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by rw [hgeom]

private theorem one_sub_X_ratFunc_ne_zero : (1 - RatFunc.X : RatFunc ℤ) ≠ 0 := by
  intro h
  have hmap : algebraMap (Polynomial ℤ) (RatFunc ℤ) ((1 : Polynomial ℤ) - Polynomial.X) = 0 := by
    simpa only [map_sub, map_one, RatFunc.algebraMap_X] using h
  have hinj : (1 : Polynomial ℤ) - Polynomial.X = 0 :=
    (IsFractionRing.injective (Polynomial ℤ) (RatFunc ℤ)) (by simpa only [map_zero] using hmap)
  have hev := congrArg (Polynomial.eval (0 : ℤ)) hinj
  simp at hev

/-- Rational-function form of the corner recursion for `rPoly lam` in `RatFunc ℤ`. -/
theorem algebraMap_rPoly_eq_sum_ratFunc {n : ℕ} (lam : (n + 1).Partition) :
    algebraMap (Polynomial ℤ) (RatFunc ℤ) (rPoly lam) =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        (RatFunc.X ^ colLen lam (c.1.2 + 1) *
            (1 - RatFunc.X ^ (lam.parts.count c.1.2 + 1)) / (1 - RatFunc.X)) *
          algebraMap (Polynomial ℤ) (RatFunc ℤ)
            (rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition) := by
  have hmul := congrArg (algebraMap (Polynomial ℤ) (RatFunc ℤ)) (one_sub_X_mul_rPoly_eq lam)
  simp only [map_mul, map_sub, map_one, map_pow, map_sum, RatFunc.algebraMap_X] at hmul
  refine mul_left_cancel₀ one_sub_X_ratFunc_ne_zero ?_
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_assoc, mul_div_cancel₀ _ one_sub_X_ratFunc_ne_zero]

/-- Rational-function form of the corner recursion for `rPoly lam` indexed by
`sortedCorners lam`. -/
theorem algebraMap_rPoly_eq_sum_ratFunc_sortedCorners {n : ℕ} (lam : (n + 1).Partition) :
    algebraMap (Polynomial ℤ) (RatFunc ℤ) (rPoly lam) =
      ∑ r : Fin (sortedCorners lam).length,
        (RatFunc.X ^ colLen lam ((sortedCorners lam)[r].2 + 1) *
            (1 - RatFunc.X ^ (lam.parts.count (sortedCorners lam)[r].2 + 1)) /
              (1 - RatFunc.X)) *
          algebraMap (Polynomial ℤ) (RatFunc ℤ)
            (rPoly (mem_sortedCorners.mp (List.getElem_mem r.isLt)).erasePartition) := by
  rw [algebraMap_rPoly_eq_sum_ratFunc]
  symm
  refine Finset.sum_bij
    (fun r _ ↦ ⟨(sortedCorners lam)[r], YoungDiagram.mem_corners.mpr
      (mem_sortedCorners.mp (List.getElem_mem r.isLt))⟩) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_attach _ _
  · intro r₁ _ r₂ _ h
    have hval := congrArg Subtype.val h
    dsimp only at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff (sortedCorners_nodup lam)).mp hval)
  · intro c _
    obtain ⟨r, hr, hrc⟩ :=
      List.getElem_of_mem (mem_sortedCorners.mpr (YoungDiagram.mem_corners.mp c.2))
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, Subtype.ext hrc⟩
  · intro r _
    rfl

end RecursionForR

/-! ### Strict Positivity of Coefficients of $R_\lambda$ and Constant Term -/

section PositivityAndConstantTerm

private theorem coeff_nonneg_X_pow (m k : ℕ) : 0 ≤ (Polynomial.X ^ m : Polynomial ℤ).coeff k := by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem coeff_nonneg_mul {p q : Polynomial ℤ}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private theorem coeff_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) (k : ℕ) : 0 ≤ (∑ i ∈ s, f i).coeff k := by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi k

private theorem coeff_rTerm_nonneg {n : ℕ} (lam : (n + 1).Partition)
    (c : (YoungDiagram.ofPartition lam).corners) (k : ℕ) : 0 ≤ (rTerm lam c).coeff k := by
  rw [rTerm_def]
  exact coeff_nonneg_mul
    (coeff_nonneg_mul (coeff_nonneg_X_pow _)
      (coeff_nonneg_sum _ _ fun i _ ↦ coeff_nonneg_X_pow i))
    (coeff_rPoly_nonneg _) k

private theorem coeff_geom_sum_mul_pos {P : Polynomial ℤ} {D m k : ℕ}
    (hnonneg : ∀ j, 0 ≤ P.coeff j) (hpos : ∀ j ≤ D, 0 < P.coeff j) (hk : k ≤ D + m) :
    0 < ((∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i) * P).coeff k := by
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  have hterm : ∀ i, 0 ≤ (Polynomial.X ^ i * P).coeff k := fun i ↦
    coeff_nonneg_mul (coeff_nonneg_X_pow i) hnonneg k
  let i₀ := min k m
  have hi₀_mem : i₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hi₀_pos : 0 < (Polynomial.X ^ i₀ * P).coeff k := by
    rw [show k = (k - i₀) + i₀ by omega, Polynomial.coeff_X_pow_mul]
    exact hpos (k - i₀) (by omega)
  exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ ↦ hterm i) hi₀_mem)

/-- Every coefficient of `rPoly lam` of degree at most `degRStat lam` is strictly positive. -/
theorem coeff_rPoly_pos_of_le_degRStat :
    ∀ {n : ℕ} (lam : n.Partition) {k : ℕ}, k ≤ degRStat lam → 0 < (rPoly lam).coeff k
  | 0, lam, k, hk => by
    have hdeg0 : degRStat lam = 0 := by
      rw [degRStat_def, Nat.Partition.largestPart_zero]
      simp
    have hk0 : k = 0 := by omega
    subst hk0
    rw [(dVal_and_rPoly_zero lam).2, AddMonoidAlgebra.coeff_one_zero]
    decide
  | n + 1, lam, k, hk => by
    let c0 := (sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n))
    have hc0 : (YoungDiagram.ofPartition lam).IsCorner c0 :=
      mem_sortedCorners.mp (List.getElem_mem (length_sortedCorners_pos lam (Nat.succ_pos n)))
    let c0' : (YoungDiagram.ofPartition lam).corners := ⟨c0, YoungDiagram.mem_corners.mpr hc0⟩
    have hsucc0 : colLen lam (c0.2 + 1) = 0 := colLen_head_succ_eq_zero lam (Nat.succ_pos n)
    have hdeg : degRStat hc0.erasePartition + lam.parts.count c0.2 = degRStat lam := by
      rcases Nat.eq_zero_or_pos c0.2 with hc2 | hc2
      · have h0 := degRStat_erasePartition_of_zero hc0 hc2
        rw [hc2, parts_count_zero_eq_zero, add_zero]
        rw [hc2, zero_add] at hsucc0
        omega
      · have hpos := degRStat_erasePartition_of_pos hc0 hc2
        omega
    have hhead_pos : 0 < (rTerm lam c0').coeff k := by
      rw [rTerm_def]
      change 0 < (Polynomial.X ^ colLen lam (c0.2 + 1) *
        (∑ i ∈ Finset.range (lam.parts.count c0.2 + 1), Polynomial.X ^ i) *
        rPoly hc0.erasePartition).coeff k
      rw [hsucc0, pow_zero, one_mul]
      exact coeff_geom_sum_mul_pos (coeff_rPoly_nonneg hc0.erasePartition)
        (fun j hj ↦ coeff_rPoly_pos_of_le_degRStat hc0.erasePartition hj) (hdeg.symm ▸ hk)
    have hrest_nonneg :
        0 ≤ (∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach.erase c0',
          rTerm lam c).coeff k :=
      coeff_nonneg_sum _ _ (fun c _ ↦ coeff_rTerm_nonneg lam c) k
    rw [rPoly_eq_sum_rTerm, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ c0'),
      Polynomial.coeff_add]
    omega

/-- Every coefficient of `rPoly lam` of degree at most `(rPoly lam).natDegree` is strictly
positive. -/
theorem coeff_rPoly_pos_of_le_natDegree {n : ℕ} (lam : n.Partition) {k : ℕ}
    (hk : k ≤ (rPoly lam).natDegree) : 0 < (rPoly lam).coeff k := by
  rw [natDegree_rPoly] at hk
  exact coeff_rPoly_pos_of_le_degRStat lam hk

/-- Characterization of strictly positive coefficients of `rPoly lam` by `(rPoly lam).natDegree`. -/
theorem coeff_rPoly_pos_iff_le_natDegree {n : ℕ} (lam : n.Partition) {k : ℕ} :
    0 < (rPoly lam).coeff k ↔ k ≤ (rPoly lam).natDegree :=
  ⟨fun hpos ↦ Polynomial.le_natDegree_of_ne_zero (ne_of_gt hpos),
    coeff_rPoly_pos_of_le_natDegree lam⟩

/-- Characterization of strictly positive coefficients of `rPoly lam` by `degRStat lam`. -/
theorem coeff_rPoly_pos_iff_le_degRStat {n : ℕ} (lam : n.Partition) {k : ℕ} :
    0 < (rPoly lam).coeff k ↔ k ≤ degRStat lam := by
  rw [coeff_rPoly_pos_iff_le_natDegree, natDegree_rPoly]

/-- Evaluating `rPoly lam` at `q = 0` gives `1`. -/
theorem eval_zero_rPoly : ∀ {n : ℕ} (lam : n.Partition), (rPoly lam).eval 0 = 1
  | 0, lam => by rw [(dVal_and_rPoly_zero lam).2, Polynomial.eval_one]
  | n + 1, lam => by
    let c0 := (sortedCorners lam)[0]'(length_sortedCorners_pos lam (Nat.succ_pos n))
    have hc0 : (YoungDiagram.ofPartition lam).IsCorner c0 :=
      mem_sortedCorners.mp (List.getElem_mem (length_sortedCorners_pos lam (Nat.succ_pos n)))
    let c0' : (YoungDiagram.ofPartition lam).corners := ⟨c0, YoungDiagram.mem_corners.mpr hc0⟩
    have hsucc0 : colLen lam (c0.2 + 1) = 0 := colLen_head_succ_eq_zero lam (Nat.succ_pos n)
    have heval_head : (rTerm lam c0').eval 0 = 1 := by
      rw [rTerm_def]
      change (Polynomial.X ^ colLen lam (c0.2 + 1) *
        (∑ i ∈ Finset.range (lam.parts.count c0.2 + 1), Polynomial.X ^ i) *
        rPoly hc0.erasePartition).eval 0 = 1
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        hsucc0, pow_zero, one_mul, Polynomial.eval_finsetSum, Finset.sum_range_succ']
      have hsum0 : ∑ x ∈ Finset.range (lam.parts.count c0.2),
          (Polynomial.X ^ (x + 1) : Polynomial ℤ).eval 0 = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [hsum0, zero_add, pow_zero, Polynomial.eval_one, one_mul,
        eval_zero_rPoly hc0.erasePartition]
    have heval_rest :
        (∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach.erase c0',
          rTerm lam c).eval 0 = 0 := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_eq_zero fun c hc_mem ↦ ?_
      have hne : c.1 ≠ c0 := fun h ↦ (Finset.mem_erase.mp hc_mem).1 (Subtype.ext h)
      have hpos := colLen_succ_pos_of_isCorner_ne_head (YoungDiagram.mem_corners.mp c.2) hne
      rw [rTerm_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow hpos.ne', zero_mul, zero_mul]
    rw [rPoly_eq_sum_rTerm, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ c0'),
      Polynomial.eval_add, heval_head, heval_rest, add_zero]

/-- The constant term `(rPoly lam).coeff 0` equals `1`. -/
theorem coeff_zero_rPoly {n : ℕ} (lam : n.Partition) : (rPoly lam).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_rPoly]

end PositivityAndConstantTerm

/-! ### Repaired Line 404 Example ($R_{2^\alpha 1^\beta}$) and Erratum 6 Witness -/

section TwoPowOnePow

/-- The partition $2^a 1^b \vdash 2a + b$ with `a` parts equal to `2` and `b` parts equal to `1`. -/
def twoPowOnePow (a b : ℕ) : (2 * a + b).Partition where
  parts := Multiset.replicate a 2 + Multiset.replicate b 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx2 | hx1
    · rw [(Multiset.mem_replicate.mp hx2).2]
      decide
    · rw [(Multiset.mem_replicate.mp hx1).2]
      decide
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
      smul_eq_mul, mul_comm a 2, mul_one]

/-- The parts multiset of `twoPowOnePow a b`. -/
@[simp]
theorem twoPowOnePow_parts (a b : ℕ) :
    (twoPowOnePow a b).parts = Multiset.replicate a 2 + Multiset.replicate b 1 := rfl

private theorem rPoly_eq_of_parts_eq {m n : ℕ} {lam : m.Partition} {mu : n.Partition}
    (hmn : m = n) (hparts : lam.parts = mu.parts) : rPoly lam = rPoly mu := by
  subst hmn
  exact congrArg rPoly (Nat.Partition.ext hparts)

private theorem twoPowOnePow_largestPart {a b m : ℕ} (ha : 0 < a)
    (lam : m.Partition) (hparts : lam.parts = (twoPowOnePow a b).parts) :
    lam.largestPart = 2 := by
  rw [Nat.Partition.largestPart_eq_iff (by decide), hparts, twoPowOnePow_parts]
  refine ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_replicate.mpr ⟨ha.ne', rfl⟩)), fun x hx ↦ ?_⟩
  rcases Multiset.mem_add.mp hx with hx2 | hx1
  · rw [(Multiset.mem_replicate.mp hx2).2]
  · rw [(Multiset.mem_replicate.mp hx1).2]
    decide

private theorem count_erase_nat (m : Multiset ℕ) (a b : ℕ) :
    (m.erase a).count b = if b = a then m.count a - 1 else m.count b := by
  split_ifs with h
  · subst h
    exact Multiset.count_erase_self b m
  · exact Multiset.count_erase_of_ne h m

private theorem twoPowOnePow_erase_zero {m a b : ℕ} {lam : (m + 1).Partition}
    (hparts : lam.parts = (twoPowOnePow a b).parts) {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) (hb : 0 < b) :
    hc.erasePartition.parts = (twoPowOnePow a (b - 1)).parts := by
  rw [parts_erasePartition_of_zero hc hc2, hparts, Multiset.ext]
  intro k
  rw [count_erase_nat, twoPowOnePow_parts, twoPowOnePow_parts]
  simp only [Multiset.count_add, Multiset.count_replicate]
  split_ifs <;> omega

private theorem twoPowOnePow_erase_one {m a b : ℕ} {lam : (m + 1).Partition}
    (hparts : lam.parts = (twoPowOnePow a b).parts) {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 1) (ha : 0 < a) :
    hc.erasePartition.parts = (twoPowOnePow (a - 1) (b + 1)).parts := by
  rw [parts_erasePartition_of_pos hc (by rw [hc2]; decide), hparts, Multiset.ext]
  intro k
  rw [Multiset.count_cons, count_erase_nat, twoPowOnePow_parts, twoPowOnePow_parts]
  simp only [Multiset.count_add, Multiset.count_replicate]
  split_ifs <;> omega

/-- Repaired line 404 example for `twoPowOnePow a b` when `0 < a` and `0 < b`:
$R_{2^a 1^b}(q) = q^a R_{2^a 1^{b-1}}(q) + (1 + q + \dots + q^b) R_{2^{a-1} 1^{b+1}}(q)$. -/
theorem rPoly_twoPowOnePow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rPoly (twoPowOnePow a b) =
      Polynomial.X ^ a * rPoly (twoPowOnePow a (b - 1)) +
        (∑ i ∈ Finset.range (b + 1), Polynomial.X ^ i) *
          rPoly (twoPowOnePow (a - 1) (b + 1)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * a + b ≠ 0)
  let lam : (m + 1).Partition :=
    ⟨(twoPowOnePow a b).parts, (twoPowOnePow a b).parts_pos,
      by rw [(twoPowOnePow a b).parts_sum, hm]⟩
  have hparts : lam.parts = (twoPowOnePow a b).parts := rfl
  have hlam_eq : rPoly (twoPowOnePow a b) = rPoly lam := rPoly_eq_of_parts_eq hm rfl
  have hcnt1 : lam.parts.count 1 = b := by
    rw [hparts, twoPowOnePow_parts, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    simp
  have hcnt2 : lam.parts.count 2 = a := by
    rw [hparts, twoPowOnePow_parts, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    simp
  have hmax : lam.largestPart = 2 := twoPowOnePow_largestPart ha lam hparts
  have hcol0 : colLen lam 0 = a + b := by
    rw [colLen_eq_sum_count, hmax, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, hcnt1, hcnt2, add_comm]
  have hcol1 : colLen lam 1 = a := by
    rw [colLen_eq_sum_count, hmax, Finset.Icc_self, Finset.sum_singleton, hcnt2]
  have hcol2 : colLen lam 2 = 0 := colLen_eq_zero_of_le lam (by omega)
  have hcorners : (YoungDiagram.ofPartition lam).corners = {(a + b - 1, 0), (a - 1, 1)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_corners, isCorner_iff_colLen]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases j with _ | _ | j
    · rw [hcol0, zero_add, hcol1]
      omega
    · rw [hcol1, show (1 : ℕ) + 1 = 2 from rfl, hcol2]
      omega
    · have hj2 : colLen lam (j + 2) = 0 := colLen_eq_zero_of_le lam (by omega)
      rw [hj2]
      omega
  let g : ℕ × ℕ → Polynomial ℤ := fun c ↦
    Polynomial.X ^ colLen lam (c.2 + 1) *
      (∑ i ∈ Finset.range (lam.parts.count c.2 + 1), Polynomial.X ^ i) *
      if c.2 = 0 then rPoly (twoPowOnePow a (b - 1)) else rPoly (twoPowOnePow (a - 1) (b + 1))
  rw [hlam_eq, rPoly_recursion lam]
  have hsum_congr :
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          Polynomial.X ^ colLen lam (c.1.2 + 1) *
            (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
            rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition =
        ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, g c.1 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : (YoungDiagram.ofPartition lam).IsCorner c.1 := YoungDiagram.mem_corners.mp c.2
    have hmem : c.1 ∈ ({(a + b - 1, 0), (a - 1, 1)} : Finset (ℕ × ℕ)) := by
      rw [← hcorners]
      exact c.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp only [g]
    rcases hmem with h0 | h1
    · have hc2 : c.1.2 = 0 := by rw [h0]
      rw [ite_eq_left hc2,
        rPoly_eq_of_parts_eq (by omega) (twoPowOnePow_erase_zero hparts hc hc2 hb)]
    · have hc2 : c.1.2 = 1 := by rw [h1]
      rw [ite_eq_right (by rw [hc2]; decide),
        rPoly_eq_of_parts_eq (by omega) (twoPowOnePow_erase_one hparts hc hc2 ha)]
  rw [hsum_congr, Finset.sum_attach (YoungDiagram.ofPartition lam).corners g, hcorners,
    Finset.sum_pair (by simp)]
  dsimp only [g]
  rw [ite_eq_left rfl, ite_eq_right (by decide), hcol1, hcol2, parts_count_zero_eq_zero, hcnt1,
    Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, one_mul]

/-- Base value `rPoly (twoPowOnePow 0 b) = 1`. -/
theorem rPoly_twoPowOnePow_zero_left (b : ℕ) : rPoly (twoPowOnePow 0 b) = 1 := by
  have heq : (twoPowOnePow 0 b).parts = (TauCeti.Nat.Partition.ones b).parts := by
    simp [TauCeti.Nat.Partition.ones_parts]
  rw [rPoly_eq_of_parts_eq (by omega) heq]
  exact (dVal_and_rPoly_ones b).2

/-- Boundary reduction `rPoly (twoPowOnePow a 0) = rPoly (twoPowOnePow (a - 1) 1)` for `0 < a`. -/
theorem rPoly_twoPowOnePow_zero_right {a : ℕ} (ha : 0 < a) :
    rPoly (twoPowOnePow a 0) = rPoly (twoPowOnePow (a - 1) 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * a + 0 ≠ 0)
  let lam : (m + 1).Partition :=
    ⟨(twoPowOnePow a 0).parts, (twoPowOnePow a 0).parts_pos,
      by rw [(twoPowOnePow a 0).parts_sum, hm]⟩
  have hparts : lam.parts = (twoPowOnePow a 0).parts := rfl
  have hlam_eq : rPoly (twoPowOnePow a 0) = rPoly lam := rPoly_eq_of_parts_eq hm rfl
  have hcnt1 : lam.parts.count 1 = 0 := by
    rw [hparts, twoPowOnePow_parts, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    simp
  have hcnt2 : lam.parts.count 2 = a := by
    rw [hparts, twoPowOnePow_parts, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    simp
  have hmax : lam.largestPart = 2 := twoPowOnePow_largestPart ha lam hparts
  have hcol0 : colLen lam 0 = a := by
    rw [colLen_eq_sum_count, hmax, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, hcnt1, hcnt2, zero_add]
  have hcol1 : colLen lam 1 = a := by
    rw [colLen_eq_sum_count, hmax, Finset.Icc_self, Finset.sum_singleton, hcnt2]
  have hcol2 : colLen lam 2 = 0 := colLen_eq_zero_of_le lam (by omega)
  have hcorners : (YoungDiagram.ofPartition lam).corners = {(a - 1, 1)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_corners, isCorner_iff_colLen]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    rcases j with _ | _ | j
    · rw [hcol0, zero_add, hcol1]
      omega
    · rw [hcol1, show (1 : ℕ) + 1 = 2 from rfl, hcol2]
      omega
    · have hj2 : colLen lam (j + 2) = 0 := colLen_eq_zero_of_le lam (by omega)
      rw [hj2]
      omega
  let g : ℕ × ℕ → Polynomial ℤ := fun _ ↦ rPoly (twoPowOnePow (a - 1) 1)
  rw [hlam_eq, rPoly_recursion lam]
  have hsum_congr :
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          Polynomial.X ^ colLen lam (c.1.2 + 1) *
            (∑ i ∈ Finset.range (lam.parts.count c.1.2 + 1), Polynomial.X ^ i) *
            rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition =
        ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, g c.1 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : (YoungDiagram.ofPartition lam).IsCorner c.1 := YoungDiagram.mem_corners.mp c.2
    have hmem : c.1 ∈ ({(a - 1, 1)} : Finset (ℕ × ℕ)) := hcorners ▸ c.2
    rw [Finset.mem_singleton] at hmem
    have hc2 : c.1.2 = 1 := by rw [hmem]
    dsimp only [g]
    rw [hc2, hcol2, hcnt1, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_mul, one_mul]
    exact rPoly_eq_of_parts_eq (by omega) (twoPowOnePow_erase_one hparts hc hc2 ha)
  rw [hsum_congr, Finset.sum_attach (YoungDiagram.ofPartition lam).corners g, hcorners,
    Finset.sum_singleton]

/-- Concrete witness $R_{2^1 1^1}(q) = 1 + 2q$. -/
theorem rPoly_twoPowOnePow_one_one : rPoly (twoPowOnePow 1 1) = 1 + 2 * Polynomial.X := by
  have heq : (twoPowOnePow 1 1).parts =
      (Nat.Partition.ofSums 3 (↑[2, 1]) (by decide)).parts := by
    rw [twoPowOnePow_parts, Nat.Partition.ofSums_parts,
      Multiset.filter_eq_self.mpr (by decide)]
    decide
  rw [rPoly_eq_of_parts_eq (by decide) heq]
  exact dVal_and_rPoly_two_one.2

private theorem rPoly_twoPowOnePow_one_two :
    rPoly (twoPowOnePow 1 2) = 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [rPoly_twoPowOnePow (by decide) (by decide), rPoly_twoPowOnePow_one_one,
    rPoly_twoPowOnePow_zero_left, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- Concrete witness $R_{2^1 1^3}(q) = 1 + 2q + 3q^2 + 4q^3$. -/
theorem rPoly_twoPowOnePow_one_three :
    rPoly (twoPowOnePow 1 3) =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 := by
  rw [rPoly_twoPowOnePow (by decide) (by decide), rPoly_twoPowOnePow_one_two,
    rPoly_twoPowOnePow_zero_left, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Concrete witness $R_{2^2 1^1}(q) = 1 + 3q + 6q^2 + 5q^3$. -/
theorem rPoly_twoPowOnePow_two_one :
    rPoly (twoPowOnePow 2 1) =
      1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 := by
  rw [rPoly_twoPowOnePow (by decide) (by decide), rPoly_twoPowOnePow_zero_right (by decide),
    rPoly_twoPowOnePow_one_one, rPoly_twoPowOnePow_one_two, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- Concrete witness $R_{2^2 1^2}(q) = 1 + 3q + 7q^2 + 12q^3 + 13q^4 + 9q^5$. -/
theorem rPoly_twoPowOnePow_two_two :
    rPoly (twoPowOnePow 2 2) =
      1 + 3 * Polynomial.X + 7 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 +
        13 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 := by
  rw [rPoly_twoPowOnePow (by decide) (by decide), rPoly_twoPowOnePow_two_one,
    rPoly_twoPowOnePow_one_three, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- **Erratum 6**: On $\lambda = 2^2 1^2 \vdash 6$, the repaired line 404 recursion gives
$R_{2^2 1^2}(q) = 1 + 3q + 7q^2 + 12q^3 + 13q^4 + 9q^5$, whereas the printed formula using
$R_{2^1 1^1}(q)$ evaluates to $1 + 3q + 4q^2 + 5q^3 + 6q^4 + 5q^5 \ne R_{2^2 1^2}(q)$. -/
theorem erratum_line404_two_sq_one_sq :
    rPoly (twoPowOnePow 2 1) =
      1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 ∧
    rPoly (twoPowOnePow 1 3) =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 ∧
    rPoly (twoPowOnePow 1 1) = 1 + 2 * Polynomial.X ∧
    rPoly (twoPowOnePow 2 2) =
      1 + 3 * Polynomial.X + 7 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 +
        13 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 ∧
    Polynomial.X ^ 2 * rPoly (twoPowOnePow 2 1) +
        (∑ i ∈ Finset.range 3, Polynomial.X ^ i) * rPoly (twoPowOnePow 1 3) =
      rPoly (twoPowOnePow 2 2) ∧
    Polynomial.X ^ 2 * rPoly (twoPowOnePow 2 1) +
        (∑ i ∈ Finset.range 3, Polynomial.X ^ i) * rPoly (twoPowOnePow 1 1) =
      1 + 3 * Polynomial.X + 4 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 +
        6 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 ∧
    Polynomial.X ^ 2 * rPoly (twoPowOnePow 2 1) +
        (∑ i ∈ Finset.range 3, Polynomial.X ^ i) * rPoly (twoPowOnePow 1 1) ≠
      rPoly (twoPowOnePow 2 2) := by
  have hrepaired :
      Polynomial.X ^ 2 * rPoly (twoPowOnePow 2 1) +
          (∑ i ∈ Finset.range 3, Polynomial.X ^ i) * rPoly (twoPowOnePow 1 3) =
        rPoly (twoPowOnePow 2 2) := by
    rw [rPoly_twoPowOnePow_two_one, rPoly_twoPowOnePow_one_three, rPoly_twoPowOnePow_two_two,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hprinted :
      Polynomial.X ^ 2 * rPoly (twoPowOnePow 2 1) +
          (∑ i ∈ Finset.range 3, Polynomial.X ^ i) * rPoly (twoPowOnePow 1 1) =
        1 + 3 * Polynomial.X + 4 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 +
          6 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 := by
    rw [rPoly_twoPowOnePow_two_one, rPoly_twoPowOnePow_one_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hne :
      Polynomial.X ^ 2 * rPoly (twoPowOnePow 2 1) +
          (∑ i ∈ Finset.range 3, Polynomial.X ^ i) * rPoly (twoPowOnePow 1 1) ≠
        rPoly (twoPowOnePow 2 2) := by
    intro h
    rw [hprinted, rPoly_twoPowOnePow_two_two] at h
    have hev := congrArg (Polynomial.eval (1 : ℤ)) h
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow, one_pow, mul_one] at hev
    omega
  exact ⟨rPoly_twoPowOnePow_two_one, rPoly_twoPowOnePow_one_three, rPoly_twoPowOnePow_one_one,
    rPoly_twoPowOnePow_two_two, hrepaired, hprinted, hne⟩

end TwoPowOnePow

end Papers.arxiv_2204_00066
