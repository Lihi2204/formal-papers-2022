module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.InitialRelationsPoly
public import Papers.arxiv_2201_01642.ModularEquationCH
public import Papers.arxiv_2201_01642.FiveAdicOrders

/-!
# Initial Dissection Relations (`\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}`) and BB Series

This module establishes the ten initial $5$-dissection identities
$$\mathrm{dissect}\; 5\; 2\; (\gamma \xi^{i-1}) = \delta \sum_{j=1}^{5i} \alpha_{i,j} \xi^{j-1},
  \qquad
  \mathrm{dissect}\; 5\; 2\; (\delta \xi^{i-1}) = \gamma \sum_{j=1}^{5i} \beta_{i,j} \xi^{j-1}
  \quad (1 \le i \le 5),$$
combines them with the Chern–Hirschhorn recurrence (`dissect_five_two_mul_tangXi_pow_rec`) to
prove the general $5$-dissection formulas `\eqref{key-subs-1}` and `\eqref{key-subs-2}` for all
$i \ge 1$, and establishes the Baruah–Begum generating functions `\eqref{BB-gf-1}` and
`\eqref{BB-gf-2}` for $\overline{\mathrm{spt}}_\omega(10n + 5)$ and
$\overline{\mathrm{spt}}_\omega(50n + 25)$.

## Main declarations

* `dissect_five_two_tangGamma_mul_tangXi_pow_lt_five`: `\eqref{ini-val-alpha-1}`–
  `\eqref{ini-val-alpha-5}` for $0 \le k \le 4$.
* `dissect_five_two_tangDelta_mul_tangXi_pow_lt_five`: `\eqref{ini-val-beta-1}`–
  `\eqref{ini-val-beta-5}` for $0 \le k \le 4$.
* `dissect_five_two_tangGamma_mul_tangXi_pow`, `dissect_five_two_tangDelta_mul_tangXi_pow`:
  `\eqref{key-subs-1}` and `\eqref{key-subs-2}` for all $i \ge 1$.
* `dissect_ten_five_sptOmegaSeries`, `dissect_fifty_twentyFive_sptOmegaSeries`: Baruah–Begum
  generating functions `\eqref{BB-gf-1}` and `\eqref{BB-gf-2}` over any commutative ring `R`.

## Source correspondence

Formalizes Section 2 (`\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}`, lines 262–320),
Section 1 (`\eqref{BB-gf-1}`–`\eqref{BB-gf-2}`, lines 134–153), and Section 3 (`\eqref{key-subs-1}`–
`\eqref{key-subs-2}`, lines 335–363) of Dazhao Tang, *A conjecture of Baruah and Begum on the
smallest parts function of restricted overpartitions*, `arXiv:2201.01642v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries

section InitialDissectionIdentities

private noncomputable abbrev rrU : ℚ⟦X⟧ := rogersRamanujanFive ℚ

private noncomputable abbrev rrV : ℚ⟦X⟧ := expand 10 (NeZero.ne 10) (rogersRamanujan ℚ)

private lemma map_sptOmegaSeries_ring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (sptOmegaSeries R) = sptOmegaSeries S := by
  ext d; simp [coeff_sptOmegaSeries]

private lemma dissect_five_two_dissect_two_one {R : Type*} [CommRing R] (f : R⟦X⟧) :
    dissect 5 2 (dissect 2 1 f) = dissect 10 5 f := by
  ext d; simp only [coeff_dissect]; congr 1; ring_nf

private lemma dissect_five_two_dissect_ten_five {R : Type*} [CommRing R] (f : R⟦X⟧) :
    dissect 5 2 (dissect 10 5 f) = dissect 50 25 f := by
  ext d; simp only [coeff_dissect]; congr 1; ring_nf

private lemma rrU_mem_range : rrU ∈ Set.range (expand 5 (NeZero.ne 5)) :=
  ⟨rogersRamanujan ℚ, rfl⟩

private lemma rrV_mem_range : rrV ∈ Set.range (expand 5 (NeZero.ne 5)) :=
  ⟨expand 2 (NeZero.ne 2) (rogersRamanujan ℚ), expand_five_expand_two _⟩

private lemma isUnit_rrU : IsUnit rrU := isUnit_rogersRamanujanFive ℚ

private lemma isUnit_rrV : IsUnit rrV :=
  (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan ℚ)

private lemma map_poly1_eval_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Poly1) (x : R) :
    φ (Poly1.eval P x) = Poly1.eval P (φ x) := by
  induction P with
  | nil => simp
  | cons a as ih => simp [Poly1.eval_cons, ih]

private lemma map_poly2_eval_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Poly2) (u v : R) :
    φ (Poly2.eval P u v) = Poly2.eval P (φ u) (φ v) := by
  induction P with
  | nil => simp
  | cons p ps ih => simp [Poly2.eval_cons, map_poly1_eval_hom, ih]

private lemma isUnit_poly2_eval_rr {P : Poly2} (hne : Poly2.eval P (1 : ℤ) 1 ≠ 0) :
    IsUnit (Poly2.eval P rrU rrV) := by
  rw [isUnit_iff_constantCoeff, map_poly2_eval_hom (constantCoeff (R := ℚ)) P rrU rrV]
  have hccu : constantCoeff rrU = 1 := constantCoeff_rogersRamanujanFive ℚ
  have hccv : constantCoeff rrV = 1 := by
    dsimp [rrV]; rw [constantCoeff_expand, constantCoeff_rogersRamanujan]
  rw [hccu, hccv]
  have hcast := map_poly2_eval_hom (Int.castRingHom ℚ) P 1 1
  simp only [map_one] at hcast
  rw [← hcast]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hne)

private lemma isUnit_pDX_rat : IsUnit (Poly2.eval pDX rrU rrV) :=
  isUnit_poly2_eval_rr (by decide)

private lemma isUnit_pDxi_rat : IsUnit (Poly2.eval pDxi rrU rrV) :=
  isUnit_poly2_eval_rr (by decide)

private lemma isUnit_pNA1_rat : IsUnit (Poly2.eval pNA1 rrU rrV) :=
  isUnit_poly2_eval_rr (by decide)

private lemma isUnit_pVP_rat : IsUnit (Poly2.eval pVP rrU rrV) :=
  isUnit_poly2_eval_rr (by decide)

private lemma pDX_mul_X_pow_five_rat :
    Poly2.eval pDX rrU rrV * (X : ℚ⟦X⟧) ^ 5 = Poly2.eval pNX rrU rrV := by
  have h := congrArg (expand 5 (NeZero.ne 5)) (rogersRamanujan_two_sub_sq ℚ)
  simp only [map_sub, map_add, map_mul, map_pow, expand_X, expand_five_expand_two] at h
  change rrV - rrU ^ 2 = X ^ 5 * rrU * rrV ^ 2 * (rrV + rrU ^ 2) at h
  rw [eval_pDX, eval_pNX]
  linear_combination -h

private lemma pDxi_mul_expand_five_tangXi_rat :
    Poly2.eval pDxi rrU rrV * expand 5 (NeZero.ne 5) (tangXi ℚ) = Poly2.eval pNxi rrU rrV := by
  have h := congrArg (expand 5 (NeZero.ne 5)) (tangXi_eq_rogersRamanujan_quot ℚ)
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, expand_five_expand_two] at h
  change 4 * (rrU ^ 4 + rrU ^ 2 * rrV - rrV ^ 2) * expand 5 (NeZero.ne 5) (tangXi ℚ) =
    rrV ^ 2 - rrU ^ 4 at h
  rw [eval_pDxi, eval_pNxi]
  linear_combination h

private lemma pNA1_eq_rat :
    let E5 := expand 5 (NeZero.ne 5) (pentagonalSeries ℚ)
    let E25 := expand 25 (NeZero.ne 25) (pentagonalSeries ℚ)
    Poly2.eval pNA1 rrU rrV =
      rrU ^ 5 * rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 * (E5 ^ 6 * Ring.inverse E25 ^ 6) := by
  intro E5 E25
  have h := congrArg (expand 5 (NeZero.ne 5))
    (pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six ℚ)
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 5)
  rw [map_sub, map_sub, map_mul, map_pow, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 5) huE5,
    expand_five_expand_five, ← show E5 = expand 5 (NeZero.ne 5) (pentagonalSeries ℚ) from rfl,
    map_pow, expand_ringInverse_of_isUnit (NeZero.ne 5) (isUnit_rogersRamanujan ℚ),
    ← show rrU = expand 5 (NeZero.ne 5) (rogersRamanujan ℚ) from rfl,
    map_mul, map_ofNat, expand_X, map_mul, map_pow, expand_X, ← pow_mul,
    show 5 * 2 = 10 by decide, map_pow,
    ← show rrU = expand 5 (NeZero.ne 5) (rogersRamanujan ℚ) from rfl] at h
  have hE25 : E25 = expand 25 (NeZero.ne 25) (pentagonalSeries ℚ) := rfl
  rw [← hE25] at h
  have hDX_eq : Poly2.eval pDX rrU rrV = rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV := by
    rw [eval_pDX, eval_pVP]
  have hNA1_expand : Poly2.eval pNA1 rrU rrV =
      rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 -
        11 * rrU ^ 4 * Poly2.eval pNX rrU rrV * rrV ^ 2 * Poly2.eval pVP rrU rrV -
        rrU ^ 8 * Poly2.eval pNX rrU rrV ^ 2 := by
    rw [eval_pNA1, eval_pVP, eval_pNX]
  rw [hNA1_expand, ← pDX_mul_X_pow_five_rat, hDX_eq, h]
  calc rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 -
        11 * rrU ^ 4 * (rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV * X ^ 5) *
          rrV ^ 2 * Poly2.eval pVP rrU rrV -
        rrU ^ 8 * (rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV * X ^ 5) ^ 2
      = rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 * 1 ^ 5 -
          11 * rrU ^ 4 * (rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV * X ^ 5) *
            rrV ^ 2 * Poly2.eval pVP rrU rrV -
          rrU ^ 8 * (rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV * X ^ 5) ^ 2 := by ring
    _ = rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 * (rrU * Ring.inverse rrU) ^ 5 -
          11 * rrU ^ 4 * (rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV * X ^ 5) *
            rrV ^ 2 * Poly2.eval pVP rrU rrV -
          rrU ^ 8 * (rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV * X ^ 5) ^ 2 := by
        rw [Ring.mul_inverse_cancel _ isUnit_rrU]
    _ = rrU ^ 5 * rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 *
          (Ring.inverse rrU ^ 5 - 11 * X ^ 5 - X ^ 10 * rrU ^ 5) := by ring

private noncomputable def fXiPrefactorRat : ℚ⟦X⟧ :=
  let E1 := pentagonalSeries ℚ
  let E5 := expand 5 (NeZero.ne 5) E1
  let E10 := expand 10 (NeZero.ne 10) E1
  let E25 := expand 25 (NeZero.ne 25) E1
  let E50 := expand 50 (NeZero.ne 50) E1
  E25 ^ 15 * E50 * E10 ^ 3 * Ring.inverse E5 ^ 19 * Ring.inverse rrU ^ 12 * Ring.inverse rrV

private lemma fXiPrefactorRat_mem_range :
    fXiPrefactorRat ∈ Set.range (expand 5 (NeZero.ne 5)) := by
  let E1 := pentagonalSeries ℚ
  let E2 := expand 2 (NeZero.ne 2) E1
  let E5 := expand 5 (NeZero.ne 5) E1
  let E10 := expand 10 (NeZero.ne 10) E1
  let r0 := rogersRamanujan ℚ
  let s0 := expand 2 (NeZero.ne 2) r0
  refine ⟨E5 ^ 15 * E10 * E2 ^ 3 * Ring.inverse E1 ^ 19 *
    Ring.inverse r0 ^ 12 * Ring.inverse s0, ?_⟩
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries ℚ
  have hur0 : IsUnit r0 := isUnit_rogersRamanujan ℚ
  have hus0 : IsUnit s0 := (expand 2 (NeZero.ne 2)).isUnit_map hur0
  dsimp only [fXiPrefactorRat, E5, E10, E2, r0, s0, rrU, rrV, E1]
  rw [rogersRamanujanFive_def]
  simp only [map_mul, map_pow]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 5) huE1,
    expand_ringInverse_of_isUnit (NeZero.ne 5) hur0,
    expand_ringInverse_of_isUnit (NeZero.ne 5) hus0,
    expand_five_expand_five, expand_five_expand_ten, expand_five_expand_two,
    expand_five_expand_two]

private lemma one_add_four_xi5_rat :
    let E1 := pentagonalSeries ℚ
    1 + 4 * expand 5 (NeZero.ne 5) (tangXi ℚ) =
      expand 10 (NeZero.ne 10) E1 ^ 2 * expand 25 (NeZero.ne 25) E1 ^ 4 *
        Ring.inverse (expand 5 (NeZero.ne 5) E1 ^ 4 * expand 50 (NeZero.ne 50) E1 ^ 2) := by
  intro E1
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries ℚ
  have huE10 : IsUnit (expand 10 (NeZero.ne 10) E1) :=
    isUnit_expand_pentagonalSeries ℚ (NeZero.ne 10)
  have h := congrArg (expand 5 (NeZero.ne 5)) (one_add_four_mul_tangXi ℚ)
  rw [map_add, map_one, map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
    expand_five_expand_two, expand_five_expand_five,
    expand_ringInverse_of_isUnit (NeZero.ne 5) ((huE1.pow 4).mul (huE10.pow 2)),
    map_mul, map_pow, map_pow, expand_five_expand_ten] at h
  exact h

private lemma pDxi_mul_one_add_four_xi5_rat :
    Poly2.eval pDxi rrU rrV * (1 + 4 * expand 5 (NeZero.ne 5) (tangXi ℚ)) =
      4 * rrU ^ 2 * rrV := by
  have hpoly : Poly2.eval pDxi rrU rrV + 4 * Poly2.eval pNxi rrU rrV = 4 * rrU ^ 2 * rrV := by
    rw [eval_pDxi, eval_pNxi]; ring
  linear_combination 4 * pDxi_mul_expand_five_tangXi_rat + hpoly

private lemma fXiPrefactorRat_mul_den :
    fXiPrefactorRat * (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) =
      4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6 := by
  let E1 := pentagonalSeries ℚ
  let E5 := expand 5 (NeZero.ne 5) E1
  let E10 := expand 10 (NeZero.ne 10) E1
  let E25 := expand 25 (NeZero.ne 25) E1
  let E50 := expand 50 (NeZero.ne 50) E1
  let xi5 := expand 5 (NeZero.ne 5) (tangXi ℚ)
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries ℚ
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 5)
  have huE25 : IsUnit E25 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 25)
  have huE50 : IsUnit E50 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 50)
  have hNxi_eq : Poly2.eval pNxi rrU rrV =
      rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV ^ 2 * X ^ 5 := by
    have hpoly : Poly2.eval pNxi rrU rrV = Poly2.eval pNX rrU rrV * Poly2.eval pVP rrU rrV := by
      rw [eval_pNxi, eval_pNX, eval_pVP]; ring
    have hDX_eq : Poly2.eval pDX rrU rrV = rrU * rrV ^ 2 * Poly2.eval pVP rrU rrV := by
      rw [eval_pDX, eval_pVP]
    rw [hpoly, ← pDX_mul_X_pow_five_rat, hDX_eq]; ring
  have hDxi_sq : Poly2.eval pDxi rrU rrV ^ 2 * (xi5 * (1 + 4 * xi5)) =
      4 * rrU ^ 3 * rrV ^ 3 * Poly2.eval pVP rrU rrV ^ 2 * X ^ 5 := by
    calc Poly2.eval pDxi rrU rrV ^ 2 * (xi5 * (1 + 4 * xi5))
        = (Poly2.eval pDxi rrU rrV * xi5) *
            (Poly2.eval pDxi rrU rrV * (1 + 4 * xi5)) := by ring
      _ = Poly2.eval pNxi rrU rrV * (4 * rrU ^ 2 * rrV) := by
          rw [pDxi_mul_expand_five_tangXi_rat, pDxi_mul_one_add_four_xi5_rat]
      _ = 4 * rrU ^ 3 * rrV ^ 3 * Poly2.eval pVP rrU rrV ^ 2 * X ^ 5 := by rw [hNxi_eq]; ring
  have hxi5_def : xi5 = X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25 := by
    dsimp [xi5]; rw [tangXi_def]
    simp only [map_mul, map_pow, expand_X]
    rw [expand_ringInverse_of_isUnit (NeZero.ne 5) huE1,
      expand_ringInverse_of_isUnit (NeZero.ne 5) huE5,
      expand_five_expand_two, expand_five_expand_ten, expand_five_expand_five]
  have hxi5_rel : xi5 * (1 + 4 * xi5) =
      fXiPrefactorRat * (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5 := by
    have hu_den : IsUnit (E5 ^ 19 * E25 ^ 13 * E50 ^ 2 * rrU ^ 12 * rrV) :=
      ((((huE5.pow 19).mul (huE25.pow 13)).mul (huE50.pow 2)).mul (isUnit_rrU.pow 12)).mul
        isUnit_rrV
    refine hu_den.mul_right_cancel ?_
    have h14 := one_add_four_xi5_rat
    change 1 + 4 * xi5 = E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2) at h14
    rw [h14, hxi5_def]
    dsimp only [fXiPrefactorRat]
    have hE5_c : Ring.inverse E5 * E5 = 1 := Ring.inverse_mul_cancel _ huE5
    have hE25_c : Ring.inverse E25 * E25 = 1 := Ring.inverse_mul_cancel _ huE25
    have hu_c : Ring.inverse rrU * rrU = 1 := Ring.inverse_mul_cancel _ isUnit_rrU
    have hv_c : Ring.inverse rrV * rrV = 1 := Ring.inverse_mul_cancel _ isUnit_rrV
    have h4_c : Ring.inverse (E5 ^ 4 * E50 ^ 2) * (E5 ^ 4 * E50 ^ 2) = 1 :=
      Ring.inverse_mul_cancel _ ((huE5.pow 4).mul (huE50.pow 2))
    calc (X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25) *
          (E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2)) *
          (E5 ^ 19 * E25 ^ 13 * E50 ^ 2 * rrU ^ 12 * rrV)
        = X ^ 5 * E10 ^ 3 * E50 ^ 3 * E25 ^ 16 * E5 ^ 12 * rrU ^ 12 * rrV *
            (Ring.inverse E5 * E5) ^ 3 * (Ring.inverse E25 * E25) *
            (Ring.inverse (E5 ^ 4 * E50 ^ 2) * (E5 ^ 4 * E50 ^ 2)) := by ring
      _ = X ^ 5 * E10 ^ 3 * E50 ^ 3 * E25 ^ 16 * E5 ^ 12 * rrU ^ 12 * rrV := by
          rw [hE5_c, hE25_c, h4_c]; ring
      _ = (E25 ^ 15 * E50 * E10 ^ 3 * Ring.inverse E5 ^ 19 *
            Ring.inverse rrU ^ 12 * Ring.inverse rrV) *
            (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5 *
            (E5 ^ 19 * E25 ^ 13 * E50 ^ 2 * rrU ^ 12 * rrV) := by
          calc X ^ 5 * E10 ^ 3 * E50 ^ 3 * E25 ^ 16 * E5 ^ 12 * rrU ^ 12 * rrV
              = X ^ 5 * E10 ^ 3 * E50 ^ 3 * E25 ^ 16 * E5 ^ 12 * rrU ^ 12 * rrV *
                  (Ring.inverse E5 * E5) ^ 19 * (Ring.inverse E25 * E25) ^ 12 *
                  (Ring.inverse rrU * rrU) ^ 12 * (Ring.inverse rrV * rrV) := by
                  rw [hE5_c, hE25_c, hu_c, hv_c]; ring
            _ = _ := by ring
  have hX5_prod :
      (fXiPrefactorRat * (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2)) *
          (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5 =
        (4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6) *
          (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5 := by
    have hNA1 : Poly2.eval pNA1 rrU rrV =
        rrU ^ 5 * rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 * (E5 ^ 6 * Ring.inverse E25 ^ 6) :=
      pNA1_eq_rat
    calc (fXiPrefactorRat * (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2)) *
          (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5
        = (fXiPrefactorRat * (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5) *
            (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) := by ring
      _ = (xi5 * (1 + 4 * xi5)) *
            (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) := by rw [← hxi5_rel]
      _ = (Poly2.eval pDxi rrU rrV ^ 2 * (xi5 * (1 + 4 * xi5))) *
            Poly2.eval pNA1 rrU rrV ^ 2 := by ring
      _ = (4 * rrU ^ 3 * rrV ^ 3 * Poly2.eval pVP rrU rrV ^ 2 * X ^ 5) *
            (rrU ^ 5 * rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 *
              (E5 ^ 6 * Ring.inverse E25 ^ 6)) ^ 2 := by rw [hDxi_sq, hNA1]
      _ = (4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6) *
            (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) * X ^ 5 := by ring
  have hu_tail : IsUnit (rrU ^ 12 * rrV * E5 ^ 12 * Ring.inverse E25 ^ 12) :=
    (((isUnit_rrU.pow 12).mul isUnit_rrV).mul (huE5.pow 12)).mul
      ((isUnit_ringInverse.mpr huE25).pow 12)
  refine hu_tail.mul_right_cancel ?_
  ext d
  have hd := congrArg (coeff (d + 5)) hX5_prod
  simpa [coeff_mul_X_pow] using hd

private lemma ringInverse_pentagonalSeries_rat_eq :
    let E1 := pentagonalSeries ℚ
    let E5 := expand 5 (NeZero.ne 5) E1
    let E25 := expand 25 (NeZero.ne 25) E1
    Ring.inverse E1 =
      E25 ^ 5 * Ring.inverse E5 ^ 6 * Ring.inverse rrU ^ 4 * q1Poly1.eval (X * rrU) := by
  intro E1 E5 E25
  rw [ringInverse_pentagonalSeries_eq_poly_mul ℚ, invPentagonalPoly_def, eval_q1Poly1]
  dsimp only [E1, E5, E25, rrU]
  ring

private lemma expand_two_pentagonalSeries_rat_eq :
    let E1 := pentagonalSeries ℚ
    let E2 := expand 2 (NeZero.ne 2) E1
    let E50 := expand 50 (NeZero.ne 50) E1
    E2 = E50 * Ring.inverse rrV * p2Poly1.eval (X ^ 2 * rrV) := by
  intro E1 E2 E50
  dsimp only [E2, E50, E1]
  rw [expand_two_pentagonalSeries_eq_expand_fifty_mul ℚ, eval_p2Poly1]
  change expand 50 (NeZero.ne 50) (pentagonalSeries ℚ) *
      (Ring.inverse rrV - X ^ 2 - X ^ 4 * rrV) =
    expand 50 (NeZero.ne 50) (pentagonalSeries ℚ) * Ring.inverse rrV *
      (1 - X ^ 2 * rrV - (X ^ 2 * rrV) ^ 2)
  have hv_c : Ring.inverse rrV * rrV = 1 := Ring.inverse_mul_cancel _ isUnit_rrV
  calc expand 50 (NeZero.ne 50) (pentagonalSeries ℚ) * (Ring.inverse rrV - X ^ 2 - X ^ 4 * rrV)
      = expand 50 (NeZero.ne 50) (pentagonalSeries ℚ) *
          (Ring.inverse rrV * (1 - X ^ 2 * rrV - (X ^ 2 * rrV) ^ 2) +
            (X ^ 2 + X ^ 4 * rrV) * (Ring.inverse rrV * rrV - 1)) := by ring
    _ = expand 50 (NeZero.ne 50) (pentagonalSeries ℚ) * Ring.inverse rrV *
          (1 - X ^ 2 * rrV - (X ^ 2 * rrV) ^ 2) := by
          rw [hv_c, sub_self, mul_zero, add_zero]; ring

private lemma tangXi_rat_eq_prefactor_mul :
    tangXi ℚ =
      fXiPrefactorRat * (X * q1Poly1.eval (X * rrU) ^ 3 * p2Poly1.eval (X ^ 2 * rrV)) := by
  rw [tangXi_def, expand_two_pentagonalSeries_rat_eq, ringInverse_pentagonalSeries_rat_eq]
  dsimp [fXiPrefactorRat, rrU, rrV]
  ring

private lemma tangGamma_mul_tangXi_pow_factor_rat (k : ℕ) :
    let PA := Poly1.mul (Poly1.pow p2Poly1 2) (Poly1.pow q1Poly1 (3 * k))
    let QA := Poly1.pow p2Poly1 k
    tangGamma ℚ * tangXi ℚ ^ k =
      (expand 5 (NeZero.ne 5) (tangDelta ℚ) * Ring.inverse rrU ^ 2 * fXiPrefactorRat ^ k) *
        (X ^ k * PA.eval (X * rrU) * QA.eval (X ^ 2 * rrV)) := by
  intro PA QA
  have hgamma : tangGamma ℚ =
      expand 5 (NeZero.ne 5) (tangDelta ℚ) * Ring.inverse rrU ^ 2 *
        p2Poly1.eval (X * rrU) ^ 2 := by
    rw [tangGamma_eq_expand_five_mul ℚ, eval_p2Poly1]
    have hu_c : Ring.inverse rrU * rrU = 1 := Ring.inverse_mul_cancel _ isUnit_rrU
    have h1 : Ring.inverse rrU - X - X ^ 2 * rrU =
        Ring.inverse rrU * (1 - X * rrU - (X * rrU) ^ 2) := by
      calc Ring.inverse rrU - X - X ^ 2 * rrU
          = Ring.inverse rrU * (1 - X * rrU - (X * rrU) ^ 2) +
              (X + X ^ 2 * rrU) * (Ring.inverse rrU * rrU - 1) := by ring
        _ = Ring.inverse rrU * (1 - X * rrU - (X * rrU) ^ 2) := by
            rw [hu_c, sub_self, mul_zero, add_zero]
    rw [h1]; ring
  rw [hgamma, tangXi_rat_eq_prefactor_mul]
  dsimp only [PA, QA]
  simp only [Poly1.eval_mul, Poly1.eval_pow]
  ring

private lemma tangDelta_mul_tangXi_pow_factor_rat (k : ℕ) :
    let PB := Poly1.pow q1Poly1 (3 * k)
    let QB := Poly1.pow p2Poly1 (k + 1)
    tangDelta ℚ * tangXi ℚ ^ k =
      (expand 5 (NeZero.ne 5) (tangGamma ℚ) * Ring.inverse rrV * fXiPrefactorRat ^ k) *
        (X ^ k * PB.eval (X * rrU) * QB.eval (X ^ 2 * rrV)) := by
  intro PB QB
  have hdelta : tangDelta ℚ =
      expand 5 (NeZero.ne 5) (tangGamma ℚ) * Ring.inverse rrV * p2Poly1.eval (X ^ 2 * rrV) := by
    rw [tangDelta_eq_expand_five_mul ℚ, eval_p2Poly1]
    have hv_c : Ring.inverse rrV * rrV = 1 := Ring.inverse_mul_cancel _ isUnit_rrV
    have h1 : Ring.inverse rrV - X ^ 2 - X ^ 4 * rrV =
        Ring.inverse rrV * (1 - X ^ 2 * rrV - (X ^ 2 * rrV) ^ 2) := by
      calc Ring.inverse rrV - X ^ 2 - X ^ 4 * rrV
          = Ring.inverse rrV * (1 - X ^ 2 * rrV - (X ^ 2 * rrV) ^ 2) +
              (X ^ 2 + X ^ 4 * rrV) * (Ring.inverse rrV * rrV - 1) := by ring
        _ = Ring.inverse rrV * (1 - X ^ 2 * rrV - (X ^ 2 * rrV) ^ 2) := by
            rw [hv_c, sub_self, mul_zero, add_zero]
    rw [h1]; ring
  rw [hdelta, tangXi_rat_eq_prefactor_mul]
  dsimp only [PB, QB]
  simp only [Poly1.eval_pow, pow_succ]
  ring

private lemma expand_five_injective {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : expand 5 (NeZero.ne 5) f = expand 5 (NeZero.ne 5) g) : f = g := by
  ext d
  have hd := congrArg (coeff (5 * d)) h
  simpa [coeff_expand_mul] using hd

private lemma expand_five_poly_eval {R : Type*} [CommRing R] (P : Poly1) (x : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (P.eval x) = P.eval (expand 5 (NeZero.ne 5) x) := by
  induction P with
  | nil => simp
  | cons a as ih => simp only [Poly1.eval_cons, map_add, map_mul, map_intCast, ih]

private lemma dissect_five_two_tangGamma_mul_tangXi_pow_lt_five_rat {k : ℕ} (hk : k < 5) :
    dissect 5 2 (tangGamma ℚ * tangXi ℚ ^ k) =
      tangDelta ℚ * (polyAlphaInit k).eval (tangXi ℚ) := by
  rcases fXiPrefactorRat_mem_range with ⟨f0, hf0⟩
  have hpre : expand 5 (NeZero.ne 5) (tangDelta ℚ) * Ring.inverse rrU ^ 2 * fXiPrefactorRat ^ k =
      expand 5 (NeZero.ne 5) (tangDelta ℚ * Ring.inverse (rogersRamanujan ℚ) ^ 2 * f0 ^ k) := by
    rw [← hf0, map_mul, map_mul, map_pow, map_pow,
      expand_ringInverse_of_isUnit (NeZero.ne 5) (isUnit_rogersRamanujan ℚ)]
    rfl
  rw [tangGamma_mul_tangXi_pow_factor_rat k, hpre, dissect_expand_mul _ (by decide : 2 < 5)]
  let PA := Poly1.mul (Poly1.pow p2Poly1 2) (Poly1.pow q1Poly1 (3 * k))
  let QA := Poly1.pow p2Poly1 k
  have hpoly := alpha_init_poly_id hk pDxi_mul_expand_five_tangXi_rat
  dsimp only at hpoly
  have hdis := dissect_five_poly_mul_eval k 2 (by decide) PA QA rrU rrV
    rrU_mem_range rrV_mem_range pDX_mul_X_pow_five_rat
  have hFxi : (4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6) ^ k =
      fXiPrefactorRat ^ k * (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k := by
    rw [← mul_pow, fXiPrefactorRat_mul_den]
  have huW : IsUnit (Poly2.eval pDX rrU rrV ^ dissectMaxR k PA QA *
      Poly2.eval pDxi rrU rrV ^ ((polyAlphaInit k).length - 1) *
      ((Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k * rrU ^ 2)) :=
    ((isUnit_pDX_rat.pow _).mul (isUnit_pDxi_rat.pow _)).mul
      ((((isUnit_pDxi_rat.pow 2).mul (isUnit_pNA1_rat.pow 2)).pow k).mul (isUnit_rrU.pow 2))
  have h_eval_rel :
      (Ring.inverse rrU ^ 2 * fXiPrefactorRat ^ k) *
          expand 5 (NeZero.ne 5)
            (dissect 5 2 (X ^ k * Poly1.eval PA (X * rrU) * Poly1.eval QA (X ^ 2 * rrV))) =
        Poly1.eval (polyAlphaInit k) (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by
    refine huW.mul_left_cancel ?_
    have hu_c : rrU ^ 2 * Ring.inverse rrU ^ 2 = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ isUnit_rrU, one_pow]
    calc (Poly2.eval pDX rrU rrV ^ dissectMaxR k PA QA *
            Poly2.eval pDxi rrU rrV ^ ((polyAlphaInit k).length - 1) *
            ((Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k * rrU ^ 2)) *
          ((Ring.inverse rrU ^ 2 * fXiPrefactorRat ^ k) *
            expand 5 (NeZero.ne 5)
              (dissect 5 2 (X ^ k * Poly1.eval PA (X * rrU) * Poly1.eval QA (X ^ 2 * rrV))))
        = (Poly2.eval pDxi rrU rrV ^ ((polyAlphaInit k).length - 1) *
            (fXiPrefactorRat ^ k *
              (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k) *
            (Poly2.eval pDX rrU rrV ^ dissectMaxR k PA QA *
              expand 5 (NeZero.ne 5)
                (dissect 5 2 (X ^ k * Poly1.eval PA (X * rrU) * Poly1.eval QA (X ^ 2 * rrV))))) *
            (rrU ^ 2 * Ring.inverse rrU ^ 2) := by ring
      _ = (Poly2.eval pDxi rrU rrV ^ ((polyAlphaInit k).length - 1) *
            (4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6) ^ k *
            Poly2.eval (dissectPoly2 k 2 PA QA) rrU rrV) * 1 := by
          rw [← hFxi, hdis, hu_c]
      _ = (Poly2.eval pDX rrU rrV ^ dissectMaxR k PA QA *
            Poly2.eval pDxi rrU rrV ^ ((polyAlphaInit k).length - 1) *
            ((Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k * rrU ^ 2)) *
          Poly1.eval (polyAlphaInit k) (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by
          rw [mul_one, hpoly]; ring
  refine expand_five_injective ?_
  rw [map_mul, ← hpre, map_mul, expand_five_poly_eval]
  calc expand 5 (NeZero.ne 5) (tangDelta ℚ) * Ring.inverse rrU ^ 2 * fXiPrefactorRat ^ k *
        expand 5 (NeZero.ne 5)
          (dissect 5 2 (X ^ k * Poly1.eval PA (X * rrU) * Poly1.eval QA (X ^ 2 * rrV)))
      = expand 5 (NeZero.ne 5) (tangDelta ℚ) *
          ((Ring.inverse rrU ^ 2 * fXiPrefactorRat ^ k) *
            expand 5 (NeZero.ne 5)
              (dissect 5 2 (X ^ k * Poly1.eval PA (X * rrU) * Poly1.eval QA (X ^ 2 * rrV)))) := by
          ring
    _ = expand 5 (NeZero.ne 5) (tangDelta ℚ) *
          Poly1.eval (polyAlphaInit k) (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by rw [h_eval_rel]

private lemma dissect_five_two_tangDelta_mul_tangXi_pow_lt_five_rat {k : ℕ} (hk : k < 5) :
    dissect 5 2 (tangDelta ℚ * tangXi ℚ ^ k) =
      tangGamma ℚ * (polyBetaInit k).eval (tangXi ℚ) := by
  rcases fXiPrefactorRat_mem_range with ⟨f0, hf0⟩
  let s0 := expand 2 (NeZero.ne 2) (rogersRamanujan ℚ)
  have hus0 : IsUnit s0 := (expand 2 (NeZero.ne 2)).isUnit_map (isUnit_rogersRamanujan ℚ)
  have hv_eq : rrV = expand 5 (NeZero.ne 5) s0 := (expand_five_expand_two _).symm
  have hpre : expand 5 (NeZero.ne 5) (tangGamma ℚ) * Ring.inverse rrV * fXiPrefactorRat ^ k =
      expand 5 (NeZero.ne 5) (tangGamma ℚ * Ring.inverse s0 * f0 ^ k) := by
    rw [← hf0, hv_eq, map_mul, map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 5) hus0]
  rw [tangDelta_mul_tangXi_pow_factor_rat k, hpre, dissect_expand_mul _ (by decide : 2 < 5)]
  let PB := Poly1.pow q1Poly1 (3 * k)
  let QB := Poly1.pow p2Poly1 (k + 1)
  have hpoly := beta_init_poly_id hk pDxi_mul_expand_five_tangXi_rat
  dsimp only at hpoly
  have hdis := dissect_five_poly_mul_eval k 2 (by decide) PB QB rrU rrV
    rrU_mem_range rrV_mem_range pDX_mul_X_pow_five_rat
  have hFxi : (4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6) ^ k =
      fXiPrefactorRat ^ k * (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k := by
    rw [← mul_pow, fXiPrefactorRat_mul_den]
  have huW : IsUnit (Poly2.eval pDX rrU rrV ^ dissectMaxR k PB QB *
      Poly2.eval pDxi rrU rrV ^ ((polyBetaInit k).length - 1) *
      ((Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k * rrV)) :=
    ((isUnit_pDX_rat.pow _).mul (isUnit_pDxi_rat.pow _)).mul
      ((((isUnit_pDxi_rat.pow 2).mul (isUnit_pNA1_rat.pow 2)).pow k).mul isUnit_rrV)
  have h_eval_rel :
      (Ring.inverse rrV * fXiPrefactorRat ^ k) *
          expand 5 (NeZero.ne 5)
            (dissect 5 2 (X ^ k * Poly1.eval PB (X * rrU) * Poly1.eval QB (X ^ 2 * rrV))) =
        Poly1.eval (polyBetaInit k) (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by
    refine huW.mul_left_cancel ?_
    have hv_c : rrV * Ring.inverse rrV = 1 := Ring.mul_inverse_cancel _ isUnit_rrV
    calc (Poly2.eval pDX rrU rrV ^ dissectMaxR k PB QB *
            Poly2.eval pDxi rrU rrV ^ ((polyBetaInit k).length - 1) *
            ((Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k * rrV)) *
          ((Ring.inverse rrV * fXiPrefactorRat ^ k) *
            expand 5 (NeZero.ne 5)
              (dissect 5 2 (X ^ k * Poly1.eval PB (X * rrU) * Poly1.eval QB (X ^ 2 * rrV))))
        = (Poly2.eval pDxi rrU rrV ^ ((polyBetaInit k).length - 1) *
            (fXiPrefactorRat ^ k *
              (Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k) *
            (Poly2.eval pDX rrU rrV ^ dissectMaxR k PB QB *
              expand 5 (NeZero.ne 5)
                (dissect 5 2 (X ^ k * Poly1.eval PB (X * rrU) * Poly1.eval QB (X ^ 2 * rrV))))) *
            (rrV * Ring.inverse rrV) := by ring
      _ = (Poly2.eval pDxi rrU rrV ^ ((polyBetaInit k).length - 1) *
            (4 * rrU * rrV ^ 10 * Poly2.eval pVP rrU rrV ^ 6) ^ k *
            Poly2.eval (dissectPoly2 k 2 PB QB) rrU rrV) * 1 := by
          rw [← hFxi, hdis, hv_c]
      _ = (Poly2.eval pDX rrU rrV ^ dissectMaxR k PB QB *
            Poly2.eval pDxi rrU rrV ^ ((polyBetaInit k).length - 1) *
            ((Poly2.eval pDxi rrU rrV ^ 2 * Poly2.eval pNA1 rrU rrV ^ 2) ^ k * rrV)) *
          Poly1.eval (polyBetaInit k) (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by
          rw [mul_one, hpoly]; ring
  refine expand_five_injective ?_
  rw [map_mul, ← hpre, map_mul, expand_five_poly_eval]
  calc expand 5 (NeZero.ne 5) (tangGamma ℚ) * Ring.inverse rrV * fXiPrefactorRat ^ k *
        expand 5 (NeZero.ne 5)
          (dissect 5 2 (X ^ k * Poly1.eval PB (X * rrU) * Poly1.eval QB (X ^ 2 * rrV)))
      = expand 5 (NeZero.ne 5) (tangGamma ℚ) *
          ((Ring.inverse rrV * fXiPrefactorRat ^ k) *
            expand 5 (NeZero.ne 5)
              (dissect 5 2 (X ^ k * Poly1.eval PB (X * rrU) * Poly1.eval QB (X ^ 2 * rrV)))) := by
          ring
    _ = expand 5 (NeZero.ne 5) (tangGamma ℚ) *
          Poly1.eval (polyBetaInit k) (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by rw [h_eval_rel]

private lemma map_poly_eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : Poly1)
    (x : R⟦X⟧) :
    map φ (P.eval x) = P.eval (map φ x) := by
  induction P with
  | nil => simp
  | cons a as ih => simp only [Poly1.eval_cons, map_add, map_mul, map_intCast, ih]

private lemma map_dissect_ring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m r : ℕ)
    (f : R⟦X⟧) :
    map φ (dissect m r f) = dissect m r (map φ f) := by
  ext d; simp [coeff_dissect]

/-- Initial $5$-dissection identities `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-alpha-5}`
for $0 \le k \le 4$: over any commutative ring `R`,
$$\mathrm{dissect}\; 5\; 2\; (\gamma(X)\, \xi(X)^k) = \delta(X)\, P_{\alpha, k}(\xi(X)).$$ -/
theorem dissect_five_two_tangGamma_mul_tangXi_pow_lt_five (R : Type*) [CommRing R]
    {k : ℕ} (hk : k < 5) :
    dissect 5 2 (tangGamma R * tangXi R ^ k) =
      tangDelta R * (polyAlphaInit k).eval (tangXi R) := by
  have hint : dissect 5 2 (tangGamma ℤ * tangXi ℤ ^ k) =
      tangDelta ℤ * (polyAlphaInit k).eval (tangXi ℤ) := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_dissect_ring, map_mul, map_pow, map_tangGamma, map_tangXi, map_mul, map_tangDelta,
      map_poly_eval, map_tangXi]
    exact dissect_five_two_tangGamma_mul_tangXi_pow_lt_five_rat hk
  have h := congrArg (map (Int.castRingHom R)) hint
  rw [map_dissect_ring, map_mul, map_pow, map_tangGamma, map_tangXi, map_mul, map_tangDelta,
    map_poly_eval, map_tangXi] at h
  exact h

/-- Initial $5$-dissection identities `\eqref{ini-val-beta-1}`–`\eqref{ini-val-beta-5}`
for $0 \le k \le 4$: over any commutative ring `R`,
$$\mathrm{dissect}\; 5\; 2\; (\delta(X)\, \xi(X)^k) = \gamma(X)\, P_{\beta, k}(\xi(X)).$$ -/
theorem dissect_five_two_tangDelta_mul_tangXi_pow_lt_five (R : Type*) [CommRing R]
    {k : ℕ} (hk : k < 5) :
    dissect 5 2 (tangDelta R * tangXi R ^ k) =
      tangGamma R * (polyBetaInit k).eval (tangXi R) := by
  have hint : dissect 5 2 (tangDelta ℤ * tangXi ℤ ^ k) =
      tangGamma ℤ * (polyBetaInit k).eval (tangXi ℤ) := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_dissect_ring, map_mul, map_pow, map_tangDelta, map_tangXi, map_mul, map_tangGamma,
      map_poly_eval, map_tangXi]
    exact dissect_five_two_tangDelta_mul_tangXi_pow_lt_five_rat hk
  have h := congrArg (map (Int.castRingHom R)) hint
  rw [map_dissect_ring, map_mul, map_pow, map_tangDelta, map_tangXi, map_mul, map_tangGamma,
    map_poly_eval, map_tangXi] at h
  exact h

private lemma polyInit_eval_eq_sum {R : Type*} [CommRing R] (P : Poly1) (n : ℕ) (row : ℕ → ℤ)
    (hlen : P.length ≤ n) (hget : ∀ j : ℕ, P.getD j 0 = row (j + 1)) (x : R⟦X⟧) :
    P.eval x = ∑ j ∈ Finset.range n, (row (j + 1) : R⟦X⟧) * x ^ j := by
  rw [Poly1.eval_eq_sum]
  have hsum : ∑ j ∈ Finset.range P.length, (P.getD j 0 : R⟦X⟧) * x ^ j =
      ∑ j ∈ Finset.range P.length, (row (j + 1) : R⟦X⟧) * x ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hget j]
  rw [hsum]
  refine Finset.sum_subset (Finset.range_mono hlen) fun j _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [← hget j, List.getD_eq_default _ _ hnot, Int.cast_zero, zero_mul]

private lemma polyAlphaInit_eval_eq_sum {R : Type*} [CommRing R] {k : ℕ} (hk : k < 5)
    (x : R⟦X⟧) :
    (polyAlphaInit k).eval x =
      ∑ j ∈ Finset.range (5 * (k + 1)), (tangAlpha (k + 1) (j + 1) : R⟦X⟧) * x ^ j := by
  refine polyInit_eval_eq_sum (polyAlphaInit k) (5 * (k + 1)) (tangAlpha (k + 1)) ?_ ?_ x
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [polyAlphaInit_zero]; decide
    · rw [polyAlphaInit_one]; decide
    · rw [polyAlphaInit_two]; decide
    · rw [polyAlphaInit_three]; decide
    · rw [polyAlphaInit_four]; decide
  · intro j
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [polyAlphaInit_zero, tangAlpha_one_apply]; rfl
    · rw [polyAlphaInit_one, tangAlpha_two_apply]; rfl
    · rw [polyAlphaInit_two, tangAlpha_three_apply]; rfl
    · rw [polyAlphaInit_three, tangAlpha_four_apply]; rfl
    · rw [polyAlphaInit_four, tangAlpha_five_apply]; rfl

private lemma polyBetaInit_eval_eq_sum {R : Type*} [CommRing R] {k : ℕ} (hk : k < 5)
    (x : R⟦X⟧) :
    (polyBetaInit k).eval x =
      ∑ j ∈ Finset.range (5 * (k + 1)), (tangBeta (k + 1) (j + 1) : R⟦X⟧) * x ^ j := by
  refine polyInit_eval_eq_sum (polyBetaInit k) (5 * (k + 1)) (tangBeta (k + 1)) ?_ ?_ x
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [polyBetaInit_zero]; decide
    · rw [polyBetaInit_one]; decide
    · rw [polyBetaInit_two]; decide
    · rw [polyBetaInit_three]; decide
    · rw [polyBetaInit_four]; decide
  · intro j
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [polyBetaInit_zero, tangBeta_one_apply]; rfl
    · rw [polyBetaInit_one, tangBeta_two_apply]; rfl
    · rw [polyBetaInit_two, tangBeta_three_apply]; rfl
    · rw [polyBetaInit_three, tangBeta_four_apply]; rfl
    · rw [polyBetaInit_four, tangBeta_five_apply]; rfl

private lemma dissect_five_two_mul_tangXi_pow_induction (R : Type*) [CommRing R]
    (f g : R⟦X⟧) (M : ℕ → ℕ → ℤ)
    (hbase : ∀ k < 5, dissect 5 2 (f * tangXi R ^ k) =
      g * ∑ j ∈ Finset.range (5 * (k + 1)), (M (k + 1) (j + 1) : R⟦X⟧) * tangXi R ^ j)
    (hvanish : ∀ i j, 5 * i < j → M i j = 0)
    (hrec : ∀ {i : ℕ}, 6 ≤ i → ∀ j, M i j = ∑ r ∈ Finset.Icc 1 5, ∑ m ∈ Finset.Icc 1 5,
      if m < j then chernHirschhornRecCoeff r m * M (i - r) (j - m) else 0)
    (k : ℕ) :
    dissect 5 2 (f * tangXi R ^ k) =
      g * ∑ j ∈ Finset.range (5 * (k + 1)), (M (k + 1) (j + 1) : R⟦X⟧) * tangXi R ^ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk5 : k < 5
    · exact hbase k hk5
    · have hk_ge : 5 ≤ k := by omega
      rw [dissect_five_two_mul_tangXi_pow_rec f hk_ge]
      set ξ := tangXi R
      have hc_eq : ∀ r ∈ Finset.Icc 1 5,
          (∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff r m : R⟦X⟧) * ξ ^ m) =
            if r = 1 then 205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5
            else if r = 2 then
              215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5
            else if r = 3 then
              85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5
            else if r = 4 then 15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5
            else ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5 := by
        intro r hr
        rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide] at hr ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert,
          OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
          Finset.sum_singleton] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · rw [show chernHirschhornRecCoeff 1 1 = 205 from rfl,
            show chernHirschhornRecCoeff 1 2 = 4300 from rfl,
            show chernHirschhornRecCoeff 1 3 = 34000 from rfl,
            show chernHirschhornRecCoeff 1 4 = 120000 from rfl,
            show chernHirschhornRecCoeff 1 5 = 160000 from rfl]; push_cast; ring
        · rw [show chernHirschhornRecCoeff 2 1 = 215 from rfl,
            show chernHirschhornRecCoeff 2 2 = 4475 from rfl,
            show chernHirschhornRecCoeff 2 3 = 35000 from rfl,
            show chernHirschhornRecCoeff 2 4 = 122000 from rfl,
            show chernHirschhornRecCoeff 2 5 = 160000 from rfl]; push_cast; ring
        · rw [show chernHirschhornRecCoeff 3 1 = 85 from rfl,
            show chernHirschhornRecCoeff 3 2 = 1750 from rfl,
            show chernHirschhornRecCoeff 3 3 = 13525 from rfl,
            show chernHirschhornRecCoeff 3 4 = 46500 from rfl,
            show chernHirschhornRecCoeff 3 5 = 60000 from rfl]; push_cast; ring
        · rw [show chernHirschhornRecCoeff 4 1 = 15 from rfl,
            show chernHirschhornRecCoeff 4 2 = 305 from rfl,
            show chernHirschhornRecCoeff 4 3 = 2325 from rfl,
            show chernHirschhornRecCoeff 4 4 = 7875 from rfl,
            show chernHirschhornRecCoeff 4 5 = 10000 from rfl]; push_cast; ring
        · rw [show chernHirschhornRecCoeff 5 1 = 1 from rfl,
            show chernHirschhornRecCoeff 5 2 = 20 from rfl,
            show chernHirschhornRecCoeff 5 3 = 150 from rfl,
            show chernHirschhornRecCoeff 5 4 = 500 from rfl,
            show chernHirschhornRecCoeff 5 5 = 625 from rfl]; push_cast; ring
      have hc_eq1 : 205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5 =
          ∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff 1 m : R⟦X⟧) * ξ ^ m := by
        simpa using (hc_eq 1 (by decide)).symm
      have hc_eq2 : 215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5 =
          ∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff 2 m : R⟦X⟧) * ξ ^ m := by
        simpa using (hc_eq 2 (by decide)).symm
      have hc_eq3 : 85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5 =
          ∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff 3 m : R⟦X⟧) * ξ ^ m := by
        simpa using (hc_eq 3 (by decide)).symm
      have hc_eq4 : 15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5 =
          ∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff 4 m : R⟦X⟧) * ξ ^ m := by
        simpa using (hc_eq 4 (by decide)).symm
      have hc_eq5 : ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5 =
          ∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff 5 m : R⟦X⟧) * ξ ^ m := by
        simpa using (hc_eq 5 (by decide)).symm
      have hsum_r :
          (205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5) *
              dissect 5 2 (f * ξ ^ (k - 1)) +
            (215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5) *
              dissect 5 2 (f * ξ ^ (k - 2)) +
            (85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5) *
              dissect 5 2 (f * ξ ^ (k - 3)) +
            (15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5) *
              dissect 5 2 (f * ξ ^ (k - 4)) +
            (ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5) *
              dissect 5 2 (f * ξ ^ (k - 5)) =
            ∑ r ∈ Finset.Icc 1 5,
              (∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff r m : R⟦X⟧) * ξ ^ m) *
                dissect 5 2 (f * ξ ^ (k - r)) := by
        rw [hc_eq1, hc_eq2, hc_eq3, hc_eq4, hc_eq5]
        rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
          Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
        ring
      rw [hsum_r]
      have hterm_r : ∀ r ∈ Finset.Icc 1 5,
          (∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff r m : R⟦X⟧) * ξ ^ m) *
              dissect 5 2 (f * ξ ^ (k - r)) =
            g * ∑ j ∈ Finset.range (5 * (k + 1)),
              (∑ m ∈ Finset.Icc 1 5,
                if m < j + 1 then
                  (chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j + 1 - m) : R⟦X⟧)
                else 0) * ξ ^ j := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        rw [ih (k - r) (by omega), show k - r + 1 = k + 1 - r by omega]
        have hswap :
            (∑ m ∈ Finset.Icc 1 5, (chernHirschhornRecCoeff r m : R⟦X⟧) * ξ ^ m) *
              (g * ∑ j ∈ Finset.range (5 * (k + 1 - r)),
                (M (k + 1 - r) (j + 1) : R⟦X⟧) * ξ ^ j) =
            g * ∑ m ∈ Finset.Icc 1 5, ∑ j ∈ Finset.range (5 * (k + 1 - r)),
              ((chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j + 1) : R⟦X⟧)) *
                ξ ^ (j + m) := by
          rw [Finset.sum_mul]; conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]; ring
        rw [hswap]; congr 1
        have hinner : ∀ m ∈ Finset.Icc 1 5,
            (∑ j ∈ Finset.range (5 * (k + 1 - r)),
              ((chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j + 1) : R⟦X⟧)) *
                ξ ^ (j + m)) =
            ∑ j' ∈ Finset.range (5 * (k + 1)),
              (if m < j' + 1 then
                (chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j' + 1 - m) : R⟦X⟧)
              else 0) * ξ ^ j' := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          trans ∑ j' ∈ (Finset.range (5 * (k + 1))).filter
              (fun j' ↦ m < j' + 1 ∧ j' - m < 5 * (k + 1 - r)),
              (if m < j' + 1 then
                (chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j' + 1 - m) : R⟦X⟧)
              else 0) * ξ ^ j'
          · refine Finset.sum_nbij' (fun j ↦ j + m) (fun j' ↦ j' - m)
              (fun j hj ↦ ?_) (fun j' hj' ↦ ?_) (fun j _ ↦ by omega) (fun j' hj' ↦ ?_)
              (fun j _ ↦ ?_)
            · rw [Finset.mem_range] at hj
              rw [Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, by omega, by omega⟩
            · rw [Finset.mem_filter] at hj'; exact Finset.mem_range.mpr hj'.2.2
            · rw [Finset.mem_filter] at hj'; omega
            · rw [ite_eq_left (by omega), show j + m + 1 - m = j + 1 by omega]
          · refine Finset.sum_subset (Finset.filter_subset _ _) fun j' hj' hnot ↦ ?_
            rw [Finset.mem_filter, not_and] at hnot
            rw [Finset.mem_range] at hj'
            split_ifs with hlt
            · have hge := hnot (Finset.mem_range.mpr hj')
              have hge2 : ¬ j' - m < 5 * (k + 1 - r) := fun hlt2 ↦ hge ⟨hlt, hlt2⟩
              rw [hvanish (k + 1 - r) (j' + 1 - m) (by omega), Int.cast_zero, mul_zero, zero_mul]
            · exact zero_mul _
        calc ∑ m ∈ Finset.Icc 1 5, ∑ j ∈ Finset.range (5 * (k + 1 - r)),
              ((chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j + 1) : R⟦X⟧)) *
                ξ ^ (j + m)
            = ∑ m ∈ Finset.Icc 1 5, ∑ j' ∈ Finset.range (5 * (k + 1)),
                (if m < j' + 1 then
                  (chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j' + 1 - m) : R⟦X⟧)
                else 0) * ξ ^ j' := Finset.sum_congr rfl hinner
          _ = ∑ j' ∈ Finset.range (5 * (k + 1)), ∑ m ∈ Finset.Icc 1 5,
                (if m < j' + 1 then
                  (chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j' + 1 - m) : R⟦X⟧)
                else 0) * ξ ^ j' := Finset.sum_comm
          _ = ∑ j' ∈ Finset.range (5 * (k + 1)),
                (∑ m ∈ Finset.Icc 1 5,
                  if m < j' + 1 then
                    (chernHirschhornRecCoeff r m : R⟦X⟧) * (M (k + 1 - r) (j' + 1 - m) : R⟦X⟧)
                  else 0) * ξ ^ j' := by
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl hterm_r, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [hrec (by omega) (j + 1), Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp

/-- General $5$-dissection formula `\eqref{key-subs-1}`: over any commutative ring `R` and for
every $k \ge 0$ (corresponding to $i = k + 1 \ge 1$),
$$\mathrm{dissect}\; 5\; 2\; (\gamma(X)\, \xi(X)^k) =
  \delta(X) \sum_{j=0}^{5(k+1)-1} \alpha_{k+1, j+1}\, \xi(X)^j.$$ -/
theorem dissect_five_two_tangGamma_mul_tangXi_pow (R : Type*) [CommRing R] (k : ℕ) :
    dissect 5 2 (tangGamma R * tangXi R ^ k) =
      tangDelta R *
        ∑ j ∈ Finset.range (5 * (k + 1)), (tangAlpha (k + 1) (j + 1) : R⟦X⟧) * tangXi R ^ j :=
  dissect_five_two_mul_tangXi_pow_induction R (tangGamma R) (tangDelta R) tangAlpha
    (fun m hm ↦ by
      rw [dissect_five_two_tangGamma_mul_tangXi_pow_lt_five R hm, polyAlphaInit_eval_eq_sum hm])
    (fun _ _ h ↦ tangAlpha_eq_zero_of_gt h)
    (fun hi j ↦ tangAlpha_of_six_le hi j)
    k

/-- General $5$-dissection formula `\eqref{key-subs-2}`: over any commutative ring `R` and for
every $k \ge 0$ (corresponding to $i = k + 1 \ge 1$),
$$\mathrm{dissect}\; 5\; 2\; (\delta(X)\, \xi(X)^k) =
  \gamma(X) \sum_{j=0}^{5(k+1)-1} \beta_{k+1, j+1}\, \xi(X)^j.$$ -/
theorem dissect_five_two_tangDelta_mul_tangXi_pow (R : Type*) [CommRing R] (k : ℕ) :
    dissect 5 2 (tangDelta R * tangXi R ^ k) =
      tangGamma R *
        ∑ j ∈ Finset.range (5 * (k + 1)), (tangBeta (k + 1) (j + 1) : R⟦X⟧) * tangXi R ^ j :=
  dissect_five_two_mul_tangXi_pow_induction R (tangDelta R) (tangGamma R) tangBeta
    (fun m hm ↦ by
      rw [dissect_five_two_tangDelta_mul_tangXi_pow_lt_five R hm, polyBetaInit_eval_eq_sum hm])
    (fun _ _ h ↦ tangBeta_eq_zero_of_gt h)
    (fun hi j ↦ tangBeta_of_six_le hi j)
    k

private lemma dissect_ten_five_sptOmegaSeries_rat :
    dissect 10 5 (sptOmegaSeries ℚ) = tangGamma ℚ * polyBB1.eval (tangXi ℚ) := by
  let r0 := rogersRamanujan ℚ
  let s0 := expand 2 (NeZero.ne 2) r0
  let E1 := pentagonalSeries ℚ
  let E2 := expand 2 (NeZero.ne 2) E1
  let E5 := expand 5 (NeZero.ne 5) E1
  let E10 := expand 10 (NeZero.ne 10) E1
  let E25 := expand 25 (NeZero.ne 25) E1
  let E50 := expand 50 (NeZero.ne 50) E1
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries ℚ
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 5)
  have huE25 : IsUnit E25 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 25)
  have huE50 : IsUnit E50 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 50)
  have hur0 : IsUnit r0 := isUnit_rogersRamanujan ℚ
  have hus0 : IsUnit s0 := (expand 2 (NeZero.ne 2)).isUnit_map hur0
  let PC := Poly1.pow q1Poly1 6
  let QC := Poly1.pow p2Poly1 9
  let pre5 : ℚ⟦X⟧ :=
    E25 ^ 30 * E50 ^ 9 * Ring.inverse E5 ^ 36 * Ring.inverse rrU ^ 24 * Ring.inverse rrV ^ 9
  let pre0 : ℚ⟦X⟧ :=
    E5 ^ 30 * E10 ^ 9 * Ring.inverse E1 ^ 36 * Ring.inverse r0 ^ 24 * Ring.inverse s0 ^ 9
  have hpre : pre5 = expand 5 (NeZero.ne 5) pre0 := by
    dsimp only [pre5, pre0, rrU, rrV, r0, s0, E5, E10, E2, E1]
    rw [rogersRamanujanFive_def]
    simp only [map_mul, map_pow]
    rw [expand_ringInverse_of_isUnit (NeZero.ne 5) huE1,
      expand_ringInverse_of_isUnit (NeZero.ne 5) hur0,
      expand_ringInverse_of_isUnit (NeZero.ne 5) hus0,
      expand_five_expand_five, expand_five_expand_ten, expand_five_expand_two]
  have h21 : dissect 2 1 (sptOmegaSeries ℚ) =
      expand 5 (NeZero.ne 5) pre0 * (X ^ 0 * PC.eval (X * rrU) * QC.eval (X ^ 2 * rrV)) := by
    rw [← hpre, dissect_two_one_sptOmegaSeries ℚ]
    change expand 2 (NeZero.ne 2) (pentagonalSeries ℚ) ^ 9 *
        Ring.inverse (pentagonalSeries ℚ) ^ 6 =
      pre5 * (X ^ 0 * PC.eval (X * rrU) * QC.eval (X ^ 2 * rrV))
    rw [expand_two_pentagonalSeries_rat_eq, ringInverse_pentagonalSeries_rat_eq]
    dsimp only [pre5, PC, QC, E5, E10, E25, E50, E1]
    simp only [Poly1.eval_pow, pow_zero, one_mul]
    ring
  rw [← dissect_five_two_dissect_two_one, h21, dissect_expand_mul _ (by decide : 2 < 5)]
  have hpoly := bb1_poly_id pDxi_mul_expand_five_tangXi_rat
  dsimp only at hpoly
  have hdis := dissect_five_poly_mul_eval 0 2 (by decide) PC QC rrU rrV
    rrU_mem_range rrV_mem_range pDX_mul_X_pow_five_rat
  have hN15 : Poly2.eval pN15 rrU rrV =
      (1 + 5 * expand 5 (NeZero.ne 5) (tangXi ℚ)) * Poly2.eval pDxi rrU rrV := by
    have hpoly15 : Poly2.eval pN15 rrU rrV =
        Poly2.eval pDxi rrU rrV + 5 * Poly2.eval pNxi rrU rrV := by
      rw [eval_pN15, eval_pDxi, eval_pNxi]; ring
    rw [hpoly15, ← pDxi_mul_expand_five_tangXi_rat]
    ring
  have h15_5 : 1 + 5 * expand 5 (NeZero.ne 5) (tangXi ℚ) =
      E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50) := by
    have huE10 : IsUnit (expand 10 (NeZero.ne 10) E1) :=
      isUnit_expand_pentagonalSeries ℚ (NeZero.ne 10)
    have h := congrArg (expand 5 (NeZero.ne 5)) (one_add_five_mul_tangXi ℚ)
    rw [map_add, map_one, map_mul, map_ofNat, map_mul, map_mul, map_pow,
      expand_five_expand_two, expand_five_expand_five,
      expand_ringInverse_of_isUnit (NeZero.ne 5) ((huE1.pow 5).mul huE10),
      map_mul, map_pow, expand_five_expand_ten] at h
    exact h
  have hE5_c : Ring.inverse E5 * E5 = 1 := Ring.inverse_mul_cancel _ huE5
  have hE25_c : Ring.inverse E25 * E25 = 1 := Ring.inverse_mul_cancel _ huE25
  have hu_c : Ring.inverse rrU * rrU = 1 := Ring.inverse_mul_cancel _ isUnit_rrU
  have hv_c : Ring.inverse rrV * rrV = 1 := Ring.inverse_mul_cancel _ isUnit_rrV
  have h4_c : Ring.inverse (E5 ^ 4 * E50 ^ 2) * (E5 ^ 4 * E50 ^ 2) = 1 :=
    Ring.inverse_mul_cancel _ ((huE5.pow 4).mul (huE50.pow 2))
  have h5_c : Ring.inverse (E5 ^ 5 * E50) * (E5 ^ 5 * E50) = 1 :=
    Ring.inverse_mul_cancel _ ((huE5.pow 5).mul huE50)
  have hDxi5_15 :
      Poly2.eval pDxi rrU rrV ^ 5 * (1 + 5 * expand 5 (NeZero.ne 5) (tangXi ℚ)) ^ 2 =
        1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 10 * E50 ^ 8 * Ring.inverse E25 ^ 18 := by
    have hpow5 : Poly2.eval pDxi rrU rrV ^ 5 *
        (E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2)) ^ 5 = (4 * rrU ^ 2 * rrV) ^ 5 := by
      have h := congrArg (· ^ 5) pDxi_mul_one_add_four_xi5_rat
      rw [mul_pow, one_add_four_xi5_rat] at h
      exact h
    have hclear5 : Poly2.eval pDxi rrU rrV ^ 5 * E10 ^ 10 * E25 ^ 20 =
        1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 := by
      have h1 : Poly2.eval pDxi rrU rrV ^ 5 * E10 ^ 10 * E25 ^ 20 *
          (Ring.inverse (E5 ^ 4 * E50 ^ 2) * (E5 ^ 4 * E50 ^ 2)) ^ 5 =
          (Poly2.eval pDxi rrU rrV ^ 5 *
            (E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2)) ^ 5) *
            (E5 ^ 4 * E50 ^ 2) ^ 5 := by ring
      rw [h4_c, one_pow, mul_one, hpow5] at h1
      calc Poly2.eval pDxi rrU rrV ^ 5 * E10 ^ 10 * E25 ^ 20
          = (4 * rrU ^ 2 * rrV) ^ 5 * (E5 ^ 4 * E50 ^ 2) ^ 5 := h1
        _ = 1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 := by ring
    refine (((huE5.pow 10).mul (huE50.pow 2)).mul (huE25.pow 18)).mul_right_cancel ?_
    rw [h15_5]
    have hlhs :
        Poly2.eval pDxi rrU rrV ^ 5 * (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ^ 2 *
          (E5 ^ 10 * E50 ^ 2 * E25 ^ 18) =
        1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 := by
      calc Poly2.eval pDxi rrU rrV ^ 5 * (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ^ 2 *
            (E5 ^ 10 * E50 ^ 2 * E25 ^ 18)
          = (Poly2.eval pDxi rrU rrV ^ 5 * E10 ^ 10 * E25 ^ 20) *
              (Ring.inverse (E5 ^ 5 * E50) * (E5 ^ 5 * E50)) ^ 2 := by ring
        _ = 1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 := by rw [hclear5, h5_c]; ring
    have hrhs :
        (1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 10 * E50 ^ 8 * Ring.inverse E25 ^ 18) *
          (E5 ^ 10 * E50 ^ 2 * E25 ^ 18) =
        1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 := by
      calc (1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 10 * E50 ^ 8 * Ring.inverse E25 ^ 18) *
            (E5 ^ 10 * E50 ^ 2 * E25 ^ 18)
          = 1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 *
              (Ring.inverse E25 * E25) ^ 18 := by ring
        _ = 1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 20 * E50 ^ 10 := by rw [hE25_c]; ring
    exact hlhs.trans hrhs.symm
  have hNA1 : Poly2.eval pNA1 rrU rrV =
      rrU ^ 5 * rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 * (E5 ^ 6 * Ring.inverse E25 ^ 6) :=
    pNA1_eq_rat
  let W : ℚ⟦X⟧ :=
    1024 * Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
      Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
      rrU ^ 40 * rrV ^ 32 * Poly2.eval pVP rrU rrV ^ 16 * E5 ^ 48
  have huW : IsUnit W := by
    have h1024 : IsUnit (1024 : ℚ⟦X⟧) := by
      rw [isUnit_iff_constantCoeff, map_ofNat]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    exact ((((((h1024.mul (isUnit_pDX_rat.pow _)).mul (isUnit_pDxi_rat.pow _)).mul
      (isUnit_rrU.pow 40)).mul (isUnit_rrV.pow 32)).mul (isUnit_pVP_rat.pow 16)).mul
      (huE5.pow 48))
  have h_eval_rel :
      pre5 * expand 5 (NeZero.ne 5)
          (dissect 5 2 (X ^ 0 * Poly1.eval PC (X * rrU) * Poly1.eval QC (X ^ 2 * rrV))) =
        expand 5 (NeZero.ne 5) (tangGamma ℚ) *
          Poly1.eval polyBB1 (expand 5 (NeZero.ne 5) (tangXi ℚ)) := by
    refine huW.mul_left_cancel ?_
    have h_id1 :
        (Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
            (rrU ^ 6 * rrV ^ 18 * Poly2.eval pVP rrU rrV ^ 16 *
              Poly2.eval pDxi rrU rrV ^ 3 * Poly2.eval pN15 rrU rrV ^ 2) *
            Poly2.eval (dissectPoly2 0 2 PC QC) rrU rrV) *
          (E25 ^ 48 * E5 ^ 2 * E50) =
        W * (pre5 * expand 5 (NeZero.ne 5)
          (dissect 5 2 (X ^ 0 * Poly1.eval PC (X * rrU) * Poly1.eval QC (X ^ 2 * rrV)))) := by
      rw [← hdis, hN15]
      dsimp only [W, pre5]
      have hsub_term :
          Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
              (rrU ^ 6 * rrV ^ 18 * Poly2.eval pVP rrU rrV ^ 16 *
                Poly2.eval pDxi rrU rrV ^ 3 *
                ((1 + 5 * expand 5 (NeZero.ne 5) (tangXi ℚ)) * Poly2.eval pDxi rrU rrV) ^ 2) *
              Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
              (E25 ^ 48 * E5 ^ 2 * E50) =
            (1024 * Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
              Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
              rrU ^ 40 * rrV ^ 32 * Poly2.eval pVP rrU rrV ^ 16 * E5 ^ 48) *
              (E25 ^ 30 * E50 ^ 9 * Ring.inverse E5 ^ 36 *
                Ring.inverse rrU ^ 24 * Ring.inverse rrV ^ 9) := by
        have h_mid :
            Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
                (rrU ^ 6 * rrV ^ 18 * Poly2.eval pVP rrU rrV ^ 16 *
                  Poly2.eval pDxi rrU rrV ^ 3 *
                  ((1 + 5 * expand 5 (NeZero.ne 5) (tangXi ℚ)) * Poly2.eval pDxi rrU rrV) ^ 2) *
                Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
                (E25 ^ 48 * E5 ^ 2 * E50) =
              Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
                Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
                rrU ^ 6 * rrV ^ 18 * Poly2.eval pVP rrU rrV ^ 16 *
                (Poly2.eval pDxi rrU rrV ^ 5 *
                  (1 + 5 * expand 5 (NeZero.ne 5) (tangXi ℚ)) ^ 2) *
                E25 ^ 48 * E5 ^ 2 * E50 := by ring
        rw [h_mid, hDxi5_15]
        calc Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
              Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
              rrU ^ 6 * rrV ^ 18 * Poly2.eval pVP rrU rrV ^ 16 *
              (1024 * rrU ^ 10 * rrV ^ 5 * E5 ^ 10 * E50 ^ 8 * Ring.inverse E25 ^ 18) *
              E25 ^ 48 * E5 ^ 2 * E50
            = (1024 * Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
                Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
                rrU ^ 16 * rrV ^ 23 * Poly2.eval pVP rrU rrV ^ 16 *
                E5 ^ 12 * E50 ^ 9 * E25 ^ 30) *
                (Ring.inverse E25 * E25) ^ 18 * 1 ^ 36 * 1 ^ 24 * 1 ^ 9 := by ring
          _ = (1024 * Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
                Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
                rrU ^ 16 * rrV ^ 23 * Poly2.eval pVP rrU rrV ^ 16 *
                E5 ^ 12 * E50 ^ 9 * E25 ^ 30) *
                (Ring.inverse E25 * E25) ^ 18 *
                (Ring.inverse E5 * E5) ^ 36 * (Ring.inverse rrU * rrU) ^ 24 *
                (Ring.inverse rrV * rrV) ^ 9 := by rw [hE5_c, hu_c, hv_c]
          _ = _ := by rw [hE25_c]; ring
      linear_combination hsub_term * expand 5 (NeZero.ne 5)
        (dissect 5 2 (X ^ 0 * Poly1.eval PC (X * rrU) * Poly1.eval QC (X ^ 2 * rrV)))
    have hgamma5 : expand 5 (NeZero.ne 5) (tangGamma ℚ) = E5 ^ 2 * E50 := by
      rw [tangGamma_def, map_mul, map_pow, expand_five_expand_ten]
    have h_id2 :
        (Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
            (1024 * Poly2.eval pNA1 rrU rrV ^ 8) *
            Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
            Poly1.eval polyBB1 (expand 5 (NeZero.ne 5) (tangXi ℚ))) *
          (E25 ^ 48 * E5 ^ 2 * E50) =
        W * (expand 5 (NeZero.ne 5) (tangGamma ℚ) *
          Poly1.eval polyBB1 (expand 5 (NeZero.ne 5) (tangXi ℚ))) := by
      rw [hNA1, hgamma5]
      dsimp only [W]
      calc (Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
              (1024 * (rrU ^ 5 * rrV ^ 4 * Poly2.eval pVP rrU rrV ^ 2 *
                (E5 ^ 6 * Ring.inverse E25 ^ 6)) ^ 8) *
              Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
              Poly1.eval polyBB1 (expand 5 (NeZero.ne 5) (tangXi ℚ))) *
            (E25 ^ 48 * E5 ^ 2 * E50)
          = (1024 * Poly2.eval pDX rrU rrV ^ dissectMaxR 0 PC QC *
              Poly2.eval pDxi rrU rrV ^ (polyBB1.length - 1) *
              rrU ^ 40 * rrV ^ 32 * Poly2.eval pVP rrU rrV ^ 16 * E5 ^ 48) *
              (E5 ^ 2 * E50 * Poly1.eval polyBB1 (expand 5 (NeZero.ne 5) (tangXi ℚ))) *
              (Ring.inverse E25 * E25) ^ 48 := by ring
        _ = _ := by rw [hE25_c]; ring
    rw [← h_id1, hpoly, h_id2]
  refine expand_five_injective ?_
  rw [map_mul, ← hpre, h_eval_rel, map_mul, expand_five_poly_eval]

/-- Baruah–Begum generating function `\eqref{BB-gf-1}`: over any commutative ring `R`,
$$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(10n + 5)\, X^n =
  \gamma(X)\left(18 + 720\xi(X) + 7625\xi(X)^2 + 32500\xi(X)^3 + 50000\xi(X)^4\right).$$ -/
theorem dissect_ten_five_sptOmegaSeries (R : Type*) [CommRing R] :
    dissect 10 5 (sptOmegaSeries R) = tangGamma R * polyBB1.eval (tangXi R) := by
  have hint : dissect 10 5 (sptOmegaSeries ℤ) = tangGamma ℤ * polyBB1.eval (tangXi ℤ) := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_dissect_ring, map_sptOmegaSeries_ring, map_mul, map_tangGamma, map_poly_eval,
      map_tangXi]
    exact dissect_ten_five_sptOmegaSeries_rat
  have h := congrArg (map (Int.castRingHom R)) hint
  rw [map_dissect_ring, map_sptOmegaSeries_ring, map_mul, map_tangGamma, map_poly_eval,
    map_tangXi] at h
  exact h

private lemma polyBB2_eval_eq_comb {R : Type*} [CommRing R] (x : R⟦X⟧) :
    polyBB2.eval x =
      18 * (polyAlphaInit 0).eval x + 720 * (polyAlphaInit 1).eval x +
        7625 * (polyAlphaInit 2).eval x + 32500 * (polyAlphaInit 3).eval x +
        50000 * (polyAlphaInit 4).eval x := by
  have hlen : polyBB2.length = 17 := rfl
  have hmax : ∀ k < 5, (polyAlphaInit k).length ≤ 17 := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hcoeff : ∀ i ∈ Finset.range 17,
      (polyBB2.getD i 0 : R⟦X⟧) =
        18 * ((polyAlphaInit 0).getD i 0 : R⟦X⟧) + 720 * ((polyAlphaInit 1).getD i 0 : R⟦X⟧) +
          7625 * ((polyAlphaInit 2).getD i 0 : R⟦X⟧) +
          32500 * ((polyAlphaInit 3).getD i 0 : R⟦X⟧) +
          50000 * ((polyAlphaInit 4).getD i 0 : R⟦X⟧) := by
    intro i hi
    have hi17 : i < 17 := Finset.mem_range.mp hi
    have hZ : polyBB2.getD i 0 =
        18 * (polyAlphaInit 0).getD i 0 + 720 * (polyAlphaInit 1).getD i 0 +
          7625 * (polyAlphaInit 2).getD i 0 + 32500 * (polyAlphaInit 3).getD i 0 +
          50000 * (polyAlphaInit 4).getD i 0 := by
      interval_cases i <;> decide
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using congrArg (Int.cast : ℤ → R⟦X⟧) hZ
  have hsum_eq : ∀ k < 5, (polyAlphaInit k).eval x =
      ∑ i ∈ Finset.range 17, ((polyAlphaInit k).getD i 0 : R⟦X⟧) * x ^ i := by
    intro k hk
    rw [Poly1.eval_eq_sum]
    refine Finset.sum_subset (Finset.range_mono (hmax k hk)) fun i _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [List.getD_eq_default _ _ hnot, Int.cast_zero, zero_mul]
  rw [Poly1.eval_eq_sum, hlen, hsum_eq 0 (by decide), hsum_eq 1 (by decide),
    hsum_eq 2 (by decide), hsum_eq 3 (by decide), hsum_eq 4 (by decide)]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hcoeff i hi]; ring

/-- Baruah–Begum generating function `\eqref{BB-gf-2}`: over any commutative ring `R`,
$$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(50n + 25)\, X^n =
  \delta(X) \sum_{j=0}^{16} x_{2, j+1}\, \xi(X)^j.$$ -/
theorem dissect_fifty_twentyFive_sptOmegaSeries (R : Type*) [CommRing R] :
    dissect 50 25 (sptOmegaSeries R) = tangDelta R * polyBB2.eval (tangXi R) := by
  rw [← dissect_five_two_dissect_ten_five, dissect_ten_five_sptOmegaSeries R]
  set ξ := tangXi R
  have hexp : tangGamma R * polyBB1.eval ξ =
      ((18 : ℕ) : R⟦X⟧) * (tangGamma R * ξ ^ 0) + ((720 : ℕ) : R⟦X⟧) * (tangGamma R * ξ ^ 1) +
        ((7625 : ℕ) : R⟦X⟧) * (tangGamma R * ξ ^ 2) +
        ((32500 : ℕ) : R⟦X⟧) * (tangGamma R * ξ ^ 3) +
        ((50000 : ℕ) : R⟦X⟧) * (tangGamma R * ξ ^ 4) := by
    rw [eval_polyBB1]
    push_cast
    ring
  have hofNat : ∀ (c : ℕ) (f : R⟦X⟧),
      dissect 5 2 ((c : R⟦X⟧) * f) = (c : R⟦X⟧) * dissect 5 2 f := fun c f ↦ by
    ext d; simp [coeff_dissect]
  rw [hexp, dissect_add, dissect_add, dissect_add, dissect_add,
    hofNat 18, hofNat 720, hofNat 7625, hofNat 32500, hofNat 50000,
    dissect_five_two_tangGamma_mul_tangXi_pow_lt_five R (by decide),
    dissect_five_two_tangGamma_mul_tangXi_pow_lt_five R (by decide),
    dissect_five_two_tangGamma_mul_tangXi_pow_lt_five R (by decide),
    dissect_five_two_tangGamma_mul_tangXi_pow_lt_five R (by decide),
    dissect_five_two_tangGamma_mul_tangXi_pow_lt_five R (by decide),
    polyBB2_eval_eq_comb ξ]
  simp only [Nat.cast_ofNat]
  ring

end InitialDissectionIdentities

end Papers.arxiv_2201_01642
