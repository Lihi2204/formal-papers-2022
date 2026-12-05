module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.MinimumWeight
public import Papers.arxiv_2210_16165.ModularGrayMap
public import Papers.arxiv_2210_16165.PermutedGray
public import Papers.arxiv_2210_16165.StandardForm

/-!
# The Octocode Example and Its Modular Gray Images

This module formalizes the Octocode example over `ZMod 8` from Manish K Gupta,
*On Modular Gray Map* (`arXiv:2210.16165v1`), under standard Lean axioms. It defines the `4 × 8`
generator matrix `G_8` and its linear code `octocodeCode` over `ZMod 8`, proves Euclidean
self-orthogonality, cardinality `8 ^ 4`, and Euclidean self-duality, verifies that the displayed
`4 × 16` image matrix over `ZMod 4` equals the image of `G_8` under the permuted modular Gray map
`ξ^3_g` while differing from the unpermuted image `modularGrayMatrix 3 octocodeGenMatrix`, and
establishes the exact minimum homogeneous weight `10` of `octocodeCode` together with the induced
minimum Lee weight `10` of both its `ξ^3_g` and `η^3_g` images over `ZMod 4`.

## Main declarations

* **Minimum-weight preservation under `permutedModularGrayThreeWord`**:
  `Papers.arxiv_2210_16165.homogeneousMinWeight_image_permutedModularGrayThreeWord`,
  `Papers.arxiv_2210_16165.leeMinWeight_image_permutedModularGrayThreeWord`.
* **Octocode structure and Euclidean self-duality**:
  `Papers.arxiv_2210_16165.octocodeGenMatrix`,
  `Papers.arxiv_2210_16165.octocodeCode`,
  `Papers.arxiv_2210_16165.octocodeGenMatrix_mul_transpose`,
  `Papers.arxiv_2210_16165.octocodeCode_isSelfOrthogonal`,
  `Papers.arxiv_2210_16165.octocodeGenMatrix_vecMul_injective`,
  `Papers.arxiv_2210_16165.natCard_octocodeCode`,
  `Papers.arxiv_2210_16165.octocodeCode_isSelfDual`.
* **Permuted vs. unpermuted modular Gray images and minimum weights**:
  `Papers.arxiv_2210_16165.displayedOctocodeImageMatrix`,
  `Papers.arxiv_2210_16165.permutedModularGrayThreeMatrix_octocodeGenMatrix`,
  `Papers.arxiv_2210_16165.modularGrayMatrix_octocodeGenMatrix_ne_displayed`,
  `Papers.arxiv_2210_16165.natCard_image_permutedModularGrayThreeWord_octocodeCode`,
  `Papers.arxiv_2210_16165.homogeneousWeight_octocodeGenMatrix_row`,
  `Papers.arxiv_2210_16165.leeWeight_displayedOctocodeImageMatrix_row`,
  `Papers.arxiv_2210_16165.homogeneousMinWeight_octocodeCode_pos`,
  `Papers.arxiv_2210_16165.homogeneousMinWeight_octocodeCode_le`,
  `Papers.arxiv_2210_16165.homogeneousMinWeight_octocodeCode`,
  `Papers.arxiv_2210_16165.leeMinWeight_image_permutedModularGrayThreeWord_octocodeCode`,
  `Papers.arxiv_2210_16165.leeMinWeight_image_modularGray_octocodeCode`.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Subsection 3.1 Example (lines 530–552): the Octocode generator matrix `G_8` over `ZMod 8`
  (lines 533–540) and its displayed `4 × 16` image matrix over `ZMod 4` (lines 544–550).

## Formalization Notes

* In the Octocode example (`mgray.tex`, `arXiv:2210.16165v1`, lines 541–550), the prose and
  display label write `η^3_g(G_8)` for the image of `G_8`, whereas the displayed `4 × 16` matrix
  at lines 544–550 is the image of `G_8` under the permuted map `ξ^3_g` (lines 495–503) rather
  than the unpermuted map `η^3_g` (lines 373–384; for instance, `6` maps to `(0, 2)` under
  `ξ^3_g` vs. `(2, 0)` under `η^3_g`, and `5` maps to `(3, 1)` under `ξ^3_g` vs. `(3, 3)` under
  `η^3_g`). The theorem `permutedModularGrayThreeMatrix_octocodeGenMatrix` proves exact equality
  for `ξ^3_g`, while `modularGrayMatrix_octocodeGenMatrix_ne_displayed` proves that the unpermuted
  image `modularGrayMatrix 3 octocodeGenMatrix` differs from the displayed matrix.
-/

public section

namespace Papers.arxiv_2210_16165

open Matrix

/-! ### Minimum-weight preservation for `permutedModularGrayThreeWord` -/

section MinWeightImage

/-- Applying `permutedModularGrayThreeWord` preserves minimum homogeneous weight from codes in
`ι → ZMod 8` to their images in `ι × Fin 2 → ZMod 4`. -/
theorem homogeneousMinWeight_image_permutedModularGrayThreeWord {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 8)) :
    homogeneousMinWeight 2 2 (permutedModularGrayThreeWord '' C) =
      homogeneousMinWeight 2 3 C := by
  rw [homogeneousMinWeight_def, homogeneousMinWeight_def]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy0, rfl⟩
    exact ⟨x, hx, by simpa using hy0,
      (homogeneousWeight_permutedModularGrayThreeWord x).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨permutedModularGrayThreeWord x, Set.mem_image_of_mem _ hx,
      by simpa using hx0, homogeneousWeight_permutedModularGrayThreeWord x⟩

/-- The minimum Lee weight of the `permutedModularGrayThreeWord` image of a code over `ZMod 8`
equals the minimum homogeneous weight of the code over `ZMod 8`. -/
theorem leeMinWeight_image_permutedModularGrayThreeWord {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 8)) :
    leeMinWeight (permutedModularGrayThreeWord '' C) = homogeneousMinWeight 2 3 C := by
  rw [← homogeneousMinWeight_two_two, homogeneousMinWeight_image_permutedModularGrayThreeWord]

end MinWeightImage

/-! ### The Octocode example over `ZMod 8` -/

section Octocode

/-- The `4 × 8` generator matrix `G_8` of the Octocode over `ZMod 8`. -/
def octocodeGenMatrix : Matrix (Fin 4) (Fin 8) (ZMod 8) :=
  Matrix.of fun r ↦
    match r with
    | 0 => ![5, 7, 5, 6, 1, 0, 0, 0]
    | 1 => ![5, 0, 7, 5, 6, 1, 0, 0]
    | 2 => ![5, 0, 0, 7, 5, 6, 1, 0]
    | 3 => ![5, 0, 0, 0, 7, 5, 6, 1]

theorem octocodeGenMatrix_def :
    octocodeGenMatrix =
      Matrix.of fun r ↦
        match r with
        | 0 => ![5, 7, 5, 6, 1, 0, 0, 0]
        | 1 => ![5, 0, 7, 5, 6, 1, 0, 0]
        | 2 => ![5, 0, 0, 7, 5, 6, 1, 0]
        | 3 => ![5, 0, 0, 0, 7, 5, 6, 1] := (rfl)

/-- The Octocode over `ZMod 8` of length `8`, generated by the rows of `octocodeGenMatrix`. -/
def octocodeCode : TauCeti.LinearCode (ZMod 8) (Fin 8) :=
  ringGeneratedBy octocodeGenMatrix

theorem octocodeCode_def : octocodeCode = ringGeneratedBy octocodeGenMatrix := (rfl)

/-- Each row of `octocodeGenMatrix` is nonzero. -/
theorem octocodeGenMatrix_row_ne_zero (r : Fin 4) : octocodeGenMatrix.row r ≠ 0 := by
  intro h
  have h0 : octocodeGenMatrix.row r 0 = 0 := congrFun h 0
  fin_cases r <;> revert h0 <;> decide

/-- The Octocode is a nontrivial submodule (`octocodeCode ≠ ⊥`). -/
theorem octocodeCode_ne_bot : octocodeCode ≠ ⊥ := by
  intro h
  have hmem : octocodeGenMatrix.row 0 ∈ octocodeCode := by
    rw [octocodeCode_def]
    exact row_mem_ringGeneratedBy octocodeGenMatrix 0
  rw [h, Submodule.mem_bot] at hmem
  exact octocodeGenMatrix_row_ne_zero 0 hmem

/-- The rows of `octocodeGenMatrix` are pairwise Euclidean orthogonal over `ZMod 8`. -/
theorem octocodeGenMatrix_mul_transpose : octocodeGenMatrix * octocodeGenMatrixᵀ = 0 := by
  decide

/-- The Octocode over `ZMod 8` is Euclidean self-orthogonal. -/
theorem octocodeCode_isSelfOrthogonal : octocodeCode.IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, octocodeCode_def, ringGeneratedBy_le_iff]
  intro r
  rw [mem_euclideanDual_ringGeneratedBy_iff]
  ext s
  have h := congrFun (congrFun octocodeGenMatrix_mul_transpose s) r
  simpa [Matrix.mulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h

/-- The row-combination map `a ↦ a ᵥ* octocodeGenMatrix` on `Fin 4 → ZMod 8` is injective. -/
theorem octocodeGenMatrix_vecMul_injective :
    Function.Injective (fun a : Fin 4 → ZMod 8 ↦ a ᵥ* octocodeGenMatrix) := by
  intro a b hab
  let d : Fin 4 → ZMod 8 := a - b
  have hsub : d ᵥ* octocodeGenMatrix = 0 := by
    ext j
    have hj := congrFun hab j
    simp only [d, vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hj
  have hd3 : d 3 = 0 := by
    have h7 := congrFun hsub 7
    simpa [vecMul_eq_sum, Fin.sum_univ_four, octocodeGenMatrix] using h7
  have hd2 : d 2 = 0 := by
    have h6 := congrFun hsub 6
    simpa [vecMul_eq_sum, Fin.sum_univ_four, octocodeGenMatrix, hd3] using h6
  have hd1 : d 1 = 0 := by
    have h5 := congrFun hsub 5
    simpa [vecMul_eq_sum, Fin.sum_univ_four, octocodeGenMatrix, hd3, hd2] using h5
  have hd0 : d 0 = 0 := by
    have h4 := congrFun hsub 4
    simpa [vecMul_eq_sum, Fin.sum_univ_four, octocodeGenMatrix, hd3, hd2, hd1] using h4
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hd0
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd2
  · exact sub_eq_zero.mp hd3

/-- The Octocode has cardinality `8 ^ 4`. -/
theorem natCard_octocodeCode : Nat.card octocodeCode = 8 ^ 4 := by
  let f : (Fin 4 → ZMod 8) → octocodeCode := fun a ↦
    ⟨a ᵥ* octocodeGenMatrix, by rw [octocodeCode_def, mem_ringGeneratedBy_iff]; exact ⟨a, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ octocodeGenMatrix_vecMul_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    rw [octocodeCode_def, mem_ringGeneratedBy_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  simpa [Nat.card_fun, Nat.card_zmod, Fintype.card_fin] using hcard.symm

/-- The Octocode over `ZMod 8` is Euclidean self-dual. -/
theorem octocodeCode_isSelfDual : octocodeCode.IsSelfDual := by
  rw [Submodule.isSelfDual_iff]
  have hprod := natCard_mul_natCard_euclideanDual_zmod octocodeCode
  rw [natCard_octocodeCode, Fintype.card_fin] at hprod
  have hdual : Nat.card octocodeCode.euclideanDual = 8 ^ 4 := by
    have h8 : 8 ^ 8 = 8 ^ 4 * 8 ^ 4 := by norm_num
    rw [h8] at hprod
    exact mul_left_cancel₀ (by positivity) hprod
  have hset : (octocodeCode : Set (Fin 8 → ZMod 8)) =
      (octocodeCode.euclideanDual : Set (Fin 8 → ZMod 8)) := by
    have hle : (octocodeCode.euclideanDual : Set (Fin 8 → ZMod 8)).ncard ≤
        (octocodeCode : Set (Fin 8 → ZMod 8)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card octocodeCode.euclideanDual ≤ Nat.card octocodeCode
      rw [natCard_octocodeCode, hdual]
    exact Set.eq_of_subset_of_ncard_le
      (SetLike.coe_subset_coe.mpr octocodeCode_isSelfOrthogonal.le_euclideanDual) hle
  exact SetLike.ext' hset

/-- The displayed `4 × 16` matrix over `ZMod 4` in the Octocode Gray-image example. -/
def displayedOctocodeImageMatrix : Matrix (Fin 4) (Fin 16) (ZMod 4) :=
  Matrix.of fun r ↦
    match r with
    | 0 => ![3, 3, 3, 0, 1, 0, 0, 0, 1, 3, 1, 2, 1, 0, 0, 0]
    | 1 => ![3, 0, 3, 3, 0, 1, 0, 0, 1, 0, 3, 1, 2, 1, 0, 0]
    | 2 => ![3, 0, 0, 3, 3, 0, 1, 0, 1, 0, 0, 3, 1, 2, 1, 0]
    | 3 => ![3, 0, 0, 0, 3, 3, 0, 1, 1, 0, 0, 0, 3, 1, 2, 1]

theorem displayedOctocodeImageMatrix_def :
    displayedOctocodeImageMatrix =
      Matrix.of fun r ↦
        match r with
        | 0 => ![3, 3, 3, 0, 1, 0, 0, 0, 1, 3, 1, 2, 1, 0, 0, 0]
        | 1 => ![3, 0, 3, 3, 0, 1, 0, 0, 1, 0, 3, 1, 2, 1, 0, 0]
        | 2 => ![3, 0, 0, 3, 3, 0, 1, 0, 1, 0, 0, 3, 1, 2, 1, 0]
        | 3 => ![3, 0, 0, 0, 3, 3, 0, 1, 1, 0, 0, 0, 3, 1, 2, 1] := (rfl)

/-- The displayed `4 × 16` matrix in the Octocode example equals the image of `octocodeGenMatrix`
under `permutedModularGrayThreeMatrix`. -/
theorem permutedModularGrayThreeMatrix_octocodeGenMatrix :
    permutedModularGrayThreeMatrix octocodeGenMatrix = displayedOctocodeImageMatrix := by
  ext r k
  rw [permutedModularGrayThreeMatrix_def, octocodeGenMatrix_def,
    displayedOctocodeImageMatrix_def]
  simp only [permutedModularGrayThree_def]
  fin_cases r <;> revert k <;> decide

/-- The image of `octocodeCode` under `permutedModularGrayThreeWord` has cardinality `8 ^ 4`. -/
theorem natCard_image_permutedModularGrayThreeWord_octocodeCode :
    Nat.card (permutedModularGrayThreeWord '' (octocodeCode : Set (Fin 8 → ZMod 8))) = 8 ^ 4 :=
  (natCard_image_permutedModularGrayThreeWord _).trans natCard_octocodeCode

/-- The zero word lies in the image of `octocodeCode` under `permutedModularGrayThreeWord`. -/
theorem zero_mem_image_permutedModularGrayThreeWord_octocodeCode :
    (0 : Fin 8 × Fin 2 → ZMod 4) ∈
      permutedModularGrayThreeWord '' (octocodeCode : Set (Fin 8 → ZMod 8)) :=
  ⟨0, octocodeCode.zero_mem, permutedModularGrayThreeWord_zero⟩

/-- Each row of `octocodeGenMatrix` maps into the `permutedModularGrayThreeWord` image of
`octocodeCode`. -/
theorem permutedModularGrayThreeWord_octocodeGenMatrix_row_mem (r : Fin 4) :
    permutedModularGrayThreeWord (octocodeGenMatrix.row r) ∈
      permutedModularGrayThreeWord '' (octocodeCode : Set (Fin 8 → ZMod 8)) := by
  refine Set.mem_image_of_mem _ ?_
  rw [octocodeCode_def]
  exact row_mem_ringGeneratedBy octocodeGenMatrix r

/-- Each row of `octocodeGenMatrix` has homogeneous weight `10` over `ZMod 8`. -/
theorem homogeneousWeight_octocodeGenMatrix_row (r : Fin 4) :
    homogeneousWeight 2 3 (octocodeGenMatrix.row r) = 10 := by
  rw [homogeneousWeight_def]
  simp only [homogeneousWeightCoord_two_pow (s := 3) (by omega)]
  fin_cases r <;> decide

/-- Each generator row image under `permutedModularGrayThreeWord` has Lee weight `10` over
`ZMod 4`. -/
theorem leeWeight_permutedModularGrayThreeWord_octocodeGenMatrix_row (r : Fin 4) :
    leeWeight (permutedModularGrayThreeWord (octocodeGenMatrix.row r)) = 10 :=
  (leeWeight_permutedModularGrayThreeWord _).trans (homogeneousWeight_octocodeGenMatrix_row r)

/-- Each row of `displayedOctocodeImageMatrix` has Lee weight `10` over `ZMod 4`. -/
theorem leeWeight_displayedOctocodeImageMatrix_row (r : Fin 4) :
    leeWeight (displayedOctocodeImageMatrix.row r) = 10 := by
  rw [← permutedModularGrayThreeMatrix_octocodeGenMatrix,
    leeWeight_permutedModularGrayThreeMatrix_row, homogeneousWeight_octocodeGenMatrix_row]

/-- The image of `octocodeCode` under `permutedModularGrayThreeWord` contains a nonzero word of
Lee weight `16` (arising from `4 • octocodeGenMatrix.row 0`). -/
theorem exists_leeWeight_sixteen_image_octocodeCode :
    ∃ y ∈ permutedModularGrayThreeWord '' (octocodeCode : Set (Fin 8 → ZMod 8)),
      y ≠ 0 ∧ leeWeight y = 16 := by
  let x : Fin 8 → ZMod 8 := (4 : ZMod 8) • octocodeGenMatrix.row 0
  have hxmem : x ∈ octocodeCode := by
    refine octocodeCode.smul_mem (4 : ZMod 8) ?_
    rw [octocodeCode_def]
    exact row_mem_ringGeneratedBy octocodeGenMatrix 0
  have hxne : x ≠ 0 := by
    intro h
    have h4 : x 4 = 0 := congrFun h 4
    have hval : (4 : ZMod 8) = 0 := by
      simpa [x, octocodeGenMatrix_def] using h4
    exact absurd hval (by decide)
  have hxwt : homogeneousWeight 2 3 x = 16 := by
    rw [homogeneousWeight_def]
    simp only [homogeneousWeightCoord_two_pow (s := 3) (by omega), x, octocodeGenMatrix_def]
    decide
  refine ⟨permutedModularGrayThreeWord x, Set.mem_image_of_mem _ hxmem, ?_, ?_⟩
  · simpa using hxne
  · rw [leeWeight_permutedModularGrayThreeWord, hxwt]

/-! ### Minimum homogeneous weight of `octocodeCode` and minimum Lee weight of its Gray image -/

/-- The minimum homogeneous weight of `octocodeCode` over `ZMod 8` is strictly positive. -/
theorem homogeneousMinWeight_octocodeCode_pos :
    0 < homogeneousMinWeight 2 3 (octocodeCode : Set (Fin 8 → ZMod 8)) := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [homogeneousMinWeight_pos_iff]
  refine ⟨octocodeGenMatrix.row 0, ?_, octocodeGenMatrix_row_ne_zero 0⟩
  rw [octocodeCode_def]
  exact row_mem_ringGeneratedBy octocodeGenMatrix 0

/-- The minimum homogeneous weight of `octocodeCode` over `ZMod 8` is at most `10`. -/
theorem homogeneousMinWeight_octocodeCode_le :
    homogeneousMinWeight 2 3 (octocodeCode : Set (Fin 8 → ZMod 8)) ≤ 10 := by
  calc
    homogeneousMinWeight 2 3 (octocodeCode : Set (Fin 8 → ZMod 8)) ≤
        homogeneousWeight 2 3 (octocodeGenMatrix.row 0) := by
      refine homogeneousMinWeight_le ?_ (octocodeGenMatrix_row_ne_zero 0)
      rw [octocodeCode_def]
      exact row_mem_ringGeneratedBy octocodeGenMatrix 0
    _ = 10 := homogeneousWeight_octocodeGenMatrix_row 0

private def octocodeModFourEntry (b0 b1 b2 b3 : ZMod 4) (j : Fin 8) : ZMod 4 :=
  b0 * ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (octocodeGenMatrix 0 j) +
  b1 * ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (octocodeGenMatrix 1 j) +
  b2 * ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (octocodeGenMatrix 2 j) +
  b3 * ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (octocodeGenMatrix 3 j)

private lemma two_mul_le_homogeneousWeightCoord_mod_four (u : ZMod 8) :
    2 * (if ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) u = 0 then 0 else 1) ≤
      homogeneousWeightCoord 2 3 u := by
  rw [homogeneousWeightCoord_two_pow (s := 3) (by omega)]
  fin_cases u <;> decide

private lemma val_castHom_four_mod_two (u : ZMod 8) :
    (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) u).val % 2 = u.val % 2 := by
  fin_cases u <;> decide

private lemma five_le_sum_octocodeModFourEntry (b0 b1 b2 b3 : ZMod 4)
    (hodd : b0.val % 2 = 1 ∨ b1.val % 2 = 1 ∨ b2.val % 2 = 1 ∨ b3.val % 2 = 1) :
    5 ≤ ∑ j : Fin 8, if octocodeModFourEntry b0 b1 b2 b3 j = 0 then 0 else 1 := by
  fin_cases b0 <;> revert b1 b2 b3 hodd <;> decide

private def halfZModEight (u : ZMod 8) : ZMod 4 :=
  ((u.val / 2 : ℕ) : ZMod 4)

private lemma two_mul_halfZModEight_of_even {u : ZMod 8} (hu : u.val % 2 = 0) :
    2 * ((halfZModEight u).val : ZMod 8) = u := by
  revert u hu
  decide

private lemma halfZModEight_val_eq_zero_iff_of_even {u : ZMod 8} (hu : u.val % 2 = 0) :
    (halfZModEight u).val = 0 ↔ u = 0 := by
  revert u hu
  decide

private def octocodeEvenComboEntry (z0 z1 z2 z3 : ZMod 4) (j : Fin 8) : ZMod 8 :=
  2 * (z0.val : ZMod 8) * octocodeGenMatrix 0 j +
  2 * (z1.val : ZMod 8) * octocodeGenMatrix 1 j +
  2 * (z2.val : ZMod 8) * octocodeGenMatrix 2 j +
  2 * (z3.val : ZMod 8) * octocodeGenMatrix 3 j

private lemma ten_le_sum_octocodeEvenComboEntry (z0 z1 z2 z3 : ZMod 4)
    (hne : z0.val ≠ 0 ∨ z1.val ≠ 0 ∨ z2.val ≠ 0 ∨ z3.val ≠ 0) :
    10 ≤ ∑ j : Fin 8,
      if octocodeEvenComboEntry z0 z1 z2 z3 j = 0 then 0
      else if octocodeEvenComboEntry z0 z1 z2 z3 j = 4 then 4 else 2 := by
  fin_cases z0 <;> revert z1 z2 z3 hne <;> decide

/-- Every nonzero codeword of `octocodeCode` has homogeneous weight at least `10` over `ZMod 8`. -/
theorem ten_le_homogeneousWeight_of_mem_octocodeCode {x : Fin 8 → ZMod 8}
    (hx : x ∈ octocodeCode) (hx0 : x ≠ 0) :
    10 ≤ homogeneousWeight 2 3 x := by
  rw [octocodeCode_def, mem_ringGeneratedBy_iff] at hx
  obtain ⟨a, rfl⟩ := hx
  have ha0 : a ≠ 0 := by
    intro h
    subst h
    exact hx0 (by simp)
  by_cases hodd : (a 0).val % 2 = 1 ∨ (a 1).val % 2 = 1 ∨
      (a 2).val % 2 = 1 ∨ (a 3).val % 2 = 1
  · let φ : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
    have hodd4 : (φ (a 0)).val % 2 = 1 ∨ (φ (a 1)).val % 2 = 1 ∨
        (φ (a 2)).val % 2 = 1 ∨ (φ (a 3)).val % 2 = 1 := by
      simpa only [φ, val_castHom_four_mod_two] using hodd
    have h5 := five_le_sum_octocodeModFourEntry (φ (a 0)) (φ (a 1)) (φ (a 2)) (φ (a 3)) hodd4
    have hcast : ∀ j : Fin 8,
        φ ((a ᵥ* octocodeGenMatrix) j) =
          octocodeModFourEntry (φ (a 0)) (φ (a 1)) (φ (a 2)) (φ (a 3)) j := fun j ↦ by
      simp [vecMul_eq_sum, Fin.sum_univ_four, octocodeModFourEntry, φ]
    calc
      10 = 2 * 5 := by norm_num
      _ ≤ 2 * ∑ j : Fin 8,
          if octocodeModFourEntry (φ (a 0)) (φ (a 1)) (φ (a 2)) (φ (a 3)) j = 0
          then 0 else 1 := Nat.mul_le_mul_left 2 h5
      _ = ∑ j : Fin 8,
          2 * (if φ ((a ᵥ* octocodeGenMatrix) j) = 0 then 0 else 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcast j]
      _ ≤ homogeneousWeight 2 3 (a ᵥ* octocodeGenMatrix) := by
        rw [homogeneousWeight_def]
        exact Finset.sum_le_sum fun j _ ↦
          two_mul_le_homogeneousWeightCoord_mod_four ((a ᵥ* octocodeGenMatrix) j)
  · have heven : (a 0).val % 2 = 0 ∧ (a 1).val % 2 = 0 ∧
        (a 2).val % 2 = 0 ∧ (a 3).val % 2 = 0 := by omega
    rcases heven with ⟨he0, he1, he2, he3⟩
    have hzne : (halfZModEight (a 0)).val ≠ 0 ∨ (halfZModEight (a 1)).val ≠ 0 ∨
        (halfZModEight (a 2)).val ≠ 0 ∨ (halfZModEight (a 3)).val ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨hz0, hz1, hz2, hz3⟩
      apply ha0
      ext i
      fin_cases i
      · exact (halfZModEight_val_eq_zero_iff_of_even he0).mp hz0
      · exact (halfZModEight_val_eq_zero_iff_of_even he1).mp hz1
      · exact (halfZModEight_val_eq_zero_iff_of_even he2).mp hz2
      · exact (halfZModEight_val_eq_zero_iff_of_even he3).mp hz3
    have h10 := ten_le_sum_octocodeEvenComboEntry
      (halfZModEight (a 0)) (halfZModEight (a 1))
      (halfZModEight (a 2)) (halfZModEight (a 3)) hzne
    refine h10.trans ?_
    rw [homogeneousWeight_def]
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    have heq : octocodeEvenComboEntry
        (halfZModEight (a 0)) (halfZModEight (a 1))
        (halfZModEight (a 2)) (halfZModEight (a 3)) j =
        (a ᵥ* octocodeGenMatrix) j := by
      dsimp only [octocodeEvenComboEntry]
      rw [two_mul_halfZModEight_of_even he0, two_mul_halfZModEight_of_even he1,
        two_mul_halfZModEight_of_even he2, two_mul_halfZModEight_of_even he3]
      simp [vecMul_eq_sum, Fin.sum_univ_four, add_assoc]
    rw [heq, homogeneousWeightCoord_two_pow (s := 3) (by omega)]
    rfl

/-- The minimum homogeneous weight of `octocodeCode` over `ZMod 8` equals `10`. -/
theorem homogeneousMinWeight_octocodeCode :
    homogeneousMinWeight 2 3 (octocodeCode : Set (Fin 8 → ZMod 8)) = 10 := by
  refine le_antisymm homogeneousMinWeight_octocodeCode_le ?_
  have hex : ∃ x ∈ (octocodeCode : Set (Fin 8 → ZMod 8)), x ≠ 0 := by
    refine ⟨octocodeGenMatrix.row 0, ?_, octocodeGenMatrix_row_ne_zero 0⟩
    rw [octocodeCode_def]
    exact row_mem_ringGeneratedBy octocodeGenMatrix 0
  rw [le_homogeneousMinWeight_iff hex]
  exact fun x hx hx0 ↦ ten_le_homogeneousWeight_of_mem_octocodeCode hx hx0

/-- The minimum Lee weight of the `permutedModularGrayThreeWord` image of `octocodeCode` over
`ZMod 4` equals `10`. -/
theorem leeMinWeight_image_permutedModularGrayThreeWord_octocodeCode :
    leeMinWeight (permutedModularGrayThreeWord '' (octocodeCode : Set (Fin 8 → ZMod 8))) = 10 := by
  rw [leeMinWeight_image_permutedModularGrayThreeWord, homogeneousMinWeight_octocodeCode]

/-- Applying the unpermuted modular Gray map `modularGrayMatrix 3` (`η^3_g`) to `octocodeGenMatrix`
does not equal `displayedOctocodeImageMatrix` (differing at entry `(0, 3)`, where
`η^3_g(6) = (2, 0)` gives `2` whereas `ξ^3_g(6) = (0, 2)` gives `0`). -/
theorem modularGrayMatrix_octocodeGenMatrix_ne_displayed :
    modularGrayMatrix 3 octocodeGenMatrix ≠ displayedOctocodeImageMatrix := by
  intro h
  have h03 := congrFun (congrFun h 0) ⟨3, by decide⟩
  rw [modularGrayMatrix_apply_left 3 octocodeGenMatrix 0 (by decide : (3 : ℕ) < 8),
    modularGrayCoord_def, octocodeGenMatrix_def, displayedOctocodeImageMatrix_def] at h03
  revert h03
  decide

/-- The minimum Lee weight of the unpermuted `modularGray 3` image of `octocodeCode` over `ZMod 4`
also equals `10`, with full pairwise Lee-distance isometry. -/
theorem leeMinWeight_image_modularGray_octocodeCode :
    leeMinWeight (modularGray 3 '' (octocodeCode : Set (Fin 8 → ZMod 8))) = 10 := by
  rw [← homogeneousMinWeight_two_two,
    homogeneousMinWeight_image_modularGray (s := 3) (by decide),
    homogeneousMinWeight_octocodeCode]

end Octocode

end Papers.arxiv_2210_16165
