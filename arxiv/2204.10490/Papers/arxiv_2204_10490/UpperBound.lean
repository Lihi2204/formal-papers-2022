module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10490.CircleGeometry
public import Papers.arxiv_2204_10490.Defs

import Papers.arxiv_2204_10490.Compactness
import Papers.arxiv_2204_10490.KkmBound
import Papers.arxiv_2204_10490.LowerBound
import Papers.arxiv_2204_10490.Regions

/-!
# Main Theorem, Upper Bound, Exact Values, and Concluding Conjecture

This module assembles the complete upper bound, main theorem, exact values at $k = 4$ and $k = 5$,
and conditional/base-case statements for the concluding conjecture from Daniel McGinnis,
"Piercing families of convex sets in the plane that avoid a certain subfamily with lines"
(`arXiv:2204.10490v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10490.upperBound_of_four_le`,
  `Papers.arxiv_2204_10490.isPiercedByLines_sub_two_of_isCkFree`: every $C(k)$-free family
  (`4 ≤ k`) of nonempty compact convex planar sets is pierced by `k - 2` lines.
- `Papers.arxiv_2204_10490.exists_quadrant_witnesses_of_not_isPiercedByLines_two`: the general
  $k = 4$ quadrant characterization for any planar convex-body family that is not $T^2$.
- `Papers.arxiv_2204_10490.piercingNumberSet_nonempty`,
  `Papers.arxiv_2204_10490.piercingNumber_realizes_bound`,
  `Papers.arxiv_2204_10490.piercingNumber_le_sub_two`,
  `Papers.arxiv_2204_10490.ceil_div_two_le_piercingNumber`: bounds and `sInf` realization for
  $L(k)$.
- `Papers.arxiv_2204_10490.main_theorem`: $\lceil k / 2 \rceil \le L(k) \le k - 2$ for every
  `4 ≤ k`.
- `Papers.arxiv_2204_10490.piercingNumber_five`,
  `Papers.arxiv_2204_10490.piercingNumber_four`: exact values $L(5) = 3$ and $L(4) = 2$.
- `Papers.arxiv_2204_10490.ceil_div_two_eq`,
  `Papers.arxiv_2204_10490.piercingNumber_four_eq_ceil_div_two`,
  `Papers.arxiv_2204_10490.piercingNumber_five_eq_ceil_div_two`,
  `Papers.arxiv_2204_10490.piercingNumber_eq_of_conjecture`: integer formula for
  $\lceil k / 2 \rceil$, base-case verification of the concluding conjecture at $k = 4, 5$, and
  its conditional consequence.
- `Papers.arxiv_2204_10490.exists_isCkFree_convexBody_witness`,
  `Papers.arxiv_2204_10490.exists_not_isPiercedByLines_two_witness`: explicit non-vacuity
  witnesses for `upperBound_of_four_le`, `isPiercedByLines_sub_two_of_isCkFree`, and
  `exists_quadrant_witnesses_of_not_isPiercedByLines_two`.

## Source correspondence

- `main.tex:107` (Abstract) and `main.tex:250-302` (Section 3): `upperBound_of_four_le`,
  `isPiercedByLines_sub_two_of_isCkFree`.
- `main.tex:147-152`: `main_theorem`, `piercingNumber_le_sub_two`,
  `ceil_div_two_le_piercingNumber`.
- `main.tex:154`: `exists_quadrant_witnesses_of_not_isPiercedByLines_two`, `piercingNumber_four`.
- `main.tex:157-159`: `piercingNumber_five`.
- `main.tex:308-310`: `piercingNumber_four_eq_ceil_div_two`,
  `piercingNumber_five_eq_ceil_div_two`, `piercingNumber_eq_of_conjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped RealInnerProductSpace

/-! ### 1. General $k - 2$ piercing upper bound -/

/-- Every $C(k)$-free family (`4 ≤ k`) of planar convex bodies can be pierced by `k - 2` lines
(`main.tex:107, 250-302`). -/
theorem upperBound_of_four_le {k : ℕ} (hk : 4 ≤ k)
    {ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hfree : IsCkFree k ((↑) '' ℱ)) :
    IsPiercedByLines (k - 2) ((↑) '' ℱ) := by
  refine isPiercedByLines_convexBody_of_ball (fun ℱ' _ hball' hfree' ↦ ?_) hfree
  refine isPiercedByLines_sub_two_of_isCkFree_ball hk ?_ ?_ ?_ ?_ hfree'
  · rintro _ ⟨K, _, rfl⟩
    exact K.isCompact
  · rintro _ ⟨K, _, rfl⟩
    exact K.convex
  · rintro _ ⟨K, _, rfl⟩
    exact K.nonempty
  · rintro _ ⟨K, hK, rfl⟩
    exact hball' K hK

/-- Every $C(k)$-free family (`4 ≤ k`) of nonempty compact convex planar sets can be pierced by
`k - 2` lines (`main.tex:107, 250-302`). -/
theorem isPiercedByLines_sub_two_of_isCkFree {k : ℕ} (hk : 4 ≤ k)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ F ∈ ℱ, IsCompact F) (hconv : ∀ F ∈ ℱ, Convex ℝ F)
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hfree : IsCkFree k ℱ) :
    IsPiercedByLines (k - 2) ℱ := by
  let ℱ' : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2)) | (K : Set (EuclideanSpace ℝ (Fin 2))) ∈ ℱ}
  have himg : ((↑) '' ℱ') = ℱ := by
    ext F
    simp only [Set.mem_image, Set.mem_ofPred_eq, ℱ']
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact hK
    · intro hF
      exact ⟨⟨F, hconv F hF, hcomp F hF, hne F hF⟩, hF, rfl⟩
  rw [← himg] at hfree ⊢
  exact upperBound_of_four_le hk hfree

/-! ### 2. Quadrant characterization at $k = 4$ -/

private lemma lineThrough_homothety {c : ℝ} (hc : c ≠ 0)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    lineThrough ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc)) a)
      ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc)) b) =
      (lineThrough a b).map
        (AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2))
          (Units.mk0 c hc)).toAffineMap := by
  let e := AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2)) (Units.mk0 c hc)
  ext p
  rw [AffineSubspace.mem_map]
  simp only [mem_lineThrough_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(1 - t) • a + t • b, ⟨t, rfl⟩, ?_⟩
    change e ((1 - t) • a + t • b) = (1 - t) • e a + t • e b
    simp [e, AffineMap.homothety_apply, smul_add, smul_smul, mul_comm c]
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    change e ((1 - t) • a + t • b) = (1 - t) • e a + t • e b
    simp [e, AffineMap.homothety_apply, smul_add, smul_smul, mul_comm c]

private lemma mem_openLeftHalf_homothety {c : ℝ} (hc : 0 < c)
    {a b p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openLeftHalf a b) :
    (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) p ∈
      openLeftHalf
        ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) a)
        ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) b) := by
  rw [mem_openLeftHalf_iff] at hp ⊢
  have hsub1 : (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) b -
      (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) a = c • (b - a) := by
    simp [AffineMap.homothety_apply, smul_sub]
  have hsub2 : (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) p -
      (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) a = c • (p - a) := by
    simp [AffineMap.homothety_apply, smul_sub]
  rw [hsub1, hsub2, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right]
  exact mul_pos hc (mul_pos hc hp)

private lemma mem_openRightHalf_homothety {c : ℝ} (hc : 0 < c)
    {a b p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openRightHalf a b) :
    (AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) p ∈
      openRightHalf
        ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) a)
        ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 c hc.ne')) b) := by
  rw [← openLeftHalf_swap] at hp ⊢
  exact mem_openLeftHalf_homothety hc hp

/-- If a family `ℱ` of planar convex bodies cannot be pierced by `2` lines, then there exist two
non-parallel intersecting lines through `a₀, b₀` and `a₁, b₁` such that each of their four open
quadrants contains a member of `ℱ`, and these four sets form a $C(4)$ (`main.tex:154`). -/
theorem exists_quadrant_witnesses_of_not_isPiercedByLines_two
    {ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hnot : ¬ IsPiercedByLines 2 ((↑) '' ℱ)) :
    ∃ (a₀ b₀ a₁ b₁ : EuclideanSpace ℝ (Fin 2))
      (F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))),
      a₀ ≠ b₀ ∧ a₁ ≠ b₁ ∧
      (lineThrough a₀ b₀).direction ≠ (lineThrough a₁ b₁).direction ∧
      ((lineThrough a₀ b₀ : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (lineThrough a₁ b₁ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (∀ i, F i ∈ ((↑) '' ℱ)) ∧
      F 0 ⊆ openRightHalf a₀ b₀ ∩ openLeftHalf a₁ b₁ ∧
      F 1 ⊆ openRightHalf a₀ b₀ ∩ openRightHalf a₁ b₁ ∧
      F 2 ⊆ openLeftHalf a₀ b₀ ∩ openRightHalf a₁ b₁ ∧
      F 3 ⊆ openLeftHalf a₀ b₀ ∩ openLeftHalf a₁ b₁ ∧
      IsCk 4 F := by
  classical
  have hnot_fin : ∃ S : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ ∧
        ¬ IsPiercedByLines 2 ((↑) '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))) := by
    by_contra hfin
    push Not at hfin
    exact hnot (isPiercedByLines_convexBody_of_forall_finite_subset hfin)
  obtain ⟨S, hSℱ, hSnot⟩ := hnot_fin
  obtain ⟨r, hr0, hsub⟩ := exists_scale_subset_ball_one S.finite_toSet
  let hr' : r⁻¹ ≠ 0 := inv_ne_zero hr0.ne'
  let e := AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2)) (Units.mk0 r⁻¹ hr')
  let ℱ' : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
    scaleConvexBody r⁻¹ hr' '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))
  have hImg : ((↑) '' ℱ') =
      (fun F ↦ e '' F) '' ((↑) '' (S : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))))) := by
    ext F
    simp only [ℱ', Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨(K : Set _), ⟨K, hK, rfl⟩, (coe_scaleConvexBody r⁻¹ hr' K).symm⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨scaleConvexBody r⁻¹ hr' K, ⟨K, hK, rfl⟩, coe_scaleConvexBody r⁻¹ hr' K⟩
  have hℱ'not : ¬ IsPiercedByLines 2 ((↑) '' ℱ') := by
    rw [hImg, isPiercedByLines_image_affineEquiv_iff]
    exact hSnot
  have hℱ'hyp : ∀ F ∈ ((↑) '' ℱ' : Set (Set (EuclideanSpace ℝ (Fin 2)))),
      IsCompact F ∧ Convex ℝ F ∧ F.Nonempty ∧ F ⊆ Metric.ball 0 1 := by
    rintro _ ⟨K', ⟨K, hK, rfl⟩, rfl⟩
    exact ⟨(scaleConvexBody r⁻¹ hr' K).isCompact, (scaleConvexBody r⁻¹ hr' K).convex,
      (scaleConvexBody r⁻¹ hr' K).nonempty, hsub K hK⟩
  obtain ⟨x, F', hx, hF'mem, hF'sub, hne02, hne13, hdir_ne, ⟨O, ⟨hO0, hO1⟩, _⟩, hCk'⟩ :=
    exists_quadrant_witnesses_of_not_isPiercedByLines_two_ball hℱ'hyp hℱ'not
  have hpos0 : halfPos 4 x 0 =
      Metric.ball 0 1 ∩ openRightHalf (pt 4 x 0) (pt 4 x 2) :=
    halfPos_eq_ball_inter_openRightHalf hx (j := 0) (by decide) hne02
  have hneg0 : halfNeg 4 x 0 =
      Metric.ball 0 1 ∩ openLeftHalf (pt 4 x 0) (pt 4 x 2) :=
    halfNeg_eq_ball_inter_openLeftHalf hx (j := 0) (by decide) hne02
  have hpos1 : halfPos 4 x 1 =
      Metric.ball 0 1 ∩ openRightHalf (pt 4 x 1) (pt 4 x 3) :=
    halfPos_eq_ball_inter_openRightHalf hx (j := 1) (by decide) hne13
  have hneg1 : halfNeg 4 x 1 =
      Metric.ball 0 1 ∩ openLeftHalf (pt 4 x 1) (pt 4 x 3) :=
    halfNeg_eq_ball_inter_openLeftHalf hx (j := 1) (by decide) hne13
  have hF0' : F' 0 ⊆ openRightHalf (pt 4 x 0) (pt 4 x 2) ∩
      openLeftHalf (pt 4 x 1) (pt 4 x 3) := by
    intro p hp
    have hreg := hF'sub 0 hp
    rw [region_of_lt x (by decide)] at hreg
    have h0 : p ∈ halfPos 4 x 0 := by simpa using hreg.1
    have h1 : p ∈ halfNeg 4 x 1 := by simpa using hreg.2
    rw [hpos0] at h0
    rw [hneg1] at h1
    exact ⟨h0.2, h1.2⟩
  have hF1' : F' 1 ⊆ openRightHalf (pt 4 x 0) (pt 4 x 2) ∩
      openRightHalf (pt 4 x 1) (pt 4 x 3) := by
    intro p hp
    have hreg := hF'sub 1 hp
    rw [region_of_ge x (by decide)] at hreg
    have h0 : p ∈ halfPos 4 x 0 := by simpa using hreg.2 0
    have h1 : p ∈ halfPos 4 x 1 := by simpa using hreg.2 1
    rw [hpos0] at h0
    rw [hpos1] at h1
    exact ⟨h0.2, h1.2⟩
  have hF2' : F' 2 ⊆ openLeftHalf (pt 4 x 0) (pt 4 x 2) ∩
      openRightHalf (pt 4 x 1) (pt 4 x 3) := by
    intro p hp
    have hreg := hF'sub 2 hp
    rw [region_of_ge x (by decide)] at hreg
    have h0 : p ∈ halfNeg 4 x 0 := by simpa using hreg.2 0
    have h1 : p ∈ halfPos 4 x 1 := by simpa using hreg.2 1
    rw [hneg0] at h0
    rw [hpos1] at h1
    exact ⟨h0.2, h1.2⟩
  have hF3' : F' 3 ⊆ openLeftHalf (pt 4 x 0) (pt 4 x 2) ∩
      openLeftHalf (pt 4 x 1) (pt 4 x 3) := by
    intro p hp
    have hreg := hF'sub 3 hp
    rw [region_of_ge x (by decide)] at hreg
    have h0 : p ∈ halfNeg 4 x 0 := by simpa using hreg.2 0
    have h1 : p ∈ halfNeg 4 x 1 := by simpa using hreg.2 1
    rw [hneg0] at h0
    rw [hneg1] at h1
    exact ⟨h0.2, h1.2⟩
  let eInv := AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin 2))
    (Units.mk0 r hr0.ne')
  have heInv_eq : e.symm = eInv := by
    have hunit : (Units.mk0 r⁻¹ hr')⁻¹ = Units.mk0 r hr0.ne' := by
      ext
      simp
    change e⁻¹ = eInv
    dsimp [e, eInv]
    rw [← map_inv, hunit]
  refine ⟨eInv (pt 4 x 0), eInv (pt 4 x 2), eInv (pt 4 x 1), eInv (pt 4 x 3),
    fun i ↦ eInv '' F' i, eInv.injective.ne hne02, eInv.injective.ne hne13, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [lineThrough_homothety hr0.ne', lineThrough_homothety hr0.ne',
      AffineSubspace.map_direction, AffineSubspace.map_direction]
    intro hEq
    apply hdir_ne
    exact Submodule.map_injective_of_injective eInv.linear.injective hEq
  · refine ⟨eInv O, ?_, ?_⟩
    · rw [lineThrough_homothety hr0.ne']
      exact AffineSubspace.mem_map_of_mem eInv.toAffineMap hO0
    · rw [lineThrough_homothety hr0.ne']
      exact AffineSubspace.mem_map_of_mem eInv.toAffineMap hO1
  · intro i
    obtain ⟨K', hK', hF'eq⟩ := hF'mem i
    dsimp only
    rw [← hF'eq]
    have hmem' : (K' : Set (EuclideanSpace ℝ (Fin 2))) ∈ ((↑) '' ℱ') := ⟨K', hK', rfl⟩
    rw [hImg] at hmem'
    rcases hmem' with ⟨_, ⟨K, hKS, rfl⟩, hKe⟩
    have hback : eInv '' (e '' (K : Set (EuclideanSpace ℝ (Fin 2)))) =
        (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← heInv_eq]
      ext p
      simp
    rw [← hKe, hback]
    exact ⟨K, hSℱ hKS, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp0, hp1⟩ := hF0' hp
    exact ⟨mem_openRightHalf_homothety hr0 hp0, mem_openLeftHalf_homothety hr0 hp1⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp0, hp1⟩ := hF1' hp
    exact ⟨mem_openRightHalf_homothety hr0 hp0, mem_openRightHalf_homothety hr0 hp1⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp0, hp1⟩ := hF2' hp
    exact ⟨mem_openLeftHalf_homothety hr0 hp0, mem_openRightHalf_homothety hr0 hp1⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp0, hp1⟩ := hF3' hp
    exact ⟨mem_openLeftHalf_homothety hr0 hp0, mem_openLeftHalf_homothety hr0 hp1⟩
  · exact hCk'.image_affineEquiv eInv

/-! ### 3. Main theorem, exact values of $L(k)$, and concluding conjecture -/

/-- For `4 ≤ k`, the defining set of `piercingNumber k` is nonempty (containing `k - 2`). -/
lemma piercingNumberSet_nonempty {k : ℕ} (hk : 4 ≤ k) :
    {n : ℕ | ∀ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      IsCkFree k ((↑) '' ℱ) → IsPiercedByLines n ((↑) '' ℱ)}.Nonempty :=
  ⟨k - 2, fun _ hfree ↦ upperBound_of_four_le hk hfree⟩

/-- For `4 ≤ k`, `piercingNumber k` itself is achieved as a piercing bound on every $C(k)$-free
family of planar convex bodies (non-vacuity of `sInf` in `piercingNumber`). -/
theorem piercingNumber_realizes_bound {k : ℕ} (hk : 4 ≤ k)
    {ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hfree : IsCkFree k ((↑) '' ℱ)) :
    IsPiercedByLines (piercingNumber k) ((↑) '' ℱ) := by
  rw [piercingNumber_def]
  exact Nat.sInf_mem (piercingNumberSet_nonempty hk) ℱ hfree

/-- Upper bound `L(k) ≤ k - 2` for `4 ≤ k` (`main.tex:147-152`). -/
theorem piercingNumber_le_sub_two {k : ℕ} (hk : 4 ≤ k) :
    piercingNumber k ≤ k - 2 := by
  rw [piercingNumber_def]
  exact Nat.sInf_le fun _ hfree ↦ upperBound_of_four_le hk hfree

/-- Lower bound `⌈k / 2⌉ ≤ L(k)` for `4 ≤ k` (`main.tex:147-152`). -/
theorem ceil_div_two_le_piercingNumber {k : ℕ} (hk : 4 ≤ k) :
    Nat.ceil ((k : ℝ) / 2) ≤ piercingNumber k :=
  lowerBound_of_forall_isPiercedByLines hk (fun _ hfree ↦ piercingNumber_realizes_bound hk hfree)

/-- Main theorem (`main.tex:147-152`): for every `k ≥ 4`,
$$\left\lceil \frac{k}{2} \right\rceil \le L(k) \le k - 2.$$ -/
theorem main_theorem {k : ℕ} (hk : 4 ≤ k) :
    Nat.ceil ((k : ℝ) / 2) ≤ piercingNumber k ∧ piercingNumber k ≤ k - 2 :=
  ⟨ceil_div_two_le_piercingNumber hk, piercingNumber_le_sub_two hk⟩

/-- Exact formula `Nat.ceil ((k : ℝ) / 2) = (k + 1) / 2` in `ℕ`. -/
lemma ceil_div_two_eq (k : ℕ) : Nat.ceil ((k : ℝ) / 2) = (k + 1) / 2 := by
  have h1 : (Nat.ceil ((k : ℝ) / 2) : ℝ) < (k : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (k : ℝ) / 2 ≤ Nat.ceil ((k : ℝ) / 2) := Nat.le_ceil _
  have h1' : 2 * Nat.ceil ((k : ℝ) / 2) < k + 2 := by
    exact_mod_cast (by linarith : (2 * Nat.ceil ((k : ℝ) / 2) : ℝ) < k + 2)
  have h2' : k ≤ 2 * Nat.ceil ((k : ℝ) / 2) := by
    exact_mod_cast (by linarith : (k : ℝ) ≤ 2 * Nat.ceil ((k : ℝ) / 2))
  omega

/-- Corollary (`main.tex:157-159`): $L(5) = 3$. -/
theorem piercingNumber_five : piercingNumber 5 = 3 := by
  have hmain := main_theorem (by decide : 4 ≤ 5)
  rw [ceil_div_two_eq] at hmain
  omega

/-- Exact value at $k = 4$: $L(4) = 2$ (`main.tex:154`). -/
theorem piercingNumber_four : piercingNumber 4 = 2 := by
  have hmain := main_theorem (by decide : 4 ≤ 4)
  rw [ceil_div_two_eq] at hmain
  omega

/-- Base case `k = 4` of `piercingNumberConjecture`. -/
theorem piercingNumber_four_eq_ceil_div_two :
    piercingNumber 4 = Nat.ceil ((4 : ℝ) / 2) := by
  have hceil : Nat.ceil ((4 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ceil_div_two_eq]
  rw [piercingNumber_four, hceil]

/-- Base case `k = 5` of `piercingNumberConjecture`. -/
theorem piercingNumber_five_eq_ceil_div_two :
    piercingNumber 5 = Nat.ceil ((5 : ℝ) / 2) := by
  have hceil : Nat.ceil ((5 : ℝ) / 2) = 3 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ceil_div_two_eq]
  rw [piercingNumber_five, hceil]

/-- Conditional consequence of `piercingNumberConjecture` (`main.tex:308-310`): for every `4 ≤ k`,
$L(k) = \lceil k / 2 \rceil$. -/
theorem piercingNumber_eq_of_conjecture (hconj : piercingNumberConjecture)
    {k : ℕ} (hk : 4 ≤ k) :
    piercingNumber k = Nat.ceil ((k : ℝ) / 2) := by
  rw [piercingNumberConjecture_def] at hconj
  exact hconj k hk

/-! ### 4. Non-vacuity witnesses -/

/-- Non-vacuity witness for `upperBound_of_four_le` and `isPiercedByLines_sub_two_of_isCkFree`:
for every `4 ≤ k`, `evenPointFamily k` is a nonempty finite family of `k - 1` distinct
planar convex bodies that is $C(k)$-free and pierced by `k - 2` lines. -/
theorem exists_isCkFree_convexBody_witness {k : ℕ} (hk : 4 ≤ k) :
    ∃ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ℱ.Nonempty ∧ IsCkFree k ((↑) '' ℱ) ∧ IsPiercedByLines (k - 2) ((↑) '' ℱ) := by
  refine ⟨evenPointFamily k, ?_,
    evenPointFamily_isCkFree k hk,
    upperBound_of_four_le hk (evenPointFamily_isCkFree k hk)⟩
  rw [evenPointFamily_def]
  exact ⟨evenPointBody k ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩

/-- Non-vacuity witness for `exists_quadrant_witnesses_of_not_isPiercedByLines_two`:
`lowerBoundFamily 5` is a nonempty finite family of `12` non-degenerate line segments in the
plane that cannot be pierced by `2` lines. -/
theorem exists_not_isPiercedByLines_two_witness :
    ∃ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ℱ.Nonempty ∧ ¬ IsPiercedByLines 2 ((↑) '' ℱ) := by
  refine ⟨lowerBoundFamily 5, ?_, ?_⟩
  · rw [lowerBoundFamily_eq_range_segBody (by omega : 5 ≤ 5)]
    exact ⟨segBody 5 ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
  · have hnot := lowerBoundFamily_not_isPiercedByLines 5 le_rfl
    rw [ceil_div_two_eq, lowerBoundFamilySets_def] at hnot
    exact hnot

end Papers.arxiv_2204_10490
