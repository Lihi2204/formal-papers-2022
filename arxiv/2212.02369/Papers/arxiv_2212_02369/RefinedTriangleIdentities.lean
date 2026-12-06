module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02369.TriangleInverses

/-!
# Positive Part-Gap Refinements and Recursive Cylinder Sets

Subset image transfer and equivalence combinators for `triangle0Image` and `triangle1Image`,
explicit filter forms of $p_{\triangle_i}(n) = p_{M_i}(n)$, positive part-gap refinements of the
slow triangle bijections, recursive binary-word cylinder sets `wordCylinder`, length-two cylinders
`triangle00`, `triangle01`, `triangle10`, `triangle11`, and their intrinsic part-inequality
characterizations.

## Main declarations

- **Subset image combinators**: `triangle0Image_subset_imageM0`,
  `triangle1Image_subset_imageM1`, `triangle0Image_eq_attach_image`,
  `triangle1Image_eq_attach_image`, `triangle0Image_eq_of_iff`,
  `triangle1Image_eq_of_iff`, `equivOfSubsetTriangle0`,
  `equivOfSubsetTriangle1`, `equivTriangle0Image`,
  `equivTriangle1Image`.
- **Section 4.1 filter forms and positive part-gap refinements**:
  `card_filter_largestPart_lt_eq_card_filter_smallestMult_lt`,
  `card_filter_add_lt_largestPart_eq_card_filter_largestMult_lt`,
  `triangle0Gap`, `triangle1Gap`,
  `imageM0Gap`, `imageM1Gap`,
  `triangle0Image_triangle0Gap`, `triangle1Image_triangle1Gap`,
  `triangle0GapEquiv`, `triangle1GapEquiv`,
  `card_triangle0Gap_eq_card_imageM0Gap`,
  `card_triangle1Gap_eq_card_imageM1Gap`.
- **Recursive word cylinders and length-two cylinders**:
  `wordCylinder`, `wordCylinder_nil`,
  `wordCylinder_singleton_zero`, `wordCylinder_singleton_one`,
  `mem_wordCylinder_zero_cons`, `mem_wordCylinder_one_cons`,
  `triangle00`, `triangle01`, `triangle10`,
  `triangle11`, `mem_triangle00_iff`,
  `mem_triangle01_iff`, `mem_triangle10_iff_ge_two`,
  `mem_triangle10_iff`, `mem_triangle11_iff_ge_two`,
  `mem_triangle11_iff`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex` (, Sections 4.1–4.2, lines 373–508):
- Unlabelled opening theorem of Section 4.1 (`lines 375–377`):
  `card_filter_largestPart_lt_eq_card_filter_smallestMult_lt`,
  `card_filter_add_lt_largestPart_eq_card_filter_largestMult_lt` (together with
  `card_triangle0_eq_card_imageM0` and `card_triangle1_eq_card_imageM1` in
  `TriangleInverses.lean`).
-  (`lines 385–407`): `triangle0Gap`, `triangle1Gap`, `imageM0Gap`,
  `imageM1Gap`, `triangle0Image_triangle0Gap`, `triangle1Image_triangle1Gap`, `triangle0GapEquiv`,
  `triangle1GapEquiv`, `card_triangle0Gap_eq_card_imageM0Gap`,
  `card_triangle1Gap_eq_card_imageM1Gap`.
- Subset counting (`lines 413–415`), recursive word cylinders (`lines 420–429`), and intrinsic
  length-two cylinder characterizations (`lines 433–508`, summary table `lines 974–980`):
  `equivTriangle0Image`, `equivTriangle1Image`, `wordCylinder`, `triangle00`, `triangle01`,
  `triangle10`, `triangle11`, `mem_triangle00_iff`, `mem_triangle01_iff`, `mem_triangle10_iff`,
  `mem_triangle11_iff`.

## Formalization Notes

Minor typographical slips in `main.tex`: line 403 writes $\in \triangle_0$ for $\in \triangle_1$
in the proof display of $\triangle_1(d)$, and line 413 writes $S_0 \subset \triangle_1$ for
$S_1 \subset \triangle_1$.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Subset Image Combinators on `triangle0Image` and `triangle1Image` -/

/-- For `p ∈ triangle0 n` with `3 ≤ dim`, the second largest part of `T₀(p)` is `λ₃`. -/
theorem secondLargestPart_triangleMap_of_mem_triangle0_three_le {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) (hp3 : 3 ≤ p.numDistinctParts) :
    secondLargestPart (triangleMap p (by omega))
        (by rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 (by omega)]; omega) =
      partAt p ⟨2, hp3⟩ := by
  obtain ⟨hA, hmp, hparts⟩ := tri0_rep hp0 (by omega)
  rw [secondLargestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
  simp [show 1 + 1 < p.numDistinctParts by omega]

/-- Every $T_0$-image finset `triangle0Image S` is contained in `imageM0 n`. -/
theorem triangle0Image_subset_imageM0 {n : ℕ} (S : Finset n.Partition) :
    triangle0Image S ⊆ imageM0 n := fun _ hq ↦ (mem_triangle0Image_iff_inv.mp hq).1

/-- Every $T_1$-image finset `triangle1Image S` is contained in `imageM1 n`. -/
theorem triangle1Image_subset_imageM1 {n : ℕ} (S : Finset n.Partition) :
    triangle1Image S ⊆ imageM1 n := fun _ hq ↦ (mem_triangle1Image_iff_inv.mp hq).1

/-- On any subset `S ⊆ triangle0 n`, `triangle0Image S` coincides with the direct `attach.image`
of `triangleMap` over `S`. -/
theorem triangle0Image_eq_attach_image {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle0 n) :
    triangle0Image S = S.attach.image fun p ↦
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (hS p.2)) := by
  ext q
  simp only [mem_triangle0Image, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hpS, _, h⟩ ↦ ⟨p, hpS, h⟩, fun ⟨p, hpS, h⟩ ↦ ⟨p, hpS, hS hpS, h⟩⟩

/-- On any subset `S ⊆ triangle1 n`, `triangle1Image S` coincides with the direct `attach.image`
of `triangleMap` over `S`. -/
theorem triangle1Image_eq_attach_image {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle1 n) :
    triangle1Image S = S.attach.image fun p ↦
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (hS p.2)) := by
  ext q
  simp only [mem_triangle1Image, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hpS, _, h⟩ ↦ ⟨p, hpS, h⟩, fun ⟨p, hpS, h⟩ ↦ ⟨p, hpS, hS hpS, h⟩⟩

/-- Criterion identifying `triangle0Image S` with `R` for `S ⊆ triangle0 n` and `R ⊆ imageM0 n`. -/
theorem triangle0Image_eq_of_iff {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle0 n) (hR : R ⊆ imageM0 n)
    (hiff : ∀ (p : n.Partition) (hp0 : p ∈ triangle0 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ R) :
    triangle0Image S = R := by
  ext q
  rw [mem_triangle0Image]
  constructor
  · rintro ⟨p, hpS, _, rfl⟩
    exact (hiff p (hS hpS)).mp hpS
  · intro hqR
    have hq := hR hqR
    have hp0 := triangleInv0_mem_triangle0 hq
    have hT := triangleMap_triangleInv0 hq
    exact ⟨triangleInv0 q hq, (hiff _ hp0).mpr (hT.symm ▸ hqR), hp0, hT⟩

/-- Criterion identifying `triangle1Image S` with `R` for `S ⊆ triangle1 n` and `R ⊆ imageM1 n`. -/
theorem triangle1Image_eq_of_iff {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle1 n) (hR : R ⊆ imageM1 n)
    (hiff : ∀ (p : n.Partition) (hp1 : p ∈ triangle1 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ R) :
    triangle1Image S = R := by
  ext q
  rw [mem_triangle1Image]
  constructor
  · rintro ⟨p, hpS, _, rfl⟩
    exact (hiff p (hS hpS)).mp hpS
  · intro hqR
    have hq := hR hqR
    have hp1 := triangleInv1_mem_triangle1 hq
    have hT := triangleMap_triangleInv1 hq
    exact ⟨triangleInv1 q hq, (hiff _ hp1).mpr (hT.symm ▸ hqR), hp1, hT⟩

/-- Equivalence `↥S ≃ ↥R` induced by `triangleMap` and `triangleInv0` for `S ⊆ triangle0 n` and
`R ⊆ imageM0 n`. -/
@[expose] def equivOfSubsetTriangle0 {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle0 n) (hR : R ⊆ imageM0 n)
    (hiff : ∀ (p : n.Partition) (hp0 : p ∈ triangle0 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ R) :
    ↥S ≃ ↥R where
  toFun p := ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (hS p.2)),
    (hiff p.1 (hS p.2)).mp p.2⟩
  invFun q := ⟨triangleInv0 q.1 (hR q.2),
    (hiff _ (triangleInv0_mem_triangle0 (hR q.2))).mpr
      (by rw [triangleMap_triangleInv0]; exact q.2)⟩
  left_inv p := Subtype.ext (triangleInv0_triangleMap (hS p.2) _)
  right_inv q := Subtype.ext (triangleMap_triangleInv0 (hR q.2))

@[simp]
theorem coe_equivOfSubsetTriangle0_apply {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle0 n) (hR : R ⊆ imageM0 n)
    (hiff : ∀ (p : n.Partition) (hp0 : p ∈ triangle0 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ R) (p : ↥S) :
    (equivOfSubsetTriangle0 hS hR hiff p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (hS p.2)) :=
  rfl

@[simp]
theorem coe_equivOfSubsetTriangle0_symm_apply {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle0 n) (hR : R ⊆ imageM0 n)
    (hiff : ∀ (p : n.Partition) (hp0 : p ∈ triangle0 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ R) (q : ↥R) :
    ((equivOfSubsetTriangle0 hS hR hiff).symm q : n.Partition) = triangleInv0 q.1 (hR q.2) :=
  rfl

/-- Equivalence `↥S ≃ ↥R` induced by `triangleMap` and `triangleInv1` for `S ⊆ triangle1 n` and
`R ⊆ imageM1 n`. -/
@[expose] def equivOfSubsetTriangle1 {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle1 n) (hR : R ⊆ imageM1 n)
    (hiff : ∀ (p : n.Partition) (hp1 : p ∈ triangle1 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ R) :
    ↥S ≃ ↥R where
  toFun p := ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (hS p.2)),
    (hiff p.1 (hS p.2)).mp p.2⟩
  invFun q := ⟨triangleInv1 q.1 (hR q.2),
    (hiff _ (triangleInv1_mem_triangle1 (hR q.2))).mpr
      (by rw [triangleMap_triangleInv1]; exact q.2)⟩
  left_inv p := Subtype.ext (triangleInv1_triangleMap (hS p.2) _)
  right_inv q := Subtype.ext (triangleMap_triangleInv1 (hR q.2))

@[simp]
theorem coe_equivOfSubsetTriangle1_apply {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle1 n) (hR : R ⊆ imageM1 n)
    (hiff : ∀ (p : n.Partition) (hp1 : p ∈ triangle1 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ R) (p : ↥S) :
    (equivOfSubsetTriangle1 hS hR hiff p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (hS p.2)) :=
  rfl

@[simp]
theorem coe_equivOfSubsetTriangle1_symm_apply {n : ℕ} {S R : Finset n.Partition}
    (hS : S ⊆ triangle1 n) (hR : R ⊆ imageM1 n)
    (hiff : ∀ (p : n.Partition) (hp1 : p ∈ triangle1 n),
      p ∈ S ↔ triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ R) (q : ↥R) :
    ((equivOfSubsetTriangle1 hS hR hiff).symm q : n.Partition) = triangleInv1 q.1 (hR q.2) :=
  rfl

/-- Bijection `↥S ≃ ↥(triangle0Image S)` induced by `triangleMap` for `S ⊆ triangle0 n`. -/
@[expose] def equivTriangle0Image {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle0 n) :
    ↥S ≃ ↥(triangle0Image S) :=
  equivOfSubsetTriangle0 hS (triangle0Image_subset_imageM0 S) fun p hp0 ↦ by
    rw [mem_triangle0Image]
    exact ⟨fun hpS ↦ ⟨p, hpS, hp0, rfl⟩, fun ⟨p', hp'S, hp0', heq⟩ ↦ by
      rwa [← triangleMap_inj_of_mem_triangle0 hp0' hp0 _ _ heq]⟩

@[simp]
theorem coe_equivTriangle0Image_apply {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle0 n)
    (p : ↥S) :
    (equivTriangle0Image hS p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (hS p.2)) :=
  rfl

@[simp]
theorem coe_equivTriangle0Image_symm_apply {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle0 n)
    (q : ↥(triangle0Image S)) :
    ((equivTriangle0Image hS).symm q : n.Partition) =
      triangleInv0 q.1 (triangle0Image_subset_imageM0 S q.2) :=
  rfl

/-- Bijection `↥S ≃ ↥(triangle1Image S)` induced by `triangleMap` for `S ⊆ triangle1 n`. -/
@[expose] def equivTriangle1Image {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle1 n) :
    ↥S ≃ ↥(triangle1Image S) :=
  equivOfSubsetTriangle1 hS (triangle1Image_subset_imageM1 S) fun p hp1 ↦ by
    rw [mem_triangle1Image]
    exact ⟨fun hpS ↦ ⟨p, hpS, hp1, rfl⟩, fun ⟨p', hp'S, hp1', heq⟩ ↦ by
      rwa [← triangleMap_inj_of_mem_triangle1 hp1' hp1 _ _ heq]⟩

@[simp]
theorem coe_equivTriangle1Image_apply {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle1 n)
    (p : ↥S) :
    (equivTriangle1Image hS p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (hS p.2)) :=
  rfl

@[simp]
theorem coe_equivTriangle1Image_symm_apply {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle1 n)
    (q : ↥(triangle1Image S)) :
    ((equivTriangle1Image hS).symm q : n.Partition) =
      triangleInv1 q.1 (triangle1Image_subset_imageM1 S q.2) :=
  rfl

/-! ### Section 4.1: Explicit Filter Forms and Positive Part-Gap Refinements -/

/-- Every integer `n` has as many partitions with `2 ≤ dim` and `λ₁ < λ₂ + λ_m` as partitions
with `k_m < k₁`. -/
theorem card_filter_largestPart_lt_eq_card_filter_smallestMult_lt (n : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦
      if hp : 2 ≤ p.numDistinctParts then p.largestPart < secondLargestPart p hp + p.smallestPart
      else False).card =
    (Finset.univ.filter fun p : n.Partition ↦ smallestMult p < largestMult p).card := by
  have hL : (Finset.univ.filter fun p : n.Partition ↦
      if hp : 2 ≤ p.numDistinctParts then p.largestPart < secondLargestPart p hp + p.smallestPart
      else False) = triangle0 n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triangle0]
    exact ⟨fun h ↦ by split_ifs at h with hp; exact ⟨hp, h⟩,
      fun ⟨hp, h⟩ ↦ by rw [dite_eq_left hp]; exact h⟩
  have hR : (Finset.univ.filter fun p : n.Partition ↦ smallestMult p < largestMult p) =
      imageM0 n := by
    ext p
    simp
  rw [hL, hR]
  exact card_triangle0_eq_card_imageM0 n

/-- Every integer `n` has as many partitions with `2 ≤ dim` and `λ₂ + λ_m < λ₁` as partitions
with `k₁ < k_m`. -/
theorem card_filter_add_lt_largestPart_eq_card_filter_largestMult_lt (n : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦
      if hp : 2 ≤ p.numDistinctParts then secondLargestPart p hp + p.smallestPart < p.largestPart
      else False).card =
    (Finset.univ.filter fun p : n.Partition ↦ largestMult p < smallestMult p).card := by
  have hL : (Finset.univ.filter fun p : n.Partition ↦
      if hp : 2 ≤ p.numDistinctParts then secondLargestPart p hp + p.smallestPart < p.largestPart
      else False) = triangle1 n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triangle1]
    exact ⟨fun h ↦ by split_ifs at h with hp; exact ⟨hp, h⟩,
      fun ⟨hp, h⟩ ↦ by rw [dite_eq_left hp]; exact h⟩
  have hR : (Finset.univ.filter fun p : n.Partition ↦ largestMult p < smallestMult p) =
      imageM1 n := by
    ext p
    simp
  rw [hL, hR]
  exact card_triangle1_eq_card_imageM1 n

/-- Finset $\triangle_0(d, n)$ of partitions of `n` of dimension at least `2` satisfying
`λ₁ + d = λ₂ + λ_m`. -/
@[expose] def triangle0Gap (d n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then
      p.largestPart + d = secondLargestPart p hp + p.smallestPart
    else False

theorem triangle0Gap_def (d n : ℕ) :
    triangle0Gap d n = (distinctPartSizesGe n 2).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then
        p.largestPart + d = secondLargestPart p hp + p.smallestPart
      else False :=
  rfl

@[simp, grind =]
theorem mem_triangle0Gap {d n : ℕ} {p : n.Partition} :
    p ∈ triangle0Gap d n ↔
      ∃ hp : 2 ≤ p.numDistinctParts,
        p.largestPart + d = secondLargestPart p hp + p.smallestPart := by
  rw [triangle0Gap_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp] at h⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp]⟩⟩

/-- For positive `d`, `triangle0Gap d n` is contained in `triangle0 n`. -/
theorem triangle0Gap_subset_triangle0 {d n : ℕ} (hd : 0 < d) :
    triangle0Gap d n ⊆ triangle0 n := fun _ hp ↦ by
  obtain ⟨hp2, heq⟩ := mem_triangle0Gap.mp hp
  exact mem_triangle0.mpr ⟨hp2, by omega⟩

/-- Finset $\triangle_1(d, n)$ of partitions of `n` of dimension at least `2` satisfying
`λ₁ = λ₂ + λ_m + d`. -/
@[expose] def triangle1Gap (d n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then
      p.largestPart = secondLargestPart p hp + p.smallestPart + d
    else False

theorem triangle1Gap_def (d n : ℕ) :
    triangle1Gap d n = (distinctPartSizesGe n 2).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then
        p.largestPart = secondLargestPart p hp + p.smallestPart + d
      else False :=
  rfl

@[simp, grind =]
theorem mem_triangle1Gap {d n : ℕ} {p : n.Partition} :
    p ∈ triangle1Gap d n ↔
      ∃ hp : 2 ≤ p.numDistinctParts,
        p.largestPart = secondLargestPart p hp + p.smallestPart + d := by
  rw [triangle1Gap_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp] at h⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp]⟩⟩

/-- For positive `d`, `triangle1Gap d n` is contained in `triangle1 n`. -/
theorem triangle1Gap_subset_triangle1 {d n : ℕ} (hd : 0 < d) :
    triangle1Gap d n ⊆ triangle1 n := fun _ hp ↦ by
  obtain ⟨hp2, heq⟩ := mem_triangle1Gap.mp hp
  exact mem_triangle1.mpr ⟨hp2, by omega⟩

/-- Finset of partitions of `n` in `imageM0 n` (`k_m < k₁`) satisfying `λ_{m-1} = λ_m + d`. -/
@[expose] def imageM0Gap (d n : ℕ) : Finset n.Partition :=
  (imageM0 n).filter fun q ↦
    if hq : 2 ≤ q.numDistinctParts then penultimatePart q hq = q.smallestPart + d else False

theorem imageM0Gap_def (d n : ℕ) :
    imageM0Gap d n = (imageM0 n).filter fun q ↦
      if hq : 2 ≤ q.numDistinctParts then penultimatePart q hq = q.smallestPart + d else False :=
  rfl

@[simp, grind =]
theorem mem_imageM0Gap {d n : ℕ} {q : n.Partition} :
    q ∈ imageM0Gap d n ↔
      ∃ hq : 2 ≤ q.numDistinctParts,
        smallestMult q < largestMult q ∧ penultimatePart q hq = q.smallestPart + d := by
  rw [imageM0Gap_def, Finset.mem_filter]
  constructor
  · rintro ⟨hq0, h⟩
    have hq2 := two_le_numDistinctParts_of_mem_imageM0 hq0
    exact ⟨hq2, mem_imageM0.mp hq0, by rwa [dite_eq_left hq2] at h⟩
  · rintro ⟨hq2, hmult, hpart⟩
    exact ⟨mem_imageM0.mpr hmult, by rwa [dite_eq_left hq2]⟩

theorem imageM0Gap_subset_imageM0 (d n : ℕ) : imageM0Gap d n ⊆ imageM0 n :=
  Finset.filter_subset _ _

/-- Finset of partitions of `n` in `imageM1 n` (`k₁ < k_m`) satisfying `λ₁ = λ₂ + d`. -/
@[expose] def imageM1Gap (d n : ℕ) : Finset n.Partition :=
  (imageM1 n).filter fun q ↦
    if hq : 2 ≤ q.numDistinctParts then q.largestPart = secondLargestPart q hq + d else False

theorem imageM1Gap_def (d n : ℕ) :
    imageM1Gap d n = (imageM1 n).filter fun q ↦
      if hq : 2 ≤ q.numDistinctParts then q.largestPart = secondLargestPart q hq + d else False :=
  rfl

@[simp, grind =]
theorem mem_imageM1Gap {d n : ℕ} {q : n.Partition} :
    q ∈ imageM1Gap d n ↔
      ∃ hq : 2 ≤ q.numDistinctParts,
        largestMult q < smallestMult q ∧ q.largestPart = secondLargestPart q hq + d := by
  rw [imageM1Gap_def, Finset.mem_filter]
  constructor
  · rintro ⟨hq1, h⟩
    have hq2 := two_le_numDistinctParts_of_mem_imageM1 hq1
    exact ⟨hq2, mem_imageM1.mp hq1, by rwa [dite_eq_left hq2] at h⟩
  · rintro ⟨hq2, hmult, hpart⟩
    exact ⟨mem_imageM1.mpr hmult, by rwa [dite_eq_left hq2]⟩

theorem imageM1Gap_subset_imageM1 (d n : ℕ) : imageM1Gap d n ⊆ imageM1 n :=
  Finset.filter_subset _ _

theorem mem_triangle0Gap_iff_triangleMap_mem_imageM0Gap {d n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) :
    p ∈ triangle0Gap d n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ imageM0Gap d n := by
  have hp2 := two_le_numDistinctParts_of_mem_triangle0 hp0
  have hq2 : 2 ≤ (triangleMap p hp2).numDistinctParts := by
    rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp2]; exact hp2
  have hlt := secondLargestPart_lt_largestPart hp2
  have hmult := mem_imageM0.mp (triangleMap_mem_imageM0 hp0 hp2)
  obtain ⟨_, _, hsp, _⟩ := tri0_extremal hp0 hp2
  have hpen := penultimatePart_triangleMap_of_mem_triangle0 hp0 hp2
  rw [mem_triangle0Gap, mem_imageM0Gap]
  exact ⟨fun ⟨_, heq⟩ ↦ ⟨hq2, hmult, by rw [hpen, hsp]; omega⟩,
    fun ⟨_, _, heq⟩ ↦ ⟨hp2, by rw [hpen, hsp] at heq; omega⟩⟩

theorem mem_triangle1Gap_iff_triangleMap_mem_imageM1Gap {d n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) :
    p ∈ triangle1Gap d n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ imageM1Gap d n := by
  have hp2 := two_le_numDistinctParts_of_mem_triangle1 hp1
  have hq2 : 2 ≤ (triangleMap p hp2).numDistinctParts := by
    rw [numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp2]; exact hp2
  have hgt := (mem_triangle1.mp hp1).2
  have hmult := mem_imageM1.mp (triangleMap_mem_imageM1 hp1 hp2)
  obtain ⟨hlp, _, _, _⟩ := tri1_extremal hp1 hp2
  have hsec := secondLargestPart_triangleMap_of_mem_triangle1 hp1 hp2
  rw [mem_triangle1Gap, mem_imageM1Gap]
  exact ⟨fun ⟨_, heq⟩ ↦ ⟨hq2, hmult, by rw [hlp, hsec]; omega⟩,
    fun ⟨_, _, heq⟩ ↦ ⟨hp2, by rw [hlp, hsec] at heq; omega⟩⟩

/-- For any positive integer `d`, the $T_0$-image of `triangle0Gap d n` is `imageM0Gap d n`. -/
theorem triangle0Image_triangle0Gap {d : ℕ} (hd : 0 < d) (n : ℕ) :
    triangle0Image (triangle0Gap d n) = imageM0Gap d n :=
  triangle0Image_eq_of_iff (triangle0Gap_subset_triangle0 hd) (imageM0Gap_subset_imageM0 d n)
    fun _ hp0 ↦ mem_triangle0Gap_iff_triangleMap_mem_imageM0Gap hp0

/-- For any positive integer `d`, the $T_1$-image of `triangle1Gap d n` is `imageM1Gap d n`. -/
theorem triangle1Image_triangle1Gap {d : ℕ} (hd : 0 < d) (n : ℕ) :
    triangle1Image (triangle1Gap d n) = imageM1Gap d n :=
  triangle1Image_eq_of_iff (triangle1Gap_subset_triangle1 hd) (imageM1Gap_subset_imageM1 d n)
    fun _ hp1 ↦ mem_triangle1Gap_iff_triangleMap_mem_imageM1Gap hp1

/-- Fiberwise bijection between partitions of `n` with `λ₁ + d = λ₂ + λ_m` and partitions of `n`
with `k_m < k₁` and `λ_{m-1} = λ_m + d` when `0 < d`. -/
@[expose] def triangle0GapEquiv {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ↥(triangle0Gap d n) ≃ ↥(imageM0Gap d n) :=
  equivOfSubsetTriangle0 (triangle0Gap_subset_triangle0 hd) (imageM0Gap_subset_imageM0 d n)
    fun _ hp0 ↦ mem_triangle0Gap_iff_triangleMap_mem_imageM0Gap hp0

@[simp]
theorem coe_triangle0GapEquiv_apply {d : ℕ} (hd : 0 < d) (n : ℕ) (p : ↥(triangle0Gap d n)) :
    (triangle0GapEquiv hd n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0
        (triangle0Gap_subset_triangle0 hd p.2)) :=
  rfl

@[simp]
theorem coe_triangle0GapEquiv_symm_apply {d : ℕ} (hd : 0 < d) (n : ℕ) (q : ↥(imageM0Gap d n)) :
    ((triangle0GapEquiv hd n).symm q : n.Partition) =
      triangleInv0 q.1 (imageM0Gap_subset_imageM0 d n q.2) :=
  rfl

/-- Fiberwise bijection between partitions of `n` with `λ₁ = λ₂ + λ_m + d` and partitions of `n`
with `k₁ < k_m` and `λ₁ = λ₂ + d` when `0 < d`. -/
@[expose] def triangle1GapEquiv {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ↥(triangle1Gap d n) ≃ ↥(imageM1Gap d n) :=
  equivOfSubsetTriangle1 (triangle1Gap_subset_triangle1 hd) (imageM1Gap_subset_imageM1 d n)
    fun _ hp1 ↦ mem_triangle1Gap_iff_triangleMap_mem_imageM1Gap hp1

@[simp]
theorem coe_triangle1GapEquiv_apply {d : ℕ} (hd : 0 < d) (n : ℕ) (p : ↥(triangle1Gap d n)) :
    (triangle1GapEquiv hd n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1
        (triangle1Gap_subset_triangle1 hd p.2)) :=
  rfl

@[simp]
theorem coe_triangle1GapEquiv_symm_apply {d : ℕ} (hd : 0 < d) (n : ℕ) (q : ↥(imageM1Gap d n)) :
    ((triangle1GapEquiv hd n).symm q : n.Partition) =
      triangleInv1 q.1 (imageM1Gap_subset_imageM1 d n q.2) :=
  rfl

/-- For every positive integer `d` and every `n : ℕ`, `n` has as many partitions with
`λ₁ + d = λ₂ + λ_m` as partitions with `k_m < k₁` and `λ_{m-1} = λ_m + d`. -/
theorem card_triangle0Gap_eq_card_imageM0Gap {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (triangle0Gap d n).card = (imageM0Gap d n).card := by
  rw [← Fintype.card_coe (triangle0Gap d n), ← Fintype.card_coe (imageM0Gap d n)]
  exact Fintype.card_congr (triangle0GapEquiv hd n)

/-- For every positive integer `d` and every `n : ℕ`, `n` has as many partitions with
`λ₁ = λ₂ + λ_m + d` as partitions with `k₁ < k_m` and `λ₁ = λ₂ + d`. -/
theorem card_triangle1Gap_eq_card_imageM1Gap {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (triangle1Gap d n).card = (imageM1Gap d n).card := by
  rw [← Fintype.card_coe (triangle1Gap d n), ← Fintype.card_coe (imageM1Gap d n)]
  exact Fintype.card_congr (triangle1GapEquiv hd n)

/-! ### Recursive Word Cylinders and Length-Two Cylinders -/

/-- Cylinder finset $\triangle_w(n)$ associated recursively to a binary word `w : List (Fin 2)`
under the slow triangle map, with empty-word base `distinctPartSizesGe n 2`. -/
@[expose] def wordCylinder : List (Fin 2) → ∀ n : ℕ, Finset n.Partition
  | [], n => distinctPartSizesGe n 2
  | b :: rest, n =>
      (if b = 0 then triangle0 n else triangle1 n).filter fun p ↦
        if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ wordCylinder rest n else False

@[simp]
theorem wordCylinder_nil (n : ℕ) : wordCylinder [] n = distinctPartSizesGe n 2 :=
  rfl

theorem wordCylinder_def (b : Fin 2) (rest : List (Fin 2)) (n : ℕ) :
    wordCylinder (b :: rest) n =
      (if b = 0 then triangle0 n else triangle1 n).filter fun p ↦
        if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ wordCylinder rest n else False :=
  rfl

@[simp, grind =]
theorem mem_wordCylinder_zero_cons {w : List (Fin 2)} {n : ℕ} {p : n.Partition} :
    p ∈ wordCylinder (0 :: w) n ↔
      ∃ hp0 : p ∈ triangle0 n,
        triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ wordCylinder w n := by
  rw [wordCylinder_def, ite_eq_left rfl, Finset.mem_filter]
  exact ⟨fun ⟨hp0, h⟩ ↦
      ⟨hp0, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle0 hp0)] at h⟩,
    fun ⟨hp0, h⟩ ↦
      ⟨hp0, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle0 hp0)]⟩⟩

@[simp, grind =]
theorem mem_wordCylinder_one_cons {w : List (Fin 2)} {n : ℕ} {p : n.Partition} :
    p ∈ wordCylinder (1 :: w) n ↔
      ∃ hp1 : p ∈ triangle1 n,
        triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ wordCylinder w n := by
  rw [wordCylinder_def, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Finset.mem_filter]
  exact ⟨fun ⟨hp1, h⟩ ↦
      ⟨hp1, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle1 hp1)] at h⟩,
    fun ⟨hp1, h⟩ ↦
      ⟨hp1, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle1 hp1)]⟩⟩

@[simp]
theorem wordCylinder_singleton_zero (n : ℕ) : wordCylinder [0] n = triangle0 n := by
  ext p
  rw [mem_wordCylinder_zero_cons, wordCylinder_nil]
  exact ⟨fun ⟨hp0, _⟩ ↦ hp0, fun hp0 ↦ ⟨hp0, mem_distinctPartSizesGe.mpr
    (by rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0]
        exact two_le_numDistinctParts_of_mem_triangle0 hp0)⟩⟩

@[simp]
theorem wordCylinder_singleton_one (n : ℕ) : wordCylinder [1] n = triangle1 n := by
  ext p
  rw [mem_wordCylinder_one_cons, wordCylinder_nil]
  exact ⟨fun ⟨hp1, _⟩ ↦ hp1, fun hp1 ↦ ⟨hp1, mem_distinctPartSizesGe.mpr
    (by rw [numDistinctParts_triangleMap_of_mem_triangle1 hp1]
        exact two_le_numDistinctParts_of_mem_triangle1 hp1)⟩⟩

/-- Every `0`-prefixed cylinder `wordCylinder (0 :: w) n` is a subset of `triangle0 n`. -/
theorem wordCylinder_zero_cons_subset_triangle0 (w : List (Fin 2)) (n : ℕ) :
    wordCylinder (0 :: w) n ⊆ triangle0 n := by
  rw [wordCylinder_def, ite_eq_left rfl]
  exact Finset.filter_subset _ _

/-- Every `1`-prefixed cylinder `wordCylinder (1 :: w) n` is a subset of `triangle1 n`. -/
theorem wordCylinder_one_cons_subset_triangle1 (w : List (Fin 2)) (n : ℕ) :
    wordCylinder (1 :: w) n ⊆ triangle1 n := by
  rw [wordCylinder_def, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  exact Finset.filter_subset _ _

/-- General shift-image formula $T_0(\triangle_{0w}(n)) = \triangle_w(n) \cap M_0(n)$. -/
theorem triangle0Image_wordCylinder_zero_cons (w : List (Fin 2)) (n : ℕ) :
    triangle0Image (wordCylinder (0 :: w) n) = wordCylinder w n ∩ imageM0 n :=
  triangle0Image_eq_of_iff (wordCylinder_zero_cons_subset_triangle0 w n) Finset.inter_subset_right
    fun _ hp0 ↦ by
      rw [mem_wordCylinder_zero_cons, Finset.mem_inter]
      exact ⟨fun ⟨_, hT⟩ ↦ ⟨hT, triangleMap_mem_imageM0 hp0 _⟩, fun ⟨hT, _⟩ ↦ ⟨hp0, hT⟩⟩

/-- General shift-image formula $T_1(\triangle_{1w}(n)) = \triangle_w(n) \cap M_1(n)$. -/
theorem triangle1Image_wordCylinder_one_cons (w : List (Fin 2)) (n : ℕ) :
    triangle1Image (wordCylinder (1 :: w) n) = wordCylinder w n ∩ imageM1 n :=
  triangle1Image_eq_of_iff (wordCylinder_one_cons_subset_triangle1 w n) Finset.inter_subset_right
    fun _ hp1 ↦ by
      rw [mem_wordCylinder_one_cons, Finset.mem_inter]
      exact ⟨fun ⟨_, hT⟩ ↦ ⟨hT, triangleMap_mem_imageM1 hp1 _⟩, fun ⟨hT, _⟩ ↦ ⟨hp1, hT⟩⟩

/-- General cylinder cardinality principle $p_{T_0(\triangle_{0w})}(n) = p_{\triangle_{0w}}(n)$. -/
theorem card_triangle0Image_wordCylinder (w : List (Fin 2)) (n : ℕ) :
    (triangle0Image (wordCylinder (0 :: w) n)).card = (wordCylinder (0 :: w) n).card :=
  card_triangle0Image (wordCylinder_zero_cons_subset_triangle0 w n)

/-- General cylinder cardinality principle $p_{T_1(\triangle_{1w})}(n) = p_{\triangle_{1w}}(n)$. -/
theorem card_triangle1Image_wordCylinder (w : List (Fin 2)) (n : ℕ) :
    (triangle1Image (wordCylinder (1 :: w) n)).card = (wordCylinder (1 :: w) n).card :=
  card_triangle1Image (wordCylinder_one_cons_subset_triangle1 w n)

/-- Length-two cylinder $\triangle_{00}(n)$ of partitions `p ∈ triangle0 n` whose image under
`triangleMap` lies in `triangle0 n`. -/
@[expose] def triangle00 (n : ℕ) : Finset n.Partition :=
  (triangle0 n).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle0 n else False

theorem triangle00_def (n : ℕ) :
    triangle00 n = (triangle0 n).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle0 n else False :=
  rfl

@[simp, grind =]
theorem mem_triangle00 {n : ℕ} {p : n.Partition} :
    p ∈ triangle00 n ↔
      ∃ hp0 : p ∈ triangle0 n,
        triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ triangle0 n := by
  rw [triangle00_def, Finset.mem_filter]
  exact ⟨fun ⟨hp0, h⟩ ↦
      ⟨hp0, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle0 hp0)] at h⟩,
    fun ⟨hp0, h⟩ ↦
      ⟨hp0, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle0 hp0)]⟩⟩

/-- Length-two cylinder $\triangle_{01}(n)$ of partitions `p ∈ triangle0 n` whose image under
`triangleMap` lies in `triangle1 n`. -/
@[expose] def triangle01 (n : ℕ) : Finset n.Partition :=
  (triangle0 n).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle1 n else False

theorem triangle01_def (n : ℕ) :
    triangle01 n = (triangle0 n).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle1 n else False :=
  rfl

@[simp, grind =]
theorem mem_triangle01 {n : ℕ} {p : n.Partition} :
    p ∈ triangle01 n ↔
      ∃ hp0 : p ∈ triangle0 n,
        triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ triangle1 n := by
  rw [triangle01_def, Finset.mem_filter]
  exact ⟨fun ⟨hp0, h⟩ ↦
      ⟨hp0, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle0 hp0)] at h⟩,
    fun ⟨hp0, h⟩ ↦
      ⟨hp0, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle0 hp0)]⟩⟩

/-- Length-two cylinder $\triangle_{10}(n)$ of partitions `p ∈ triangle1 n` whose image under
`triangleMap` lies in `triangle0 n`. -/
@[expose] def triangle10 (n : ℕ) : Finset n.Partition :=
  (triangle1 n).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle0 n else False

theorem triangle10_def (n : ℕ) :
    triangle10 n = (triangle1 n).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle0 n else False :=
  rfl

@[simp, grind =]
theorem mem_triangle10 {n : ℕ} {p : n.Partition} :
    p ∈ triangle10 n ↔
      ∃ hp1 : p ∈ triangle1 n,
        triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ triangle0 n := by
  rw [triangle10_def, Finset.mem_filter]
  exact ⟨fun ⟨hp1, h⟩ ↦
      ⟨hp1, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle1 hp1)] at h⟩,
    fun ⟨hp1, h⟩ ↦
      ⟨hp1, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle1 hp1)]⟩⟩

/-- Length-two cylinder $\triangle_{11}(n)$ of partitions `p ∈ triangle1 n` whose image under
`triangleMap` lies in `triangle1 n`. -/
@[expose] def triangle11 (n : ℕ) : Finset n.Partition :=
  (triangle1 n).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle1 n else False

theorem triangle11_def (n : ℕ) :
    triangle11 n = (triangle1 n).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then triangleMap p hp ∈ triangle1 n else False :=
  rfl

@[simp, grind =]
theorem mem_triangle11 {n : ℕ} {p : n.Partition} :
    p ∈ triangle11 n ↔
      ∃ hp1 : p ∈ triangle1 n,
        triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ triangle1 n := by
  rw [triangle11_def, Finset.mem_filter]
  exact ⟨fun ⟨hp1, h⟩ ↦
      ⟨hp1, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle1 hp1)] at h⟩,
    fun ⟨hp1, h⟩ ↦
      ⟨hp1, by rwa [dite_eq_left (two_le_numDistinctParts_of_mem_triangle1 hp1)]⟩⟩

theorem wordCylinder_zero_zero (n : ℕ) : wordCylinder [0, 0] n = triangle00 n := by
  ext p; simp

theorem wordCylinder_zero_one (n : ℕ) : wordCylinder [0, 1] n = triangle01 n := by
  ext p; simp

theorem wordCylinder_one_zero (n : ℕ) : wordCylinder [1, 0] n = triangle10 n := by
  ext p; simp

theorem wordCylinder_one_one (n : ℕ) : wordCylinder [1, 1] n = triangle11 n := by
  ext p; simp

theorem triangle00_subset_triangle0 (n : ℕ) : triangle00 n ⊆ triangle0 n := by
  rw [triangle00_def]; exact Finset.filter_subset _ _

theorem triangle01_subset_triangle0 (n : ℕ) : triangle01 n ⊆ triangle0 n := by
  rw [triangle01_def]; exact Finset.filter_subset _ _

theorem triangle10_subset_triangle1 (n : ℕ) : triangle10 n ⊆ triangle1 n := by
  rw [triangle10_def]; exact Finset.filter_subset _ _

theorem triangle11_subset_triangle1 (n : ℕ) : triangle11 n ⊆ triangle1 n := by
  rw [triangle11_def]; exact Finset.filter_subset _ _

/-! ### Intrinsic Part-Inequality Characterizations of Length-Two Cylinders -/

/-- Intrinsic part-inequality characterization of $\triangle_{00}(n)$ split into dimensions
`3 ≤ m` and `m = 2`. -/
theorem mem_triangle00_iff {n : ℕ} {p : n.Partition} :
    p ∈ triangle00 n ↔
      (∃ hp3 : 3 ≤ p.numDistinctParts,
        p.largestPart < secondLargestPart p (by omega) + p.smallestPart ∧
          2 * secondLargestPart p (by omega) < p.largestPart + partAt p ⟨2, hp3⟩) ∨
      (∃ hp2 : p.numDistinctParts = 2,
        p.largestPart < 2 * secondLargestPart p hp2.ge ∧
          3 * secondLargestPart p hp2.ge < 2 * p.largestPart) := by
  rw [mem_triangle00]
  constructor
  · rintro ⟨hp0, hT0⟩
    obtain ⟨hp, hlt0⟩ := mem_triangle0.mp hp0
    obtain ⟨hq, hltT⟩ := mem_triangle0.mp hT0
    have h21 := secondLargestPart_lt_largestPart hp
    obtain ⟨hlp, _, hsp, _⟩ := tri0_extremal hp0 hp
    rw [hlp, hsp] at hltT
    rcases Nat.eq_or_lt_of_le hp with h2 | hp3
    · right
      have hp2 : p.numDistinctParts = 2 := h2.symm
      have hq2 : (triangleMap p hp).numDistinctParts = 2 := by
        rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp, hp2]
      rw [secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hq2, hsp] at hltT
      have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      exact ⟨hp2, by omega, by omega⟩
    · left
      rw [secondLargestPart_triangleMap_of_mem_triangle0_three_le hp0 hp3] at hltT
      exact ⟨hp3, hlt0, by omega⟩
  · rintro (⟨hp3, h1, h2⟩ | ⟨hp2, h1, h2⟩)
    · have hp0 : p ∈ triangle0 n := mem_triangle0.mpr ⟨by omega, h1⟩
      have hp := two_le_numDistinctParts_of_mem_triangle0 hp0
      have hq : 2 ≤ (triangleMap p hp).numDistinctParts := by
        rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp]; exact hp
      have h21 := secondLargestPart_lt_largestPart hp
      obtain ⟨hlp, _, hsp, _⟩ := tri0_extremal hp0 hp
      refine ⟨hp0, mem_triangle0.mpr ⟨hq, ?_⟩⟩
      rw [hlp, hsp, secondLargestPart_triangleMap_of_mem_triangle0_three_le hp0 hp3]
      omega
    · have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      have hp0 : p ∈ triangle0 n := mem_triangle0.mpr ⟨hp2.ge, by omega⟩
      have hp := two_le_numDistinctParts_of_mem_triangle0 hp0
      have hq2 : (triangleMap p hp).numDistinctParts = 2 := by
        rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp, hp2]
      have h21 := secondLargestPart_lt_largestPart hp
      obtain ⟨hlp, _, hsp, _⟩ := tri0_extremal hp0 hp
      refine ⟨hp0, mem_triangle0.mpr ⟨hq2.ge, ?_⟩⟩
      rw [hlp, secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hq2, hsp]
      omega

/-- Intrinsic part-inequality characterization of $\triangle_{01}(n)$ split into dimensions
`3 ≤ m` and `m = 2`. -/
theorem mem_triangle01_iff {n : ℕ} {p : n.Partition} :
    p ∈ triangle01 n ↔
      (∃ hp3 : 3 ≤ p.numDistinctParts,
        p.largestPart < secondLargestPart p (by omega) + p.smallestPart ∧
          p.largestPart + partAt p ⟨2, hp3⟩ < 2 * secondLargestPart p (by omega)) ∨
      (∃ hp2 : p.numDistinctParts = 2,
        p.largestPart < 2 * secondLargestPart p hp2.ge ∧
          2 * p.largestPart < 3 * secondLargestPart p hp2.ge) := by
  rw [mem_triangle01]
  constructor
  · rintro ⟨hp0, hT1⟩
    obtain ⟨hp, hlt0⟩ := mem_triangle0.mp hp0
    obtain ⟨hq, hgtT⟩ := mem_triangle1.mp hT1
    have h21 := secondLargestPart_lt_largestPart hp
    obtain ⟨hlp, _, hsp, _⟩ := tri0_extremal hp0 hp
    rw [hlp, hsp] at hgtT
    rcases Nat.eq_or_lt_of_le hp with h2 | hp3
    · right
      have hp2 : p.numDistinctParts = 2 := h2.symm
      have hq2 : (triangleMap p hp).numDistinctParts = 2 := by
        rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp, hp2]
      rw [secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hq2, hsp] at hgtT
      have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      exact ⟨hp2, by omega, by omega⟩
    · left
      rw [secondLargestPart_triangleMap_of_mem_triangle0_three_le hp0 hp3] at hgtT
      exact ⟨hp3, hlt0, by omega⟩
  · rintro (⟨hp3, h1, h2⟩ | ⟨hp2, h1, h2⟩)
    · have hp0 : p ∈ triangle0 n := mem_triangle0.mpr ⟨by omega, h1⟩
      have hp := two_le_numDistinctParts_of_mem_triangle0 hp0
      have hq : 2 ≤ (triangleMap p hp).numDistinctParts := by
        rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp]; exact hp
      have h21 := secondLargestPart_lt_largestPart hp
      obtain ⟨hlp, _, hsp, _⟩ := tri0_extremal hp0 hp
      refine ⟨hp0, mem_triangle1.mpr ⟨hq, ?_⟩⟩
      rw [hlp, hsp, secondLargestPart_triangleMap_of_mem_triangle0_three_le hp0 hp3]
      omega
    · have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      have hp0 : p ∈ triangle0 n := mem_triangle0.mpr ⟨hp2.ge, by omega⟩
      have hp := two_le_numDistinctParts_of_mem_triangle0 hp0
      have hq2 : (triangleMap p hp).numDistinctParts = 2 := by
        rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp, hp2]
      have h21 := secondLargestPart_lt_largestPart hp
      obtain ⟨hlp, _, hsp, _⟩ := tri0_extremal hp0 hp
      refine ⟨hp0, mem_triangle1.mpr ⟨hq2.ge, ?_⟩⟩
      rw [hlp, secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hq2, hsp]
      omega

/-- Unified `2 ≤ m` part-inequality characterization of $\triangle_{10}(n)$:
`λ₂ + λ_m < λ₁ < λ₂ + 2 λ_m`. -/
theorem mem_triangle10_iff_ge_two {n : ℕ} {p : n.Partition} :
    p ∈ triangle10 n ↔
      ∃ hp : 2 ≤ p.numDistinctParts,
        secondLargestPart p hp + p.smallestPart < p.largestPart ∧
          p.largestPart < secondLargestPart p hp + 2 * p.smallestPart := by
  rw [mem_triangle10]
  constructor
  · rintro ⟨hp1, hT0⟩
    obtain ⟨hp, hgt1⟩ := mem_triangle1.mp hp1
    obtain ⟨hq, hltT⟩ := mem_triangle0.mp hT0
    obtain ⟨hlp, _, hsp, _⟩ := tri1_extremal hp1 hp
    rw [hlp, hsp, secondLargestPart_triangleMap_of_mem_triangle1 hp1 hp] at hltT
    exact ⟨hp, hgt1, by omega⟩
  · rintro ⟨hp, hgt1, hlt2⟩
    have hp1 : p ∈ triangle1 n := mem_triangle1.mpr ⟨hp, hgt1⟩
    have hq : 2 ≤ (triangleMap p hp).numDistinctParts := by
      rw [numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp]; exact hp
    obtain ⟨hlp, _, hsp, _⟩ := tri1_extremal hp1 hp
    refine ⟨hp1, mem_triangle0.mpr ⟨hq, ?_⟩⟩
    rw [hlp, hsp, secondLargestPart_triangleMap_of_mem_triangle1 hp1 hp]
    omega

/-- Intrinsic part-inequality characterization of $\triangle_{10}(n)$ split into dimensions
`3 ≤ m` and `m = 2`. -/
theorem mem_triangle10_iff {n : ℕ} {p : n.Partition} :
    p ∈ triangle10 n ↔
      (∃ hp3 : 3 ≤ p.numDistinctParts,
        secondLargestPart p (by omega) + p.smallestPart < p.largestPart ∧
          p.largestPart < secondLargestPart p (by omega) + 2 * p.smallestPart) ∨
      (∃ hp2 : p.numDistinctParts = 2,
        2 * secondLargestPart p hp2.ge < p.largestPart ∧
          p.largestPart < 3 * secondLargestPart p hp2.ge) := by
  rw [mem_triangle10_iff_ge_two]
  constructor
  · rintro ⟨hp, h1, h2⟩
    rcases Nat.eq_or_lt_of_le hp with heq | hp3
    · have hp2 : p.numDistinctParts = 2 := heq.symm
      have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      exact Or.inr ⟨hp2, by omega, by omega⟩
    · exact Or.inl ⟨hp3, h1, h2⟩
  · rintro (⟨hp3, h1, h2⟩ | ⟨hp2, h1, h2⟩)
    · exact ⟨by omega, h1, h2⟩
    · have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      exact ⟨hp2.ge, by omega, by omega⟩

/-- Unified `2 ≤ m` part-inequality characterization of $\triangle_{11}(n)$:
`λ₂ + 2 λ_m < λ₁`. -/
theorem mem_triangle11_iff_ge_two {n : ℕ} {p : n.Partition} :
    p ∈ triangle11 n ↔
      ∃ hp : 2 ≤ p.numDistinctParts,
        secondLargestPart p hp + 2 * p.smallestPart < p.largestPart := by
  rw [mem_triangle11]
  constructor
  · rintro ⟨hp1, hT1⟩
    obtain ⟨hp, _⟩ := mem_triangle1.mp hp1
    obtain ⟨hq, hgtT⟩ := mem_triangle1.mp hT1
    obtain ⟨hlp, _, hsp, _⟩ := tri1_extremal hp1 hp
    rw [hlp, hsp, secondLargestPart_triangleMap_of_mem_triangle1 hp1 hp] at hgtT
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hgt2⟩
    have hn := pos_of_two_le_numDistinctParts hp
    have hsm_pos := smallestPart_pos hn p
    have hp1 : p ∈ triangle1 n := mem_triangle1.mpr ⟨hp, by omega⟩
    have hq : 2 ≤ (triangleMap p hp).numDistinctParts := by
      rw [numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp]; exact hp
    obtain ⟨hlp, _, hsp, _⟩ := tri1_extremal hp1 hp
    refine ⟨hp1, mem_triangle1.mpr ⟨hq, ?_⟩⟩
    rw [hlp, hsp, secondLargestPart_triangleMap_of_mem_triangle1 hp1 hp]
    omega

/-- Intrinsic part-inequality characterization of $\triangle_{11}(n)$ split into dimensions
`3 ≤ m` and `m = 2`. -/
theorem mem_triangle11_iff {n : ℕ} {p : n.Partition} :
    p ∈ triangle11 n ↔
      (∃ hp3 : 3 ≤ p.numDistinctParts,
        secondLargestPart p (by omega) + 2 * p.smallestPart < p.largestPart) ∨
      (∃ hp2 : p.numDistinctParts = 2,
        3 * secondLargestPart p hp2.ge < p.largestPart) := by
  rw [mem_triangle11_iff_ge_two]
  constructor
  · rintro ⟨hp, h⟩
    rcases Nat.eq_or_lt_of_le hp with heq | hp3
    · have hp2 : p.numDistinctParts = 2 := heq.symm
      have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      exact Or.inr ⟨hp2, by omega⟩
    · exact Or.inl ⟨hp3, h⟩
  · rintro (⟨hp3, h⟩ | ⟨hp2, h⟩)
    · exact ⟨by omega, h⟩
    · have hsm := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
      exact ⟨hp2.ge, by omega⟩

end Papers.arxiv_2212_02369
