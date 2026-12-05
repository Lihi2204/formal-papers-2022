module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick,
"On m-bi-interior ideals of an ordered semigroup", arXiv:2208.05276 (v1),
https://arxiv.org/abs/2208.05276. Original paper copyright (c) 2022 Susmita Mallick,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2208_05276.Defs

/-!
# $m$-Bi-Interior Ideals of Ordered Semigroups

This module formalizes Section 2 of Susmita Mallick, *"On $m$-bi-interior ideals of an ordered
semigroup"*, `arXiv:2208.05276v1`, establishing closure and inclusion properties of $m$-bi-interior
ideals and characterizing $m$-simple, $m$-bi-interior-simple, and $m$-regular ordered semigroups in
terms of $m$-bi-interior ideals, $m$-ideals, $m$-interior ideals, $m$-right ideals, and $m$-left
ideals.

## Main declarations

- Unordered semigroup bridge:
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.isBiInteriorIdeal`
- Basic closure and inclusion properties of $m$-bi-interior ideals:
  - `Papers.arxiv_2208_05276.IsMLeftIdeal.isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMIdeal.isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter_sup`
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter`
  - `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_inter_isMLeftIdeal`
  - `Papers.arxiv_2208_05276.IsMQuasiIdeal.isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMBiIdeal.isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMInteriorIdeal.isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.lowerClosure_mul_univ`
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.lowerClosure_univ_mul`
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter_isMRightIdeal`
- $m$-Simple ordered semigroups and product lower closures:
  - `Papers.arxiv_2208_05276.IsMSimple.isMBiIdeal_of_isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMLeftIdeal.isMBiInteriorIdeal_lowerClosure_mul_of_nonempty`
  - `Papers.arxiv_2208_05276.IsMLeftIdeal.isMBiInteriorIdeal_lowerClosure_mul`
  - `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left_of_nonempty`
  - `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left`
  - `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_right`
- Characterizations of $m$-bi-interior-simple and $m$-regular ordered semigroups:
  - `Papers.arxiv_2208_05276.isMBiInteriorSimple_iff_forall_lowerClosure_inter_eq_univ`
  - `Papers.arxiv_2208_05276.isMRegular_iff_forall_inter_subset_lowerClosure_mul`
  - `Papers.arxiv_2208_05276.IsMIdeal.isMInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMRegular.isMIdeal_of_isMInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMRegular.isMIdeal_iff_isMInteriorIdeal`
  - `Papers.arxiv_2208_05276.IsMRegular.lowerClosure_inter_eq_of_isMBiInteriorIdeal`
  - `Papers.arxiv_2208_05276.isMRegular_iff_forall_isMBiInteriorIdeal_inter_eq`
  - `Papers.arxiv_2208_05276.IsMRegular.exists_lowerClosure_mul_iff_isMBiInteriorIdeal`
    (and `..._subsemigroup`)

## Source correspondence

- `main.tex` (`arXiv:2208.05276v1`):
  - Definition 1.1 / Definition 2.1 bridge (lines 83–86, 190–194):
    `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.isBiInteriorIdeal`
  - Proposition 2.3 (lines 207–247):
    - (1) `Papers.arxiv_2208_05276.IsMLeftIdeal.isMBiInteriorIdeal`,
      `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal`
    - (2) `Papers.arxiv_2208_05276.IsMIdeal.isMBiInteriorIdeal`
    - (3) `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter_sup`,
      `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter`
    - (4) `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_inter_isMLeftIdeal`
    - (5) `Papers.arxiv_2208_05276.IsMQuasiIdeal.isMBiInteriorIdeal`
    - (6) `Papers.arxiv_2208_05276.IsMBiIdeal.isMBiInteriorIdeal`
    - (7) `Papers.arxiv_2208_05276.IsMInteriorIdeal.isMBiInteriorIdeal`
    - (8) `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.lowerClosure_mul_univ`,
      `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.lowerClosure_univ_mul`
    - (9) `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter_isMRightIdeal`
  - Theorem 2.4 (lines 327–330):
    `Papers.arxiv_2208_05276.IsMSimple.isMBiIdeal_of_isMBiInteriorIdeal`
  - Theorem 2.5 (lines 342–353):
    - (1) `Papers.arxiv_2208_05276.IsMLeftIdeal.isMBiInteriorIdeal_lowerClosure_mul_of_nonempty`,
      `Papers.arxiv_2208_05276.IsMLeftIdeal.isMBiInteriorIdeal_lowerClosure_mul`
    - (2)
    `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left_of_nonempty`,
      `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left`,
      `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_right`
  - Theorem 2.6 (lines 373–377):
    `Papers.arxiv_2208_05276.isMBiInteriorSimple_iff_forall_lowerClosure_inter_eq_univ`
  - Theorem 2.7 (lines 405–409):
    `Papers.arxiv_2208_05276.isMRegular_iff_forall_inter_subset_lowerClosure_mul`
  - Theorem 2.8 (lines 452–455):
    `Papers.arxiv_2208_05276.IsMIdeal.isMInteriorIdeal`,
    `Papers.arxiv_2208_05276.IsMRegular.isMIdeal_of_isMInteriorIdeal`,
    `Papers.arxiv_2208_05276.IsMRegular.isMIdeal_iff_isMInteriorIdeal`
  - Theorem 2.9 (lines 467–471):
    `Papers.arxiv_2208_05276.IsMRegular.lowerClosure_inter_eq_of_isMBiInteriorIdeal`,
    `Papers.arxiv_2208_05276.isMRegular_iff_forall_isMBiInteriorIdeal_inter_eq`
  - Theorem 2.10 (lines 492–497):
    `Papers.arxiv_2208_05276.IsMRegular.exists_lowerClosure_mul_iff_isMBiInteriorIdeal`
    (and `..._subsemigroup`)

## Formalization notes

- In Proposition 2.3 item (9) (lines 237–239), the statement asserts that $B \cap T$ is an
  $m$-bi-interior ideal for any $m$-right ideal $T$ and $m$-bi-interior ideal $B$, omitting the
  nonemptiness guard $(B \cap T) \neq \emptyset$ that is stated explicitly for intersections of
  $m$-bi-interior ideals in Proposition 2.3 item (3) (for instance, in a two-element left-zero
  semigroup with discrete order, distinct singleton subsets are disjoint $m$-right ideals and hence
  disjoint $m$-bi-interior ideals). This is formalized with the explicit hypothesis
  `(hBT : (B ∩ T).Nonempty)` in
  `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter_isMRightIdeal`.
- In Theorem 2.5 item (2) (lines 349–351 versus lines 365–369), the statement asserts that
  $B = (C A]$ is an $m$-bi-interior ideal when $A$ is an $m$-right ideal, whereas its proof assumes
  $C$ is an $m$-right ideal. Both statements hold mathematically and are formalized as
  `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left` and
  `Papers.arxiv_2208_05276.IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_right` (alongside
  their generalizations to arbitrary nonempty subsets).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2208_05276

/-! ### 1. Private Set-Power and Lower-Closure Helpers -/

section PrivateHelpers

private lemma mul_mem_setMulPow_univ {S : Type*} [Semigroup S] {m : ℕ+} (a : S) {u : S}
    (hu : u ∈ Semigroup.setMulPow (Set.univ : Set S) m) :
    a * u ∈ Semigroup.setMulPow (Set.univ : Set S) m :=
  (Semigroup.isTwoSidedIdeal_setMulPow_univ m).mul_left a hu

private lemma mem_setMulPow_univ_mul {S : Type*} [Semigroup S] {m : ℕ+} {u : S}
    (hu : u ∈ Semigroup.setMulPow (Set.univ : Set S) m) (a : S) :
    u * a ∈ Semigroup.setMulPow (Set.univ : Set S) m :=
  (Semigroup.isTwoSidedIdeal_setMulPow_univ m).mul_right hu a

private lemma mem_mul3_iff {S : Type*} [Mul S] {A B C : Set S} {z : S} :
    z ∈ A * B * C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b * c = z := by
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩

private lemma mem_singleton_mul_singleton_iff {S : Type*} [Mul S] {a : S} {U : Set S} {z : S} :
    z ∈ ({a} : Set S) * U * {a} ↔ ∃ u ∈ U, a * u * a = z := by
  rw [mem_mul3_iff]
  refine ⟨?_, fun ⟨u, hu, h⟩ ↦ ⟨a, rfl, u, hu, a, rfl, h⟩⟩
  rintro ⟨x, hx, u, hu, y, hy, rfl⟩
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact ⟨u, hu, rfl⟩

private lemma mem_mul_singleton_mul_iff {S : Type*} [Mul S] {a : S} {U : Set S} {z : S} :
    z ∈ U * ({a} : Set S) * U ↔ ∃ u ∈ U, ∃ v ∈ U, u * a * v = z := by
  rw [mem_mul3_iff]
  refine ⟨?_, fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, a, rfl, v, hv, h⟩⟩
  rintro ⟨u, hu, x, hx, v, hv, rfl⟩
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨u, hu, v, hv, rfl⟩

private lemma mem_mul_singleton_iff {S : Type*} [Mul S] {a : S} {U : Set S} {z : S} :
    z ∈ U * ({a} : Set S) ↔ ∃ u ∈ U, u * a = z := by
  rw [Set.mem_mul]
  refine ⟨?_, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, a, rfl, h⟩⟩
  rintro ⟨u, hu, x, hx, rfl⟩
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨u, hu, rfl⟩

private lemma coe_lowerClosure_inter_eq {S : Type*} [PartialOrder S] {A B : Set S}
    (hA : (lowerClosure A : Set S) = A) (hB : (lowerClosure B : Set S) = B) :
    (lowerClosure (A ∩ B) : Set S) = A ∩ B :=
  Set.Subset.antisymm
    ((coe_lowerClosure_inter_subset A B).trans (by rw [hA, hB]))
    (subset_coe_lowerClosure (A ∩ B))

end PrivateHelpers

/-! ### 2. Unordered Bridge and Inclusion Properties on Partially Ordered Semigroups -/

section PosetSemigroup

variable {S : Type*} [Semigroup S] [PartialOrder S]

/-- Every $1$-bi-interior ideal of a partially ordered semigroup $S$ is a bi-interior ideal of the
underlying semigroup $S$. -/
theorem IsMBiInteriorIdeal.isBiInteriorIdeal {B : Set S} (hB : IsMBiInteriorIdeal 1 B) :
    IsBiInteriorIdeal B := by
  rw [isBiInteriorIdeal_iff]
  have hinter := hB.inter_subset
  rw [Semigroup.setMulPow_one] at hinter
  exact ⟨hB.nonempty,
    (Set.inter_subset_inter (subset_coe_lowerClosure _) (subset_coe_lowerClosure _)).trans hinter⟩

/-- Every $m$-left ideal of a partially ordered semigroup $S$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMLeftIdeal.isMBiInteriorIdeal {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) :
    IsMBiInteriorIdeal m L := by
  rw [isMBiInteriorIdeal_iff]
  have hmul : L * Semigroup.setMulPow (Set.univ : Set S) m * L ⊆ L :=
    (Set.mul_subset_mul_right (mul_setMulPow_univ_subset L m)).trans hL.mul_subset
  refine ⟨hL.nonempty, Set.inter_subset_left.trans ?_, hL.lowerClosure_eq⟩
  exact (coe_lowerClosure_mono hmul).trans hL.lowerClosure_eq.subset

/-- Every $m$-right ideal of a partially ordered semigroup $S$ is an $m$-bi-interior ideal of
$S$. -/
theorem IsMRightIdeal.isMBiInteriorIdeal {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) :
    IsMBiInteriorIdeal m R := by
  rw [isMBiInteriorIdeal_iff]
  have hmul : R * Semigroup.setMulPow (Set.univ : Set S) m * R ⊆ R := by
    rw [mul_assoc]
    exact (Set.mul_subset_mul_left (setMulPow_univ_mul_subset R m)).trans hR.mul_subset
  refine ⟨hR.nonempty, Set.inter_subset_left.trans ?_, hR.lowerClosure_eq⟩
  exact (coe_lowerClosure_mono hmul).trans hR.lowerClosure_eq.subset

/-- Every $m$-ideal of a partially ordered semigroup $S$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMIdeal.isMBiInteriorIdeal {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) :
    IsMBiInteriorIdeal m I :=
  hI.isMLeftIdeal.isMBiInteriorIdeal

/-- If $A$ is an $m_1$-bi-interior ideal and $B$ is an $m_2$-bi-interior ideal of a partially
ordered semigroup $S$ with $(A \cap B)$ nonempty, then $A \cap B$ is an
$(m_1 \sqcup m_2)$-bi-interior ideal of $S$. -/
theorem IsMBiInteriorIdeal.inter_sup {m₁ m₂ : ℕ+} {A B : Set S}
    (hA : IsMBiInteriorIdeal m₁ A) (hB : IsMBiInteriorIdeal m₂ B) (hAB : (A ∩ B).Nonempty) :
    IsMBiInteriorIdeal (m₁ ⊔ m₂) (A ∩ B) := by
  rw [isMBiInteriorIdeal_iff]
  have hU₁ : Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂) ⊆
      Semigroup.setMulPow (Set.univ : Set S) m₁ :=
    setMulPow_univ_anti_of_le le_sup_left
  have hU₂ : Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂) ⊆
      Semigroup.setMulPow (Set.univ : Set S) m₂ :=
    setMulPow_univ_anti_of_le le_sup_right
  have hsubA :
      (lowerClosure
          ((A ∩ B) * Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂) * (A ∩ B)) : Set S) ∩
        (lowerClosure
          (Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂) * (A ∩ B) *
            Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂)) : Set S) ⊆ A := by
    refine (Set.inter_subset_inter
      (coe_lowerClosure_mono
        (Set.mul_subset_mul (Set.mul_subset_mul Set.inter_subset_left hU₁) Set.inter_subset_left))
      (coe_lowerClosure_mono
        (Set.mul_subset_mul (Set.mul_subset_mul hU₁ Set.inter_subset_left) hU₁))).trans
      hA.inter_subset
  have hsubB :
      (lowerClosure
          ((A ∩ B) * Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂) * (A ∩ B)) : Set S) ∩
        (lowerClosure
          (Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂) * (A ∩ B) *
            Semigroup.setMulPow (Set.univ : Set S) (m₁ ⊔ m₂)) : Set S) ⊆ B := by
    refine (Set.inter_subset_inter
      (coe_lowerClosure_mono
        (Set.mul_subset_mul (Set.mul_subset_mul Set.inter_subset_right hU₂)
          Set.inter_subset_right))
      (coe_lowerClosure_mono
        (Set.mul_subset_mul (Set.mul_subset_mul hU₂ Set.inter_subset_right) hU₂))).trans
      hB.inter_subset
  exact ⟨hAB, Set.subset_inter hsubA hsubB,
    coe_lowerClosure_inter_eq hA.lowerClosure_eq hB.lowerClosure_eq⟩

/-- Any nonempty intersection of two $m$-bi-interior ideals of a partially ordered semigroup $S$ is
an $m$-bi-interior ideal of $S$. -/
theorem IsMBiInteriorIdeal.inter {m : ℕ+} {A B : Set S}
    (hA : IsMBiInteriorIdeal m A) (hB : IsMBiInteriorIdeal m B) (hAB : (A ∩ B).Nonempty) :
    IsMBiInteriorIdeal m (A ∩ B) := by
  simpa only [sup_idem] using hA.inter_sup hB hAB

/-- The intersection $R \cap L$ of an $m$-right ideal $R$ and an $m$-left ideal $L$ of a partially
ordered semigroup $S$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMRightIdeal.isMBiInteriorIdeal_inter_isMLeftIdeal {m : ℕ+} {R L : Set S}
    (hR : IsMRightIdeal m R) (hL : IsMLeftIdeal m L) :
    IsMBiInteriorIdeal m (R ∩ L) := by
  obtain ⟨r, hr⟩ := hR.nonempty
  obtain ⟨l, hl⟩ := hL.nonempty
  have hne : (R ∩ L).Nonempty :=
    ⟨Semigroup.ppow r m * Semigroup.ppow l m,
      hR.mul_subset
        (Set.mul_mem_mul (hR.isSubsemigroupSet.ppow_mem hr m)
          (Semigroup.ppow_mem_setMulPow (Set.mem_univ l) m)),
      hL.mul_subset
        (Set.mul_mem_mul (Semigroup.ppow_mem_setMulPow (Set.mem_univ r) m)
          (hL.isSubsemigroupSet.ppow_mem hl m))⟩
  exact hR.isMBiInteriorIdeal.inter hL.isMBiInteriorIdeal hne

/-- Every $m$-quasi-ideal of a partially ordered semigroup $S$ is an $m$-bi-interior ideal of
$S$. -/
theorem IsMQuasiIdeal.isMBiInteriorIdeal {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) :
    IsMBiInteriorIdeal m Q := by
  rw [isMBiInteriorIdeal_iff]
  have hleft : Q * Semigroup.setMulPow (Set.univ : Set S) m * Q ⊆
      Semigroup.setMulPow (Set.univ : Set S) m * Q :=
    Set.mul_subset_mul_right (mul_setMulPow_univ_subset Q m)
  have hright : Q * Semigroup.setMulPow (Set.univ : Set S) m * Q ⊆
      Q * Semigroup.setMulPow (Set.univ : Set S) m := by
    rw [mul_assoc]
    exact Set.mul_subset_mul_left (setMulPow_univ_mul_subset Q m)
  refine ⟨hQ.nonempty, Set.inter_subset_left.trans ?_, hQ.lowerClosure_eq⟩
  exact (Set.subset_inter (coe_lowerClosure_mono hleft) (coe_lowerClosure_mono hright)).trans
    hQ.inter_subset

/-- Every $m$-bi-ideal of a partially ordered semigroup $S$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMBiIdeal.isMBiInteriorIdeal {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) :
    IsMBiInteriorIdeal m B := by
  rw [isMBiInteriorIdeal_iff]
  refine ⟨hB.nonempty, Set.inter_subset_left.trans ?_, hB.lowerClosure_eq⟩
  exact (coe_lowerClosure_mono hB.mul_subset).trans hB.lowerClosure_eq.subset

/-- Every $m$-interior ideal of a partially ordered semigroup $S$ is an $m$-bi-interior ideal of
$S$. -/
theorem IsMInteriorIdeal.isMBiInteriorIdeal {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) :
    IsMBiInteriorIdeal m I := by
  rw [isMBiInteriorIdeal_iff]
  refine ⟨hI.nonempty, Set.inter_subset_right.trans ?_, hI.lowerClosure_eq⟩
  exact (coe_lowerClosure_mono hI.mul_subset).trans hI.lowerClosure_eq.subset

/-- If $B$ is an $m$-bi-interior ideal and $T$ is an $m$-right ideal of a partially ordered
semigroup $S$ with $B \cap T$ nonempty, then $B \cap T$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMBiInteriorIdeal.inter_isMRightIdeal {m : ℕ+} {B T : Set S}
    (hB : IsMBiInteriorIdeal m B) (hT : IsMRightIdeal m T) (hBT : (B ∩ T).Nonempty) :
    IsMBiInteriorIdeal m (B ∩ T) :=
  hB.inter hT.isMBiInteriorIdeal hBT

/-- Every $m$-ideal of a partially ordered semigroup $S$ is an $m$-interior ideal of $S$. -/
theorem IsMIdeal.isMInteriorIdeal {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) :
    IsMInteriorIdeal m I := by
  rw [isMInteriorIdeal_iff]
  exact ⟨hI.isSubsemigroupSet,
    (Set.mul_subset_mul_right hI.left_mul_subset).trans hI.right_mul_subset,
    hI.lowerClosure_eq⟩

end PosetSemigroup

/-! ### 3. Product Lower Closures, $m$-Simplicity, and $m$-Regularity in Ordered Semigroups -/

section OrderedSemigroupSet

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

private lemma coe_lowerClosure_sandwich_subset {A B C D : Set S} (h : A * B * C ⊆ D) :
    (lowerClosure ((lowerClosure A : Set S) * B * (lowerClosure C : Set S)) : Set S) ⊆
      (lowerClosure D : Set S) := by
  have hsub : (lowerClosure A : Set S) * B * (lowerClosure C : Set S) ⊆
      (lowerClosure D : Set S) :=
    ((Set.mul_subset_mul_right
        (Set.mul_subset_mul_left (subset_coe_lowerClosure B))).trans
      (coe_lowerClosure_mul3_subset A B C)).trans (coe_lowerClosure_mono h)
  exact (coe_lowerClosure_mono hsub).trans (coe_lowerClosure_idem D).subset

private lemma coe_lowerClosure_middle_subset {A B C D : Set S} (h : A * B * C ⊆ D) :
    (lowerClosure (A * (lowerClosure B : Set S) * C) : Set S) ⊆
      (lowerClosure D : Set S) := by
  have hsub : A * (lowerClosure B : Set S) * C ⊆ (lowerClosure D : Set S) :=
    ((Set.mul_subset_mul (Set.mul_subset_mul_right (subset_coe_lowerClosure A))
        (subset_coe_lowerClosure C)).trans
      (coe_lowerClosure_mul3_subset A B C)).trans (coe_lowerClosure_mono h)
  exact (coe_lowerClosure_mono hsub).trans (coe_lowerClosure_idem D).subset

private lemma isMBiInteriorIdeal_coe_lowerClosure_of_mul_subset {m : ℕ+} {G : Set S}
    (hG : G.Nonempty)
    (hmul : G * Semigroup.setMulPow (Set.univ : Set S) m * G ⊆ G) :
    IsMBiInteriorIdeal m (lowerClosure G : Set S) := by
  rw [isMBiInteriorIdeal_iff]
  exact ⟨hG.mono (subset_coe_lowerClosure G),
    Set.inter_subset_left.trans (coe_lowerClosure_sandwich_subset hmul),
    coe_lowerClosure_idem G⟩

private lemma isMRightIdeal_lowerClosure_mul_setMulPow_univ {m : ℕ+} {A : Set S}
    (hA : A.Nonempty) :
    IsMRightIdeal m (lowerClosure (A * Semigroup.setMulPow (Set.univ : Set S) m) : Set S) := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  obtain ⟨a, ha⟩ := hA
  have hne : (lowerClosure (A * U) : Set S).Nonempty :=
    ⟨a * Semigroup.ppow a m, subset_coe_lowerClosure _
      (Set.mul_mem_mul ha (Semigroup.ppow_mem_setMulPow (Set.mem_univ a) m))⟩
  have hsub_mul : (A * U) * (A * U) ⊆ A * U := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨w, hw, y, _, rfl⟩
    rcases Set.mem_mul.mp hw with ⟨a₁, ha₁, u₁, hu₁, rfl⟩
    rw [mul_assoc]
    exact Set.mul_mem_mul ha₁ (mem_setMulPow_univ_mul hu₁ y)
  have hsub_right : (A * U) * U ⊆ A * U := by
    rw [mul_assoc]
    exact Set.mul_subset_mul_left (setMulPow_univ_mul_subset U m)
  rw [isMRightIdeal_iff, isSubsemigroupSet_iff]
  refine ⟨⟨hne, (coe_lowerClosure_mul_subset _ _).trans (coe_lowerClosure_mono hsub_mul)⟩, ?_,
    coe_lowerClosure_idem (A * U)⟩
  refine (subset_coe_lowerClosure _).trans ?_
  rw [coe_lowerClosure_mul_left]
  exact coe_lowerClosure_mono hsub_right

private lemma isMLeftIdeal_lowerClosure_setMulPow_univ_mul {m : ℕ+} {A : Set S}
    (hA : A.Nonempty) :
    IsMLeftIdeal m (lowerClosure (Semigroup.setMulPow (Set.univ : Set S) m * A) : Set S) := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  obtain ⟨a, ha⟩ := hA
  have hne : (lowerClosure (U * A) : Set S).Nonempty :=
    ⟨Semigroup.ppow a m * a, subset_coe_lowerClosure _
      (Set.mul_mem_mul (Semigroup.ppow_mem_setMulPow (Set.mem_univ a) m) ha)⟩
  have hsub_mul : (U * A) * (U * A) ⊆ U * A := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨x, _, w, hw, rfl⟩
    rcases Set.mem_mul.mp hw with ⟨u₂, hu₂, a₂, ha₂, rfl⟩
    rw [← mul_assoc]
    exact Set.mul_mem_mul (mul_mem_setMulPow_univ x hu₂) ha₂
  have hsub_left : U * (U * A) ⊆ U * A := by
    rw [← mul_assoc]
    exact Set.mul_subset_mul_right (mul_setMulPow_univ_subset U m)
  rw [isMLeftIdeal_iff, isSubsemigroupSet_iff]
  refine ⟨⟨hne, (coe_lowerClosure_mul_subset _ _).trans (coe_lowerClosure_mono hsub_mul)⟩, ?_,
    coe_lowerClosure_idem (U * A)⟩
  refine (subset_coe_lowerClosure _).trans ?_
  rw [coe_lowerClosure_mul_right]
  exact coe_lowerClosure_mono hsub_left

private lemma isMIdeal_lowerClosure_setMulPow_univ_mul_mul {m : ℕ+} {A : Set S}
    (hA : A.Nonempty) :
    IsMIdeal m
      (lowerClosure
        (Semigroup.setMulPow (Set.univ : Set S) m * A *
          Semigroup.setMulPow (Set.univ : Set S) m) : Set S) := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  obtain ⟨a, ha⟩ := hA
  have hu : Semigroup.ppow a m ∈ U := Semigroup.ppow_mem_setMulPow (Set.mem_univ a) m
  rw [isMIdeal_iff]
  refine ⟨?_, isMRightIdeal_lowerClosure_mul_setMulPow_univ ⟨_, Set.mul_mem_mul hu ha⟩⟩
  rw [mul_assoc]
  exact isMLeftIdeal_lowerClosure_setMulPow_univ_mul ⟨_, Set.mul_mem_mul ha hu⟩

private lemma lowerClosure_principal_biInterior_mul_subset (m : ℕ+) (a : S) :
    (lowerClosure
        ((lowerClosure
            ({a} ∪ ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a})) : Set S) *
          Semigroup.setMulPow (Set.univ : Set S) m *
          (lowerClosure
            ({a} ∪ ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a})) : Set S)) : Set S) ⊆
      (lowerClosure ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a}) : Set S) := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  refine coe_lowerClosure_sandwich_subset ?_
  intro z hz
  rcases mem_mul3_iff.mp hz with ⟨x, hx, u, hu, y, hy, rfl⟩
  have hx' : x = a ∨ ∃ s : S, x = a * s := by
    rcases hx with hx₁ | hx₃
    · exact Or.inl (Set.mem_singleton_iff.mp hx₁)
    · rcases mem_singleton_mul_singleton_iff.mp hx₃ with ⟨u₁, _, rfl⟩
      exact Or.inr ⟨u₁ * a, mul_assoc a u₁ a⟩
  have hy' : y = a ∨ ∃ t : S, y = t * a := by
    rcases hy with hy₁ | hy₃
    · exact Or.inl (Set.mem_singleton_iff.mp hy₁)
    · rcases mem_singleton_mul_singleton_iff.mp hy₃ with ⟨u₂, _, rfl⟩
      exact Or.inr ⟨a * u₂, rfl⟩
  rcases hx' with hxa | ⟨s, rfl⟩ <;> rcases hy' with hya | ⟨t, rfl⟩
  · rw [hxa, hya]
    exact Set.mul_mem_mul (Set.mul_mem_mul rfl hu) rfl
  · rw [hxa, mul_assoc a u (t * a), ← mul_assoc u t a, ← mul_assoc a (u * t) a]
    exact Set.mul_mem_mul (Set.mul_mem_mul rfl (mem_setMulPow_univ_mul hu t)) rfl
  · rw [hya, mul_assoc a s u]
    exact Set.mul_mem_mul (Set.mul_mem_mul rfl (mul_mem_setMulPow_univ s hu)) rfl
  · have hmem : s * u * t ∈ U := mem_setMulPow_univ_mul (mul_mem_setMulPow_univ s hu) t
    have heq : a * s * u * (t * a) = a * (s * u * t) * a := by simp only [mul_assoc]
    rw [heq]
    exact Set.mul_mem_mul (Set.mul_mem_mul rfl hmem) rfl

private lemma isMBiInteriorIdeal_principal (m : ℕ+) (a : S) :
    IsMBiInteriorIdeal m
      (lowerClosure ({a} ∪ ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a})) : Set S) := by
  let G := {a} ∪ ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a})
  rw [isMBiInteriorIdeal_iff]
  exact ⟨⟨a, subset_coe_lowerClosure G (Or.inl rfl)⟩,
    Set.inter_subset_left.trans
      ((lowerClosure_principal_biInterior_mul_subset m a).trans
        (coe_lowerClosure_mono Set.subset_union_right)),
    coe_lowerClosure_idem G⟩

/-- If $B$ is an $m$-bi-interior ideal of an ordered semigroup $S$, then $(B S]$ is an
$m$-bi-interior ideal of $S$. -/
theorem IsMBiInteriorIdeal.lowerClosure_mul_univ {m : ℕ+} {B : Set S}
    (hB : IsMBiInteriorIdeal m B) :
    IsMBiInteriorIdeal m (lowerClosure (B * Set.univ) : Set S) := by
  obtain ⟨b, hb⟩ := hB.nonempty
  refine isMBiInteriorIdeal_coe_lowerClosure_of_mul_subset
    ⟨b * b, Set.mul_mem_mul hb (Set.mem_univ b)⟩ ?_
  intro z hz
  rcases mem_mul3_iff.mp hz with ⟨x, hx, u, _, y, _, rfl⟩
  rcases Set.mem_mul.mp hx with ⟨b₁, hb₁, s₁, _, rfl⟩
  rw [mul_assoc b₁ s₁ u, mul_assoc b₁ (s₁ * u) y]
  exact Set.mul_mem_mul hb₁ (Set.mem_univ _)

/-- If $B$ is an $m$-bi-interior ideal of an ordered semigroup $S$, then $(S B]$ is an
$m$-bi-interior ideal of $S$. -/
theorem IsMBiInteriorIdeal.lowerClosure_univ_mul {m : ℕ+} {B : Set S}
    (hB : IsMBiInteriorIdeal m B) :
    IsMBiInteriorIdeal m (lowerClosure (Set.univ * B) : Set S) := by
  obtain ⟨b, hb⟩ := hB.nonempty
  refine isMBiInteriorIdeal_coe_lowerClosure_of_mul_subset
    ⟨b * b, Set.mul_mem_mul (Set.mem_univ b) hb⟩ ?_
  intro z hz
  rcases mem_mul3_iff.mp hz with ⟨x, _, u, _, y, hy, rfl⟩
  rcases Set.mem_mul.mp hy with ⟨s₂, _, b₂, hb₂, rfl⟩
  rw [← mul_assoc (x * u) s₂ b₂]
  exact Set.mul_mem_mul (Set.mem_univ _) hb₂

/-- In an $m$-simple ordered semigroup $S$, every $m$-bi-interior ideal of $S$ is an $m$-bi-ideal
of $S$. -/
theorem IsMSimple.isMBiIdeal_of_isMBiInteriorIdeal {m : ℕ+} (hS : IsMSimple S m) {B : Set S}
    (hB : IsMBiInteriorIdeal m B) : IsMBiIdeal m B := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  have hJ : (lowerClosure (U * B * U) : Set S) = Set.univ :=
    hS.eq_univ_of_isMIdeal (isMIdeal_lowerClosure_setMulPow_univ_mul_mul hB.nonempty)
  have hBUB : B * U * B ⊆ B := by
    refine (subset_coe_lowerClosure (B * U * B)).trans ?_
    have hinter := hB.inter_subset
    rwa [hJ, Set.inter_univ] at hinter
  have hBB : B * B ⊆ B := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    have hR₁ : (lowerClosure ({b₁} * U) : Set S) = Set.univ :=
      hS.isMRightSimple.eq_univ (isMRightIdeal_lowerClosure_mul_setMulPow_univ ⟨b₁, rfl⟩)
    have hb₁_mem : b₁ ∈ (lowerClosure ({b₁} * U) : Set S) := by
      rw [hR₁]
      exact Set.mem_univ b₁
    rcases mem_lowerClosure.mp hb₁_mem with ⟨w, hw, hle⟩
    rcases Set.mem_mul.mp hw with ⟨_, rfl, v, hv, rfl⟩
    exact hB.mem_of_le (hBUB (Set.mul_mem_mul (Set.mul_mem_mul hb₁ hv) hb₂))
      (mul_le_mul_left hle b₂)
  rw [isMBiIdeal_iff, isSubsemigroupSet_iff]
  exact ⟨⟨hB.nonempty, hBB⟩, hBUB, hB.lowerClosure_eq⟩

/-- If $A$ is an $m$-left ideal and $C$ is a nonempty subset of an ordered semigroup $S$, then
$(A C]$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMLeftIdeal.isMBiInteriorIdeal_lowerClosure_mul_of_nonempty {m : ℕ+} {A C : Set S}
    (hA : IsMLeftIdeal m A) (hC : C.Nonempty) :
    IsMBiInteriorIdeal m (lowerClosure (A * C) : Set S) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨c, hc⟩ := hC
  refine isMBiInteriorIdeal_coe_lowerClosure_of_mul_subset ⟨a * c, Set.mul_mem_mul ha hc⟩ ?_
  intro z hz
  rcases mem_mul3_iff.mp hz with ⟨x, _, u, hu, y, hy, rfl⟩
  rcases Set.mem_mul.mp hy with ⟨a₂, ha₂, c₂, hc₂, rfl⟩
  rw [← mul_assoc (x * u) a₂ c₂]
  exact Set.mul_mem_mul (hA.mul_subset (Set.mul_mem_mul (mul_mem_setMulPow_univ x hu) ha₂)) hc₂

/-- If $A$ is an $m$-left ideal and $C$ is a nonempty subsemigroup subset of an ordered semigroup
$S$, then $(A C]$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMLeftIdeal.isMBiInteriorIdeal_lowerClosure_mul {m : ℕ+} {A C : Set S}
    (hA : IsMLeftIdeal m A) (hC : IsSubsemigroupSet C) :
    IsMBiInteriorIdeal m (lowerClosure (A * C) : Set S) :=
  hA.isMBiInteriorIdeal_lowerClosure_mul_of_nonempty hC.nonempty

/-- If $A$ is an $m$-right ideal and $C$ is a nonempty subset of an ordered semigroup $S$, then
$(C A]$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left_of_nonempty {m : ℕ+} {A C : Set S}
    (hA : IsMRightIdeal m A) (hC : C.Nonempty) :
    IsMBiInteriorIdeal m (lowerClosure (C * A) : Set S) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨c, hc⟩ := hC
  refine isMBiInteriorIdeal_coe_lowerClosure_of_mul_subset ⟨c * a, Set.mul_mem_mul hc ha⟩ ?_
  intro z hz
  rcases mem_mul3_iff.mp hz with ⟨x, hx, u, hu, y, _, rfl⟩
  rcases Set.mem_mul.mp hx with ⟨c₁, hc₁, a₁, ha₁, rfl⟩
  have heq : c₁ * a₁ * u * y = c₁ * (a₁ * (u * y)) := by simp only [mul_assoc]
  rw [heq]
  exact Set.mul_mem_mul hc₁ (hA.mul_subset (Set.mul_mem_mul ha₁ (mem_setMulPow_univ_mul hu y)))

/-- If $A$ is an $m$-right ideal and $C$ is a nonempty subsemigroup subset of an ordered semigroup
$S$, then $(C A]$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_left {m : ℕ+} {A C : Set S}
    (hA : IsMRightIdeal m A) (hC : IsSubsemigroupSet C) :
    IsMBiInteriorIdeal m (lowerClosure (C * A) : Set S) :=
  hA.isMBiInteriorIdeal_lowerClosure_mul_left_of_nonempty hC.nonempty

/-- If $A$ is a nonempty subsemigroup subset and $C$ is an $m$-right ideal of an ordered semigroup
$S$, then $(C A]$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMRightIdeal.isMBiInteriorIdeal_lowerClosure_mul_right {m : ℕ+} {A C : Set S}
    (hA : IsSubsemigroupSet A) (hC : IsMRightIdeal m C) :
    IsMBiInteriorIdeal m (lowerClosure (C * A) : Set S) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨c, hc⟩ := hC.nonempty
  refine isMBiInteriorIdeal_coe_lowerClosure_of_mul_subset ⟨c * a, Set.mul_mem_mul hc ha⟩ ?_
  intro z hz
  rcases mem_mul3_iff.mp hz with ⟨x, hx, u, hu, y, hy, rfl⟩
  rcases Set.mem_mul.mp hx with ⟨c₁, hc₁, a₁, _, rfl⟩
  rcases Set.mem_mul.mp hy with ⟨c₂, _, a₂, ha₂, rfl⟩
  have hmem : a₁ * u * c₂ ∈ Semigroup.setMulPow (Set.univ : Set S) m :=
    mem_setMulPow_univ_mul (mul_mem_setMulPow_univ a₁ hu) c₂
  have heq : c₁ * a₁ * u * (c₂ * a₂) = c₁ * (a₁ * u * c₂) * a₂ := by simp only [mul_assoc]
  rw [heq]
  exact Set.mul_mem_mul (hC.mul_subset (Set.mul_mem_mul hc₁ hmem)) ha₂

/-- In an $m$-regular ordered semigroup $S$, every $m$-interior ideal of $S$ is an $m$-ideal of
$S$. -/
theorem IsMRegular.isMIdeal_of_isMInteriorIdeal {m : ℕ+} (hreg : IsMRegular S m) {I : Set S}
    (hI : IsMInteriorIdeal m I) : IsMIdeal m I := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  have hleft : U * I ⊆ I := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨u, hu, a, ha, rfl⟩
    obtain ⟨x, hx, hle⟩ := isMRegularElem_iff.mp (hreg.isMRegularElem a)
    have hle₂ : a ≤ a * x * a * x * a :=
      hle.trans (mul_le_mul_left (mul_le_mul_left hle x) a)
    have hle₃ : u * a ≤ (u * a * x) * a * (x * a) := by
      simpa only [mul_assoc] using mul_le_mul_right hle₂ u
    have hmem : (u * a * x) * a * (x * a) ∈ U * I * U :=
      Set.mul_mem_mul
        (Set.mul_mem_mul (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hu a) x) ha)
        (mem_setMulPow_univ_mul hx a)
    exact hI.mem_of_le (hI.mul_subset hmem) hle₃
  have hright : I * U ⊆ I := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨a, ha, u, hu, rfl⟩
    obtain ⟨x, hx, hle⟩ := isMRegularElem_iff.mp (hreg.isMRegularElem a)
    have hle₂ : a ≤ a * x * a * x * a :=
      hle.trans (mul_le_mul_left (mul_le_mul_left hle x) a)
    have hle₃ : a * u ≤ (a * x) * a * (x * a * u) := by
      simpa only [mul_assoc] using mul_le_mul_left hle₂ u
    have hmem : (a * x) * a * (x * a * u) ∈ U * I * U :=
      Set.mul_mem_mul
        (Set.mul_mem_mul (mul_mem_setMulPow_univ a hx) ha)
        (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hx a) u)
    exact hI.mem_of_le (hI.mul_subset hmem) hle₃
  rw [isMIdeal_iff, isMLeftIdeal_iff, isMRightIdeal_iff]
  exact ⟨⟨hI.isSubsemigroupSet, hleft, hI.lowerClosure_eq⟩,
    ⟨hI.isSubsemigroupSet, hright, hI.lowerClosure_eq⟩⟩

/-- In an $m$-regular ordered semigroup $S$, a subset $I \subseteq S$ is an $m$-ideal if and only
if it is an $m$-interior ideal. -/
theorem IsMRegular.isMIdeal_iff_isMInteriorIdeal {m : ℕ+} (hreg : IsMRegular S m) (I : Set S) :
    IsMIdeal m I ↔ IsMInteriorIdeal m I :=
  ⟨IsMIdeal.isMInteriorIdeal, hreg.isMIdeal_of_isMInteriorIdeal⟩

/-- In an $m$-regular ordered semigroup $S$, every $m$-bi-interior ideal $B$ satisfies
$(B S^m B] \cap (S^m B S^m] = B$. -/
theorem IsMRegular.lowerClosure_inter_eq_of_isMBiInteriorIdeal {m : ℕ+} (hreg : IsMRegular S m)
    {B : Set S} (hB : IsMBiInteriorIdeal m B) :
    (lowerClosure (B * Semigroup.setMulPow (Set.univ : Set S) m * B) : Set S) ∩
      (lowerClosure
        (Semigroup.setMulPow (Set.univ : Set S) m * B *
          Semigroup.setMulPow (Set.univ : Set S) m) : Set S) = B := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  refine Set.Subset.antisymm hB.inter_subset
    (Set.subset_inter (hreg.subset_coe_lowerClosure_mul B) ?_)
  have hstep : B * U * B ⊆ (lowerClosure (B * U * B) : Set S) * (U * B) :=
    (mul_assoc B U B).subset.trans (Set.mul_subset_mul_right (hreg.subset_coe_lowerClosure_mul B))
  refine (hreg.subset_coe_lowerClosure_mul B).trans ((coe_lowerClosure_mono hstep).trans ?_)
  rw [coe_lowerClosure_mul_left]
  refine coe_lowerClosure_mono ?_
  intro z hz
  rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
  rcases mem_mul3_iff.mp hx with ⟨b₁, _, u₁, hu₁, b₂, hb₂, rfl⟩
  rcases Set.mem_mul.mp hy with ⟨u₂, hu₂, b₃, _, rfl⟩
  exact Set.mul_mem_mul (Set.mul_mem_mul (mul_mem_setMulPow_univ b₁ hu₁) hb₂)
    (mem_setMulPow_univ_mul hu₂ b₃)

/-- In an $m$-regular ordered semigroup $S$, a subset $B \subseteq S$ can be written as
$B = (R L]$ for some $m$-right ideal $R$ and $m$-left ideal $L$ of $S$ if and only if $B$ is an
$m$-bi-interior ideal of $S$. -/
theorem IsMRegular.exists_lowerClosure_mul_iff_isMBiInteriorIdeal {m : ℕ+}
    (hreg : IsMRegular S m) (B : Set S) :
    (∃ R L : Set S, IsMRightIdeal m R ∧ IsMLeftIdeal m L ∧ B = (lowerClosure (R * L) : Set S)) ↔
      IsMBiInteriorIdeal m B := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  refine ⟨?_, fun hB ↦ ?_⟩
  · rintro ⟨R, L, hR, hL, rfl⟩
    exact hR.isMBiInteriorIdeal_lowerClosure_mul_right hL.isSubsemigroupSet
  · let R := (lowerClosure (B * U) : Set S)
    let L := (lowerClosure (U * B) : Set S)
    refine ⟨R, L, isMRightIdeal_lowerClosure_mul_setMulPow_univ hB.nonempty,
      isMLeftIdeal_lowerClosure_setMulPow_univ_mul hB.nonempty, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨u, hu, hle⟩ := isMRegularElem_iff.mp (hreg.isMRegularElem x)
      let t := u * x
      have ht : x ≤ x * t := by simpa only [t, mul_assoc] using hle
      have ht₂ : x ≤ x * t * t := ht.trans (mul_le_mul_left ht t)
      have ht₃ : x ≤ x * (t * t) * t := by
        simpa only [mul_assoc] using ht.trans (mul_le_mul_left ht₂ t)
      have htt_mem : t * t ∈ U := by
        change u * x * (u * x) ∈ U
        rw [← mul_assoc]
        exact mem_setMulPow_univ_mul (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hu x) u) x
      have hr : x * (t * t) ∈ R := subset_coe_lowerClosure _ (Set.mul_mem_mul hx htt_mem)
      have hl : t ∈ L := subset_coe_lowerClosure _ (Set.mul_mem_mul hu hx)
      exact mem_lowerClosure.mpr ⟨x * (t * t) * t, Set.mul_mem_mul hr hl, ht₃⟩
    · rw [coe_lowerClosure_mul_lowerClosure]
      have hsub₁ : (lowerClosure ((B * U) * (U * B)) : Set S) ⊆
          (lowerClosure (B * U * B) : Set S) := by
        refine coe_lowerClosure_mono ?_
        intro z hz
        rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases Set.mem_mul.mp hx with ⟨b₁, hb₁, u₁, hu₁, rfl⟩
        rcases Set.mem_mul.mp hy with ⟨u₂, _, b₂, hb₂, rfl⟩
        have heq : b₁ * u₁ * (u₂ * b₂) = b₁ * (u₁ * u₂) * b₂ := by simp only [mul_assoc]
        rw [heq]
        exact Set.mul_mem_mul (Set.mul_mem_mul hb₁ (mem_setMulPow_univ_mul hu₁ u₂)) hb₂
      have hsub₂ : (lowerClosure ((B * U) * (U * B)) : Set S) ⊆
          (lowerClosure (U * B * U) : Set S) := by
        have hstep : (B * U) * (U * B) ⊆ (lowerClosure (B * U * B) : Set S) * (U * (U * B)) :=
          (mul_assoc B U (U * B)).subset.trans
            (Set.mul_subset_mul_right (hreg.subset_coe_lowerClosure_mul B))
        refine (coe_lowerClosure_mono hstep).trans ?_
        rw [coe_lowerClosure_mul_left]
        refine coe_lowerClosure_mono ?_
        intro z hz
        rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases mem_mul3_iff.mp hx with ⟨b₁, _, v₁, hv₁, b₂, hb₂, rfl⟩
        rcases Set.mem_mul.mp hy with ⟨u₁, hu₁, w, _, rfl⟩
        exact Set.mul_mem_mul (Set.mul_mem_mul (mul_mem_setMulPow_univ b₁ hv₁) hb₂)
          (mem_setMulPow_univ_mul hu₁ w)
      exact (Set.subset_inter hsub₁ hsub₂).trans hB.inter_subset

/-- In an $m$-regular ordered semigroup $S$, a subsemigroup $B$ of $S$ can be written as
$(B : \mathrm{Set}\; S) = (R L]$ for some $m$-right ideal $R$ and $m$-left ideal $L$ of $S$ if and
only if $B$ is an $m$-bi-interior ideal of $S$. -/
theorem IsMRegular.exists_lowerClosure_mul_iff_isMBiInteriorIdeal_subsemigroup {m : ℕ+}
    (hreg : IsMRegular S m) (B : Subsemigroup S) :
    (∃ R L : Set S,
      IsMRightIdeal m R ∧ IsMLeftIdeal m L ∧ (B : Set S) = (lowerClosure (R * L) : Set S)) ↔
      IsMBiInteriorIdeal m (B : Set S) :=
  hreg.exists_lowerClosure_mul_iff_isMBiInteriorIdeal (B : Set S)

end OrderedSemigroupSet

/-! ### 4. Carrier Characterizations of $m$-Bi-Interior-Simplicity and $m$-Regularity -/

section CarrierCharacterizations

private lemma isMLeftIdeal_principal {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] (m : ℕ+) (a : S) :
    IsMLeftIdeal m
      (lowerClosure
        ({x : S | ∃ k : ℕ+, Semigroup.ppow a k = x} ∪
          (Semigroup.setMulPow (Set.univ : Set S) m * {a})) : Set S) := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  let P : Set S := {x : S | ∃ k : ℕ+, Semigroup.ppow a k = x}
  let G := P ∪ (U * {a})
  have hG_end : ∀ y ∈ G, y = a ∨ ∃ s : S, y = s * a := by
    intro y hy
    rcases hy with ⟨k, rfl⟩ | hyU
    · exact PNat.recOn k (Or.inl (Semigroup.ppow_one a))
        fun k' _ ↦ Or.inr ⟨Semigroup.ppow a k', Semigroup.ppow_succ a k'⟩
    · rcases Set.mem_mul.mp hyU with ⟨u, _, _, rfl, rfl⟩
      exact Or.inr ⟨u, rfl⟩
  have hUG : U * G ⊆ U * {a} := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨u, hu, y, hy, rfl⟩
    rcases hG_end y hy with rfl | ⟨s, rfl⟩
    · exact Set.mul_mem_mul hu rfl
    · rw [← mul_assoc]
      exact Set.mul_mem_mul (mem_setMulPow_univ_mul hu s) rfl
  have hGG : G * G ⊆ G := by
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases hx with ⟨i, rfl⟩ | hxU
    · rcases hy with ⟨j, rfl⟩ | hyU
      · exact Or.inl ⟨i + j, Semigroup.ppow_add a i j⟩
      · rcases Set.mem_mul.mp hyU with ⟨u, hu, _, rfl, rfl⟩
        rw [← mul_assoc]
        exact Or.inr (Set.mul_mem_mul (mul_mem_setMulPow_univ _ hu) rfl)
    · exact Or.inr
        (hUG (Set.mul_mem_mul (setMulPow_univ_mul_subset {a} m hxU) hy))
  have hne : (lowerClosure G : Set S).Nonempty :=
    ⟨a, subset_coe_lowerClosure G (Or.inl ⟨1, Semigroup.ppow_one a⟩)⟩
  rw [isMLeftIdeal_iff, isSubsemigroupSet_iff]
  refine ⟨⟨hne, (coe_lowerClosure_mul_subset G G).trans (coe_lowerClosure_mono hGG)⟩, ?_,
    coe_lowerClosure_idem G⟩
  refine (subset_coe_lowerClosure _).trans ?_
  rw [coe_lowerClosure_mul_right]
  exact coe_lowerClosure_mono (hUG.trans Set.subset_union_right)

/-- An ordered semigroup $S$ is $m$-bi-interior-simple if and only if
$(S^m \{a\} S^m] \cap (\{a\} S^m \{a\}] = S$ for every $a \in S$. -/
theorem isMBiInteriorSimple_iff_forall_lowerClosure_inter_eq_univ (S : Type*) [Semigroup S]
    [PartialOrder S] [MulLeftMono S] [MulRightMono S] (m : ℕ+) :
    IsMBiInteriorSimple S m ↔
      ∀ a : S,
        (lowerClosure
            (Semigroup.setMulPow (Set.univ : Set S) m * {a} *
              Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ∩
          (lowerClosure
            ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a}) : Set S) =
        Set.univ := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  rw [isMBiInteriorSimple_iff]
  refine ⟨fun hS a ↦ ?_, fun h B hB ↦ ?_⟩
  · let K := (lowerClosure (U * {a} * U) : Set S) ∩ (lowerClosure ({a} * U * {a}) : Set S)
    refine hS ?_
    rw [isMBiInteriorIdeal_iff]
    have hu : Semigroup.ppow a m ∈ U := Semigroup.ppow_mem_setMulPow (Set.mem_univ a) m
    let w := a * Semigroup.ppow a m * a * Semigroup.ppow a m * a
    have hw₁ : w ∈ U * {a} * U := by
      have heq : w = (a * Semigroup.ppow a m) * a * (Semigroup.ppow a m * a) := by
        simp only [w, mul_assoc]
      rw [heq]
      exact Set.mul_mem_mul (Set.mul_mem_mul (mul_mem_setMulPow_univ a hu) rfl)
        (mem_setMulPow_univ_mul hu a)
    have hw₂ : w ∈ {a} * U * {a} := by
      have heq : w = a * (Semigroup.ppow a m * a * Semigroup.ppow a m) * a := by
        simp only [w, mul_assoc]
      rw [heq]
      exact Set.mul_mem_mul
        (Set.mul_mem_mul rfl (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hu a) _)) rfl
    have hK_ne : K.Nonempty :=
      ⟨w, subset_coe_lowerClosure _ hw₁, subset_coe_lowerClosure _ hw₂⟩
    have hsub₁ : (lowerClosure (U * K * U) : Set S) ⊆ (lowerClosure (U * {a} * U) : Set S) := by
      refine (coe_lowerClosure_mono
        (Set.mul_subset_mul_right (Set.mul_subset_mul_left Set.inter_subset_left))).trans
        (coe_lowerClosure_middle_subset ?_)
      intro z hz
      rcases mem_mul3_iff.mp hz with ⟨u₁, hu₁, x, hx, v₁, hv₁, rfl⟩
      rcases mem_mul_singleton_mul_iff.mp hx with ⟨u₂, _, v₂, _, rfl⟩
      have heq : u₁ * (u₂ * a * v₂) * v₁ = (u₁ * u₂) * a * (v₂ * v₁) := by
        simp only [mul_assoc]
      rw [heq]
      exact Set.mul_mem_mul (Set.mul_mem_mul (mem_setMulPow_univ_mul hu₁ u₂) rfl)
        (mul_mem_setMulPow_univ v₂ hv₁)
    have hsub₂ : (lowerClosure (K * U * K) : Set S) ⊆ (lowerClosure ({a} * U * {a}) : Set S) := by
      refine (coe_lowerClosure_mono
        (Set.mul_subset_mul (Set.mul_subset_mul_right Set.inter_subset_right)
          Set.inter_subset_right)).trans
        (coe_lowerClosure_sandwich_subset ?_)
      intro z hz
      rcases mem_mul3_iff.mp hz with ⟨x, hx, u₂, _, y, hy, rfl⟩
      rcases mem_singleton_mul_singleton_iff.mp hx with ⟨u₁, hu₁, rfl⟩
      rcases mem_singleton_mul_singleton_iff.mp hy with ⟨u₃, _, rfl⟩
      have hmem : u₁ * a * u₂ * a * u₃ ∈ U :=
        mem_setMulPow_univ_mul
          (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hu₁ a) u₂) a) u₃
      have heq : a * u₁ * a * u₂ * (a * u₃ * a) = a * (u₁ * a * u₂ * a * u₃) * a := by
        simp only [mul_assoc]
      rw [heq]
      exact Set.mul_mem_mul (Set.mul_mem_mul rfl hmem) rfl
    exact ⟨hK_ne, Set.inter_comm _ _ ▸ Set.inter_subset_inter hsub₁ hsub₂,
      coe_lowerClosure_inter_eq (coe_lowerClosure_idem _) (coe_lowerClosure_idem _)⟩
  · obtain ⟨a, ha⟩ := hB.nonempty
    have hsing : ({a} : Set S) ⊆ B := Set.singleton_subset_iff.mpr ha
    have hsub : (lowerClosure (U * {a} * U) : Set S) ∩ (lowerClosure ({a} * U * {a}) : Set S) ⊆
        B := by
      rw [Set.inter_comm]
      exact (Set.inter_subset_inter
        (coe_lowerClosure_mono (Set.mul_subset_mul (Set.mul_subset_mul_right hsing) hsing))
        (coe_lowerClosure_mono
          (Set.mul_subset_mul_right (Set.mul_subset_mul_left hsing)))).trans
        hB.inter_subset
    rw [h a] at hsub
    exact Set.eq_univ_of_univ_subset hsub

/-- An ordered semigroup $S$ is $m$-regular if and only if $B \cap I \cap L \subseteq (B I L]$ for
every $m$-bi-interior ideal $B$, $m$-ideal $I$, and $m$-left ideal $L$ of $S$. -/
theorem isMRegular_iff_forall_inter_subset_lowerClosure_mul (S : Type*) [Semigroup S]
    [PartialOrder S] [MulLeftMono S] [MulRightMono S] (m : ℕ+) :
    IsMRegular S m ↔
      ∀ ⦃B I L : Set S⦄,
        IsMBiInteriorIdeal m B → IsMIdeal m I → IsMLeftIdeal m L →
          B ∩ I ∩ L ⊆ (lowerClosure (B * I * L) : Set S) := by
  let U := Semigroup.setMulPow (Set.univ : Set S) m
  rw [isMRegular_iff]
  refine ⟨fun hreg B I L hB hI hL a ha ↦ ?_, fun h a ↦ ?_⟩
  · rcases ha with ⟨⟨haB, haI⟩, haL⟩
    obtain ⟨x, hx, hle⟩ := isMRegularElem_iff.mp (hreg a)
    let t := x * a
    have ht₁ : a ≤ a * t := by simpa only [t, mul_assoc] using hle
    have ht₂ : a ≤ a * t * t := ht₁.trans (mul_le_mul_left ht₁ t)
    have ht₃ : a ≤ a * t * t * t := ht₁.trans (mul_le_mul_left ht₂ t)
    have ht₄ : a ≤ (a * t * t) * t * t := ht₁.trans (mul_le_mul_left ht₃ t)
    have hb₁ : a * t * t ∈ B * U * B := by
      have heq : a * t * t = a * (x * a * x) * a := by simp only [t, mul_assoc]
      rw [heq]
      exact Set.mul_mem_mul
        (Set.mul_mem_mul haB (mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hx a) x)) haB
    have hb₂ : a * t * t ∈ U * B * U := by
      have heq : a * t * t = (a * x) * a * (x * a) := by simp only [t, mul_assoc]
      rw [heq]
      exact Set.mul_mem_mul (Set.mul_mem_mul (mul_mem_setMulPow_univ a hx) haB)
        (mem_setMulPow_univ_mul hx a)
    have hbB : a * t * t ∈ B :=
      hB.inter_subset ⟨subset_coe_lowerClosure _ hb₁, subset_coe_lowerClosure _ hb₂⟩
    have htI : t ∈ I := hI.left_mul_subset (Set.mul_mem_mul hx haI)
    have htL : t ∈ L := hL.mul_subset (Set.mul_mem_mul hx haL)
    exact mem_lowerClosure.mpr
      ⟨(a * t * t) * t * t, Set.mul_mem_mul (Set.mul_mem_mul hbB htI) htL, ht₄⟩
  · have : Nonempty S := ⟨a⟩
    let GB := {a} ∪ ({a} * U * {a})
    let P : Set S := {x : S | ∃ k : ℕ+, Semigroup.ppow a k = x}
    let GL := P ∪ (U * {a})
    let B₀ := (lowerClosure GB : Set S)
    let L₀ := (lowerClosure GL : Set S)
    have ha_mem : a ∈ B₀ ∩ (Set.univ : Set S) ∩ L₀ :=
      ⟨⟨subset_coe_lowerClosure GB (Or.inl rfl), Set.mem_univ a⟩,
        subset_coe_lowerClosure GL (Or.inl ⟨1, Semigroup.ppow_one a⟩)⟩
    have ha_prod : a ∈ (lowerClosure (B₀ * (Set.univ : Set S) * L₀) : Set S) :=
      h (isMBiInteriorIdeal_principal m a) (isMIdeal_univ m) (isMLeftIdeal_principal m a) ha_mem
    have ha_gen : a ∈ (lowerClosure (GB * (Set.univ : Set S) * GL) : Set S) := by
      have hsub : B₀ * (Set.univ : Set S) * L₀ ⊆
          (lowerClosure (GB * (Set.univ : Set S) * GL) : Set S) :=
        (Set.mul_subset_mul_right
          (Set.mul_subset_mul_left (subset_coe_lowerClosure Set.univ))).trans
          (coe_lowerClosure_mul3_subset GB Set.univ GL)
      exact ((coe_lowerClosure_mono hsub).trans (coe_lowerClosure_idem _).subset) ha_prod
    rcases mem_lowerClosure.mp ha_gen with ⟨z, hz, hle⟩
    rcases mem_mul3_iff.mp hz with ⟨u, hu, v, _, w, hw, rfl⟩
    have hvw : ∃ c : S, v * w = c * a := by
      rcases hw with ⟨k, rfl⟩ | hwU
      · exact PNat.recOn k ⟨v, congrArg (v * ·) (Semigroup.ppow_one a)⟩
          fun k' _ ↦ ⟨v * Semigroup.ppow a k',
            (congrArg (v * ·) (Semigroup.ppow_succ a k')).trans (mul_assoc v _ a).symm⟩
      · rcases mem_mul_singleton_iff.mp hwU with ⟨u₃, _, rfl⟩
        exact ⟨v * u₃, (mul_assoc v u₃ a).symm⟩
    obtain ⟨c, hc⟩ := hvw
    rw [isMRegularElem_iff]
    rcases hu with hu₁ | hu₃
    · rw [Set.mem_singleton_iff.mp hu₁] at hle
      let b := v * w
      have hab : a ≤ a * b := by rwa [mul_assoc] at hle
      have hpow : ∀ n : ℕ+, a ≤ a * Semigroup.ppow b n := fun n ↦
        PNat.recOn n (by simpa only [Semigroup.ppow_one] using hab)
          fun k ih ↦ hab.trans (by
            rw [Semigroup.ppow_succ, ← mul_assoc a (Semigroup.ppow b k) b]
            exact mul_le_mul_left ih b)
      have hm1 := hpow (m + 1)
      have hb_eq : b = c * a := hc
      have heq : a * Semigroup.ppow b (m + 1) = a * (Semigroup.ppow b m * c) * a := by
        rw [Semigroup.ppow_succ, hb_eq]
        simp only [mul_assoc]
      rw [heq] at hm1
      exact ⟨Semigroup.ppow b m * c,
        mem_setMulPow_univ_mul (Semigroup.ppow_mem_setMulPow (Set.mem_univ b) m) c, hm1⟩
    · rcases mem_singleton_mul_singleton_iff.mp hu₃ with ⟨s₁, hs₁, rfl⟩
      have heq : a * s₁ * a * v * w = a * (s₁ * a * c) * a := by
        calc
          a * s₁ * a * v * w = a * s₁ * a * (v * w) := by simp only [mul_assoc]
          _ = a * s₁ * a * (c * a) := by rw [hc]
          _ = a * (s₁ * a * c) * a := by simp only [mul_assoc]
      rw [heq] at hle
      exact ⟨s₁ * a * c, mem_setMulPow_univ_mul (mem_setMulPow_univ_mul hs₁ a) c, hle⟩

/-- An ordered semigroup $S$ is $m$-regular if and only if $(B S^m B] \cap (S^m B S^m] = B$ for
every $m$-bi-interior ideal $B$ of $S$. -/
theorem isMRegular_iff_forall_isMBiInteriorIdeal_inter_eq (S : Type*) [Semigroup S]
    [PartialOrder S] [MulLeftMono S] [MulRightMono S] (m : ℕ+) :
    IsMRegular S m ↔
      ∀ ⦃B : Set S⦄, IsMBiInteriorIdeal m B →
        (lowerClosure (B * Semigroup.setMulPow (Set.univ : Set S) m * B) : Set S) ∩
          (lowerClosure
            (Semigroup.setMulPow (Set.univ : Set S) m * B *
              Semigroup.setMulPow (Set.univ : Set S) m) : Set S) = B := by
  refine ⟨fun hreg _ hB ↦ hreg.lowerClosure_inter_eq_of_isMBiInteriorIdeal hB, fun h ↦ ?_⟩
  rw [isMRegular_iff_forall_mem_lowerClosure]
  intro a
  have ha :
      a ∈ (lowerClosure
        ({a} ∪ ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a})) : Set S) :=
    subset_coe_lowerClosure _ (Or.inl rfl)
  rw [← h (isMBiInteriorIdeal_principal m a)] at ha
  exact lowerClosure_principal_biInterior_mul_subset m a ha.1

end CarrierCharacterizations

end Papers.arxiv_2208_05276
