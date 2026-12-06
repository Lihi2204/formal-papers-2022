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

public import Papers.arxiv_2212_02369.RefinedTriangleIdentities

/-!
# First- and Second-Iterate Cylinder Partition Identities

First- and second-iterate cylinder image finsets, explicit set-equality and fiberwise-bijection
identities under $T_0$ and $T_1$, first- and second-cylinder partition counting theorems (including
both full and dimension-`≥ 3` restricted forms), and the worked evaluation of $\triangle_{01}(11)$,
$T_0(\triangle_{01}(11))$, and $T_1(T_0(\triangle_{01}(11)))$.

## Main declarations

- **First cylinder images and counting**: `firstImage00` (`01`, `10`, `11`),
  `triangle0Image_triangle00` (`01`), `triangle1Image_triangle10`
  (`11`), `triangle00EquivFirstImage00` (`01`, `10`, `11`),
  `card_triangle00_eq_card_firstImage00` (`01`, `10`, `11`),
  `card_triangle00_ge_three_eq`, `card_triangle01_ge_three_eq`.
- **Second cylinder images and counting**: `secondImage00` (`01`, `10`, `11`),
  `triangle0Image_firstImage00` (`10`), `triangle1Image_firstImage01`
  (`11`), `triangle0Image_triangle0Image_triangle00` (`01`, `10`, `11`),
  `triangle00EquivSecondImage00` (`01`, `10`, `11`),
  `card_triangle00_eq_card_secondImage00` (`01`, `10`, `11`).
- **Worked example at $n = 11$**: `triangle01_eleven`,
  `firstImage01_eleven`, `secondImage01_eleven`,
  `card_triangle01_eleven`, `card_firstImage01_eleven`,
  `card_secondImage01_eleven`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex` (, Section 4.2, lines 512–736):
- First-iterate cylinder image proposition (`lines 512–523`, summary table `lines 986–992`) and
   (`lines 528–564`): `firstImage00`–`firstImage11`,
  `triangle0Image_triangle00`, `triangle0Image_triangle01`, `triangle1Image_triangle10`,
  `triangle1Image_triangle11`, `triangle00EquivFirstImage00`–`triangle11EquivFirstImage11`,
  `card_triangle00_eq_card_firstImage00`–`card_triangle11_eq_card_firstImage11`,
  `card_triangle00_ge_three_eq`, `card_triangle01_ge_three_eq`.
- Second-iterate cylinder image proposition (`lines 570–656`, summary table `lines 995–1001`) and
   (`lines 660–698`): `secondImage00`–`secondImage11`,
  `triangle0Image_triangle0Image_triangle00`–`triangle1Image_triangle1Image_triangle11`,
  `triangle00EquivSecondImage00`–`triangle11EquivSecondImage11`,
  `card_triangle00_eq_card_secondImage00`–`card_triangle11_eq_card_secondImage11`.
- Worked example at $n = 11$ (`lines 706–729`): `triangle01_eleven`, `firstImage01_eleven`,
  `secondImage01_eleven`, `card_triangle01_eleven`, `card_firstImage01_eleven`,
  `card_secondImage01_eleven`.

## Formalization Notes

1. ** items (1) and (2) English prose (`main.tex` lines 532 and 539)**: the
   displayed equations $p_{\triangle_{00}}(n) = p_{T_0(\triangle_{00})}(n)$ and
   $p_{\triangle_{01}}(n) = p_{T_0(\triangle_{01})}(n)$ hold for all $n$ (and also hold when both
   sides are restricted to $\mathcal{P}_{\geq 3}$, formalized here in `card_triangle00_ge_three_eq`
   and `card_triangle01_ge_three_eq`), whereas the English prose states only the $m \ge 3$ part
   inequality ($2\lambda_2 < \lambda_1 + \lambda_3$ or $2\lambda_2 > \lambda_1 + \lambda_3$) on the
   left while keeping all of $\triangle_j \cap M_0$ (including $\mathcal{P}_2$) on the right. At
   $n = 8$, $\triangle_{00}(8) \cap \mathcal{P}_{\geq 3} = \emptyset$ whereas
   $\triangle_0(8) \cap M_0(8) = \{(3, 2) \times [2, 1]\}$; at $n = 11$,
   $|\triangle_{01}(11) \cap \mathcal{P}_{\geq 3}| = 1 \neq 3 = |\triangle_1(11) \cap M_0(11)|$.
2. **Second-iterate image proposition item (3) (`main.tex` line 576)**: writes $\lambda \in
   \mathcal{P}$ instead of $\lambda \in \mathcal{P}_{\geq 3}$ in
   $\{\lambda \in \mathcal{P}_{\geq 3} : k_m < k_{m-1},\; k_m < k_1\} \cup
   \{\lambda \in \mathcal{P}_2 : k_1 > 2k_2\}$ (corrected in (3) at line
   681 and the summary table at line 999). For $m = 2$, $k_{m-1} = k_1$, so $(2, 1) \times [2, 1]$
   ($n = 5$) satisfies $k_2 = 1 < 2 = k_1 = k_{m-1}$ while $T_0(T_1(\triangle_{10}(5))) =
   \emptyset$.
3. **Minor typo (`main.tex` line 622)**: writes $T_0$ for $T_1$ on the intermediate step of
   $T_1(T_0(\mu))$.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### First Images of Length-Two Cylinders and First-Cylinder Counting -/

/-- First image finset $\triangle_0(n) \cap M_0(n)$ equal to $T_0(\triangle_{00}(n))$. -/
@[expose] def firstImage00 (n : ℕ) : Finset n.Partition :=
  triangle0 n ∩ imageM0 n

theorem firstImage00_def (n : ℕ) : firstImage00 n = triangle0 n ∩ imageM0 n :=
  rfl

@[simp, grind =]
theorem mem_firstImage00 {n : ℕ} {p : n.Partition} :
    p ∈ firstImage00 n ↔
      (∃ hp : 2 ≤ p.numDistinctParts, p.largestPart < secondLargestPart p hp + p.smallestPart) ∧
        smallestMult p < largestMult p := by
  simp [firstImage00_def]

theorem firstImage00_subset_triangle0 (n : ℕ) : firstImage00 n ⊆ triangle0 n :=
  Finset.inter_subset_left

theorem firstImage00_subset_imageM0 (n : ℕ) : firstImage00 n ⊆ imageM0 n :=
  Finset.inter_subset_right

/-- First image finset $\triangle_1(n) \cap M_0(n)$ equal to $T_0(\triangle_{01}(n))$. -/
@[expose] def firstImage01 (n : ℕ) : Finset n.Partition :=
  triangle1 n ∩ imageM0 n

theorem firstImage01_def (n : ℕ) : firstImage01 n = triangle1 n ∩ imageM0 n :=
  rfl

@[simp, grind =]
theorem mem_firstImage01 {n : ℕ} {p : n.Partition} :
    p ∈ firstImage01 n ↔
      (∃ hp : 2 ≤ p.numDistinctParts, secondLargestPart p hp + p.smallestPart < p.largestPart) ∧
        smallestMult p < largestMult p := by
  simp [firstImage01_def]

theorem firstImage01_subset_triangle1 (n : ℕ) : firstImage01 n ⊆ triangle1 n :=
  Finset.inter_subset_left

theorem firstImage01_subset_imageM0 (n : ℕ) : firstImage01 n ⊆ imageM0 n :=
  Finset.inter_subset_right

/-- First image finset $\triangle_0(n) \cap M_1(n)$ equal to $T_1(\triangle_{10}(n))$. -/
@[expose] def firstImage10 (n : ℕ) : Finset n.Partition :=
  triangle0 n ∩ imageM1 n

theorem firstImage10_def (n : ℕ) : firstImage10 n = triangle0 n ∩ imageM1 n :=
  rfl

@[simp, grind =]
theorem mem_firstImage10 {n : ℕ} {p : n.Partition} :
    p ∈ firstImage10 n ↔
      (∃ hp : 2 ≤ p.numDistinctParts, p.largestPart < secondLargestPart p hp + p.smallestPart) ∧
        largestMult p < smallestMult p := by
  simp [firstImage10_def]

theorem firstImage10_subset_triangle0 (n : ℕ) : firstImage10 n ⊆ triangle0 n :=
  Finset.inter_subset_left

theorem firstImage10_subset_imageM1 (n : ℕ) : firstImage10 n ⊆ imageM1 n :=
  Finset.inter_subset_right

/-- First image finset $\triangle_1(n) \cap M_1(n)$ equal to $T_1(\triangle_{11}(n))$. -/
@[expose] def firstImage11 (n : ℕ) : Finset n.Partition :=
  triangle1 n ∩ imageM1 n

theorem firstImage11_def (n : ℕ) : firstImage11 n = triangle1 n ∩ imageM1 n :=
  rfl

@[simp, grind =]
theorem mem_firstImage11 {n : ℕ} {p : n.Partition} :
    p ∈ firstImage11 n ↔
      (∃ hp : 2 ≤ p.numDistinctParts, secondLargestPart p hp + p.smallestPart < p.largestPart) ∧
        largestMult p < smallestMult p := by
  simp [firstImage11_def]

theorem firstImage11_subset_triangle1 (n : ℕ) : firstImage11 n ⊆ triangle1 n :=
  Finset.inter_subset_left

theorem firstImage11_subset_imageM1 (n : ℕ) : firstImage11 n ⊆ imageM1 n :=
  Finset.inter_subset_right

theorem mem_triangle00_iff_triangleMap_mem_firstImage00 {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) :
    p ∈ triangle00 n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ firstImage00 n := by
  rw [mem_triangle00, firstImage00_def, Finset.mem_inter]
  exact ⟨fun ⟨_, hT⟩ ↦ ⟨hT, triangleMap_mem_imageM0 hp0 _⟩, fun ⟨hT, _⟩ ↦ ⟨hp0, hT⟩⟩

theorem mem_triangle01_iff_triangleMap_mem_firstImage01 {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) :
    p ∈ triangle01 n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ firstImage01 n := by
  rw [mem_triangle01, firstImage01_def, Finset.mem_inter]
  exact ⟨fun ⟨_, hT⟩ ↦ ⟨hT, triangleMap_mem_imageM0 hp0 _⟩, fun ⟨hT, _⟩ ↦ ⟨hp0, hT⟩⟩

theorem mem_triangle10_iff_triangleMap_mem_firstImage10 {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) :
    p ∈ triangle10 n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ firstImage10 n := by
  rw [mem_triangle10, firstImage10_def, Finset.mem_inter]
  exact ⟨fun ⟨_, hT⟩ ↦ ⟨hT, triangleMap_mem_imageM1 hp1 _⟩, fun ⟨hT, _⟩ ↦ ⟨hp1, hT⟩⟩

theorem mem_triangle11_iff_triangleMap_mem_firstImage11 {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) :
    p ∈ triangle11 n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ firstImage11 n := by
  rw [mem_triangle11, firstImage11_def, Finset.mem_inter]
  exact ⟨fun ⟨_, hT⟩ ↦ ⟨hT, triangleMap_mem_imageM1 hp1 _⟩, fun ⟨hT, _⟩ ↦ ⟨hp1, hT⟩⟩

/-- The $T_0$-image of $\triangle_{00}(n)$ equals `firstImage00 n`
($\triangle_0(n) \cap M_0(n)$). -/
theorem triangle0Image_triangle00 (n : ℕ) : triangle0Image (triangle00 n) = firstImage00 n :=
  triangle0Image_eq_of_iff (triangle00_subset_triangle0 n) (firstImage00_subset_imageM0 n)
    fun _ hp0 ↦ mem_triangle00_iff_triangleMap_mem_firstImage00 hp0

/-- The $T_0$-image of $\triangle_{01}(n)$ equals `firstImage01 n`
($\triangle_1(n) \cap M_0(n)$). -/
theorem triangle0Image_triangle01 (n : ℕ) : triangle0Image (triangle01 n) = firstImage01 n :=
  triangle0Image_eq_of_iff (triangle01_subset_triangle0 n) (firstImage01_subset_imageM0 n)
    fun _ hp0 ↦ mem_triangle01_iff_triangleMap_mem_firstImage01 hp0

/-- The $T_1$-image of $\triangle_{10}(n)$ equals `firstImage10 n`
($\triangle_0(n) \cap M_1(n)$). -/
theorem triangle1Image_triangle10 (n : ℕ) : triangle1Image (triangle10 n) = firstImage10 n :=
  triangle1Image_eq_of_iff (triangle10_subset_triangle1 n) (firstImage10_subset_imageM1 n)
    fun _ hp1 ↦ mem_triangle10_iff_triangleMap_mem_firstImage10 hp1

/-- The $T_1$-image of $\triangle_{11}(n)$ equals `firstImage11 n`
($\triangle_1(n) \cap M_1(n)$). -/
theorem triangle1Image_triangle11 (n : ℕ) : triangle1Image (triangle11 n) = firstImage11 n :=
  triangle1Image_eq_of_iff (triangle11_subset_triangle1 n) (firstImage11_subset_imageM1 n)
    fun _ hp1 ↦ mem_triangle11_iff_triangleMap_mem_firstImage11 hp1

/-- Fiberwise bijection $T_0 : \triangle_{00}(n) \simeq \triangle_0(n) \cap M_0(n)$. -/
@[expose] def triangle00EquivFirstImage00 (n : ℕ) : ↥(triangle00 n) ≃ ↥(firstImage00 n) :=
  equivOfSubsetTriangle0 (triangle00_subset_triangle0 n) (firstImage00_subset_imageM0 n)
    fun _ hp0 ↦ mem_triangle00_iff_triangleMap_mem_firstImage00 hp0

@[simp]
theorem coe_triangle00EquivFirstImage00_apply (n : ℕ) (p : ↥(triangle00 n)) :
    (triangle00EquivFirstImage00 n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0
        (triangle00_subset_triangle0 n p.2)) :=
  rfl

@[simp]
theorem coe_triangle00EquivFirstImage00_symm_apply (n : ℕ) (q : ↥(firstImage00 n)) :
    ((triangle00EquivFirstImage00 n).symm q : n.Partition) =
      triangleInv0 q.1 (firstImage00_subset_imageM0 n q.2) :=
  rfl

/-- Fiberwise bijection $T_0 : \triangle_{01}(n) \simeq \triangle_1(n) \cap M_0(n)$. -/
@[expose] def triangle01EquivFirstImage01 (n : ℕ) : ↥(triangle01 n) ≃ ↥(firstImage01 n) :=
  equivOfSubsetTriangle0 (triangle01_subset_triangle0 n) (firstImage01_subset_imageM0 n)
    fun _ hp0 ↦ mem_triangle01_iff_triangleMap_mem_firstImage01 hp0

@[simp]
theorem coe_triangle01EquivFirstImage01_apply (n : ℕ) (p : ↥(triangle01 n)) :
    (triangle01EquivFirstImage01 n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0
        (triangle01_subset_triangle0 n p.2)) :=
  rfl

@[simp]
theorem coe_triangle01EquivFirstImage01_symm_apply (n : ℕ) (q : ↥(firstImage01 n)) :
    ((triangle01EquivFirstImage01 n).symm q : n.Partition) =
      triangleInv0 q.1 (firstImage01_subset_imageM0 n q.2) :=
  rfl

/-- Fiberwise bijection $T_1 : \triangle_{10}(n) \simeq \triangle_0(n) \cap M_1(n)$. -/
@[expose] def triangle10EquivFirstImage10 (n : ℕ) : ↥(triangle10 n) ≃ ↥(firstImage10 n) :=
  equivOfSubsetTriangle1 (triangle10_subset_triangle1 n) (firstImage10_subset_imageM1 n)
    fun _ hp1 ↦ mem_triangle10_iff_triangleMap_mem_firstImage10 hp1

@[simp]
theorem coe_triangle10EquivFirstImage10_apply (n : ℕ) (p : ↥(triangle10 n)) :
    (triangle10EquivFirstImage10 n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1
        (triangle10_subset_triangle1 n p.2)) :=
  rfl

@[simp]
theorem coe_triangle10EquivFirstImage10_symm_apply (n : ℕ) (q : ↥(firstImage10 n)) :
    ((triangle10EquivFirstImage10 n).symm q : n.Partition) =
      triangleInv1 q.1 (firstImage10_subset_imageM1 n q.2) :=
  rfl

/-- Fiberwise bijection $T_1 : \triangle_{11}(n) \simeq \triangle_1(n) \cap M_1(n)$. -/
@[expose] def triangle11EquivFirstImage11 (n : ℕ) : ↥(triangle11 n) ≃ ↥(firstImage11 n) :=
  equivOfSubsetTriangle1 (triangle11_subset_triangle1 n) (firstImage11_subset_imageM1 n)
    fun _ hp1 ↦ mem_triangle11_iff_triangleMap_mem_firstImage11 hp1

@[simp]
theorem coe_triangle11EquivFirstImage11_apply (n : ℕ) (p : ↥(triangle11 n)) :
    (triangle11EquivFirstImage11 n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1
        (triangle11_subset_triangle1 n p.2)) :=
  rfl

@[simp]
theorem coe_triangle11EquivFirstImage11_symm_apply (n : ℕ) (q : ↥(firstImage11 n)) :
    ((triangle11EquivFirstImage11 n).symm q : n.Partition) =
      triangleInv1 q.1 (firstImage11_subset_imageM1 n q.2) :=
  rfl

/-- First-cylinder counting identity $p_{\triangle_{00}}(n) = p_{T_0(\triangle_{00})}(n)$. -/
theorem card_triangle00_eq_card_firstImage00 (n : ℕ) :
    (triangle00 n).card = (firstImage00 n).card := by
  rw [← triangle0Image_triangle00, card_triangle0Image (triangle00_subset_triangle0 n)]

/-- First-cylinder counting identity $p_{\triangle_{01}}(n) = p_{T_0(\triangle_{01})}(n)$. -/
theorem card_triangle01_eq_card_firstImage01 (n : ℕ) :
    (triangle01 n).card = (firstImage01 n).card := by
  rw [← triangle0Image_triangle01, card_triangle0Image (triangle01_subset_triangle0 n)]

/-- First-cylinder counting identity $p_{\triangle_{10}}(n) = p_{T_1(\triangle_{10})}(n)$. -/
theorem card_triangle10_eq_card_firstImage10 (n : ℕ) :
    (triangle10 n).card = (firstImage10 n).card := by
  rw [← triangle1Image_triangle10, card_triangle1Image (triangle10_subset_triangle1 n)]

/-- First-cylinder counting identity $p_{\triangle_{11}}(n) = p_{T_1(\triangle_{11})}(n)$. -/
theorem card_triangle11_eq_card_firstImage11 (n : ℕ) :
    (triangle11 n).card = (firstImage11 n).card := by
  rw [← triangle1Image_triangle11, card_triangle1Image (triangle11_subset_triangle1 n)]

/-- Dimension-`≥ 3` restriction of $p_{\triangle_{00}}(n) = p_{T_0(\triangle_{00})}(n)$:
restricting both sides to `distinctPartSizesGe n 3` preserves equality. -/
theorem card_triangle00_ge_three_eq (n : ℕ) :
    (triangle00 n ∩ distinctPartSizesGe n 3).card =
      (firstImage00 n ∩ distinctPartSizesGe n 3).card := by
  have hsub : triangle00 n ∩ distinctPartSizesGe n 3 ⊆ triangle0 n :=
    Finset.inter_subset_left.trans (triangle00_subset_triangle0 n)
  have himg : triangle0Image (triangle00 n ∩ distinctPartSizesGe n 3) =
      firstImage00 n ∩ distinctPartSizesGe n 3 :=
    triangle0Image_eq_of_iff hsub
      (Finset.inter_subset_left.trans (firstImage00_subset_imageM0 n))
      fun p hp0 ↦ by
        simp only [Finset.mem_inter, mem_distinctPartSizesGe,
          mem_triangle00_iff_triangleMap_mem_firstImage00 hp0,
          numDistinctParts_triangleMap_of_mem_triangle0 hp0]
  rw [← himg, card_triangle0Image hsub]

/-- Dimension-`≥ 3` restriction of $p_{\triangle_{01}}(n) = p_{T_0(\triangle_{01})}(n)$:
restricting both sides to `distinctPartSizesGe n 3` preserves equality. -/
theorem card_triangle01_ge_three_eq (n : ℕ) :
    (triangle01 n ∩ distinctPartSizesGe n 3).card =
      (firstImage01 n ∩ distinctPartSizesGe n 3).card := by
  have hsub : triangle01 n ∩ distinctPartSizesGe n 3 ⊆ triangle0 n :=
    Finset.inter_subset_left.trans (triangle01_subset_triangle0 n)
  have himg : triangle0Image (triangle01 n ∩ distinctPartSizesGe n 3) =
      firstImage01 n ∩ distinctPartSizesGe n 3 :=
    triangle0Image_eq_of_iff hsub
      (Finset.inter_subset_left.trans (firstImage01_subset_imageM0 n))
      fun p hp0 ↦ by
        simp only [Finset.mem_inter, mem_distinctPartSizesGe,
          mem_triangle01_iff_triangleMap_mem_firstImage01 hp0,
          numDistinctParts_triangleMap_of_mem_triangle0 hp0]
  rw [← himg, card_triangle0Image hsub]

/-! ### Second Images of Length-Two Cylinders and Second-Cylinder Counting -/

/-- Intrinsic multiplicity description of $T_0(T_0(\triangle_{00}(n)))$: partitions of `n` with
`3 ≤ m` and `k_{m-1} < k_m < k₁`, or `m = 2` and `k₂ < k₁ < 2 k₂`. -/
@[expose] def secondImage00 (n : ℕ) : Finset n.Partition :=
  ((distinctPartSizesGe n 3).filter fun q ↦
    if hq : 2 ≤ q.numDistinctParts then
      penultimateMult q hq < smallestMult q ∧ smallestMult q < largestMult q
    else False) ∪
  ((distinctPartSizes n 2).filter fun q ↦
    smallestMult q < largestMult q ∧ largestMult q < 2 * smallestMult q)

theorem secondImage00_def (n : ℕ) :
    secondImage00 n =
      ((distinctPartSizesGe n 3).filter fun q ↦
        if hq : 2 ≤ q.numDistinctParts then
          penultimateMult q hq < smallestMult q ∧ smallestMult q < largestMult q
        else False) ∪
      ((distinctPartSizes n 2).filter fun q ↦
        smallestMult q < largestMult q ∧ largestMult q < 2 * smallestMult q) :=
  rfl

@[simp, grind =]
theorem mem_secondImage00 {n : ℕ} {q : n.Partition} :
    q ∈ secondImage00 n ↔
      (∃ hq3 : 3 ≤ q.numDistinctParts,
        penultimateMult q (by omega) < smallestMult q ∧ smallestMult q < largestMult q) ∨
      (q.numDistinctParts = 2 ∧
        smallestMult q < largestMult q ∧ largestMult q < 2 * smallestMult q) := by
  rw [secondImage00_def, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
    mem_distinctPartSizesGe, mem_distinctPartSizes]
  constructor
  · rintro (⟨hq3, h⟩ | h)
    · rw [dite_eq_left (by omega : 2 ≤ q.numDistinctParts)] at h
      exact Or.inl ⟨hq3, h⟩
    · exact Or.inr h
  · rintro (⟨hq3, h⟩ | h)
    · exact Or.inl ⟨hq3, by rwa [dite_eq_left (by omega : 2 ≤ q.numDistinctParts)]⟩
    · exact Or.inr h

/-- Intrinsic multiplicity description of $T_1(T_0(\triangle_{01}(n)))$: partitions of `n` with
`k₁ < k_m < 2 k₁`. -/
@[expose] def secondImage01 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun q ↦
    largestMult q < smallestMult q ∧ smallestMult q < 2 * largestMult q

theorem secondImage01_def (n : ℕ) :
    secondImage01 n =
      (distinctPartSizesGe n 2).filter fun q ↦
        largestMult q < smallestMult q ∧ smallestMult q < 2 * largestMult q :=
  rfl

@[simp, grind =]
theorem mem_secondImage01 {n : ℕ} {q : n.Partition} :
    q ∈ secondImage01 n ↔ largestMult q < smallestMult q ∧ smallestMult q < 2 * largestMult q := by
  rw [secondImage01_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨And.right, fun h ↦ ⟨two_le_numDistinctParts_of_mem_imageM1 (mem_imageM1.mpr h.1), h⟩⟩

/-- Intrinsic multiplicity description of $T_0(T_1(\triangle_{10}(n)))$: partitions of `n` with
`3 ≤ m`, `k_m < k_{m-1}`, and `k_m < k₁`, or `m = 2` and `2 k₂ < k₁`. -/
@[expose] def secondImage10 (n : ℕ) : Finset n.Partition :=
  ((distinctPartSizesGe n 3).filter fun q ↦
    if hq : 2 ≤ q.numDistinctParts then
      smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q
    else False) ∪
  ((distinctPartSizes n 2).filter fun q ↦ 2 * smallestMult q < largestMult q)

theorem secondImage10_def (n : ℕ) :
    secondImage10 n =
      ((distinctPartSizesGe n 3).filter fun q ↦
        if hq : 2 ≤ q.numDistinctParts then
          smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q
        else False) ∪
      ((distinctPartSizes n 2).filter fun q ↦ 2 * smallestMult q < largestMult q) :=
  rfl

@[simp, grind =]
theorem mem_secondImage10 {n : ℕ} {q : n.Partition} :
    q ∈ secondImage10 n ↔
      (∃ hq3 : 3 ≤ q.numDistinctParts,
        smallestMult q < penultimateMult q (by omega) ∧ smallestMult q < largestMult q) ∨
      (q.numDistinctParts = 2 ∧ 2 * smallestMult q < largestMult q) := by
  rw [secondImage10_def, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
    mem_distinctPartSizesGe, mem_distinctPartSizes]
  constructor
  · rintro (⟨hq3, h⟩ | h)
    · rw [dite_eq_left (by omega : 2 ≤ q.numDistinctParts)] at h
      exact Or.inl ⟨hq3, h⟩
    · exact Or.inr h
  · rintro (⟨hq3, h⟩ | h)
    · exact Or.inl ⟨hq3, by rwa [dite_eq_left (by omega : 2 ≤ q.numDistinctParts)]⟩
    · exact Or.inr h

/-- Intrinsic multiplicity description of $T_1(T_1(\triangle_{11}(n)))$: partitions of `n` with
`2 k₁ < k_m`. -/
@[expose] def secondImage11 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun q ↦ 2 * largestMult q < smallestMult q

theorem secondImage11_def (n : ℕ) :
    secondImage11 n =
      (distinctPartSizesGe n 2).filter fun q ↦ 2 * largestMult q < smallestMult q :=
  rfl

@[simp, grind =]
theorem mem_secondImage11 {n : ℕ} {q : n.Partition} :
    q ∈ secondImage11 n ↔ 2 * largestMult q < smallestMult q := by
  rw [secondImage11_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨And.right, fun h ↦
    ⟨two_le_numDistinctParts_of_mem_imageM1 (mem_imageM1.mpr (by omega)), h⟩⟩

theorem secondImage00_subset_imageM0 (n : ℕ) : secondImage00 n ⊆ imageM0 n := fun _ hq ↦ by
  rw [mem_imageM0]
  rcases mem_secondImage00.mp hq with ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact h

theorem secondImage01_subset_imageM1 (n : ℕ) : secondImage01 n ⊆ imageM1 n := fun _ hq ↦
  mem_imageM1.mpr (mem_secondImage01.mp hq).1

theorem secondImage10_subset_imageM0 (n : ℕ) : secondImage10 n ⊆ imageM0 n := fun q hq ↦ by
  rw [mem_imageM0]
  rcases mem_secondImage10.mp hq with ⟨_, _, h⟩ | ⟨hq2, h⟩
  · exact h
  · have := smallestMult_pos (pos_of_two_le_numDistinctParts hq2.ge) q
    omega

theorem secondImage11_subset_imageM1 (n : ℕ) : secondImage11 n ⊆ imageM1 n := fun _ hq ↦ by
  rw [mem_imageM1]
  have := mem_secondImage11.mp hq
  omega

theorem mem_firstImage00_iff_triangleMap_mem_secondImage00 {n : ℕ} {r : n.Partition}
    (hr0 : r ∈ triangle0 n) :
    r ∈ firstImage00 n ↔
      triangleMap r (two_le_numDistinctParts_of_mem_triangle0 hr0) ∈ secondImage00 n := by
  let hr := two_le_numDistinctParts_of_mem_triangle0 hr0
  have hdim := numDistinctParts_triangleMap_of_mem_triangle0 hr0 hr
  have hk2_pos := secondLargestMult_pos hr
  obtain ⟨_, hlm, _, hsm⟩ := tri0_extremal hr0 hr
  rw [firstImage00_def, Finset.mem_inter, mem_imageM0, mem_secondImage00]
  rcases Nat.eq_or_lt_of_le hr with heq | hr3
  · have hr2 : r.numDistinctParts = 2 := heq.symm
    have hq2 : (triangleMap r hr).numDistinctParts = 2 := by rw [hdim, hr2]
    have hsec := secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hr2
    constructor
    · rintro ⟨_, hlt⟩
      exact Or.inr ⟨hq2, by omega, by omega⟩
    · rintro (⟨hq3, _⟩ | ⟨_, _, hlt⟩)
      · omega
      · exact ⟨hr0, by omega⟩
  · have hq3 : 3 ≤ (triangleMap r hr).numDistinctParts := by rw [hdim]; exact hr3
    have hpen := penultimateMult_triangleMap_of_mem_triangle0_three_le hr0 hr3
    constructor
    · rintro ⟨_, hlt⟩
      refine Or.inl ⟨hq3, ?_, by omega⟩
      rw [hpen, hsm]; exact hlt
    · rintro (⟨_, hlt, _⟩ | ⟨hq2, _⟩)
      · rw [hpen, hsm] at hlt
        exact ⟨hr0, hlt⟩
      · omega

theorem mem_firstImage01_iff_triangleMap_mem_secondImage01 {n : ℕ} {r : n.Partition}
    (hr1 : r ∈ triangle1 n) :
    r ∈ firstImage01 n ↔
      triangleMap r (two_le_numDistinctParts_of_mem_triangle1 hr1) ∈ secondImage01 n := by
  let hr := two_le_numDistinctParts_of_mem_triangle1 hr1
  have hsm_pos := smallestMult_pos (pos_of_two_le_numDistinctParts hr) r
  obtain ⟨_, hlm, _, hsm⟩ := tri1_extremal hr1 hr
  rw [firstImage01_def, Finset.mem_inter, mem_imageM0, mem_secondImage01, hlm, hsm]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, hlt⟩ ↦ ⟨hr1, by omega⟩⟩

theorem mem_firstImage10_iff_triangleMap_mem_secondImage10 {n : ℕ} {r : n.Partition}
    (hr0 : r ∈ triangle0 n) :
    r ∈ firstImage10 n ↔
      triangleMap r (two_le_numDistinctParts_of_mem_triangle0 hr0) ∈ secondImage10 n := by
  let hr := two_le_numDistinctParts_of_mem_triangle0 hr0
  have hdim := numDistinctParts_triangleMap_of_mem_triangle0 hr0 hr
  have hk2_pos := secondLargestMult_pos hr
  obtain ⟨_, hlm, _, hsm⟩ := tri0_extremal hr0 hr
  rw [firstImage10_def, Finset.mem_inter, mem_imageM1, mem_secondImage10]
  rcases Nat.eq_or_lt_of_le hr with heq | hr3
  · have hr2 : r.numDistinctParts = 2 := heq.symm
    have hq2 : (triangleMap r hr).numDistinctParts = 2 := by rw [hdim, hr2]
    have hsec := secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hr2
    constructor
    · rintro ⟨_, hlt⟩
      exact Or.inr ⟨hq2, by omega⟩
    · rintro (⟨hq3, _⟩ | ⟨_, hlt⟩)
      · omega
      · exact ⟨hr0, by omega⟩
  · have hq3 : 3 ≤ (triangleMap r hr).numDistinctParts := by rw [hdim]; exact hr3
    have hpen := penultimateMult_triangleMap_of_mem_triangle0_three_le hr0 hr3
    constructor
    · rintro ⟨_, hlt⟩
      refine Or.inl ⟨hq3, ?_, by omega⟩
      rw [hpen, hsm]; exact hlt
    · rintro (⟨_, hlt, _⟩ | ⟨hq2, _⟩)
      · rw [hpen, hsm] at hlt
        exact ⟨hr0, hlt⟩
      · omega

theorem mem_firstImage11_iff_triangleMap_mem_secondImage11 {n : ℕ} {r : n.Partition}
    (hr1 : r ∈ triangle1 n) :
    r ∈ firstImage11 n ↔
      triangleMap r (two_le_numDistinctParts_of_mem_triangle1 hr1) ∈ secondImage11 n := by
  have hr := two_le_numDistinctParts_of_mem_triangle1 hr1
  obtain ⟨_, hlm, _, hsm⟩ := tri1_extremal hr1 hr
  rw [firstImage11_def, Finset.mem_inter, mem_imageM1, mem_secondImage11, hlm, hsm]
  exact ⟨fun ⟨_, hlt⟩ ↦ by omega, fun hlt ↦ ⟨hr1, by omega⟩⟩

/-- The $T_0$-image of `firstImage00 n` equals `secondImage00 n`. -/
theorem triangle0Image_firstImage00 (n : ℕ) :
    triangle0Image (firstImage00 n) = secondImage00 n :=
  triangle0Image_eq_of_iff (firstImage00_subset_triangle0 n) (secondImage00_subset_imageM0 n)
    fun _ hr0 ↦ mem_firstImage00_iff_triangleMap_mem_secondImage00 hr0

/-- The $T_1$-image of `firstImage01 n` equals `secondImage01 n`. -/
theorem triangle1Image_firstImage01 (n : ℕ) :
    triangle1Image (firstImage01 n) = secondImage01 n :=
  triangle1Image_eq_of_iff (firstImage01_subset_triangle1 n) (secondImage01_subset_imageM1 n)
    fun _ hr1 ↦ mem_firstImage01_iff_triangleMap_mem_secondImage01 hr1

/-- The $T_0$-image of `firstImage10 n` equals `secondImage10 n`. -/
theorem triangle0Image_firstImage10 (n : ℕ) :
    triangle0Image (firstImage10 n) = secondImage10 n :=
  triangle0Image_eq_of_iff (firstImage10_subset_triangle0 n) (secondImage10_subset_imageM0 n)
    fun _ hr0 ↦ mem_firstImage10_iff_triangleMap_mem_secondImage10 hr0

/-- The $T_1$-image of `firstImage11 n` equals `secondImage11 n`. -/
theorem triangle1Image_firstImage11 (n : ℕ) :
    triangle1Image (firstImage11 n) = secondImage11 n :=
  triangle1Image_eq_of_iff (firstImage11_subset_triangle1 n) (secondImage11_subset_imageM1 n)
    fun _ hr1 ↦ mem_firstImage11_iff_triangleMap_mem_secondImage11 hr1

/-- Two-step cylinder image identity $T_0(T_0(\triangle_{00}(n))) = \mathrm{secondImage00}(n)$. -/
theorem triangle0Image_triangle0Image_triangle00 (n : ℕ) :
    triangle0Image (triangle0Image (triangle00 n)) = secondImage00 n := by
  rw [triangle0Image_triangle00, triangle0Image_firstImage00]

/-- Two-step cylinder image identity $T_1(T_0(\triangle_{01}(n))) = \mathrm{secondImage01}(n)$. -/
theorem triangle1Image_triangle0Image_triangle01 (n : ℕ) :
    triangle1Image (triangle0Image (triangle01 n)) = secondImage01 n := by
  rw [triangle0Image_triangle01, triangle1Image_firstImage01]

/-- Two-step cylinder image identity $T_0(T_1(\triangle_{10}(n))) = \mathrm{secondImage10}(n)$. -/
theorem triangle0Image_triangle1Image_triangle10 (n : ℕ) :
    triangle0Image (triangle1Image (triangle10 n)) = secondImage10 n := by
  rw [triangle1Image_triangle10, triangle0Image_firstImage10]

/-- Two-step cylinder image identity $T_1(T_1(\triangle_{11}(n))) = \mathrm{secondImage11}(n)$. -/
theorem triangle1Image_triangle1Image_triangle11 (n : ℕ) :
    triangle1Image (triangle1Image (triangle11 n)) = secondImage11 n := by
  rw [triangle1Image_triangle11, triangle1Image_firstImage11]

/-- Two-step bijection $T_0 \circ T_0 : \triangle_{00}(n) \simeq \mathrm{secondImage00}(n)$. -/
@[expose] def triangle00EquivSecondImage00 (n : ℕ) : ↥(triangle00 n) ≃ ↥(secondImage00 n) :=
  (triangle00EquivFirstImage00 n).trans
    (equivOfSubsetTriangle0 (firstImage00_subset_triangle0 n) (secondImage00_subset_imageM0 n)
      fun _ hr0 ↦ mem_firstImage00_iff_triangleMap_mem_secondImage00 hr0)

@[simp]
theorem coe_triangle00EquivSecondImage00_apply (n : ℕ) (p : ↥(triangle00 n)) :
    (triangle00EquivSecondImage00 n p : n.Partition) =
      triangleMap (triangle00EquivFirstImage00 n p).1
        (two_le_numDistinctParts_of_mem_triangle0
          (firstImage00_subset_triangle0 n (triangle00EquivFirstImage00 n p).2)) :=
  rfl

/-- Two-step bijection $T_1 \circ T_0 : \triangle_{01}(n) \simeq \mathrm{secondImage01}(n)$. -/
@[expose] def triangle01EquivSecondImage01 (n : ℕ) : ↥(triangle01 n) ≃ ↥(secondImage01 n) :=
  (triangle01EquivFirstImage01 n).trans
    (equivOfSubsetTriangle1 (firstImage01_subset_triangle1 n) (secondImage01_subset_imageM1 n)
      fun _ hr1 ↦ mem_firstImage01_iff_triangleMap_mem_secondImage01 hr1)

@[simp]
theorem coe_triangle01EquivSecondImage01_apply (n : ℕ) (p : ↥(triangle01 n)) :
    (triangle01EquivSecondImage01 n p : n.Partition) =
      triangleMap (triangle01EquivFirstImage01 n p).1
        (two_le_numDistinctParts_of_mem_triangle1
          (firstImage01_subset_triangle1 n (triangle01EquivFirstImage01 n p).2)) :=
  rfl

/-- Two-step bijection $T_0 \circ T_1 : \triangle_{10}(n) \simeq \mathrm{secondImage10}(n)$. -/
@[expose] def triangle10EquivSecondImage10 (n : ℕ) : ↥(triangle10 n) ≃ ↥(secondImage10 n) :=
  (triangle10EquivFirstImage10 n).trans
    (equivOfSubsetTriangle0 (firstImage10_subset_triangle0 n) (secondImage10_subset_imageM0 n)
      fun _ hr0 ↦ mem_firstImage10_iff_triangleMap_mem_secondImage10 hr0)

@[simp]
theorem coe_triangle10EquivSecondImage10_apply (n : ℕ) (p : ↥(triangle10 n)) :
    (triangle10EquivSecondImage10 n p : n.Partition) =
      triangleMap (triangle10EquivFirstImage10 n p).1
        (two_le_numDistinctParts_of_mem_triangle0
          (firstImage10_subset_triangle0 n (triangle10EquivFirstImage10 n p).2)) :=
  rfl

/-- Two-step bijection $T_1 \circ T_1 : \triangle_{11}(n) \simeq \mathrm{secondImage11}(n)$. -/
@[expose] def triangle11EquivSecondImage11 (n : ℕ) : ↥(triangle11 n) ≃ ↥(secondImage11 n) :=
  (triangle11EquivFirstImage11 n).trans
    (equivOfSubsetTriangle1 (firstImage11_subset_triangle1 n) (secondImage11_subset_imageM1 n)
      fun _ hr1 ↦ mem_firstImage11_iff_triangleMap_mem_secondImage11 hr1)

@[simp]
theorem coe_triangle11EquivSecondImage11_apply (n : ℕ) (p : ↥(triangle11 n)) :
    (triangle11EquivSecondImage11 n p : n.Partition) =
      triangleMap (triangle11EquivFirstImage11 n p).1
        (two_le_numDistinctParts_of_mem_triangle1
          (firstImage11_subset_triangle1 n (triangle11EquivFirstImage11 n p).2)) :=
  rfl

/-- Second-cylinder counting identity $p_{\triangle_{00}}(n) = p_{T_0(T_0(\triangle_{00}))}(n)$. -/
theorem card_triangle00_eq_card_secondImage00 (n : ℕ) :
    (triangle00 n).card = (secondImage00 n).card := by
  rw [← Fintype.card_coe (triangle00 n), ← Fintype.card_coe (secondImage00 n)]
  exact Fintype.card_congr (triangle00EquivSecondImage00 n)

/-- Second-cylinder counting identity $p_{\triangle_{01}}(n) = p_{T_1(T_0(\triangle_{01}))}(n)$. -/
theorem card_triangle01_eq_card_secondImage01 (n : ℕ) :
    (triangle01 n).card = (secondImage01 n).card := by
  rw [← Fintype.card_coe (triangle01 n), ← Fintype.card_coe (secondImage01 n)]
  exact Fintype.card_congr (triangle01EquivSecondImage01 n)

/-- Second-cylinder counting identity $p_{\triangle_{10}}(n) = p_{T_0(T_1(\triangle_{10}))}(n)$. -/
theorem card_triangle10_eq_card_secondImage10 (n : ℕ) :
    (triangle10 n).card = (secondImage10 n).card := by
  rw [← Fintype.card_coe (triangle10 n), ← Fintype.card_coe (secondImage10 n)]
  exact Fintype.card_congr (triangle10EquivSecondImage10 n)

/-- Second-cylinder counting identity $p_{\triangle_{11}}(n) = p_{T_1(T_1(\triangle_{11}))}(n)$. -/
theorem card_triangle11_eq_card_secondImage11 (n : ℕ) :
    (triangle11 n).card = (secondImage11 n).card := by
  rw [← Fintype.card_coe (triangle11 n), ← Fintype.card_coe (secondImage11 n)]
  exact Fintype.card_congr (triangle11EquivSecondImage11 n)

/-! ### Worked Example at $n = 11$ -/

private theorem coe_distinctPartsList_le_parts {n : ℕ} (p : n.Partition) :
    (distinctPartsList p : Multiset ℕ) ≤ p.parts := by
  have hnodup : (distinctPartsList p : Multiset ℕ).Nodup :=
    Multiset.coe_nodup.mpr ((pairwise_gt_distinctPartsList p).imp ne_of_gt)
  exact (Multiset.le_iff_subset hnodup).mpr fun _ hx ↦
    mem_distinctPartsList.mp (Multiset.mem_coe.mp hx)

private theorem sum_distinctPartsList_le {n : ℕ} (p : n.Partition) :
    (distinctPartsList p).sum ≤ n := by
  have hadd := congrArg Multiset.sum (tsub_add_cancel_of_le (coe_distinctPartsList_le_parts p))
  rw [Multiset.sum_add, Multiset.sum_coe, p.parts_sum] at hadd
  omega

private theorem parts_eq_of_sum_distinctPartsList_eq {n : ℕ} {p : n.Partition}
    (hsum : (distinctPartsList p).sum = n) : p.parts = ↑(distinctPartsList p) := by
  have hle := coe_distinctPartsList_le_parts p
  have hsub : (p.parts - ↑(distinctPartsList p)).sum = 0 := by
    have hadd := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
    rw [Multiset.sum_add, Multiset.sum_coe, hsum, p.parts_sum] at hadd
    omega
  have hempty : p.parts - ↑(distinctPartsList p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have hpos := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
    have hale := Multiset.le_sum_of_mem ha
    omega
  have h := tsub_add_cancel_of_le hle
  rw [hempty, zero_add] at h
  exact h.symm

private theorem distinctPartsList_eq_of_pairwise_gt {n : ℕ} {p : n.Partition} (L : List ℕ)
    (hgt : L.Pairwise (· > ·)) (hmem : ∀ a, a ∈ L ↔ a ∈ p.parts) :
    distinctPartsList p = L := by
  rw [distinctPartsList_def, show p.parts.toFinset = L.toFinset from by ext a; simp [hmem]]
  exact (List.toFinset_sort (· ≥ ·) (hgt.imp ne_of_gt)).mpr (hgt.imp le_of_lt)

private theorem extremal_of_distinctPartsList_two {n a b : ℕ} {p : n.Partition}
    (hL : distinctPartsList p = [a, b]) :
    ∃ hp2 : p.numDistinctParts = 2,
      p.largestPart = a ∧ secondLargestPart p hp2.ge = b ∧ p.smallestPart = b := by
  have hp2 : p.numDistinctParts = 2 := by rw [← length_distinctPartsList, hL]; rfl
  refine ⟨hp2, ?_, ?_, ?_⟩
  · rw [← partAt_zero_eq_largestPart p (by omega), partAt_def]
    exact List.getElem_of_eq hL (by simp [hp2])
  · rw [secondLargestPart_def, partAt_def]
    exact List.getElem_of_eq hL (by simp [hp2])
  · rw [← secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2, secondLargestPart_def,
      partAt_def]
    exact List.getElem_of_eq hL (by simp [hp2])

private theorem extremal_of_distinctPartsList_three {n a b c : ℕ} {p : n.Partition}
    (hL : distinctPartsList p = [a, b, c]) :
    ∃ hp3 : p.numDistinctParts = 3,
      p.largestPart = a ∧ secondLargestPart p (by omega) = b ∧
        partAt p ⟨2, hp3.ge⟩ = c ∧ p.smallestPart = c := by
  have hp3 : p.numDistinctParts = 3 := by rw [← length_distinctPartsList, hL]; rfl
  refine ⟨hp3, ?_, ?_, ?_, ?_⟩
  · rw [← partAt_zero_eq_largestPart p (by omega), partAt_def]
    exact List.getElem_of_eq hL (by simp [hp3])
  · rw [secondLargestPart_def, partAt_def]
    exact List.getElem_of_eq hL (by simp [hp3])
  · rw [partAt_def]
    exact List.getElem_of_eq hL (by simp [hp3])
  · rw [← partAt_last_eq_smallestPart p (by omega), partAt_def]
    exact (List.getElem_of_eq hL (i := p.numDistinctParts - 1)
      (by simp [hp3])).trans (by simp [hp3])

private theorem two_le_mem_of_mem_triangle0 {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n)
    {x : ℕ} (hx : x ∈ distinctPartsList p) : 2 ≤ x := by
  obtain ⟨hp2, hlt⟩ := mem_triangle0.mp hp0
  have h21 := secondLargestPart_lt_largestPart hp2
  have hsm : 2 ≤ p.smallestPart := by omega
  exact hsm.trans (smallestPart_le_of_mem (mem_distinctPartsList.mp hx))

private theorem triangleMap_eq_of_mem_triangle0 {n a b k : ℕ} {p q : n.Partition}
    (hp0 : p ∈ triangle0 n) (hlp : p.largestPart = a)
    (hsp : secondLargestPart p (two_le_numDistinctParts_of_mem_triangle0 hp0) = b)
    (hlm : largestMult p = k)
    (hparts : p.parts - Multiset.replicate k a + Multiset.replicate k b +
      Multiset.replicate k (a - b) = q.parts) :
    triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) = q := by
  have hle := (mem_triangle0.mp hp0).2.le
  apply Nat.Partition.ext
  rw [parts_triangleMap, triangleParts_of_le hle, hsp, hlp, hlm, hparts]

private theorem triangleMap_eq_of_mem_triangle1 {n a b k : ℕ} {p q : n.Partition}
    (hp1 : p ∈ triangle1 n) (hlp : p.largestPart = a) (hsm : p.smallestPart = b)
    (hlm : largestMult p = k)
    (hparts : p.parts - Multiset.replicate k a + Multiset.replicate k (a - b) +
      Multiset.replicate k b = q.parts) :
    triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) = q := by
  have hgt := (mem_triangle1.mp hp1).2
  apply Nat.Partition.ext
  rw [parts_triangleMap, triangleParts_of_gt hgt, hlp, hsm, hlm, hparts]

/-- Explicit characterization of $\triangle_{01}(11)$ as
`{(6, 5) × [1, 1], (5, 4, 2) × [1, 1, 1], (4, 3) × [2, 1]}`. -/
theorem triangle01_eleven :
    triangle01 11 =
      {ofSums 11 {6, 5} (by simp),
       ofSums 11 {5, 4, 2} (by simp),
       ofSums 11 {4, 4, 3} (by simp)} := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hp0 := triangle01_subset_triangle0 11 hp
    have hs := pairwise_gt_distinctPartsList p
    have hge2 : ∀ x ∈ distinctPartsList p, 2 ≤ x := fun _ hx ↦ two_le_mem_of_mem_triangle0 hp0 hx
    have hsum_le := sum_distinctPartsList_le p
    have hlen := length_distinctPartsList p
    rcases hpL : distinctPartsList p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp [hpL] at hlen
      have := two_le_numDistinctParts_of_mem_triangle0 hp0
      omega
    · simp [hpL] at hlen
      have := two_le_numDistinctParts_of_mem_triangle0 hp0
      omega
    · rw [hpL] at hs hge2 hsum_le
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, forall_eq_or_imp, List.sum_cons,
        List.sum_nil] at hs hge2 hsum_le
      obtain ⟨hp2, hlp, hsp2, _⟩ := extremal_of_distinctPartsList_two hpL
      rcases mem_triangle01_iff.mp hp with ⟨hp3, _⟩ | ⟨_, _, h2⟩
      · omega
      · rw [hlp, hsp2] at h2
        have hrem_le := coe_distinctPartsList_le_parts p
        rw [hpL] at hrem_le
        have hrem_sum : (p.parts - ↑[a, b]).sum + (a + b) = 11 := by
          have := congrArg Multiset.sum (tsub_add_cancel_of_le hrem_le)
          simpa [p.parts_sum] using this
        have hrem_mem : ∀ x ∈ p.parts - ↑[a, b], x = a ∨ x = b := fun x hx ↦ by
          have hxp : x ∈ p.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
          have hxL : x ∈ [a, b] := hpL ▸ mem_distinctPartsList.mpr hxp
          simpa using hxL
        have hab : (a = 6 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by omega
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left
          refine Nat.Partition.ext ?_
          rw [parts_eq_of_sum_distinctPartsList_eq (by rw [hpL]; rfl), hpL]
          decide
        · exfalso
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero
            (fun h0 : p.parts - ↑[5, 4] = 0 ↦ by rw [h0, Multiset.sum_zero] at hrem_sum; omega)
          have hle := Multiset.le_sum_of_mem hx
          rcases hrem_mem x hx with rfl | rfl <;> omega
        · right; right
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero
            (fun h0 : p.parts - ↑[4, 3] = 0 ↦ by rw [h0, Multiset.sum_zero] at hrem_sum; omega)
          have hx4 : x = 4 := by
            rcases hrem_mem x hx with rfl | rfl
            · rfl
            · obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hx
              rw [hm, Multiset.sum_cons] at hrem_sum
              obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero
                (fun h0 : m = 0 ↦ by rw [h0, Multiset.sum_zero] at hrem_sum; omega)
              have hyle := Multiset.le_sum_of_mem hy
              rcases hrem_mem y (by rw [hm]; exact Multiset.mem_cons_of_mem hy) with rfl | rfl <;>
                omega
          obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hx
          rw [hx4] at hm
          have hm0 : m = 0 := by
            rw [hm, Multiset.sum_cons] at hrem_sum
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro y hy
            have hyle := Multiset.le_sum_of_mem hy
            rcases hrem_mem y (by rw [hm]; exact Multiset.mem_cons_of_mem hy) with rfl | rfl <;>
              omega
          have hparts : p.parts = {4} + ↑[4, 3] := by
            rw [← tsub_add_cancel_of_le hrem_le, hm, hm0]; rfl
          refine Nat.Partition.ext ?_
          rw [hparts]
          decide
    · rw [hpL] at hs hge2 hsum_le
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, List.sum_cons,
        List.sum_nil] at hs hge2 hsum_le
      obtain ⟨hp3, hlp, hsp2, hp2_at, hsm⟩ := extremal_of_distinctPartsList_three hpL
      rcases mem_triangle01_iff.mp hp with ⟨_, hlt0, hlt1⟩ | ⟨hm2, _⟩
      · rw [hlp, hsp2, hsm] at hlt0
        rw [hlp, hsp2, hp2_at] at hlt1
        obtain ⟨rfl, rfl, rfl⟩ : a = 5 ∧ b = 4 ∧ c = 2 := by omega
        right; left
        refine Nat.Partition.ext ?_
        rw [parts_eq_of_sum_distinctPartsList_eq (by rw [hpL]; rfl), hpL]
        decide
      · omega
    · rw [hpL] at hs hge2 hsum_le
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.sum_cons]
        at hs hge2 hsum_le
      omega
  · rintro (rfl | rfl | rfl)
    · have hL : distinctPartsList (ofSums 11 {6, 5} (by simp)) = [6, 5] :=
        distinctPartsList_eq_of_pairwise_gt [6, 5] (by decide) (by intro a; simp; omega)
      obtain ⟨hp2, hlp, hsp2, _⟩ := extremal_of_distinctPartsList_two hL
      exact mem_triangle01_iff.mpr (Or.inr ⟨hp2, by omega, by omega⟩)
    · have hL : distinctPartsList (ofSums 11 {5, 4, 2} (by simp)) = [5, 4, 2] :=
        distinctPartsList_eq_of_pairwise_gt [5, 4, 2] (by decide) (by intro a; simp; omega)
      obtain ⟨hp3, hlp, hsp2, hp2_at, hsm⟩ := extremal_of_distinctPartsList_three hL
      exact mem_triangle01_iff.mpr (Or.inl ⟨hp3.ge, by omega, by omega⟩)
    · have hL : distinctPartsList (ofSums 11 {4, 4, 3} (by simp)) = [4, 3] :=
        distinctPartsList_eq_of_pairwise_gt [4, 3] (by decide) (by intro a; simp; omega)
      obtain ⟨hp2, hlp, hsp2, _⟩ := extremal_of_distinctPartsList_two hL
      exact mem_triangle01_iff.mpr (Or.inr ⟨hp2, by omega, by omega⟩)

/-- Explicit evaluation of $T_0(\triangle_{01}(11)) = \mathrm{firstImage01}(11)$ as
`{(5, 1) × [2, 1], (4, 2, 1) × [2, 1, 1], (3, 1) × [3, 2]}`. -/
theorem firstImage01_eleven :
    firstImage01 11 =
      {ofSums 11 {5, 5, 1} (by simp),
       ofSums 11 {4, 4, 2, 1} (by simp),
       ofSums 11 {3, 3, 3, 1, 1} (by simp)} := by
  rw [← triangle0Image_triangle01]
  let p₁ := ofSums 11 {6, 5} (by simp)
  let p₂ := ofSums 11 {5, 4, 2} (by simp)
  let p₃ := ofSums 11 {4, 4, 3} (by simp)
  have hmem : p₁ ∈ triangle01 11 ∧ p₂ ∈ triangle01 11 ∧ p₃ ∈ triangle01 11 := by
    rw [triangle01_eleven]; simp [p₁, p₂, p₃]
  have hp1_0 := triangle01_subset_triangle0 11 hmem.1
  have hp2_0 := triangle01_subset_triangle0 11 hmem.2.1
  have hp3_0 := triangle01_subset_triangle0 11 hmem.2.2
  obtain ⟨_, hlp1, hsp1, _⟩ := extremal_of_distinctPartsList_two (p := p₁)
    (distinctPartsList_eq_of_pairwise_gt [6, 5] (by decide) (by intro a; simp [p₁]; omega))
  obtain ⟨_, hlp2, hsp2, _, _⟩ := extremal_of_distinctPartsList_three (p := p₂)
    (distinctPartsList_eq_of_pairwise_gt [5, 4, 2] (by decide) (by intro a; simp [p₂]; omega))
  obtain ⟨_, hlp3, hsp3, _⟩ := extremal_of_distinctPartsList_two (p := p₃)
    (distinctPartsList_eq_of_pairwise_gt [4, 3] (by decide) (by intro a; simp [p₃]; omega))
  have hT1 := triangleMap_eq_of_mem_triangle0 (q := ofSums 11 {5, 5, 1} (by simp))
    hp1_0 hlp1 hsp1 (k := 1) (by rw [largestMult_def, hlp1]; decide) (by decide)
  have hT2 := triangleMap_eq_of_mem_triangle0 (q := ofSums 11 {4, 4, 2, 1} (by simp))
    hp2_0 hlp2 hsp2 (k := 1) (by rw [largestMult_def, hlp2]; decide) (by decide)
  have hT3 := triangleMap_eq_of_mem_triangle0 (q := ofSums 11 {3, 3, 3, 1, 1} (by simp))
    hp3_0 hlp3 hsp3 (k := 2) (by rw [largestMult_def, hlp3]; decide) (by decide)
  ext q
  rw [mem_triangle0Image, triangle01_eleven]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨p, h, _, hT⟩ ↦ by
      rcases h with rfl | rfl | rfl
      · exact Or.inl (hT.symm.trans hT1)
      · exact Or.inr (Or.inl (hT.symm.trans hT2))
      · exact Or.inr (Or.inr (hT.symm.trans hT3)),
    fun h ↦ by
      rcases h with rfl | rfl | rfl
      · exact ⟨p₁, Or.inl rfl, hp1_0, hT1⟩
      · exact ⟨p₂, Or.inr (Or.inl rfl), hp2_0, hT2⟩
      · exact ⟨p₃, Or.inr (Or.inr rfl), hp3_0, hT3⟩⟩

/-- Explicit evaluation of $T_1(T_0(\triangle_{01}(11))) = \mathrm{secondImage01}(11)$ as
`{(4, 1) × [2, 3], (3, 2, 1) × [2, 1, 3], (2, 1) × [3, 5]}`. -/
theorem secondImage01_eleven :
    secondImage01 11 =
      {ofSums 11 {4, 4, 1, 1, 1} (by simp),
       ofSums 11 {3, 3, 2, 1, 1, 1} (by simp),
       ofSums 11 {2, 2, 2, 1, 1, 1, 1, 1} (by simp)} := by
  rw [← triangle1Image_firstImage01]
  let q₁ := ofSums 11 {5, 5, 1} (by simp)
  let q₂ := ofSums 11 {4, 4, 2, 1} (by simp)
  let q₃ := ofSums 11 {3, 3, 3, 1, 1} (by simp)
  have hmem : q₁ ∈ firstImage01 11 ∧ q₂ ∈ firstImage01 11 ∧ q₃ ∈ firstImage01 11 := by
    rw [firstImage01_eleven]; simp [q₁, q₂, q₃]
  have hq1_1 := firstImage01_subset_triangle1 11 hmem.1
  have hq2_1 := firstImage01_subset_triangle1 11 hmem.2.1
  have hq3_1 := firstImage01_subset_triangle1 11 hmem.2.2
  obtain ⟨_, hlp1, _, hsm1⟩ := extremal_of_distinctPartsList_two (p := q₁)
    (distinctPartsList_eq_of_pairwise_gt [5, 1] (by decide) (by intro a; simp [q₁]; omega))
  obtain ⟨_, hlp2, _, _, hsm2⟩ := extremal_of_distinctPartsList_three (p := q₂)
    (distinctPartsList_eq_of_pairwise_gt [4, 2, 1] (by decide) (by intro a; simp [q₂]; omega))
  obtain ⟨_, hlp3, _, hsm3⟩ := extremal_of_distinctPartsList_two (p := q₃)
    (distinctPartsList_eq_of_pairwise_gt [3, 1] (by decide) (by intro a; simp [q₃]; omega))
  have hT1 := triangleMap_eq_of_mem_triangle1 (q := ofSums 11 {4, 4, 1, 1, 1} (by simp))
    hq1_1 hlp1 hsm1 (k := 2) (by rw [largestMult_def, hlp1]; decide) (by decide)
  have hT2 := triangleMap_eq_of_mem_triangle1 (q := ofSums 11 {3, 3, 2, 1, 1, 1} (by simp))
    hq2_1 hlp2 hsm2 (k := 2) (by rw [largestMult_def, hlp2]; decide) (by decide)
  have hT3 := triangleMap_eq_of_mem_triangle1 (q := ofSums 11 {2, 2, 2, 1, 1, 1, 1, 1} (by simp))
    hq3_1 hlp3 hsm3 (k := 3) (by rw [largestMult_def, hlp3]; decide) (by decide)
  ext r
  rw [mem_triangle1Image, firstImage01_eleven]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨q, h, _, hT⟩ ↦ by
      rcases h with rfl | rfl | rfl
      · exact Or.inl (hT.symm.trans hT1)
      · exact Or.inr (Or.inl (hT.symm.trans hT2))
      · exact Or.inr (Or.inr (hT.symm.trans hT3)),
    fun h ↦ by
      rcases h with rfl | rfl | rfl
      · exact ⟨q₁, Or.inl rfl, hq1_1, hT1⟩
      · exact ⟨q₂, Or.inr (Or.inl rfl), hq2_1, hT2⟩
      · exact ⟨q₃, Or.inr (Or.inr rfl), hq3_1, hT3⟩⟩

/-- At `n = 11`, the cylinder $\triangle_{01}(11)$ has exactly `3` partitions:
`(6, 5) × [1, 1]`, `(5, 4, 2) × [1, 1, 1]`, and `(4, 3) × [2, 1]`. -/
theorem card_triangle01_eleven : (triangle01 11).card = 3 := by
  rw [triangle01_eleven, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · intro h
    have := congrArg (fun x : (11 : ℕ).Partition ↦ x.parts.count 5) (Finset.mem_singleton.mp h)
    exact absurd this (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;>
      have := congrArg (fun x : (11 : ℕ).Partition ↦ x.parts.count 6) h <;>
      exact absurd this (by decide)

/-- At `n = 11`, the first cylinder image $T_0(\triangle_{01}(11)) = \mathrm{firstImage01}(11)$ has
exactly `3` partitions. -/
theorem card_firstImage01_eleven : (firstImage01 11).card = 3 := by
  rw [← card_triangle01_eq_card_firstImage01, card_triangle01_eleven]

/-- At `n = 11`, the second cylinder image
$T_1(T_0(\triangle_{01}(11))) = \mathrm{secondImage01}(11)$ has exactly `3` partitions. -/
theorem card_secondImage01_eleven : (secondImage01 11).card = 3 := by
  rw [← card_triangle01_eq_card_secondImage01, card_triangle01_eleven]

end Papers.arxiv_2212_02369
