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

public import Papers.arxiv_2212_02369.CylinderIdentities

/-!
# Extending Oddness of Parts via the Slow Triangle Map and Source Discrepancy Witnesses

Extended odd-partition finsets $\mathcal{F}_0(n)$ and $\mathcal{F}_1(n)$, their Section 5
dimension-two and dimension-at-least-three characterizations, emptiness of
$\mathcal{O}(n) \cap \triangle_D(n)$, the dimension-one odd-divisor bijection for
$\mathcal{O}(n) \cap \mathcal{P}_1(n)$, the branch bijections
$T_0 : \mathcal{O}(n) \cap \triangle_0(n) \simeq \mathcal{F}_0(n)$ and
$T_1 : \mathcal{O}(n) \cap \triangle_1(n) \simeq \mathcal{F}_1(n)$, the resulting odd-partition
counting theorem, and compiling disproof witnesses (plus the literal parts-sum companion) for the
source discrepancies in Sections 3.2, 4.2, and 5.

## Main declarations

- **Extended oddness finsets and Section 5 characterizations**: `extOdd0`,
  `extOdd1`, `mem_extOdd0`, `mem_extOdd1`,
  `extOdd0_subset_imageM0`, `extOdd1_subset_imageM1`,
  `disjoint_extOdd0_extOdd1`, `mem_odds_of_eq_two`,
  `mem_extOdd0_of_eq_two`, `mem_extOdd0_of_three_le`,
  `odd_secondLargestPart_of_mem_extOdd0_of_three_le`,
  `mem_extOdd1_of_eq_two`, `mem_extOdd1_of_three_le`,
  `eight_le_of_mem_extOdd0`, `four_le_of_mem_extOdd1`,
  `extOdd0_zero` (`one`, `two`, `three`),
  `extOdd1_zero` (`one`, `two`, `three`).
- **Empty diagonal and dimension-one odd-divisor bijection**:
  `odds_inter_triangleD_eq_empty`, `oddDivisorPartition`,
  `oddsInterDimOneEquivOddDivisors`,
  `card_odds_inter_distinctPartSizes_one`,
  `odds_dim_one_three_mul_erratum`.
- **Branch bijections and odd-partition counting theorem**:
  `mem_odds_iff_triangleMap_mem_extOdd0`, `triangleInv0_mem_odds`,
  `triangle0Image_odds_inter_triangle0`,
  `oddsInterTriangle0EquivExtOdd0`,
  `card_odds_inter_triangle0_eq_card_extOdd0`,
  `mem_odds_iff_triangleMap_mem_extOdd1`, `triangleInv1_mem_odds`,
  `triangle1Image_odds_inter_triangle1`,
  `oddsInterTriangle1EquivExtOdd1`,
  `card_odds_inter_triangle1_eq_card_extOdd1`,
  `card_odds_eq_oddDivisors_add_extOdd`,
  `card_distincts_eq_oddDivisors_add_extOdd`,
  `odd_extensions_fifteen_witness`.
- **Literal parts-sum companion and Errata disproof witnesses**:
  `part_sum_eq_of_mem_triangleD_of_triangleMap_eq`,
  `not_endpoint_mult_eq_of_mem_triangleD_dim_two`,
  `firstcylinder_prose_erratum_eight`,
  `firstcylinder_prose_erratum_eleven`,
  `secondImage10_unrestricted_erratum_five`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`:
- Section 4.4 (, lines 885–938): `extOdd0`, `extOdd1`,
  `odds_inter_triangleD_eq_empty`, `oddsInterDimOneEquivOddDivisors`,
  `card_odds_inter_distinctPartSizes_one`, `triangle0Image_odds_inter_triangle0`,
  `oddsInterTriangle0EquivExtOdd0`, `card_odds_inter_triangle0_eq_card_extOdd0`,
  `triangle1Image_odds_inter_triangle1`, `oddsInterTriangle1EquivExtOdd1`,
  `card_odds_inter_triangle1_eq_card_extOdd1`, `card_odds_eq_oddDivisors_add_extOdd`,
  `card_distincts_eq_oddDivisors_add_extOdd`, `odd_extensions_fifteen_witness`.
- Section 5 (, lines 1011–1023): `mem_odds_of_eq_two`, `mem_extOdd0_of_eq_two`,
  `mem_extOdd0_of_three_le`, `odd_secondLargestPart_of_mem_extOdd0_of_three_le`,
  `mem_extOdd1_of_eq_two`, `mem_extOdd1_of_three_le`, `odds_dim_one_three_mul_erratum`.
- Section 3.2 (, lines 326–332) and Section 4.2 (,
  lines 532, 539, 576): `part_sum_eq_of_mem_triangleD_of_triangleMap_eq`,
  `not_endpoint_mult_eq_of_mem_triangleD_dim_two`, `firstcylinder_prose_erratum_eight`,
  `firstcylinder_prose_erratum_eleven`, `secondImage10_unrestricted_erratum_five`.

## Formalization Notes

1. **Section 5 line 1022**: writes
   $\mathcal{O} \cap \mathcal{P}_1 = \{(3n) \times [k] : n, k = 1, 2, 3, \ldots\}$ instead of odd
   part sizes $\{(2n - 1) \times [k]\}$; `(6) × [1]` (`n = 2, k = 1`) has dimension `1` and even
   part `6`, while `(1) × [3] ∈ odds 3 ∩ distinctPartSizes 3 1` has `largestPart = 1` not divisible
   by `3` (`odds_dim_one_three_mul_erratum`). Table line 1013 (`dim ≥ 3`) prints $\lambda_2$ even
   for $\lambda_m$ even (`odd_secondLargestPart_of_mem_extOdd0_of_three_le`), and lines 1013–1015
   omit $k_1 > k_m$ and $k_1 < k_m$.
2. **Section 3.2 (, lines 326–332)**: prints $\lambda_1 + \lambda_2 = \mu_1 +
   \mu_2$ and $\lambda_1 + \lambda_m = \mu_1 + \mu_m$ (true for all $m \ge 2$ via
   `part_sum_eq_of_mem_triangleD_of_triangleMap_eq`) for $k_1 + k_2 = l_1 + l_2$ and $k_1 + k_m =
   l_1 + l_m$, which fail at $m = 2$ on `(4, 2) × [1, 3]` and `(4, 2) × [2, 1]` in `triangleD 10`
   (`not_endpoint_mult_eq_of_mem_triangleD_dim_two`).
3. **Section 4.2 ((1)–(2), lines 532, 539)**: the English prose states only
   the $m \ge 3$ cylinder inequality on the left while keeping all of $\triangle_j \cap M_0$ on the
   right, failing at $n = 8$ (`0 ≠ 1`, `firstcylinder_prose_erratum_eight`) and $n = 11$ (`1 ≠ 3`,
   `firstcylinder_prose_erratum_eleven`).
4. **Section 4.2 second-iterate proposition (3) (`line 576`)**: writes $\lambda \in \mathcal{P}$
   instead of $\lambda \in \mathcal{P}_{\geq 3}$; at $n = 5$, `(2, 1) × [2, 1]` satisfies
   $k_2 < k_1 = k_{m-1}$ while `secondImage10 5 = ∅` (`secondImage10_unrestricted_erratum_five`).
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Private Arithmetic and Small-Partition Construction Helpers -/

private theorem even_sub_of_odd_of_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) (hle : b ≤ a) :
    Even (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, by omega⟩

private theorem odd_of_even_sub_of_odd {a b : ℕ} (hsub : Even (a - b)) (hb : Odd b)
    (hle : b ≤ a) : Odd a := by
  rw [← Nat.sub_add_cancel hle]; exact hsub.add_odd hb

private theorem extremal_sum_le_of_two_le {n : ℕ} {p : n.Partition}
    (hp : 2 ≤ p.numDistinctParts) :
    largestMult p * p.largestPart + smallestMult p * p.smallestPart ≤ n := by
  have hsum := congrArg Multiset.sum (parts_split_zero_last hp)
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
    Multiset.sum_replicate, smul_eq_mul, smul_eq_mul] at hsum
  omega

private theorem top_three_parts_sum_le {n : ℕ} {p : n.Partition}
    (hp3 : 3 ≤ p.numDistinctParts) :
    p.largestPart + secondLargestPart p (by omega) + partAt p ⟨2, hp3⟩ ≤ n := by
  have hn := pos_of_two_le_numDistinctParts (by omega : 2 ≤ p.numDistinctParts)
  have hdot := sum_multAt_mul_partAt p
  rw [sum_fin_split_zero_one (by omega : 2 ≤ p.numDistinctParts),
    partAt_zero_eq_largestPart p (by omega), multAt_zero_eq_largestMult p (by omega)] at hdot
  have hmid : multAt p ⟨2, hp3⟩ * partAt p ⟨2, hp3⟩ ≤
      ∑ j : Fin (p.numDistinctParts - 2),
        multAt p ⟨j.1 + 2, by omega⟩ * partAt p ⟨j.1 + 2, by omega⟩ := by
    simpa using Finset.single_le_sum
      (f := fun j : Fin (p.numDistinctParts - 2) ↦
        multAt p ⟨j.1 + 2, by omega⟩ * partAt p ⟨j.1 + 2, by omega⟩)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
  have h1 := Nat.le_mul_of_pos_left p.largestPart (largestMult_pos hn p)
  have h2 := Nat.le_mul_of_pos_left (secondLargestPart p (by omega))
    (secondLargestMult_pos (p := p) (by omega))
  have h3 := Nat.le_mul_of_pos_left (partAt p ⟨2, hp3⟩) (multAt_pos p ⟨2, hp3⟩)
  rw [← secondLargestPart_def p (by omega), ← secondLargestMult_def p (by omega)] at hdot
  omega

private def twoVec (a b : ℕ) : Fin 2 → ℕ := fun i ↦ if i.1 = 0 then a else b

private def threeVec (a b c : ℕ) : Fin 3 → ℕ :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c

private theorem strictAnti_twoVec {a b : ℕ} (hba : b < a) : StrictAnti (twoVec a b) :=
  fun i j hij ↦ by
    have hi0 : i.1 = 0 := by change i.1 < j.1 at hij; omega
    have hj1 : j.1 ≠ 0 := by change i.1 < j.1 at hij; omega
    simp [twoVec, hi0, hj1, hba]

private theorem strictAnti_threeVec {a b c : ℕ} (hba : b < a) (hcb : c < b) :
    StrictAnti (threeVec a b c) :=
  fun i j hij ↦ by
    change i.1 < j.1 at hij
    have hi := i.isLt; have hj := j.isLt
    rcases (show (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 2) by omega) with
      ⟨hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj'⟩ <;> simp [threeVec, hi', hj'] <;> omega

private theorem exists_twoParts {n a b k₁ k₂ : ℕ}
    (h : b < a ∧ 0 < b ∧ 0 < k₁ ∧ 0 < k₂ ∧ k₁ * a + k₂ * b = n) :
    ∃ (p : n.Partition) (hp2 : p.numDistinctParts = 2),
      p.parts = Multiset.replicate k₁ a + Multiset.replicate k₂ b ∧
      p.largestPart = a ∧ secondLargestPart p hp2.ge = b ∧ p.smallestPart = b ∧
      largestMult p = k₁ ∧ secondLargestMult p hp2.ge = k₂ ∧
      smallestMult p = k₂ ∧ penultimateMult p hp2.ge = k₁ := by
  obtain ⟨hba, hb, hk₁, hk₂, hsum⟩ := h
  have hA := strictAnti_twoVec hba
  have hpv : ∀ i : Fin 2, 0 < twoVec a b i := fun i ↦ by dsimp [twoVec]; split_ifs <;> omega
  have hmv : ∀ i : Fin 2, 0 < twoVec k₁ k₂ i := fun i ↦ by dsimp [twoVec]; split_ifs <;> omega
  let p : n.Partition := ofPartMult (twoVec a b) (twoVec k₁ k₂) hA hpv hmv
    (by rw [Fin.sum_univ_two]; exact hsum)
  have hp_parts : p.parts = ∑ i : Fin 2, Multiset.replicate (twoVec k₁ k₂ i) (twoVec a b i) := rfl
  have hp2 : p.numDistinctParts = 2 := numDistinctParts_eq_of_parts_sum _ _ hA hmv hp_parts
  exact ⟨p, hp2, by rw [hp_parts, Fin.sum_univ_two]; rfl,
    largestPart_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    secondLargestPart_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    smallestPart_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    largestMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    secondLargestMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    smallestMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    penultimateMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts⟩

private theorem exists_threeParts {n a b c k₁ k₂ k₃ : ℕ}
    (h : b < a ∧ c < b ∧ 0 < c ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ k₁ * a + k₂ * b + k₃ * c = n) :
    ∃ (p : n.Partition) (hp3 : p.numDistinctParts = 3),
      p.parts = Multiset.replicate k₁ a + Multiset.replicate k₂ b + Multiset.replicate k₃ c ∧
      p.largestPart = a ∧ secondLargestPart p (by omega) = b ∧ p.smallestPart = c ∧
      largestMult p = k₁ ∧ secondLargestMult p (by omega) = k₂ ∧ smallestMult p = k₃ ∧
      (∀ i : Fin p.numDistinctParts, partAt p i = threeVec a b c (Fin.cast hp3 i)) := by
  obtain ⟨hba, hcb, hc, hk₁, hk₂, hk₃, hsum⟩ := h
  have hA := strictAnti_threeVec hba hcb
  have hpv : ∀ i : Fin 3, 0 < threeVec a b c i := fun i ↦ by dsimp [threeVec]; split_ifs <;> omega
  have hmv : ∀ i : Fin 3, 0 < threeVec k₁ k₂ k₃ i := fun i ↦ by
    dsimp [threeVec]; split_ifs <;> omega
  let p : n.Partition := ofPartMult (threeVec a b c) (threeVec k₁ k₂ k₃) hA hpv hmv
    (by rw [Fin.sum_univ_three]; exact hsum)
  have hp_parts :
      p.parts = ∑ i : Fin 3, Multiset.replicate (threeVec k₁ k₂ k₃ i) (threeVec a b c i) := rfl
  have hp3 : p.numDistinctParts = 3 := numDistinctParts_eq_of_parts_sum _ _ hA hmv hp_parts
  exact ⟨p, hp3, by rw [hp_parts, Fin.sum_univ_three]; rfl,
    largestPart_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    secondLargestPart_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    smallestPart_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    largestMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    secondLargestMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    smallestMult_eq_of_parts_sum _ _ (by omega) hA hmv hp_parts,
    partAt_eq_of_parts_sum _ _ hA hmv hp_parts⟩

/-! ### Extended Oddness Finsets $\mathcal{F}_0(n)$ and $\mathcal{F}_1(n)$ -/

/-- The finset $\mathcal{F}_0(n)$ of partitions of `n` having at least two distinct part sizes,
even smallest part, all strictly larger distinct parts odd, and `smallestMult < largestMult`. -/
@[expose] def extOdd0 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    Even p.smallestPart ∧
      (∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → Odd (partAt p i)) ∧
      smallestMult p < largestMult p

/-- Definitional unfolding of `extOdd0`. -/
theorem extOdd0_def (n : ℕ) :
    extOdd0 n = (distinctPartSizesGe n 2).filter fun p ↦
      Even p.smallestPart ∧
        (∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → Odd (partAt p i)) ∧
        smallestMult p < largestMult p := rfl

@[simp, grind =]
theorem mem_extOdd0 {n : ℕ} {p : n.Partition} :
    p ∈ extOdd0 n ↔
      2 ≤ p.numDistinctParts ∧ Even p.smallestPart ∧
        (∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → Odd (partAt p i)) ∧
        smallestMult p < largestMult p := by simp [extOdd0_def]

/-- Every partition in `extOdd0 n` has at least two distinct part sizes. -/
theorem two_le_numDistinctParts_of_mem_extOdd0 {n : ℕ} {p : n.Partition} (hp : p ∈ extOdd0 n) :
    2 ≤ p.numDistinctParts := (mem_extOdd0.mp hp).1

/-- `extOdd0 n` is contained in `imageM0 n`. -/
theorem extOdd0_subset_imageM0 (n : ℕ) : extOdd0 n ⊆ imageM0 n := fun _ hp ↦
  mem_imageM0.mpr (mem_extOdd0.mp hp).2.2.2

/-- The finset $\mathcal{F}_1(n)$ of partitions of `n` having at least two distinct part sizes,
even largest part, all strictly smaller distinct parts odd, and `largestMult < smallestMult`. -/
@[expose] def extOdd1 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    Even p.largestPart ∧
      (∀ i : Fin p.numDistinctParts, 0 < i.1 → Odd (partAt p i)) ∧
      largestMult p < smallestMult p

/-- Definitional unfolding of `extOdd1`. -/
theorem extOdd1_def (n : ℕ) :
    extOdd1 n = (distinctPartSizesGe n 2).filter fun p ↦
      Even p.largestPart ∧
        (∀ i : Fin p.numDistinctParts, 0 < i.1 → Odd (partAt p i)) ∧
        largestMult p < smallestMult p := rfl

@[simp, grind =]
theorem mem_extOdd1 {n : ℕ} {p : n.Partition} :
    p ∈ extOdd1 n ↔
      2 ≤ p.numDistinctParts ∧ Even p.largestPart ∧
        (∀ i : Fin p.numDistinctParts, 0 < i.1 → Odd (partAt p i)) ∧
        largestMult p < smallestMult p := by simp [extOdd1_def]

/-- Every partition in `extOdd1 n` has at least two distinct part sizes. -/
theorem two_le_numDistinctParts_of_mem_extOdd1 {n : ℕ} {p : n.Partition} (hp : p ∈ extOdd1 n) :
    2 ≤ p.numDistinctParts := (mem_extOdd1.mp hp).1

/-- `extOdd1 n` is contained in `imageM1 n`. -/
theorem extOdd1_subset_imageM1 (n : ℕ) : extOdd1 n ⊆ imageM1 n := fun _ hp ↦
  mem_imageM1.mpr (mem_extOdd1.mp hp).2.2.2

/-- `extOdd0 n` and `extOdd1 n` are disjoint for every `n`. -/
theorem disjoint_extOdd0_extOdd1 (n : ℕ) : Disjoint (extOdd0 n) (extOdd1 n) :=
  Disjoint.mono (extOdd0_subset_imageM0 n) (extOdd1_subset_imageM1 n) (disjoint_imageM0_imageM1 n)

/-! ### Section 5 Dimension Splits and Small-$n$ Vanishing -/

/-- For a partition `p` with `p.numDistinctParts = 2`, `p` lies in `odds n` if and only if both
`p.largestPart` and `p.smallestPart` are odd. -/
theorem mem_odds_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ odds n ↔ Odd p.largestPart ∧ Odd p.smallestPart := by
  rw [mem_odds_iff_forall_odd_partAt]
  refine ⟨fun h ↦ ⟨partAt_zero_eq_largestPart p (by omega) ▸ h ⟨0, by omega⟩,
    partAt_last_eq_smallestPart p (by omega) ▸ h ⟨p.numDistinctParts - 1, by omega⟩⟩, ?_⟩
  rintro ⟨hl, hs⟩ i
  have hi := i.isLt
  rcases (show i.1 = 0 ∨ i.1 = p.numDistinctParts - 1 by omega) with h0 | h1
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, partAt_zero_eq_largestPart p (by omega)]; exact hl
  · rw [show i = ⟨p.numDistinctParts - 1, by omega⟩ from Fin.ext h1,
      partAt_last_eq_smallestPart p (by omega)]; exact hs

/-- For a partition `p` with `p.numDistinctParts = 2`, `p` lies in `extOdd0 n` if and only if
`Odd p.largestPart`, `Even p.smallestPart`, and `p.smallestMult < p.largestMult`. -/
theorem mem_extOdd0_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ extOdd0 n ↔
      Odd p.largestPart ∧ Even p.smallestPart ∧ smallestMult p < largestMult p := by
  rw [mem_extOdd0]
  refine ⟨fun ⟨_, heven, hodd, hmult⟩ ↦
    ⟨partAt_zero_eq_largestPart p (by omega) ▸ hodd ⟨0, by omega⟩ (by dsimp; omega), heven, hmult⟩,
    fun ⟨hodd, heven, hmult⟩ ↦ ⟨hp2.ge, heven, fun i hi ↦ ?_, hmult⟩⟩
  rw [show i = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
    partAt_zero_eq_largestPart p (by omega)]; exact hodd

/-- For a partition `p` with `3 ≤ p.numDistinctParts`, `p` lies in `extOdd0 n` if and only if
`Even p.smallestPart`, all non-smallest distinct parts are odd, and
`p.smallestMult < p.largestMult`. -/
theorem mem_extOdd0_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ extOdd0 n ↔
      Even p.smallestPart ∧
        (∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → Odd (partAt p i)) ∧
        smallestMult p < largestMult p := by
  rw [mem_extOdd0, and_iff_right (by omega : 2 ≤ p.numDistinctParts)]

/-- In dimension `3 ≤ p.numDistinctParts`, every partition `p ∈ extOdd0 n` has odd second largest
part `λ₂`. -/
theorem odd_secondLargestPart_of_mem_extOdd0_of_three_le {n : ℕ} {p : n.Partition}
    (hp : p ∈ extOdd0 n) (hp3 : 3 ≤ p.numDistinctParts) :
    Odd (secondLargestPart p (by omega)) := by
  rw [secondLargestPart_def]; exact (mem_extOdd0.mp hp).2.2.1 ⟨1, by omega⟩ (by dsimp; omega)

/-- For a partition `p` with `p.numDistinctParts = 2`, `p` lies in `extOdd1 n` if and only if
`Even p.largestPart`, `Odd p.smallestPart`, and `p.largestMult < p.smallestMult`. -/
theorem mem_extOdd1_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ extOdd1 n ↔
      Even p.largestPart ∧ Odd p.smallestPart ∧ largestMult p < smallestMult p := by
  rw [mem_extOdd1]
  refine ⟨fun ⟨_, heven, hodd, hmult⟩ ↦ ⟨heven,
    partAt_last_eq_smallestPart p (by omega) ▸
      hodd ⟨p.numDistinctParts - 1, by omega⟩ (by dsimp; omega), hmult⟩,
    fun ⟨heven, hodd, hmult⟩ ↦ ⟨hp2.ge, heven, fun i hi ↦ ?_, hmult⟩⟩
  rw [show i = ⟨p.numDistinctParts - 1, by omega⟩ from
      Fin.ext (by have := i.isLt; dsimp; omega),
    partAt_last_eq_smallestPart p (by omega)]; exact hodd

/-- For a partition `p` with `3 ≤ p.numDistinctParts`, `p` lies in `extOdd1 n` if and only if
`Even p.largestPart`, all non-largest distinct parts are odd, and
`p.largestMult < p.smallestMult`. -/
theorem mem_extOdd1_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ extOdd1 n ↔
      Even p.largestPart ∧
        (∀ i : Fin p.numDistinctParts, 0 < i.1 → Odd (partAt p i)) ∧
        largestMult p < smallestMult p := by
  rw [mem_extOdd1, and_iff_right (by omega : 2 ≤ p.numDistinctParts)]

/-- Every partition in `extOdd0 n` has size `8 ≤ n` (attained at `(3, 2) × [2, 1]`). -/
theorem eight_le_of_mem_extOdd0 {n : ℕ} {p : n.Partition} (hp : p ∈ extOdd0 n) : 8 ≤ n := by
  obtain ⟨hp2, ⟨k, hk⟩, _, hmult⟩ := mem_extOdd0.mp hp
  have hn := pos_of_two_le_numDistinctParts hp2
  have := smallestPart_pos hn p; have := smallestMult_pos hn p
  have := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
  have := extremal_sum_le_of_two_le hp2
  have : 2 ≤ p.smallestPart := by omega
  have : 3 ≤ p.largestPart := by omega
  have : 2 ≤ largestMult p := by omega
  nlinarith

/-- Every partition in `extOdd1 n` has size `4 ≤ n` (attained at `(2, 1) × [1, 2]`). -/
theorem four_le_of_mem_extOdd1 {n : ℕ} {p : n.Partition} (hp : p ∈ extOdd1 n) : 4 ≤ n := by
  obtain ⟨hp2, _, _, hmult⟩ := mem_extOdd1.mp hp
  have hn := pos_of_two_le_numDistinctParts hp2
  have := smallestPart_pos hn p; have := largestMult_pos hn p
  have := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
  have := extremal_sum_le_of_two_le hp2
  have : 2 ≤ p.largestPart := by omega
  have : 2 ≤ smallestMult p := by omega
  nlinarith

private theorem extOdd0_eq_empty_of_lt_eight {n : ℕ} (hn : n < 8) : extOdd0 n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ (eight_le_of_mem_extOdd0 hp).not_gt hn

private theorem extOdd1_eq_empty_of_lt_four {n : ℕ} (hn : n < 4) : extOdd1 n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ (four_le_of_mem_extOdd1 hp).not_gt hn

@[simp] theorem extOdd0_zero : extOdd0 0 = ∅ := extOdd0_eq_empty_of_lt_eight (by omega)
@[simp] theorem extOdd0_one : extOdd0 1 = ∅ := extOdd0_eq_empty_of_lt_eight (by omega)
@[simp] theorem extOdd0_two : extOdd0 2 = ∅ := extOdd0_eq_empty_of_lt_eight (by omega)
@[simp] theorem extOdd0_three : extOdd0 3 = ∅ := extOdd0_eq_empty_of_lt_eight (by omega)

@[simp] theorem extOdd1_zero : extOdd1 0 = ∅ := extOdd1_eq_empty_of_lt_four (by omega)
@[simp] theorem extOdd1_one : extOdd1 1 = ∅ := extOdd1_eq_empty_of_lt_four (by omega)
@[simp] theorem extOdd1_two : extOdd1 2 = ∅ := extOdd1_eq_empty_of_lt_four (by omega)
@[simp] theorem extOdd1_three : extOdd1 3 = ∅ := extOdd1_eq_empty_of_lt_four (by omega)

/-! ### Empty Diagonal, Odd Divisors, and Dimension-One Odd Partitions -/

/-- No partition of `n` into odd parts lies on the diagonal $\triangle_D(n)$, since the sum of two
odd parts `λ₂ + λ_m` is even and cannot equal the odd part `λ₁`. -/
theorem odds_inter_triangleD_eq_empty (n : ℕ) : odds n ∩ triangleD n = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨hodd, hD⟩ := Finset.mem_inter.mp hp
  obtain ⟨hp2, heq⟩ := mem_triangleD.mp hD
  have hodd_at := mem_odds_iff_forall_odd_partAt.mp hodd
  have h1 : Odd p.largestPart := partAt_zero_eq_largestPart p (by omega) ▸ hodd_at ⟨0, by omega⟩
  have h2 : Odd (secondLargestPart p hp2) := secondLargestPart_def p hp2 ▸ hodd_at ⟨1, hp2⟩
  have hm : Odd p.smallestPart :=
    partAt_last_eq_smallestPart p (by omega) ▸ hodd_at ⟨p.numDistinctParts - 1, by omega⟩
  exact Nat.not_even_iff_odd.mpr h1 (heq ▸ h2.add_odd hm)

/-- For `0 < n` and an odd divisor `d` of `n`, the dimension-one odd partition `(d) × [n / d]`. -/
@[expose]
def oddDivisorPartition {n : ℕ} (hn : 0 < n) (d : ↥(n.divisors.filter Odd)) : n.Partition where
  parts := Multiset.replicate (n / d.1) d.1
  parts_pos ha := (Multiset.mem_replicate.mp ha).2 ▸
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp d.2).1).1 hn
  parts_sum := by
    rw [Multiset.sum_replicate, smul_eq_mul,
      Nat.div_mul_cancel (Nat.mem_divisors.mp (Finset.mem_filter.mp d.2).1).1]

/-- Definitional unfolding of `oddDivisorPartition`. -/
theorem oddDivisorPartition_def {n : ℕ} (hn : 0 < n) (d : ↥(n.divisors.filter Odd)) :
    (oddDivisorPartition hn d).parts = Multiset.replicate (n / d.1) d.1 := rfl

@[simp]
theorem parts_oddDivisorPartition {n : ℕ} (hn : 0 < n) (d : ↥(n.divisors.filter Odd)) :
    (oddDivisorPartition hn d).parts = Multiset.replicate (n / d.1) d.1 := rfl

/-- For `0 < n` and `p ∈ odds n ∩ distinctPartSizes n 1`, `p.largestPart` is an odd divisor of
`n`. -/
theorem largestPart_mem_oddDivisors {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : p ∈ odds n ∩ distinctPartSizes n 1) :
    p.largestPart ∈ n.divisors.filter Odd := by
  obtain ⟨hodd, hp1⟩ := Finset.mem_inter.mp hp
  obtain ⟨d, hd, hparts⟩ := mem_distinctPartSizes_one_iff.mp hp1
  have hl : p.largestPart = d :=
    (Multiset.mem_replicate.mp (hparts ▸ largestPart_mem_parts hn p)).2
  have hodd_l : Odd p.largestPart :=
    partAt_zero_eq_largestPart p (numDistinctParts_pos hn p) ▸
      mem_odds_iff_forall_odd_partAt.mp hodd ⟨0, numDistinctParts_pos hn p⟩
  exact Finset.mem_filter.mpr ⟨hl ▸ hd, hodd_l⟩

/-- `oddDivisorPartition hn d` belongs to `odds n ∩ distinctPartSizes n 1`. -/
theorem oddDivisorPartition_mem {n : ℕ} (hn : 0 < n) (d : ↥(n.divisors.filter Odd)) :
    oddDivisorPartition hn d ∈ odds n ∩ distinctPartSizes n 1 := by
  obtain ⟨hd_div, hd_odd⟩ := Finset.mem_filter.mp d.2
  refine Finset.mem_inter.mpr ⟨mem_odds_iff_forall_odd_partAt.mpr fun i ↦ ?_,
    mem_distinctPartSizes_one_iff.mpr ⟨d.1, hd_div, rfl⟩⟩
  have hm := partAt_mem_parts (oddDivisorPartition hn d) i
  rw [parts_oddDivisorPartition] at hm
  rw [(Multiset.mem_replicate.mp hm).2]; exact hd_odd

/-- Explicit bijection between dimension-one odd partitions of a positive integer `n` and odd
divisors of `n`, sending `p` to `p.largestPart` and `d` to `oddDivisorPartition hn d`
(`(d) × [n / d]`). -/
@[expose] def oddsInterDimOneEquivOddDivisors {n : ℕ} (hn : 0 < n) :
    ↥(odds n ∩ distinctPartSizes n 1) ≃ ↥(n.divisors.filter Odd) where
  toFun p := ⟨p.1.largestPart, largestPart_mem_oddDivisors hn p.2⟩
  invFun d := ⟨oddDivisorPartition hn d, oddDivisorPartition_mem hn d⟩
  left_inv p := by
    obtain ⟨_, hp1⟩ := Finset.mem_inter.mp p.2
    obtain ⟨d, _, hparts⟩ := mem_distinctPartSizes_one_iff.mp hp1
    have hl : p.1.largestPart = d :=
      (Multiset.mem_replicate.mp (hparts ▸ largestPart_mem_parts hn p.1)).2
    exact Subtype.ext <| Nat.Partition.ext <| by
      rw [parts_oddDivisorPartition]; dsimp; rw [hl, hparts]
  right_inv d := Subtype.ext
    (Multiset.mem_replicate.mp (largestPart_mem_parts hn (oddDivisorPartition hn d))).2

@[simp]
theorem oddsInterDimOneEquivOddDivisors_apply {n : ℕ} (hn : 0 < n)
    (p : ↥(odds n ∩ distinctPartSizes n 1)) :
    oddsInterDimOneEquivOddDivisors hn p =
      ⟨p.1.largestPart, largestPart_mem_oddDivisors hn p.2⟩ := rfl

@[simp]
theorem oddsInterDimOneEquivOddDivisors_symm_apply {n : ℕ} (hn : 0 < n)
    (d : ↥(n.divisors.filter Odd)) :
    (oddsInterDimOneEquivOddDivisors hn).symm d =
      ⟨oddDivisorPartition hn d, oddDivisorPartition_mem hn d⟩ := rfl

/-- For any positive integer `n`, the number of odd partitions of `n` with a single distinct part
size equals the number of odd divisors of `n`. -/
theorem card_odds_inter_distinctPartSizes_one {n : ℕ} (hn : 0 < n) :
    (odds n ∩ distinctPartSizes n 1).card = (n.divisors.filter Odd).card := by
  rw [← Fintype.card_coe (odds n ∩ distinctPartSizes n 1),
    ← Fintype.card_coe (n.divisors.filter Odd)]
  exact Fintype.card_congr (oddsInterDimOneEquivOddDivisors hn)

/-- Counterexample to the characterization
$\mathcal{O} \cap \mathcal{P}_1 = \{(3n) \times [k] : n, k = 1, 2, \ldots\}$: the partition
`(6) × [1]` (`n = 2, k = 1`) lies in `distinctPartSizes 6 1` but not in `odds 6`, whereas
`(1) × [3]` lies in `odds 3 ∩ distinctPartSizes 3 1` and has `largestPart = 1` not divisible by
`3`. -/
theorem odds_dim_one_three_mul_erratum :
    (indiscrete 6).parts = Multiset.replicate 1 (3 * 2) ∧
      indiscrete 6 ∈ distinctPartSizes 6 1 ∧ indiscrete 6 ∉ odds 6 ∧
      (TauCeti.Nat.Partition.ones 3).parts = Multiset.replicate 3 1 ∧
      TauCeti.Nat.Partition.ones 3 ∈ odds 3 ∩ distinctPartSizes 3 1 ∧
      (TauCeti.Nat.Partition.ones 3).largestPart = 1 ∧
      ¬ (3 ∣ (TauCeti.Nat.Partition.ones 3).largestPart) := by
  refine ⟨by rw [indiscrete_parts (by omega)]; rfl,
    mem_distinctPartSizes.mpr (numDistinctParts_indiscrete (by omega)), ?_,
    TauCeti.Nat.Partition.ones_parts 3, ?_, largestPart_ones (by omega), ?_⟩
  · intro hodd
    have h1 : Odd (indiscrete 6).largestPart :=
      partAt_zero_eq_largestPart (indiscrete 6) (numDistinctParts_pos (by omega) _) ▸
        mem_odds_iff_forall_odd_partAt.mp hodd ⟨0, numDistinctParts_pos (by omega) _⟩
    rw [largestPart_indiscrete] at h1; rcases h1 with ⟨k, hk⟩; omega
  · refine Finset.mem_inter.mpr ⟨mem_odds_iff_forall_odd_partAt.mpr fun i ↦ ?_,
      mem_distinctPartSizes.mpr (numDistinctParts_ones (by omega))⟩
    have hm := partAt_mem_parts (TauCeti.Nat.Partition.ones 3) i
    rw [TauCeti.Nat.Partition.ones_parts] at hm
    rw [(Multiset.mem_replicate.mp hm).2]; exact ⟨0, rfl⟩
  · rw [largestPart_ones (by omega)]; omega

/-! ### Branch Bijections on $\triangle_0$ and $\triangle_1$ and Main Odd-Partition Identity -/

/-- A partition `p ∈ triangle0 n` has all odd parts if and only if its $T_0$-image lies in
`extOdd0 n`. -/
theorem mem_odds_iff_triangleMap_mem_extOdd0 {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n) :
    p ∈ odds n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ extOdd0 n := by
  let hp := two_le_numDistinctParts_of_mem_triangle0 hp0
  have hdim : (triangleMap p hp).numDistinctParts = p.numDistinctParts :=
    numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp
  have hlt2 := secondLargestPart_lt_largestPart hp
  obtain ⟨_, _, hsp, _⟩ := tri0_extremal hp0 hp
  have hmult := mem_imageM0.mp (triangleMap_mem_imageM0 hp0 hp)
  rw [mem_odds_iff_forall_odd_partAt, mem_extOdd0]
  constructor
  · intro hodd
    refine ⟨by omega, hsp ▸ even_sub_of_odd_of_odd
      (partAt_zero_eq_largestPart p (by omega) ▸ hodd ⟨0, by omega⟩)
      (secondLargestPart_def p hp ▸ hodd ⟨1, hp⟩) hlt2.le, fun i hi ↦ ?_, hmult⟩
    have hi' : i.1 + 1 < p.numDistinctParts := by omega
    rw [partAt_triangleMap_of_mem_triangle0 hp0 hp i, dite_eq_left hi']
    exact hodd ⟨i.1 + 1, hi'⟩
  · rintro ⟨_, heven, hodd_q, _⟩
    have hpos_odd : ∀ (k : ℕ) (hk : 1 ≤ k) (hkp : k < p.numDistinctParts),
        Odd (partAt p ⟨k, hkp⟩) := fun k hk hkp ↦ by
      have hsub_lt : k - 1 + 1 < p.numDistinctParts := by omega
      have hq_odd := hodd_q ⟨k - 1, by omega⟩ (by dsimp; omega)
      rw [partAt_triangleMap_of_mem_triangle0 hp0 hp ⟨k - 1, by omega⟩,
        dite_eq_left hsub_lt] at hq_odd
      simpa [show k - 1 + 1 = k by omega] using hq_odd
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, partAt_zero_eq_largestPart p (by omega)]
      exact odd_of_even_sub_of_odd (hsp ▸ heven)
        (secondLargestPart_def p hp ▸ hpos_odd 1 le_rfl hp) hlt2.le
    · exact hpos_odd j.1 hjpos j.isLt

/-- The inverse map $T_0^{-1}$ sends every partition in `extOdd0 n` into `odds n`. -/
theorem triangleInv0_mem_odds {n : ℕ} {q : n.Partition} (hq : q ∈ extOdd0 n) :
    triangleInv0 q (extOdd0_subset_imageM0 n hq) ∈ odds n := by
  have hqM0 := extOdd0_subset_imageM0 n hq
  rw [mem_odds_iff_triangleMap_mem_extOdd0 (triangleInv0_mem_triangle0 hqM0),
    triangleMap_triangleInv0 hqM0]
  exact hq

/-- The $T_0$-image of `odds n ∩ triangle0 n` equals `extOdd0 n`. -/
theorem triangle0Image_odds_inter_triangle0 (n : ℕ) :
    triangle0Image (odds n ∩ triangle0 n) = extOdd0 n :=
  triangle0Image_eq_of_iff Finset.inter_subset_right (extOdd0_subset_imageM0 n) fun _ hp0 ↦ by
    rw [Finset.mem_inter, and_iff_left hp0, mem_odds_iff_triangleMap_mem_extOdd0 hp0]

/-- Explicit fiberwise bijection $T_0 : \mathcal{O}(n) \cap \triangle_0(n) \simeq \mathcal{F}_0(n)$
with inverse $T_0^{-1}$. -/
@[expose] def oddsInterTriangle0EquivExtOdd0 (n : ℕ) :
    ↥(odds n ∩ triangle0 n) ≃ ↥(extOdd0 n) where
  toFun p := ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0
    (Finset.mem_inter.mp p.2).2),
    (mem_odds_iff_triangleMap_mem_extOdd0 (Finset.mem_inter.mp p.2).2).mp
      (Finset.mem_inter.mp p.2).1⟩
  invFun q := ⟨triangleInv0 q.1 (extOdd0_subset_imageM0 n q.2),
    Finset.mem_inter.mpr ⟨triangleInv0_mem_odds q.2,
      triangleInv0_mem_triangle0 (extOdd0_subset_imageM0 n q.2)⟩⟩
  left_inv p := Subtype.ext (triangleInv0_triangleMap (Finset.mem_inter.mp p.2).2 _)
  right_inv q := Subtype.ext (triangleMap_triangleInv0 (extOdd0_subset_imageM0 n q.2))

@[simp]
theorem oddsInterTriangle0EquivExtOdd0_apply (n : ℕ) (p : ↥(odds n ∩ triangle0 n)) :
    oddsInterTriangle0EquivExtOdd0 n p =
      ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (Finset.mem_inter.mp p.2).2),
        (mem_odds_iff_triangleMap_mem_extOdd0 (Finset.mem_inter.mp p.2).2).mp
          (Finset.mem_inter.mp p.2).1⟩ := rfl

@[simp]
theorem oddsInterTriangle0EquivExtOdd0_symm_apply (n : ℕ) (q : ↥(extOdd0 n)) :
    (oddsInterTriangle0EquivExtOdd0 n).symm q =
      ⟨triangleInv0 q.1 (extOdd0_subset_imageM0 n q.2),
        Finset.mem_inter.mpr ⟨triangleInv0_mem_odds q.2,
          triangleInv0_mem_triangle0 (extOdd0_subset_imageM0 n q.2)⟩⟩ := rfl

/-- Cardinality equality between `odds n ∩ triangle0 n` and `extOdd0 n`. -/
theorem card_odds_inter_triangle0_eq_card_extOdd0 (n : ℕ) :
    (odds n ∩ triangle0 n).card = (extOdd0 n).card := by
  rw [← Fintype.card_coe (odds n ∩ triangle0 n), ← Fintype.card_coe (extOdd0 n)]
  exact Fintype.card_congr (oddsInterTriangle0EquivExtOdd0 n)

/-- A partition `p ∈ triangle1 n` has all odd parts if and only if its $T_1$-image lies in
`extOdd1 n`. -/
theorem mem_odds_iff_triangleMap_mem_extOdd1 {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n) :
    p ∈ odds n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ extOdd1 n := by
  let hp := two_le_numDistinctParts_of_mem_triangle1 hp1
  have hdim : (triangleMap p hp).numDistinctParts = p.numDistinctParts :=
    numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp
  have hltm := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp
  obtain ⟨hlp, _, _, _⟩ := tri1_extremal hp1 hp
  have hmult := mem_imageM1.mp (triangleMap_mem_imageM1 hp1 hp)
  rw [mem_odds_iff_forall_odd_partAt, mem_extOdd1]
  constructor
  · intro hodd
    refine ⟨by omega, hlp ▸ even_sub_of_odd_of_odd
      (partAt_zero_eq_largestPart p (by omega) ▸ hodd ⟨0, by omega⟩)
      (partAt_last_eq_smallestPart p (by omega) ▸ hodd ⟨p.numDistinctParts - 1, by omega⟩) hltm.le,
      fun i hi ↦ ?_, hmult⟩
    rw [partAt_triangleMap_of_mem_triangle1 hp1 hp i, ite_eq_right (by omega : i.1 ≠ 0)]
    exact hodd (Fin.cast hdim i)
  · rintro ⟨_, heven, hodd_q, _⟩
    have hpos_odd : ∀ (k : ℕ) (hk : 0 < k) (hkp : k < p.numDistinctParts),
        Odd (partAt p ⟨k, hkp⟩) := fun k hk hkp ↦ by
      have hq_odd := hodd_q ⟨k, by omega⟩ hk
      rw [partAt_triangleMap_of_mem_triangle1 hp1 hp ⟨k, by omega⟩,
        ite_eq_right (by dsimp; omega)] at hq_odd
      exact hq_odd
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, partAt_zero_eq_largestPart p (by omega)]
      exact odd_of_even_sub_of_odd (hlp ▸ heven)
        (partAt_last_eq_smallestPart p (by omega) ▸
          hpos_odd (p.numDistinctParts - 1) (by omega) (by omega)) hltm.le
    · exact hpos_odd j.1 hjpos j.isLt

/-- The inverse map $T_1^{-1}$ sends every partition in `extOdd1 n` into `odds n`. -/
theorem triangleInv1_mem_odds {n : ℕ} {q : n.Partition} (hq : q ∈ extOdd1 n) :
    triangleInv1 q (extOdd1_subset_imageM1 n hq) ∈ odds n := by
  have hqM1 := extOdd1_subset_imageM1 n hq
  rw [mem_odds_iff_triangleMap_mem_extOdd1 (triangleInv1_mem_triangle1 hqM1),
    triangleMap_triangleInv1 hqM1]
  exact hq

/-- The $T_1$-image of `odds n ∩ triangle1 n` equals `extOdd1 n`. -/
theorem triangle1Image_odds_inter_triangle1 (n : ℕ) :
    triangle1Image (odds n ∩ triangle1 n) = extOdd1 n :=
  triangle1Image_eq_of_iff Finset.inter_subset_right (extOdd1_subset_imageM1 n) fun _ hp1 ↦ by
    rw [Finset.mem_inter, and_iff_left hp1, mem_odds_iff_triangleMap_mem_extOdd1 hp1]

/-- Explicit fiberwise bijection $T_1 : \mathcal{O}(n) \cap \triangle_1(n) \simeq \mathcal{F}_1(n)$
with inverse $T_1^{-1}$. -/
@[expose] def oddsInterTriangle1EquivExtOdd1 (n : ℕ) :
    ↥(odds n ∩ triangle1 n) ≃ ↥(extOdd1 n) where
  toFun p := ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1
    (Finset.mem_inter.mp p.2).2),
    (mem_odds_iff_triangleMap_mem_extOdd1 (Finset.mem_inter.mp p.2).2).mp
      (Finset.mem_inter.mp p.2).1⟩
  invFun q := ⟨triangleInv1 q.1 (extOdd1_subset_imageM1 n q.2),
    Finset.mem_inter.mpr ⟨triangleInv1_mem_odds q.2,
      triangleInv1_mem_triangle1 (extOdd1_subset_imageM1 n q.2)⟩⟩
  left_inv p := Subtype.ext (triangleInv1_triangleMap (Finset.mem_inter.mp p.2).2 _)
  right_inv q := Subtype.ext (triangleMap_triangleInv1 (extOdd1_subset_imageM1 n q.2))

@[simp]
theorem oddsInterTriangle1EquivExtOdd1_apply (n : ℕ) (p : ↥(odds n ∩ triangle1 n)) :
    oddsInterTriangle1EquivExtOdd1 n p =
      ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (Finset.mem_inter.mp p.2).2),
        (mem_odds_iff_triangleMap_mem_extOdd1 (Finset.mem_inter.mp p.2).2).mp
          (Finset.mem_inter.mp p.2).1⟩ := rfl

@[simp]
theorem oddsInterTriangle1EquivExtOdd1_symm_apply (n : ℕ) (q : ↥(extOdd1 n)) :
    (oddsInterTriangle1EquivExtOdd1 n).symm q =
      ⟨triangleInv1 q.1 (extOdd1_subset_imageM1 n q.2),
        Finset.mem_inter.mpr ⟨triangleInv1_mem_odds q.2,
          triangleInv1_mem_triangle1 (extOdd1_subset_imageM1 n q.2)⟩⟩ := rfl

/-- Cardinality equality between `odds n ∩ triangle1 n` and `extOdd1 n`. -/
theorem card_odds_inter_triangle1_eq_card_extOdd1 (n : ℕ) :
    (odds n ∩ triangle1 n).card = (extOdd1 n).card := by
  rw [← Fintype.card_coe (odds n ∩ triangle1 n), ← Fintype.card_coe (extOdd1 n)]
  exact Fintype.card_congr (oddsInterTriangle1EquivExtOdd1 n)

/-- **Extending oddness of parts via the slow triangle map**: for any positive integer `n`, the
number of partitions of `n` into odd parts equals the number of odd divisors of `n` plus the number
of partitions in `extOdd0 n` plus the number of partitions in `extOdd1 n`. -/
theorem card_odds_eq_oddDivisors_add_extOdd {n : ℕ} (hn : 0 < n) :
    (odds n).card =
      (n.divisors.filter Odd).card + (extOdd0 n).card + (extOdd1 n).card := by
  have hsplit : odds n =
      (odds n ∩ distinctPartSizes n 1) ∪ (odds n ∩ triangle0 n) ∪ (odds n ∩ triangle1 n) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hp_odd ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    have hpos := numDistinctParts_pos hn p
    rcases (show p.numDistinctParts = 1 ∨ 2 ≤ p.numDistinctParts by omega) with h1 | h2
    · exact Or.inl (Or.inl ⟨hp_odd, mem_distinctPartSizes.mpr h1⟩)
    · have hmem : p ∈ triangle0 n ∪ triangle1 n ∪ triangleD n := by
        rw [triangle0_union_triangle1_union_triangleD]; exact mem_distinctPartSizesGe.mpr h2
      rcases Finset.mem_union.mp hmem with h01 | hD
      · exact (Finset.mem_union.mp h01).elim
          (fun h0 ↦ Or.inl (Or.inr ⟨hp_odd, h0⟩)) (fun h1 ↦ Or.inr ⟨hp_odd, h1⟩)
      · exact False.elim <| Finset.notMem_empty p <|
          odds_inter_triangleD_eq_empty n ▸ Finset.mem_inter.mpr ⟨hp_odd, hD⟩
  have hd10 : Disjoint (odds n ∩ distinctPartSizes n 1) (odds n ∩ triangle0 n) :=
    Finset.disjoint_left.mpr fun p hp1 hp0 ↦ by
      have := mem_distinctPartSizes.mp (Finset.mem_inter.mp hp1).2
      have := two_le_numDistinctParts_of_mem_triangle0 (Finset.mem_inter.mp hp0).2; omega
  have hd11 : Disjoint (odds n ∩ distinctPartSizes n 1) (odds n ∩ triangle1 n) :=
    Finset.disjoint_left.mpr fun p hp1 hp1' ↦ by
      have := mem_distinctPartSizes.mp (Finset.mem_inter.mp hp1).2
      have := two_le_numDistinctParts_of_mem_triangle1 (Finset.mem_inter.mp hp1').2; omega
  have hd01 : Disjoint (odds n ∩ triangle0 n) (odds n ∩ triangle1 n) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (disjoint_triangle0_triangle1 n)
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd11, hd01⟩),
    Finset.card_union_of_disjoint hd10, card_odds_inter_distinctPartSizes_one hn,
    card_odds_inter_triangle0_eq_card_extOdd0, card_odds_inter_triangle1_eq_card_extOdd1]

/-- Combining Euler's odd-distinct identity with `card_odds_eq_oddDivisors_add_extOdd`: for any
positive integer `n`, the number of partitions of `n` into distinct parts equals the number of odd
divisors of `n` plus `(extOdd0 n).card` plus `(extOdd1 n).card`. -/
theorem card_distincts_eq_oddDivisors_add_extOdd {n : ℕ} (hn : 0 < n) :
    (distincts n).card =
      (n.divisors.filter Odd).card + (extOdd0 n).card + (extOdd1 n).card := by
  rw [← euler_partition_identity, card_odds_eq_oddDivisors_add_extOdd hn]

/-- Joint intended-domain non-vacuity witness at `n = 15`: `(7, 5, 3) × [1, 1, 1]` lies in
`odds 15 ∩ triangle0 15` and maps under `triangleMap` to `(5, 3, 2) × [2, 1, 1] ∈ extOdd0 15`,
`(9, 5, 1) × [1, 1, 1]` lies in `odds 15 ∩ triangle1 15` and maps under `triangleMap` to
`(8, 5, 1) × [1, 1, 2] ∈ extOdd1 15`, so `(15.divisors.filter Odd).card = 4`, `(extOdd0 15)`, and
`(extOdd1 15)` are simultaneously nontrivial. -/
theorem odd_extensions_fifteen_witness :
    ∃ (p₀ q₀ p₁ q₁ : (15 : ℕ).Partition)
      (hp₀ : 2 ≤ p₀.numDistinctParts) (hp₁ : 2 ≤ p₁.numDistinctParts),
      p₀.parts = Multiset.replicate 1 7 + Multiset.replicate 1 5 + Multiset.replicate 1 3 ∧
      q₀.parts = Multiset.replicate 2 5 + Multiset.replicate 1 3 + Multiset.replicate 1 2 ∧
      p₁.parts = Multiset.replicate 1 9 + Multiset.replicate 1 5 + Multiset.replicate 1 1 ∧
      q₁.parts = Multiset.replicate 1 8 + Multiset.replicate 1 5 + Multiset.replicate 2 1 ∧
      p₀ ∈ odds 15 ∩ triangle0 15 ∧ triangleMap p₀ hp₀ = q₀ ∧ q₀ ∈ extOdd0 15 ∧
      p₁ ∈ odds 15 ∩ triangle1 15 ∧ triangleMap p₁ hp₁ = q₁ ∧ q₁ ∈ extOdd1 15 ∧
      (extOdd0 15).Nonempty ∧ (extOdd1 15).Nonempty ∧
      ((15 : ℕ).divisors.filter Odd).card = 4 := by
  obtain ⟨p₀, hp0_3, hp0_parts, hlp0, hsec0, hsm0, hlm0, _, _, hpart0⟩ :=
    exists_threeParts (n := 15) (a := 7) (b := 5) (c := 3) (k₁ := 1) (k₂ := 1) (k₃ := 1) (by omega)
  obtain ⟨q₀, _, hq0_parts, _, _, _, _, _, _, _⟩ :=
    exists_threeParts (n := 15) (a := 5) (b := 3) (c := 2) (k₁ := 2) (k₂ := 1) (k₃ := 1) (by omega)
  obtain ⟨p₁, hp1_3, hp1_parts, hlp1, hsec1, hsm1, hlm1, _, _, hpart1⟩ :=
    exists_threeParts (n := 15) (a := 9) (b := 5) (c := 1) (k₁ := 1) (k₂ := 1) (k₃ := 1) (by omega)
  obtain ⟨q₁, _, hq1_parts, _, _, _, _, _, _, _⟩ :=
    exists_threeParts (n := 15) (a := 8) (b := 5) (c := 1) (k₁ := 1) (k₂ := 1) (k₃ := 2) (by omega)
  have hp₀2 : 2 ≤ p₀.numDistinctParts := by omega
  have hp₁2 : 2 ≤ p₁.numDistinctParts := by omega
  have hp0_tri : p₀ ∈ triangle0 15 := mem_triangle0.mpr ⟨hp₀2, by omega⟩
  have hp1_tri : p₁ ∈ triangle1 15 := mem_triangle1.mpr ⟨hp₁2, by omega⟩
  have hodd0 : ∀ j : Fin 3, Odd (threeVec 7 5 3 j) := by decide
  have hodd1 : ∀ j : Fin 3, Odd (threeVec 9 5 1 j) := by decide
  have hp0_odd : p₀ ∈ odds 15 :=
    mem_odds_iff_forall_odd_partAt.mpr fun i ↦ hpart0 i ▸ hodd0 (Fin.cast hp0_3 i)
  have hp1_odd : p₁ ∈ odds 15 :=
    mem_odds_iff_forall_odd_partAt.mpr fun i ↦ hpart1 i ▸ hodd1 (Fin.cast hp1_3 i)
  have hT0 : triangleMap p₀ hp₀2 = q₀ := Nat.Partition.ext <| by
    rw [parts_triangleMap, triangleParts_of_le (by omega), hp0_parts, hq0_parts, hlp0, hsec0, hlm0,
      show (7 : ℕ) - 5 = 2 from rfl, add_assoc (Multiset.replicate 1 7),
      add_tsub_cancel_left, Multiset.replicate_add 1 1 5]; ac_rfl
  have hT1 : triangleMap p₁ hp₁2 = q₁ := Nat.Partition.ext <| by
    rw [parts_triangleMap, triangleParts_of_gt (by omega), hp1_parts, hq1_parts, hlp1, hsm1, hlm1,
      show (9 : ℕ) - 1 = 8 from rfl, add_assoc (Multiset.replicate 1 9),
      add_tsub_cancel_left, Multiset.replicate_add 1 1 1]; ac_rfl
  have hq0_ext : q₀ ∈ extOdd0 15 :=
    hT0 ▸ (mem_odds_iff_triangleMap_mem_extOdd0 hp0_tri).mp hp0_odd
  have hq1_ext : q₁ ∈ extOdd1 15 :=
    hT1 ▸ (mem_odds_iff_triangleMap_mem_extOdd1 hp1_tri).mp hp1_odd
  exact ⟨p₀, q₀, p₁, q₁, hp₀2, hp₁2, hp0_parts, hq0_parts, hp1_parts, hq1_parts,
    Finset.mem_inter.mpr ⟨hp0_odd, hp0_tri⟩, hT0, hq0_ext,
    Finset.mem_inter.mpr ⟨hp1_odd, hp1_tri⟩, hT1, hq1_ext,
    ⟨q₀, hq0_ext⟩, ⟨q₁, hq1_ext⟩, by decide⟩

/-! ### Literal Companion and 4-Point Errata Disproofs for Sections 3.2 and 4.2 -/

/-- Literal parts-sum companion to `endpoint_mult_eq_of_mem_triangleD_of_triangleMap_eq`: for all
partitions `p, q ∈ triangleD n` (`2 ≤ dim`, with no `3 ≤ dim` restriction), equal `triangleMap`
images force `p.largestPart + p.secondLargestPart hp = q.largestPart + q.secondLargestPart hq` and
`p.largestPart + p.smallestPart = q.largestPart + q.smallestPart`. -/
theorem part_sum_eq_of_mem_triangleD_of_triangleMap_eq {n : ℕ} {p q : n.Partition}
    (hpD : p ∈ triangleD n) (hqD : q ∈ triangleD n)
    (hp : 2 ≤ p.numDistinctParts) (hq : 2 ≤ q.numDistinctParts)
    (hT : triangleMap p hp = triangleMap q hq) :
    p.largestPart + secondLargestPart p hp = q.largestPart + secondLargestPart q hq ∧
      p.largestPart + p.smallestPart = q.largestPart + q.smallestPart := by
  obtain ⟨hdim, hpart⟩ := partAt_eq_of_mem_triangleD_of_triangleMap_eq hpD hqD hp hq hT
  have h0 : p.largestPart = q.largestPart := by
    rw [← partAt_zero_eq_largestPart p (by omega), ← partAt_zero_eq_largestPart q (by omega)]
    exact hpart ⟨0, by omega⟩
  have h1 : secondLargestPart p hp = secondLargestPart q hq := by
    rw [secondLargestPart_def, secondLargestPart_def]; exact hpart ⟨1, hp⟩
  have hm : p.smallestPart = q.smallestPart := by
    rw [← partAt_last_eq_smallestPart p (by omega), ← partAt_last_eq_smallestPart q (by omega),
      hpart ⟨p.numDistinctParts - 1, by omega⟩]
    congr 1; ext; dsimp; omega
  exact ⟨by rw [h0, h1], by rw [h0, hm]⟩

/-- Dimension-two counterexample at `n = 10` justifying the `3 ≤ dim` hypothesis in
`endpoint_mult_eq_of_mem_triangleD_of_triangleMap_eq`: `p = (4, 2) × [1, 3]` and
`q = (4, 2) × [2, 1]` both lie in `triangleD 10` and map under `triangleMap` to `(2) × [5]`, yet
`k₁ + k₂ ≠ l₁ + l₂` and `k₁ + k_m ≠ l₁ + l_m`. -/
theorem not_endpoint_mult_eq_of_mem_triangleD_dim_two :
    ∃ (p q : (10 : ℕ).Partition) (hp : p.numDistinctParts = 2) (hq : q.numDistinctParts = 2),
      p.parts = Multiset.replicate 1 4 + Multiset.replicate 3 2 ∧
      q.parts = Multiset.replicate 2 4 + Multiset.replicate 1 2 ∧
      p ∈ triangleD 10 ∧ q ∈ triangleD 10 ∧
      (triangleMap p hp.ge).parts = Multiset.replicate 5 2 ∧
      triangleMap p hp.ge = triangleMap q hq.ge ∧
      largestMult p + secondLargestMult p hp.ge ≠
        largestMult q + secondLargestMult q hq.ge ∧
      largestMult p + smallestMult p ≠ largestMult q + smallestMult q := by
  obtain ⟨p, hp2, hp_parts, hlp_p, hsec_p, hsm_p, hlm_p, hsecm_p, hsmm_p, _⟩ :=
    exists_twoParts (n := 10) (a := 4) (b := 2) (k₁ := 1) (k₂ := 3) (by omega)
  obtain ⟨q, hq2, hq_parts, hlp_q, hsec_q, hsm_q, hlm_q, hsecm_q, hsmm_q, _⟩ :=
    exists_twoParts (n := 10) (a := 4) (b := 2) (k₁ := 2) (k₂ := 1) (by omega)
  have hpD : p ∈ triangleD 10 := mem_triangleD.mpr ⟨hp2.ge, by omega⟩
  have hqD : q ∈ triangleD 10 := mem_triangleD.mpr ⟨hq2.ge, by omega⟩
  have hTp : (triangleMap p hp2.ge).parts = Multiset.replicate 5 2 := by
    rw [parts_triangleMap_of_mem_triangleD_eq_two hpD hp2, hlm_p, hsecm_p, hsec_p]
  have hTq : (triangleMap q hq2.ge).parts = Multiset.replicate 5 2 := by
    rw [parts_triangleMap_of_mem_triangleD_eq_two hqD hq2, hlm_q, hsecm_q, hsec_q]
  exact ⟨p, q, hp2, hq2, hp_parts, hq_parts, hpD, hqD, hTp,
    Nat.Partition.ext (hTp.trans hTq.symm), by omega, by omega⟩

/-- Counterexample at `n = 8` showing that restricting $\triangle_{00}(8)$ to
`3 ≤ numDistinctParts` yields `0` partitions, whereas `firstImage00 8` contains `(3, 2) × [2, 1]`
and therefore has nonzero cardinality. -/
theorem firstcylinder_prose_erratum_eight :
    ((triangle00 8).filter fun p ↦ 3 ≤ p.numDistinctParts).card = 0 ∧
      (∃ q ∈ firstImage00 8, q.parts = Multiset.replicate 2 3 + Multiset.replicate 1 2) ∧
      ((triangle00 8).filter fun p ↦ 3 ≤ p.numDistinctParts).card ≠ (firstImage00 8).card := by
  have hempty : ((triangle00 8).filter fun p ↦ 3 ≤ p.numDistinctParts) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hp00, hp3⟩ := Finset.mem_filter.mp hp
    rcases mem_triangle00_iff.mp hp00 with ⟨hp3', h1, h2⟩ | ⟨hp2, _⟩
    · have hsum := top_three_parts_sum_le hp3'
      have hle_sm : p.smallestPart ≤ partAt p ⟨2, hp3'⟩ := by
        rw [← partAt_last_eq_smallestPart p (by omega)]
        exact (strictAnti_partAt p).antitone (by change 2 ≤ p.numDistinctParts - 1; omega)
      have hlt_23 : partAt p ⟨2, hp3'⟩ < secondLargestPart p (by omega) := by
        rw [secondLargestPart_def]; exact strictAnti_partAt p (by change (1 : ℕ) < 2; omega)
      have hlt_12 := secondLargestPart_lt_largestPart (p := p) (by omega)
      omega
    · omega
  have hcard0 : ((triangle00 8).filter fun p ↦ 3 ≤ p.numDistinctParts).card = 0 := by
    rw [hempty, Finset.card_empty]
  obtain ⟨q, hq2, hq_parts, hlp, hsec, hsm, hlm, _, hsmm, _⟩ :=
    exists_twoParts (n := 8) (a := 3) (b := 2) (k₁ := 2) (k₂ := 1) (by omega)
  have hq_mem : q ∈ firstImage00 8 := mem_firstImage00.mpr ⟨⟨hq2.ge, by omega⟩, by omega⟩
  have hpos : 0 < (firstImage00 8).card := Finset.card_pos.mpr ⟨q, hq_mem⟩
  exact ⟨hcard0, ⟨q, hq_mem, hq_parts⟩, by omega⟩

/-- Counterexample at `n = 11` showing that restricting $\triangle_{01}(11)$ to
`3 ≤ numDistinctParts` yields `1` partition (`(5, 4, 2) × [1, 1, 1]`), whereas
`(firstImage01 11).card = 3`. -/
theorem firstcylinder_prose_erratum_eleven :
    ((triangle01 11).filter fun p ↦ 3 ≤ p.numDistinctParts).card = 1 ∧
      (firstImage01 11).card = 3 ∧
      ((triangle01 11).filter fun p ↦ 3 ≤ p.numDistinctParts).card ≠ (firstImage01 11).card := by
  have hnd1 : ¬ (3 ≤ (ofSums 11 {6, 5} (by simp)).numDistinctParts) := by
    rw [numDistinctParts_def]; decide
  have hnd2 : 3 ≤ (ofSums 11 {5, 4, 2} (by simp)).numDistinctParts := by
    rw [numDistinctParts_def]; decide
  have hnd3 : ¬ (3 ≤ (ofSums 11 {4, 4, 3} (by simp)).numDistinctParts) := by
    rw [numDistinctParts_def]; decide
  have hfilt : ((triangle01 11).filter fun p ↦ 3 ≤ p.numDistinctParts) =
      {ofSums 11 {5, 4, 2} (by simp)} := by
    ext p; rw [Finset.mem_filter, triangle01_eleven]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h3⟩
      · exact absurd h3 hnd1
      · rfl
      · exact absurd h3 hnd3
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hnd2⟩
  have hcard1 : ((triangle01 11).filter fun p ↦ 3 ≤ p.numDistinctParts).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  exact ⟨hcard1, card_firstImage01_eleven, by rw [hcard1, card_firstImage01_eleven]; omega⟩

/-- Counterexample at `n = 5` showing that omitting `3 ≤ numDistinctParts` from the first branch
of `secondImage10` fails: both `triangle10 5` and `secondImage10 5` are empty, whereas
`q = (2, 1) × [2, 1] ∈ distinctPartSizes 5 2` satisfies
`smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q`. -/
theorem secondImage10_unrestricted_erratum_five :
    triangle10 5 = ∅ ∧ secondImage10 5 = ∅ ∧
      ∃ (q : (5 : ℕ).Partition) (hq : 2 ≤ q.numDistinctParts),
        q.parts = Multiset.replicate 2 2 + Multiset.replicate 1 1 ∧
        q ∈ distinctPartSizes 5 2 ∧
        smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q ∧
        q ∉ secondImage10 5 := by
  have htri10 : triangle10 5 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hp2, hlo, hhi⟩ := mem_triangle10_iff_ge_two.mp hp
    have hn := pos_of_two_le_numDistinctParts hp2
    have := extremal_sum_le_of_two_le hp2
    have := largestMult_pos hn p; have := smallestMult_pos hn p
    have : p.smallestPart ≤ secondLargestPart p hp2 := by
      rw [← partAt_last_eq_smallestPart p (by omega), secondLargestPart_def]
      exact (strictAnti_partAt p).antitone (by change 1 ≤ p.numDistinctParts - 1; omega)
    have : 2 ≤ p.smallestPart := by omega
    have : 5 ≤ p.largestPart := by omega
    nlinarith
  have hsec10 : secondImage10 5 = ∅ := by
    rw [← Finset.card_eq_zero, ← card_triangle10_eq_card_secondImage10, htri10, Finset.card_empty]
  obtain ⟨q, hq2, hq_parts, _, _, _, hlm, _, hsmm, hpen⟩ :=
    exists_twoParts (n := 5) (a := 2) (b := 1) (k₁ := 2) (k₂ := 1) (by omega)
  exact ⟨htri10, hsec10, q, hq2.ge, hq_parts, mem_distinctPartSizes.mpr hq2,
    by omega, by omega, by rw [hsec10]; exact Finset.notMem_empty q⟩

end Papers.arxiv_2212_02369
