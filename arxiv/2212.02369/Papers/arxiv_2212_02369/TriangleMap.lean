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

public import Papers.arxiv_2212_02369.PartitionRep

/-!
# The Slow Triangle Map on Integer Partitions

Triangle domains $\triangle_0, \triangle_1, \triangle_D \subset \mathcal{P}_{\geq 2}$, multiplicity
image sets $M_0, M_1$, global sets, the slow triangle map $T : \mathcal{P}_{\geq 2} \to
\mathcal{P}$, bridge to `SlowTriangle` cones, size and dimension identities, and explicit
part-multiplicity formulas for $T_0$, $T_1$, and $T_D$.

## Main declarations

- `triangle0`, `triangle1`, `triangleD`,
  `imageM0`, `imageM1`,
  `card_triangle0_add_card_triangle1_add_card_triangleD`,
  `disjoint_imageM0_imageM1`.
- `mem_triangle0_iff_mem_cone0`, `mem_triangle1_iff_mem_cone1`,
  `mem_triangleD_iff_mem_coneD`.
- `dimGeTwoSet`, `triangle0Set`, `triangle1Set`,
  `triangleDSet`, `imageM0Set`, `imageM1Set`.
- `triangleParts`, `globalTriangleMap`, `triangleMap`,
  `fst_globalTriangleMap`, `size_eq_iff_globalTriangleMap_size_eq`.
- `tri0_rep`, `tri0_extremal`,
  `numDistinctParts_triangleMap_of_mem_triangle0`,
  `partAt_triangleMap_of_mem_triangle0`,
  `multAt_triangleMap_of_mem_triangle0`,
  `penultimatePart_triangleMap_of_mem_triangle0`,
  `triangleMap_mem_imageM0`, `partAtReal_triangleMap_of_mem_triangle0`.
- `tri1_rep`, `tri1_extremal`,
  `numDistinctParts_triangleMap_of_mem_triangle1`,
  `partAt_triangleMap_of_mem_triangle1`,
  `multAt_triangleMap_of_mem_triangle1`,
  `secondLargestPart_triangleMap_of_mem_triangle1`,
  `triangleMap_mem_imageM1`, `partAtReal_triangleMap_of_mem_triangle1`.
- `triD3_rep`, `parts_triangleMap_of_mem_triangleD_eq_two`,
  `numDistinctParts_eq_succ_triangleMap_of_mem_triangleD`,
  `partAt_triangleMap_of_mem_triangleD_three_le`,
  `multAt_triangleMap_of_mem_triangleD_three_le`,
  `distinctPartsList_triangleMap_of_mem_triangleD`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`: Section 3.1 (definitions of $\triangle_0, \triangle_1,
\triangle_D, M_0, M_1, T$, size preservation theorem, dimension proposition).

## Formalization Notes

Minor source typos: l.207 omits $k_1 + k_m$ / writes $k_2$; l.267 writes $\triangle_1$ for $M_1$.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Triangle Domains and Multiplicity Images -/

private theorem mem_filter_dite {n : ℕ} {p : n.Partition}
    (P : ∀ q : n.Partition, 2 ≤ q.numDistinctParts → Prop) [∀ q hq, Decidable (P q hq)] :
    p ∈ (distinctPartSizesGe n 2).filter
        (fun q ↦ if hq : 2 ≤ q.numDistinctParts then P q hq else False) ↔
      ∃ hp : 2 ≤ p.numDistinctParts, P p hp := by
  rw [Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp] at h⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp]⟩⟩

/-- The subset $\triangle_0(n)$ of partitions of `n` with `2 ≤ m` and `λ₁ < λ₂ + λ_m`. -/
@[expose] def triangle0 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then p.largestPart < secondLargestPart p hp + p.smallestPart
    else False

theorem triangle0_def (n : ℕ) :
    triangle0 n = (distinctPartSizesGe n 2).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then p.largestPart < secondLargestPart p hp + p.smallestPart
      else False :=
  rfl

@[simp, grind =]
theorem mem_triangle0 {n : ℕ} {p : n.Partition} :
    p ∈ triangle0 n ↔
      ∃ hp : 2 ≤ p.numDistinctParts, p.largestPart < secondLargestPart p hp + p.smallestPart :=
  mem_filter_dite _

theorem two_le_numDistinctParts_of_mem_triangle0 {n : ℕ} {p : n.Partition} (hp : p ∈ triangle0 n) :
    2 ≤ p.numDistinctParts :=
  (mem_triangle0.mp hp).1

/-- The subset $\triangle_1(n)$ of partitions of `n` with `2 ≤ m` and `λ₂ + λ_m < λ₁`. -/
@[expose] def triangle1 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then secondLargestPart p hp + p.smallestPart < p.largestPart
    else False

theorem triangle1_def (n : ℕ) :
    triangle1 n = (distinctPartSizesGe n 2).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then secondLargestPart p hp + p.smallestPart < p.largestPart
      else False :=
  rfl

@[simp, grind =]
theorem mem_triangle1 {n : ℕ} {p : n.Partition} :
    p ∈ triangle1 n ↔
      ∃ hp : 2 ≤ p.numDistinctParts, secondLargestPart p hp + p.smallestPart < p.largestPart :=
  mem_filter_dite _

theorem two_le_numDistinctParts_of_mem_triangle1 {n : ℕ} {p : n.Partition} (hp : p ∈ triangle1 n) :
    2 ≤ p.numDistinctParts :=
  (mem_triangle1.mp hp).1

/-- The diagonal subset $\triangle_D(n)$ of partitions of `n` with `2 ≤ m` and `λ₁ = λ₂ + λ_m`. -/
@[expose] def triangleD (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then p.largestPart = secondLargestPart p hp + p.smallestPart
    else False

theorem triangleD_def (n : ℕ) :
    triangleD n = (distinctPartSizesGe n 2).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then p.largestPart = secondLargestPart p hp + p.smallestPart
      else False :=
  rfl

@[simp, grind =]
theorem mem_triangleD {n : ℕ} {p : n.Partition} :
    p ∈ triangleD n ↔
      ∃ hp : 2 ≤ p.numDistinctParts, p.largestPart = secondLargestPart p hp + p.smallestPart :=
  mem_filter_dite _

theorem two_le_numDistinctParts_of_mem_triangleD {n : ℕ} {p : n.Partition} (hp : p ∈ triangleD n) :
    2 ≤ p.numDistinctParts :=
  (mem_triangleD.mp hp).1

private theorem two_le_numDistinctParts_of_smallestMult_ne_largestMult {n : ℕ} {p : n.Partition}
    (hne : smallestMult p ≠ largestMult p) : 2 ≤ p.numDistinctParts := by
  by_contra! hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [smallestMult_def, largestMult_def] at hne
  · have hpos := numDistinctParts_pos hn p
    have h0 := partAt_zero_eq_largestPart p hpos
    have hl := partAt_last_eq_smallestPart p hpos
    have hidx : (⟨0, hpos⟩ : Fin p.numDistinctParts) = ⟨p.numDistinctParts - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hl] at h0
    exact hne (by rw [smallestMult_def, largestMult_def, h0])

/-- The multiplicity-image subset $M_0(n)$ of partitions of `n` with `k_m < k₁`. -/
@[expose] def imageM0 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦ smallestMult p < largestMult p

theorem imageM0_def (n : ℕ) :
    imageM0 n = (distinctPartSizesGe n 2).filter fun p ↦ smallestMult p < largestMult p :=
  rfl

@[simp, grind =]
theorem mem_imageM0 {n : ℕ} {p : n.Partition} :
    p ∈ imageM0 n ↔ smallestMult p < largestMult p := by
  rw [imageM0_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨And.right, fun h ↦ ⟨two_le_numDistinctParts_of_smallestMult_ne_largestMult h.ne, h⟩⟩

theorem two_le_numDistinctParts_of_mem_imageM0 {n : ℕ} {p : n.Partition} (hp : p ∈ imageM0 n) :
    2 ≤ p.numDistinctParts :=
  two_le_numDistinctParts_of_smallestMult_ne_largestMult (mem_imageM0.mp hp).ne

/-- The multiplicity-image subset $M_1(n)$ of partitions of `n` with `k₁ < k_m`. -/
@[expose] def imageM1 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦ largestMult p < smallestMult p

theorem imageM1_def (n : ℕ) :
    imageM1 n = (distinctPartSizesGe n 2).filter fun p ↦ largestMult p < smallestMult p :=
  rfl

@[simp, grind =]
theorem mem_imageM1 {n : ℕ} {p : n.Partition} :
    p ∈ imageM1 n ↔ largestMult p < smallestMult p := by
  rw [imageM1_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨And.right, fun h ↦ ⟨two_le_numDistinctParts_of_smallestMult_ne_largestMult h.ne', h⟩⟩

theorem two_le_numDistinctParts_of_mem_imageM1 {n : ℕ} {p : n.Partition} (hp : p ∈ imageM1 n) :
    2 ≤ p.numDistinctParts :=
  two_le_numDistinctParts_of_smallestMult_ne_largestMult (mem_imageM1.mp hp).ne'

/-- $\triangle_0(n)$ and $\triangle_1(n)$ are disjoint. -/
theorem disjoint_triangle0_triangle1 (n : ℕ) : Disjoint (triangle0 n) (triangle1 n) :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    obtain ⟨_, _⟩ := mem_triangle0.mp h0
    obtain ⟨_, _⟩ := mem_triangle1.mp h1
    omega

/-- $\triangle_0(n)$ and $\triangle_D(n)$ are disjoint. -/
theorem disjoint_triangle0_triangleD (n : ℕ) : Disjoint (triangle0 n) (triangleD n) :=
  Finset.disjoint_left.mpr fun _ h0 hD ↦ by
    obtain ⟨_, _⟩ := mem_triangle0.mp h0
    obtain ⟨_, _⟩ := mem_triangleD.mp hD
    omega

/-- $\triangle_1(n)$ and $\triangle_D(n)$ are disjoint. -/
theorem disjoint_triangle1_triangleD (n : ℕ) : Disjoint (triangle1 n) (triangleD n) :=
  Finset.disjoint_left.mpr fun _ h1 hD ↦ by
    obtain ⟨_, _⟩ := mem_triangle1.mp h1
    obtain ⟨_, _⟩ := mem_triangleD.mp hD
    omega

/-- $\triangle_0(n)$, $\triangle_1(n)$, and $\triangle_D(n)$ cover $\mathcal{P}_{\geq 2}(n)$. -/
theorem triangle0_union_triangle1_union_triangleD (n : ℕ) :
    triangle0 n ∪ triangle1 n ∪ triangleD n = distinctPartSizesGe n 2 := by
  ext p
  simp only [Finset.mem_union, mem_triangle0, mem_triangle1, mem_triangleD, mem_distinctPartSizesGe]
  refine ⟨fun h ↦ by rcases h with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp, fun hp ↦ ?_⟩
  rcases lt_trichotomy p.largestPart (secondLargestPart p hp + p.smallestPart) with h | h | h
  · exact Or.inl (Or.inl ⟨hp, h⟩)
  · exact Or.inr ⟨hp, h⟩
  · exact Or.inl (Or.inr ⟨hp, h⟩)

/-- Cardinality decomposition of $\mathcal{P}_{\geq 2}(n)$ into $\triangle_0$, $\triangle_1$, and
$\triangle_D$. -/
theorem card_triangle0_add_card_triangle1_add_card_triangleD (n : ℕ) :
    (triangle0 n).card + (triangle1 n).card + (triangleD n).card =
      (distinctPartSizesGe n 2).card := by
  have h12 := Finset.card_union_of_disjoint (disjoint_triangle0_triangle1 n)
  have h3 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨disjoint_triangle0_triangleD n, disjoint_triangle1_triangleD n⟩)
  rw [triangle0_union_triangle1_union_triangleD] at h3
  omega

/-- $M_0(n)$ and $M_1(n)$ are disjoint. -/
theorem disjoint_imageM0_imageM1 (n : ℕ) : Disjoint (imageM0 n) (imageM1 n) := by
  rw [Finset.disjoint_left]
  intro p h0 h1
  rw [mem_imageM0] at h0
  rw [mem_imageM1] at h1
  omega

/-! ### Real-Cone Membership Bridge -/

/-- A partition `p` lies in `triangle0 n` if and only if `p.partAtReal` lies in
`SlowTriangle.cone0`. -/
theorem mem_triangle0_iff_mem_cone0 {n : ℕ} {p : n.Partition} :
    p ∈ triangle0 n ↔ ∃ hp : 2 ≤ p.numDistinctParts, partAtReal p ∈ SlowTriangle.cone0 hp := by
  rw [mem_triangle0]
  refine exists_congr fun hp ↦ ?_
  rw [SlowTriangle.mem_cone0_iff_lt_add, and_iff_right (partAtReal_mem_cone p)]
  simp only [partAtReal_apply, partAt_zero_eq_largestPart p (by omega),
    partAt_last_eq_smallestPart p (by omega), ← secondLargestPart_def p hp]
  exact_mod_cast Iff.rfl

/-- A partition `p` lies in `triangle1 n` if and only if `p.partAtReal` lies in
`SlowTriangle.cone1`. -/
theorem mem_triangle1_iff_mem_cone1 {n : ℕ} {p : n.Partition} :
    p ∈ triangle1 n ↔ ∃ hp : 2 ≤ p.numDistinctParts, partAtReal p ∈ SlowTriangle.cone1 hp := by
  rw [mem_triangle1]
  refine exists_congr fun hp ↦ ?_
  rw [SlowTriangle.mem_cone1_iff_add_lt, and_iff_right (partAtReal_mem_cone p)]
  simp only [partAtReal_apply, partAt_zero_eq_largestPart p (by omega),
    partAt_last_eq_smallestPart p (by omega), ← secondLargestPart_def p hp]
  exact_mod_cast Iff.rfl

/-- A partition `p` lies in `triangleD n` if and only if `p.partAtReal` lies in
`SlowTriangle.coneD`. -/
theorem mem_triangleD_iff_mem_coneD {n : ℕ} {p : n.Partition} :
    p ∈ triangleD n ↔ ∃ hp : 2 ≤ p.numDistinctParts, partAtReal p ∈ SlowTriangle.coneD hp := by
  rw [mem_triangleD]
  refine exists_congr fun hp ↦ ?_
  rw [SlowTriangle.mem_coneD_iff_eq_add, and_iff_right (partAtReal_mem_cone p)]
  simp only [partAtReal_apply, partAt_zero_eq_largestPart p (by omega),
    partAt_last_eq_smallestPart p (by omega), ← secondLargestPart_def p hp]
  exact_mod_cast Iff.rfl

/-! ### Global Sets of Partitions Across All Sizes -/

/-- Global set of partitions across all sizes having at least two distinct part sizes. -/
@[expose] def dimGeTwoSet : Set (Σ n : ℕ, n.Partition) :=
  {x | x.2 ∈ distinctPartSizesGe x.1 2}

theorem dimGeTwoSet_def : dimGeTwoSet = {x | x.2 ∈ distinctPartSizesGe x.1 2} :=
  rfl

@[simp]
theorem mem_dimGeTwoSet {x : Σ n : ℕ, n.Partition} :
    x ∈ dimGeTwoSet ↔ 2 ≤ x.2.numDistinctParts := by
  simp [dimGeTwoSet_def]

/-- Global set $\triangle_0$ of partitions with $\lambda_1 < \lambda_2 + \lambda_m$. -/
@[expose] def triangle0Set : Set (Σ n : ℕ, n.Partition) :=
  {x | x.2 ∈ triangle0 x.1}

theorem triangle0Set_def : triangle0Set = {x | x.2 ∈ triangle0 x.1} :=
  rfl

@[simp]
theorem mem_triangle0Set {x : Σ n : ℕ, n.Partition} :
    x ∈ triangle0Set ↔ ∃ hp : 2 ≤ x.2.numDistinctParts,
      x.2.largestPart < secondLargestPart x.2 hp + x.2.smallestPart := by
  simp [triangle0Set_def]

/-- Global set $\triangle_1$ of partitions with $\lambda_2 + \lambda_m < \lambda_1$. -/
@[expose] def triangle1Set : Set (Σ n : ℕ, n.Partition) :=
  {x | x.2 ∈ triangle1 x.1}

theorem triangle1Set_def : triangle1Set = {x | x.2 ∈ triangle1 x.1} :=
  rfl

@[simp]
theorem mem_triangle1Set {x : Σ n : ℕ, n.Partition} :
    x ∈ triangle1Set ↔ ∃ hp : 2 ≤ x.2.numDistinctParts,
      secondLargestPart x.2 hp + x.2.smallestPart < x.2.largestPart := by
  simp [triangle1Set_def]

/-- Global set $\triangle_D$ of partitions with $\lambda_1 = \lambda_2 + \lambda_m$. -/
@[expose] def triangleDSet : Set (Σ n : ℕ, n.Partition) :=
  {x | x.2 ∈ triangleD x.1}

theorem triangleDSet_def : triangleDSet = {x | x.2 ∈ triangleD x.1} :=
  rfl

@[simp]
theorem mem_triangleDSet {x : Σ n : ℕ, n.Partition} :
    x ∈ triangleDSet ↔ ∃ hp : 2 ≤ x.2.numDistinctParts,
      x.2.largestPart = secondLargestPart x.2 hp + x.2.smallestPart := by
  simp [triangleDSet_def]

/-- Global image set $M_0$ of partitions across all sizes with $2 \le m$ and $k_m < k_1$. -/
@[expose] def imageM0Set : Set (Σ n : ℕ, n.Partition) :=
  {x | x.2 ∈ imageM0 x.1}

theorem imageM0Set_def : imageM0Set = {x | x.2 ∈ imageM0 x.1} :=
  rfl

@[simp]
theorem mem_imageM0Set {x : Σ n : ℕ, n.Partition} :
    x ∈ imageM0Set ↔ smallestMult x.2 < largestMult x.2 := by
  simp [imageM0Set_def]

/-- Global image set $M_1$ of partitions across all sizes with $2 \le m$ and $k_1 < k_m$. -/
@[expose] def imageM1Set : Set (Σ n : ℕ, n.Partition) :=
  {x | x.2 ∈ imageM1 x.1}

theorem imageM1Set_def : imageM1Set = {x | x.2 ∈ imageM1 x.1} :=
  rfl

@[simp]
theorem mem_imageM1Set {x : Σ n : ℕ, n.Partition} :
    x ∈ imageM1Set ↔ largestMult x.2 < smallestMult x.2 := by
  simp [imageM1Set_def]

/-! ### The Triangle Map $T$ and Size Preservation -/

/-- The multiset of parts of $T(p)$ for a partition $p$ with at least two distinct parts. -/
@[expose] def triangleParts {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) : Multiset ℕ :=
  if p.largestPart ≤ secondLargestPart p hp + p.smallestPart then
    p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) (secondLargestPart p hp) +
      Multiset.replicate (largestMult p) (p.largestPart - secondLargestPart p hp)
  else
    p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) (p.largestPart - p.smallestPart) +
      Multiset.replicate (largestMult p) p.smallestPart

theorem triangleParts_def {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    triangleParts p hp = if p.largestPart ≤ secondLargestPart p hp + p.smallestPart then
      p.parts - Multiset.replicate (largestMult p) p.largestPart +
        Multiset.replicate (largestMult p) (secondLargestPart p hp) +
        Multiset.replicate (largestMult p) (p.largestPart - secondLargestPart p hp)
    else
      p.parts - Multiset.replicate (largestMult p) p.largestPart +
        Multiset.replicate (largestMult p) (p.largestPart - p.smallestPart) +
        Multiset.replicate (largestMult p) p.smallestPart :=
  rfl

theorem triangleParts_of_le {n : ℕ} {p : n.Partition} {hp : 2 ≤ p.numDistinctParts}
    (hle : p.largestPart ≤ secondLargestPart p hp + p.smallestPart) :
    triangleParts p hp = p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) (secondLargestPart p hp) +
      Multiset.replicate (largestMult p) (p.largestPart - secondLargestPart p hp) :=
  ite_eq_left hle

theorem triangleParts_of_gt {n : ℕ} {p : n.Partition} {hp : 2 ≤ p.numDistinctParts}
    (hgt : secondLargestPart p hp + p.smallestPart < p.largestPart) :
    triangleParts p hp = p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) (p.largestPart - p.smallestPart) +
      Multiset.replicate (largestMult p) p.smallestPart :=
  ite_eq_right (not_le.mpr hgt)

/-- Every element of `triangleParts p hp` is positive. -/
theorem triangleParts_pos {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    ∀ {a}, a ∈ triangleParts p hp → 0 < a := fun {a} ha ↦ by
  have hn := pos_of_two_le_numDistinctParts hp
  have := secondLargestPart_lt_largestPart hp
  rw [triangleParts_def] at ha
  split_ifs at ha <;> rcases Multiset.mem_add.mp ha with h1 | h2
  · exact (Multiset.mem_add.mp h1).elim
      (fun h0 ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h0))
      (fun hs ↦ (Multiset.mem_replicate.mp hs).2 ▸ secondLargestPart_pos hp)
  · rw [(Multiset.mem_replicate.mp h2).2]
    omega
  · exact (Multiset.mem_add.mp h1).elim
      (fun h0 ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h0))
      (fun hd ↦ by rw [(Multiset.mem_replicate.mp hd).2]; omega)
  · rw [(Multiset.mem_replicate.mp h2).2]
    exact smallestPart_pos hn p

/-- Size-preservation identity for `triangleParts`: the parts of $T(p)$ sum to `n`. -/
theorem triangleParts_sum {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (triangleParts p hp).sum = n := by
  have hlt2 := secondLargestPart_lt_largestPart hp
  have hltm := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp
  have hrem := sum_sub_replicate_largestMult p
  rw [triangleParts_def]
  split_ifs <;> simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  · have : largestMult p * secondLargestPart p hp +
        largestMult p * (p.largestPart - secondLargestPart p hp) =
        largestMult p * p.largestPart := by
      rw [← mul_add, Nat.add_sub_of_le hlt2.le]
    omega
  · have : largestMult p * (p.largestPart - p.smallestPart) + largestMult p * p.smallestPart =
        largestMult p * p.largestPart := by
      rw [← mul_add, Nat.sub_add_cancel hltm.le]
    omega

/-- The unindexed global triangle map $T : \mathcal{P}_{\geq 2} \to \mathcal{P}$. -/
@[expose] def globalTriangleMap (x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}) :
    Σ n : ℕ, n.Partition :=
  ⟨(triangleParts x.1.2 x.2).sum,
    ⟨triangleParts x.1.2 x.2, triangleParts_pos x.1.2 x.2, rfl⟩⟩

theorem globalTriangleMap_def (x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}) :
    globalTriangleMap x = ⟨(triangleParts x.1.2 x.2).sum,
      ⟨triangleParts x.1.2 x.2, triangleParts_pos x.1.2 x.2, rfl⟩⟩ :=
  rfl

@[simp]
theorem parts_snd_globalTriangleMap
    (x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}) :
    (globalTriangleMap x).2.parts = triangleParts x.1.2 x.2 :=
  rfl

/-- The slow triangle map preserves partition size. -/
theorem fst_globalTriangleMap (x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}) :
    (globalTriangleMap x).1 = x.1.1 :=
  triangleParts_sum x.1.2 x.2

/-- Partition `x` has size `n` if and only if `globalTriangleMap x` has size `n`. -/
theorem size_eq_iff_globalTriangleMap_size_eq
    (x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}) (n : ℕ) :
    x.1.1 = n ↔ (globalTriangleMap x).1 = n := by
  rw [fst_globalTriangleMap]

/-- Fiberwise triangle map on partitions of `n` with at least two distinct part sizes. -/
@[expose]
def triangleMap {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) : n.Partition where
  parts := triangleParts p hp
  parts_pos := triangleParts_pos p hp
  parts_sum := triangleParts_sum p hp

theorem triangleMap_def {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    triangleMap p hp = ⟨triangleParts p hp, triangleParts_pos p hp, triangleParts_sum p hp⟩ :=
  rfl

@[simp]
theorem parts_triangleMap {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (triangleMap p hp).parts = triangleParts p hp :=
  rfl

/-! ### Explicit Part-Multiplicity Formulas for $T$ and Dimension Identities -/

/-- Canonical part-multiplicity representation of `triangleMap p hp` for `p ∈ triangle0 n`. -/
theorem tri0_rep {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n) (hp : 2 ≤ p.numDistinctParts) :
    let pv : Fin p.numDistinctParts → ℕ := fun i ↦
      if h : i.1 + 1 < p.numDistinctParts then partAt p ⟨i.1 + 1, h⟩
      else p.largestPart - secondLargestPart p hp
    let mv : Fin p.numDistinctParts → ℕ := fun i ↦
      if h : i.1 + 1 < p.numDistinctParts then
        if i.1 = 0 then largestMult p + secondLargestMult p hp else multAt p ⟨i.1 + 1, h⟩
      else largestMult p
    StrictAnti pv ∧ (∀ i, 0 < mv i) ∧
      (triangleMap p hp).parts = ∑ i, Multiset.replicate (mv i) (pv i) := by
  intro pv mv
  have hn := pos_of_two_le_numDistinctParts hp
  have hsublt : p.largestPart - secondLargestPart p hp < p.smallestPart := by
    have := (mem_triangle0.mp hp0).2
    have := secondLargestPart_lt_largestPart hp
    omega
  have hAnti : StrictAnti pv := fun i j hij ↦ by
    dsimp [pv]
    have hi : i.1 + 1 < p.numDistinctParts := by change i.1 < j.1 at hij; omega
    rw [dite_eq_left hi]
    split_ifs
    · exact strictAnti_partAt p (by change i.1 + 1 < j.1 + 1; omega)
    · refine lt_of_lt_of_le hsublt ?_
      rw [← partAt_last_eq_smallestPart p (by omega)]
      exact (strictAnti_partAt p).antitone (by change i.1 + 1 ≤ p.numDistinctParts - 1; omega)
  have hmp : ∀ i, 0 < mv i := fun i ↦ by
    dsimp [mv]
    split_ifs
    · exact Nat.add_pos_left (largestMult_pos hn p) _
    · exact multAt_pos p _
    · exact largestMult_pos hn p
  refine ⟨hAnti, hmp, ?_⟩
  rw [parts_triangleMap, triangleParts_of_le (mem_triangle0.mp hp0).2.le, parts_split_zero_one hp,
    add_assoc (Multiset.replicate (largestMult p) p.largestPart), add_tsub_cancel_left,
    sum_fin_split_zero_last hp (fun i ↦ Multiset.replicate (mv i) (pv i))]
  have h0 : Multiset.replicate (mv ⟨0, by omega⟩) (pv ⟨0, by omega⟩) = Multiset.replicate
      (largestMult p + secondLargestMult p hp) (secondLargestPart p hp) := by
    simp [pv, mv, show 0 + 1 < p.numDistinctParts by omega, secondLargestPart_def]
  have hl : Multiset.replicate (mv ⟨p.numDistinctParts - 1, by omega⟩)
      (pv ⟨p.numDistinctParts - 1, by omega⟩) =
      Multiset.replicate (largestMult p) (p.largestPart - secondLargestPart p hp) := by
    simp [pv, mv, show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega]
  have hm : ∑ j : Fin (p.numDistinctParts - 2),
      Multiset.replicate (mv ⟨j.1 + 1, by omega⟩) (pv ⟨j.1 + 1, by omega⟩) =
      ∑ j : Fin (p.numDistinctParts - 2),
        Multiset.replicate (multAt p ⟨j.1 + 2, by omega⟩) (partAt p ⟨j.1 + 2, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp [pv, mv, show j.1 + 1 + 1 < p.numDistinctParts by omega]
  rw [h0, hl, hm, Multiset.replicate_add]
  ac_rfl

/-- $T_0$ preserves partition dimension on $\triangle_0(n)$. -/
theorem numDistinctParts_triangleMap_of_mem_triangle0 {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) (hp : 2 ≤ p.numDistinctParts) :
    (triangleMap p hp).numDistinctParts = p.numDistinctParts := by
  obtain ⟨a, b, c⟩ := tri0_rep hp0 hp
  exact numDistinctParts_eq_of_parts_sum _ _ a b c

/-- Explicit distinct parts of `triangleMap p hp` for `p ∈ triangle0 n`. -/
theorem partAt_triangleMap_of_mem_triangle0 {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n)
    (hp : 2 ≤ p.numDistinctParts) (i : Fin (triangleMap p hp).numDistinctParts) :
    partAt (triangleMap p hp) i = if h : i.1 + 1 < p.numDistinctParts then partAt p ⟨i.1 + 1, h⟩
      else p.largestPart - secondLargestPart p hp := by
  obtain ⟨hA, hmp, hp'⟩ := tri0_rep hp0 hp
  exact partAt_eq_of_parts_sum _ _ hA hmp hp' i

/-- Explicit multiplicities of `triangleMap p hp` for `p ∈ triangle0 n`. -/
theorem multAt_triangleMap_of_mem_triangle0 {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n)
    (hp : 2 ≤ p.numDistinctParts) (i : Fin (triangleMap p hp).numDistinctParts) :
    multAt (triangleMap p hp) i = if h : i.1 + 1 < p.numDistinctParts then
      if i.1 = 0 then largestMult p + secondLargestMult p hp else multAt p ⟨i.1 + 1, h⟩
      else largestMult p := by
  obtain ⟨hA, hmp, hp'⟩ := tri0_rep hp0 hp
  exact multAt_eq_of_parts_sum _ _ hA hmp hp' i

/-- Extremal parts and multiplicities of `triangleMap p hp` for `p ∈ triangle0 n`. -/
theorem tri0_extremal {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n)
    (hp : 2 ≤ p.numDistinctParts) :
    (triangleMap p hp).largestPart = secondLargestPart p hp ∧
    largestMult (triangleMap p hp) = largestMult p + secondLargestMult p hp ∧
    (triangleMap p hp).smallestPart = p.largestPart - secondLargestPart p hp ∧
    smallestMult (triangleMap p hp) = largestMult p := by
  obtain ⟨hA, hmp, hparts⟩ := tri0_rep hp0 hp
  exact ⟨by rw [largestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
            simp [show 0 + 1 < p.numDistinctParts by omega, secondLargestPart_def],
    by rw [largestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show 0 + 1 < p.numDistinctParts by omega],
    by rw [smallestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega],
    by rw [smallestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega]⟩

/-- For `p ∈ triangle0 n`, the penultimate part of `T₀(p)` equals `p.smallestPart`. -/
theorem penultimatePart_triangleMap_of_mem_triangle0 {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) (hp : 2 ≤ p.numDistinctParts) :
    penultimatePart (triangleMap p hp)
        (by rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp]; exact hp) =
      p.smallestPart := by
  obtain ⟨hA, hmp, hparts⟩ := tri0_rep hp0 hp
  rw [penultimatePart_eq_of_parts_sum _ _ hp hA hmp hparts]
  dsimp only
  have hlt : p.numDistinctParts - 2 + 1 < p.numDistinctParts := by omega
  rw [dite_eq_left hlt, ← partAt_last_eq_smallestPart p (by omega)]
  congr 1
  ext
  dsimp only
  omega

/-- For `p ∈ triangle0 n` with `dim ≥ 3`, the penultimate multiplicity of `T₀(p)` is `k_m`. -/
theorem penultimateMult_triangleMap_of_mem_triangle0_three_le {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) (hp3 : 3 ≤ p.numDistinctParts) :
    penultimateMult (triangleMap p (by omega))
        (by rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 (by omega)]; omega) =
      smallestMult p := by
  obtain ⟨hA, hmp, hparts⟩ := tri0_rep hp0 (by omega)
  rw [penultimateMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
  dsimp only
  have hlt : p.numDistinctParts - 2 + 1 < p.numDistinctParts := by omega
  rw [dite_eq_left hlt, ite_eq_right (by omega), ← multAt_last_eq_smallestMult p (by omega)]
  congr 1
  ext
  dsimp only
  omega

/-- $T_0$ maps $\triangle_0(n)$ into $M_0(n)$. -/
theorem triangleMap_mem_imageM0 {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) (hp : 2 ≤ p.numDistinctParts) : triangleMap p hp ∈ imageM0 n := by
  obtain ⟨_, hlm, _, hsm⟩ := tri0_extremal hp0 hp
  rw [mem_imageM0, hsm, hlm]
  exact Nat.lt_add_of_pos_right (secondLargestMult_pos hp)

/-- Covariance of `partAtReal` with `SlowTriangle.map0` on `triangle0 n`. -/
theorem partAtReal_triangleMap_of_mem_triangle0 {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n)
    (hp : 2 ≤ p.numDistinctParts) (i : Fin (triangleMap p hp).numDistinctParts) :
    partAtReal (triangleMap p hp) i =
      SlowTriangle.map0 hp (partAtReal p)
        (Fin.cast (numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp) i) := by
  rw [partAtReal_apply, partAt_triangleMap_of_mem_triangle0 hp0 hp]
  by_cases h : i.1 + 1 < p.numDistinctParts
  · rw [dite_eq_left h, SlowTriangle.map0_apply_of_lt hp (partAtReal p) (by dsimp; omega)]
    rfl
  · rw [dite_eq_right h, SlowTriangle.map0_apply_of_not_lt hp (partAtReal p) (by dsimp; omega)]
    have hle : secondLargestPart p hp ≤ p.largestPart := (secondLargestPart_lt_largestPart hp).le
    rw [Nat.cast_sub hle, partAtReal_apply, partAtReal_apply,
      partAt_zero_eq_largestPart p (by omega), ← secondLargestPart_def p hp]

/-- Canonical part-multiplicity representation of `triangleMap p hp` for `p ∈ triangle1 n`. -/
theorem tri1_rep {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n) (hp : 2 ≤ p.numDistinctParts) :
    let pv : Fin p.numDistinctParts → ℕ := fun i ↦
      if i.1 = 0 then p.largestPart - p.smallestPart else partAt p i
    let mv : Fin p.numDistinctParts → ℕ := fun i ↦
      if i.1 + 1 < p.numDistinctParts then multAt p i else largestMult p + smallestMult p
    StrictAnti pv ∧ (∀ i, 0 < mv i) ∧
      (triangleMap p hp).parts = ∑ i, Multiset.replicate (mv i) (pv i) := by
  intro pv mv
  have hn := pos_of_two_le_numDistinctParts hp
  have hgt := (mem_triangle1.mp hp1).2
  have hAnti : StrictAnti pv := fun i j hij ↦ by
    dsimp [pv]
    have hj0 : j.1 ≠ 0 := by change i.1 < j.1 at hij; omega
    rw [ite_eq_right hj0]
    split_ifs
    · refine lt_of_le_of_lt ?_ (by
        rw [secondLargestPart_def] at hgt
        omega : partAt p ⟨1, hp⟩ < p.largestPart - p.smallestPart)
      exact (strictAnti_partAt p).antitone (by change 1 ≤ j.1; omega)
    · exact strictAnti_partAt p hij
  have hmp : ∀ i, 0 < mv i := fun i ↦ by
    dsimp [mv]
    split_ifs
    · exact multAt_pos p i
    · exact Nat.add_pos_left (largestMult_pos hn p) _
  refine ⟨hAnti, hmp, ?_⟩
  rw [parts_triangleMap, triangleParts_of_gt hgt, parts_split_zero_last hp,
    add_assoc (Multiset.replicate (largestMult p) p.largestPart), add_tsub_cancel_left,
    sum_fin_split_zero_last hp (fun i ↦ Multiset.replicate (mv i) (pv i))]
  have h0 : Multiset.replicate (mv ⟨0, by omega⟩) (pv ⟨0, by omega⟩) =
      Multiset.replicate (largestMult p) (p.largestPart - p.smallestPart) := by
    simp [pv, mv, show 0 + 1 < p.numDistinctParts by omega, multAt_zero_eq_largestMult p (by omega)]
  have hl : Multiset.replicate (mv ⟨p.numDistinctParts - 1, by omega⟩)
      (pv ⟨p.numDistinctParts - 1, by omega⟩) =
      Multiset.replicate (largestMult p + smallestMult p) p.smallestPart := by
    simp [pv, mv, show p.numDistinctParts - 1 ≠ 0 by omega,
      partAt_last_eq_smallestPart p (by omega),
      show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega]
  have hm : ∑ j : Fin (p.numDistinctParts - 2),
      Multiset.replicate (mv ⟨j.1 + 1, by omega⟩) (pv ⟨j.1 + 1, by omega⟩) =
      ∑ j : Fin (p.numDistinctParts - 2),
        Multiset.replicate (multAt p ⟨j.1 + 1, by omega⟩) (partAt p ⟨j.1 + 1, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp [pv, mv, show j.1 + 1 + 1 < p.numDistinctParts by omega]
  rw [h0, hl, hm, Multiset.replicate_add]
  ac_rfl

/-- $T_1$ preserves partition dimension on $\triangle_1(n)$. -/
theorem numDistinctParts_triangleMap_of_mem_triangle1 {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) (hp : 2 ≤ p.numDistinctParts) :
    (triangleMap p hp).numDistinctParts = p.numDistinctParts := by
  obtain ⟨a, b, c⟩ := tri1_rep hp1 hp
  exact numDistinctParts_eq_of_parts_sum _ _ a b c

/-- Explicit distinct parts of `triangleMap p hp` for `p ∈ triangle1 n`. -/
theorem partAt_triangleMap_of_mem_triangle1 {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n)
    (hp : 2 ≤ p.numDistinctParts) (i : Fin (triangleMap p hp).numDistinctParts) :
    partAt (triangleMap p hp) i = if i.1 = 0 then p.largestPart - p.smallestPart
      else partAt p (Fin.cast (numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp) i) := by
  obtain ⟨hA, hmp, hparts⟩ := tri1_rep hp1 hp
  exact partAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Explicit multiplicities of `triangleMap p hp` for `p ∈ triangle1 n`. -/
theorem multAt_triangleMap_of_mem_triangle1 {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n)
    (hp : 2 ≤ p.numDistinctParts) (i : Fin (triangleMap p hp).numDistinctParts) :
    multAt (triangleMap p hp) i = if i.1 + 1 < p.numDistinctParts then
      multAt p (Fin.cast (numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp) i)
      else largestMult p + smallestMult p := by
  obtain ⟨hA, hmp, hparts⟩ := tri1_rep hp1 hp
  exact multAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Extremal parts and multiplicities of `triangleMap p hp` for `p ∈ triangle1 n`. -/
theorem tri1_extremal {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n)
    (hp : 2 ≤ p.numDistinctParts) :
    (triangleMap p hp).largestPart = p.largestPart - p.smallestPart ∧
    largestMult (triangleMap p hp) = largestMult p ∧
    (triangleMap p hp).smallestPart = p.smallestPart ∧
    smallestMult (triangleMap p hp) = largestMult p + smallestMult p := by
  obtain ⟨hA, hmp, hparts⟩ := tri1_rep hp1 hp
  exact ⟨by rw [largestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; simp,
    by rw [largestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show 0 + 1 < p.numDistinctParts by omega, multAt_zero_eq_largestMult p (by omega)],
    by rw [smallestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show p.numDistinctParts - 1 ≠ 0 by omega, partAt_last_eq_smallestPart p (by omega)],
    by rw [smallestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega]⟩

/-- For `p ∈ triangle1 n`, the second largest part of `T₁(p)` equals `p.secondLargestPart hp`. -/
theorem secondLargestPart_triangleMap_of_mem_triangle1 {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) (hp : 2 ≤ p.numDistinctParts) :
    secondLargestPart (triangleMap p hp)
        (by rw [numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp]; exact hp) =
      secondLargestPart p hp := by
  obtain ⟨hA, hmp, hparts⟩ := tri1_rep hp1 hp
  rw [secondLargestPart_eq_of_parts_sum _ _ hp hA hmp hparts]
  simp [secondLargestPart_def]

/-- For `p ∈ triangle1 n`, the second largest multiplicity of `T₁(p)` when `dim ≥ 3` is `k₂`. -/
theorem secondLargestMult_triangleMap_of_mem_triangle1_three_le {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) (hp3 : 3 ≤ p.numDistinctParts) :
    secondLargestMult (triangleMap p (by omega))
        (by rw [numDistinctParts_triangleMap_of_mem_triangle1 hp1 (by omega)]; omega) =
      secondLargestMult p (by omega) := by
  obtain ⟨hA, hmp, hparts⟩ := tri1_rep hp1 (by omega)
  rw [secondLargestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
  simp [secondLargestMult_def, show 1 + 1 < p.numDistinctParts by omega]

/-- $T_1$ maps $\triangle_1(n)$ into $M_1(n)$. -/
theorem triangleMap_mem_imageM1 {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) (hp : 2 ≤ p.numDistinctParts) : triangleMap p hp ∈ imageM1 n := by
  have hn := pos_of_two_le_numDistinctParts hp
  obtain ⟨_, hlm, _, hsm⟩ := tri1_extremal hp1 hp
  rw [mem_imageM1, hlm, hsm]
  exact Nat.lt_add_of_pos_right (smallestMult_pos hn p)

/-- Covariance of `partAtReal` with `SlowTriangle.map1` on `triangle1 n`. -/
theorem partAtReal_triangleMap_of_mem_triangle1 {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n)
    (hp : 2 ≤ p.numDistinctParts) (i : Fin (triangleMap p hp).numDistinctParts) :
    partAtReal (triangleMap p hp) i =
      SlowTriangle.map1 hp (partAtReal p)
        (Fin.cast (numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp) i) := by
  rw [partAtReal_apply, partAt_triangleMap_of_mem_triangle1 hp1 hp]
  by_cases h : i.1 = 0
  · rw [ite_eq_left h, show Fin.cast (numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp) i =
      ⟨0, by omega⟩ from Fin.ext h, SlowTriangle.map1_zero]
    have hle : p.smallestPart ≤ p.largestPart :=
      ((two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp).le
    rw [Nat.cast_sub hle, partAtReal_apply, partAtReal_apply,
      partAt_zero_eq_largestPart p (by omega), partAt_last_eq_smallestPart p (by omega)]
  · rw [ite_eq_right h, SlowTriangle.map1_of_ne_zero hp (partAtReal p) (by dsimp; omega)]
    rfl

/-- Canonical part-multiplicity representation of `triangleMap p` for `p ∈ triangleD n`, `m ≥ 3`.
-/
theorem triD3_rep {n : ℕ} {p : n.Partition} (hpD : p ∈ triangleD n)
    (hp3 : 3 ≤ p.numDistinctParts) :
    let pv : Fin (p.numDistinctParts - 1) → ℕ := fun i ↦ partAt p ⟨i.1 + 1, by omega⟩
    let mv : Fin (p.numDistinctParts - 1) → ℕ := fun i ↦
      if i.1 = 0 then largestMult p + secondLargestMult p (by omega)
      else if i.1 + 2 = p.numDistinctParts then largestMult p + smallestMult p
      else multAt p ⟨i.1 + 1, by omega⟩
    StrictAnti pv ∧ (∀ i, 0 < mv i) ∧
      (triangleMap p (by omega)).parts = ∑ i, Multiset.replicate (mv i) (pv i) := by
  intro pv mv
  have hn := pos_of_two_le_numDistinctParts (by omega : 2 ≤ p.numDistinctParts)
  have hAnti : StrictAnti pv := fun i j hij ↦
    strictAnti_partAt p (by change i.1 + 1 < j.1 + 1; exact Nat.succ_lt_succ hij)
  have hmp : ∀ i, 0 < mv i := fun i ↦ by
    dsimp [mv]
    split_ifs
    · exact Nat.add_pos_left (largestMult_pos hn p) _
    · exact Nat.add_pos_left (largestMult_pos hn p) _
    · exact multAt_pos p _
  refine ⟨hAnti, hmp, ?_⟩
  have heqD : p.largestPart = secondLargestPart p (by omega) + p.smallestPart :=
    (mem_triangleD.mp hpD).2
  rw [parts_triangleMap, triangleParts_of_le heqD.le,
    show p.largestPart - secondLargestPart p (by omega) = p.smallestPart by omega,
    parts_split_zero_one_last hp3, add_assoc (Multiset.replicate (largestMult p) p.largestPart),
    add_assoc (Multiset.replicate (largestMult p) p.largestPart), add_tsub_cancel_left,
    sum_fin_split_zero_last (by omega : 2 ≤ p.numDistinctParts - 1)
      (fun i ↦ Multiset.replicate (mv i) (pv i))]
  have h0 : Multiset.replicate (mv ⟨0, by omega⟩) (pv ⟨0, by omega⟩) = Multiset.replicate
      (largestMult p + secondLargestMult p (by omega)) (secondLargestPart p (by omega)) := by
    simp [pv, mv, secondLargestPart_def]
  have hl : Multiset.replicate (mv ⟨p.numDistinctParts - 1 - 1, by omega⟩)
      (pv ⟨p.numDistinctParts - 1 - 1, by omega⟩) =
      Multiset.replicate (largestMult p + smallestMult p) p.smallestPart := by
    dsimp only [pv, mv]
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      ← partAt_last_eq_smallestPart p (by omega)]
    congr 2
    ext
    dsimp only
    omega
  have hm : ∑ j : Fin (p.numDistinctParts - 1 - 2),
      Multiset.replicate (mv ⟨j.1 + 1, by omega⟩) (pv ⟨j.1 + 1, by omega⟩) =
      ∑ j : Fin (p.numDistinctParts - 3),
        Multiset.replicate (multAt p ⟨j.1 + 2, by omega⟩) (partAt p ⟨j.1 + 2, by omega⟩) := by
    rw [← Fin.sum_congr' (fun j : Fin (p.numDistinctParts - 3) ↦ _)
      (by omega : p.numDistinctParts - 1 - 2 = p.numDistinctParts - 3)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [pv, mv, show j.1 + 1 + 2 ≠ p.numDistinctParts by omega]
  rw [h0, hl, hm, Multiset.replicate_add, Multiset.replicate_add]
  ac_rfl

/-- Explicit parts formula for $T_D$ on dimension-two diagonal partitions `(2λ₂, λ₂) × [k₁, k₂]`.
-/
theorem parts_triangleMap_of_mem_triangleD_eq_two {n : ℕ} {p : n.Partition}
    (hpD : p ∈ triangleD n) (h2 : p.numDistinctParts = 2) :
    (triangleMap p h2.ge).parts =
      Multiset.replicate (2 * largestMult p + secondLargestMult p h2.ge)
        (secondLargestPart p h2.ge) := by
  have heqD : p.largestPart = secondLargestPart p h2.ge + p.smallestPart := (mem_triangleD.mp hpD).2
  have hzero : (∑ j : Fin (p.numDistinctParts - 2),
      Multiset.replicate (multAt p ⟨j.1 + 2, by omega⟩) (partAt p ⟨j.1 + 2, by omega⟩)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega
  have hparts := parts_split_zero_one h2.ge
  rw [hzero, add_zero] at hparts
  rw [parts_triangleMap, triangleParts_of_le heqD.le,
    show p.largestPart - secondLargestPart p h2.ge = p.smallestPart by omega,
    hparts, add_tsub_cancel_left,
    ← secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two h2,
    ← Multiset.replicate_add, ← Multiset.replicate_add]
  congr 1
  omega

/-- $T_D$ drops dimension by `1` on $\triangle_D(n)$. -/
theorem numDistinctParts_eq_succ_triangleMap_of_mem_triangleD {n : ℕ} {p : n.Partition}
    (hpD : p ∈ triangleD n) (hp : 2 ≤ p.numDistinctParts) :
    p.numDistinctParts = (triangleMap p hp).numDistinctParts + 1 := by
  rcases Nat.eq_or_lt_of_le hp with h2 | h3
  · have hparts : (triangleMap p hp).parts =
        ∑ _ : Fin 1, Multiset.replicate (2 * largestMult p + secondLargestMult p h2.symm.ge)
          (secondLargestPart p h2.symm.ge) := by
      simpa using parts_triangleMap_of_mem_triangleD_eq_two hpD h2.symm
    rw [numDistinctParts_eq_of_parts_sum _ _ (fun i j hij ↦ by omega)
      (fun _ ↦ Nat.add_pos_right _ (secondLargestMult_pos h2.symm.ge)) hparts]
    omega
  · obtain ⟨hA, hmp, hparts⟩ := triD3_rep hpD h3
    rw [numDistinctParts_eq_of_parts_sum _ _ hA hmp hparts]
    omega

/-- Explicit distinct parts of `T_D(p)` for `p ∈ triangleD n` and `dim ≥ 3`. -/
theorem partAt_triangleMap_of_mem_triangleD_three_le {n : ℕ} {p : n.Partition}
    (hpD : p ∈ triangleD n) (hp3 : 3 ≤ p.numDistinctParts)
    (i : Fin (triangleMap p (by omega)).numDistinctParts) :
    partAt (triangleMap p (by omega)) i = partAt p ⟨i.1 + 1, by
      have := numDistinctParts_eq_succ_triangleMap_of_mem_triangleD hpD (by omega); omega⟩ := by
  obtain ⟨hA, hmp, hparts⟩ := triD3_rep hpD hp3
  rw [partAt_eq_of_parts_sum _ _ hA hmp hparts i]
  rfl

/-- Explicit multiplicities of `T_D(p)` for `p ∈ triangleD n` and `dim ≥ 3`. -/
theorem multAt_triangleMap_of_mem_triangleD_three_le {n : ℕ} {p : n.Partition}
    (hpD : p ∈ triangleD n) (hp3 : 3 ≤ p.numDistinctParts)
    (i : Fin (triangleMap p (by omega)).numDistinctParts) :
    multAt (triangleMap p (by omega)) i =
      if i.1 = 0 then largestMult p + secondLargestMult p (by omega)
      else if i.1 + 2 = p.numDistinctParts then largestMult p + smallestMult p
      else multAt p ⟨i.1 + 1, by
        have := numDistinctParts_eq_succ_triangleMap_of_mem_triangleD hpD (by omega); omega⟩ := by
  obtain ⟨hA, hmp, hparts⟩ := triD3_rep hpD hp3
  rw [multAt_eq_of_parts_sum _ _ hA hmp hparts i]
  rfl

/-- `distinctPartsList` of `T_D(p)` is the tail of `p.distinctPartsList` for `p ∈ triangleD n`.
-/
theorem distinctPartsList_triangleMap_of_mem_triangleD {n : ℕ} {p : n.Partition}
    (hpD : p ∈ triangleD n) (hp : 2 ≤ p.numDistinctParts) :
    distinctPartsList (triangleMap p hp) = (distinctPartsList p).tail := by
  have hlen : (distinctPartsList p).length = p.numDistinctParts := length_distinctPartsList p
  rcases Nat.eq_or_lt_of_le hp with h2 | h3
  · have hparts : (triangleMap p hp).parts = ∑ _ : Fin 1, Multiset.replicate
        (2 * largestMult p + secondLargestMult p h2.symm.ge)
          (secondLargestPart p h2.symm.ge) := by
      simpa using parts_triangleMap_of_mem_triangleD_eq_two hpD h2.symm
    rw [distinctPartsList_eq_of_parts_sum _ _ (fun _ _ h ↦ by omega)
      (fun _ ↦ Nat.add_pos_right _ (secondLargestMult_pos h2.symm.ge)) hparts]
    refine List.ext_getElem (by simp [hlen, ← h2]) fun i hi _ ↦ ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [secondLargestPart_def, partAt_def]
  · obtain ⟨hA, hmp, hp'⟩ := triD3_rep hpD h3
    rw [distinctPartsList_eq_of_parts_sum _ _ hA hmp hp']
    apply List.ext_getElem <;> simp [hlen, partAt_def]

/-- `globalTriangleMap` preserves dimension on `triangle0Set`. -/
theorem numDistinctParts_globalTriangleMap_of_mem_triangle0Set
    {x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}} (hx : x.1 ∈ triangle0Set) :
    (globalTriangleMap x).2.numDistinctParts = x.1.2.numDistinctParts := by
  rcases x with ⟨⟨n, p⟩, hp⟩
  rw [numDistinctParts_def (globalTriangleMap _).2, parts_snd_globalTriangleMap,
    ← parts_triangleMap p hp, ← numDistinctParts_def]
  exact numDistinctParts_triangleMap_of_mem_triangle0
    (mem_triangle0.mpr (mem_triangle0Set.mp hx)) hp

/-- `globalTriangleMap` preserves dimension on `triangle1Set`. -/
theorem numDistinctParts_globalTriangleMap_of_mem_triangle1Set
    {x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}} (hx : x.1 ∈ triangle1Set) :
    (globalTriangleMap x).2.numDistinctParts = x.1.2.numDistinctParts := by
  rcases x with ⟨⟨n, p⟩, hp⟩
  rw [numDistinctParts_def (globalTriangleMap _).2, parts_snd_globalTriangleMap,
    ← parts_triangleMap p hp, ← numDistinctParts_def]
  exact numDistinctParts_triangleMap_of_mem_triangle1
    (mem_triangle1.mpr (mem_triangle1Set.mp hx)) hp

/-- `globalTriangleMap` reduces dimension by `1` on `triangleDSet`. -/
theorem numDistinctParts_eq_succ_globalTriangleMap_of_mem_triangleDSet
    {x : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}} (hx : x.1 ∈ triangleDSet) :
    x.1.2.numDistinctParts = (globalTriangleMap x).2.numDistinctParts + 1 := by
  rcases x with ⟨⟨n, p⟩, hp⟩
  rw [numDistinctParts_def (globalTriangleMap _).2, parts_snd_globalTriangleMap,
    ← parts_triangleMap p hp, ← numDistinctParts_def]
  exact numDistinctParts_eq_succ_triangleMap_of_mem_triangleD
    (mem_triangleD.mpr (mem_triangleDSet.mp hx)) hp

end Papers.arxiv_2212_02369
