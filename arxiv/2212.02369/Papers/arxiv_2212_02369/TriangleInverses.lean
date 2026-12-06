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

public import Papers.arxiv_2212_02369.TriangleMap

/-!
# Triangle Map Inverses, Bijections, Concatenation, and Diagonal Rigidity

Explicit inverses $T_0^{-1} : M_0 \to \triangle_0$ and $T_1^{-1} : M_1 \to \triangle_1$,
fiberwise and global bijections `triangle0EquivImageM0`, `triangle1EquivImageM1`,
`globalTriangle0EquivImageM0`, `globalTriangle1EquivImageM1`, the subset image operators
`triangle0Image` and `triangle1Image` yielding $p_S(n) = p_{T_i(S)}(n)$, concatenation semantics
on $\triangle_D$, the explicit non-injectivity witness for $T_D$ on partitions of `85`, and parts
and endpoint-multiplicity rigidity on $\triangle_D$.

## Main declarations

- `swapExtremal_parts_pos`, `swapExtremal_parts_sum`,
  `triangleInv0`, `triangleInv1`, `inv0_rep`,
  `inv1_rep`, `inv0_extremal`, `inv1_extremal`,
  `triangleInv0_mem_triangle0`, `triangleInv1_mem_triangle1`,
  `triangleInv0_triangleMap`, `triangleMap_triangleInv0`,
  `triangleInv1_triangleMap`, `triangleMap_triangleInv1`.
- `triangle0EquivImageM0`, `triangle1EquivImageM1`,
  `card_triangle0_eq_card_imageM0`, `card_triangle1_eq_card_imageM1`,
  `globalTriangle0EquivImageM0`, `globalTriangle1EquivImageM1`,
  `triangle0Image`, `triangle1Image`,
  `card_triangle0Image`, `card_triangle1Image`.
- `concat`, `triangle0Rest`, `triangle0Moved`,
  `triangle1Moved`, `triangle1Rest`,
  `concat_branches_eq_of_mem_triangleD`,
  `triangleD_noninjectivity_witness`,
  `eq_parts_of_mem_triangleD_of_triangleMap_eq`,
  `partAt_eq_of_mem_triangleD_of_triangleMap_eq`,
  `endpoint_mult_eq_of_mem_triangleD_of_triangleMap_eq`,
  `two_mul_largestMult_add_secondLargestMult_eq_of_mem_triangleD_of_triangleMap_eq`,
  `eq_of_mem_triangleDSet_of_globalTriangleMap_eq`,
  `partAt_eq_of_mem_triangleDSet_of_globalTriangleMap_eq`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`: Section 3.1 (Theorem 3.3), Section 3.2
(concatenation on $\triangle_D$ including `dim = 2`, non-injectivity witness, Proposition
3.4), and Section 4.2 ($p_{S_i}(n) = p_{T_i(S_i)}(n)$).

## Formalization Notes

Proposition 3.4 (l.326–332) prints $\lambda_1 + \lambda_2 = \mu_1 + \mu_2$ and
$\lambda_1 + \lambda_m = \mu_1 + \mu_m$ for $k_1 + k_2$ and $k_1 + k_m$, and omits the `3 ≤ m`
hypothesis; at `m = 2`, `(4, 2) × [1, 3]` and `(4, 2) × [2, 1]` both map under $T_D$ to
`(2) × [5]` while `1 + 3 ≠ 2 + 1`. Here we formalize the repaired `3 ≤ m` identity alongside the
exact `m = 2` invariant `2k₁ + k₂ = 2l₁ + l₂`. Also l.322 prints `[5, 3, 9]` for `[5, 4, 7]`.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Explicit Inverses $T_0^{-1}$ and $T_1^{-1}$ -/

private theorem replicate_smallestMult_add_largestMult_le_parts {n : ℕ} (q : n.Partition)
    (hq : 2 ≤ q.numDistinctParts) (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ smallestMult q)
    (hm₂ : m₂ ≤ largestMult q) :
    Multiset.replicate m₁ q.smallestPart + Multiset.replicate m₂ q.largestPart ≤ q.parts := by
  have hne : q.smallestPart ≠ q.largestPart :=
    ((two_le_numDistinctParts_iff_smallestPart_lt_largestPart q).mp hq).ne
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : q.smallestPart = a <;> by_cases h2 : q.largestPart = a
  · exact absurd (h1.trans h2.symm) hne
  · simp only [h1, h2, ite_true, ite_false, add_zero]
    rw [← h1, ← smallestMult_def]
    exact hm₁
  · simp only [h1, h2, ite_true, ite_false, zero_add]
    rw [← h2, ← largestMult_def]
    exact hm₂
  · simp [h1, h2]

/-- Positivity of parts after merging `m` smallest and `m` largest parts of `q`. -/
theorem swapExtremal_parts_pos {n : ℕ} (q : n.Partition) (hq : 2 ≤ q.numDistinctParts) (m : ℕ) :
    ∀ {a}, a ∈ q.parts - Multiset.replicate m q.smallestPart -
      Multiset.replicate m q.largestPart +
      Multiset.replicate m (q.largestPart + q.smallestPart) → 0 < a := fun {a} ha ↦ by
  have hn := pos_of_two_le_numDistinctParts hq
  rcases Multiset.mem_add.mp ha with ha1 | ha2
  · exact q.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _)
      (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha1))
  · rw [(Multiset.mem_replicate.mp ha2).2]
    exact Nat.add_pos_left (largestPart_pos hn q) _

/-- Sum preservation after merging `m` smallest and `m` largest parts of `q`. -/
theorem swapExtremal_parts_sum {n : ℕ} (q : n.Partition) (hq : 2 ≤ q.numDistinctParts)
    (m : ℕ) (hm1 : m ≤ smallestMult q) (hm2 : m ≤ largestMult q) :
    (q.parts - Multiset.replicate m q.smallestPart - Multiset.replicate m q.largestPart +
      Multiset.replicate m (q.largestPart + q.smallestPart)).sum = n := by
  have hle1 : Multiset.replicate m q.smallestPart ≤ q.parts :=
    ((Multiset.replicate_le_replicate _).mpr hm1).trans (replicate_smallestMult_le_parts q)
  have hsub : Multiset.replicate m q.largestPart ≤
      q.parts - Multiset.replicate m q.smallestPart := by
    rw [le_tsub_iff_right hle1, add_comm]
    exact replicate_smallestMult_add_largestMult_le_parts q hq m m hm1 hm2
  have h1 := congrArg Multiset.sum (tsub_add_cancel_of_le hsub)
  have h2 := congrArg Multiset.sum (tsub_add_cancel_of_le hle1)
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum, mul_add]
    at h1 h2 ⊢
  omega

/-- Explicit inverse $T_0^{-1} : M_0(n) \to \triangle_0(n)$. -/
@[expose] def triangleInv0 {n : ℕ} (q : n.Partition) (hq : q ∈ imageM0 n) : n.Partition where
  parts := q.parts - Multiset.replicate (smallestMult q) q.smallestPart -
    Multiset.replicate (smallestMult q) q.largestPart +
    Multiset.replicate (smallestMult q) (q.largestPart + q.smallestPart)
  parts_pos := swapExtremal_parts_pos q (two_le_numDistinctParts_of_mem_imageM0 hq) (smallestMult q)
  parts_sum := swapExtremal_parts_sum q (two_le_numDistinctParts_of_mem_imageM0 hq) (smallestMult q)
    le_rfl (mem_imageM0.mp hq).le

theorem triangleInv0_def {n : ℕ} (q : n.Partition) (hq : q ∈ imageM0 n) :
    triangleInv0 q hq =
      ⟨q.parts - Multiset.replicate (smallestMult q) q.smallestPart -
        Multiset.replicate (smallestMult q) q.largestPart +
        Multiset.replicate (smallestMult q) (q.largestPart + q.smallestPart),
        swapExtremal_parts_pos q (two_le_numDistinctParts_of_mem_imageM0 hq) (smallestMult q),
        swapExtremal_parts_sum q (two_le_numDistinctParts_of_mem_imageM0 hq) (smallestMult q)
          le_rfl (mem_imageM0.mp hq).le⟩ :=
  rfl

@[simp]
theorem parts_triangleInv0 {n : ℕ} (q : n.Partition) (hq : q ∈ imageM0 n) :
    (triangleInv0 q hq).parts = q.parts - Multiset.replicate (smallestMult q) q.smallestPart -
      Multiset.replicate (smallestMult q) q.largestPart +
      Multiset.replicate (smallestMult q) (q.largestPart + q.smallestPart) :=
  rfl

/-- Explicit inverse $T_1^{-1} : M_1(n) \to \triangle_1(n)$. -/
@[expose] def triangleInv1 {n : ℕ} (q : n.Partition) (hq : q ∈ imageM1 n) : n.Partition where
  parts := q.parts - Multiset.replicate (largestMult q) q.smallestPart -
    Multiset.replicate (largestMult q) q.largestPart +
    Multiset.replicate (largestMult q) (q.largestPart + q.smallestPart)
  parts_pos := swapExtremal_parts_pos q (two_le_numDistinctParts_of_mem_imageM1 hq) (largestMult q)
  parts_sum := swapExtremal_parts_sum q (two_le_numDistinctParts_of_mem_imageM1 hq) (largestMult q)
    (mem_imageM1.mp hq).le le_rfl

theorem triangleInv1_def {n : ℕ} (q : n.Partition) (hq : q ∈ imageM1 n) :
    triangleInv1 q hq =
      ⟨q.parts - Multiset.replicate (largestMult q) q.smallestPart -
        Multiset.replicate (largestMult q) q.largestPart +
        Multiset.replicate (largestMult q) (q.largestPart + q.smallestPart),
        swapExtremal_parts_pos q (two_le_numDistinctParts_of_mem_imageM1 hq) (largestMult q),
        swapExtremal_parts_sum q (two_le_numDistinctParts_of_mem_imageM1 hq) (largestMult q)
          (mem_imageM1.mp hq).le le_rfl⟩ :=
  rfl

@[simp]
theorem parts_triangleInv1 {n : ℕ} (q : n.Partition) (hq : q ∈ imageM1 n) :
    (triangleInv1 q hq).parts = q.parts - Multiset.replicate (largestMult q) q.smallestPart -
      Multiset.replicate (largestMult q) q.largestPart +
      Multiset.replicate (largestMult q) (q.largestPart + q.smallestPart) :=
  rfl

/-- Canonical part-multiplicity representation of `triangleInv0 q hq` for `q ∈ imageM0 n`. -/
theorem inv0_rep {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    let pv : Fin q.numDistinctParts → ℕ := fun i ↦
      if i.1 = 0 then q.largestPart + q.smallestPart else partAt q ⟨i.1 - 1, by omega⟩
    let mv : Fin q.numDistinctParts → ℕ := fun i ↦
      if i.1 = 0 then smallestMult q
      else if i.1 = 1 then largestMult q - smallestMult q else multAt q ⟨i.1 - 1, by omega⟩
    StrictAnti pv ∧ (∀ i, 0 < mv i) ∧
      (triangleInv0 q hq).parts = ∑ i, Multiset.replicate (mv i) (pv i) := by
  intro pv mv
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  have hn := pos_of_two_le_numDistinctParts h2
  have hlt := mem_imageM0.mp hq
  have hAnti : StrictAnti pv := fun i j hij ↦ by
    dsimp [pv]
    have hj0 : j.1 ≠ 0 := by change i.1 < j.1 at hij; omega
    rw [ite_eq_right hj0]
    split_ifs
    · refine lt_of_le_of_lt (b := q.largestPart) ?_
        (Nat.lt_add_of_pos_right (smallestPart_pos hn q))
      rw [← partAt_zero_eq_largestPart q (by omega)]
      exact (strictAnti_partAt q).antitone (by change 0 ≤ j.1 - 1; omega)
    · exact strictAnti_partAt q (by change i.1 - 1 < j.1 - 1; change i.1 < j.1 at hij; omega)
  have hmp : ∀ i, 0 < mv i := fun i ↦ by
    dsimp [mv]
    split_ifs
    · exact smallestMult_pos hn q
    · omega
    · exact multAt_pos q _
  refine ⟨hAnti, hmp, ?_⟩
  rw [parts_triangleInv0, parts_split_zero_last h2, add_tsub_cancel_right]
  have hsplit : Multiset.replicate (largestMult q) q.largestPart =
      Multiset.replicate (largestMult q - smallestMult q) q.largestPart +
        Multiset.replicate (smallestMult q) q.largestPart := by
    rw [← Multiset.replicate_add, Nat.sub_add_cancel hlt.le]
  rw [hsplit, add_right_comm, add_tsub_cancel_right,
    add_comm _ (Multiset.replicate (smallestMult q) (q.largestPart + q.smallestPart)), ← add_assoc,
    sum_fin_split_zero_one h2 (fun i ↦ Multiset.replicate (mv i) (pv i))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [pv, mv]
  · simp [pv, mv, partAt_zero_eq_largestPart q (by omega)]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [pv, mv]

/-- $T_0^{-1}$ preserves partition dimension on $M_0(n)$. -/
theorem numDistinctParts_triangleInv0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    (triangleInv0 q hq).numDistinctParts = q.numDistinctParts := by
  obtain ⟨hA, hmp, hparts⟩ := inv0_rep hq
  exact numDistinctParts_eq_of_parts_sum _ _ hA hmp hparts

/-- Explicit distinct parts of `triangleInv0 q hq` for `q ∈ imageM0 n`. -/
theorem partAt_triangleInv0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n)
    (i : Fin (triangleInv0 q hq).numDistinctParts) :
    partAt (triangleInv0 q hq) i = if i.1 = 0 then q.largestPart + q.smallestPart
      else partAt q ⟨i.1 - 1, by
        have := numDistinctParts_triangleInv0 hq; omega⟩ := by
  obtain ⟨hA, hmp, hparts⟩ := inv0_rep hq
  exact partAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Explicit multiplicities of `triangleInv0 q hq` for `q ∈ imageM0 n`. -/
theorem multAt_triangleInv0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n)
    (i : Fin (triangleInv0 q hq).numDistinctParts) :
    multAt (triangleInv0 q hq) i =
      if i.1 = 0 then smallestMult q
      else if i.1 = 1 then largestMult q - smallestMult q
      else multAt q ⟨i.1 - 1, by
        have := numDistinctParts_triangleInv0 hq; omega⟩ := by
  obtain ⟨hA, hmp, hparts⟩ := inv0_rep hq
  exact multAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Extremal parts and multiplicities of `triangleInv0 q hq` for `q ∈ imageM0 n`. -/
theorem inv0_extremal {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
    (triangleInv0 q hq).largestPart = q.largestPart + q.smallestPart ∧
    largestMult (triangleInv0 q hq) = smallestMult q ∧
    (triangleInv0 q hq).smallestPart = penultimatePart q h2 ∧
    smallestMult (triangleInv0 q hq) =
      if 3 ≤ q.numDistinctParts then penultimateMult q h2 else largestMult q - smallestMult q := by
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  obtain ⟨hA, hmp, hparts⟩ := inv0_rep hq
  refine ⟨by rw [largestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; simp,
    by rw [largestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; simp,
    by rw [smallestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show q.numDistinctParts - 1 ≠ 0 by omega, penultimatePart_def]
       congr 1,
    ?_⟩
  rw [smallestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
  dsimp only
  rw [ite_eq_right (by omega : q.numDistinctParts - 1 ≠ 0)]
  split_ifs with h1 h3
  · exfalso; omega
  · rfl
  · rw [penultimateMult_def]
    congr 1
  · exfalso; omega

/-- Second largest part of `triangleInv0 q hq` is `q.largestPart`. -/
theorem secondLargestPart_triangleInv0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    secondLargestPart (triangleInv0 q hq) (by
        rw [numDistinctParts_triangleInv0 hq]; exact two_le_numDistinctParts_of_mem_imageM0 hq) =
      q.largestPart := by
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  obtain ⟨hA, hmp, hparts⟩ := inv0_rep hq
  rw [secondLargestPart_eq_of_parts_sum _ _ h2 hA hmp hparts]
  simp [partAt_zero_eq_largestPart q (by omega)]

/-- Second largest multiplicity of `triangleInv0 q hq` is `q.largestMult - q.smallestMult`. -/
theorem secondLargestMult_triangleInv0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    secondLargestMult (triangleInv0 q hq) (by
        rw [numDistinctParts_triangleInv0 hq]; exact two_le_numDistinctParts_of_mem_imageM0 hq) =
      largestMult q - smallestMult q := by
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  obtain ⟨hA, hmp, hparts⟩ := inv0_rep hq
  rw [secondLargestMult_eq_of_parts_sum _ _ h2 hA hmp hparts]
  simp

/-- `triangleInv0` maps `imageM0 n` into `triangle0 n`. -/
theorem triangleInv0_mem_triangle0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    triangleInv0 q hq ∈ triangle0 n := by
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  obtain ⟨hlp, _, hsp, _⟩ := inv0_extremal hq
  have hsec := secondLargestPart_triangleInv0 hq
  have hsml : penultimatePart q h2 > q.smallestPart := smallestPart_lt_penultimatePart h2
  rw [mem_triangle0]
  refine ⟨by rw [numDistinctParts_triangleInv0 hq]; exact h2, ?_⟩
  rw [hlp, hsec, hsp]
  omega

/-- Canonical part-multiplicity representation of `triangleInv1 q hq` for `q ∈ imageM1 n`. -/
theorem inv1_rep {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    let pv : Fin q.numDistinctParts → ℕ := fun i ↦
      if i.1 = 0 then q.largestPart + q.smallestPart else partAt q i
    let mv : Fin q.numDistinctParts → ℕ := fun i ↦
      if i.1 + 1 < q.numDistinctParts then multAt q i else smallestMult q - largestMult q
    StrictAnti pv ∧ (∀ i, 0 < mv i) ∧
      (triangleInv1 q hq).parts = ∑ i, Multiset.replicate (mv i) (pv i) := by
  intro pv mv
  have h2 := two_le_numDistinctParts_of_mem_imageM1 hq
  have hn := pos_of_two_le_numDistinctParts h2
  have hlt := mem_imageM1.mp hq
  have hAnti : StrictAnti pv := fun i j hij ↦ by
    dsimp [pv]
    have hj0 : j.1 ≠ 0 := by change i.1 < j.1 at hij; omega
    rw [ite_eq_right hj0]
    split_ifs
    · refine lt_of_le_of_lt (b := q.largestPart) ?_
        (Nat.lt_add_of_pos_right (smallestPart_pos hn q))
      rw [← partAt_zero_eq_largestPart q (by omega)]
      exact (strictAnti_partAt q).antitone (by change 0 ≤ j.1; omega)
    · exact strictAnti_partAt q hij
  have hmp : ∀ i, 0 < mv i := fun i ↦ by
    dsimp [mv]
    split_ifs
    · exact multAt_pos q i
    · omega
  refine ⟨hAnti, hmp, ?_⟩
  rw [parts_triangleInv1, parts_split_zero_last h2, tsub_right_comm, add_assoc,
    add_tsub_cancel_left]
  have hsplit : Multiset.replicate (smallestMult q) q.smallestPart =
      Multiset.replicate (smallestMult q - largestMult q) q.smallestPart +
        Multiset.replicate (largestMult q) q.smallestPart := by
    rw [← Multiset.replicate_add, Nat.sub_add_cancel hlt.le]
  rw [hsplit, ← add_assoc, add_tsub_cancel_right,
    add_comm _ (Multiset.replicate (largestMult q) (q.largestPart + q.smallestPart)), ← add_assoc,
    sum_fin_split_zero_last h2 (fun i ↦ Multiset.replicate (mv i) (pv i))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [pv, mv, show 0 + 1 < q.numDistinctParts by omega, multAt_zero_eq_largestMult q (by omega)]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp [pv, mv, show j.1 + 1 + 1 < q.numDistinctParts by omega]
  · simp [pv, mv, show q.numDistinctParts - 1 ≠ 0 by omega,
      show ¬ (q.numDistinctParts - 1 + 1 < q.numDistinctParts) by omega,
      partAt_last_eq_smallestPart q (by omega)]

/-- $T_1^{-1}$ preserves partition dimension on $M_1(n)$. -/
theorem numDistinctParts_triangleInv1 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    (triangleInv1 q hq).numDistinctParts = q.numDistinctParts := by
  obtain ⟨hA, hmp, hparts⟩ := inv1_rep hq
  exact numDistinctParts_eq_of_parts_sum _ _ hA hmp hparts

/-- Explicit distinct parts of `triangleInv1 q hq` for `q ∈ imageM1 n`. -/
theorem partAt_triangleInv1 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n)
    (i : Fin (triangleInv1 q hq).numDistinctParts) :
    partAt (triangleInv1 q hq) i = if i.1 = 0 then q.largestPart + q.smallestPart
      else partAt q (Fin.cast (numDistinctParts_triangleInv1 hq) i) := by
  obtain ⟨hA, hmp, hparts⟩ := inv1_rep hq
  exact partAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Explicit multiplicities of `triangleInv1 q hq` for `q ∈ imageM1 n`. -/
theorem multAt_triangleInv1 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n)
    (i : Fin (triangleInv1 q hq).numDistinctParts) :
    multAt (triangleInv1 q hq) i = if i.1 + 1 < q.numDistinctParts then
      multAt q (Fin.cast (numDistinctParts_triangleInv1 hq) i)
      else smallestMult q - largestMult q := by
  obtain ⟨hA, hmp, hparts⟩ := inv1_rep hq
  exact multAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Extremal parts and multiplicities of `triangleInv1 q hq` for `q ∈ imageM1 n`. -/
theorem inv1_extremal {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    (triangleInv1 q hq).largestPart = q.largestPart + q.smallestPart ∧
    largestMult (triangleInv1 q hq) = largestMult q ∧
    (triangleInv1 q hq).smallestPart = q.smallestPart ∧
    smallestMult (triangleInv1 q hq) = smallestMult q - largestMult q := by
  have h2 := two_le_numDistinctParts_of_mem_imageM1 hq
  obtain ⟨hA, hmp, hparts⟩ := inv1_rep hq
  exact ⟨by rw [largestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; simp,
    by rw [largestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show 0 + 1 < q.numDistinctParts by omega, multAt_zero_eq_largestMult q (by omega)],
    by rw [smallestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show q.numDistinctParts - 1 ≠ 0 by omega, partAt_last_eq_smallestPart q (by omega)],
    by rw [smallestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show ¬ (q.numDistinctParts - 1 + 1 < q.numDistinctParts) by omega]⟩

/-- Second largest part of `triangleInv1 q hq` is `q.secondLargestPart`. -/
theorem secondLargestPart_triangleInv1 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    secondLargestPart (triangleInv1 q hq) (by
        rw [numDistinctParts_triangleInv1 hq]; exact two_le_numDistinctParts_of_mem_imageM1 hq) =
      secondLargestPart q (two_le_numDistinctParts_of_mem_imageM1 hq) := by
  have h2 := two_le_numDistinctParts_of_mem_imageM1 hq
  obtain ⟨hA, hmp, hparts⟩ := inv1_rep hq
  rw [secondLargestPart_eq_of_parts_sum _ _ h2 hA hmp hparts]
  simp [secondLargestPart_def]

/-- Second largest multiplicity of `triangleInv1 q hq` when `3 ≤ dim` is `q.secondLargestMult`. -/
theorem secondLargestMult_triangleInv1_three_le {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n)
    (hq3 : 3 ≤ q.numDistinctParts) :
    secondLargestMult (triangleInv1 q hq)
        (by rw [numDistinctParts_triangleInv1 hq]; omega) =
      secondLargestMult q (by omega) := by
  obtain ⟨hA, hmp, hparts⟩ := inv1_rep hq
  rw [secondLargestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
  simp [secondLargestMult_def, show 1 + 1 < q.numDistinctParts by omega]

/-- `triangleInv1` maps `imageM1 n` into `triangle1 n`. -/
theorem triangleInv1_mem_triangle1 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    triangleInv1 q hq ∈ triangle1 n := by
  have h2 := two_le_numDistinctParts_of_mem_imageM1 hq
  obtain ⟨hlp, _, hsp, _⟩ := inv1_extremal hq
  have hsec := secondLargestPart_triangleInv1 hq
  have hlt : secondLargestPart q h2 < q.largestPart := secondLargestPart_lt_largestPart h2
  rw [mem_triangle1]
  refine ⟨by rw [numDistinctParts_triangleInv1 hq]; exact h2, ?_⟩
  rw [hlp, hsec, hsp]
  omega

/-- Left inverse identity `T₀⁻¹ (T₀ p) = p` on `triangle0 n`. -/
theorem triangleInv0_triangleMap {n : ℕ} {p : n.Partition} (hp0 : p ∈ triangle0 n)
    (hp : 2 ≤ p.numDistinctParts) :
    triangleInv0 (triangleMap p hp) (triangleMap_mem_imageM0 hp0 hp) = p := by
  obtain ⟨hlp, _, hsp, hsm⟩ := tri0_extremal hp0 hp
  apply Nat.Partition.ext
  rw [parts_triangleInv0, hsm, hsp, hlp, parts_triangleMap,
    triangleParts_of_le (mem_triangle0.mp hp0).2.le,
    Nat.add_sub_of_le (secondLargestPart_lt_largestPart hp).le, add_tsub_cancel_right,
    add_tsub_cancel_right, tsub_add_cancel_of_le (replicate_largestMult_le_parts p)]

/-- Right inverse identity `T₀ (T₀⁻¹ q) = q` on `imageM0 n`. -/
theorem triangleMap_triangleInv0 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM0 n) :
    triangleMap (triangleInv0 q hq)
      (two_le_numDistinctParts_of_mem_triangle0 (triangleInv0_mem_triangle0 hq)) = q := by
  apply Nat.Partition.ext
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  have hp0 := triangleInv0_mem_triangle0 hq
  have h2' : 2 ≤ (triangleInv0 q hq).numDistinctParts := by
    rw [numDistinctParts_triangleInv0 hq]; exact h2
  obtain ⟨hlp, hlm, _, _⟩ := inv0_extremal hq
  have hsp := secondLargestPart_triangleInv0 hq
  have hle' : (triangleInv0 q hq).largestPart ≤
      secondLargestPart (triangleInv0 q hq) h2' + (triangleInv0 q hq).smallestPart :=
    (mem_triangle0.mp hp0).2.le
  rw [parts_triangleMap, triangleParts_of_le hle', hlp, hsp, hlm,
    parts_triangleInv0, Nat.add_sub_cancel_left, add_tsub_cancel_right]
  have hle1 : Multiset.replicate (smallestMult q) q.largestPart ≤
      q.parts - Multiset.replicate (smallestMult q) q.smallestPart := by
    rw [le_tsub_iff_right (replicate_smallestMult_le_parts q), add_comm]
    exact replicate_smallestMult_add_largestMult_le_parts q h2 _ _ le_rfl (mem_imageM0.mp hq).le
  rw [tsub_add_cancel_of_le hle1, tsub_add_cancel_of_le (replicate_smallestMult_le_parts q)]

/-- Left inverse identity `T₁⁻¹ (T₁ p) = p` on `triangle1 n`. -/
theorem triangleInv1_triangleMap {n : ℕ} {p : n.Partition} (hp1 : p ∈ triangle1 n)
    (hp : 2 ≤ p.numDistinctParts) :
    triangleInv1 (triangleMap p hp) (triangleMap_mem_imageM1 hp1 hp) = p := by
  obtain ⟨hlp, hlm, hsp, _⟩ := tri1_extremal hp1 hp
  apply Nat.Partition.ext
  have hltm := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp
  rw [parts_triangleInv1, hlm, hlp, hsp, parts_triangleMap,
    triangleParts_of_gt (mem_triangle1.mp hp1).2, Nat.sub_add_cancel hltm.le, add_tsub_cancel_right,
    add_tsub_cancel_right, tsub_add_cancel_of_le (replicate_largestMult_le_parts p)]

/-- Right inverse identity `T₁ (T₁⁻¹ q) = q` on `imageM1 n`. -/
theorem triangleMap_triangleInv1 {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    triangleMap (triangleInv1 q hq)
      (two_le_numDistinctParts_of_mem_triangle1 (triangleInv1_mem_triangle1 hq)) = q := by
  apply Nat.Partition.ext
  have h2 := two_le_numDistinctParts_of_mem_imageM1 hq
  have hp1 := triangleInv1_mem_triangle1 hq
  obtain ⟨hlp, hlm, hsm, _⟩ := inv1_extremal hq
  have hle0 : Multiset.replicate (largestMult q) q.smallestPart ≤ q.parts :=
    ((Multiset.replicate_le_replicate _).mpr (mem_imageM1.mp hq).le).trans
      (replicate_smallestMult_le_parts q)
  have hle1 : Multiset.replicate (largestMult q) q.largestPart ≤ q.parts -
      Multiset.replicate (largestMult q) q.smallestPart := by
    rw [le_tsub_iff_right hle0, add_comm]
    exact replicate_smallestMult_add_largestMult_le_parts q h2 _ _ (mem_imageM1.mp hq).le le_rfl
  rw [parts_triangleMap, triangleParts_of_gt (mem_triangle1.mp hp1).2, hlp, hsm, hlm,
    parts_triangleInv1, Nat.add_sub_cancel_right, add_tsub_cancel_right,
    tsub_add_cancel_of_le hle1, tsub_add_cancel_of_le hle0]

/-- Injectivity of `triangleMap` on `triangle0 n`. -/
theorem triangleMap_inj_of_mem_triangle0 {n : ℕ} {p q : n.Partition}
    (hp0 : p ∈ triangle0 n) (hq0 : q ∈ triangle0 n)
    (hp : 2 ≤ p.numDistinctParts) (hq : 2 ≤ q.numDistinctParts)
    (hT : triangleMap p hp = triangleMap q hq) : p = q := by
  have hi : triangleInv0 (triangleMap p hp) (triangleMap_mem_imageM0 hp0 hp) =
      triangleInv0 (triangleMap q hq) (triangleMap_mem_imageM0 hq0 hq) := by
    apply Nat.Partition.ext
    simp [parts_triangleInv0, hT]
  rwa [triangleInv0_triangleMap hp0 hp, triangleInv0_triangleMap hq0 hq] at hi

/-- Injectivity of `triangleMap` on `triangle1 n`. -/
theorem triangleMap_inj_of_mem_triangle1 {n : ℕ} {p q : n.Partition}
    (hp1 : p ∈ triangle1 n) (hq1 : q ∈ triangle1 n)
    (hp : 2 ≤ p.numDistinctParts) (hq : 2 ≤ q.numDistinctParts)
    (hT : triangleMap p hp = triangleMap q hq) : p = q := by
  have hi : triangleInv1 (triangleMap p hp) (triangleMap_mem_imageM1 hp1 hp) =
      triangleInv1 (triangleMap q hq) (triangleMap_mem_imageM1 hq1 hq) := by
    apply Nat.Partition.ext
    simp [parts_triangleInv1, hT]
  rwa [triangleInv1_triangleMap hp1 hp, triangleInv1_triangleMap hq1 hq] at hi

/-! ### Bijections and Subset Image Cardinalities -/

/-- Fiberwise bijection $T_0 : \triangle_0(n) \simeq M_0(n)$ on partitions of `n`. -/
@[expose] def triangle0EquivImageM0 (n : ℕ) : ↥(triangle0 n) ≃ ↥(imageM0 n) where
  toFun p := ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 p.2),
    triangleMap_mem_imageM0 p.2 _⟩
  invFun q := ⟨triangleInv0 q.1 q.2, triangleInv0_mem_triangle0 q.2⟩
  left_inv p := Subtype.ext (triangleInv0_triangleMap p.2 _)
  right_inv q := Subtype.ext (triangleMap_triangleInv0 q.2)

@[simp]
theorem triangle0EquivImageM0_apply (n : ℕ) (p : ↥(triangle0 n)) :
    triangle0EquivImageM0 n p =
      ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 p.2),
        triangleMap_mem_imageM0 p.2 _⟩ :=
  rfl

@[simp]
theorem triangle0EquivImageM0_symm_apply (n : ℕ) (q : ↥(imageM0 n)) :
    (triangle0EquivImageM0 n).symm q = ⟨triangleInv0 q.1 q.2, triangleInv0_mem_triangle0 q.2⟩ :=
  rfl

/-- Cardinality equality between $\triangle_0(n)$ and $M_0(n)$. -/
theorem card_triangle0_eq_card_imageM0 (n : ℕ) : (triangle0 n).card = (imageM0 n).card := by
  rw [← Fintype.card_coe (triangle0 n), ← Fintype.card_coe (imageM0 n)]
  exact Fintype.card_congr (triangle0EquivImageM0 n)

/-- Fiberwise bijection $T_1 : \triangle_1(n) \simeq M_1(n)$ on partitions of `n`. -/
@[expose] def triangle1EquivImageM1 (n : ℕ) : ↥(triangle1 n) ≃ ↥(imageM1 n) where
  toFun p := ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 p.2),
    triangleMap_mem_imageM1 p.2 _⟩
  invFun q := ⟨triangleInv1 q.1 q.2, triangleInv1_mem_triangle1 q.2⟩
  left_inv p := Subtype.ext (triangleInv1_triangleMap p.2 _)
  right_inv q := Subtype.ext (triangleMap_triangleInv1 q.2)

@[simp]
theorem triangle1EquivImageM1_apply (n : ℕ) (p : ↥(triangle1 n)) :
    triangle1EquivImageM1 n p =
      ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 p.2),
        triangleMap_mem_imageM1 p.2 _⟩ :=
  rfl

@[simp]
theorem triangle1EquivImageM1_symm_apply (n : ℕ) (q : ↥(imageM1 n)) :
    (triangle1EquivImageM1 n).symm q = ⟨triangleInv1 q.1 q.2, triangleInv1_mem_triangle1 q.2⟩ :=
  rfl

/-- Cardinality equality between $\triangle_1(n)$ and $M_1(n)$. -/
theorem card_triangle1_eq_card_imageM1 (n : ℕ) : (triangle1 n).card = (imageM1 n).card := by
  rw [← Fintype.card_coe (triangle1 n), ← Fintype.card_coe (imageM1 n)]
  exact Fintype.card_congr (triangle1EquivImageM1 n)

/-- The forward image $T_0(S)$ of a finset $S \subseteq \triangle_0(n)$ (intersected with
$\triangle_0(n)$). -/
@[expose] def triangle0Image {n : ℕ} (S : Finset n.Partition) : Finset n.Partition :=
  (S ∩ triangle0 n).attach.image fun p ↦
    triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (Finset.mem_inter.mp p.2).2)

theorem triangle0Image_def {n : ℕ} (S : Finset n.Partition) :
    triangle0Image S = (S ∩ triangle0 n).attach.image fun p ↦
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (Finset.mem_inter.mp p.2).2) :=
  rfl

@[simp]
theorem mem_triangle0Image {n : ℕ} {S : Finset n.Partition} {q : n.Partition} :
    q ∈ triangle0Image S ↔ ∃ p ∈ S, ∃ hp0 : p ∈ triangle0 n,
      triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) = q := by
  rw [triangle0Image_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp⟩, _, rfl⟩
    obtain ⟨hpS, hp0⟩ := Finset.mem_inter.mp hp
    exact ⟨p, hpS, hp0, rfl⟩
  · rintro ⟨p, hpS, hp0, rfl⟩
    exact ⟨⟨p, Finset.mem_inter.mpr ⟨hpS, hp0⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Inverse filter characterization of `triangle0Image`. -/
theorem mem_triangle0Image_iff_inv {n : ℕ} {S : Finset n.Partition} {q : n.Partition} :
    q ∈ triangle0Image S ↔ ∃ hq : q ∈ imageM0 n, triangleInv0 q hq ∈ S := by
  rw [mem_triangle0Image]
  constructor
  · rintro ⟨p, hpS, hp0, rfl⟩
    refine ⟨triangleMap_mem_imageM0 hp0 _, ?_⟩
    rwa [triangleInv0_triangleMap hp0 _]
  · rintro ⟨hq, hinv⟩
    exact ⟨triangleInv0 q hq, hinv, triangleInv0_mem_triangle0 hq, triangleMap_triangleInv0 hq⟩

/-- Every subset $S \subseteq \triangle_0(n)$ satisfies $p_S(n) = p_{T_0(S)}(n)$. -/
theorem card_triangle0Image {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle0 n) :
    (triangle0Image S).card = S.card := by
  have hinter : S ∩ triangle0 n = S := Finset.inter_eq_left.mpr hS
  rw [triangle0Image_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, hinter]
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hT
    have hp0 := (Finset.mem_inter.mp hp).2
    have hq0 := (Finset.mem_inter.mp hq).2
    exact Subtype.ext (triangleMap_inj_of_mem_triangle0 hp0 hq0 _ _ hT)

/-- The forward image $T_1(S)$ of a finset $S \subseteq \triangle_1(n)$ (intersected with
$\triangle_1(n)$). -/
@[expose] def triangle1Image {n : ℕ} (S : Finset n.Partition) : Finset n.Partition :=
  (S ∩ triangle1 n).attach.image fun p ↦
    triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (Finset.mem_inter.mp p.2).2)

theorem triangle1Image_def {n : ℕ} (S : Finset n.Partition) :
    triangle1Image S = (S ∩ triangle1 n).attach.image fun p ↦
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (Finset.mem_inter.mp p.2).2) :=
  rfl

@[simp]
theorem mem_triangle1Image {n : ℕ} {S : Finset n.Partition} {q : n.Partition} :
    q ∈ triangle1Image S ↔ ∃ p ∈ S, ∃ hp1 : p ∈ triangle1 n,
      triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) = q := by
  rw [triangle1Image_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp⟩, _, rfl⟩
    obtain ⟨hpS, hp1⟩ := Finset.mem_inter.mp hp
    exact ⟨p, hpS, hp1, rfl⟩
  · rintro ⟨p, hpS, hp1, rfl⟩
    exact ⟨⟨p, Finset.mem_inter.mpr ⟨hpS, hp1⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Inverse filter characterization of `triangle1Image`. -/
theorem mem_triangle1Image_iff_inv {n : ℕ} {S : Finset n.Partition} {q : n.Partition} :
    q ∈ triangle1Image S ↔ ∃ hq : q ∈ imageM1 n, triangleInv1 q hq ∈ S := by
  rw [mem_triangle1Image]
  constructor
  · rintro ⟨p, hpS, hp1, rfl⟩
    refine ⟨triangleMap_mem_imageM1 hp1 _, ?_⟩
    rwa [triangleInv1_triangleMap hp1 _]
  · rintro ⟨hq, hinv⟩
    exact ⟨triangleInv1 q hq, hinv, triangleInv1_mem_triangle1 hq, triangleMap_triangleInv1 hq⟩

/-- Every subset $S \subseteq \triangle_1(n)$ satisfies $p_S(n) = p_{T_1(S)}(n)$. -/
theorem card_triangle1Image {n : ℕ} {S : Finset n.Partition} (hS : S ⊆ triangle1 n) :
    (triangle1Image S).card = S.card := by
  have hinter : S ∩ triangle1 n = S := Finset.inter_eq_left.mpr hS
  rw [triangle1Image_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, hinter]
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hT
    have hp1 := (Finset.mem_inter.mp hp).2
    have hq1 := (Finset.mem_inter.mp hq).2
    exact Subtype.ext (triangleMap_inj_of_mem_triangle1 hp1 hq1 _ _ hT)

/-- Membership transfer for `imageM0` across partitions with identical `parts`. -/
theorem mem_imageM0_of_parts_eq {n m : ℕ} {p : n.Partition} {q : m.Partition}
    (hp : p ∈ imageM0 n) (hq : q.parts = p.parts) : q ∈ imageM0 m := by
  simpa [mem_imageM0, smallestMult_def, largestMult_def, smallestPart_def, largestPart_def, hq]
    using hp

/-- Membership transfer for `imageM1` across partitions with identical `parts`. -/
theorem mem_imageM1_of_parts_eq {n m : ℕ} {p : n.Partition} {q : m.Partition}
    (hp : p ∈ imageM1 n) (hq : q.parts = p.parts) : q ∈ imageM1 m := by
  simpa [mem_imageM1, smallestMult_def, largestMult_def, smallestPart_def, largestPart_def, hq]
    using hp

/-- Global bijection $T_0 : \triangle_0 \simeq M_0$ across all partition sizes. -/
@[expose] def globalTriangle0EquivImageM0 : ↥triangle0Set ≃ ↥imageM0Set where
  toFun x := ⟨globalTriangleMap ⟨x.1, two_le_numDistinctParts_of_mem_triangle0 (mem_triangle0.mpr
      (mem_triangle0Set.mp x.2))⟩, mem_imageM0Set.mpr (mem_imageM0.mp (mem_imageM0_of_parts_eq
      (triangleMap_mem_imageM0 (mem_triangle0.mpr (mem_triangle0Set.mp x.2))
        (two_le_numDistinctParts_of_mem_triangle0 (mem_triangle0.mpr (mem_triangle0Set.mp x.2))))
      rfl))⟩
  invFun y := ⟨⟨y.1.1, triangleInv0 y.1.2 (mem_imageM0.mpr (mem_imageM0Set.mp y.2))⟩,
    mem_triangle0Set.mpr (mem_triangle0.mp
      (triangleInv0_mem_triangle0 (mem_imageM0.mpr (mem_imageM0Set.mp y.2))))⟩
  left_inv x := by
    rcases x with ⟨⟨n, p⟩, hx⟩
    refine Subtype.ext (sigma_partition_ext ?_)
    have hp0 : p ∈ triangle0 n := mem_triangle0.mpr (mem_triangle0Set.mp hx)
    simp only [parts_triangleInv0, smallestMult_def, smallestPart_def, largestPart_def,
      parts_snd_globalTriangleMap, ← parts_triangleMap p _]
    exact congrArg Nat.Partition.parts (triangleInv0_triangleMap hp0 _)
  right_inv y := by
    rcases y with ⟨⟨n, q⟩, hy⟩
    refine Subtype.ext (sigma_partition_ext ?_)
    change (globalTriangleMap ⟨⟨n, _⟩, _⟩).2.parts = q.parts
    rw [parts_snd_globalTriangleMap, ← parts_triangleMap]
    exact congrArg Nat.Partition.parts (triangleMap_triangleInv0
      (mem_imageM0.mpr (mem_imageM0Set.mp hy)))

@[simp]
theorem coe_globalTriangle0EquivImageM0_apply (x : ↥triangle0Set) :
    (globalTriangle0EquivImageM0 x : Σ n : ℕ, n.Partition) = globalTriangleMap ⟨x.1,
      two_le_numDistinctParts_of_mem_triangle0
        (mem_triangle0.mpr (mem_triangle0Set.mp x.2))⟩ :=
  rfl

@[simp]
theorem coe_globalTriangle0EquivImageM0_symm_apply (y : ↥imageM0Set) :
    ((globalTriangle0EquivImageM0).symm y : Σ n : ℕ, n.Partition) =
      ⟨y.1.1, triangleInv0 y.1.2 (mem_imageM0.mpr (mem_imageM0Set.mp y.2))⟩ :=
  rfl

/-- Global bijection $T_1 : \triangle_1 \simeq M_1$ across all partition sizes. -/
@[expose] def globalTriangle1EquivImageM1 : ↥triangle1Set ≃ ↥imageM1Set where
  toFun x := ⟨globalTriangleMap ⟨x.1, two_le_numDistinctParts_of_mem_triangle1 (mem_triangle1.mpr
      (mem_triangle1Set.mp x.2))⟩, mem_imageM1Set.mpr (mem_imageM1.mp (mem_imageM1_of_parts_eq
      (triangleMap_mem_imageM1 (mem_triangle1.mpr (mem_triangle1Set.mp x.2))
        (two_le_numDistinctParts_of_mem_triangle1 (mem_triangle1.mpr (mem_triangle1Set.mp x.2))))
      rfl))⟩
  invFun y := ⟨⟨y.1.1, triangleInv1 y.1.2 (mem_imageM1.mpr (mem_imageM1Set.mp y.2))⟩,
    mem_triangle1Set.mpr (mem_triangle1.mp
      (triangleInv1_mem_triangle1 (mem_imageM1.mpr (mem_imageM1Set.mp y.2))))⟩
  left_inv x := by
    rcases x with ⟨⟨n, p⟩, hx⟩
    refine Subtype.ext (sigma_partition_ext ?_)
    have hp1 : p ∈ triangle1 n := mem_triangle1.mpr (mem_triangle1Set.mp hx)
    simp only [parts_triangleInv1, largestMult_def, smallestPart_def, largestPart_def,
      parts_snd_globalTriangleMap, ← parts_triangleMap p _]
    exact congrArg Nat.Partition.parts (triangleInv1_triangleMap hp1 _)
  right_inv y := by
    rcases y with ⟨⟨n, q⟩, hy⟩
    refine Subtype.ext (sigma_partition_ext ?_)
    change (globalTriangleMap ⟨⟨n, _⟩, _⟩).2.parts = q.parts
    rw [parts_snd_globalTriangleMap, ← parts_triangleMap]
    exact congrArg Nat.Partition.parts
      (triangleMap_triangleInv1 (mem_imageM1.mpr (mem_imageM1Set.mp hy)))

@[simp]
theorem coe_globalTriangle1EquivImageM1_apply (x : ↥triangle1Set) :
    (globalTriangle1EquivImageM1 x : Σ n : ℕ, n.Partition) = globalTriangleMap ⟨x.1,
      two_le_numDistinctParts_of_mem_triangle1 (mem_triangle1.mpr (mem_triangle1Set.mp x.2))⟩ :=
  rfl

@[simp]
theorem coe_globalTriangle1EquivImageM1_symm_apply (y : ↥imageM1Set) :
    ((globalTriangle1EquivImageM1).symm y : Σ n : ℕ, n.Partition) =
      ⟨y.1.1, triangleInv1 y.1.2 (mem_imageM1.mpr (mem_imageM1Set.mp y.2))⟩ :=
  rfl

/-! ### Concatenation, Diagonal Non-Injectivity Witness, and Rigidity -/

/-- Concatenation (multiset union of parts) of a partition of `a` and a partition of `b`. -/
@[expose] def concat {a b : ℕ} (p : a.Partition) (q : b.Partition) : (a + b).Partition where
  parts := p.parts + q.parts
  parts_pos ha := (Multiset.mem_add.mp ha).elim p.parts_pos q.parts_pos
  parts_sum := by rw [Multiset.sum_add, p.parts_sum, q.parts_sum]

theorem concat_def {a b : ℕ} (p : a.Partition) (q : b.Partition) :
    concat p q = ⟨p.parts + q.parts, fun h ↦ (Multiset.mem_add.mp h).elim p.parts_pos q.parts_pos,
      by simp [p.parts_sum, q.parts_sum]⟩ :=
  rfl

@[simp]
theorem parts_concat {a b : ℕ} (p : a.Partition) (q : b.Partition) :
    (concat p q).parts = p.parts + q.parts :=
  rfl

/-- Positivity of parts after replacing all copies of `p.largestPart` with `d > 0`. -/
theorem replaceLargest_parts_pos {n : ℕ} (p : n.Partition) (d : ℕ) (hd : 0 < d) :
    ∀ {a}, a ∈ p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) d → 0 < a := fun ha ↦
  (Multiset.mem_add.mp ha).elim
    (fun h ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))
    (fun h ↦ (Multiset.mem_replicate.mp h).2 ▸ hd)

/-- Sum formula after replacing all copies of `p.largestPart` with `d ≤ p.largestPart`. -/
theorem replaceLargest_parts_sum {n : ℕ} (p : n.Partition) (d : ℕ) (hle : d ≤ p.largestPart) :
    (p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) d).sum = n - largestMult p * (p.largestPart - d) := by
  have hrem := sum_sub_replicate_largestMult p
  have hmul : largestMult p * (p.largestPart - d) =
      largestMult p * p.largestPart - largestMult p * d := Nat.mul_sub_left_distrib _ _ _
  have hle' : largestMult p * d ≤ largestMult p * p.largestPart := Nat.mul_le_mul_left _ hle
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  omega

/-- The prefix block `(λ₂, ..., λ_m) × [k₁ + k₂, k₃, ..., k_m]` in the $T_0$-branch. -/
@[expose] def triangle0Rest {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (n - largestMult p * (p.largestPart - secondLargestPart p hp)).Partition where
  parts := p.parts - Multiset.replicate (largestMult p) p.largestPart +
    Multiset.replicate (largestMult p) (secondLargestPart p hp)
  parts_pos := replaceLargest_parts_pos p _ (secondLargestPart_pos hp)
  parts_sum := replaceLargest_parts_sum p _ (secondLargestPart_lt_largestPart hp).le

/-- The moved block `(λ₁ - λ₂) × [k₁]` in the $T_0$-branch. -/
@[expose] def triangle0Moved {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (largestMult p * (p.largestPart - secondLargestPart p hp)).Partition where
  parts := Multiset.replicate (largestMult p) (p.largestPart - secondLargestPart p hp)
  parts_pos ha := by
    have := secondLargestPart_lt_largestPart hp
    rw [(Multiset.mem_replicate.mp ha).2]
    omega
  parts_sum := by simp [Multiset.sum_replicate, smul_eq_mul]

/-- The moved block `(λ₁ - λ_m) × [k₁]` in the $T_1$-branch. -/
@[expose] def triangle1Moved {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (largestMult p * (p.largestPart - p.smallestPart)).Partition where
  parts := Multiset.replicate (largestMult p) (p.largestPart - p.smallestPart)
  parts_pos ha := by
    have := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp
    rw [(Multiset.mem_replicate.mp ha).2]
    omega
  parts_sum := by simp [Multiset.sum_replicate, smul_eq_mul]

/-- The suffix block `(λ₂, ..., λ_m) × [k₂, ..., k_{m-1}, k_m + k₁]` in the $T_1$-branch. -/
@[expose] def triangle1Rest {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (n - largestMult p * (p.largestPart - p.smallestPart)).Partition where
  parts := p.parts - Multiset.replicate (largestMult p) p.largestPart +
    Multiset.replicate (largestMult p) p.smallestPart
  parts_pos := replaceLargest_parts_pos p _ (smallestPart_pos (pos_of_two_le_numDistinctParts hp) p)
  parts_sum := replaceLargest_parts_sum p _
    ((two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp).le

@[simp]
theorem parts_triangle0Rest {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (triangle0Rest p hp).parts = p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) (secondLargestPart p hp) :=
  rfl

@[simp]
theorem parts_triangle0Moved {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (triangle0Moved p hp).parts =
      Multiset.replicate (largestMult p) (p.largestPart - secondLargestPart p hp) :=
  rfl

@[simp]
theorem parts_triangle1Moved {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (triangle1Moved p hp).parts =
      Multiset.replicate (largestMult p) (p.largestPart - p.smallestPart) :=
  rfl

@[simp]
theorem parts_triangle1Rest {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (triangle1Rest p hp).parts = p.parts - Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (largestMult p) p.smallestPart :=
  rfl

theorem triangle0_concat_sum {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    (n - largestMult p * (p.largestPart - secondLargestPart p hp)) +
      largestMult p * (p.largestPart - secondLargestPart p hp) = n := by
  have := sum_sub_replicate_largestMult p
  have := Nat.mul_le_mul_left (largestMult p) (Nat.sub_le p.largestPart (secondLargestPart p hp))
  omega

theorem triangle1_concat_sum {n : ℕ} (p : n.Partition) :
    largestMult p * (p.largestPart - p.smallestPart) +
      (n - largestMult p * (p.largestPart - p.smallestPart)) = n := by
  have := sum_sub_replicate_largestMult p
  have := Nat.mul_le_mul_left (largestMult p) (Nat.sub_le p.largestPart p.smallestPart)
  omega

/-- Both branch concatenations coincide on $\triangle_D(n)$ and equal `triangleMap p hp`. -/
theorem concat_branches_eq_of_mem_triangleD {n : ℕ} {p : n.Partition} (hpD : p ∈ triangleD n)
    (hp : 2 ≤ p.numDistinctParts) :
    Equiv.cast (congrArg Nat.Partition (triangle0_concat_sum p hp))
        (concat (triangle0Rest p hp) (triangle0Moved p hp)) = triangleMap p hp ∧
    Equiv.cast (congrArg Nat.Partition (triangle1_concat_sum p))
        (concat (triangle1Moved p hp) (triangle1Rest p hp)) = triangleMap p hp := by
  have heqD : p.largestPart = secondLargestPart p hp + p.smallestPart := (mem_triangleD.mp hpD).2
  refine ⟨Nat.Partition.ext ?_, Nat.Partition.ext ?_⟩
  · rw [TauCeti.parts_equivCast (triangle0_concat_sum p hp), parts_concat, parts_triangle0Rest,
      parts_triangle0Moved, parts_triangleMap, triangleParts_of_le heqD.le]
  · rw [TauCeti.parts_equivCast (triangle1_concat_sum p), parts_concat, parts_triangle1Moved,
      parts_triangle1Rest, parts_triangleMap, triangleParts_of_le heqD.le,
      show p.largestPart - secondLargestPart p hp = p.smallestPart by omega,
      show p.largestPart - p.smallestPart = secondLargestPart p hp by omega]
    ac_rfl

/-- Explicit non-injectivity witness for $T_D$ on partitions of `85`:
`(11, 8, 6, 3) × [2, 3, 4, 5]` and `(11, 8, 6, 3) × [1, 4, 4, 6]` lie in `triangleD 85`,
are distinct, and both map to `(8, 6, 3) × [5, 4, 7]`. -/
theorem triangleD_noninjectivity_witness :
    ∃ (p q r : (85 : ℕ).Partition) (hp : 2 ≤ p.numDistinctParts) (hq : 2 ≤ q.numDistinctParts),
      p.parts = Multiset.replicate 2 11 + Multiset.replicate 3 8 +
        Multiset.replicate 4 6 + Multiset.replicate 5 3 ∧
      q.parts = Multiset.replicate 1 11 + Multiset.replicate 4 8 +
        Multiset.replicate 4 6 + Multiset.replicate 6 3 ∧
      r.parts = Multiset.replicate 5 8 + Multiset.replicate 4 6 + Multiset.replicate 7 3 ∧
      p ∈ triangleD 85 ∧ q ∈ triangleD 85 ∧ p ≠ q ∧
      triangleMap p hp = r ∧ triangleMap q hq = r := by
  let pv : Fin 4 → ℕ := fun i ↦ match i with | 0 => 11 | 1 => 8 | 2 => 6 | 3 => 3
  let mv1 : Fin 4 → ℕ := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5
  let mv2 : Fin 4 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 4 | 2 => 4 | 3 => 6
  let pvR : Fin 3 → ℕ := fun i ↦ match i with | 0 => 8 | 1 => 6 | 2 => 3
  let mvR : Fin 3 → ℕ := fun i ↦ match i with | 0 => 5 | 1 => 4 | 2 => 7
  have hA : StrictAnti pv := by decide
  have hAR : StrictAnti pvR := by decide
  have hpP : ∀ i, 0 < pv i := by decide
  have hm1 : ∀ i, 0 < mv1 i := by decide
  have hm2 : ∀ i, 0 < mv2 i := by decide
  let p : (85 : ℕ).Partition := ofPartMult pv mv1 hA hpP hm1 (by decide)
  let q : (85 : ℕ).Partition := ofPartMult pv mv2 hA hpP hm2 (by decide)
  let r : (85 : ℕ).Partition := ofPartMult pvR mvR hAR (by decide) (by decide) (by decide)
  have hstat : ∀ (mv : Fin 4 → ℕ) (hm : ∀ i, 0 < mv i) (hs : ∑ i, mv i * pv i = 85),
      let x := ofPartMult pv mv hA hpP hm hs
      ∃ h2 : 2 ≤ x.numDistinctParts, x.largestPart = 11 ∧ secondLargestPart x h2 = 8 ∧
        x.smallestPart = 3 ∧ largestMult x = mv 0 := fun mv hm hs ↦ by
    refine ⟨by rw [numDistinctParts_ofPartMult]; omega,
      largestPart_eq_of_parts_sum _ _ (by omega : 0 < 4) hA hm rfl, ?_,
      smallestPart_eq_of_parts_sum _ _ (by omega : 0 < 4) hA hm rfl,
      largestMult_eq_of_parts_sum _ _ (by omega : 0 < 4) hA hm rfl⟩
    rw [secondLargestPart_def, partAt_eq_of_parts_sum pv mv hA hm rfl]
    rfl
  obtain ⟨hp2, hlp1, hsp1, hmn1, hlm1⟩ := hstat mv1 hm1 (by decide)
  obtain ⟨hq2, hlp2, hsp2, hmn2, hlm2⟩ := hstat mv2 hm2 (by decide)
  have hp_parts : p.parts = Multiset.replicate 2 11 + Multiset.replicate 3 8 +
      Multiset.replicate 4 6 + Multiset.replicate 5 3 := by
    rw [parts_ofPartMult, Fin.sum_univ_four]
  have hq_parts : q.parts = Multiset.replicate 1 11 + Multiset.replicate 4 8 +
      Multiset.replicate 4 6 + Multiset.replicate 6 3 := by
    rw [parts_ofPartMult, Fin.sum_univ_four]
  have hr_parts : r.parts = Multiset.replicate 5 8 + Multiset.replicate 4 6 +
      Multiset.replicate 7 3 := by
    rw [parts_ofPartMult, Fin.sum_univ_three]
  refine ⟨p, q, r, hp2, hq2, hp_parts, hq_parts, hr_parts,
    mem_triangleD.mpr ⟨hp2, by rw [hlp1, hsp1, hmn1]⟩,
    mem_triangleD.mpr ⟨hq2, by rw [hlp2, hsp2, hmn2]⟩, ?_, ?_, ?_⟩
  · intro hpq
    have := congrArg (fun x : (85 : ℕ).Partition ↦ x.parts.count 11) hpq
    have : p.parts.count 11 = 2 := count_parts_eq_of_parts_sum pv mv1 hA rfl 0
    have : q.parts.count 11 = 1 := count_parts_eq_of_parts_sum pv mv2 hA rfl 0
    omega
  · exact Nat.Partition.ext (by
      rw [parts_triangleMap, triangleParts_of_le (by rw [hlp1, hsp1, hmn1]), hp_parts, hr_parts,
        hlp1, hsp1, hlm1, show (11 : ℕ) - 8 = 3 by rfl, add_assoc (Multiset.replicate 2 11),
        add_assoc (Multiset.replicate 2 11), add_tsub_cancel_left, Multiset.replicate_add 3 2 8,
        Multiset.replicate_add 5 2 3]
      ac_rfl)
  · exact Nat.Partition.ext (by
      rw [parts_triangleMap, triangleParts_of_le (by rw [hlp2, hsp2, hmn2]), hq_parts, hr_parts,
        hlp2, hsp2, hlm2, show (11 : ℕ) - 8 = 3 by rfl, add_assoc (Multiset.replicate 1 11),
        add_assoc (Multiset.replicate 1 11), add_tsub_cancel_left, Multiset.replicate_add 4 1 8,
        Multiset.replicate_add 6 1 3]
      ac_rfl)

/-- Fiberwise parts rigidity on $\triangle_D(n)$: equal $T_D$-images have equal distinct parts
vectors. -/
theorem eq_parts_of_mem_triangleD_of_triangleMap_eq {n : ℕ} {p q : n.Partition}
    (hpD : p ∈ triangleD n) (hqD : q ∈ triangleD n)
    (hp : 2 ≤ p.numDistinctParts) (hq : 2 ≤ q.numDistinctParts)
    (hT : triangleMap p hp = triangleMap q hq) :
    p.numDistinctParts = q.numDistinctParts ∧ distinctPartsList p = distinctPartsList q := by
  have hdim : p.numDistinctParts = q.numDistinctParts := by
    rw [numDistinctParts_eq_succ_triangleMap_of_mem_triangleD hpD hp,
      numDistinctParts_eq_succ_triangleMap_of_mem_triangleD hqD hq, congrArg numDistinctParts hT]
  have htail : (distinctPartsList p).tail = (distinctPartsList q).tail := by
    rw [← distinctPartsList_triangleMap_of_mem_triangleD hpD hp,
      ← distinctPartsList_triangleMap_of_mem_triangleD hqD hq, hT]
  have hhead : ∀ {r : n.Partition} (hrD : r ∈ triangleD n) (hr : 2 ≤ r.numDistinctParts),
      distinctPartsList r = r.largestPart :: (distinctPartsList r).tail ∧
      (triangleMap r hr).largestPart = secondLargestPart r hr ∧
      (triangleMap r hr).smallestPart = r.smallestPart := fun {r} hrD hr ↦ by
    have hdimr := numDistinctParts_eq_succ_triangleMap_of_mem_triangleD hrD hr
    have hne : distinctPartsList r ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, length_distinctPartsList]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [← List.cons_head_tail hne]
      congr 1
      rw [← partAt_zero_eq_largestPart r (by omega), partAt_def, List.head_eq_getElem_zero]
    · rw [← partAt_zero_eq_largestPart _ (by omega), partAt_def]
      exact (List.getElem_of_eq (distinctPartsList_triangleMap_of_mem_triangleD hrD hr) (i := 0)
        (by rw [length_distinctPartsList]; omega)).trans
        (by simp [secondLargestPart_def, partAt_def])
    · rw [← partAt_last_eq_smallestPart _ (by omega), partAt_def]
      refine (List.getElem_of_eq (distinctPartsList_triangleMap_of_mem_triangleD hrD hr) (i :=
        (triangleMap r hr).numDistinctParts - 1) (by rw [length_distinctPartsList]; omega)).trans
        (by rw [List.getElem_tail, ← partAt_last_eq_smallestPart r (by omega), partAt_def]
            congr 1; dsimp only; omega)
  obtain ⟨hhp, hlp, hsp⟩ := hhead hpD hp
  obtain ⟨hhq, hlq, hsq⟩ := hhead hqD hq
  have hmax : p.largestPart = q.largestPart := by
    rw [(mem_triangleD.mp hpD).2, (mem_triangleD.mp hqD).2, ← hlp, ← hlq, ← hsp, ← hsq, hT]
  exact ⟨hdim, by rw [hhp, hhq, hmax, htail]⟩

/-- Coordinatewise parts rigidity on $\triangle_D(n)$. -/
theorem partAt_eq_of_mem_triangleD_of_triangleMap_eq {n : ℕ} {p q : n.Partition}
    (hpD : p ∈ triangleD n) (hqD : q ∈ triangleD n) (hp : 2 ≤ p.numDistinctParts)
    (hq : 2 ≤ q.numDistinctParts) (hT : triangleMap p hp = triangleMap q hq) :
    ∃ hdim : p.numDistinctParts = q.numDistinctParts,
      ∀ i : Fin p.numDistinctParts, partAt p i = partAt q (Fin.cast hdim i) :=
  let ⟨hdim, hlist⟩ := eq_parts_of_mem_triangleD_of_triangleMap_eq hpD hqD hp hq hT
  ⟨hdim, fun i ↦ by rw [partAt_def, partAt_def]; simp [hlist]⟩

/-- For partitions in $\triangle_D(n)$ of dimension at least `3`, equal `triangleMap` images force
`k₁ + k₂ = l₁ + l₂` and `k₁ + k_m = l₁ + l_m`. -/
theorem endpoint_mult_eq_of_mem_triangleD_of_triangleMap_eq {n : ℕ} {p q : n.Partition}
    (hpD : p ∈ triangleD n) (hqD : q ∈ triangleD n)
    (hp3 : 3 ≤ p.numDistinctParts) (hq3 : 3 ≤ q.numDistinctParts)
    (hT : triangleMap p (by omega) = triangleMap q (by omega)) :
    largestMult p + secondLargestMult p (by omega) =
      largestMult q + secondLargestMult q (by omega) ∧
    largestMult p + smallestMult p = largestMult q + smallestMult q := by
  have hmax := congrArg largestMult hT
  have hmin := congrArg smallestMult hT
  obtain ⟨hAP, hmpP, hpartsP⟩ := triD3_rep hpD hp3
  obtain ⟨hAQ, hmpQ, hpartsQ⟩ := triD3_rep hqD hq3
  rw [largestMult_eq_of_parts_sum _ _ (by omega) hAP hmpP hpartsP, largestMult_eq_of_parts_sum _ _
    (by omega) hAQ hmpQ hpartsQ] at hmax
  rw [smallestMult_eq_of_parts_sum _ _ (by omega) hAP hmpP hpartsP, smallestMult_eq_of_parts_sum _ _
    (by omega) hAQ hmpQ hpartsQ] at hmin
  dsimp only at hmax hmin
  rw [ite_eq_left rfl, ite_eq_left rfl] at hmax
  rw [ite_eq_right (by omega : p.numDistinctParts - 1 - 1 ≠ 0), ite_eq_right (by omega :
    q.numDistinctParts - 1 - 1 ≠ 0), ite_eq_left (by omega : p.numDistinctParts - 1 - 1 + 2 =
    p.numDistinctParts), ite_eq_left (by omega : q.numDistinctParts - 1 - 1 + 2 =
    q.numDistinctParts)] at hmin
  exact ⟨hmax, hmin⟩

/-- For dimension-two partitions in $\triangle_D(n)$, equal `triangleMap` images force
`2k₁ + k₂ = 2l₁ + l₂`. -/
theorem two_mul_largestMult_add_secondLargestMult_eq_of_mem_triangleD_of_triangleMap_eq
    {n : ℕ} {p q : n.Partition} (hpD : p ∈ triangleD n) (hqD : q ∈ triangleD n)
    (hp2 : p.numDistinctParts = 2) (hq2 : q.numDistinctParts = 2)
    (hT : triangleMap p hp2.ge = triangleMap q hq2.ge) :
    2 * largestMult p + secondLargestMult p hp2.ge =
      2 * largestMult q + secondLargestMult q hq2.ge := by
  have hparts := congrArg Nat.Partition.parts hT
  rw [parts_triangleMap_of_mem_triangleD_eq_two hpD hp2,
    parts_triangleMap_of_mem_triangleD_eq_two hqD hq2] at hparts
  have hc := congrArg Multiset.card hparts
  simpa [Multiset.card_replicate] using hc

/-- Global parts rigidity on $\triangle_D$. -/
theorem eq_of_mem_triangleDSet_of_globalTriangleMap_eq
    {x y : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}}
    (hx : x.1 ∈ triangleDSet) (hy : y.1 ∈ triangleDSet)
    (hT : globalTriangleMap x = globalTriangleMap y) :
    x.1.1 = y.1.1 ∧ x.1.2.numDistinctParts = y.1.2.numDistinctParts ∧
      distinctPartsList x.1.2 = distinctPartsList y.1.2 := by
  have hfst : x.1.1 = y.1.1 := by simpa [fst_globalTriangleMap] using congrArg Sigma.fst hT
  rcases x with ⟨⟨nx, px⟩, hpx⟩
  rcases y with ⟨⟨ny, py⟩, hpy⟩
  dsimp at hfst
  subst hfst
  have hTfib : triangleMap px hpx = triangleMap py hpy := Nat.Partition.ext <| by
    rw [parts_triangleMap, parts_triangleMap, ← parts_snd_globalTriangleMap ⟨⟨nx, px⟩, hpx⟩,
      ← parts_snd_globalTriangleMap ⟨⟨nx, py⟩, hpy⟩, hT]
  have hx' : px ∈ triangleD nx := mem_triangleD.mpr (mem_triangleDSet.mp hx)
  have hy' : py ∈ triangleD nx := mem_triangleD.mpr (mem_triangleDSet.mp hy)
  obtain ⟨hdim, hlist⟩ := eq_parts_of_mem_triangleD_of_triangleMap_eq hx' hy' hpx hpy hTfib
  exact ⟨rfl, hdim, hlist⟩

/-- Global coordinatewise parts rigidity on $\triangle_D$. -/
theorem partAt_eq_of_mem_triangleDSet_of_globalTriangleMap_eq
    {x y : {q : Σ n : ℕ, n.Partition // 2 ≤ q.2.numDistinctParts}} (hx : x.1 ∈ triangleDSet)
    (hy : y.1 ∈ triangleDSet) (hT : globalTriangleMap x = globalTriangleMap y) :
    ∃ hdim : x.1.2.numDistinctParts = y.1.2.numDistinctParts,
      ∀ i : Fin x.1.2.numDistinctParts, partAt x.1.2 i = partAt y.1.2 (Fin.cast hdim i) :=
  let ⟨_, hdim, hlist⟩ := eq_of_mem_triangleDSet_of_globalTriangleMap_eq hx hy hT
  ⟨hdim, fun i ↦ by rw [partAt_def, partAt_def]; simp [hlist]⟩

end Papers.arxiv_2212_02369
