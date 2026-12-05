module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2212_00745.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Element Rank-Sum Assignments and Edge/Nonedge Separation

Vertex rank assignments on triangles (`triangleRanksOfSums`), block rank-sum multisets
(`blockRankSumMultiset`), `{a₀, ..., a_{m-1}}`-assignments (`IsThreeSetAssignment`), rational
linear-independence separation of edge and nonedge rank sums in `nK_3` and `K_{n×3}`, and explicit
canonical and piecewise `{a₀, ..., a_{m-1}}`-assignment constructions from Kittipassorn and
Sumalroj, *Multithreshold multipartite graphs with small parts* (`arXiv:2212.00745`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.triangleRanksOfSums`,
  `Papers.arxiv_2212_00745.triangleRanksOfSums_sums_iff`
* `Papers.arxiv_2212_00745.blockRankSumMultiset`,
  `Papers.arxiv_2212_00745.IsThreeSetAssignment`,
  `Papers.arxiv_2212_00745.isThreeSetAssignment_iff`,
  `Papers.arxiv_2212_00745.exists_eq_of_isThreeSetAssignment`
* `Papers.arxiv_2212_00745.rankSum_ne_of_isThreeSetAssignment`,
  `Papers.arxiv_2212_00745.enotNE_compl`,
  `Papers.arxiv_2212_00745.enotNE_completeEquipartite`
* `Papers.arxiv_2212_00745.threeSetRanksFrom`,
  `Papers.arxiv_2212_00745.threeSetRanksFrom_mem`,
  `Papers.arxiv_2212_00745.exists_threeSetAssignment_of_triples`,
  `Papers.arxiv_2212_00745.exists_threeSetAssignment_of_le`,
  `Papers.arxiv_2212_00745.exists_threeSetAssignment_piecewise`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - `{a_1, ..., a_m}`-assignment definition, triangle vertex-rank inversion formula, and existence
    for `n ≤ m + m.choose 3` (L413–420) —
    `Papers.arxiv_2212_00745.triangleRanksOfSums`,
    `Papers.arxiv_2212_00745.triangleRanksOfSums_sums_iff`,
    `Papers.arxiv_2212_00745.IsThreeSetAssignment`,
    `Papers.arxiv_2212_00745.threeSetRanksFrom`,
    `Papers.arxiv_2212_00745.exists_threeSetAssignment_of_triples`,
    `Papers.arxiv_2212_00745.exists_threeSetAssignment_of_le`.
  - Lemma `\label{EnotNE}` `(i)` & `(ii)` (L425–449) —
    `Papers.arxiv_2212_00745.rankSum_ne_of_isThreeSetAssignment`,
    `Papers.arxiv_2212_00745.enotNE_compl`,
    `Papers.arxiv_2212_00745.enotNE_completeEquipartite`.
  - Piecewise `{a_1, ..., a_m}`-assignment constructions at `n = q_{m-1}` and `n = p_{m-1}`
    (L495–507, L688–700) —
    `Papers.arxiv_2212_00745.exists_threeSetAssignment_piecewise`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section TriangleRanks

/-- Canonical `Fin 3 → ℝ` vertex rank assignment whose pairwise sums on `(0, 1)`, `(0, 2)`, and
`(1, 2)` equal `x`, `y`, and `z`, respectively. -/
noncomputable def triangleRanksOfSums (x y z : ℝ) : Fin 3 → ℝ :=
  ![(x + y - z) / 2, (x + z - y) / 2, (y + z - x) / 2]

theorem triangleRanksOfSums_def (x y z : ℝ) :
    triangleRanksOfSums x y z = ![(x + y - z) / 2, (x + z - y) / 2, (y + z - x) / 2] := by rfl

@[simp]
theorem triangleRanksOfSums_zero (x y z : ℝ) :
    triangleRanksOfSums x y z 0 = (x + y - z) / 2 := by rfl

@[simp]
theorem triangleRanksOfSums_one (x y z : ℝ) :
    triangleRanksOfSums x y z 1 = (x + z - y) / 2 := by rfl

@[simp]
theorem triangleRanksOfSums_two (x y z : ℝ) :
    triangleRanksOfSums x y z 2 = (y + z - x) / 2 := by rfl

/-- Sum of vertices `0` and `1` under `triangleRanksOfSums`. -/
theorem triangleRanksOfSums_sum_zero_one (x y z : ℝ) :
    triangleRanksOfSums x y z 0 + triangleRanksOfSums x y z 1 = x := by
  simp only [triangleRanksOfSums_zero, triangleRanksOfSums_one]
  ring

/-- Sum of vertices `0` and `2` under `triangleRanksOfSums`. -/
theorem triangleRanksOfSums_sum_zero_two (x y z : ℝ) :
    triangleRanksOfSums x y z 0 + triangleRanksOfSums x y z 2 = y := by
  simp only [triangleRanksOfSums_zero, triangleRanksOfSums_two]
  ring

/-- Sum of vertices `1` and `2` under `triangleRanksOfSums`. -/
theorem triangleRanksOfSums_sum_one_two (x y z : ℝ) :
    triangleRanksOfSums x y z 1 + triangleRanksOfSums x y z 2 = z := by
  simp only [triangleRanksOfSums_one, triangleRanksOfSums_two]
  ring

/-- A rank assignment `r : Fin 3 → ℝ` on a triangle realizes pairwise sums `x`, `y`, `z` on
`(0, 1)`, `(0, 2)`, `(1, 2)` if and only if `r = triangleRanksOfSums x y z`. -/
theorem triangleRanksOfSums_sums_iff {r : Fin 3 → ℝ} {x y z : ℝ} :
    (r 0 + r 1 = x ∧ r 0 + r 2 = y ∧ r 1 + r 2 = z) ↔ r = triangleRanksOfSums x y z := by
  constructor
  · rintro ⟨h01, h02, h12⟩
    ext u
    fin_cases u <;> simp <;> linarith
  · rintro rfl
    exact ⟨triangleRanksOfSums_sum_zero_one x y z,
      triangleRanksOfSums_sum_zero_two x y z,
      triangleRanksOfSums_sum_one_two x y z⟩

end TriangleRanks

section EnotNE

/-- The multiset of the three pairwise rank sums inside block `p : Fin n` for a rank assignment
`r : Fin n × Fin 3 → ℝ`. -/
noncomputable def blockRankSumMultiset {n : ℕ} (r : Fin n × Fin 3 → ℝ) (p : Fin n) :
    Multiset ℝ :=
  {r (p, 0) + r (p, 1), r (p, 0) + r (p, 2), r (p, 1) + r (p, 2)}

theorem blockRankSumMultiset_def {n : ℕ} (r : Fin n × Fin 3 → ℝ) (p : Fin n) :
    blockRankSumMultiset r p =
      {r (p, 0) + r (p, 1), r (p, 0) + r (p, 2), r (p, 1) + r (p, 2)} := by rfl

@[simp]
theorem card_blockRankSumMultiset {n : ℕ} (r : Fin n × Fin 3 → ℝ) (p : Fin n) :
    (blockRankSumMultiset r p).card = 3 := by
  simp [blockRankSumMultiset_def]

private lemma blockRankSumMultiset_pair_mem {n : ℕ} (r : Fin n × Fin 3 → ℝ) (p : Fin n)
    {a b : Fin 3} (hab : a ≠ b) :
    r (p, a) + r (p, b) ∈ blockRankSumMultiset r p := by
  rw [blockRankSumMultiset_def]
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | (simp; done) | ((conv_rhs => rw [add_comm]); simp)

/-- Predicate expressing that `r : Fin n × Fin 3 → ℝ` is an `{a₀, ..., a_{m-1}}`-assignment:
each block's three pairwise rank sums form either `{a i, a i, a i}` or `{a i, a j, a k}` for
pairwise distinct `i, j, k : Fin m`, and distinct blocks have distinct multisets of pairwise rank
sums. -/
def IsThreeSetAssignment {n m : ℕ} (a : Fin m → ℝ) (r : Fin n × Fin 3 → ℝ) : Prop :=
  (∀ p : Fin n,
    (∃ i : Fin m, blockRankSumMultiset r p = {a i, a i, a i}) ∨
    (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      blockRankSumMultiset r p = {a i, a j, a k})) ∧
  ∀ ⦃p q : Fin n⦄, p ≠ q → blockRankSumMultiset r p ≠ blockRankSumMultiset r q

theorem isThreeSetAssignment_iff {n m : ℕ} (a : Fin m → ℝ) (r : Fin n × Fin 3 → ℝ) :
    IsThreeSetAssignment a r ↔
      (∀ p : Fin n,
        (∃ i : Fin m, blockRankSumMultiset r p = {a i, a i, a i}) ∨
        (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          blockRankSumMultiset r p = {a i, a j, a k})) ∧
      ∀ ⦃p q : Fin n⦄, p ≠ q → blockRankSumMultiset r p ≠ blockRankSumMultiset r q := by rfl

/-- Each block in an `{a₀, ..., a_{m-1}}`-assignment has multiset `{a i, a i, a i}` or
`{a i, a j, a k}` for pairwise distinct `i, j, k`. -/
theorem IsThreeSetAssignment.block_mem {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (hr : IsThreeSetAssignment a r) (p : Fin n) :
    (∃ i : Fin m, blockRankSumMultiset r p = {a i, a i, a i}) ∨
    (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      blockRankSumMultiset r p = {a i, a j, a k}) :=
  hr.1 p

/-- Distinct blocks in an `{a₀, ..., a_{m-1}}`-assignment have distinct pairwise rank-sum
multisets. -/
theorem IsThreeSetAssignment.pairwise_ne {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (hr : IsThreeSetAssignment a r) {p q : Fin n} (hpq : p ≠ q) :
    blockRankSumMultiset r p ≠ blockRankSumMultiset r q :=
  hr.2 hpq

/-- In any `{a₀, ..., a_{m-1}}`-assignment, every pairwise rank sum inside a block equals `a l`
for some `l : Fin m`. -/
theorem exists_eq_of_isThreeSetAssignment {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (hr : IsThreeSetAssignment a r) (p : Fin n) {u v : Fin 3} (huv : u ≠ v) :
    ∃ l : Fin m, r (p, u) + r (p, v) = a l := by
  have hmem := blockRankSumMultiset_pair_mem r p huv
  rcases hr.block_mem p with ⟨i, hi⟩ | ⟨i, j, k, -, -, -, hijk⟩
  · rw [hi] at hmem
    exact ⟨i, by simpa using hmem⟩
  · rw [hijk] at hmem
    rcases (by simpa using hmem :
      r (p, u) + r (p, v) = a i ∨ r (p, u) + r (p, v) = a j ∨
        r (p, u) + r (p, v) = a k) with h | h | h
    · exact ⟨i, h⟩
    · exact ⟨j, h⟩
    · exact ⟨k, h⟩

private lemma two_mul_rank_eq_sum_sub {n : ℕ} (r : Fin n × Fin 3 → ℝ) (p : Fin n) (u : Fin 3) :
    2 * r (p, u) = (blockRankSumMultiset r p).sum - 2 * (r (p, u + 1) + r (p, u + 2)) := by
  fin_cases u <;> simp [blockRankSumMultiset_def] <;> ring

private lemma block_rank_coeff_of_triple {n m : ℕ} {a : Fin m → ℝ}
    {r : Fin n × Fin 3 → ℝ} {p : Fin n} {u : Fin 3}
    (hsum : 2 * r (p, u) =
      (blockRankSumMultiset r p).sum - 2 * (r (p, u + 1) + r (p, u + 2)))
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hblk : blockRankSumMultiset r p = {a x, a y, a z})
    (hs : r (p, u + 1) + r (p, u + 2) = a z) :
    ∃ (S : Finset (Fin m)) (c : Fin m → ℚ),
      ((∃ i : Fin m, S = {i} ∧ blockRankSumMultiset r p = {a i, a i, a i}) ∨
       (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S = {i, j, k} ∧
          blockRankSumMultiset r p = {a i, a j, a k})) ∧
      (∀ t ∈ S, c t = 1 ∨ c t = -1) ∧
      (∀ t ∉ S, c t = 0) ∧
      2 * r (p, u) = ∑ t : Fin m, (c t : ℝ) * a t := by
  let c : Fin m → ℚ := fun t ↦
    (if t = x then 1 else 0) + (if t = y then 1 else 0) - (if t = z then 1 else 0)
  refine ⟨{x, y, z}, c, Or.inr ⟨x, y, z, hxy, hxz, hyz, rfl, hblk⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp [c, hxy, hxz]
    · rcases Finset.mem_insert.mp ht' with rfl | ht''
      · simp [c, hxy.symm, hyz]
      · rw [Finset.mem_singleton.mp ht'']
        simp [c, hxz.symm, hyz.symm]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [c, ht.1, ht.2.1, ht.2.2]
  · rw [hblk] at hsum
    rw [hsum, hs]
    have hcalc : ({a x, a y, a z} : Multiset ℝ).sum - 2 * a z = a x + a y - a z := by simp; ring
    rw [hcalc]
    simp only [c, Rat.cast_sub, Rat.cast_add, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero,
      sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma block_rank_coeff_of_isThreeSetAssignment {n m : ℕ} {a : Fin m → ℝ}
    {r : Fin n × Fin 3 → ℝ} (hr : IsThreeSetAssignment a r) (p : Fin n) (u : Fin 3) :
    ∃ (S : Finset (Fin m)) (c : Fin m → ℚ),
      ((∃ i : Fin m, S = {i} ∧ blockRankSumMultiset r p = {a i, a i, a i}) ∨
       (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S = {i, j, k} ∧
          blockRankSumMultiset r p = {a i, a j, a k})) ∧
      (∀ t ∈ S, c t = 1 ∨ c t = -1) ∧
      (∀ t ∉ S, c t = 0) ∧
      2 * r (p, u) = ∑ t : Fin m, (c t : ℝ) * a t := by
  have hsum := two_mul_rank_eq_sum_sub r p u
  have hmem := blockRankSumMultiset_pair_mem r p (by fin_cases u <;> decide : u + 1 ≠ u + 2)
  rcases hr.block_mem p with ⟨i, hi⟩ | ⟨i, j, k, hij, hik, hjk, hijk⟩
  · rw [hi] at hmem hsum
    have hs : r (p, u + 1) + r (p, u + 2) = a i := by simpa using hmem
    refine ⟨{i}, fun t ↦ if t = i then 1 else 0, Or.inl ⟨i, rfl, hi⟩,
      fun t ht ↦ by simp [Finset.mem_singleton.mp ht],
      fun t ht ↦ by simp [show t ≠ i from fun h ↦ ht (Finset.mem_singleton.mpr h)], ?_⟩
    rw [hsum, hs]
    simp only [apply_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsm : ({a i, a i, a i} : Multiset ℝ).sum = 3 * a i := by simp; ring
    linarith
  · rw [hijk] at hmem
    rcases (by simpa using hmem :
      r (p, u + 1) + r (p, u + 2) = a i ∨ r (p, u + 1) + r (p, u + 2) = a j ∨
        r (p, u + 1) + r (p, u + 2) = a k) with hs | hs | hs
    · refine block_rank_coeff_of_triple hsum hjk hij.symm hik.symm ?_ hs
      calc blockRankSumMultiset r p = {a i, a j, a k} := hijk
        _ = {a j, a i, a k} := Multiset.cons_swap (a i) (a j) {a k}
        _ = {a j, a k, a i} := congrArg (a j ::ₘ ·) (Multiset.pair_comm (a i) (a k))
    · refine block_rank_coeff_of_triple hsum hik hij hjk.symm ?_ hs
      calc blockRankSumMultiset r p = {a i, a j, a k} := hijk
        _ = {a i, a k, a j} := congrArg (a i ::ₘ ·) (Multiset.pair_comm (a j) (a k))
    · exact block_rank_coeff_of_triple hsum hij hik hjk hijk hs

private lemma finset_triple_val {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : ({x, y, z} : Finset α).val = {x, y, z} := by
  rw [Finset.insert_val_of_notMem (by simp [hxy, hxz]),
    Finset.insert_val_of_notMem (by simp [hyz]), Finset.singleton_val]
  rfl

private lemma block_finset_ne_of_ne {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (hr : IsThreeSetAssignment a r) {p q : Fin n} (hpq : p ≠ q) {S₁ S₂ : Finset (Fin m)}
    (h₁ : (∃ i : Fin m, S₁ = {i} ∧ blockRankSumMultiset r p = {a i, a i, a i}) ∨
      (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S₁ = {i, j, k} ∧
        blockRankSumMultiset r p = {a i, a j, a k}))
    (h₂ : (∃ i : Fin m, S₂ = {i} ∧ blockRankSumMultiset r q = {a i, a i, a i}) ∨
      (∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S₂ = {i, j, k} ∧
        blockRankSumMultiset r q = {a i, a j, a k})) :
    S₁ ≠ S₂ := by
  intro hS
  apply hr.pairwise_ne hpq
  rcases h₁ with ⟨i₁, rfl, hp⟩ | ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, rfl, hp⟩ <;>
    rcases h₂ with ⟨i₂, rfl, hq⟩ | ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, rfl, hq⟩
  · rw [hp, hq, Finset.singleton_injective hS]
  · have hc := congrArg Finset.card hS
    rw [Finset.card_singleton, Finset.card_insert_of_notMem (by simp [hij₂, hik₂]),
      Finset.card_pair hjk₂] at hc
    omega
  · have hc := congrArg Finset.card hS
    rw [Finset.card_singleton, Finset.card_insert_of_notMem (by simp [hij₁, hik₁]),
      Finset.card_pair hjk₁] at hc
    omega
  · have hm : Multiset.map a ({i₁, j₁, k₁} : Finset (Fin m)).val =
        Multiset.map a ({i₂, j₂, k₂} : Finset (Fin m)).val :=
      congrArg (Multiset.map a ∘ Finset.val) hS
    rw [finset_triple_val hij₁ hik₁ hjk₁, finset_triple_val hij₂ hik₂ hjk₂] at hm
    simpa [hp, hq] using hm

/-- In an `{a₀, ..., a_{m-1}}`-assignment with `a` linearly independent over `ℚ`, the rank sum of
any cross-block pair `(p, u), (q, v)` (`p ≠ q`) avoids every `a l`. -/
theorem rankSum_ne_of_isThreeSetAssignment {n m : ℕ} {a : Fin m → ℝ}
    {r : Fin n × Fin 3 → ℝ} (ha : LinearIndependent ℚ a) (hr : IsThreeSetAssignment a r)
    {p q : Fin n} (hpq : p ≠ q) (u v : Fin 3) (l : Fin m) :
    r (p, u) + r (q, v) ≠ a l := by
  intro heq
  obtain ⟨S₁, c₁, hS₁, hc₁_in, hc₁_out, hr₁⟩ := block_rank_coeff_of_isThreeSetAssignment hr p u
  obtain ⟨S₂, c₂, hS₂, hc₂_in, hc₂_out, hr₂⟩ := block_rank_coeff_of_isThreeSetAssignment hr q v
  have hS_ne : S₁ ≠ S₂ := block_finset_ne_of_ne hr hpq hS₁ hS₂
  let g : Fin m → ℚ := fun t ↦ c₁ t + c₂ t - (if t = l then 2 else 0)
  have hg_sum : ∑ t : Fin m, g t • a t = 0 := by
    have hl : (2 : ℝ) * a l =
        ∑ t : Fin m, ((if t = l then (2 : ℚ) else 0 : ℚ) : ℝ) * a t := by simp [apply_ite]
    have hzero : 2 * r (p, u) + 2 * r (q, v) - 2 * a l = 0 := by linarith
    rw [hr₁, hr₂, hl, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hzero
    refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) hzero
    simp only [g, Rat.smul_def, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul]
  have hg0 : ∀ t : Fin m, g t = 0 := Fintype.linearIndependent_iff.mp ha g hg_sum
  have hdiff : ∃ t : Fin m, (t ∈ S₁ ∧ t ∉ S₂) ∨ (t ∈ S₂ ∧ t ∉ S₁) := by
    by_contra h
    push Not at h
    exact hS_ne (Finset.ext fun t ↦ ⟨fun ht ↦ (h t).1 ht, fun ht ↦ (h t).2 ht⟩)
  have hcontr : ∀ (t : Fin m) {x y : ℚ}, (x = 1 ∨ x = -1) → y = 0 →
      x + y - (if t = l then (2 : ℚ) else 0) = 0 → False := by
    intro t x y hx hy hxy
    rcases hx with rfl | rfl <;> by_cases htl : t = l <;>
      simp only [htl, hy, ↓reduceIte, add_zero, sub_zero] at hxy <;> norm_num at hxy
  obtain ⟨t, ⟨ht1, ht2⟩ | ⟨ht2, ht1⟩⟩ := hdiff
  · exact hcontr t (hc₁_in t ht1) (hc₂_out t ht2) (hg0 t)
  · have hgt : c₂ t + c₁ t - (if t = l then (2 : ℚ) else 0) = 0 := by
      have := hg0 t
      dsimp [g] at this
      linarith
    exact hcontr t (hc₂_in t ht2) (hc₁_out t ht1) hgt

/-- In a `ℚ`-linearly independent `{a₀, ..., a_{m-1}}`-assignment of `nK_3`, edge and nonedge
rank sums never coincide. -/
theorem enotNE_compl {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (ha : LinearIndependent ℚ a) (hr : IsThreeSetAssignment a r)
    {u₁ v₁ u₂ v₂ : Fin n × Fin 3} (huv₂ : u₂ ≠ v₂)
    (hadj : ((completeEquipartiteGraph n 3)ᶜ).Adj u₁ v₁)
    (hnadj : ¬ ((completeEquipartiteGraph n 3)ᶜ).Adj u₂ v₂) :
    r u₁ + r v₁ ≠ r u₂ + r v₂ := by
  simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hadj hnadj
  have hv1 : u₁.2 ≠ v₁.2 := fun h ↦ hadj.1 (Prod.ext hadj.2 h)
  obtain ⟨l, hl⟩ := exists_eq_of_isThreeSetAssignment hr u₁.1 hv1
  have h1 : r u₁ + r v₁ = a l := by
    rcases u₁ with ⟨p₁, x₁⟩
    rcases v₁ with ⟨q₁, y₁⟩
    rcases hadj with ⟨-, hp1⟩
    dsimp only at hp1 hl
    subst hp1
    exact hl
  rw [h1]
  exact (rankSum_ne_of_isThreeSetAssignment ha hr (hnadj huv₂) u₂.2 v₂.2 l).symm

/-- In a `ℚ`-linearly independent `{a₀, ..., a_{m-1}}`-assignment of `K_{n×3}`, edge and nonedge
rank sums never coincide. -/
theorem enotNE_completeEquipartite {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (ha : LinearIndependent ℚ a) (hr : IsThreeSetAssignment a r)
    {u₁ v₁ u₂ v₂ : Fin n × Fin 3} (huv₂ : u₂ ≠ v₂)
    (hadj : (completeEquipartiteGraph n 3).Adj u₁ v₁)
    (hnadj : ¬ (completeEquipartiteGraph n 3).Adj u₂ v₂) :
    r u₁ + r v₁ ≠ r u₂ + r v₂ := by
  rw [completeEquipartiteGraph_adj] at hadj hnadj
  rw [not_not] at hnadj
  have hv2 : u₂.2 ≠ v₂.2 := fun h ↦ huv₂ (Prod.ext hnadj h)
  obtain ⟨l, hl⟩ := exists_eq_of_isThreeSetAssignment hr u₂.1 hv2
  have h2 : r u₂ + r v₂ = a l := by
    rcases u₂ with ⟨p₂, x₂⟩
    rcases v₂ with ⟨q₂, y₂⟩
    dsimp only at hnadj hl
    subst hnadj
    exact hl
  rw [h2]
  exact rankSum_ne_of_isThreeSetAssignment ha hr hadj u₁.2 v₁.2 l

end EnotNE

section ThreeSetConstruction

/-- Rank assignment on `Fin n × Fin 3` realizing pairwise rank sums `a (t p).1`, `a (t p).2.1`,
and `a (t p).2.2` inside each block `p : Fin n` via `triangleRanksOfSums`. -/
noncomputable def threeSetRanksFrom {n m : ℕ} (a : Fin m → ℝ)
    (t : Fin n → Fin m × Fin m × Fin m) : Fin n × Fin 3 → ℝ :=
  fun (p, u) ↦ triangleRanksOfSums (a (t p).1) (a (t p).2.1) (a (t p).2.2) u

theorem threeSetRanksFrom_def {n m : ℕ} (a : Fin m → ℝ)
    (t : Fin n → Fin m × Fin m × Fin m) :
    threeSetRanksFrom a t =
      fun (p, u) ↦ triangleRanksOfSums (a (t p).1) (a (t p).2.1) (a (t p).2.2) u := by rfl

@[simp]
theorem threeSetRanksFrom_apply {n m : ℕ} (a : Fin m → ℝ)
    (t : Fin n → Fin m × Fin m × Fin m) (p : Fin n) (u : Fin 3) :
    threeSetRanksFrom a t (p, u) =
      triangleRanksOfSums (a (t p).1) (a (t p).2.1) (a (t p).2.2) u := by rfl

/-- Every vertex rank under `threeSetRanksFrom` has the form `(a i + a j - a k) / 2` for indices
`i, j, k` drawn from the block's triple. -/
theorem threeSetRanksFrom_mem {n m : ℕ} (a : Fin m → ℝ)
    (t : Fin n → Fin m × Fin m × Fin m) (p : Fin n) (u : Fin 3) :
    ∃ i ∈ ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin m)),
    ∃ j ∈ ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin m)),
    ∃ k ∈ ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin m)),
      threeSetRanksFrom a t (p, u) = (a i + a j - a k) / 2 := by
  fin_cases u
  · exact ⟨(t p).1, by simp, (t p).2.1, by simp, (t p).2.2, by simp, rfl⟩
  · exact ⟨(t p).1, by simp, (t p).2.2, by simp, (t p).2.1, by simp, rfl⟩
  · exact ⟨(t p).2.1, by simp, (t p).2.2, by simp, (t p).1, by simp, rfl⟩

private lemma blockRankSumMultiset_threeSetRanksFrom {n m : ℕ} (a : Fin m → ℝ)
    (t : Fin n → Fin m × Fin m × Fin m) (p : Fin n) :
    blockRankSumMultiset (threeSetRanksFrom a t) p = {a (t p).1, a (t p).2.1, a (t p).2.2} := by
  rw [blockRankSumMultiset_def, threeSetRanksFrom_apply, threeSetRanksFrom_apply,
    threeSetRanksFrom_apply, triangleRanksOfSums_sum_zero_one, triangleRanksOfSums_sum_zero_two,
    triangleRanksOfSums_sum_one_two]

private lemma isThreeSetAssignment_threeSetRanksFrom {n m : ℕ} {a : Fin m → ℝ}
    (ha : Function.Injective a) (t : Fin n → Fin m × Fin m × Fin m)
    (ht_valid : ∀ p : Fin n,
      ((t p).1 = (t p).2.1 ∧ (t p).2.1 = (t p).2.2) ∨
      ((t p).1 ≠ (t p).2.1 ∧ (t p).1 ≠ (t p).2.2 ∧ (t p).2.1 ≠ (t p).2.2))
    (ht_inj : ∀ ⦃p q : Fin n⦄, p ≠ q →
      ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin m)) ≠
        {(t q).1, (t q).2.1, (t q).2.2}) :
    IsThreeSetAssignment a (threeSetRanksFrom a t) := by
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [blockRankSumMultiset_threeSetRanksFrom]
    rcases ht_valid p with ⟨h12, h23⟩ | ⟨h12, h13, h23⟩
    · exact Or.inl ⟨(t p).1, by rw [h12, h23]⟩
    · exact Or.inr ⟨(t p).1, (t p).2.1, (t p).2.2, h12, h13, h23, rfl⟩
  · rw [blockRankSumMultiset_threeSetRanksFrom, blockRankSumMultiset_threeSetRanksFrom]
    intro heq
    have hm := Multiset.map_injective ha (by simpa using heq :
      ({(t p).1, (t p).2.1, (t p).2.2} : Multiset (Fin m)).map a =
        ({(t q).1, (t q).2.1, (t q).2.2} : Multiset (Fin m)).map a)
    exact ht_inj hpq (Finset.ext fun x ↦ by simpa using congrArg (x ∈ ·) hm)

/-- Any family of valid index triples `t : Fin n → Fin m × Fin m × Fin m` with distinct support
sets yields an `{a₀, ..., a_{m-1}}`-assignment for any injective family `a : Fin m → ℝ`. -/
theorem exists_threeSetAssignment_of_triples {n m : ℕ} {a : Fin m → ℝ}
    (ha : Function.Injective a) (t : Fin n → Fin m × Fin m × Fin m)
    (ht_valid : ∀ p : Fin n,
      ((t p).1 = (t p).2.1 ∧ (t p).2.1 = (t p).2.2) ∨
      ((t p).1 ≠ (t p).2.1 ∧ (t p).1 ≠ (t p).2.2 ∧ (t p).2.1 ≠ (t p).2.2))
    (ht_inj : ∀ ⦃p q : Fin n⦄, p ≠ q →
      ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin m)) ≠
        {(t q).1, (t q).2.1, (t q).2.2}) :
    ∃ r : Fin n × Fin 3 → ℝ, IsThreeSetAssignment a r :=
  ⟨threeSetRanksFrom a t, isThreeSetAssignment_threeSetRanksFrom ha t ht_valid ht_inj⟩

private def canonTripleFinsetSet (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 3

private lemma card_canonTripleFinsetSet (m : ℕ) :
    (canonTripleFinsetSet m).card = m + m.choose 3 := by
  have hdisj : Disjoint (Finset.univ.powersetCard 1 : Finset (Finset (Fin m)))
      (Finset.univ.powersetCard 3) :=
    Finset.disjoint_left.mpr fun s hs₁ hs₃ ↦ by
      have h1 := (Finset.mem_powersetCard.mp hs₁).2
      have h3 := (Finset.mem_powersetCard.mp hs₃).2
      omega
  rw [canonTripleFinsetSet, Finset.card_union_of_disjoint hdisj]
  simp [Finset.card_powersetCard, Nat.choose_one_right]

private noncomputable def canonTripleFinset (m : ℕ) :
    Fin (m + m.choose 3) ↪ Finset (Fin m) :=
  ((canonTripleFinsetSet m).equivFinOfCardEq (card_canonTripleFinsetSet m)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

private lemma canonTripleFinset_card (m : ℕ) (p : Fin (m + m.choose 3)) :
    (canonTripleFinset m p).card = 1 ∨ (canonTripleFinset m p).card = 3 := by
  have hmem := (((canonTripleFinsetSet m).equivFinOfCardEq
    (card_canonTripleFinsetSet m)).symm p).2
  change _ ∈ Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 3 at hmem
  rcases Finset.mem_union.mp hmem with h1 | h3
  · exact Or.inl (Finset.mem_powersetCard.mp h1).2
  · exact Or.inr (Finset.mem_powersetCard.mp h3).2

private noncomputable def canonTriples (m : ℕ) :
    Fin (m + m.choose 3) → Fin m × Fin m × Fin m := fun p ↦
  let s := canonTripleFinset m p
  if h1 : s.card = 1 then let i := (Finset.card_eq_one.mp h1).choose; (i, i, i)
  else
    let h := Finset.card_eq_three.mp ((canonTripleFinset_card m p).resolve_left h1)
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

private lemma canonTriples_valid (m : ℕ) (p : Fin (m + m.choose 3)) :
    ((canonTriples m p).1 = (canonTriples m p).2.1 ∧
      (canonTriples m p).2.1 = (canonTriples m p).2.2) ∨
    ((canonTriples m p).1 ≠ (canonTriples m p).2.1 ∧
      (canonTriples m p).1 ≠ (canonTriples m p).2.2 ∧
      (canonTriples m p).2.1 ≠ (canonTriples m p).2.2) := by
  dsimp only [canonTriples]
  split_ifs with h1
  · exact Or.inl ⟨rfl, rfl⟩
  · have h3 := (canonTripleFinset_card m p).resolve_left h1
    obtain ⟨hij, hik, hjk, _⟩ := (Finset.card_eq_three.mp h3).choose_spec.choose_spec.choose_spec
    exact Or.inr ⟨hij, hik, hjk⟩

private lemma canonTriples_finset_eq (m : ℕ) (p : Fin (m + m.choose 3)) :
    ({(canonTriples m p).1, (canonTriples m p).2.1, (canonTriples m p).2.2} : Finset (Fin m)) =
      canonTripleFinset m p := by
  dsimp only [canonTriples]
  split_ifs with h1
  · conv_rhs => rw [(Finset.card_eq_one.mp h1).choose_spec]
    ext x
    simp
  · have h3 := (canonTripleFinset_card m p).resolve_left h1
    obtain ⟨_, _, _, hs⟩ := (Finset.card_eq_three.mp h3).choose_spec.choose_spec.choose_spec
    exact hs.symm

private lemma canonTriples_finset_inj (m : ℕ) {p q : Fin (m + m.choose 3)} (hpq : p ≠ q) :
    ({(canonTriples m p).1, (canonTriples m p).2.1, (canonTriples m p).2.2} : Finset (Fin m)) ≠
      {(canonTriples m q).1, (canonTriples m q).2.1, (canonTriples m q).2.2} := by
  rw [canonTriples_finset_eq, canonTriples_finset_eq]
  exact (canonTripleFinset m).injective.ne hpq

/-- Whenever `n ≤ m + m.choose 3` and `a : Fin m → ℝ` is injective, there exists an
`{a₀, ..., a_{m-1}}`-assignment on `Fin n × Fin 3`. -/
theorem exists_threeSetAssignment_of_le {n m : ℕ} {a : Fin m → ℝ} (ha : Function.Injective a)
    (hn : n ≤ m + m.choose 3) :
    ∃ r : Fin n × Fin 3 → ℝ, IsThreeSetAssignment a r :=
  exists_threeSetAssignment_of_triples ha (fun p ↦ canonTriples m (Fin.castLE hn p))
    (fun p ↦ canonTriples_valid m (Fin.castLE hn p))
    fun _ _ hpq ↦ canonTriples_finset_inj m ((Fin.castLE_injective hn).ne hpq)

/-- Piecewise `{a₀, ..., a_{M-1}}`-assignment on `Fin n × Fin 3` assigning the first
`n₀ = k + k.choose 3` blocks using triples from an embedded sub-palette `f : Fin k ↪ Fin M` and
assigning each remaining block `p` (`n₀ ≤ p.1`) constant pairwise sum `a (d p)` via vertex rank
`a (d p) / 2`. -/
theorem exists_threeSetAssignment_piecewise {n n₀ k M : ℕ} (hn₀ : n₀ = k + k.choose 3)
    {a : Fin M → ℝ} (ha : Function.Injective a) (f : Fin k ↪ Fin M) (d : Fin n → Fin M)
    (hf : ∀ (p : Fin n) (i : Fin k), n₀ ≤ p.1 → f i ≠ d p)
    (hd : ∀ ⦃p q : Fin n⦄, p ≠ q → n₀ ≤ p.1 → n₀ ≤ q.1 → d p ≠ d q) :
    ∃ r : Fin n × Fin 3 → ℝ, IsThreeSetAssignment a r ∧
      (∀ (p : Fin n) (v : Fin 3), p.1 < n₀ →
        ∃ i j l : Fin k, r (p, v) = (a (f i) + a (f j) - a (f l)) / 2) ∧
      (∀ (p : Fin n) (v : Fin 3), n₀ ≤ p.1 → r (p, v) = a (d p) / 2) := by
  let mt (x : Fin k × Fin k × Fin k) : Fin M × Fin M × Fin M := (f x.1, f x.2.1, f x.2.2)
  have hfs : ∀ x, ({(mt x).1, (mt x).2.1, (mt x).2.2} : Finset (Fin M)) =
      ({x.1, x.2.1, x.2.2} : Finset (Fin k)).map f := fun x ↦ by ext y; simp [mt]
  have hne_s : ∀ (p : Fin n) (x : Fin k × Fin k × Fin k), n₀ ≤ p.1 →
      ({(mt x).1, (mt x).2.1, (mt x).2.2} : Finset (Fin M)) ≠
        ({d p, d p, d p} : Finset (Fin M)) :=
    fun p x hp h ↦ by
      have hm : d p ∈ ({(mt x).1, (mt x).2.1, (mt x).2.2} : Finset (Fin M)) := by rw [h]; simp
      rw [hfs, Finset.mem_map] at hm
      rcases hm with ⟨i, -, hi⟩
      exact hf p i hp hi
  let t : Fin n → Fin M × Fin M × Fin M := fun p ↦
    if hp : p.1 < n₀ then mt (canonTriples k ⟨p.1, by omega⟩) else (d p, d p, d p)
  have ht_valid : ∀ p : Fin n, ((t p).1 = (t p).2.1 ∧ (t p).2.1 = (t p).2.2) ∨
      ((t p).1 ≠ (t p).2.1 ∧ (t p).1 ≠ (t p).2.2 ∧ (t p).2.1 ≠ (t p).2.2) := fun p ↦ by
    dsimp only [t]
    split_ifs with hp
    · rcases canonTriples_valid k ⟨p.1, by omega⟩ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨congrArg f h1, congrArg f h2⟩
      · exact Or.inr ⟨f.injective.ne h1, f.injective.ne h2, f.injective.ne h3⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have ht_inj : ∀ ⦃p q : Fin n⦄, p ≠ q →
      ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin M)) ≠ {(t q).1, (t q).2.1, (t q).2.2} :=
    fun p q hpq ↦ by
      dsimp only [t]
      split_ifs with hp hq hq
      · rw [hfs, hfs]
        exact (Finset.map_injective f).ne (canonTriples_finset_inj k
          (fun h ↦ hpq (Fin.ext (by simpa using congrArg Fin.val h))))
      · exact hne_s q _ (by omega)
      · exact (hne_s p _ (by omega)).symm
      · intro h
        have hm : d p ∈ ({d q, d q, d q} : Finset (Fin M)) := by rw [← h]; simp
        exact hd hpq (by omega) (by omega) (by simpa using hm)
  refine ⟨threeSetRanksFrom a t,
    isThreeSetAssignment_threeSetRanksFrom ha t ht_valid ht_inj, ?_, ?_⟩
  · intro p v hp
    obtain ⟨i, hi, j, hj, l, hl, hr⟩ := threeSetRanksFrom_mem a t p v
    have hmem : ∀ z ∈ ({(t p).1, (t p).2.1, (t p).2.2} : Finset (Fin M)),
        ∃ y : Fin k, f y = z := by
      intro z hz
      simp only [t, hp, ↓reduceDIte, hfs, Finset.mem_map] at hz
      rcases hz with ⟨y, -, rfl⟩
      exact ⟨y, rfl⟩
    obtain ⟨i', rfl⟩ := hmem i hi
    obtain ⟨j', rfl⟩ := hmem j hj
    obtain ⟨l', rfl⟩ := hmem l hl
    exact ⟨i', j', l', hr⟩
  · intro p v hp
    have ht_p : t p = (d p, d p, d p) := by simp [t, Nat.not_lt.mpr hp]
    fin_cases v <;> simp [ht_p]

end ThreeSetConstruction

end Papers.arxiv_2212_00745
