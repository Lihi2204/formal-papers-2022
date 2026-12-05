module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Dimitrov, "New Classes of Binary
   Sequences with High Merit Factor", arXiv:2206.12070 (v1), https://arxiv.org/abs/2206.12070.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12070.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restricted Skew-Symmetric Sequence Classes and Potentials (`arXiv:2206.12070v1`, Section IV)

This module formalizes Section IV of Miroslav Dimitrov,
*"New Classes of Binary Sequences with High Merit Factor"* (`arXiv:2206.12070v1`):

1. **Restriction class inclusions and exact cardinalities**:
   `skewRestrictionClass_subset_restrictionClass`, `natCard_restrictionClass` ($|R_n^k| = 2^{n-k}$),
   and `natCard_skewRestrictionClass` ($|\mathscr{R}_n^k| = 2^{l - k + 1}$ for $n = 2l + 1$).
2. **LABS symmetry operators, $k = 6$ orbit transversal, and subclass hierarchy**:
   energy preservation under $\delta_1, \delta_2, \delta_3$, orbit count $10$ at $k = 6$, explicit
   compositions `tableOneCompositions`, unique symmetry-orbit partition of $\{-1, 1\}^6$ across the
   $10$ representatives, part-count classifications $\mathscr{R}_{21}^{6 \mid m}$ for
   $m \in \{1, 2, 3, 4\}$, and inclusions $\mathbb{B}_n^c \subseteq \mathscr{R}_n^{k \mid m}$.
3. **Sign invariance and worked ternary potential example $Q^z$
   ($n = 21, k = 6, c = [1, 1, 2, 2]$)**:
   invariance of `potential` and `normalizedPotential` under $a \mapsto -a$, explicit evaluation of
   $Q^z$, its $20$-element sidelobe array $S_{Q^z}$, and $\mathbb{E}(Q^z) = 54$.
4. **Head / Body / Tail sidelobe structure and length invariance for $n \ge 3k$**:
   immutability of the first $k$ sidelobes across $\mathscr{R}_n^k(c)$, length-independence of all
   $2k$ squared Head sidelobes, vanishing of all $n - 3k$ Body sidelobes, exact formula and
   evenness of the Tail sidelobes, and exact equality of potentials $\mathscr{U}$ and normalized
   potentials $\mathscr{U}^\star$ across all lengths $i, j \ge 3k$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12070.skewRestrictionClass_subset_restrictionClass`,
  `Papers.arxiv_2206_12070.natCard_restrictionClass`,
  `Papers.arxiv_2206_12070.natCard_skewRestrictionClass`.
* `Papers.arxiv_2206_12070.tableOneCompositions`,
  `Papers.arxiv_2206_12070.existsUnique_tableOneCompositions_applyLabsSymmetry`,
  `Papers.arxiv_2206_12070.tableOneCompositions_orbitRel_bijective`,
  `Papers.arxiv_2206_12070.compositionSkewClass_subset_fixedPartCountSkewClass`.
* `Papers.arxiv_2206_12070.potential_eq_compositionPotential`,
  `Papers.arxiv_2206_12070.normalizedPotential_eq_compositionNormalizedPotential`,
  `Papers.arxiv_2206_12070.zeroedTernarySeq_exampleComp1122`,
  `Papers.arxiv_2206_12070.compositionPotential_exampleComp1122`.
* `Papers.arxiv_2206_12070.revAutocorr_eq_zeroedTernarySeq_of_lt`,
  `Papers.arxiv_2206_12070.revAutocorr_zeroedTernarySeq_body_eq_zero`,
  `Papers.arxiv_2206_12070.even_revAutocorr_zeroedTernarySeq_tail`,
  `Papers.arxiv_2206_12070.potential_eq_of_three_mul_le`,
  `Papers.arxiv_2206_12070.normalizedPotential_eq_of_three_mul_le`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2206.12070v1`, Section IV
  `\label{sec:partitions}`):
  * Restriction classes and cardinalities (L288–293):
    `skewRestrictionClass_subset_restrictionClass`, `natCard_restrictionClass`,
    `natCard_skewRestrictionClass`.
  * LABS symmetries, Table I, and $\mathscr{R}_n^{k \mid m}$
    hierarchy (L298–361): `labsGenerators_preserve_sidelobeEnergy`,
    `natCard_orbits_labsSymmetryGroup_six`, `tableOneBlocks_values`, `tableOneCompositions`,
    `existsUnique_tableOneCompositions_applyLabsSymmetry`,
    `tableOneCompositions_orbitRel_bijective`, `tableOneCompositions_partCounts`,
    `compositionSkewClass_subset_fixedPartCountSkewClass`.
  * Helper ternary sequence $R^z$, sign invariance, and worked example $Q^z$ (L306–332):
    `potential_eq_compositionPotential`, `normalizedPotential_eq_compositionNormalizedPotential`,
    `exampleComp1122`, `zeroedTernarySeq_exampleComp1122`, `sidelobes_exampleComp1122`,
    `compositionPotential_exampleComp1122`, `compositionNormalizedPotential_exampleComp1122`.
  * Head / Body / Tail sidelobe decomposition, normalized potential $\mathscr{U}^\star$, and length
    invariance (L363–374): `revAutocorr_eq_zeroedTernarySeq_of_lt`,
    `revAutocorr_zeroedTernarySeq_head_sq`, `revAutocorr_zeroedTernarySeq_body_eq_zero`,
    `revAutocorr_zeroedTernarySeq_tail_eq`, `even_revAutocorr_zeroedTernarySeq_tail`,
    `disjoint_sigma_skewRestrictionClass`, `potential_eq_of_three_mul_le`,
    `normalizedPotential_eq_of_three_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12070

open CodingTheory

/-! ### 1. Restriction Class Inclusions and Cardinalities (Definition 2) -/

/-- Every skew-symmetric restriction class $\mathscr{R}_n^k(p)$ is contained in the corresponding
binary restriction class $R_n^k(p)$. -/
theorem skewRestrictionClass_subset_restrictionClass (n : ℕ) {k : ℕ} (p : Fin k → ℤ) :
    skewRestrictionClass n p ⊆ restrictionClass n p :=
  fun _ hB ↦ (mem_skewRestrictionClass_iff.mp hB).1

private def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

private lemma boolSign_isBinary (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

private lemma boolSign_decide_eq {x : ℤ} (hx : x = 1 ∨ x = -1) :
    boolSign (decide (x = 1)) = x := by
  rcases hx with rfl | rfl <;> rfl

private lemma decide_boolSign_eq_one (b : Bool) : decide (boolSign b = 1) = b := by
  cases b <;> rfl

private def restrictionClassEquivBool {n k : ℕ} (hk : k ≤ n) {p : Fin k → ℤ}
    (hp : IsBinarySeq p) : restrictionClass n p ≃ (Fin (n - k) → Bool) where
  toFun B i := decide (B.1 ⟨k + i.1, by omega⟩ = 1)
  invFun b :=
    ⟨fun j ↦ if hj : j.1 < k then p ⟨j.1, hj⟩ else boolSign (b ⟨j.1 - k, by omega⟩), by
      rw [mem_restrictionClass_iff]
      refine ⟨isBinarySeq_iff.mpr fun j ↦ ?_, fun i hi ↦ ?_⟩
      · split_ifs with hj
        · exact isBinarySeq_iff.mp hp ⟨j.1, hj⟩
        · exact boolSign_isBinary _
      · simp [i.2]⟩
  left_inv := fun ⟨B, hB⟩ ↦ by
    rcases mem_restrictionClass_iff.mp hB with ⟨hbin, hpre⟩
    ext j
    change (if hj : j.1 < k then p ⟨j.1, hj⟩
      else boolSign (decide (B ⟨k + (j.1 - k), by omega⟩ = 1))) = B j
    by_cases hj : j.1 < k
    · simp only [hj, ↓reduceDIte]
      exact (hpre ⟨j.1, hj⟩ j.2).symm
    · simp only [hj, ↓reduceDIte]
      have hidx : (⟨k + (j.1 - k), by omega⟩ : Fin n) = j := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
      exact boolSign_decide_eq (isBinarySeq_iff.mp hbin j)
  right_inv b := by
    ext i
    have hnot : ¬ k + i.1 < k := by omega
    have hidx : (⟨k + i.1 - k, by omega⟩ : Fin (n - k)) = i := by
      apply Fin.ext; dsimp; omega
    have hval :
        (if hj : k + i.1 < k then p ⟨k + i.1, hj⟩
          else boolSign (b ⟨k + i.1 - k, by omega⟩)) = boolSign (b i) := by
      simp only [hnot, ↓reduceDIte, hidx]
    change decide ((if hj : k + i.1 < k then p ⟨k + i.1, hj⟩
      else boolSign (b ⟨k + i.1 - k, by omega⟩)) = 1) = b i
    rw [hval]
    exact decide_boolSign_eq_one (b i)

/-- The binary restriction class $R_n^k(p)$ of order $k \le n$ has exact cardinality $2^{n - k}$. -/
theorem natCard_restrictionClass {n k : ℕ} (hk : k ≤ n) {p : Fin k → ℤ} (hp : IsBinarySeq p) :
    Nat.card (restrictionClass n p) = 2 ^ (n - k) := by
  rw [Nat.card_congr (restrictionClassEquivBool hk hp)]
  simp

/-- Every binary restriction class $R_n^k(p)$ is finite. -/
theorem finite_restrictionClass (n : ℕ) {k : ℕ} (p : Fin k → ℤ) :
    (restrictionClass n p).Finite := by
  refine (Set.finite_range (fun (b : Fin n → Bool) (i : Fin n) ↦ boolSign (b i))).subset ?_
  intro B hB
  rcases mem_restrictionClass_iff.mp hB with ⟨hbin, _⟩
  refine ⟨fun i ↦ decide (B i = 1), ?_⟩
  ext i
  exact boolSign_decide_eq (isBinarySeq_iff.mp hbin i)

/-- Every skew-symmetric restriction class $\mathscr{R}_n^k(p)$ is finite. -/
theorem finite_skewRestrictionClass (n : ℕ) {k : ℕ} (p : Fin k → ℤ) :
    (skewRestrictionClass n p).Finite :=
  (finite_restrictionClass n p).subset (skewRestrictionClass_subset_restrictionClass n p)

/-- Skew-symmetric restriction classes of distinct ambient lengths are disjoint as subsets of
$\Sigma m, \mathbb{Z}^m$. -/
theorem disjoint_sigma_skewRestrictionClass {i j k : ℕ} (hij : i ≠ j)
    (p : Fin k → ℤ) (q : Fin k → ℤ) :
    Disjoint (Sigma.mk (β := fun m ↦ Fin m → ℤ) i '' skewRestrictionClass i p)
      (Sigma.mk (β := fun m ↦ Fin m → ℤ) j '' skewRestrictionClass j q) := by
  rw [Set.disjoint_iff]
  rintro ⟨m, B⟩ ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
  exact hij (congrArg Sigma.fst (h1.trans h2.symm))

private lemma isBinary_neg_one_pow_mul (r : ℕ) {v : ℤ} (hv : v = 1 ∨ v = -1) :
    (-1 : ℤ) ^ r * v = 1 ∨ (-1 : ℤ) ^ r * v = -1 := by
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases hv with rfl | rfl <;>
    simp [← two_mul, pow_add, pow_mul]

private def skewHalfSeq {n k : ℕ} (hk : k ≤ n / 2 + 1) (p : Fin k → ℤ)
    (b : Fin (n / 2 + 1 - k) → Bool) (m : Fin (n / 2 + 1)) : ℤ :=
  if hm : m.1 < k then p ⟨m.1, hm⟩ else boolSign (b ⟨m.1 - k, by omega⟩)

private def skewFullSeq {n k : ℕ} (hk : k ≤ n / 2 + 1) (p : Fin k → ℤ)
    (b : Fin (n / 2 + 1 - k) → Bool) (j : Fin n) : ℤ :=
  if hj : j.1 ≤ n / 2 then
    skewHalfSeq hk p b ⟨j.1, by omega⟩
  else
    (-1 : ℤ) ^ (j.1 - n / 2) * skewHalfSeq hk p b ⟨n - 1 - j.1, by omega⟩

private lemma skewHalfSeq_isBinary {n k : ℕ} (hk : k ≤ n / 2 + 1) {p : Fin k → ℤ}
    (hp : IsBinarySeq p) (b : Fin (n / 2 + 1 - k) → Bool) (m : Fin (n / 2 + 1)) :
    skewHalfSeq hk p b m = 1 ∨ skewHalfSeq hk p b m = -1 := by
  dsimp [skewHalfSeq]
  split_ifs with hm
  · exact isBinarySeq_iff.mp hp ⟨m.1, hm⟩
  · exact boolSign_isBinary _

private lemma odd_coord_lt {n k : ℕ} (hn : Odd n) (hk : k ≤ n / 2 + 1)
    (i : Fin (n / 2 + 1 - k)) : k + i.1 < n := by
  rcases hn with ⟨l, rfl⟩
  omega

private def skewRestrictionClassEquivBool {n k : ℕ} (hn : Odd n) (hk : k ≤ n / 2 + 1)
    {p : Fin k → ℤ} (hp : IsBinarySeq p) :
    skewRestrictionClass n p ≃ (Fin (n / 2 + 1 - k) → Bool) where
  toFun B i := decide (B.1 ⟨k + i.1, odd_coord_lt hn hk i⟩ = 1)
  invFun b :=
    ⟨skewFullSeq hk p b, by
      rw [mem_skewRestrictionClass_iff, mem_restrictionClass_iff]
      refine ⟨⟨isBinarySeq_iff.mpr fun j ↦ ?_, fun i hi ↦ ?_⟩, isSkewSymmetricSeq_iff.mpr ⟨hn, ?_⟩⟩
      · dsimp [skewFullSeq]
        split_ifs with hj
        · exact skewHalfSeq_isBinary hk hp b _
        · exact isBinary_neg_one_pow_mul _ (skewHalfSeq_isBinary hk hp b _)
      · have hi_le : i.1 ≤ n / 2 := by omega
        simp [skewFullSeq, hi_le, skewHalfSeq, i.2]
      · rcases hn with ⟨l, hl⟩
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp
        · have hgt : ¬ n / 2 + i ≤ n / 2 := by omega
          have hle : n / 2 - i ≤ n / 2 := by omega
          have hsub : n / 2 + i - n / 2 = i := by omega
          have hfin :
              (⟨n - 1 - (n / 2 + i), by omega⟩ : Fin (n / 2 + 1)) = ⟨n / 2 - i, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          simp only [skewFullSeq, hgt, hle, ↓reduceDIte, hsub, hfin]⟩
  left_inv := fun ⟨B, hB⟩ ↦ by
    rcases mem_skewRestrictionClass_iff.mp hB with ⟨hrest, hskew⟩
    rcases mem_restrictionClass_iff.mp hrest with ⟨hbin, hpre⟩
    have hhalf : ∀ m : Fin (n / 2 + 1),
        skewHalfSeq hk p
          (fun i ↦ decide (B ⟨k + i.1, odd_coord_lt hn hk i⟩ = 1)) m =
          B ⟨m.1, by rcases hn with ⟨l, rfl⟩; omega⟩ := by
      intro m
      dsimp [skewHalfSeq]
      by_cases hm : m.1 < k
      · simp only [hm, ↓reduceDIte]
        exact (hpre ⟨m.1, hm⟩ _).symm
      · simp only [hm, ↓reduceDIte]
        have hidx :
            (⟨k + (m.1 - k), odd_coord_lt hn hk ⟨m.1 - k, by omega⟩⟩ : Fin n) =
              ⟨m.1, by rcases hn with ⟨l, rfl⟩; omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]
        exact boolSign_decide_eq (isBinarySeq_iff.mp hbin _)
    ext j
    change skewFullSeq hk p _ j = B j
    dsimp [skewFullSeq]
    by_cases hj : j.1 ≤ n / 2
    · simp only [hj, ↓reduceDIte, hhalf]
    · simp only [hj, ↓reduceDIte, hhalf]
      rcases hn with ⟨l, hl⟩
      have hskew_j := (isSkewSymmetricSeq_iff.mp hskew).2 (j.1 - n / 2) (by omega)
      have hidx1 : (⟨n / 2 + (j.1 - n / 2), by omega⟩ : Fin n) = j := by
        apply Fin.ext; dsimp; omega
      have hidx2 :
          (⟨n / 2 - (j.1 - n / 2), by omega⟩ : Fin n) = ⟨n - 1 - j.1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx1, hidx2] at hskew_j
      exact hskew_j.symm
  right_inv b := by
    ext i
    have hle : k + i.1 ≤ n / 2 := by omega
    have hnot : ¬ k + i.1 < k := by omega
    have hidx : (⟨k + i.1 - k, by omega⟩ : Fin (n / 2 + 1 - k)) = i := by
      apply Fin.ext; dsimp; omega
    have hval : skewFullSeq hk p b ⟨k + i.1, odd_coord_lt hn hk i⟩ = boolSign (b i) := by
      simp only [skewFullSeq, skewHalfSeq, hle, hnot, ↓reduceDIte, hidx]
    change decide (skewFullSeq hk p b ⟨k + i.1, odd_coord_lt hn hk i⟩ = 1) = b i
    rw [hval]
    exact decide_boolSign_eq_one (b i)

/-- For odd length $n = 2l + 1$ and $k \le l + 1$, the skew-symmetric restriction class
$\mathscr{R}_n^k(p)$ has exact cardinality $2^{l - k + 1} = 2^{\lfloor n / 2 \rfloor + 1 - k}$. -/
theorem natCard_skewRestrictionClass {n k : ℕ} (hn : Odd n) (hk : k ≤ n / 2 + 1)
    {p : Fin k → ℤ} (hp : IsBinarySeq p) :
    Nat.card (skewRestrictionClass n p) = 2 ^ (n / 2 + 1 - k) := by
  rw [Nat.card_congr (skewRestrictionClassEquivBool hn hk hp)]
  simp

/-! ### 2. Computable Composition Evaluation Helpers -/

private def computableBlockIndex (blocks : List ℕ) (j : ℕ) : ℕ :=
  match blocks with
  | [] => 0
  | b :: bs => if j < b then 0 else computableBlockIndex bs (j - b) + 1

private lemma computableBlockIndex_spec :
    ∀ (blocks : List ℕ) (j : ℕ), j < blocks.sum →
      computableBlockIndex blocks j < blocks.length ∧
        (blocks.take (computableBlockIndex blocks j)).sum ≤ j ∧
        j < (blocks.take (computableBlockIndex blocks j + 1)).sum
  | [], j, hj => by simp at hj
  | b :: bs, j, hj => by
    dsimp [computableBlockIndex]
    split_ifs with hjb
    · exact ⟨by simp, by simp, by simpa using hjb⟩
    · have hj' : j - b < bs.sum := by simp at hj; omega
      obtain ⟨hlt, hle, hup⟩ := computableBlockIndex_spec bs (j - b) hj'
      refine ⟨by simp; omega, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.sum_cons]
        omega
      · omega

private lemma composition_index_eq_computableBlockIndex {k : ℕ} (c : Composition k) (j : Fin k) :
    (c.index j : ℕ) = computableBlockIndex c.blocks j.1 := by
  have hj : j.1 < c.blocks.sum := c.blocks_sum.symm ▸ j.2
  obtain ⟨hlt, hle, hup⟩ := computableBlockIndex_spec c.blocks j.1 hj
  have hmem : j ∈ Set.range (c.embedding ⟨computableBlockIndex c.blocks j.1, hlt⟩) :=
    c.mem_range_embedding_iff.mpr ⟨hle, hup⟩
  exact (congrArg Fin.val (c.mem_range_embedding_iff'.mp hmem)).symm

private def evalCompPrefix {k : ℕ} (blocks : List ℕ) (a : ℤ) (j : Fin k) : ℤ :=
  (-1 : ℤ) ^ computableBlockIndex blocks j.1 * a

private lemma compositionPrefix_eq_evalCompPrefix {k : ℕ} (c : Composition k) (a : ℤ) :
    compositionPrefix c a = evalCompPrefix c.blocks a := by
  ext j
  rw [compositionPrefix_apply, composition_index_eq_computableBlockIndex]
  rfl

/-! ### 3. LABS Symmetry Operators, Table I (`k = 6`), and Class Hierarchy -/

/-- All three generating operators $\delta_1$ (`seqRev`), $\delta_2$ (`seqNeg`), and $\delta_3$
(`seqAltNeg`) preserve the sidelobe energy $\mathbb{E}(B)$ of any integer sequence $B$. -/
theorem labsGenerators_preserve_sidelobeEnergy {n : ℕ} (B : Fin n → ℤ) :
    sidelobeEnergy (seqRev B) = sidelobeEnergy B ∧
      sidelobeEnergy (seqNeg B) = sidelobeEnergy B ∧
      sidelobeEnergy (seqAltNeg B) = sidelobeEnergy B :=
  ⟨sidelobeEnergy_seqRev B, sidelobeEnergy_seqNeg B, sidelobeEnergy_seqAltNeg B⟩

/-- At restriction order $k = 6$, the LABS symmetry group $G_6$ of order $8$ partitions
$\{-1, 1\}^6$ into $2^{6 - 3} + 2^{\lfloor 6 / 2 \rfloor - 2 + (6 \bmod 2)} = 10$ orbits. -/
theorem natCard_orbits_labsSymmetryGroup_six :
    Nat.card
      (MulAction.orbitRel.Quotient (labsSymmetryGroup 6)
        {x : Fin 6 → ℤ // IsBinarySeq x}) = 10 := by
  rw [card_orbits_labsSymmetryGroup (by decide : 3 ≤ 6)]
  norm_num

/-- Explicit block lists for the $10$ canonical compositions of $6$. -/
def tableOneBlocks : Fin 10 → List ℕ
  | 0 => [6]
  | 1 => [5, 1]
  | 2 => [4, 1, 1]
  | 3 => [4, 2]
  | 4 => [3, 1, 2]
  | 5 => [3, 2, 1]
  | 6 => [3, 3]
  | 7 => [2, 1, 2, 1]
  | 8 => [2, 1, 1, 2]
  | 9 => [2, 2, 2]

/-- The $10$ ordered partitions of $6$ representing the unique $G_6$-symmetry classes:
`[6]`, `[5, 1]`, `[4, 1, 1]`, `[4, 2]`, `[3, 1, 2]`, `[3, 2, 1]`, `[3, 3]`, `[2, 1, 2, 1]`,
`[2, 1, 1, 2]`, and `[2, 2, 2]`. -/
def tableOneCompositions (i : Fin 10) : Composition 6 where
  blocks := tableOneBlocks i
  blocks_pos := by fin_cases i <;> decide
  blocks_sum := by fin_cases i <;> decide

@[simp]
theorem tableOneCompositions_blocks (i : Fin 10) :
    (tableOneCompositions i).blocks = tableOneBlocks i := by
  rfl

/-- Applying a combination of $\delta_2$ (`seqNeg`), $\delta_3$ (`seqAltNeg`), and $\delta_1$
(`seqRev`) to a sequence $x \in \mathbb{Z}^k$. -/
def applyLabsSymmetry {k : ℕ} (s a r : Bool) (x : Fin k → ℤ) : Fin k → ℤ :=
  (if s then seqNeg else id) ((if a then seqAltNeg else id) ((if r then seqRev else id) x))

theorem applyLabsSymmetry_def {k : ℕ} (s a r : Bool) (x : Fin k → ℤ) :
    applyLabsSymmetry s a r x =
      (if s then seqNeg else id)
        ((if a then seqAltNeg else id) ((if r then seqRev else id) x)) := by
  rfl

@[simp]
theorem sidelobeEnergy_applyLabsSymmetry {k : ℕ} (s a r : Bool) (x : Fin k → ℤ) :
    sidelobeEnergy (applyLabsSymmetry s a r x) = sidelobeEnergy x := by
  cases s <;> cases a <;> cases r <;> simp [applyLabsSymmetry_def]

private def evalLabsSymmetry {k : ℕ} (s a r : Bool) (x : Fin k → ℤ) (j : Fin k) : ℤ :=
  (if s then -1 else 1) * (if a then (-1 : ℤ) ^ j.1 else 1) * (if r then x j.rev else x j)

private lemma applyLabsSymmetry_eq_eval {k : ℕ} (s a r : Bool) (x : Fin k → ℤ) :
    applyLabsSymmetry s a r x = evalLabsSymmetry s a r x := by
  ext j
  cases s <;> cases a <;> cases r <;> simp [applyLabsSymmetry_def, evalLabsSymmetry]

private lemma tableOne_disjoint_orbits_aux :
    ∀ i j : Fin 10, i ≠ j → ∀ s₁ a₁ r₁ s₂ a₂ r₂ : Bool,
      List.ofFn (evalLabsSymmetry (k := 6) s₁ a₁ r₁
          (evalCompPrefix (k := 6) (tableOneBlocks i) 1)) ≠
        List.ofFn (evalLabsSymmetry (k := 6) s₂ a₂ r₂
          (evalCompPrefix (k := 6) (tableOneBlocks j) 1)) := by
  decide

/-- Distinct representatives in `tableOneCompositions` lie in strictly disjoint orbits under the
$8$ LABS symmetry operations generated by $\delta_1$, $\delta_2$, and $\delta_3$. -/
theorem tableOneCompositions_not_applyLabsSymmetry_of_ne {i j : Fin 10} (hij : i ≠ j)
    (s a r : Bool) :
    applyLabsSymmetry s a r (compositionPrefix (tableOneCompositions i) 1) ≠
      compositionPrefix (tableOneCompositions j) 1 := by
  have hrhs : compositionPrefix (tableOneCompositions j) 1 =
      applyLabsSymmetry false false false (compositionPrefix (tableOneCompositions j) 1) := by
    simp [applyLabsSymmetry_def]
  rw [hrhs, applyLabsSymmetry_eq_eval, applyLabsSymmetry_eq_eval,
    compositionPrefix_eq_evalCompPrefix, compositionPrefix_eq_evalCompPrefix,
    tableOneCompositions_blocks, tableOneCompositions_blocks]
  intro heq
  exact tableOne_disjoint_orbits_aux i j hij s a r false false false (congrArg List.ofFn heq)

private lemma tableOne_cover_aux :
    ∀ b0 b1 b2 b3 b4 b5 : Bool, ∃ i : Fin 10, ∃ s a r : Bool,
      List.ofFn (evalLabsSymmetry (k := 6) s a r
          (evalCompPrefix (k := 6) (tableOneBlocks i) 1)) =
        [boolSign b0, boolSign b1, boolSign b2, boolSign b3, boolSign b4, boolSign b5] := by
  decide

/-- Every binary sequence $x \in \{-1, 1\}^6$ belongs to the $G_6$-symmetry orbit of a unique
composition representative `tableOneCompositions i`. -/
theorem existsUnique_tableOneCompositions_applyLabsSymmetry {x : Fin 6 → ℤ}
    (hx : IsBinarySeq x) :
    ∃! i : Fin 10, ∃ s a r : Bool,
      applyLabsSymmetry s a r (compositionPrefix (tableOneCompositions i) 1) = x := by
  obtain ⟨i, s, a, r, hcov⟩ :=
    tableOne_cover_aux (decide (x 0 = 1)) (decide (x 1 = 1)) (decide (x 2 = 1))
      (decide (x 3 = 1)) (decide (x 4 = 1)) (decide (x 5 = 1))
  have hx_eq : x = ![boolSign (decide (x 0 = 1)), boolSign (decide (x 1 = 1)),
      boolSign (decide (x 2 = 1)), boolSign (decide (x 3 = 1)),
      boolSign (decide (x 4 = 1)), boolSign (decide (x 5 = 1))] := by
    ext j
    fin_cases j <;> exact (boolSign_decide_eq (isBinarySeq_iff.mp hx _)).symm
  have hmatch : applyLabsSymmetry s a r (compositionPrefix (tableOneCompositions i) 1) = x := by
    rw [applyLabsSymmetry_eq_eval, compositionPrefix_eq_evalCompPrefix,
      tableOneCompositions_blocks]
    ext j
    have hget := congrArg (fun l : List ℤ ↦ l.getD j.1 0) hcov
    rw [hx_eq]
    fin_cases j <;> simpa [List.ofFn_succ] using hget
  refine ⟨i, ⟨s, a, r, hmatch⟩, fun j ⟨s', a', r', hj⟩ ↦ ?_⟩
  by_contra hne
  have heq :
      evalLabsSymmetry (k := 6) s' a' r' (evalCompPrefix (k := 6) (tableOneBlocks j) 1) =
        evalLabsSymmetry (k := 6) s a r (evalCompPrefix (k := 6) (tableOneBlocks i) 1) := by
    rw [← tableOneCompositions_blocks j, ← tableOneCompositions_blocks i,
      ← compositionPrefix_eq_evalCompPrefix, ← compositionPrefix_eq_evalCompPrefix,
      ← applyLabsSymmetry_eq_eval, ← applyLabsSymmetry_eq_eval, hj, hmatch]
  exact tableOne_disjoint_orbits_aux j i hne s' a' r' s a r (congrArg List.ofFn heq)

/-- Explicit evaluation of all $10$ block lists in `tableOneBlocks`. -/
theorem tableOneBlocks_values :
    tableOneBlocks 0 = [6] ∧
      tableOneBlocks 1 = [5, 1] ∧
      tableOneBlocks 2 = [4, 1, 1] ∧
      tableOneBlocks 3 = [4, 2] ∧
      tableOneBlocks 4 = [3, 1, 2] ∧
      tableOneBlocks 5 = [3, 2, 1] ∧
      tableOneBlocks 6 = [3, 3] ∧
      tableOneBlocks 7 = [2, 1, 2, 1] ∧
      tableOneBlocks 8 = [2, 1, 1, 2] ∧
      tableOneBlocks 9 = [2, 2, 2] := by
  decide

/-- Canonical bijection from `Fin 10` (indexing the $10$ compositions `tableOneCompositions`) onto
the orbit quotient of binary sequences $\{-1, 1\}^6$ under `labsSymmetryGroup 6`. -/
theorem tableOneCompositions_orbitRel_bijective :
    Function.Bijective
      (fun i : Fin 10 ↦
        (⟦⟨compositionPrefix (tableOneCompositions i) 1,
            isBinarySeq_compositionPrefix (tableOneCompositions i) (Or.inl rfl)⟩⟧ :
          MulAction.orbitRel.Quotient (labsSymmetryGroup 6)
            {x : Fin 6 → ℤ // IsBinarySeq x})) := by
  classical
  let X := {x : Fin 6 → ℤ // IsBinarySeq x}
  let eX : X ≃ (Fin 6 → Bool) :=
    { toFun := fun x j ↦ decide (x.1 j = 1)
      invFun := fun b ↦ ⟨fun j ↦ boolSign (b j), isBinarySeq_iff.mpr fun j ↦ boolSign_isBinary _⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦
        boolSign_decide_eq (isBinarySeq_iff.mp x.2 j)
      right_inv := fun b ↦ funext fun j ↦ decide_boolSign_eq_one (b j) }
  let _ : Fintype X := Fintype.ofEquiv (Fin 6 → Bool) eX.symm
  let Q := MulAction.orbitRel.Quotient (labsSymmetryGroup 6) X
  let f : Fin 10 → Q := fun i ↦
    ⟦⟨compositionPrefix (tableOneCompositions i) 1,
      isBinarySeq_compositionPrefix (tableOneCompositions i) (Or.inl rfl)⟩⟧
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨i, ⟨s, a, r, hmatch⟩, -⟩ := existsUnique_tableOneCompositions_applyLabsSymmetry y.2
    refine ⟨i, Quotient.sound ?_⟩
    have hs_mem : seqNegPerm 6 ∈ labsSymmetryGroup 6 := by
      rw [labsSymmetryGroup_def]; exact Subgroup.subset_closure (by simp)
    have ha_mem : seqAltNegPerm 6 ∈ labsSymmetryGroup 6 := by
      rw [labsSymmetryGroup_def]; exact Subgroup.subset_closure (by simp)
    have hr_mem : seqRevPerm 6 ∈ labsSymmetryGroup 6 := by
      rw [labsSymmetryGroup_def]; exact Subgroup.subset_closure (by simp)
    let gs : labsSymmetryGroup 6 := if s then ⟨seqNegPerm 6, hs_mem⟩ else 1
    let ga : labsSymmetryGroup 6 := if a then ⟨seqAltNegPerm 6, ha_mem⟩ else 1
    let gr : labsSymmetryGroup 6 := if r then ⟨seqRevPerm 6, hr_mem⟩ else 1
    refine ⟨(gs * (ga * gr))⁻¹, ?_⟩
    dsimp only
    rw [inv_smul_eq_iff]
    symm
    apply Subtype.ext
    have hact :
        ((gs * (ga * gr)) •
            (⟨compositionPrefix (tableOneCompositions i) 1,
              isBinarySeq_compositionPrefix (tableOneCompositions i) (Or.inl rfl)⟩ : X)).1 =
          applyLabsSymmetry s a r (compositionPrefix (tableOneCompositions i) 1) := by
      cases s <;> cases a <;> cases r <;>
        simp [gs, ga, gr, applyLabsSymmetry_def, mul_smul, Subgroup.smul_def,
          Equiv.Perm.smul_def]
    exact hact.trans hmatch
  have hcard : Fintype.card (Fin 10) = Fintype.card Q := by
    have hq : Fintype.card Q = 10 := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_orbits_labsSymmetryGroup_six
    simp [hq]
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩

/-- Part-count classification of `tableOneCompositions` into $1, 2, 3,$ and $4$ parts:
index $0$ has $1$ part; indices $1, 3, 6$ have $2$ parts; indices $2, 4, 5, 9$ have $3$ parts;
and indices $7, 8$ have $4$ parts. -/
theorem tableOneCompositions_partCounts :
    (tableOneCompositions 0).length = 1 ∧
      (tableOneCompositions 1).length = 2 ∧
      (tableOneCompositions 3).length = 2 ∧
      (tableOneCompositions 6).length = 2 ∧
      (tableOneCompositions 2).length = 3 ∧
      (tableOneCompositions 4).length = 3 ∧
      (tableOneCompositions 5).length = 3 ∧
      (tableOneCompositions 9).length = 3 ∧
      (tableOneCompositions 7).length = 4 ∧
      (tableOneCompositions 8).length = 4 := by
  decide

/-- Inclusion $\mathscr{R}_n^k(\mathrm{prefix}(c, a)) \subseteq \mathbb{B}_n^c$ for any valid
initial sign $a \in \{1, -1\}$. -/
theorem skewRestrictionClass_compositionPrefix_subset_compositionSkewClass (n : ℕ) {k : ℕ}
    (c : Composition k) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    skewRestrictionClass n (compositionPrefix c a) ⊆ compositionSkewClass n c :=
  fun _ hB ↦ mem_compositionSkewClass_iff.mpr ⟨a, ha, hB⟩

/-- Exact decomposition $\mathbb{B}_n^c = \mathscr{R}_n^k(\mathrm{prefix}(c, 1)) \cup
\mathscr{R}_n^k(\mathrm{prefix}(c, -1))$. -/
theorem compositionSkewClass_eq_union (n : ℕ) {k : ℕ} (c : Composition k) :
    compositionSkewClass n c =
      skewRestrictionClass n (compositionPrefix c 1) ∪
        skewRestrictionClass n (compositionPrefix c (-1)) := by
  ext B
  simp only [mem_compositionSkewClass_iff, Set.mem_union]
  constructor
  · rintro ⟨a, rfl | rfl, hB⟩
    · exact Or.inl hB
    · exact Or.inr hB
  · rintro (hB | hB)
    · exact ⟨1, Or.inl rfl, hB⟩
    · exact ⟨-1, Or.inr rfl, hB⟩

/-- Inclusion $\mathbb{B}_n^{t_0, \dots, t_g} \subseteq \mathscr{R}_n^{k \mid g + 1}$ into the
fixed-part-count skew-symmetric partition class. -/
theorem compositionSkewClass_subset_fixedPartCountSkewClass (n : ℕ) {k : ℕ} (c : Composition k) :
    compositionSkewClass n c ⊆ fixedPartCountSkewClass n k c.length :=
  fun _ hB ↦ mem_fixedPartCountSkewClass_iff.mpr ⟨c, rfl, hB⟩

/-- Classification of the $10$ skew-symmetric partition classes of `tableOneCompositions` at any
length $n$ into $\mathscr{R}_n^{6 \mid 1}$, $\mathscr{R}_n^{6 \mid 2}$, $\mathscr{R}_n^{6 \mid 3}$,
and $\mathscr{R}_n^{6 \mid 4}$. -/
theorem tableOneCompositions_subset_fixedPartCountSkewClass (n : ℕ) :
    compositionSkewClass n (tableOneCompositions 0) ⊆ fixedPartCountSkewClass n 6 1 ∧
      compositionSkewClass n (tableOneCompositions 1) ⊆ fixedPartCountSkewClass n 6 2 ∧
      compositionSkewClass n (tableOneCompositions 3) ⊆ fixedPartCountSkewClass n 6 2 ∧
      compositionSkewClass n (tableOneCompositions 6) ⊆ fixedPartCountSkewClass n 6 2 ∧
      compositionSkewClass n (tableOneCompositions 2) ⊆ fixedPartCountSkewClass n 6 3 ∧
      compositionSkewClass n (tableOneCompositions 4) ⊆ fixedPartCountSkewClass n 6 3 ∧
      compositionSkewClass n (tableOneCompositions 5) ⊆ fixedPartCountSkewClass n 6 3 ∧
      compositionSkewClass n (tableOneCompositions 9) ⊆ fixedPartCountSkewClass n 6 3 ∧
      compositionSkewClass n (tableOneCompositions 7) ⊆ fixedPartCountSkewClass n 6 4 ∧
      compositionSkewClass n (tableOneCompositions 8) ⊆ fixedPartCountSkewClass n 6 4 := by
  rcases tableOneCompositions_partCounts with
    ⟨h0, h1, h3, h6, h2, h4, h5, h9, h7, h8⟩
  exact ⟨h0 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h1 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h3 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h6 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h2 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h4 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h5 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h9 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h7 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _,
    h8 ▸ compositionSkewClass_subset_fixedPartCountSkewClass n _⟩

/-- Every sequence in $\mathscr{R}_n^{k \mid m}$ belongs to a skew-symmetric restriction class of
order $k$ with a binary prefix. -/
theorem mem_skewRestrictionClass_of_mem_fixedPartCountSkewClass {n k m : ℕ} {B : Fin n → ℤ}
    (hB : B ∈ fixedPartCountSkewClass n k m) :
    ∃ p : Fin k → ℤ, IsBinarySeq p ∧ B ∈ skewRestrictionClass n p := by
  rcases mem_fixedPartCountSkewClass_iff.mp hB with ⟨c, _, hBc⟩
  rcases mem_compositionSkewClass_iff.mp hBc with ⟨a, ha, hBa⟩
  exact ⟨compositionPrefix c a, isBinarySeq_compositionPrefix c ha, hBa⟩

/-! ### 4. Sign Invariance and Worked Example $Q^z$ ($n = 21, k = 6, c = [1, 1, 2, 2]$) -/

/-- Negating the initial sign $a$ leaves every reversed autocorrelation $\hat{C}_u(R^z)$
unchanged. -/
theorem revAutocorr_zeroedTernarySeq_neg (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) (u : ℕ) :
    revAutocorr (zeroedTernarySeq n c (-a)) u = revAutocorr (zeroedTernarySeq n c a) u := by
  simp

/-- Negating the initial sign $a$ preserves the potential $\mathscr{U}$. -/
@[simp]
theorem potential_neg (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) :
    potential n c (-a) = potential n c a := by
  rw [potential_def, potential_def, zeroedTernarySeq_neg, sidelobeEnergy_seqNeg]

/-- For either choice of binary initial sign $a \in \{1, -1\}$, `potential n c a` equals the
canonical composition potential `compositionPotential n c`. -/
theorem potential_eq_compositionPotential (n : ℕ) {k : ℕ} (c : Composition k) {a : ℤ}
    (ha : a = 1 ∨ a = -1) : potential n c a = compositionPotential n c := by
  rcases ha with rfl | rfl
  · rw [compositionPotential_def]
  · rw [potential_neg, compositionPotential_def]

/-- Negating the initial sign $a$ preserves the normalized potential $\mathscr{U}^\star$. -/
@[simp]
theorem normalizedPotential_neg (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) :
    normalizedPotential n c (-a) = normalizedPotential n c a := by
  simp [normalizedPotential_def]

/-- For either choice of binary initial sign $a \in \{1, -1\}$, `normalizedPotential n c a`
equals `compositionNormalizedPotential n c`. -/
theorem normalizedPotential_eq_compositionNormalizedPotential (n : ℕ) {k : ℕ} (c : Composition k)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    normalizedPotential n c a = compositionNormalizedPotential n c := by
  rcases ha with rfl | rfl
  · rw [compositionNormalizedPotential_def]
  · rw [normalizedPotential_neg, compositionNormalizedPotential_def]

private def evalZeroedTernarySeq (n : ℕ) {k : ℕ} (blocks : List ℕ) (a : ℤ) (j : Fin n) : ℤ :=
  if j.1 < k then
    (-1 : ℤ) ^ computableBlockIndex blocks j.1 * a
  else if j.1 < n - k then
    0
  else
    (-1 : ℤ) ^ (j.1 - n / 2) * ((-1 : ℤ) ^ computableBlockIndex blocks (n - 1 - j.1) * a)

private lemma zeroedTernarySeq_eq_eval {n k : ℕ} (hnk : 2 * k ≤ n) (c : Composition k) (a : ℤ) :
    zeroedTernarySeq n c a = evalZeroedTernarySeq n (k := k) c.blocks a := by
  ext j
  dsimp [evalZeroedTernarySeq]
  by_cases hj1 : j.1 < k
  · simp only [hj1, ↓reduceIte]
    rw [zeroedTernarySeq_of_lt_prefix hnk c a hj1, compositionPrefix_apply,
      composition_index_eq_computableBlockIndex]
  · simp only [hj1, ↓reduceIte]
    by_cases hj2 : j.1 < n - k
    · simp only [hj2, ↓reduceIte]
      exact zeroedTernarySeq_of_middle hnk c a (not_lt.mp hj1) hj2
    · simp only [hj2, ↓reduceIte]
      rw [zeroedTernarySeq_of_suffix hnk c a (not_lt.mp hj2), compositionPrefix_apply,
        composition_index_eq_computableBlockIndex]

/-- The worked ordered partition $c = (1, 1, 2, 2)$ of $k = 6$. -/
def exampleComp1122 : Composition 6 where
  blocks := [1, 1, 2, 2]
  blocks_pos := by decide
  blocks_sum := by decide

@[simp]
theorem exampleComp1122_blocks : exampleComp1122.blocks = [1, 1, 2, 2] := by
  rfl

/-- Explicit ternary projection $Q^z$ of $c = (1, 1, 2, 2)$ at length $n = 21$ and $a = 1$:
$Q^z = (1, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 1, 1)$. -/
theorem zeroedTernarySeq_exampleComp1122 :
    zeroedTernarySeq 21 exampleComp1122 1 =
      ![1, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 1, 1] := by
  rw [zeroedTernarySeq_eq_eval (by decide : 2 * 6 ≤ 21)]
  ext j
  fin_cases j <;> decide

/-- Explicit $20$-element sidelobe values $\hat{C}_0(Q^z), \dots, \hat{C}_{19}(Q^z)$ of $Q^z$:
$[1, 0, 1, 0, 1, 0, -5, 0, 3, 0, -1, 0, 0, 0, 0, 0, 0, 0, -4, 0]$. -/
theorem sidelobes_exampleComp1122 (u : Fin 20) :
    revAutocorr (zeroedTernarySeq 21 exampleComp1122 1) u.1 =
      (![1, 0, 1, 0, 1, 0, -5, 0, 3, 0, -1, 0, 0, 0, 0, 0, 0, 0, -4, 0] : Fin 20 → ℤ) u := by
  rw [revAutocorr_def, zeroedTernarySeq_eq_eval (by decide : 2 * 6 ≤ 21), aperiodicAutocorr_def]
  fin_cases u <;> decide

/-- The potential $\mathbb{E}(Q^z)$ of the worked partition $c = (1, 1, 2, 2)$ at $n = 21$ is
$54$. -/
theorem compositionPotential_exampleComp1122 :
    compositionPotential 21 exampleComp1122 = 54 := by
  rw [compositionPotential_def, potential_def, zeroedTernarySeq_eq_eval (by decide : 2 * 6 ≤ 21),
    sidelobeEnergy_def, aperiodicAutocorr_def]
  decide

/-- The normalized potential $\mathscr{U}^\star(Q^z)$ of the worked partition $c = (1, 1, 2, 2)$
at $n = 21$ is $42$. -/
theorem compositionNormalizedPotential_exampleComp1122 :
    compositionNormalizedPotential 21 exampleComp1122 = 42 := by
  rw [compositionNormalizedPotential_def, normalizedPotential_def, revAutocorr_def,
    zeroedTernarySeq_eq_eval (by decide : 2 * 6 ≤ 21), aperiodicAutocorr_def]
  decide

/-! ### 5. Head, Body, and Tail Sidelobe Structure and Length Invariance ($n \ge 3k$) -/

/-- Head immutability: for odd $n \ge 2k$, the first $k$ reversed autocorrelations
$\hat{C}_0(R), \dots, \hat{C}_{k-1}(R)$ of every $R \in \mathscr{R}_n^k(\mathrm{prefix}(c, a))$
coincide with those of the zeroed ternary sequence $R^z$. -/
theorem revAutocorr_eq_zeroedTernarySeq_of_lt {n k : ℕ} (hn : Odd n) (hnk : 2 * k ≤ n)
    (c : Composition k) {a : ℤ} {R : Fin n → ℤ}
    (hR : R ∈ skewRestrictionClass n (compositionPrefix c a)) {u : ℕ} (hu : u < k) :
    revAutocorr R u = revAutocorr (zeroedTernarySeq n c a) u := by
  have hun : u < n := by omega
  rw [revAutocorr_eq_sum R hun, revAutocorr_eq_sum (zeroedTernarySeq n c a) hun]
  rcases mem_skewRestrictionClass_iff.mp hR with ⟨hR_rest, hR_skew⟩
  rcases mem_restrictionClass_iff.mp hR_rest with ⟨_, hR_pre⟩
  have hZ_skew : IsSkewSymmetricSeq (zeroedTernarySeq n c a) :=
    isSkewSymmetricSeq_zeroedTernarySeq hn hnk c a
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt_k : j.1 < k := by omega
  have hleft : R ⟨j.1, by omega⟩ = zeroedTernarySeq n c a ⟨j.1, by omega⟩ := by
    rw [hR_pre ⟨j.1, hj_lt_k⟩ (by omega), zeroedTernarySeq_of_lt_prefix hnk c a hj_lt_k]
  have hm_lt_k : u - j.1 < k := by omega
  have hm_lt_n : u - j.1 < n := by omega
  have hidx :
      (⟨j.1 + (n - 1 - u), by omega⟩ : Fin n) = ⟨n - 1 - (u - j.1), by omega⟩ := by
    apply Fin.ext; dsimp; omega
  have hright :
      R ⟨j.1 + (n - 1 - u), by omega⟩ =
        zeroedTernarySeq n c a ⟨j.1 + (n - 1 - u), by omega⟩ := by
    rw [hidx, hR_skew.apply_sub_one_sub hm_lt_n, hZ_skew.apply_sub_one_sub hm_lt_n,
      hR_pre ⟨u - j.1, hm_lt_k⟩ hm_lt_n, zeroedTernarySeq_of_lt_prefix hnk c a hm_lt_k]
  rw [hleft, hright]

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_sq (m : ℕ) : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
  rw [sq, neg_one_pow_mul_self]

private lemma neg_one_pow_eq_of_add {p q r : ℕ} (h : p + q = r) :
    (-1 : ℤ) ^ p = (-1 : ℤ) ^ r * (-1 : ℤ) ^ q := by
  rw [← h, pow_add, mul_assoc, neg_one_pow_mul_self, mul_one]

/-- Length-independent Head kernel $\sum_{j=0}^u (-1)^{u - j} p_j p_{u - j}$ restricted to
prefix coordinates $j < k$ and $u - j < k$. -/
def headKernel {k : ℕ} (c : Composition k) (a : ℤ) (u : ℕ) : ℤ :=
  ∑ j : Fin (u + 1),
    if hj : j.1 < k ∧ u - j.1 < k then
      (-1 : ℤ) ^ (u - j.1) * compositionPrefix c a ⟨j.1, hj.1⟩ *
        compositionPrefix c a ⟨u - j.1, hj.2⟩
    else 0

theorem headKernel_def {k : ℕ} (c : Composition k) (a : ℤ) (u : ℕ) :
    headKernel c a u =
      ∑ j : Fin (u + 1),
        if hj : j.1 < k ∧ u - j.1 < k then
          (-1 : ℤ) ^ (u - j.1) * compositionPrefix c a ⟨j.1, hj.1⟩ *
            compositionPrefix c a ⟨u - j.1, hj.2⟩
        else 0 := by
  rfl

private lemma revAutocorr_zeroedTernarySeq_head_general {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu : u < 2 * k) :
    revAutocorr (zeroedTernarySeq n c a) u =
      (-1 : ℤ) ^ (n - 1 - n / 2) * headKernel c a u := by
  have hun : u < n := by omega
  have h2k : 2 * k ≤ n := by omega
  rw [revAutocorr_eq_sum (zeroedTernarySeq n c a) hun, headKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hsuf : n - k ≤ (⟨j.1 + (n - 1 - u), by omega⟩ : Fin n).1 := by dsimp; omega
    rw [zeroedTernarySeq_of_lt_prefix h2k c a hj.1,
      zeroedTernarySeq_of_suffix h2k c a hsuf]
    have hfin :
        (⟨n - 1 - (j.1 + (n - 1 - u)), by omega⟩ : Fin k) = ⟨u - j.1, hj.2⟩ := by
      apply Fin.ext; dsimp; omega
    have hpow :
        (-1 : ℤ) ^ (j.1 + (n - 1 - u) - n / 2) =
          (-1 : ℤ) ^ (n - 1 - n / 2) * (-1 : ℤ) ^ (u - j.1) :=
      neg_one_pow_eq_of_add (by omega)
    dsimp only
    rw [hfin, hpow]
    ring
  · rw [mul_zero]
    by_cases hj1 : j.1 < k
    · have hj2 : k ≤ u - j.1 := by omega
      have hm1 : k ≤ (⟨j.1 + (n - 1 - u), by omega⟩ : Fin n).1 := by dsimp; omega
      have hm2 : (⟨j.1 + (n - 1 - u), by omega⟩ : Fin n).1 < n - k := by dsimp; omega
      rw [zeroedTernarySeq_of_middle h2k c a hm1 hm2, mul_zero]
    · have hm1 : k ≤ (⟨j.1, by omega⟩ : Fin n).1 := by dsimp; omega
      have hm2 : (⟨j.1, by omega⟩ : Fin n).1 < n - k := by dsimp; omega
      rw [zeroedTernarySeq_of_middle h2k c a hm1 hm2, zero_mul]

/-- Explicit Head formula for odd length $n \ge 3k$ and $u < 2k$: up to the global sign
$(-1)^{\lfloor n / 2 \rfloor}$, $\hat{C}_u(R^z)$ depends only on the composition prefix of order
$k$. -/
theorem revAutocorr_zeroedTernarySeq_head_eq {n k : ℕ} (hn : Odd n) (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu : u < 2 * k) :
    revAutocorr (zeroedTernarySeq n c a) u =
      (-1 : ℤ) ^ (n / 2) *
        ∑ j : Fin (u + 1),
          if hj : j.1 < k ∧ u - j.1 < k then
            (-1 : ℤ) ^ (u - j.1) * compositionPrefix c a ⟨j.1, hj.1⟩ *
              compositionPrefix c a ⟨u - j.1, hj.2⟩
          else 0 := by
  rw [revAutocorr_zeroedTernarySeq_head_general hnk c a hu, headKernel_def]
  rcases hn with ⟨l, rfl⟩
  have hdiv : (2 * l + 1 - 1) - (2 * l + 1) / 2 = (2 * l + 1) / 2 := by omega
  rw [hdiv]

/-- At the final Head index $u = 2k - 1$ (for $k \ge 1$ and $n \ge 3k$),
$\hat{C}_{2k-1}(R^z) = 0$. -/
theorem revAutocorr_zeroedTernarySeq_two_mul_sub_one {n k : ℕ} (hk : 1 ≤ k) (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) :
    revAutocorr (zeroedTernarySeq n c a) (2 * k - 1) = 0 := by
  rw [revAutocorr_zeroedTernarySeq_head_general hnk c a (by omega : 2 * k - 1 < 2 * k),
    headKernel_def]
  have hzero :
      (∑ j : Fin (2 * k - 1 + 1),
        if hj : j.1 < k ∧ 2 * k - 1 - j.1 < k then
          (-1 : ℤ) ^ (2 * k - 1 - j.1) * compositionPrefix c a ⟨j.1, hj.1⟩ *
            compositionPrefix c a ⟨2 * k - 1 - j.1, hj.2⟩
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (j.1 < k ∧ 2 * k - 1 - j.1 < k) := by omega
    simp [hnot]
  rw [hzero, mul_zero]

/-- Every squared Head sidelobe $\hat{C}_u(R^z)^2$ ($u < 2k$) is completely independent of the
sequence length $n$ for all $n \ge 3k$. -/
theorem revAutocorr_zeroedTernarySeq_head_sq {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu : u < 2 * k) :
    revAutocorr (zeroedTernarySeq n c a) u ^ 2 = headKernel c a u ^ 2 := by
  rw [revAutocorr_zeroedTernarySeq_head_general hnk c a hu, mul_pow, neg_one_pow_sq, one_mul]

/-- Body vanishing: for $n \ge 3k$, all $n - 3k$ middle sidelobes ($2k \le u < n - k$) of $R^z$
are identically zero. -/
theorem revAutocorr_zeroedTernarySeq_body_eq_zero {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu1 : 2 * k ≤ u) (hu2 : u < n - k) :
    revAutocorr (zeroedTernarySeq n c a) u = 0 := by
  have hun : u < n := by omega
  have h2k : 2 * k ≤ n := by omega
  rw [revAutocorr_eq_sum (zeroedTernarySeq n c a) hun]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j.1 < k
  · have hm1 : k ≤ (⟨j.1 + (n - 1 - u), by omega⟩ : Fin n).1 := by dsimp; omega
    have hm2 : (⟨j.1 + (n - 1 - u), by omega⟩ : Fin n).1 < n - k := by dsimp; omega
    rw [zeroedTernarySeq_of_middle h2k c a hm1 hm2, mul_zero]
  · have hm1 : k ≤ (⟨j.1, by omega⟩ : Fin n).1 := by dsimp; omega
    have hm2 : (⟨j.1, by omega⟩ : Fin n).1 < n - k := by dsimp; omega
    rw [zeroedTernarySeq_of_middle h2k c a hm1 hm2, zero_mul]

private lemma sum_range_add_sum_Ico {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    (∑ u ∈ Finset.range a, f u) + (∑ u ∈ Finset.Ico a b, f u) = ∑ u ∈ Finset.range b, f u := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 a b),
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]

private lemma aperiodicAutocorr_eq_sum_range {m : ℕ} (x : Fin m → ℤ) (d : ℕ) :
    aperiodicAutocorr x d =
      ∑ j ∈ Finset.range (m - d),
        if hj : j + d < m then x ⟨j, by omega⟩ * x ⟨j + d, hj⟩ else 0 := by
  rw [aperiodicAutocorr_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 + d < m := by omega
  simp [hj]

/-- Exact lag formula for `aperiodicAutocorr (zeroedTernarySeq n c a) d` when $d < k$ and
$n \ge 3k$: $C_d(R^z) = (1 + (-1)^d) \, C_d(\mathrm{prefix}(c, a))$. -/
theorem aperiodicAutocorr_zeroedTernarySeq_of_lt {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {d : ℕ} (hd : d < k) :
    aperiodicAutocorr (zeroedTernarySeq n c a) d =
      (1 + (-1 : ℤ) ^ d) * aperiodicAutocorr (compositionPrefix c a) d := by
  have h2k : 2 * k ≤ n := by omega
  rw [aperiodicAutocorr_eq_sum_range (zeroedTernarySeq n c a) d,
    ← sum_range_add_sum_Ico (by omega : n - k ≤ n - d),
    ← sum_range_add_sum_Ico (by omega : k - d ≤ n - k)]
  have hpre :
      (∑ j ∈ Finset.range (k - d),
        if hj : j + d < n then
          zeroedTernarySeq n c a ⟨j, by omega⟩ * zeroedTernarySeq n c a ⟨j + d, hj⟩
        else 0) = aperiodicAutocorr (compositionPrefix c a) d := by
    rw [aperiodicAutocorr_eq_sum_range (compositionPrefix c a) d]
    refine Finset.sum_congr rfl fun j hjr ↦ ?_
    rw [Finset.mem_range] at hjr
    have hj_n : j + d < n := by omega
    have hj_k : j + d < k := by omega
    have hj_k0 : j < k := by omega
    simp only [hj_n, hj_k, ↓reduceDIte]
    rw [zeroedTernarySeq_of_lt_prefix h2k c a hj_k0, zeroedTernarySeq_of_lt_prefix h2k c a hj_k]
  have hmid :
      (∑ j ∈ Finset.Ico (k - d) (n - k),
        if hj : j + d < n then
          zeroedTernarySeq n c a ⟨j, by omega⟩ * zeroedTernarySeq n c a ⟨j + d, hj⟩
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hjr ↦ ?_
    rw [Finset.mem_Ico] at hjr
    have hj_n : j + d < n := by omega
    simp only [hj_n, ↓reduceDIte]
    by_cases hj_lt : j < k
    · have hm1 : k ≤ (⟨j + d, hj_n⟩ : Fin n).1 := by dsimp; omega
      have hm2 : (⟨j + d, hj_n⟩ : Fin n).1 < n - k := by dsimp; omega
      rw [zeroedTernarySeq_of_middle h2k c a hm1 hm2, mul_zero]
    · have hm1 : k ≤ (⟨j, by omega⟩ : Fin n).1 := by dsimp; omega
      have hm2 : (⟨j, by omega⟩ : Fin n).1 < n - k := by dsimp; omega
      rw [zeroedTernarySeq_of_middle h2k c a hm1 hm2, zero_mul]
  have hsuf :
      (∑ j ∈ Finset.Ico (n - k) (n - d),
        if hj : j + d < n then
          zeroedTernarySeq n c a ⟨j, by omega⟩ * zeroedTernarySeq n c a ⟨j + d, hj⟩
        else 0) = (-1 : ℤ) ^ d * aperiodicAutocorr (compositionPrefix c a) d := by
    rw [aperiodicAutocorr_eq_sum_range (compositionPrefix c a) d, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ n - 1 - (j + d)) ?_ ?_ ?_ ?_
    · intro j hjr
      rw [Finset.mem_Ico] at hjr
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨n - 1 - d - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hjr
      rw [Finset.mem_Ico] at hjr
      have hj_n : j + d < n := by omega
      have hm_k : n - 1 - (j + d) + d < k := by omega
      simp only [hj_n, hm_k, ↓reduceDIte]
      have hs1 : n - k ≤ (⟨j, by omega⟩ : Fin n).1 := by dsimp; omega
      have hs2 : n - k ≤ (⟨j + d, hj_n⟩ : Fin n).1 := by dsimp; omega
      rw [zeroedTernarySeq_of_suffix h2k c a hs1, zeroedTernarySeq_of_suffix h2k c a hs2]
      have hfin :
          (⟨n - 1 - j, by omega⟩ : Fin k) = ⟨n - 1 - (j + d) + d, hm_k⟩ := by
        apply Fin.ext; dsimp; omega
      have hexp : j + d - n / 2 = (j - n / 2) + d := by omega
      dsimp only
      rw [hfin, hexp, pow_add]
      have hsign :
          (-1 : ℤ) ^ (j - n / 2) * ((-1 : ℤ) ^ (j - n / 2) * (-1 : ℤ) ^ d) = (-1 : ℤ) ^ d := by
        rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
      calc
        ((-1 : ℤ) ^ (j - n / 2) * compositionPrefix c a ⟨n - 1 - (j + d) + d, hm_k⟩) *
            ((-1 : ℤ) ^ (j - n / 2) * (-1 : ℤ) ^ d *
              compositionPrefix c a ⟨n - 1 - (j + d), by omega⟩)
          = ((-1 : ℤ) ^ (j - n / 2) * ((-1 : ℤ) ^ (j - n / 2) * (-1 : ℤ) ^ d)) *
              (compositionPrefix c a ⟨n - 1 - (j + d), by omega⟩ *
                compositionPrefix c a ⟨n - 1 - (j + d) + d, hm_k⟩) := by ring
        _ = (-1 : ℤ) ^ d *
              (compositionPrefix c a ⟨n - 1 - (j + d), by omega⟩ *
                compositionPrefix c a ⟨n - 1 - (j + d) + d, hm_k⟩) := by rw [hsign]
  rw [hpre, hmid, hsuf]
  ring

private lemma revAutocorr_zeroedTernarySeq_tail_general {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu1 : n - k ≤ u) (hu2 : u < n) :
    revAutocorr (zeroedTernarySeq n c a) u =
      (1 + (-1 : ℤ) ^ (n - 1 - u)) * aperiodicAutocorr (compositionPrefix c a) (n - 1 - u) := by
  rw [revAutocorr_of_lt _ hu2, aperiodicAutocorr_zeroedTernarySeq_of_lt hnk c a (by omega)]

/-- Tail formula for odd length $n \ge 3k$ and $n - k \le u < n - 1$: $\hat{C}_u(R^z)$ vanishes
at odd $u$ and equals $2 \, C_{n - 1 - u}(\mathrm{prefix}(c, a))$ at even $u$. -/
theorem revAutocorr_zeroedTernarySeq_tail_eq {n k : ℕ} (hn : Odd n) (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu1 : n - k ≤ u) (hu2 : u < n - 1) :
    revAutocorr (zeroedTernarySeq n c a) u =
      if Even u then 2 * aperiodicAutocorr (compositionPrefix c a) (n - 1 - u) else 0 := by
  rw [revAutocorr_zeroedTernarySeq_tail_general hnk c a hu1 (by omega)]
  rcases hn with ⟨l, rfl⟩
  by_cases hev : Even u
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨m, rfl⟩
    have hd_ev : Even (2 * l + 1 - 1 - (m + m)) := ⟨l - m, by omega⟩
    rcases hd_ev with ⟨q, hq⟩
    rw [hq, ← two_mul, pow_mul, neg_one_sq, one_pow]
    ring
  · simp only [hev, ↓reduceIte]
    have hodd : Odd u := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨m, rfl⟩
    have hd_odd : Odd (2 * l + 1 - 1 - (2 * m + 1)) := ⟨l - m - 1, by omega⟩
    rcases hd_odd with ⟨q, hq⟩
    rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    ring

/-- Every Tail sidelobe $\hat{C}_u(R^z)$ ($u \in [n - k, n - 1)$) for $n \ge 3k$ is an even
integer. -/
theorem even_revAutocorr_zeroedTernarySeq_tail {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) {u : ℕ} (hu : u ∈ Finset.Ico (n - k) (n - 1)) :
    Even (revAutocorr (zeroedTernarySeq n c a) u) := by
  rw [Finset.mem_Ico] at hu
  rw [revAutocorr_zeroedTernarySeq_tail_general hnk c a hu.1 (by omega)]
  rcases Nat.even_or_odd (n - 1 - u) with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨aperiodicAutocorr (compositionPrefix c a) (n - 1 - u), ?_⟩
    rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
    ring
  · refine ⟨0, ?_⟩
    rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    ring

private lemma zeroedTernarySeq_zero_order_eq_zero (n : ℕ) (c : Composition 0) (a : ℤ) :
    zeroedTernarySeq n c a = 0 := by
  ext j
  exact zeroedTernarySeq_of_middle (by omega) c a (Nat.zero_le _) (by simp)

private lemma revAutocorr_zero_seq {n : ℕ} (u : ℕ) :
    revAutocorr (0 : Fin n → ℤ) u = 0 := by
  by_cases hu : u < n
  · rw [revAutocorr_eq_sum _ hu]
    simp
  · exact revAutocorr_of_le _ (not_lt.mp hu)

private lemma sum_head_body_sq_eq {n k : ℕ} (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) :
    (∑ u ∈ Finset.range (n - k), revAutocorr (zeroedTernarySeq n c a) u ^ 2) =
      ∑ u ∈ Finset.range (2 * k), headKernel c a u ^ 2 := by
  rw [← sum_range_add_sum_Ico (by omega : 2 * k ≤ n - k)]
  have hhead :
      (∑ u ∈ Finset.range (2 * k), revAutocorr (zeroedTernarySeq n c a) u ^ 2) =
        ∑ u ∈ Finset.range (2 * k), headKernel c a u ^ 2 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    exact revAutocorr_zeroedTernarySeq_head_sq hnk c a hu
  have hbody :
      (∑ u ∈ Finset.Ico (2 * k) (n - k), revAutocorr (zeroedTernarySeq n c a) u ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_Ico] at hu
    rw [revAutocorr_zeroedTernarySeq_body_eq_zero hnk c a hu.1 hu.2, zero_pow (by decide)]
  rw [hhead, hbody, add_zero]

private lemma sum_tail_eq_sum_lags {n k : ℕ} (hk : 1 ≤ k) (hnk : 3 * k ≤ n)
    (c : Composition k) (a : ℤ) (f : ℤ → ℤ) :
    (∑ u ∈ Finset.Ico (n - k) (n - 1), f (revAutocorr (zeroedTernarySeq n c a) u)) =
      ∑ d ∈ Finset.Ico 1 k,
        f ((1 + (-1 : ℤ) ^ d) * aperiodicAutocorr (compositionPrefix c a) d) := by
  refine Finset.sum_bij (fun u _ ↦ n - 1 - u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_Ico]
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_Ico] at hu₁ hu₂
    omega
  · intro d hd
    rw [Finset.mem_Ico] at hd
    refine ⟨n - 1 - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    rw [Finset.mem_Ico] at hu
    rw [revAutocorr_zeroedTernarySeq_tail_general hnk c a hu.1 (by omega)]

/-- Length invariance of potential $\mathscr{U}$: for any ordered partition `c : Composition k`,
sign $a \in \mathbb{Z}$, and lengths $i, j \ge 3k$, `potential i c a = potential j c a`. -/
theorem potential_eq_of_three_mul_le {k i j : ℕ} (hi : 3 * k ≤ i) (hj : 3 * k ≤ j)
    (c : Composition k) (a : ℤ) :
    potential i c a = potential j c a := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [potential_def, sidelobeEnergy_eq_sum_revAutocorr_sq,
      zeroedTernarySeq_zero_order_eq_zero, revAutocorr_zero_seq, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hcalc : ∀ m : ℕ, 3 * k ≤ m →
        potential m c a =
          (∑ u ∈ Finset.range (2 * k), headKernel c a u ^ 2) +
            ∑ d ∈ Finset.Ico 1 k,
              ((1 + (-1 : ℤ) ^ d) * aperiodicAutocorr (compositionPrefix c a) d) ^ 2 := by
      intro m hm
      rw [potential_def, sidelobeEnergy_eq_sum_revAutocorr_sq,
        ← sum_range_add_sum_Ico (by omega : m - k ≤ m - 1),
        sum_head_body_sq_eq hm c a, sum_tail_eq_sum_lags hk hm c a (fun x ↦ x ^ 2)]
    rw [hcalc i hi, hcalc j hj]

/-- Length invariance of `compositionPotential` for all $i, j \ge 3k$. -/
theorem compositionPotential_eq_of_three_mul_le {k i j : ℕ} (hi : 3 * k ≤ i) (hj : 3 * k ≤ j)
    (c : Composition k) :
    compositionPotential i c = compositionPotential j c := by
  rw [compositionPotential_def, compositionPotential_def]
  exact potential_eq_of_three_mul_le hi hj c 1

/-- Length invariance of normalized potential $\mathscr{U}^\star$: for any ordered partition
`c : Composition k`, sign $a \in \mathbb{Z}$, and lengths $i, j \ge 3k$,
`normalizedPotential i c a = normalizedPotential j c a`. -/
theorem normalizedPotential_eq_of_three_mul_le {k i j : ℕ} (hi : 3 * k ≤ i) (hj : 3 * k ≤ j)
    (c : Composition k) (a : ℤ) :
    normalizedPotential i c a = normalizedPotential j c a := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [normalizedPotential_def, zeroedTernarySeq_zero_order_eq_zero,
      revAutocorr_zero_seq, Int.zero_ediv, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      add_zero]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hcalc : ∀ m : ℕ, 3 * k ≤ m →
        normalizedPotential m c a =
          (∑ u ∈ Finset.range (2 * k), headKernel c a u ^ 2) +
            ∑ d ∈ Finset.Ico 1 k,
              (((1 + (-1 : ℤ) ^ d) * aperiodicAutocorr (compositionPrefix c a) d) / 2) ^ 2 := by
      intro m hm
      rw [normalizedPotential_def, sum_head_body_sq_eq hm c a,
        sum_tail_eq_sum_lags hk hm c a (fun x ↦ (x / 2) ^ 2)]
    rw [hcalc i hi, hcalc j hj]

/-- Length invariance of `compositionNormalizedPotential` for all $i, j \ge 3k$. -/
theorem compositionNormalizedPotential_eq_of_three_mul_le {k i j : ℕ} (hi : 3 * k ≤ i)
    (hj : 3 * k ≤ j) (c : Composition k) :
    compositionNormalizedPotential i c = compositionNormalizedPotential j c := by
  rw [compositionNormalizedPotential_def, compositionNormalizedPotential_def]
  exact normalizedPotential_eq_of_three_mul_le hi hj c 1

end Papers.arxiv_2206_12070
