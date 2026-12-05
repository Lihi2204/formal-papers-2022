module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2203_02061.CrankGeneratingSeries
public import Papers.arxiv_2203_02061.VectorUnimodalBijection

/-!
# Combinatorial Crank Decomposition and Unimodal Generating Series

This module formalizes the combinatorial proof of the pentagonal decomposition of $C_m(n)$ in
terms of unimodal composition counts $u_m(n - j(3j - 1)/2)$, together with the formal
power-series reciprocity between `unimodalSeries m` and `crankSeries m` and Stanley's generating
function identities, from Sections 3 and 5 of Cristina Ballantine and Mircea Merca, *Dyson's
crank and unimodal compositions* (`arXiv:2203.02061v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.unimodalCompositionsZero_one`, `unimodalCompositionsMult_one_one`,
  `unimodalCompositionsMult_two_one`, `unimodalCount_zero_one`, `unimodalCount_one_one`,
  `unimodalCount_two_one`, `crankCount_one_eq_unimodalCount_sub`, `hasSum_crankCount_unimodal_one`:
  explicit enumeration at $n = 1$ verifying $u_0(1) = u_1(1) = 1$, $u_2(1) = 0$, and
  $C_m(1) = u_m(1) - u_m(0)$.
* `Papers.arxiv_2203_02061.crankCount_two_eq_finsum_pairEqLen`,
  `crankCount_two_eq_finsum_unimodal`, `crankCount_zero_eq_finsum_pairGtLen`,
  `crankCount_zero_eq_finsum_unimodal`, `crankCount_one_eq_finsum_pairGeLen`,
  `crankCount_one_eq_finsum_unimodal`, `crankCount_eq_finsum_unimodal_all`,
  `crankCount_eq_sum_Icc_unimodal`: bilateral pentagonal decompositions of $C_0(n)$, $C_1(n)$,
  and $C_2(n)$ via vector partitions and unimodal composition bijections for all $n \ge 0$.
* `Papers.arxiv_2203_02061.hasSum_crankCount_unimodal`, `crankCount_eq_tsum_unimodal`:
  convergent bilateral series decomposition of $C_m(n)$ for $n \ge 1$ and $m \in \{0, 1, 2\}$.
* `Papers.arxiv_2203_02061.unimodalSeries_mul_pentagonalSeries`,
  `unimodalSeries_eq_partitionSeries_mul_crankSeries`: formal power-series relation
  $\sum_{n=0}^\infty u_m(n) X^n = (X; X)_\infty^{-1} \sum_{n=0}^\infty C_m(n) X^n$ for
  $m \in \{0, 1, 2\}$.
* `Papers.arxiv_2203_02061.stanley_unimodalSeries_zero_eq`, `stanley_unimodalSeries_one_eq`,
  `unimodalSeries_two_eq`: Stanley's generating function identities for $u_0(n)$ and $u_1(n)$, and
  the companion identity for $u_2(n)$.

## Source correspondence

* `main.tex` lines 285–290 (Corollary 1.6 , Eq. ):
  `hasSum_crankCount_unimodal`, `crankCount_eq_tsum_unimodal`, `crankCount_eq_finsum_unimodal_all`,
  `crankCount_eq_sum_Icc_unimodal`.
* `main.tex` lines 399–410 (Stanley's identities and unimodal–crank power-series bridge):
  `stanley_unimodalSeries_zero_eq`, `stanley_unimodalSeries_one_eq`, `unimodalSeries_two_eq`,
  `unimodalSeries_mul_pentagonalSeries`, `unimodalSeries_eq_partitionSeries_mul_crankSeries`.
* `main.tex` lines 487–513 (Section 5  combinatorial proof):
  `unimodalCompositionsZero_one`, `unimodalCount_zero_one`, `unimodalCount_one_one`,
  `unimodalCount_two_one`, `crankCount_one_eq_unimodalCount_sub`, `hasSum_crankCount_unimodal_one`,
  `crankCount_two_eq_finsum_pairEqLen`, `crankCount_two_eq_finsum_unimodal`,
  `crankCount_zero_eq_finsum_pairGtLen`, `crankCount_zero_eq_finsum_unimodal`,
  `crankCount_one_eq_finsum_pairGeLen`, `crankCount_one_eq_finsum_unimodal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Finite-support pentagonal summation helpers -/

private theorem extendZero_pentagonal_eq_zero_of_notMem_Icc (F : ℕ → ℤ) (n : ℕ) {j : ℤ}
    (hj : j ∉ Finset.Icc (-(n : ℤ)) n) :
    Int.extendZero F ((n : ℤ) - j * (3 * j - 1) / 2) = 0 := by
  rw [← natCast_pentagonal j]
  have hgt : n < pentagonal j := by
    by_contra! hle; exact hj (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le hle))
  exact Int.extendZero_of_neg F (by omega)

private theorem sum_Icc_negOnePow_extendZero_pentagonal (F : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (j.negOnePow : ℤ) * Int.extendZero F ((n : ℤ) - j * (3 * j - 1) / 2)) =
      ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ pentagonal j ≤ n),
        (j.negOnePow : ℤ) * F (n - pentagonal j) := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← natCast_pentagonal j]
  by_cases hj : pentagonal j ≤ n
  · simp only [hj, ↓reduceIte]
    rw [show (n : ℤ) - (pentagonal j : ℤ) = ((n - pentagonal j : ℕ) : ℤ) by omega,
      Int.extendZero_natCast]
  · simp only [hj, ↓reduceIte]; rw [Int.extendZero_of_neg F (by omega), mul_zero]

private theorem finsum_negOnePow_extendZero_pentagonal (F : ℕ → ℤ) (n : ℕ) :
    (∑ᶠ j : ℤ, (j.negOnePow : ℤ) * Int.extendZero F ((n : ℤ) - j * (3 * j - 1) / 2)) =
      ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ pentagonal j ≤ n),
        (j.negOnePow : ℤ) * F (n - pentagonal j) :=
  (Int.finsum_eq_sum_Icc (a := -(n : ℤ)) (b := n) fun j hj ↦ by
    rw [extendZero_pentagonal_eq_zero_of_notMem_Icc F n hj, mul_zero]).trans
    (sum_Icc_negOnePow_extendZero_pentagonal F n)

private theorem hasSum_of_eq_finsum_pentagonal (F : ℕ → ℤ) (n : ℕ) {S : ℤ}
    (hS : S = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) * Int.extendZero F ((n : ℤ) - j * (3 * j - 1) / 2)) :
    HasSum
      (fun j : ℤ ↦ (j.negOnePow : ℤ) * Int.extendZero F ((n : ℤ) - j * (3 * j - 1) / 2)) S := by
  rw [hS, finsum_negOnePow_extendZero_pentagonal, ← sum_Icc_negOnePow_extendZero_pentagonal]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    rw [extendZero_pentagonal_eq_zero_of_notMem_Icc F n hj, mul_zero]

/-! ### Base case $n = 1$ of the combinatorial decomposition -/

private theorem isUnimodalFin_single {n : ℕ} (hn : 0 < n) :
    IsUnimodalFin (Composition.single n hn).blocksFun := by
  rw [isUnimodalFin_iff]; refine ⟨⟨0, by simp⟩, ?_⟩; rw [isModeOfFin_iff]
  refine ⟨fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩ <;>
    · have hi := i.2; have hj := j.2; simp only [Composition.single_length] at hi hj
      rw [show i = j by ext; omega]

private theorem eq_ones_of_compMaxPart_eq_one {n : ℕ} {c : Composition n}
    (hmax : compMaxPart c = 1) : c = Composition.ones n := by
  rw [Composition.eq_ones_iff]; intro x hx
  have h1 : 1 ≤ x := c.one_le_blocks hx
  have h2 : x ≤ 1 := hmax ▸ mem_blocks_le_compMaxPart hx
  omega

/-- The unique unimodal composition of $1$ is the singleton composition $(1)$. -/
@[simp]
theorem unimodalCompositionsZero_one :
    unimodalCompositionsZero 1 = {Composition.single 1 Nat.one_pos} := by
  ext c; simp only [mem_unimodalCompositionsZero_iff, Finset.mem_singleton]
  refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ isUnimodalFin_single Nat.one_pos⟩
  have hc : c = Composition.ones 1 := by
    rw [Composition.eq_ones_iff]; intro x hx
    have := c.one_le_blocks hx; have := c.blocks_le hx; omega
  ext1; simp [hc, Composition.ones_blocks, Composition.single_blocks]

/-- The unique unimodal composition of $1 + 1 = 2$ whose maximal part has multiplicity $1$ is the
singleton composition $(2)$. -/
@[simp]
theorem unimodalCompositionsMult_one_one :
    unimodalCompositionsMult 1 1 = {Composition.single 2 (by decide)} := by
  ext c; simp only [mem_unimodalCompositionsMult_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hcnt⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hpos : 0 < compMaxPart c := compMaxPart_pos (by decide) c
    have hle : compMaxPart c ≤ 2 := compMaxPart_le c
    have hne1 : compMaxPart c ≠ 1 := fun h1 ↦ by
      rw [eq_ones_of_compMaxPart_eq_one h1, compMaxPartCount_ones (by decide)] at hcnt; omega
    have hmem2 : 2 ∈ c.blocks :=
      (show compMaxPart c = 2 by omega) ▸ compMaxPart_mem_blocks (by decide) c
    ext1; rcases c with ⟨_ | ⟨a, _ | ⟨b, tl⟩⟩, hbl_pos, hbl_sum⟩
    · simp at hmem2
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hbl_sum
      simp [hbl_sum, Composition.single_blocks]
    · have := hbl_pos List.mem_cons_self
      have := hbl_pos (List.mem_cons_of_mem a List.mem_cons_self)
      simp only [List.sum_cons] at hbl_sum
      rcases List.mem_cons.mp hmem2 with rfl | hmem'
      · omega
      · rcases List.mem_cons.mp hmem' with rfl | htl
        · omega
        · have := List.le_sum_of_mem htl; omega
  · subst h; refine ⟨isUnimodalFin_single (by decide), ?_⟩
    rw [compMaxPartCount_def, compMaxPart_single (by decide), Composition.single_blocks]; rfl

/-- No unimodal composition of $1 + 2 = 3$ has its maximal part occurring with multiplicity $2$. -/
@[simp]
theorem unimodalCompositionsMult_two_one : unimodalCompositionsMult 2 1 = ∅ := by
  ext c; simp only [mem_unimodalCompositionsMult_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, hcnt⟩
  have hmul : compMaxPartCount c * compMaxPart c ≤ 3 := compMaxPartCount_mul_le c
  have hpos : 0 < compMaxPart c := compMaxPart_pos (by decide) c
  have hmax1 : compMaxPart c = 1 := by rw [hcnt] at hmul; omega
  rw [eq_ones_of_compMaxPart_eq_one hmax1, compMaxPartCount_ones (by decide)] at hcnt; omega

/-- Evaluation $u_0(1) = 1$. -/
theorem unimodalCount_zero_one : unimodalCount 0 1 = 1 := by simp

/-- Evaluation $u_1(1) = 1$. -/
theorem unimodalCount_one_one : unimodalCount 1 1 = 1 := by simp

/-- Evaluation $u_2(1) = 0$. -/
theorem unimodalCount_two_one : unimodalCount 2 1 = 0 := by simp

/-- At $n = 1$, $C_m(1) = u_m(1) - u_m(0)$ holds for every $m \in \{0, 1, 2\}$. -/
theorem crankCount_one_eq_unimodalCount_sub {m : ℕ} (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    crankCount m 1 = (unimodalCount m 1 : ℤ) - (unimodalCount m 0 : ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl
  · rw [crankCount_zero_one, unimodalCount_zero_one, unimodalCount_zero_zero]; rfl
  · rw [crankCount_one_one, unimodalCount_one_one, unimodalCount_pos_zero Nat.one_pos]; rfl
  · rw [crankCount_two_one, unimodalCount_two_one, unimodalCount_pos_zero (by decide)]; rfl

/-- Direct bilateral series evaluation at $n = 1$: only $j = 0$ and $j = 1$ satisfy
$j(3j - 1)/2 \le 1$, yielding $u_m(1) - u_m(0) = C_m(1)$ for $m \in \{0, 1, 2\}$. -/
theorem hasSum_crankCount_unimodal_one {m : ℕ} (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    HasSum
      (fun j : ℤ ↦ (j.negOnePow : ℤ) *
        Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((1 : ℤ) - j * (3 * j - 1) / 2))
      (crankCount m 1) := by
  have hsupp : ∀ j ∉ ({0, 1} : Finset ℤ), (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((1 : ℤ) - j * (3 * j - 1) / 2) = 0 := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    by_cases hmem : j ∈ Finset.Icc (-1 : ℤ) 1
    · have hj_neg1 : j = -1 := by rw [Finset.mem_Icc] at hmem; omega
      subst hj_neg1
      rw [show (1 : ℤ) - (-1 : ℤ) * (3 * (-1 : ℤ) - 1) / 2 = -1 by decide,
        Int.extendZero_of_neg _ (by decide), mul_zero]
    · have hmem' : j ∉ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) := hmem
      have h0 := extendZero_pentagonal_eq_zero_of_notMem_Icc
        (fun r ↦ (unimodalCount m r : ℤ)) 1 hmem'
      rw [Nat.cast_one] at h0; rw [h0, mul_zero]
  have hval : crankCount m 1 = ∑ j ∈ ({0, 1} : Finset ℤ), (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((1 : ℤ) - j * (3 * j - 1) / 2) := by
    rw [Finset.sum_pair (by decide), crankCount_one_eq_unimodalCount_sub hm]
    simp only [Int.negOnePow_zero, Units.val_one, one_mul, Int.negOnePow_one, Units.val_neg,
      neg_one_mul]
    rw [show (1 : ℤ) - 0 * (3 * 0 - 1) / 2 = ((1 : ℕ) : ℤ) by decide,
      show (1 : ℤ) - (3 * 1 - 1) / 2 = ((0 : ℕ) : ℤ) by decide,
      Int.extendZero_natCast, Int.extendZero_natCast, sub_eq_add_neg]
  rw [hval]; exact hasSum_sum_of_ne_finset_zero hsupp

/-! ### Combinatorial crank decomposition via vector partitions and unimodal bijections -/

private theorem card_partitionPair_parts_le {N : ℕ} (x : PartitionPair N) :
    x.2.1.parts.card ≤ N := by
  have hcard : x.2.1.parts.card ≤ x.1.1.1 := by
    simpa [x.2.1.parts_sum] using
      Multiset.card_nsmul_le_sum (s := x.2.1.parts) (a := 1) fun _ ↦ x.2.1.parts_pos
  have := x.1.2; omega

private theorem weightedVectorCount_eq_zero_of_gt {k : ℤ} {n : ℕ} (h : (n : ℤ) < k) :
    weightedVectorCount k n = 0 := by
  rw [weightedVectorCount_def, Finset.sum_eq_zero]; intro π hπ; exfalso
  have hcr : vectorCrank π = k := (Finset.mem_filter.mp hπ).2
  rw [vectorCrank_def] at hcr
  have hcard₂ : π.part₂.parts.card ≤ π.size₂ := by
    simpa [π.part₂.parts_sum] using
      Multiset.card_nsmul_le_sum (s := π.part₂.parts) (a := 1) fun _ ↦ π.part₂.parts_pos
  have := π.size_sum; omega

private theorem sum_Icc_card_partitionPair_eq {N n : ℕ} (hN : N ≤ n) (a : ℤ) :
    (∑ k ∈ Finset.Icc a (n : ℤ), (#(Finset.univ.filter fun x : PartitionPair N ↦
        (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ) = k) : ℤ)) =
      (#(Finset.univ.filter fun x : PartitionPair N ↦
        a ≤ (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ)) : ℤ) := by
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : PartitionPair N ↦
        a ≤ (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ)),
      (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ) ∈ Finset.Icc a (n : ℤ) := fun x hx ↦ by
    have := (Finset.mem_filter.mp hx).2; have := card_partitionPair_parts_le x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hak : a ≤ k := (Finset.mem_Icc.mp hk).1
  congr 1; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ hak, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

private theorem sum_Icc_weightedVectorCount_eq (n : ℕ) (a : ℤ) :
    (∑ k ∈ Finset.Icc a (n : ℤ), weightedVectorCount k n) =
      ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ pentagonal j ≤ n),
        (j.negOnePow : ℤ) *
          (#(Finset.univ.filter fun x : PartitionPair (n - pentagonal j) ↦
            a ≤ (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ)) : ℤ) := by
  simp_rw [weightedVectorCount_eq_finsum_pentagonal, finsum_negOnePow_extendZero_pentagonal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_Icc_card_partitionPair_eq (Nat.sub_le n (pentagonal j)) a]

/-- Pentagonal partition-pair reduction for $C_2(n)$: $C_2(n)$ equals the signed sum over $j \in
\mathbb{Z}$ of unrestricted partition pairs $(\pi_2, \pi_3)$ of $n - j(3j - 1)/2$ with
$\ell(\pi_2) = \ell(\pi_3)$. -/
theorem crankCount_two_eq_finsum_pairEqLen (n : ℕ) :
    crankCount 2 n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun N ↦ (#(Finset.univ.filter fun x : PartitionPair N ↦
        x.2.1.parts.card = x.2.2.parts.card) : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_two_eq_weightedVectorCount_zero, weightedVectorCount_eq_finsum_pentagonal]
  congr 1; funext j; congr 2; funext N; congr 1; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Pentagonal unimodal decomposition for $C_2(n)$ over all $n \ge 0$:
$C_2(n) = \sum_{j \in \mathbb{Z}} (-1)^j u_2(n - j(3j - 1)/2)$. -/
theorem crankCount_two_eq_finsum_unimodal (n : ℕ) :
    crankCount 2 n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount 2 r : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_two_eq_finsum_pairEqLen]; simp_rw [card_pairEqLen_eq_unimodalCount_two]

/-- Pentagonal partition-pair reduction for $C_0(n)$: $C_0(n)$ equals the signed sum over $j \in
\mathbb{Z}$ of unrestricted partition pairs $(\pi_2, \pi_3)$ of $n - j(3j - 1)/2$ with
$\ell(\pi_2) > \ell(\pi_3)$. -/
theorem crankCount_zero_eq_finsum_pairGtLen (n : ℕ) :
    crankCount 0 n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun N ↦ (#(Finset.univ.filter fun x : PartitionPair N ↦
        x.2.2.parts.card < x.2.1.parts.card) : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_zero_eq_finsum_weightedVectorCount,
    Int.finsum_eq_sum_Icc (a := 1) (b := (n : ℤ)) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      split_ifs with hpos <;> [exact weightedVectorCount_eq_zero_of_gt (by omega); rfl]]
  have hpos_sum : (∑ k ∈ Finset.Icc 1 (n : ℤ), if 0 < k then weightedVectorCount k n else 0) =
      ∑ k ∈ Finset.Icc 1 (n : ℤ), weightedVectorCount k n :=
    Finset.sum_congr rfl fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; simp [show 0 < k by omega]
  rw [hpos_sum, sum_Icc_weightedVectorCount_eq n 1, finsum_negOnePow_extendZero_pentagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; congr 1; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Pentagonal unimodal decomposition for $C_0(n)$ over all $n \ge 0$:
$C_0(n) = \sum_{j \in \mathbb{Z}} (-1)^j u_0(n - j(3j - 1)/2)$. -/
theorem crankCount_zero_eq_finsum_unimodal (n : ℕ) :
    crankCount 0 n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount 0 r : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_zero_eq_finsum_pairGtLen]; simp_rw [card_pairGtLen_eq_unimodalCount_zero]

/-- Pentagonal partition-pair reduction for $C_1(n)$: $C_1(n)$ equals the signed sum over $j \in
\mathbb{Z}$ of unrestricted partition pairs $(\pi_2, \pi_3)$ of $n - j(3j - 1)/2$ with
$\ell(\pi_2) \ge \ell(\pi_3)$. -/
theorem crankCount_one_eq_finsum_pairGeLen (n : ℕ) :
    crankCount 1 n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun N ↦ (#(Finset.univ.filter fun x : PartitionPair N ↦
        x.2.2.parts.card ≤ x.2.1.parts.card) : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_one_eq_finsum_weightedVectorCount,
    Int.finsum_eq_sum_Icc (a := 0) (b := (n : ℤ)) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      split_ifs with hnn <;> [exact weightedVectorCount_eq_zero_of_gt (by omega); rfl]]
  have hnn_sum : (∑ k ∈ Finset.Icc 0 (n : ℤ), if 0 ≤ k then weightedVectorCount k n else 0) =
      ∑ k ∈ Finset.Icc 0 (n : ℤ), weightedVectorCount k n :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
  rw [hnn_sum, sum_Icc_weightedVectorCount_eq n 0, finsum_negOnePow_extendZero_pentagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; congr 1; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Pentagonal unimodal decomposition for $C_1(n)$ over all $n \ge 0$:
$C_1(n) = \sum_{j \in \mathbb{Z}} (-1)^j u_1(n - j(3j - 1)/2)$. -/
theorem crankCount_one_eq_finsum_unimodal (n : ℕ) :
    crankCount 1 n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount 1 r : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_one_eq_finsum_pairGeLen]; simp_rw [card_pairGeLen_eq_unimodalCount_one]

/-- Bilateral `finsum` decomposition $C_m(n) = \sum_{j \in \mathbb{Z}} (-1)^j
u_m(n - j(3j - 1)/2)$ valid for every $n \ge 0$ (including $n = 0$) and every
$m \in \{0, 1, 2\}$. -/
theorem crankCount_eq_finsum_unimodal_all (n : ℕ) {m : ℕ}
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    crankCount m n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl
  · exact crankCount_zero_eq_finsum_unimodal n
  · exact crankCount_one_eq_finsum_unimodal n
  · exact crankCount_two_eq_finsum_unimodal n

/-- Finite-interval form of the pentagonal decomposition of $C_m(n)$ over $j \in [-n, n]$ for all
$n \ge 0$ and $m \in \{0, 1, 2\}$. -/
theorem crankCount_eq_sum_Icc_unimodal (n : ℕ) {m : ℕ}
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    crankCount m n = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j.negOnePow : ℤ) *
      Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) := by
  rw [crankCount_eq_finsum_unimodal_all n hm, finsum_negOnePow_extendZero_pentagonal,
    ← sum_Icc_negOnePow_extendZero_pentagonal (fun r ↦ (unimodalCount m r : ℤ)) n]

/-- Convergent bilateral series decomposition of $C_m(n)$ in terms of unimodal composition counts:
for every positive integer $n \ge 1$ and every $m \in \{0, 1, 2\}$, the signed pentagonal shifts
$(-1)^j u_m(n - j(3j - 1)/2)$ sum to $C_m(n)$. -/
theorem hasSum_crankCount_unimodal {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    HasSum
      (fun j : ℤ ↦
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
            ((n : ℤ) - j * (3 * j - 1) / 2))
      (crankCount m n) := by
  rcases eq_or_lt_of_le hn with rfl | _
  · exact hasSum_crankCount_unimodal_one hm
  · exact hasSum_of_eq_finsum_pentagonal _ n (crankCount_eq_finsum_unimodal_all n hm)

/-- Bilateral `tsum` decomposition $C_m(n) = \sum_{j = -\infty}^{\infty} (-1)^j
u_m(n - j(3j - 1)/2)$ for every positive integer $n \ge 1$ and every $m \in \{0, 1, 2\}$. -/
theorem crankCount_eq_tsum_unimodal {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    crankCount m n =
      ∑' j : ℤ,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
            ((n : ℤ) - j * (3 * j - 1) / 2) :=
  (hasSum_crankCount_unimodal hn hm).tsum_eq.symm

/-! ### Unimodal–crank power-series reciprocity and Stanley's identities -/

/-- Multiplying the unimodal composition generating series $\sum_{n=0}^\infty u_m(n) X^n$ by
Euler's pentagonal series $(X; X)_\infty$ yields the crank generating series
$\sum_{n=0}^\infty C_m(n) X^n$ for $m \in \{0, 1, 2\}$. -/
theorem unimodalSeries_mul_pentagonalSeries {m : ℕ} (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    unimodalSeries m * PowerSeries.pentagonalSeries ℤ = crankSeries m := by
  rw [mul_comm]; ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_crankSeries,
    crankCount_eq_finsum_unimodal_all n hm, finsum_negOnePow_extendZero_pentagonal]
  symm; refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro k hk hnot; simp only [Finset.mem_range] at hk
    have hk_not : k ∉ Set.range pentagonal := fun ⟨j, hj⟩ ↦ hnot ⟨j, Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        (neg_le_and_le_of_pentagonal_le (by omega)), by omega⟩), hj⟩
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hk_not, zero_mul]
  · intro j _
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id, coeff_unimodalSeries]

/-- Formal power-series reciprocity between unimodal composition counts and partition crank counts
for $m \in \{0, 1, 2\}$:
$\sum_{n=0}^\infty u_m(n) X^n = (X; X)_\infty^{-1} \sum_{n=0}^\infty C_m(n) X^n$. -/
theorem unimodalSeries_eq_partitionSeries_mul_crankSeries {m : ℕ}
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    unimodalSeries m = Nat.Partition.partitionSeries ℤ * crankSeries m := by
  rw [← unimodalSeries_mul_pentagonalSeries hm, mul_comm, mul_assoc,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]

/-- **Stanley's generating function identity for $u_0(n)$**:
$\sum_{n=0}^\infty u_0(n) X^n = -(X; X)_\infty^{-2} \sum_{r=0}^\infty (-1)^{r+1}
X^{(r+1)(r+2)/2}$. -/
theorem stanley_unimodalSeries_zero_eq :
    unimodalSeries 0 = -Nat.Partition.partitionSeries ℤ ^ 2 *
      ∑' r : ℕ, (-1 : ℤ) ^ (r + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((r + 1) * (r + 2) / 2) := by
  rw [unimodalSeries_eq_partitionSeries_mul_crankSeries (by decide), crankSeries_zero_eq]; ring

/-- **Stanley's generating function identity for $u_1(n)$**:
$\sum_{n=0}^\infty u_1(n) X^n = (X; X)_\infty^{-2} \sum_{r=0}^\infty (-1)^r X^{r(r+1)/2}$. -/
theorem stanley_unimodalSeries_one_eq :
    unimodalSeries 1 = Nat.Partition.partitionSeries ℤ ^ 2 *
      ∑' r : ℕ, (-1 : ℤ) ^ r • (PowerSeries.X : ℤ⟦X⟧) ^ (r * (r + 1) / 2) := by
  rw [unimodalSeries_eq_partitionSeries_mul_crankSeries (by decide), crankSeries_one_eq]; ring

/-- Companion generating function identity for $u_2(n)$:
$\sum_{n=0}^\infty u_2(n) X^n = (X; X)_\infty^{-2} \sum_{r=0}^\infty (-1)^r X^{r(r+1)/2}
(1 - X^{r+1})$. -/
theorem unimodalSeries_two_eq :
    unimodalSeries 2 = Nat.Partition.partitionSeries ℤ ^ 2 *
      ∑' r : ℕ, (-1 : ℤ) ^ r •
        ((PowerSeries.X : ℤ⟦X⟧) ^ (r * (r + 1) / 2) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) := by
  rw [unimodalSeries_eq_partitionSeries_mul_crankSeries (by decide),
    crankSeries_two_eq_vectorCrankSeries_zero, vectorCrankSeries_eq_garvan]
  simp only [Int.natAbs_zero, mul_zero, add_zero]; ring

end Papers.arxiv_2203_02061
