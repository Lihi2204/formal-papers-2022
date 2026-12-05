/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Slobodan Filipovski,
   Dragan Stevanović, "Spectral properties of balanced trees and dendrimers", arXiv:2210.08337
   (v1), https://arxiv.org/abs/2210.08337, DOI: https://doi.org/10.1016/j.laa.2022.10.020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2210_08337.Defs

/-!
# Characteristic Polynomials of Dendrimers

Formalizes the remaining Section 2 balanced-tree cardinality and active-level bridges and the
Section 3 characteristic polynomial factorizations of dendrimers from
Damnjanović–Filipovski–Stevanović (`arXiv:2210.08337 (v1)`), building on
`Papers.arxiv_2210_08337.Defs` and `PaperLib.Combinatorics.SpectralGraph.BalancedTree`.
All declarations live inside `namespace Papers.arxiv_2210_08337`.

## Main declarations

- **Section 2 balanced-tree bridges**:
  `Papers.arxiv_2210_08337.card_eq_sum_levelCard_of_isBalancedTree`,
  `Papers.arxiv_2210_08337.mem_balancedTreeActiveLevels_iff_eq_or_ne_one`.
- **General dendrimer characteristic polynomial factorization**:
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer`,
  `Papers.arxiv_2210_08337.signedAdjCharpoly_dendrimer`,
  `Papers.arxiv_2210_08337.signedAdjCharpoly_of_isDendrimer`.
- **Low-height dendrimer factorizations**:
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_one`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer_one`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_two`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer_two`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_three`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer_three`.
- **Bokhary–Tabassum remark & concrete `ℤ` witnesses**:
  `Papers.arxiv_2210_08337.dendrimerPoly_three_four_eq_bokhary_iff`,
  `Papers.arxiv_2210_08337.dendrimerPoly_three_three_four_ne_bokhary`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_one_three`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_two_three`,
  `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_three_three`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sc-balanced}`, vertex count formula and active-level remark):
  `Papers.arxiv_2210_08337.card_eq_sum_levelCard_of_isBalancedTree`,
  `Papers.arxiv_2210_08337.mem_balancedTreeActiveLevels_iff_eq_or_ne_one`.
- Section 3:
  - `\label{dendrimer-char}`, `\label{dendrimer-formula}`:
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer`,
    `Papers.arxiv_2210_08337.signedAdjCharpoly_dendrimer`,
    `Papers.arxiv_2210_08337.signedAdjCharpoly_of_isDendrimer`.
  - `\label{l_is_1}`, and `l = 3` factorization:
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_one`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer_one`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_two`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer_two`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_three`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_of_isDendrimer_three`, and concrete `ℤ`
    witnesses `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_one_three`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_two_three`,
    `Papers.arxiv_2210_08337.charpoly_adjMatrix_dendrimer_three_three`.
  - Bokhary–Tabassum remark:
    `Papers.arxiv_2210_08337.dendrimerPoly_three_four_eq_bokhary_iff`,
    `Papers.arxiv_2210_08337.dendrimerPoly_three_three_four_ne_bokhary`.

## Formalization Notes

- In `main.tex` (line 203), the proof sketch of
  `\label{main-balanced}` prints `x W_1(x) I_{n_{l-1}}` in the `(2, 2)` block instead of
  `x Q_1(x) I_{n_{l-1}}`.
- As noted in the Section 3 remark (lines 334–337), Bokhary and Tabassum's reported quartic
  factor `X^4 - 2(k + 1)X^2 + 4(k - 1)` for `l = 3` agrees with the true dendrimer factor
  `W_{3, 4}(X, k) = X^4 - (3k - 2)X^2 + k(k - 1)` if and only if `k = 4` (verified in
  `Papers.arxiv_2210_08337.dendrimerPoly_three_four_eq_bokhary_iff` and refuted at `k = 3` in
  `Papers.arxiv_2210_08337.dendrimerPoly_three_three_four_ne_bokhary`).
-/

public section

namespace Papers.arxiv_2210_08337

open SimpleGraph Polynomial
open scoped Polynomial

/-! ### 1. Section 2 Balanced-Tree Bridges -/

/-- Any finite balanced tree `(G, hG, o)` of height `l` and branching vector `c : Fin l → ℕ+` has
total vertex cardinality `∑ k ∈ Finset.range (l + 1), levelCard l c k`. -/
theorem card_eq_sum_levelCard_of_isBalancedTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) :
    Fintype.card V = ∑ k ∈ Finset.range (l + 1), levelCard l c k := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  rw [Fintype.card_congr e.toEquiv, card_balancedTreeVertex_eq_sum_range]

/-- An index `j` belongs to `balancedTreeActiveLevels l c` if and only if either `j = l + 1` or
`1 ≤ j ≤ l` with branching factor `(c ⟨l - j, _⟩ : ℕ) ≠ 1`. -/
theorem mem_balancedTreeActiveLevels_iff_eq_or_ne_one (l : ℕ) (c : Fin l → ℕ+) (j : ℕ) :
    j ∈ balancedTreeActiveLevels l c ↔
      j = l + 1 ∨ ∃ h : 1 ≤ j ∧ j ≤ l, (c ⟨l - j, by omega⟩ : ℕ) ≠ 1 := by
  rw [mem_balancedTreeActiveLevels_iff, balancedTreeExp_pos_iff]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (rfl | ⟨h, hne⟩)
    · exact ⟨by omega, le_rfl, Or.inl rfl⟩
    · exact ⟨h.1, by omega, Or.inr ⟨h, hne⟩⟩

/-! ### 2. Dendrimer Characteristic Polynomial Factorization -/

/-- Characteristic polynomial factorization for any finite dendrimer `(G, hG, o)` of height
`1 ≤ l` and internal degree `2 ≤ k` over any commutative ring `R`. -/
theorem charpoly_adjMatrix_of_isDendrimer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ} (hl : 1 ≤ l)
    (hk : 2 ≤ k) (hden : IsDendrimer hG o l k) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      dendrimerPoly R l k (l + 1) * dendrimerPoly R l k l ^ (k - 1) *
        ∏ j ∈ Finset.Icc 1 (l - 1),
          dendrimerPoly R l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j)) := by
  have hbal : hG.IsBalancedTree o l (dendrimerBranching l k hk) :=
    (isDendrimer_iff_isBalancedTree hG o l hk).mp hden
  rw [charpoly_adjMatrix_of_isBalancedTree hG hbal R,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ l + 1),
    balancedTreeExp_dendrimerBranching_succ, pow_one,
    balancedTreePoly_dendrimerBranching,
    show l = (l - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega : 1 ≤ (l - 1) + 1),
    ← show l = (l - 1) + 1 by omega, balancedTreeExp_dendrimerBranching_self hk hl,
    balancedTreePoly_dendrimerBranching]
  have hprod :
      (∏ j ∈ Finset.Icc 1 (l - 1),
          balancedTreePoly R l (dendrimerBranching l k hk) j ^
            balancedTreeExp l (dendrimerBranching l k hk) j) =
        ∏ j ∈ Finset.Icc 1 (l - 1),
          dendrimerPoly R l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [balancedTreePoly_dendrimerBranching,
      balancedTreeExp_dendrimerBranching_of_lt hk hj_mem.1 (by omega)]
  rw [hprod]
  ring

/-- Characteristic polynomial factorization for the canonical dendrimer `dendrimer l k hk` of
height `1 ≤ l` and internal degree `2 ≤ k` over any commutative ring `R`. -/
theorem charpoly_adjMatrix_dendrimer (R : Type*) [CommRing R] {l k : ℕ} (hl : 1 ≤ l)
    (hk : 2 ≤ k) :
    ((dendrimer l k hk).adjMatrix R).charpoly =
      dendrimerPoly R l k (l + 1) * dendrimerPoly R l k l ^ (k - 1) *
        ∏ j ∈ Finset.Icc 1 (l - 1),
          dendrimerPoly R l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j)) :=
  charpoly_adjMatrix_of_isDendrimer (dendrimer_isTree l k hk) hl hk
    (isDendrimer_dendrimer l k hk) R

/-- Signed adjacency characteristic polynomial factorization for any finite dendrimer `(G, hG, o)`
of height `1 ≤ l` and internal degree `2 ≤ k` over any commutative ring `R`. -/
theorem signedAdjCharpoly_of_isDendrimer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ} (hl : 1 ≤ l)
    (hk : 2 ≤ k) (hden : IsDendrimer hG o l k) (R : Type*) [CommRing R] :
    G.signedAdjCharpoly R =
      (-1 : R[X]) ^ Fintype.card V *
        (dendrimerPoly R l k (l + 1) * dendrimerPoly R l k l ^ (k - 1) *
          ∏ j ∈ Finset.Icc 1 (l - 1),
            dendrimerPoly R l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j))) := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly,
    charpoly_adjMatrix_of_isDendrimer hG hl hk hden R]

/-- Signed adjacency characteristic polynomial factorization for the canonical dendrimer
`dendrimer l k hk` of height `1 ≤ l` and internal degree `2 ≤ k` over any commutative ring `R`. -/
theorem signedAdjCharpoly_dendrimer (R : Type*) [CommRing R] {l k : ℕ} (hl : 1 ≤ l)
    (hk : 2 ≤ k) :
    (dendrimer l k hk).signedAdjCharpoly R =
      (-1 : R[X]) ^ Fintype.card (BalancedTreeVertex l (dendrimerBranching l k hk)) *
        (dendrimerPoly R l k (l + 1) * dendrimerPoly R l k l ^ (k - 1) *
          ∏ j ∈ Finset.Icc 1 (l - 1),
            dendrimerPoly R l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j))) :=
  signedAdjCharpoly_of_isDendrimer (dendrimer_isTree l k hk) hl hk
    (isDendrimer_dendrimer l k hk) R

/-! ### 3. Low-Height Factorizations (`l = 1, 2, 3`) -/

/-- Closed-form characteristic polynomial `(X ^ 2 - C (k : R)) * X ^ (k - 1)` for any finite
dendrimer `(G, hG, o)` of height `1` and internal degree `2 ≤ k`. -/
theorem charpoly_adjMatrix_of_isDendrimer_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 2 ≤ k)
    (hden : IsDendrimer hG o 1 k) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (k : R)) * Polynomial.X ^ (k - 1) := by
  rw [charpoly_adjMatrix_of_isDendrimer hG (by omega : 1 ≤ 1) hk hden R,
    show (1 - 1 : ℕ) = 0 by rfl, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one,
    dendrimerPoly_succ R (by omega : 1 ≤ 1) k,
    show (1 - 1 : ℕ) = 0 by rfl, dendrimerPoly_one, dendrimerPoly_zero]
  ring

/-- Closed-form characteristic polynomial `(X ^ 2 - C (k : R)) * X ^ (k - 1)` for the canonical
height-`1` dendrimer `dendrimer 1 k hk`. -/
theorem charpoly_adjMatrix_dendrimer_one (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    ((dendrimer 1 k hk).adjMatrix R).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (k : R)) * Polynomial.X ^ (k - 1) :=
  charpoly_adjMatrix_of_isDendrimer_one (dendrimer_isTree 1 k hk) hk
    (isDendrimer_dendrimer 1 k hk) R

/-- Closed-form characteristic polynomial for any finite dendrimer `(G, hG, o)` of height `2` and
internal degree `2 ≤ k`. -/
theorem charpoly_adjMatrix_of_isDendrimer_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 2 ≤ k)
    (hden : IsDendrimer hG o 2 k) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      Polynomial.X ^ (k - 1) ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (k : R) + 1) ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) := by
  have h22 : dendrimerPoly R 2 k 2 = Polynomial.X ^ 2 - Polynomial.C (k : R) + 1 := by
    rw [dendrimerPoly_add_two_of_le R k (by omega : 0 + 2 ≤ 2),
      dendrimerPoly_one, dendrimerPoly_zero, map_sub, map_one]
    ring
  have h23 :
      dendrimerPoly R 2 k 3 =
        Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) := by
    rw [dendrimerPoly_two_three]
    ring
  have hpow : 1 + k * (k - 2) = (k - 1) ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hm1 : 2 + m - 1 = m + 1 := by omega
    have hm2 : 2 + m - 2 = m := by omega
    rw [hm1, hm2]
    ring
  rw [charpoly_adjMatrix_of_isDendrimer hG (by omega : 1 ≤ 2) hk hden R,
    show (2 - 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.prod_singleton,
    show (1 - 1 : ℕ) = 0 by rfl, pow_zero, mul_one,
    dendrimerPoly_one, h22, h23]
  calc
    Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) *
        (Polynomial.X ^ 2 - Polynomial.C (k : R) + 1) ^ (k - 1) *
          Polynomial.X ^ (k * (k - 2))
      = (Polynomial.X * Polynomial.X ^ (k * (k - 2))) *
          (Polynomial.X ^ 2 - Polynomial.C (k : R) + 1) ^ (k - 1) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) := by ring
    _ = Polynomial.X ^ (1 + k * (k - 2)) *
          (Polynomial.X ^ 2 - Polynomial.C (k : R) + 1) ^ (k - 1) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) := by
        rw [add_comm 1, ← pow_succ']
    _ = Polynomial.X ^ (k - 1) ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (k : R) + 1) ^ (k - 1) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) := by rw [hpow]

/-- Closed-form characteristic polynomial for the canonical height-`2` dendrimer
`dendrimer 2 k hk`. -/
theorem charpoly_adjMatrix_dendrimer_two (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    ((dendrimer 2 k hk).adjMatrix R).charpoly =
      Polynomial.X ^ (k - 1) ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (k : R) + 1) ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 1)) :=
  charpoly_adjMatrix_of_isDendrimer_two (dendrimer_isTree 2 k hk) hk
    (isDendrimer_dendrimer 2 k hk) R

/-- Closed-form characteristic polynomial for any finite dendrimer `(G, hG, o)` of height `3` and
internal degree `2 ≤ k`. -/
theorem charpoly_adjMatrix_of_isDendrimer_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 2 ≤ k)
    (hden : IsDendrimer hG o 3 k) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      (Polynomial.X ^ 4 - Polynomial.C (3 * (k : R) - 2) * Polynomial.X ^ 2 +
          Polynomial.C ((k : R) * ((k : R) - 1))) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1)) ^ (k * (k - 2)) *
        Polynomial.X ^ (k - 1) ^ 3 := by
  have h32 : dendrimerPoly R 3 k 2 = Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1) := by
    rw [dendrimerPoly_add_two_of_le R k (by omega : 0 + 2 ≤ 3),
      dendrimerPoly_one, dendrimerPoly_zero]
    ring
  have h33 :
      dendrimerPoly R 3 k 3 =
        Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) := by
    rw [dendrimerPoly_add_two_of_le R k (by omega : 1 + 2 ≤ 3), h32,
      dendrimerPoly_one]
    simp only [map_sub, map_mul, map_ofNat, map_one]
    ring
  have hpow : (k - 1) + k * (k - 2) * (k - 1) = (k - 1) ^ 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hm1 : 2 + m - 1 = m + 1 := by omega
    have hm2 : 2 + m - 2 = m := by omega
    rw [hm1, hm2]
    ring
  rw [charpoly_adjMatrix_of_isDendrimer hG (by omega : 1 ≤ 3) hk hden R,
    show (3 - 1 : ℕ) = 2 by rfl, Finset.prod_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton,
    show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
    pow_one, pow_zero, mul_one,
    dendrimerPoly_three_four, h33, h32, dendrimerPoly_one, mul_pow]
  calc
    (Polynomial.X ^ 4 - Polynomial.C (3 * (k : R) - 2) * Polynomial.X ^ 2 +
          Polynomial.C ((k : R) * ((k : R) - 1))) *
        (Polynomial.X ^ (k - 1) * (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) ^ (k - 1)) *
        (Polynomial.X ^ (k * (k - 2) * (k - 1)) *
          (Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1)) ^ (k * (k - 2)))
      = (Polynomial.X ^ 4 - Polynomial.C (3 * (k : R) - 2) * Polynomial.X ^ 2 +
            Polynomial.C ((k : R) * ((k : R) - 1))) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) ^ (k - 1) *
          (Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1)) ^ (k * (k - 2)) *
          (Polynomial.X ^ (k - 1) * Polynomial.X ^ (k * (k - 2) * (k - 1))) := by ring
    _ = (Polynomial.X ^ 4 - Polynomial.C (3 * (k : R) - 2) * Polynomial.X ^ 2 +
            Polynomial.C ((k : R) * ((k : R) - 1))) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) ^ (k - 1) *
          (Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1)) ^ (k * (k - 2)) *
          Polynomial.X ^ ((k - 1) + k * (k - 2) * (k - 1)) := by rw [pow_add]
    _ = (Polynomial.X ^ 4 - Polynomial.C (3 * (k : R) - 2) * Polynomial.X ^ 2 +
            Polynomial.C ((k : R) * ((k : R) - 1))) *
          (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) ^ (k - 1) *
          (Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1)) ^ (k * (k - 2)) *
          Polynomial.X ^ (k - 1) ^ 3 := by rw [hpow]

/-- Closed-form characteristic polynomial for the canonical height-`3` dendrimer
`dendrimer 3 k hk`. -/
theorem charpoly_adjMatrix_dendrimer_three (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    ((dendrimer 3 k hk).adjMatrix R).charpoly =
      (Polynomial.X ^ 4 - Polynomial.C (3 * (k : R) - 2) * Polynomial.X ^ 2 +
          Polynomial.C ((k : R) * ((k : R) - 1))) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (k : R) - 2)) ^ (k - 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((k : R) - 1)) ^ (k * (k - 2)) *
        Polynomial.X ^ (k - 1) ^ 3 :=
  charpoly_adjMatrix_of_isDendrimer_three (dendrimer_isTree 3 k hk) hk
    (isDendrimer_dendrimer 3 k hk) R

section ConcreteWitnesses

/-- Concrete integer characteristic polynomial witness for `dendrimer 1 3`:
`(X ^ 2 - 3) * X ^ 2`. -/
theorem charpoly_adjMatrix_dendrimer_one_three :
    ((dendrimer 1 3 (by omega)).adjMatrix ℤ).charpoly =
      (Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2 := by
  rw [charpoly_adjMatrix_dendrimer_one ℤ (by omega)]
  norm_num

/-- Concrete integer characteristic polynomial witness for `dendrimer 2 3`:
`X ^ 4 * (X ^ 2 - 2) ^ 2 * (X ^ 2 - 5)`. -/
theorem charpoly_adjMatrix_dendrimer_two_three :
    ((dendrimer 2 3 (by omega)).adjMatrix ℤ).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 2) ^ 2 * (Polynomial.X ^ 2 - 5) := by
  rw [charpoly_adjMatrix_dendrimer_two ℤ (by omega)]
  simp only [Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat, map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Concrete integer characteristic polynomial witness for `dendrimer 3 3`:
`(X ^ 4 - 7 * X ^ 2 + 6) * (X ^ 2 - 4) ^ 2 * (X ^ 2 - 2) ^ 3 * X ^ 8`. -/
theorem charpoly_adjMatrix_dendrimer_three_three :
    ((dendrimer 3 3 (by omega)).adjMatrix ℤ).charpoly =
      (Polynomial.X ^ 4 - 7 * Polynomial.X ^ 2 + 6) * (Polynomial.X ^ 2 - 4) ^ 2 *
        (Polynomial.X ^ 2 - 2) ^ 3 * Polynomial.X ^ 8 := by
  rw [charpoly_adjMatrix_dendrimer_three ℤ (by omega)]
  norm_num

end ConcreteWitnesses

/-! ### 4. Bokhary–Tabassum Remark and Concrete Counterexample -/

/-- Over any commutative ring `R` of characteristic zero, the true `l = 3` top dendrimer factor
`dendrimerPoly R 3 k 4` equals the Bokhary–Tabassum expression
`X ^ 4 - C (2 * ((k : R) + 1)) * X ^ 2 + C (4 * ((k : R) - 1))` if and only if `k = 4`. -/
theorem dendrimerPoly_three_four_eq_bokhary_iff (R : Type*) [CommRing R] [CharZero R] (k : ℕ) :
    dendrimerPoly R 3 k 4 =
        X ^ 4 - C (2 * ((k : R) + 1)) * X ^ 2 + C (4 * ((k : R) - 1)) ↔
      k = 4 := by
  rw [dendrimerPoly_three_four]
  constructor
  · intro h
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 2) h
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C] at hcoeff
    norm_num at hcoeff
    have hcast : (k : R) = ((4 : ℕ) : R) := by
      push_cast
      calc
        (k : R) = 3 * (k : R) - 2 - (2 * (k : R) - 2) := by ring
        _ = 2 * ((k : R) + 1) - (2 * (k : R) - 2) := by
          rw [show 3 * (k : R) - 2 = 2 * ((k : R) + 1) by linear_combination -hcoeff]
        _ = 4 := by ring
    exact Nat.cast_injective hcast
  · rintro rfl
    simp only [Nat.cast_ofNat, map_sub, map_add, map_mul, map_ofNat, map_one]
    ring

/-- Concrete integer witness refuting the Bokhary–Tabassum factor at `k = 3`:
`dendrimerPoly ℤ 3 3 4 = X ^ 4 - 7 * X ^ 2 + 6 ≠ X ^ 4 - 8 * X ^ 2 + 8`. -/
theorem dendrimerPoly_three_three_four_ne_bokhary :
    dendrimerPoly ℤ 3 3 4 ≠ X ^ 4 - 8 * X ^ 2 + 8 := by
  have hne := (dendrimerPoly_three_four_eq_bokhary_iff ℤ 3).not.mpr (by omega)
  simpa [map_ofNat] using hne

end Papers.arxiv_2210_08337
