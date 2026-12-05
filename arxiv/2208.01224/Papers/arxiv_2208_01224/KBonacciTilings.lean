module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks and Dean C. Wills,
   "Sums of k-bonacci Numbers", arXiv:2208.01224 (2022-08-02),
   https://arxiv.org/abs/2208.01224 (DOI: https://doi.org/10.1080/00150517.2023.12427409).
   Original paper copyright (c) 2022 Harold R. Parks and Dean C. Wills, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.NormNum

/-!
# k-Bonacci Numbers and Ruler Tilings

This module formalizes the shifted $k$-bonacci sequence $f_n^{(k)}$ obtained from
`Nat.kBonacci`, its recurrence and basic boundary values ($k = 1$ and the index-shifted
Fibonacci specialization $k = 2$), and its combinatorial interpretation as tilings of a ruler
of length $n$ using tiles of lengths $1$ through $k$ over Mathlib's `Composition n`.

## Main declarations

- `Papers.arxiv_2208_01224.kbonacci`: the integer-indexed shifted $k$-bonacci sequence
  $f_n^{(k)}$ defined via `Nat.kBonacci`, satisfying $f_n^{(k)} = 0$ for $n < 0$,
  $f_0^{(k)} = 1$, and $f_n^{(k)} = \sum_{i=1}^k f_{n-i}^{(k)}$ for $k \ge 1$ and $n \ge 1$.
- `Papers.arxiv_2208_01224.kbonacci_sub_eq_nat_kBonacci`,
  `Papers.arxiv_2208_01224.kbonacci_one_eq_one`,
  `Papers.arxiv_2208_01224.kbonacci_two_eq_fib`,
  `Papers.arxiv_2208_01224.kbonacci_two_sub_one_eq_fib`: shift comparison with
  `Nat.kBonacci` and specializations $f_n^{(1)} = 1$ ($n \ge 0$) and $f_n^{(2)} = F_{n+1}$
  ($n \in \mathbb{N}$).
- `Papers.arxiv_2208_01224.boundedTilings`, `Papers.arxiv_2208_01224.rulerTilingCount`:
  finite sets and integer-indexed counts of compositions of $n$ whose parts lie in
  $\{1, \dots, k\}$.
- `Papers.arxiv_2208_01224.kbonacci_eq_rulerTilingCount`,
  `Papers.arxiv_2208_01224.kbonacci_nat_eq_card_boundedTilings`: equality between $f_n^{(k)}$
  and the number of ruler tilings of length $n$ with tile lengths in $\{1, \dots, k\}$.
- `Papers.arxiv_2208_01224.kbonacci_two_four`,
  `Papers.arxiv_2208_01224.card_boundedTilings_two_four`,
  `Papers.arxiv_2208_01224.exists_five_square_domino_tilings`,
  `Papers.arxiv_2208_01224.kbonacci_four_four`,
  `Papers.arxiv_2208_01224.card_boundedTilings_four_four`: concrete tiling witnesses for
  $f_4^{(2)} = 5$ and $f_4^{(4)} = 8$.

## Source correspondence

- `K-Nacci-2021-FQR3b-preprint.tex`:
  -  (Section 1, lines 133–140): `Papers.arxiv_2208_01224.kbonacci`,
    `Papers.arxiv_2208_01224.kbonacci_of_neg`, `Papers.arxiv_2208_01224.kbonacci_zero`,
    `Papers.arxiv_2208_01224.kbonacci_of_pos`.
  - Section 1, Footnote 1 (lines 125–132):
    `Papers.arxiv_2208_01224.kbonacci_sub_eq_nat_kBonacci`,
    `Papers.arxiv_2208_01224.kbonacci_one_eq_one`,
    `Papers.arxiv_2208_01224.kbonacci_two_eq_fib`,
    `Papers.arxiv_2208_01224.kbonacci_two_sub_one_eq_fib`.
  -  (Section 2, Theorem, lines 288–318):
    `Papers.arxiv_2208_01224.kbonacci_eq_rulerTilingCount`,
    `Papers.arxiv_2208_01224.kbonacci_nat_eq_card_boundedTilings`.
  -  and  (Section 2, Figures 1–2, lines 247,
    284): `Papers.arxiv_2208_01224.kbonacci_two_four`,
    `Papers.arxiv_2208_01224.card_boundedTilings_two_four`,
    `Papers.arxiv_2208_01224.exists_five_square_domino_tilings`,
    `Papers.arxiv_2208_01224.kbonacci_four_four`,
    `Papers.arxiv_2208_01224.card_boundedTilings_four_four`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_01224

open scoped Finset
open PaperLib

/-! ### The k-bonacci recurrence -/

/-- The shifted $k$-bonacci sequence $f_n^{(k)}$ indexed by $n \in \mathbb{Z}$, obtained by
shifting `Nat.kBonacci k` by $k - 1$ so that for $k \ge 1$, $f_n^{(k)} = 0$ for $n < 0$,
$f_0^{(k)} = 1$, and $f_n^{(k)} = \sum_{i=1}^k f_{n-i}^{(k)}$ for $n \ge 1$. -/
def kbonacci (k : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then Nat.kBonacci k (n.toNat + (k - 1)) else 0

/-- Unfolding formula for `Papers.arxiv_2208_01224.kbonacci`. -/
theorem kbonacci_def (k : ℕ) (n : ℤ) :
    kbonacci k n = if 0 ≤ n then Nat.kBonacci k (n.toNat + (k - 1)) else 0 := by
  simp [kbonacci]

/-- For $n < 0$, the $k$-bonacci number $f_n^{(k)}$ vanishes. -/
@[simp]
theorem kbonacci_of_neg {k : ℕ} {n : ℤ} (hn : n < 0) : kbonacci k n = 0 := by
  rw [kbonacci_def]
  split_ifs with h
  · omega
  · rfl

/-- Evaluation of `Papers.arxiv_2208_01224.kbonacci` on natural-number indices in terms of
`Nat.kBonacci`. -/
theorem kbonacci_nat (k n : ℕ) : kbonacci k (n : ℤ) = Nat.kBonacci k (n + (k - 1)) := by
  simp [kbonacci_def]

/-- For $k \ge 1$, the base value of the $k$-bonacci sequence at index $0$ is $1$. -/
@[simp]
theorem kbonacci_zero {k : ℕ} (hk : 1 ≤ k) : kbonacci k 0 = 1 := by
  rw [← Nat.cast_zero, kbonacci_nat, zero_add, Nat.kBonacci_sub_one hk]

/-- Shifting `Papers.arxiv_2208_01224.kbonacci` by $-(k - 1)$ recovers the standard
`Nat.kBonacci` indexing. -/
theorem kbonacci_sub_eq_nat_kBonacci (k n : ℕ) :
    kbonacci k ((n : ℤ) - ((k - 1 : ℕ) : ℤ)) = Nat.kBonacci k n := by
  by_cases h : n < k - 1
  · rw [kbonacci_of_neg (by omega), Nat.kBonacci_eq_zero_of_lt h]
  · have hle : k - 1 ≤ n := Nat.le_of_not_lt h
    have heq : (n : ℤ) - ((k - 1 : ℕ) : ℤ) = ((n - (k - 1) : ℕ) : ℤ) := by omega
    rw [heq, kbonacci_nat, Nat.sub_add_cancel hle]

/-- Natural-number successor recurrence for `Papers.arxiv_2208_01224.kbonacci`. -/
theorem kbonacci_nat_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kbonacci k ((n + 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 (min k (n + 1)), kbonacci k ((n + 1 - i : ℕ) : ℤ) := by
  rw [kbonacci_nat, Nat.kBonacci_eq_sum hk (by omega)]
  have hsub :
      Finset.Ico (max (n + 1 + (k - 1) - k) (k - 1)) (n + 1 + (k - 1)) ⊆
        Finset.Ico (n + 1 + (k - 1) - k) (n + 1 + (k - 1)) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · symm
    refine Finset.sum_nbij' (fun i ↦ n + 1 - i + (k - 1))
      (fun j ↦ n + 1 + (k - 1) - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
    · intro i _
      exact kbonacci_nat k (n + 1 - i)
  · intro j hj hnj
    simp only [Finset.mem_Ico] at hj hnj
    exact Nat.kBonacci_eq_zero_of_lt (by omega)

/-- Recurrence relation $f_n^{(k)} = \sum_{i=1}^k f_{n-i}^{(k)}$ for $k \ge 1$ and $n \ge 1$. -/
theorem kbonacci_of_pos {k : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : 1 ≤ n) :
    kbonacci k n = ∑ i ∈ Finset.Icc 1 k, kbonacci k (n - (i : ℤ)) := by
  cases n with
  | negSucc m =>
    change 1 ≤ Int.negSucc m at hn
    omega
  | ofNat m =>
    change 1 ≤ (m : ℤ) at hn
    change kbonacci k (m : ℤ) = ∑ i ∈ Finset.Icc 1 k, kbonacci k ((m : ℤ) - (i : ℤ))
    cases m with
    | zero => omega
    | succ m =>
      rw [kbonacci_nat_succ hk]
      have hsub : Finset.Icc 1 (min k (m + 1)) ⊆ Finset.Icc 1 k := by
        intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        have hle : i ≤ m + 1 := le_trans hi.2 (min_le_right _ _)
        congr 1
        omega
      · intro i hi hni
        simp only [Finset.mem_Icc] at hi hni
        have hgt : m + 1 < i := by omega
        exact kbonacci_of_neg (by omega)

/-- For $k \ge 1$ and $n \ge 0$, every $k$-bonacci number $f_n^{(k)}$ is strictly positive. -/
theorem kbonacci_pos {k : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : 0 ≤ n) : 0 < kbonacci k n := by
  lift n to ℕ using hn
  rw [kbonacci_nat]
  by_cases hk1 : k = 1
  · subst hk1
    simp [Nat.kBonacci_one_left]
  · exact Nat.kBonacci_pos (by omega) (by omega)

/-- For $k = 1$ and every $n \ge 0$, $f_n^{(1)} = 1$. -/
@[simp]
theorem kbonacci_one_eq_one {n : ℤ} (hn : 0 ≤ n) : kbonacci 1 n = 1 := by
  lift n to ℕ using hn
  rw [kbonacci_nat, Nat.kBonacci_one_left]

/-- For $k = 2$ and every $n \in \mathbb{N}$, $f_n^{(2)}$ equals the shifted Fibonacci number
`Nat.fib (n + 1)`. -/
theorem kbonacci_two_eq_fib (n : ℕ) : kbonacci 2 (n : ℤ) = Nat.fib (n + 1) := by
  rw [kbonacci_nat, Nat.kBonacci_two_eq_fib]

/-- For $k = 2$ and every $n \in \mathbb{N}$, $f_{n-1}^{(2)} = F_n$. -/
theorem kbonacci_two_sub_one_eq_fib (n : ℕ) : kbonacci 2 ((n : ℤ) - 1) = Nat.fib n := by
  simpa [Nat.kBonacci_two_eq_fib] using kbonacci_sub_eq_nat_kBonacci 2 n

/-! ### Ruler tilings with bounded tile lengths -/

/-- The finite set of ruler tilings (compositions) of length $n$ using tiles of lengths
$1$ through $k$. -/
def boundedTilings (k n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ ∀ b ∈ c.blocks, b ≤ k

/-- Explicit filter formula for `Papers.arxiv_2208_01224.boundedTilings`. -/
theorem boundedTilings_def (k n : ℕ) :
    boundedTilings k n = Finset.univ.filter fun c ↦ ∀ b ∈ c.blocks, b ≤ k := by
  simp [boundedTilings]

/-- Membership in `boundedTilings k n`: every tile length in `c.blocks` is at most $k$. -/
@[simp, grind =]
theorem mem_boundedTilings_iff {k n : ℕ} {c : Composition n} :
    c ∈ boundedTilings k n ↔ ∀ b ∈ c.blocks, b ≤ k := by
  simp [boundedTilings]

/-- There is a unique tiling of a length-$0$ ruler (the empty composition). -/
@[simp]
theorem boundedTilings_zero (k : ℕ) : boundedTilings k 0 = {Composition.ones 0} := by
  ext c
  simp only [mem_boundedTilings_iff, Finset.mem_singleton]
  constructor
  · intro _
    ext1
    simp [(Composition.blocks_eq_nil c).mpr rfl]
  · rintro rfl b hb
    simp at hb

/-- The number of $k$-bounded tilings of a ruler of length $0$ is $1$. -/
theorem card_boundedTilings_zero (k : ℕ) : #(boundedTilings k 0) = 1 := by
  simp

/-- When $n \le k$, every composition of $n$ uses tiles of length at most $k$. -/
theorem boundedTilings_eq_univ_of_le {k n : ℕ} (h : n ≤ k) :
    boundedTilings k n = Finset.univ := by
  ext c
  simp only [mem_boundedTilings_iff, Finset.mem_univ, iff_true]
  intro b hb
  exact le_trans (c.blocks_le hb) h

/-- The integer-indexed count of ways to cover a ruler of length $n$ using tiles of lengths $1$
through $k$, equal to $0$ when $n < 0$. -/
def rulerTilingCount (k : ℕ) : ℤ → ℕ
  | Int.ofNat n => #(boundedTilings k n)
  | Int.negSucc _ => 0

/-- There are $0$ ways to tile a ruler of negative length. -/
@[simp]
theorem rulerTilingCount_of_neg {k : ℕ} {n : ℤ} (hn : n < 0) : rulerTilingCount k n = 0 := by
  cases n with
  | ofNat m =>
    change (m : ℤ) < 0 at hn
    omega
  | negSucc _ => rfl

/-- Evaluation of `rulerTilingCount` on nonnegative integers. -/
@[simp]
theorem rulerTilingCount_nat (k n : ℕ) :
    rulerTilingCount k (n : ℤ) = #(boundedTilings k n) := by
  simp [rulerTilingCount]

/-- There is $1$ way to tile a ruler of length $0$. -/
@[simp]
theorem rulerTilingCount_zero (k : ℕ) : rulerTilingCount k 0 = 1 := by
  rw [← Nat.cast_zero, rulerTilingCount_nat, card_boundedTilings_zero]

private theorem boundedTilings_subtype_heq {k n : ℕ}
    {a b : Finset.Icc 1 (min k (n + 1))} (hab : a = b)
    (x : { c : Composition (n + 1 - a.1) // ∀ blk ∈ c.blocks, blk ≤ k })
    (y : { c : Composition (n + 1 - b.1) // ∀ blk ∈ c.blocks, blk ≤ k })
    (hblocks : x.1.blocks = y.1.blocks) : HEq x y := by
  subst hab
  exact heq_of_eq (Subtype.ext (Composition.ext hblocks))

private def boundedTilingsSuccEquiv (k n : ℕ) :
    { c : Composition (n + 1) // ∀ b ∈ c.blocks, b ≤ k } ≃
      Σ ℓ : Finset.Icc 1 (min k (n + 1)),
        { c : Composition (n + 1 - ℓ.1) // ∀ b ∈ c.blocks, b ≤ k } where
  toFun c :=
    have hne : c.1.blocks ≠ [] := by
      intro hnil
      have hsum := c.1.blocks_sum
      simp [hnil] at hsum
    let ℓ := c.1.blocks.getLast hne
    have hℓ_mem : ℓ ∈ c.1.blocks := List.getLast_mem hne
    have hℓ_pos : 1 ≤ ℓ := c.1.one_le_blocks hℓ_mem
    have hℓ_le_k : ℓ ≤ k := c.2 ℓ hℓ_mem
    have hℓ_le_n : ℓ ≤ n + 1 := c.1.blocks_le hℓ_mem
    have hℓ_Icc : ℓ ∈ Finset.Icc 1 (min k (n + 1)) :=
      Finset.mem_Icc.mpr ⟨hℓ_pos, le_min hℓ_le_k hℓ_le_n⟩
    let c' : Composition (n + 1 - ℓ) :=
      { blocks := c.1.blocks.dropLast
        blocks_pos := fun hb ↦ c.1.blocks_pos (List.dropLast_subset _ hb)
        blocks_sum := by
          have hcat := List.dropLast_append_getLast hne
          have hsum := congrArg List.sum hcat
          rw [List.sum_append, List.sum_singleton, c.1.blocks_sum] at hsum
          omega }
    ⟨⟨ℓ, hℓ_Icc⟩, ⟨c', fun b hb ↦ c.2 b (List.dropLast_subset _ hb)⟩⟩
  invFun p :=
    let ℓ := p.1.1
    have hℓ : 1 ≤ ℓ ∧ ℓ ≤ min k (n + 1) := Finset.mem_Icc.mp p.1.2
    have hℓ_pos : 0 < ℓ := hℓ.1
    have hℓ_le_k : ℓ ≤ k := le_trans hℓ.2 (min_le_left _ _)
    have hℓ_le_n : ℓ ≤ n + 1 := le_trans hℓ.2 (min_le_right _ _)
    have hsum : n + 1 - ℓ + ℓ = n + 1 := Nat.sub_add_cancel hℓ_le_n
    let c : Composition (n + 1) :=
      (p.2.1.append (Composition.single ℓ hℓ_pos)).cast hsum
    ⟨c, by
      intro b hb
      simp only [c, Composition.cast_blocks, Composition.append_blocks,
        Composition.single_blocks, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact p.2.2 b hb
      · exact hℓ_le_k⟩
  left_inv c := by
    have hne : c.1.blocks ≠ [] := by
      intro hnil
      have hsum := c.1.blocks_sum
      simp [hnil] at hsum
    apply Subtype.ext
    apply Composition.ext
    simpa [Composition.cast_blocks, Composition.append_blocks, Composition.single_blocks] using
      List.dropLast_append_getLast hne
  right_inv p := by
    rcases p with ⟨⟨ℓ, hℓ⟩, ⟨c', hc'⟩⟩
    have hℓ' : 1 ≤ ℓ ∧ ℓ ≤ min k (n + 1) := Finset.mem_Icc.mp hℓ
    have hℓ_le : ℓ ≤ n + 1 := le_trans hℓ'.2 (min_le_right _ _)
    have hblocks :
        ((c'.append (Composition.single ℓ hℓ'.1)).cast (Nat.sub_add_cancel hℓ_le)).blocks =
          c'.blocks ++ [ℓ] := rfl
    have hgetLast :
        (c'.blocks ++ [ℓ]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)) = ℓ :=
      List.getLast_concat
    have hfst :
        (⟨(c'.blocks ++ [ℓ]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)),
          by simp [hgetLast, hℓ]⟩ : Finset.Icc 1 (min k (n + 1))) = ⟨ℓ, hℓ⟩ :=
      Subtype.ext hgetLast
    exact Sigma.ext hfst (boundedTilings_subtype_heq hfst _ _ (by simp))

/-- Partitioning $k$-bounded tilings of length $n + 1$ by the rightmost tile yields the recurrence
sum over $1 \le \ell \le k$. -/
theorem card_boundedTilings_succ (k n : ℕ) :
    #(boundedTilings k (n + 1)) =
      ∑ i ∈ Finset.Icc 1 k, rulerTilingCount k ((n + 1 : ℤ) - (i : ℤ)) := by
  have hcard1 :
      #(boundedTilings k (n + 1)) =
        Fintype.card { c : Composition (n + 1) // ∀ b ∈ c.blocks, b ≤ k } := by
    rw [boundedTilings_def, Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr (boundedTilingsSuccEquiv k n), Fintype.card_sigma]
  have hsum_eq :
      (∑ a : Finset.Icc 1 (min k (n + 1)),
          Fintype.card { c : Composition (n + 1 - a.1) // ∀ b ∈ c.blocks, b ≤ k }) =
        ∑ i ∈ Finset.Icc 1 (min k (n + 1)), #(boundedTilings k (n + 1 - i)) := by
    rw [Finset.sum_coe_sort (Finset.Icc 1 (min k (n + 1)))
      (fun i ↦ Fintype.card { c : Composition (n + 1 - i) // ∀ b ∈ c.blocks, b ≤ k })]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [boundedTilings_def, Fintype.card_subtype]
  rw [hsum_eq]
  have hsub : Finset.Icc 1 (min k (n + 1)) ⊆ Finset.Icc 1 k := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hle : i ≤ n + 1 := le_trans hi.2 (min_le_right _ _)
    rw [← rulerTilingCount_nat k (n + 1 - i)]
    congr 1
    omega
  · intro i hi hni
    simp only [Finset.mem_Icc] at hi hni
    have hgt : n + 1 < i := by omega
    exact rulerTilingCount_of_neg (by omega)

/-- For all $k \ge 1$ and $n \in \mathbb{Z}$, the $k$-bonacci number $f_n^{(k)}$ equals
the number of ways to tile a ruler of length $n$ with tiles of lengths $1$ through $k$ (with $0$
ways for negative length). -/
theorem kbonacci_eq_rulerTilingCount {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    kbonacci k n = rulerTilingCount k n := by
  cases n with
  | negSucc m => simp
  | ofNat m =>
    change kbonacci k (m : ℤ) = rulerTilingCount k (m : ℤ)
    induction m using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero => simp [hk]
      | succ m =>
        rw [rulerTilingCount_nat, card_boundedTilings_succ k m, kbonacci_of_pos hk (by omega),
          Nat.cast_succ]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : 1 ≤ i ∧ i ≤ k := Finset.mem_Icc.mp hi
        by_cases hle : i ≤ m + 1
        · have heq : (m : ℤ) + 1 - (i : ℤ) = ((m + 1 - i : ℕ) : ℤ) := by omega
          rw [heq]
          exact ih (m + 1 - i) (by omega)
        · have hneg : (m : ℤ) + 1 - (i : ℤ) < 0 := by omega
          rw [kbonacci_of_neg hneg, rulerTilingCount_of_neg hneg]

/-- For all $k \ge 1$ and $n \in \mathbb{N}$, $f_n^{(k)}$ equals the cardinality of
`boundedTilings k n`. -/
theorem kbonacci_nat_eq_card_boundedTilings {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kbonacci k (n : ℤ) = #(boundedTilings k n) := by
  rw [kbonacci_eq_rulerTilingCount hk (n : ℤ), rulerTilingCount_nat]

/-! ### Concrete ruler-tiling examples -/

/-- For $k = 2$ and $n = 4$, $f_4^{(2)} = 5$. -/
theorem kbonacci_two_four : kbonacci 2 4 = 5 := by
  have h := kbonacci_two_eq_fib 4
  norm_num at h
  have hfib : Nat.fib 5 = 5 := by decide
  exact h.trans hfib

/-- There are $5$ tilings of a length-$4$ ruler with squares and dominoes. -/
theorem card_boundedTilings_two_four : #(boundedTilings 2 4) = 5 := by
  have h := kbonacci_nat_eq_card_boundedTilings (k := 2) (by omega) 4
  exact h.symm.trans kbonacci_two_four

/-- Explicit witness displaying the $5$ pairwise distinct square-and-domino tilings of a
length-$4$ ruler. -/
theorem exists_five_square_domino_tilings :
    ∃ c₁ c₂ c₃ c₄ c₅ : Composition 4,
      c₁ ∈ boundedTilings 2 4 ∧ c₂ ∈ boundedTilings 2 4 ∧
      c₃ ∈ boundedTilings 2 4 ∧ c₄ ∈ boundedTilings 2 4 ∧
      c₅ ∈ boundedTilings 2 4 ∧
      c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₁ ≠ c₅ ∧
      c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₂ ≠ c₅ ∧
      c₃ ≠ c₄ ∧ c₃ ≠ c₅ ∧ c₄ ≠ c₅ := by
  let c₁ : Composition 4 := ⟨[1, 1, 1, 1], by decide, by decide⟩
  let c₂ : Composition 4 := ⟨[2, 1, 1], by decide, by decide⟩
  let c₃ : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩
  let c₄ : Composition 4 := ⟨[1, 1, 2], by decide, by decide⟩
  let c₅ : Composition 4 := ⟨[2, 2], by decide, by decide⟩
  refine ⟨c₁, c₂, c₃, c₄, c₅, ?_⟩
  simp only [mem_boundedTilings_iff, ne_eq, Composition.ext_iff]
  decide

/-- For $k = 4$ and $n = 4$, $f_4^{(4)} = 8$. -/
theorem kbonacci_four_four : kbonacci 4 4 = 8 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, kbonacci_nat]
  simpa using Nat.kBonacci_add_eq_two_pow (k := 4) (m := 3) (by omega) (by omega)

/-- There are $8$ tilings of a length-$4$ ruler with tiles of lengths $1$ through $4$. -/
theorem card_boundedTilings_four_four : #(boundedTilings 4 4) = 8 := by
  have h := kbonacci_nat_eq_card_boundedTilings (k := 4) (by omega) 4
  exact h.symm.trans kbonacci_four_four

end Papers.arxiv_2208_01224
