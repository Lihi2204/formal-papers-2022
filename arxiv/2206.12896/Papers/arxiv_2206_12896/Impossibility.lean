module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Leichter, Benjamin Moseley, Kirk
   Pruhs, "On the Impossibility of Decomposing Binary Matroids", arXiv:2206.12896 (v2),
   https://arxiv.org/abs/2206.12896. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidColoring.RankPreservingReduction
public import Papers.arxiv_2206_12896.BinaryMatroid

import Mathlib.Data.Finset.Powerset

/-!
# Impossibility of Decomposing Binary Matroids

This module formalizes Section 2 (Theorem 3, its intermediate flat-covering and pair-extension
proof steps, the asymptotic $(O(1), O(1))$ impossibility corollary for real parameters
$c : \mathbb{R}$, the refutation of `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`,
partition-length bounds and the Erratum 2 counterexample to $\ell \le n$, and intended-domain
non-vacuity and strict-separation witnesses on `binaryMatroid 2` and the Fano matroid
`binaryMatroid 3`) of Marilena Leichter, Benjamin Moseley, and Kirk Pruhs,
*On the Impossibility of Decomposing Binary Matroids* (`arXiv:2206.12896v2`):

1. **Minimum uncolorable flat rank `minUncolorableRank b`**:
   - For any $b \in \mathbb{N}$, `minUncolorableRank b` is the minimum positive integer $d \ge 1$
     such that $(2^d - 1)/d > b$ (equivalently $b \cdot d < 2^d - 1$).
   - By Lemma 1, no rank-$d$ flat of `binaryMatroid n` is $b$-colorable
     when $d = \mathrm{minUncolorableRank}\ b$.
2. **Flat covering, partition length bounds, Erratum 2, and pair-extension bounds**:
   - `FlatCoveredBy X F i` and `exists_part_flatCoveredBy`: in any $(b, c)$-decomposition $X$ of
     `binaryMatroid n`, every uncolorable flat $F$ is covered by at least one part $X_i$.
   - `length_le_mul_rank_of_isBCDecompositionFull` ($\ell \le b \cdot r(M)$) and
     `length_le_rank_of_isBCDecompositionFull_one` ($\ell \le r(M)$ when $b = 1$), together with
     Erratum 2 disproof `exists_isBCDecompositionFull_length_gt_rank` showing $\ell > r(M)$ can
     occur for $b \ge 2$.
   - `ncard_rankDFlats_containing_pair_le_choose`, `ncard_rankDFlats_containing_pair_le_pow`, and
     `ncard_rankDFlats_coveredBy_set_le_qBinom`: pair-extension upper bounds and exact $q$-binomial
     pair counting.
   - `ncard_rankDFlats_mul_le`: aggregate flat-covering bound $|\mathcal{F}_d| \cdot n \le
     4 c^2 2^{n d}$ for $c \ge 1/2$ without relying on $\ell \le n$.
3. **Theorem 3 (Main Theorem), Corollaries, and Conjecture Refutation**:
   - `le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition`: linear bound $n \le 4 c (2^d - 1)
     (2^{d - 1} - 1)$ for all $c : \mathbb{R}$ when $2 \le d \le n$.
   - `le_four_mul_sq_mul_two_pow_of_isBCDecomposable` and
     `le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull`: $n \le 4 c^2 2^{d^2 + d}$ for all
     $n, b \in \mathbb{N}$ and all $c \in \mathbb{R}$ (including $0 < c < 1$).
   - `not_isBCDecomposable_of_gt`, `eventually_not_isBCDecomposable`,
     `not_isBCDecomposable_one_two`, `exists_binary_matroid_not_one_two_decomposable`, and
     `not_bercziSchwarczYamaguchiPartitionReductionConjecture`.
4. **Intended-domain non-vacuity and strict-separation witnesses**:
   - `fano_binaryMatroid_three_properties` (ground cardinality $7$, rank $3$, chromatic number $3$,
     $7$ lines), `binaryMatroid_two_one_one_decomposable` ($(1, 1)$-decomposability witness on
     `binaryMatroid 2`), `binaryMatroid_three_two_one_decomposable` ($(2, 1)$-decomposability on
     `binaryMatroid 3`), `not_isBCDecomposable_three_one_one`, and
     `strict_generalization_binaryMatroid_three`.

## Main declarations

- `Papers.arxiv_2206_12896.minUncolorableRank`
- `Papers.arxiv_2206_12896.not_isColorable_flat_minUncolorableRank`
- `Papers.arxiv_2206_12896.FlatCoveredBy`
- `Papers.arxiv_2206_12896.exists_part_flatCoveredBy`
- `Papers.arxiv_2206_12896.length_le_mul_rank_of_isBCDecompositionFull`
- `Papers.arxiv_2206_12896.length_le_rank_of_isBCDecompositionFull_one`
- `Papers.arxiv_2206_12896.exists_isBCDecompositionFull_length_gt_rank`
- `Papers.arxiv_2206_12896.ncard_rankDFlats_containing_pair_le_choose`
- `Papers.arxiv_2206_12896.ncard_rankDFlats_containing_pair_le_pow`
- `Papers.arxiv_2206_12896.ncard_rankDFlats_mul_le`
- `Papers.arxiv_2206_12896.le_four_mul_sq_mul_two_pow_of_isBCDecomposable`
- `Papers.arxiv_2206_12896.le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull`
- `Papers.arxiv_2206_12896.not_isBCDecomposable_of_gt`
- `Papers.arxiv_2206_12896.eventually_not_isBCDecomposable`
- `Papers.arxiv_2206_12896.not_isBCDecomposable_one_two`
- `Papers.arxiv_2206_12896.exists_binary_matroid_not_one_two_decomposable`
- `Papers.arxiv_2206_12896.not_bercziSchwarczYamaguchiPartitionReductionConjecture`
- `Papers.arxiv_2206_12896.fano_binaryMatroid_three_properties`
- `Papers.arxiv_2206_12896.strict_generalization_binaryMatroid_three`

## Source correspondence

- `ArXiVmain.tex` (`arXiv:2206.12896v2`):
  - Section 2, Theorem 3 (lines 269–308): `minUncolorableRank`, `FlatCoveredBy`,
    `exists_part_flatCoveredBy`, `ncard_rankDFlats_containing_pair_le_choose`,
    `ncard_rankDFlats_containing_pair_le_pow`, `ncard_rankDFlats_mul_le`,
    `le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition`,
    `le_four_mul_sq_mul_two_pow_of_isBCDecomposable`,
    `le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull`,
    `not_isBCDecomposable_of_gt`, `eventually_not_isBCDecomposable`.
  - Abstract (line 100) & Section 1 (lines 146–150): `not_isBCDecomposable_one_two`,
    `exists_binary_matroid_not_one_two_decomposable`,
    `not_bercziSchwarczYamaguchiPartitionReductionConjecture`,
    `strict_generalization_binaryMatroid_three`.

## Formalization Notes

- **Erratum 2 (`ArXiVmain.tex:297`, Case-1 proof-step discrepancy)**: In the proof of Theorem 3,
  line 297 asserts that the number of parts $\ell$ of an arbitrary $(b, c)$-decomposition of
  `binaryMatroid n` satisfies $\ell \le n$. While $\ell \le b \cdot M.\mathrm{rank}$ holds in
  general (`length_le_mul_rank_of_isBCDecompositionFull`) and specializes to $\ell \le n$ when
  $b = 1$ (`length_le_rank_of_isBCDecompositionFull_one`), $\ell \le n$ fails for $b \ge 2$
  (`exists_isBCDecompositionFull_length_gt_rank`, witnessed on `binaryMatroid 2` with
  $\ell = 3 > 2 = \mathrm{rank}$). Theorem 3 (`le_four_mul_sq_mul_two_pow_of_isBCDecomposable`)
  remains valid for all $c \in \mathbb{R}$ without $\ell \le n$ by summing $\binom{|X_i|}{2}$
  against $\sum_i |X_i| = 2^n - 1$ and using exact $q$-binomial pair counting.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_12896

open Set Function Submodule Matroid

/-! ### 1. Minimum Uncolorable Flat Rank `d` -/

section MinUncolorableRank

/-- Elementary exponential growth bound `b * (b + 2) < 2 ^ (b + 2) - 1` for every `b : ℕ`. -/
private lemma mul_lt_two_pow_sub_one_add_two (b : ℕ) :
    b * (b + 2) < 2 ^ (b + 2) - 1 := by
  induction b with
  | zero => decide
  | succ b ih =>
    have hpow : 2 * b + 4 ≤ 2 ^ (b + 2) := by
      clear ih
      induction b with
      | zero => decide
      | succ b ihb =>
        rw [Nat.add_right_comm b 1 2, pow_succ']
        omega
    have hstep : (b + 1) * (b + 1 + 2) = b * (b + 2) + (2 * b + 3) := by ring
    rw [hstep, Nat.add_right_comm b 1 2, pow_succ']
    omega

/-- Existence of a positive integer `d ≥ 1` such that `b * d < 2 ^ d - 1`. -/
theorem exists_pos_mul_lt_two_pow_sub_one (b : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ b * d < 2 ^ d - 1 :=
  ⟨b + 2, by omega, mul_lt_two_pow_sub_one_add_two b⟩

/-- The minimum positive integer `d ≥ 1` such that `(2 ^ d - 1) / d > b` (equivalently
`b * d < 2 ^ d - 1`), as specified in Theorem 3. -/
noncomputable def minUncolorableRank (b : ℕ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ b * d < 2 ^ d - 1}

/-- Unfolded definition of `minUncolorableRank`. -/
theorem minUncolorableRank_def (b : ℕ) :
    minUncolorableRank b = sInf {d : ℕ | 1 ≤ d ∧ b * d < 2 ^ d - 1} := by rfl

/-- `minUncolorableRank b` is a positive integer (`1 ≤ minUncolorableRank b`). -/
theorem minUncolorableRank_pos (b : ℕ) : 1 ≤ minUncolorableRank b :=
  (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ b * d < 2 ^ d - 1})
    (exists_pos_mul_lt_two_pow_sub_one b)).1

/-- Natural-number specification of `minUncolorableRank b`:
`b * minUncolorableRank b < 2 ^ (minUncolorableRank b) - 1`. -/
theorem minUncolorableRank_spec (b : ℕ) :
    b * minUncolorableRank b < 2 ^ minUncolorableRank b - 1 :=
  (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ b * d < 2 ^ d - 1})
    (exists_pos_mul_lt_two_pow_sub_one b)).2

/-- Minimality of `minUncolorableRank b` in `ℕ`: for any `m ≥ 1` with `b * m < 2 ^ m - 1`,
`minUncolorableRank b ≤ m`. -/
theorem minUncolorableRank_min {b m : ℕ} (hm : 1 ≤ m) (h : b * m < 2 ^ m - 1) :
    minUncolorableRank b ≤ m :=
  Nat.sInf_le ⟨hm, h⟩

/-- For any positive `m ≥ 1`, `(b : ℝ) < ((2 : ℝ) ^ m - 1) / m` holds if and only if
`b * m < 2 ^ m - 1`. -/
theorem lt_two_pow_sub_one_div_iff {b m : ℕ} (hm : 1 ≤ m) :
    (b : ℝ) < ((2 : ℝ) ^ m - 1) / (m : ℝ) ↔ b * m < 2 ^ m - 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [lt_div_iff₀ hmR, ← Nat.cast_mul, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_one,
    ← Nat.cast_sub hpow, Nat.cast_lt]

/-- Real-valued specification of `minUncolorableRank b`:
`((2 : ℝ) ^ d - 1) / d > b` for `d = minUncolorableRank b`. -/
theorem minUncolorableRank_spec_real (b : ℕ) :
    (b : ℝ) < ((2 : ℝ) ^ minUncolorableRank b - 1) / (minUncolorableRank b : ℝ) :=
  (lt_two_pow_sub_one_div_iff (minUncolorableRank_pos b)).mpr (minUncolorableRank_spec b)

/-- Real-valued minimality of `minUncolorableRank b`: for any `m ≥ 1` satisfying
`(2 ^ m - 1) / m > b`, `minUncolorableRank b ≤ m`. -/
theorem minUncolorableRank_min_real {b m : ℕ} (hm : 1 ≤ m)
    (h : (b : ℝ) < ((2 : ℝ) ^ m - 1) / (m : ℝ)) :
    minUncolorableRank b ≤ m :=
  minUncolorableRank_min hm ((lt_two_pow_sub_one_div_iff hm).mp h)

/-- Whenever `1 ≤ b`, `minUncolorableRank b ≥ 2`. -/
theorem two_le_minUncolorableRank_of_pos {b : ℕ} (hb : 1 ≤ b) :
    2 ≤ minUncolorableRank b := by
  have hpos := minUncolorableRank_pos b
  have hspec := minUncolorableRank_spec b
  by_contra hlt
  have hd1 : minUncolorableRank b = 1 := by omega
  rw [hd1] at hspec
  omega

/-- Concrete evaluation: for `b = 1`, the minimum integer `d ≥ 1` with `(2 ^ d - 1) / d > 1` is
`d = 2`. -/
@[simp]
theorem minUncolorableRank_one : minUncolorableRank 1 = 2 := by
  apply le_antisymm
  · exact minUncolorableRank_min (by decide) (by decide)
  · exact two_le_minUncolorableRank_of_pos le_rfl

/-- Concrete evaluation: for `b = 2`, the minimum integer `d ≥ 1` with `(2 ^ d - 1) / d > 2` is
`d = 3`. -/
@[simp]
theorem minUncolorableRank_two : minUncolorableRank 2 = 3 := by
  apply le_antisymm
  · exact minUncolorableRank_min (by decide) (by decide)
  · have h2 := two_le_minUncolorableRank_of_pos (by decide : 1 ≤ 2)
    have hspec := minUncolorableRank_spec 2
    by_contra hlt
    have hd2 : minUncolorableRank 2 = 2 := by omega
    rw [hd2] at hspec
    omega

/-- First step of the proof of Theorem 3 (line 280): when `b * d < 2 ^ d - 1` (i.e.
`(2 ^ d - 1) / d > b`), no rank-`d` flat `F` of `binaryMatroid n` is `b`-colorable. -/
theorem not_isColorable_flat_of_gt {n d b : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hd : (binaryMatroid n).rk F = d)
    (hgt : b * d < 2 ^ d - 1) :
    ¬ IsColorable (binaryMatroid n) F b := by
  rw [isColorable_flat_iff hF hd]
  omega

/-- In particular, no flat of rank `d = minUncolorableRank b` in `binaryMatroid n` is
`b`-colorable. -/
theorem not_isColorable_flat_minUncolorableRank {n b : ℕ} {F : Set (Fin n → ZMod 2)}
    (hF : (binaryMatroid n).IsFlat F) (hd : (binaryMatroid n).rk F = minUncolorableRank b) :
    ¬ IsColorable (binaryMatroid n) F b :=
  not_isColorable_flat_of_gt hF hd (minUncolorableRank_spec b)

end MinUncolorableRank

/-! ### 2. Flat Covering, Partition Length Bounds, Erratum 2, and Pair Extensions -/

section FlatCovering

/-- As defined in the proof of Theorem 3 (lines 285–286), a flat `F` is covered by part `X i` of a
partition `X : Fin ℓ → Set α` if at least two distinct elements of `F` belong to `X i`. -/
def FlatCoveredBy {α : Type*} {ℓ : ℕ} (X : Fin ℓ → Set α) (F : Set α) (i : Fin ℓ) : Prop :=
  ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y

/-- Unfolded definition of `FlatCoveredBy`. -/
theorem flatCoveredBy_def {α : Type*} {ℓ : ℕ} (X : Fin ℓ → Set α) (F : Set α) (i : Fin ℓ) :
    FlatCoveredBy X F i ↔ ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y := by rfl

/-- Second step of the proof of Theorem 3 (lines 281–286): in any `(b, c)`-decomposition
`X : Fin ℓ → Set (Fin n → ZMod 2)` of `binaryMatroid n`, if a flat `F` is not `b`-colorable, then
`F` is covered by at least one part `X i`. -/
theorem exists_part_flatCoveredBy {n k b ℓ : ℕ} {c : ℝ} {X : Fin ℓ → Set (Fin n → ZMod 2)}
    {F : Set (Fin n → ZMod 2)} (hX : IsBCDecomposition (binaryMatroid n) k b c X)
    (hF : (binaryMatroid n).IsFlat F) (hnot : ¬ IsColorable (binaryMatroid n) F b) :
    ∃ i : Fin ℓ, FlatCoveredBy X F i := by
  by_contra! hcov
  apply hnot
  refine ((isBCDecomposition_def (binaryMatroid n) k b c X).mp hX).2.2 F hF.subset_ground
    fun i ↦ ?_
  rw [ncard_le_one_iff (toFinite (F ∩ X i))]
  intro x y hx hy
  by_contra hxy
  exact hcov i ⟨x, hx, y, hy, hxy⟩

/-- General partition-length bound for full-transversal `(b, c)`-decompositions: if
`X : Fin ℓ → Set α` is a full-transversal `(b, c)`-decomposition of a finite matroid `M`, then
`ℓ ≤ b * M.rank` (since every full transversal has cardinality `ℓ` and is `b`-colorable). -/
theorem length_le_mul_rank_of_isBCDecompositionFull {α : Type*} {M : Matroid α} [M.Finite]
    {k b ℓ : ℕ} {c : ℝ} {X : Fin ℓ → Set α}
    (hX : IsBCDecompositionFull M k b c X) :
    ℓ ≤ b * M.rank := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · exact Nat.zero_le _
  · rcases (isBCDecompositionFull_def M k b c X).mp hX with ⟨hpart, -, hfull⟩
    rcases (isNonemptyGroundPartition_def M.E X).mp hpart with ⟨hgp, hne⟩
    have hgp' := (isGroundPartition_def M.E X).mp hgp
    let v : Fin ℓ → α := fun i ↦ (hne i).some
    have hv_mem : ∀ i, v i ∈ X i := fun i ↦ (hne i).some_mem
    have hv_inj : Injective v := by
      intro i j hij
      by_contra hne_ij
      exact (hgp'.1 hne_ij).le_bot ⟨hv_mem i, hij ▸ hv_mem j⟩
    have hcol : IsColorable M (range v) b := hfull v hv_mem
    have hcard_range : (range v).ncard = ℓ := by
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hv_inj, Nat.card_fin]
    simpa [hcard_range] using hcol.ncard_le_mul_rank

/-- For `b = 1` (partition reductions), every full-transversal `(1, c)`-decomposition `X` of a
finite matroid `M` satisfies `ℓ ≤ M.rank`. -/
theorem length_le_rank_of_isBCDecompositionFull_one {α : Type*} {M : Matroid α} [M.Finite]
    {k ℓ : ℕ} {c : ℝ} {X : Fin ℓ → Set α}
    (hX : IsBCDecompositionFull M k 1 c X) :
    ℓ ≤ M.rank := by
  simpa using length_le_mul_rank_of_isBCDecompositionFull hX

/-- Concrete singleton partition of `binaryGround 2` into `3` parts, witnessing a `(2, 1)`-
decomposition of `binaryMatroid 2` (`rank = 2`, `chromaticNumber = 2`) with `ℓ = 3 > 2`. -/
private def twoDimSingletonPart : Fin 3 → Set (Fin 2 → ZMod 2)
  | 0 => {![1, 0]}
  | 1 => {![0, 1]}
  | 2 => {![1, 1]}

/-- **Erratum 2 Disproof (`ArXiVmain.tex:297`)**: the proof of Theorem 3 asserts that the number of
parts `ℓ` of any `(b, c)`-decomposition of `binaryMatroid n` satisfies
`ℓ ≤ n = (binaryMatroid n).rank`. For `b = 2`, `c = 1`, and `n = 2` (`rank = 2`, coloring number
`k = 2`), the singleton partition `twoDimSingletonPart` has `ℓ = 3 > 2` parts and satisfies all
axioms of `IsBCDecompositionFull` (while `(binaryMatroid 2).IsBinary` and
`(binaryMatroid 2).Colorable k` also hold). -/
theorem exists_isBCDecompositionFull_length_gt_rank :
    ∃ (n ℓ b : ℕ) (c : ℝ) (X : Fin ℓ → Set (Fin n → ZMod 2)),
      (binaryMatroid n).IsBinary ∧
      (binaryMatroid n).Colorable (binaryMatroid n).chromaticNumber.toNat ∧
      1 ≤ b ∧ (1 : ℝ) ≤ c ∧
      IsBCDecompositionFull (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c X ∧
      (binaryMatroid n).rank < ℓ := by
  refine ⟨2, 3, 2, 1, twoDimSingletonPart, binaryMatroid_isBinary 2,
    colorable_chromaticNumber_toNat (binaryMatroid 2), by decide, le_rfl, ?_,
    by rw [binaryMatroid_rank]; decide⟩
  have hchr : (binaryMatroid 2).chromaticNumber.toNat = 2 := by
    rw [chromaticNumber_toNat_binaryMatroid_eq_ceil (by decide)]
    norm_num
  have hu₀ : (![1, 0] : Fin 2 → ZMod 2) ∈ binaryGround 2 :=
    mem_binaryGround_iff.mpr (by decide)
  have hu₁ : (![0, 1] : Fin 2 → ZMod 2) ∈ binaryGround 2 :=
    mem_binaryGround_iff.mpr (by decide)
  have hu₂ : (![1, 1] : Fin 2 → ZMod 2) ∈ binaryGround 2 :=
    mem_binaryGround_iff.mpr (by decide)
  have hne01 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
  have hne02 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hne12 : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  rw [isBCDecompositionFull_def, isNonemptyGroundPartition_def, isGroundPartition_def]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun i ↦ ?_, fun v hv ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · dsimp [Function.onFun, twoDimSingletonPart]
      exact disjoint_singleton.mpr hne01
    · dsimp [Function.onFun, twoDimSingletonPart]
      exact disjoint_singleton.mpr hne02
    · dsimp [Function.onFun, twoDimSingletonPart]
      exact disjoint_singleton.mpr hne01.symm
    · exact (hij rfl).elim
    · dsimp [Function.onFun, twoDimSingletonPart]
      exact disjoint_singleton.mpr hne12
    · dsimp [Function.onFun, twoDimSingletonPart]
      exact disjoint_singleton.mpr hne02.symm
    · dsimp [Function.onFun, twoDimSingletonPart]
      exact disjoint_singleton.mpr hne12.symm
    · exact (hij rfl).elim
  · ext w
    simp only [mem_iUnion, binaryMatroid_ground, mem_binaryGround_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        simp only [twoDimSingletonPart, mem_singleton_iff] at hi <;> subst hi <;> decide
    · intro hw
      have hcases : w = ![1, 0] ∨ w = ![0, 1] ∨ w = ![1, 1] := by
        have hw_eq : ∀ a b : ZMod 2, w 0 = a → w 1 = b → w = ![a, b] := fun a b ha hb ↦
          funext fun k ↦ by fin_cases k <;> simp [ha, hb]
        obtain ⟨a, ha⟩ : ∃ a : ZMod 2, w 0 = a := ⟨w 0, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b : ZMod 2, w 1 = b := ⟨w 1, rfl⟩
        fin_cases a <;> fin_cases b
        · exact (hw ((hw_eq 0 0 ha hb).trans (by decide))).elim
        · exact Or.inr (Or.inl (hw_eq 0 1 ha hb))
        · exact Or.inl (hw_eq 1 0 ha hb)
        · exact Or.inr (Or.inr (hw_eq 1 1 ha hb))
      rcases hcases with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  · intro i
    fin_cases i <;> exact ⟨_, rfl⟩
  · have hnc : (twoDimSingletonPart i).ncard = 1 := by
      fin_cases i <;> exact ncard_singleton _
    rw [hnc, hchr]
    norm_num
  · have hv0 : v 0 = ![1, 0] := by simpa [twoDimSingletonPart] using hv 0
    have hv1 : v 1 = ![0, 1] := by simpa [twoDimSingletonPart] using hv 1
    have hv2 : v 2 = ![1, 1] := by simpa [twoDimSingletonPart] using hv 2
    let C : Fin 2 → Set (Fin 2 → ZMod 2) := fun t ↦ match t with
      | 0 => {v 0, v 1}
      | 1 => {v 2}
    rw [isColorable_def]
    refine ⟨C, fun t ↦ ?_, fun s t hst ↦ ?_, ?_⟩
    · fin_cases t
      · dsimp [C]
        rw [hv0, hv1]
        exact (binaryMatroid 2).pair_indep (by simp [hu₀]) (by simp [hu₁])
      · dsimp [C]
        rw [hv2]
        exact ((binaryMatroid 2).isNonloop_of_loopless (by simp [hu₂])).indep
    · fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · dsimp [Function.onFun, C]
        rw [hv0, hv1, hv2, disjoint_left]
        rintro x (rfl | rfl) (hx : _ = _)
        · exact hne02 hx
        · exact hne12 hx
      · dsimp [Function.onFun, C]
        rw [hv0, hv1, hv2, disjoint_right]
        rintro x (rfl | rfl) (hx : _ = _)
        · exact hne02 hx
        · exact hne12 hx
      · exact (hst rfl).elim
    · ext x
      simp only [mem_iUnion, mem_range]
      constructor
      · rintro ⟨t, hxt⟩
        dsimp [C] at hxt
        fin_cases t
        · rcases hxt with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rw [mem_singleton_iff] at hxt
          exact ⟨2, hxt.symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, by dsimp [C]; exact Or.inl rfl⟩
        · exact ⟨0, by dsimp [C]; exact Or.inr rfl⟩
        · exact ⟨1, by dsimp [C]; rfl⟩

/-- For any two elements `x, y ∈ (binaryMatroid n).E`, `{x, y}` is an independent set in
`binaryMatroid n`. -/
theorem indep_pair {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ (binaryMatroid n).E) (hy : y ∈ (binaryMatroid n).E) :
    (binaryMatroid n).Indep {x, y} :=
  pair_indep hx hy

/-- Every rank-`d` flat `F` of `binaryMatroid n` containing two distinct elements `x ≠ y` is
generated as `(binaryMatroid n).closure ({x, y} ∪ A)` for some subset `A ⊆ (binaryMatroid n).E` of
cardinality `d - 2`. -/
theorem exists_card_sub_two_closure_eq_of_mem_rankDFlats {n d : ℕ}
    {F : Set (Fin n → ZMod 2)} {x y : Fin n → ZMod 2}
    (hF : F ∈ rankDFlats n d) (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) :
    ∃ A : Finset (Fin n → ZMod 2),
      (A : Set (Fin n → ZMod 2)) ⊆ (binaryMatroid n).E ∧
      A.card = d - 2 ∧
      (binaryMatroid n).closure ({x, y} ∪ (A : Set (Fin n → ZMod 2))) = F := by
  classical
  rcases (mem_rankDFlats_iff.mp hF) with ⟨hFflat, hFrk⟩
  have hxE : x ∈ (binaryMatroid n).E := hFflat.subset_ground hx
  have hyE : y ∈ (binaryMatroid n).E := hFflat.subset_ground hy
  have hind : (binaryMatroid n).Indep {x, y} := indep_pair hxE hyE
  have hsub : {x, y} ⊆ F := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨B, hBF, hsubB⟩ := hind.subset_isBasis_of_subset hsub hFflat.subset_ground
  let A : Finset (Fin n → ZMod 2) := (B \ {x, y}).toFinset
  have hB_eq : {x, y} ∪ (A : Set (Fin n → ZMod 2)) = B := by
    rw [coe_toFinset, union_sdiff_cancel hsubB]
  have hB_card : B.ncard = d := by rw [← hBF.rk_eq_ncard, hFrk]
  have hxy_card : ({x, y} : Set (Fin n → ZMod 2)).ncard = 2 := ncard_pair hxy
  have hA_card : A.card = d - 2 := by
    rw [← ncard_eq_toFinset_card' (B \ {x, y}), ncard_sdiff hsubB, hB_card, hxy_card]
  refine ⟨A, ?_, hA_card, ?_⟩
  · rw [coe_toFinset]
    exact sdiff_subset.trans hBF.indep.subset_ground
  · rw [hB_eq, hBF.closure_eq_closure, hFflat.closure]

/-- Third step of the proof of Theorem 3 (lines 291–292): for any two distinct elements
`x, y ∈ (binaryMatroid n).E`, the number of rank-`d` flats of `binaryMatroid n` containing both
`x` and `y` is at most `(2 ^ n - 1).choose (d - 2)` (and hence at most
`(2 ^ n).choose (d - 2)`). -/
theorem ncard_rankDFlats_containing_pair_le_choose {n d : ℕ} {x y : Fin n → ZMod 2}
    (hxy : x ≠ y) :
    {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F}.ncard ≤ (2 ^ n).choose (d - 2) := by
  classical
  let Efin : Finset (Fin n → ZMod 2) := (binaryMatroid n).E.toFinset
  let P : Finset (Finset (Fin n → ZMod 2)) := Efin.powersetCard (d - 2)
  let φ : Finset (Fin n → ZMod 2) → Set (Fin n → ZMod 2) :=
    fun A ↦ (binaryMatroid n).closure ({x, y} ∪ (A : Set (Fin n → ZMod 2)))
  have hsub : {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F} ⊆ φ '' (P : Set (Finset (Fin n → ZMod 2))) := by
    rintro F ⟨hFd, hxF, hyF⟩
    obtain ⟨A, hAE, hAcard, hcl⟩ :=
      exists_card_sub_two_closure_eq_of_mem_rankDFlats hFd hxF hyF hxy
    refine ⟨A, ?_, hcl⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun z hz ↦ ?_, hAcard⟩
    rw [mem_toFinset]
    exact hAE hz
  have hEcard : Efin.card = 2 ^ n - 1 := by
    have h1 : (binaryMatroid n).E.ncard = Efin.card :=
      ncard_eq_toFinset_card' (binaryMatroid n).E
    rw [← h1, binaryMatroid_ground_ncard]
  have h1 : {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F}.ncard ≤
      (φ '' (P : Set (Finset (Fin n → ZMod 2)))).ncard :=
    ncard_le_ncard hsub
  have h2 : (φ '' (P : Set (Finset (Fin n → ZMod 2)))).ncard ≤
      (P : Set (Finset (Fin n → ZMod 2))).ncard :=
    ncard_image_le
  have h3 : (P : Set (Finset (Fin n → ZMod 2))).ncard = (2 ^ n - 1).choose (d - 2) := by
    simp [P, hEcard]
  have h4 : (2 ^ n - 1).choose (d - 2) ≤ (2 ^ n).choose (d - 2) :=
    Nat.choose_le_choose (d - 2) (Nat.sub_le (2 ^ n) 1)
  omega

/-- Elementary binomial upper bound `m.choose r ≤ m ^ r` used in the proof of Theorem 3
(lines 298–299). -/
theorem choose_le_pow (m r : ℕ) : m.choose r ≤ m ^ r := by
  induction m generalizing r with
  | zero =>
    cases r <;> simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      calc (m + 1).choose (r + 1)
          = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ m r
        _ ≤ m ^ r + m ^ (r + 1) := add_le_add (ih r) (ih (r + 1))
        _ = m ^ r * (m + 1) := by rw [pow_succ]; ring
        _ ≤ (m + 1) ^ r * (m + 1) :=
            Nat.mul_le_mul_right (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) r)
        _ = (m + 1) ^ (r + 1) := (pow_succ (m + 1) r).symm

/-- Each pair of distinct elements `x, y ∈ (binaryMatroid n).E` is contained in at most
`(2 ^ n) ^ (d - 2)` rank-`d` flats of `binaryMatroid n`. -/
theorem ncard_rankDFlats_containing_pair_le_pow {n d : ℕ} {x y : Fin n → ZMod 2}
    (hxy : x ≠ y) :
    {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F}.ncard ≤ (2 ^ n) ^ (d - 2) :=
  (ncard_rankDFlats_containing_pair_le_choose hxy).trans (choose_le_pow (2 ^ n) (d - 2))

/-- Subadditivity of `Set.ncard` over a `Finset`-indexed union. -/
private lemma ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (t : ι → Set α) :
    (⋃ i ∈ (s : Set ι), t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, biUnion_insert, Finset.sum_insert ha]
    exact (ncard_union_le (t a) _).trans (Nat.add_le_add_left ih _)

/-- Additive `Set.ncard` identity across a finite pairwise-disjoint family `X : Fin ℓ → Set α`. -/
private lemma sum_ncard_eq_ncard_iUnion {α : Type*} {ℓ : ℕ} {X : Fin ℓ → Set α}
    (hfin : ∀ i, (X i).Finite) (hdisj : Pairwise (Disjoint on X)) :
    (∑ i : Fin ℓ, (X i).ncard) = (⋃ i, X i).ncard := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hiUnion : (⋃ i : Fin (ℓ + 1), X i) = X 0 ∪ ⋃ i : Fin ℓ, X i.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    have hdisj₀ : Disjoint (X 0) (⋃ i : Fin ℓ, X i.succ) :=
      disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm
    rw [Fin.sum_univ_succ, hiUnion,
      ncard_union_eq hdisj₀ (hfin 0) (finite_iUnion fun i ↦ hfin i.succ),
      ih (fun i ↦ hfin i.succ) (fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij))]

/-- For any set `S : Set (Fin n → ZMod 2)` and `d : ℕ`, the number of rank-`d` flats of
`binaryMatroid n` having at least two distinct elements in `S` is at most
`S.ncard.choose 2 * (2 ^ n) ^ (d - 2)`. -/
theorem ncard_rankDFlats_coveredBy_set_le {n d : ℕ} (S : Set (Fin n → ZMod 2)) :
    {F ∈ rankDFlats n d | ∃ x ∈ F ∩ S, ∃ y ∈ F ∩ S, x ≠ y}.ncard ≤
      S.ncard.choose 2 * (2 ^ n) ^ (d - 2) := by
  classical
  let Sfin : Finset (Fin n → ZMod 2) := S.toFinset
  let pairs : Finset (Finset (Fin n → ZMod 2)) := Sfin.powersetCard 2
  let coveredByPair : Finset (Fin n → ZMod 2) → Set (Set (Fin n → ZMod 2)) :=
    fun P ↦ {F ∈ rankDFlats n d | (P : Set (Fin n → ZMod 2)) ⊆ F}
  have hsub :
      {F ∈ rankDFlats n d | ∃ x ∈ F ∩ S, ∃ y ∈ F ∩ S, x ≠ y} ⊆
        ⋃ P ∈ (pairs : Set (Finset (Fin n → ZMod 2))), coveredByPair P := by
    rintro F ⟨hFd, x, ⟨hxF, hxS⟩, y, ⟨hyF, hyS⟩, hxy⟩
    rw [mem_iUnion₂]
    refine ⟨{x, y}, ?_, hFd, by simpa using insert_subset hxF (singleton_subset_iff.mpr hyF)⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
    rw [mem_toFinset]
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact hxS
    · exact (Finset.mem_singleton.mp hzy) ▸ hyS
  have hterm : ∀ P ∈ pairs, (coveredByPair P).ncard ≤ (2 ^ n) ^ (d - 2) := by
    intro P hP
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hP
    rcases hP.2 with ⟨x, y, hxy, rfl⟩
    have hEq : coveredByPair {x, y} = {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F} := by
      ext F
      simp [coveredByPair, insert_subset_iff]
    rw [hEq]
    exact ncard_rankDFlats_containing_pair_le_pow hxy
  have hScard : pairs.card = S.ncard.choose 2 := by
    rw [Finset.card_powersetCard, ncard_eq_toFinset_card' S]
  calc {F ∈ rankDFlats n d | ∃ x ∈ F ∩ S, ∃ y ∈ F ∩ S, x ≠ y}.ncard
      ≤ (⋃ P ∈ (pairs : Set (Finset (Fin n → ZMod 2))), coveredByPair P).ncard :=
        ncard_le_ncard hsub (pairs.finite_toSet.biUnion fun _ _ ↦ toFinite _)
    _ ≤ ∑ P ∈ pairs, (coveredByPair P).ncard :=
        ncard_biUnion_finset_le pairs coveredByPair
    _ ≤ ∑ _P ∈ pairs, (2 ^ n) ^ (d - 2) := Finset.sum_le_sum hterm
    _ = S.ncard.choose 2 * (2 ^ n) ^ (d - 2) := by
        rw [Finset.sum_const, smul_eq_mul, hScard]

/-- Exact `qBinom` upper bound on the number of rank-`d` flats covered by a subset `S` (`2 ≤ d`):
at most `S.ncard.choose 2 * qBinom 2 (n - 2) (d - 2)`. -/
theorem ncard_rankDFlats_coveredBy_set_le_qBinom {n d : ℕ} (S : Set (Fin n → ZMod 2))
    (hd2 : 2 ≤ d) :
    {F ∈ rankDFlats n d | ∃ x ∈ F ∩ S, ∃ y ∈ F ∩ S, x ≠ y}.ncard ≤
      S.ncard.choose 2 * qBinom 2 (n - 2) (d - 2) := by
  classical
  let Sfin : Finset (Fin n → ZMod 2) := S.toFinset
  let pairs : Finset (Finset (Fin n → ZMod 2)) := Sfin.powersetCard 2
  let coveredByPair : Finset (Fin n → ZMod 2) → Set (Set (Fin n → ZMod 2)) :=
    fun P ↦ {F ∈ rankDFlats n d | (P : Set (Fin n → ZMod 2)) ⊆ F}
  have hsub :
      {F ∈ rankDFlats n d | ∃ x ∈ F ∩ S, ∃ y ∈ F ∩ S, x ≠ y} ⊆
        ⋃ P ∈ (pairs : Set (Finset (Fin n → ZMod 2))), coveredByPair P := by
    rintro F ⟨hFd, x, ⟨hxF, hxS⟩, y, ⟨hyF, hyS⟩, hxy⟩
    rw [mem_iUnion₂]
    refine ⟨{x, y}, ?_, hFd, by simpa using insert_subset hxF (singleton_subset_iff.mpr hyF)⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
    rw [mem_toFinset]
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact hxS
    · exact (Finset.mem_singleton.mp hzy) ▸ hyS
  have hterm : ∀ P ∈ pairs, (coveredByPair P).ncard ≤ qBinom 2 (n - 2) (d - 2) := by
    intro P hP
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hP
    rcases hP.2 with ⟨x, y, hxy, rfl⟩
    have hEq : coveredByPair {x, y} = {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F} := by
      ext F
      simp [coveredByPair, insert_subset_iff]
    rw [hEq]
    by_cases hxE : x ∈ (binaryMatroid n).E
    · by_cases hyE : y ∈ (binaryMatroid n).E
      · exact (ncard_rankDFlats_containing_pair_eq_qBinom hxE hyE hxy hd2).le
      · have hempty : {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F} = ∅ := by
          ext F
          simp only [mem_sep_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hFd, -, hyF⟩
          exact hyE ((mem_rankDFlats_iff.mp hFd).1.subset_ground hyF)
        rw [hempty, ncard_empty]
        exact Nat.zero_le _
    · have hempty : {F ∈ rankDFlats n d | x ∈ F ∧ y ∈ F} = ∅ := by
        ext F
        simp only [mem_sep_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hFd, hxF, -⟩
        exact hxE ((mem_rankDFlats_iff.mp hFd).1.subset_ground hxF)
      rw [hempty, ncard_empty]
      exact Nat.zero_le _
  have hScard : pairs.card = S.ncard.choose 2 := by
    rw [Finset.card_powersetCard, ncard_eq_toFinset_card' S]
  calc {F ∈ rankDFlats n d | ∃ x ∈ F ∩ S, ∃ y ∈ F ∩ S, x ≠ y}.ncard
      ≤ (⋃ P ∈ (pairs : Set (Finset (Fin n → ZMod 2))), coveredByPair P).ncard :=
        ncard_le_ncard hsub (pairs.finite_toSet.biUnion fun _ _ ↦ toFinite _)
    _ ≤ ∑ P ∈ pairs, (coveredByPair P).ncard :=
        ncard_biUnion_finset_le pairs coveredByPair
    _ ≤ ∑ _P ∈ pairs, qBinom 2 (n - 2) (d - 2) := Finset.sum_le_sum hterm
    _ = S.ncard.choose 2 * qBinom 2 (n - 2) (d - 2) := by
        rw [Finset.sum_const, smul_eq_mul, hScard]

/-- Real-valued sum of `((X i).ncard).choose 2` over any ground partition `X : Fin ℓ → Set α`
of a finite set `S` with `((X i).ncard : ℝ) ≤ m`: bounded by `m * (S.ncard : ℝ) / 2`. -/
theorem sum_choose_two_le_mul_ncard_real {α : Type*} {S : Set α} (hS : S.Finite) {ℓ : ℕ}
    {m : ℝ} {X : Fin ℓ → Set α} (hpart : IsGroundPartition S X)
    (hcard : ∀ i, ((X i).ncard : ℝ) ≤ m) :
    (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) ≤ m * (S.ncard : ℝ) / 2 := by
  have hgp := (isGroundPartition_def S X).mp hpart
  have hsum_ncard : (∑ i : Fin ℓ, (X i).ncard) = S.ncard := by
    rw [sum_ncard_eq_ncard_iUnion (fun i ↦ hS.subset (hpart.subset i)) hgp.1, hgp.2]
  have hterm : ∀ i : Fin ℓ, (2 : ℝ) * (((X i).ncard.choose 2 : ℕ) : ℝ) ≤ m * ((X i).ncard : ℝ) := by
    intro i
    have hnat : 2 * (X i).ncard.choose 2 ≤ (X i).ncard * (X i).ncard := by
      rw [Nat.choose_two_right]
      calc 2 * ((X i).ncard * ((X i).ncard - 1) / 2)
          ≤ (X i).ncard * ((X i).ncard - 1) := Nat.mul_div_le _ 2
        _ ≤ (X i).ncard * (X i).ncard := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have hreal : (2 : ℝ) * (((X i).ncard.choose 2 : ℕ) : ℝ) ≤
        ((X i).ncard : ℝ) * ((X i).ncard : ℝ) := by
      exact_mod_cast hnat
    exact hreal.trans (mul_le_mul_of_nonneg_right (hcard i) (Nat.cast_nonneg _))
  have hsum2 : (2 : ℝ) * (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) ≤ m * (S.ncard : ℝ) := by
    calc (2 : ℝ) * (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ))
        = ∑ i : Fin ℓ, (2 : ℝ) * (((X i).ncard.choose 2 : ℕ) : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin ℓ, m * ((X i).ncard : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = m * (∑ i : Fin ℓ, ((X i).ncard : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = m * (S.ncard : ℝ) := by
          congr 1
          exact_mod_cast hsum_ncard
  linarith

/-- Fourth step of the proof of Theorem 3 (lines 295–301, valid without `ℓ ≤ n` for `c ≥ 1 / 2`):
if `X` is a `(b, c)`-decomposition of `binaryMatroid n` (with coloring number
`k = (binaryMatroid n).chromaticNumber.toNat`) where `(1 / 2 : ℝ) ≤ c`, `2 ≤ d`, and
`b * d < 2 ^ d - 1`, then `((rankDFlats n d).ncard : ℝ) * n ≤ 4 * c ^ 2 * 2 ^ (n * d)`. -/
theorem ncard_rankDFlats_mul_le {n b ℓ d : ℕ} {c : ℝ} {X : Fin ℓ → Set (Fin n → ZMod 2)}
    (hX : IsBCDecomposition (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c X)
    (hc : (1 / 2 : ℝ) ≤ c) (hd2 : 2 ≤ d) (hgt : b * d < 2 ^ d - 1) :
    ((rankDFlats n d).ncard : ℝ) * (n : ℝ) ≤ 4 * c ^ 2 * (2 : ℝ) ^ (n * d) := by
  set k := (binaryMatroid n).chromaticNumber.toNat
  have hXd := (isBCDecomposition_def (binaryMatroid n) k b c X).mp hX
  have hsub :
      rankDFlats n d ⊆
        ⋃ i ∈ ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)),
          {F ∈ rankDFlats n d | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y} := by
    intro F hFd
    have hFmem := mem_rankDFlats_iff.mp hFd
    obtain ⟨i, hi⟩ := exists_part_flatCoveredBy hX hFmem.1
      (not_isColorable_flat_of_gt hFmem.1 hFmem.2 hgt)
    rw [mem_iUnion₂]
    exact ⟨i, Finset.mem_univ i, hFd, hi⟩
  have hcov_nat :
      (rankDFlats n d).ncard ≤
        (∑ i : Fin ℓ, (X i).ncard.choose 2) * (2 ^ n) ^ (d - 2) := by
    calc (rankDFlats n d).ncard
        ≤ (⋃ i ∈ ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)),
            {F ∈ rankDFlats n d | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y}).ncard :=
          ncard_le_ncard hsub (Finset.univ.finite_toSet.biUnion fun _ _ ↦ toFinite _)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin ℓ)),
            {F ∈ rankDFlats n d | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y}.ncard :=
          ncard_biUnion_finset_le Finset.univ _
      _ ≤ ∑ i : Fin ℓ, (X i).ncard.choose 2 * (2 ^ n) ^ (d - 2) :=
          Finset.sum_le_sum fun i _ ↦ ncard_rankDFlats_coveredBy_set_le (X i)
      _ = (∑ i : Fin ℓ, (X i).ncard.choose 2) * (2 ^ n) ^ (d - 2) :=
          (Finset.sum_mul Finset.univ _ _).symm
  have hsum_pairs_base :
      (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) ≤
        (c * (k : ℝ)) * (((binaryMatroid n).E.ncard : ℕ) : ℝ) / 2 :=
    sum_choose_two_le_mul_ncard_real (toFinite _) hXd.1 hXd.2.1
  have hc_nonneg : 0 ≤ c := by linarith
  have hkn_lower : (((binaryMatroid n).E.ncard : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
    rw [binaryMatroid_ground_ncard]
    exact_mod_cast two_pow_sub_one_le_chromaticNumber_toNat_binaryMatroid_mul n
  have hcc : c / 2 ≤ c ^ 2 := by
    nlinarith
  have hsum_pairs :
      (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (c * (k : ℝ)) ^ 2 := by
    calc (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ))
        ≤ (c * (k : ℝ)) * (((binaryMatroid n).E.ncard : ℕ) : ℝ) / 2 := hsum_pairs_base
      _ ≤ (c * (k : ℝ)) * ((k : ℝ) * (n : ℝ)) / 2 := by
          gcongr
      _ = (c / 2) * ((n : ℝ) * (k : ℝ) ^ 2) := by ring
      _ ≤ c ^ 2 * ((n : ℝ) * (k : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = (n : ℝ) * (c * (k : ℝ)) ^ 2 := by ring
  have hcov_real :
      ((rankDFlats n d).ncard : ℝ) ≤
        ((n : ℝ) * (c * (k : ℝ)) ^ 2) * ((2 : ℝ) ^ n) ^ (d - 2) := by
    have hcov' :
        ((rankDFlats n d).ncard : ℝ) ≤
          (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ n) ^ (d - 2) := by
      exact_mod_cast hcov_nat
    exact hcov'.trans (mul_le_mul_of_nonneg_right hsum_pairs (by positivity))
  have hkn : (k : ℝ) * (n : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    exact_mod_cast chromaticNumber_toNat_binaryMatroid_mul_le n
  have hexp : 2 * n + n * (d - 2) = n * d := by
    rw [Nat.mul_sub_left_distrib]
    have : 2 * n ≤ n * d := Nat.mul_comm 2 n ▸ Nat.mul_le_mul_left n hd2
    omega
  calc ((rankDFlats n d).ncard : ℝ) * (n : ℝ)
      ≤ (((n : ℝ) * (c * (k : ℝ)) ^ 2) * ((2 : ℝ) ^ n) ^ (d - 2)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcov_real (Nat.cast_nonneg n)
    _ = c ^ 2 * ((k : ℝ) * (n : ℝ)) ^ 2 * (2 : ℝ) ^ (n * (d - 2)) := by
        rw [← pow_mul]
        ring
    _ ≤ c ^ 2 * (2 * (2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ (n * (d - 2)) := by
        gcongr
    _ = 4 * c ^ 2 * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n * (d - 2))) := by
        rw [mul_pow, ← pow_mul, mul_comm n 2]
        ring
    _ = 4 * c ^ 2 * (2 : ℝ) ^ (n * d) := by
        rw [← pow_add, hexp]

end FlatCovering

/-! ### 3. Theorem 3: Main Impossibility Theorem and Corollaries -/

section MainTheorem

/-- When `n ≥ 1`, `binaryMatroid n` cannot admit a `(0, c)`-decomposition. -/
theorem not_isBCDecomposable_zero {n k : ℕ} {c : ℝ} (hn : 1 ≤ n) :
    ¬ IsBCDecomposable (binaryMatroid n) k 0 c := by
  intro h
  obtain ⟨-, ℓ, X, hX⟩ := (isBCDecomposable_def (binaryMatroid n) k 0 c).mp h
  have htrans := ((isBCDecomposition_def (binaryMatroid n) k 0 c X).mp hX).2.2
  have hEne : (binaryMatroid n).E.Nonempty := by
    rw [← ncard_pos (toFinite _), binaryMatroid_ground_ncard]
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨v, hvE⟩ := hEne
  have hcol : IsColorable (binaryMatroid n) {v} 0 := by
    refine htrans {v} (singleton_subset_iff.mpr hvE) fun i ↦ ?_
    exact (ncard_le_ncard inter_subset_left (finite_singleton v)).trans_eq (ncard_singleton v)
  rw [isColorable_zero_iff] at hcol
  exact singleton_ne_empty v hcol

/-- Whenever `1 ≤ n` and `IsBCDecomposition (binaryMatroid n) k b c X`, the ground set is
nonempty and thus `0 < c`. -/
private lemma pos_of_isBCDecomposition {n k b ℓ : ℕ} {c : ℝ}
    {X : Fin ℓ → Set (Fin n → ZMod 2)} (hn : 1 ≤ n)
    (hX : IsBCDecomposition (binaryMatroid n) k b c X) :
    0 < c := by
  have hEne : (binaryMatroid n).E.Nonempty := by
    rw [← ncard_pos (toFinite _), binaryMatroid_ground_ncard]
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨v, hvE⟩ := hEne
  have hXd := (isBCDecomposition_def (binaryMatroid n) k b c X).mp hX
  have hgp := (isGroundPartition_def (binaryMatroid n).E X).mp hXd.1
  rw [← hgp.2, mem_iUnion] at hvE
  obtain ⟨i, hvi⟩ := hvE
  have hpos : (1 : ℝ) ≤ ((X i).ncard : ℝ) := by
    exact_mod_cast (ncard_pos (toFinite (X i))).mpr ⟨v, hvi⟩
  have hle : (1 : ℝ) ≤ c * (k : ℝ) := hpos.trans (hXd.2.1 i)
  by_contra hc_le
  push Not at hc_le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hck0 : c * (k : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_le hk0
  linarith

/-- Sharp linear lower bound on `c` when `2 ≤ d ≤ n` using exact `qBinom` pair counting:
if `X` is a `(b, c)`-decomposition of `binaryMatroid n` (`k = chromaticNumber.toNat`) and
`b * d < 2 ^ d - 1`, then `n ≤ 4 * c * (2 ^ d - 1) * (2 ^ (d - 1) - 1)` for all `c : ℝ`
(including `0 < c < 1`). -/
theorem le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition {n b ℓ d : ℕ} {c : ℝ}
    {X : Fin ℓ → Set (Fin n → ZMod 2)}
    (hX : IsBCDecomposition (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c X)
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hgt : b * d < 2 ^ d - 1) :
    (n : ℝ) ≤ 4 * c * ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1) := by
  set k := (binaryMatroid n).chromaticNumber.toNat
  have hn2 : 2 ≤ n := hd2.trans hdn
  have hn1 : 1 ≤ n := by omega
  have hc_pos : 0 < c := pos_of_isBCDecomposition hn1 hX
  have hXd := (isBCDecomposition_def (binaryMatroid n) k b c X).mp hX
  have hsub :
      rankDFlats n d ⊆
        ⋃ i ∈ ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)),
          {F ∈ rankDFlats n d | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y} := by
    intro F hFd
    have hFmem := mem_rankDFlats_iff.mp hFd
    obtain ⟨i, hi⟩ := exists_part_flatCoveredBy hX hFmem.1
      (not_isColorable_flat_of_gt hFmem.1 hFmem.2 hgt)
    rw [mem_iUnion₂]
    exact ⟨i, Finset.mem_univ i, hFd, hi⟩
  have hcov_nat :
      (rankDFlats n d).ncard ≤
        (∑ i : Fin ℓ, (X i).ncard.choose 2) * qBinom 2 (n - 2) (d - 2) := by
    calc (rankDFlats n d).ncard
        ≤ (⋃ i ∈ ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)),
            {F ∈ rankDFlats n d | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y}).ncard :=
          ncard_le_ncard hsub (Finset.univ.finite_toSet.biUnion fun _ _ ↦ toFinite _)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin ℓ)),
            {F ∈ rankDFlats n d | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y}.ncard :=
          ncard_biUnion_finset_le Finset.univ _
      _ ≤ ∑ i : Fin ℓ, (X i).ncard.choose 2 * qBinom 2 (n - 2) (d - 2) :=
          Finset.sum_le_sum fun i _ ↦ ncard_rankDFlats_coveredBy_set_le_qBinom (X i) hd2
      _ = (∑ i : Fin ℓ, (X i).ncard.choose 2) * qBinom 2 (n - 2) (d - 2) :=
          (Finset.sum_mul Finset.univ _ _).symm
  have hsum_pairs :
      (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) ≤
        (c * (k : ℝ)) * (((2 ^ n - 1 : ℕ) : ℝ)) / 2 := by
    have h := sum_choose_two_le_mul_ncard_real (toFinite _) hXd.1 hXd.2.1
    rwa [binaryMatroid_ground_ncard] at h
  have hq_id :
      ((qBinom 2 (n - 2) (d - 2) : ℕ) : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ)) *
          (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) =
        ((rankDFlats n d).ncard : ℝ) * (((2 ^ d - 1 : ℕ) : ℝ)) *
          (((2 ^ (d - 1) - 1 : ℕ) : ℝ)) := by
    exact_mod_cast qBinom_two_pair_mul_pow_sub_one (n := n) hd2
  have hcov_real :
      ((rankDFlats n d).ncard : ℝ) * (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) ≤
        ((c * (k : ℝ)) / 2) *
          (((rankDFlats n d).ncard : ℝ) * (((2 ^ d - 1 : ℕ) : ℝ)) *
            (((2 ^ (d - 1) - 1 : ℕ) : ℝ))) := by
    have hcov' :
        ((rankDFlats n d).ncard : ℝ) ≤
          (∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) *
            ((qBinom 2 (n - 2) (d - 2) : ℕ) : ℝ) := by
      exact_mod_cast hcov_nat
    calc ((rankDFlats n d).ncard : ℝ) * (((2 ^ (n - 1) - 1 : ℕ) : ℝ))
        ≤ ((∑ i : Fin ℓ, (((X i).ncard.choose 2 : ℕ) : ℝ)) *
            ((qBinom 2 (n - 2) (d - 2) : ℕ) : ℝ)) * (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcov' (Nat.cast_nonneg _)
      _ ≤ (((c * (k : ℝ)) * (((2 ^ n - 1 : ℕ) : ℝ)) / 2) *
            ((qBinom 2 (n - 2) (d - 2) : ℕ) : ℝ)) * (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) := by
          gcongr
      _ = ((c * (k : ℝ)) / 2) *
            (((qBinom 2 (n - 2) (d - 2) : ℕ) : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ)) *
              (((2 ^ (n - 1) - 1 : ℕ) : ℝ))) := by ring
      _ = ((c * (k : ℝ)) / 2) *
            (((rankDFlats n d).ncard : ℝ) * (((2 ^ d - 1 : ℕ) : ℝ)) *
              (((2 ^ (d - 1) - 1 : ℕ) : ℝ))) := by rw [hq_id]
  have hflats_pos : (0 : ℝ) < ((rankDFlats n d).ncard : ℝ) := by
    rw [ncard_rankDFlats_eq_qBinom]
    exact_mod_cast Nat.qBinom_pos 2 hdn
  have hcancel :
      (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) ≤
        ((c * (k : ℝ)) / 2) * (((2 ^ d - 1 : ℕ) : ℝ)) * (((2 ^ (d - 1) - 1 : ℕ) : ℝ)) := by
    have hmul :
        ((rankDFlats n d).ncard : ℝ) * (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) ≤
          ((rankDFlats n d).ncard : ℝ) *
            (((c * (k : ℝ)) / 2) * (((2 ^ d - 1 : ℕ) : ℝ)) *
              (((2 ^ (d - 1) - 1 : ℕ) : ℝ))) := by
      linarith
    exact le_of_mul_le_mul_left hmul hflats_pos
  have hpow_n_lower_nat : 2 ^ n ≤ 4 * (2 ^ (n - 1) - 1) := by
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    omega
  have hpow_n_lower : (2 : ℝ) ^ n ≤ 4 * (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hpow_n_lower_nat
  have hkn : (k : ℝ) * (n : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    exact_mod_cast chromaticNumber_toNat_binaryMatroid_mul_le n
  have hpow_d1 : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
  have hpow_d2 : (1 : ℕ) ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have hcast_d1 : (((2 ^ d - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub hpow_d1, Nat.cast_pow, Nat.cast_two, Nat.cast_one]
  have hcast_d2 : (((2 ^ (d - 1) - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (d - 1) - 1 := by
    rw [Nat.cast_sub hpow_d2, Nat.cast_pow, Nat.cast_two, Nat.cast_one]
  have hmain :
      (n : ℝ) * (2 : ℝ) ^ n ≤
        (4 * c * ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1)) * (2 : ℝ) ^ n := by
    calc (n : ℝ) * (2 : ℝ) ^ n
        ≤ (n : ℝ) * (4 * (((2 ^ (n - 1) - 1 : ℕ) : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hpow_n_lower (Nat.cast_nonneg n)
      _ = 4 * (n : ℝ) * (((2 ^ (n - 1) - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 4 * (n : ℝ) *
            (((c * (k : ℝ)) / 2) * (((2 ^ d - 1 : ℕ) : ℝ)) * (((2 ^ (d - 1) - 1 : ℕ) : ℝ))) := by
          gcongr
      _ = 2 * c * ((k : ℝ) * (n : ℝ)) * (((2 ^ d - 1 : ℕ) : ℝ)) *
            (((2 ^ (d - 1) - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 2 * c * (2 * (2 : ℝ) ^ n) * (((2 ^ d - 1 : ℕ) : ℝ)) *
            (((2 ^ (d - 1) - 1 : ℕ) : ℝ)) := by
          gcongr
      _ = (4 * c * ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1)) * (2 : ℝ) ^ n := by
          rw [hcast_d1, hcast_d2]
          ring
  exact le_of_mul_le_mul_right hmain (by positivity)

/-- Auxiliary exponential bound for `d ≥ 2`:
`4 * (2 ^ d - 1) ^ 2 * (2 ^ (d - 1) - 1) ^ 2 ≤ 2 ^ (d ^ 2 + d)`. -/
private lemma four_mul_pow_sub_one_sq_le {d : ℕ} (hd2 : 2 ≤ d) :
    4 * (2 ^ d - 1) ^ 2 * (2 ^ (d - 1) - 1) ^ 2 ≤ 2 ^ (d ^ 2 + d) := by
  by_cases h2 : d = 2
  · subst h2
    decide
  by_cases h3 : d = 3
  · subst h3
    decide
  have hd4 : 4 ≤ d := by omega
  have hexp1 : 2 + 2 * d + 2 * (d - 1) = 4 * d := by omega
  have hexp2 : 4 * d ≤ d ^ 2 + d := by nlinarith
  calc 4 * (2 ^ d - 1) ^ 2 * (2 ^ (d - 1) - 1) ^ 2
      ≤ 4 * (2 ^ d) ^ 2 * (2 ^ (d - 1)) ^ 2 := by
        gcongr <;> exact Nat.sub_le _ 1
    _ = 2 ^ 2 * 2 ^ (2 * d) * 2 ^ (2 * (d - 1)) := by
        rw [← pow_mul, ← pow_mul, mul_comm d 2, mul_comm (d - 1) 2]
        norm_num
    _ = 2 ^ (2 + 2 * d + 2 * (d - 1)) := by rw [← pow_add, ← pow_add]
    _ = 2 ^ (4 * d) := by rw [hexp1]
    _ ≤ 2 ^ (d ^ 2 + d) := Nat.pow_le_pow_right (by decide) hexp2

/-- **Theorem 3 (Main Result, partial-transversal formulation)**: if `binaryMatroid n` admits a
`(b, c)`-decomposition (with coloring number `k = (binaryMatroid n).chromaticNumber.toNat` and
any real `c : ℝ`), then `(n : ℝ) ≤ 4 * c ^ 2 * (2 : ℝ) ^ (d ^ 2 + d)`, where
`d = minUncolorableRank b` is the minimum positive integer such that `(2 ^ d - 1) / d > b`. -/
theorem le_four_mul_sq_mul_two_pow_of_isBCDecomposable {n b : ℕ} {c : ℝ}
    (h : IsBCDecomposable (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c) :
    (n : ℝ) ≤ 4 * c ^ 2 * (2 : ℝ) ^ ((minUncolorableRank b) ^ 2 + minUncolorableRank b) := by
  set d := minUncolorableRank b
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Nat.cast_zero]
    positivity
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · exact (not_isBCDecomposable_zero hn_pos h).elim
    · obtain ⟨-, ℓ, X, hX⟩ := (isBCDecomposable_def _ _ _ _).mp h
      have hd2 : 2 ≤ d := two_le_minUncolorableRank_of_pos hb_pos
      have hc_pos : 0 < c := pos_of_isBCDecomposition hn_pos hX
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      by_cases hdn : d ≤ n
      · have hlin := le_four_mul_mul_two_pow_sub_one_of_isBCDecomposition hX hd2 hdn
          (minUncolorableRank_spec b)
        have hP_nat := four_mul_pow_sub_one_sq_le hd2
        have hP_real :
            4 * (((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1)) ^ 2 ≤
              (2 : ℝ) ^ (d ^ 2 + d) := by
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
          have hcast :
              ((4 * (2 ^ d - 1) ^ 2 * (2 ^ (d - 1) - 1) ^ 2 : ℕ) : ℝ) ≤
                ((2 ^ (d ^ 2 + d) : ℕ) : ℝ) := by
            exact_mod_cast hP_nat
          push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
          linarith
        have hsq : (n : ℝ) ^ 2 ≤
            (4 * c * ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hlin 2
        calc (n : ℝ)
            ≤ (n : ℝ) ^ 2 := hn_sq
          _ ≤ (4 * c * ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1)) ^ 2 := hsq
          _ = 4 * c ^ 2 * (4 * (((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (d - 1) - 1)) ^ 2) := by ring
          _ ≤ 4 * c ^ 2 * (2 : ℝ) ^ (d ^ 2 + d) := by gcongr
      · have hnd : n + 1 ≤ d := by omega
        set k := (binaryMatroid n).chromaticNumber.toNat
        have hEne : (binaryMatroid n).E.Nonempty := by
          rw [← ncard_pos (toFinite _), binaryMatroid_ground_ncard]
          have : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_pos
          omega
        obtain ⟨v, hvE⟩ := hEne
        have hXd := (isBCDecomposition_def (binaryMatroid n) k b c X).mp hX
        have hgp := (isGroundPartition_def (binaryMatroid n).E X).mp hXd.1
        rw [← hgp.2, mem_iUnion] at hvE
        obtain ⟨i, hvi⟩ := hvE
        have h1X : (1 : ℝ) ≤ ((X i).ncard : ℝ) := by
          exact_mod_cast (ncard_pos (toFinite (X i))).mpr ⟨v, hvi⟩
        have hck : (1 : ℝ) ≤ c * (k : ℝ) := h1X.trans (hXd.2.1 i)
        have hkn_nat : k * n ≤ 2 * 2 ^ n := chromaticNumber_toNat_binaryMatroid_mul_le n
        have hpow_le : 2 * 2 ^ n ≤ 2 ^ d := by
          calc 2 * 2 ^ n = 2 ^ (n + 1) := (pow_succ' 2 n).symm
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hnd
        have hkn_real : (k : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ d := by
          exact_mod_cast hkn_nat.trans hpow_le
        have hn_le_cd : (n : ℝ) ≤ c * (2 : ℝ) ^ d := by
          calc (n : ℝ) = 1 * (n : ℝ) := by ring
            _ ≤ (c * (k : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg n)
            _ = c * ((k : ℝ) * (n : ℝ)) := by ring
            _ ≤ c * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hkn_real hc_pos.le
        have hexp_le : 2 * d ≤ d ^ 2 + d := by nlinarith
        have h2d_le : (2 : ℝ) ^ (2 * d) ≤ 4 * (2 : ℝ) ^ (d ^ 2 + d) := by
          have hpow' : (2 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (d ^ 2 + d) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le
          linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (d ^ 2 + d) by positivity]
        calc (n : ℝ)
            ≤ (n : ℝ) ^ 2 := hn_sq
          _ ≤ (c * (2 : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_cd 2
          _ = c ^ 2 * (2 : ℝ) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
          _ ≤ c ^ 2 * (4 * (2 : ℝ) ^ (d ^ 2 + d)) := by gcongr
          _ = 4 * c ^ 2 * (2 : ℝ) ^ (d ^ 2 + d) := by ring

/-- **Theorem 3 (Main Result, full-transversal Definition 1 formulation)**: if `binaryMatroid n`
admits a full-transversal `(b, c)`-decomposition, then
`(n : ℝ) ≤ 4 * c ^ 2 * (2 : ℝ) ^ (d ^ 2 + d)`, where `d = minUncolorableRank b`. -/
theorem le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull {n b : ℕ} {c : ℝ}
    (h : IsBCDecomposableFull (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c) :
    (n : ℝ) ≤ 4 * c ^ 2 * (2 : ℝ) ^ ((minUncolorableRank b) ^ 2 + minUncolorableRank b) :=
  le_four_mul_sq_mul_two_pow_of_isBCDecomposable
    (isBCDecomposable_iff_isBCDecomposableFull.mpr h)

/-- **Theorem 3 (Asymptotic Impossibility Corollary)**: for any constants `b : ℕ` and `c : ℝ` and
any dimension `n` with `4 * c ^ 2 * 2 ^ (d ^ 2 + d) < n` (where `d = minUncolorableRank b`),
`binaryMatroid n` is not `(b, c)`-decomposable. -/
theorem not_isBCDecomposable_of_gt {n b : ℕ} {c : ℝ}
    (hn : 4 * c ^ 2 * (2 : ℝ) ^ ((minUncolorableRank b) ^ 2 + minUncolorableRank b) < (n : ℝ)) :
    ¬ IsBCDecomposable (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c :=
  fun h ↦ hn.not_ge (le_four_mul_sq_mul_two_pow_of_isBCDecomposable h)

/-- Full-transversal version of `not_isBCDecomposable_of_gt`. -/
theorem not_isBCDecomposableFull_of_gt {n b : ℕ} {c : ℝ}
    (hn : 4 * c ^ 2 * (2 : ℝ) ^ ((minUncolorableRank b) ^ 2 + minUncolorableRank b) < (n : ℝ)) :
    ¬ IsBCDecomposableFull (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c :=
  fun h ↦ hn.not_ge (le_four_mul_sq_mul_two_pow_of_isBCDecomposableFull h)

/-- **Theorem 3 (`(O(1), O(1))`-Impossibility Statement)**: for every pair of constants
`b : ℕ` and `c : ℝ`, there exists a threshold `N : ℕ` such that for all `n ≥ N`, `binaryMatroid n`
admits no `(b, c)`-decomposition. -/
theorem eventually_not_isBCDecomposable (b : ℕ) (c : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ¬ IsBCDecomposable (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat b c := by
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (4 * c ^ 2 * (2 : ℝ) ^ ((minUncolorableRank b) ^ 2 + minUncolorableRank b))
  refine ⟨N, fun n hn ↦ not_isBCDecomposable_of_gt ?_⟩
  exact hN.trans_le (Nat.cast_le.mpr hn)

/-- **Refutation of the `(1, 2)`-Decomposability Conjecture** (Abstract and Section 1,
lines 146–150): for every `n > 1024`, `binaryMatroid n` is not `(1, 2)`-decomposable. -/
theorem not_isBCDecomposable_one_two {n : ℕ} (hn : 1024 < n) :
    ¬ IsBCDecomposable (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat 1 (2 : ℝ) := by
  apply not_isBCDecomposable_of_gt
  rw [minUncolorableRank_one]
  have h1024 : (1024 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  linarith [show 4 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ 2 + 2) = 1024 by norm_num]

/-- Explicit counterexample to the conjecture that every finite matroid is `(1, 2)`-decomposable:
there exists a finite, simple, binary matroid that is not `(1, 2)`-decomposable. -/
theorem exists_binary_matroid_not_one_two_decomposable :
    ∃ n : ℕ,
      (binaryMatroid n).IsBinary ∧
      ¬ IsBCDecomposable (binaryMatroid n) (binaryMatroid n).chromaticNumber.toNat 1 (2 : ℝ) :=
  ⟨1025, binaryMatroid_isBinary 1025, not_isBCDecomposable_one_two (by decide)⟩

/-- **Refutation of `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`**
(Abstract line 100 and Section 1 lines 146–150): applying the conjecture to `binaryMatroid 1025`
yields a `(1, 2)`-decomposition via `isBCDecomposable_one_two_iff`, contradicting
`not_isBCDecomposable_one_two`. -/
theorem not_bercziSchwarczYamaguchiPartitionReductionConjecture :
    ¬ Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture := by
  intro hConj
  set M := binaryMatroid 1025
  set k := M.chromaticNumber.toNat
  have hcol : M.Colorable k := colorable_chromaticNumber_toNat M
  obtain ⟨N, hr, hP, hcolN⟩ := hConj M k hcol
  have hdec : IsBCDecomposable M k 1 (2 : ℝ) :=
    isBCDecomposable_one_two_iff.mpr ⟨hcol, N, hr, hP, hcolN⟩
  exact not_isBCDecomposable_one_two (n := 1025) (by decide) hdec

end MainTheorem

/-! ### 4. Intended-Domain Non-Vacuity and Strict-Separation Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness on `binaryMatroid 3` (the 7-element Fano projective plane
matroid over `ZMod 2`):
- the ground set has `2 ^ 3 - 1 = 7` nonzero binary vectors;
- the matroid has rank `3`;
- its coloring number is `⌈8 / 3⌉ = 3`;
- and it has `7` rank-`2` flats (lines of the Fano plane). -/
theorem fano_binaryMatroid_three_properties :
    (binaryMatroid 3).E.ncard = 7 ∧
      (binaryMatroid 3).rank = 3 ∧
      (binaryMatroid 3).chromaticNumber = 3 ∧
      (rankDFlats 3 2).ncard = 7 := by
  refine ⟨?_, binaryMatroid_rank 3, ?_, ?_⟩
  · rw [binaryMatroid_ground_ncard]
    decide
  · rw [chromaticNumber_binaryMatroid_eq_ceil (by decide)]
    have hceil : ⌈(2 : ℝ) ^ 3 / ((3 : ℕ) : ℝ)⌉₊ = 3 := by
      refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
      by_contra hlt
      have hle2 : ⌈(2 : ℝ) ^ 3 / ((3 : ℕ) : ℝ)⌉₊ ≤ 2 := by omega
      have hle2' := Nat.ceil_le.mp hle2
      norm_num at hle2'
    rw [hceil]
    rfl
  · rw [ncard_rankDFlats_eq_qBinom]
    exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

/-- Concrete intended-domain `(1, 1)`-decomposability witness on `binaryMatroid 2` (`rank = 2`,
coloring number `2`): partitioning `binaryGround 2` into `{![1, 0], ![0, 1]}` and `{![1, 1]}` gives
a full-transversal `(1, 1)`-decomposition. -/
theorem binaryMatroid_two_one_one_decomposable :
    (binaryMatroid 2).IsBinary ∧
      (binaryMatroid 2).rank = 2 ∧
      (binaryMatroid 2).chromaticNumber = 2 ∧
      IsBCDecomposableFull (binaryMatroid 2) (binaryMatroid 2).chromaticNumber.toNat 1 (1 : ℝ) := by
  have hchr : (binaryMatroid 2).chromaticNumber = 2 := by
    rw [chromaticNumber_binaryMatroid_eq_ceil (by decide)]
    have hceil : ⌈(2 : ℝ) ^ 2 / ((2 : ℕ) : ℝ)⌉₊ = 2 := by norm_num
    rw [hceil]
    rfl
  refine ⟨binaryMatroid_isBinary 2, binaryMatroid_rank 2, hchr, ?_⟩
  rw [isBCDecomposableFull_def]
  refine ⟨colorable_chromaticNumber_toNat (binaryMatroid 2), 2,
    fun i ↦ match i with | 0 => {![1, 0], ![0, 1]} | 1 => {![1, 1]}, ?_⟩
  have hu₀ : (![1, 0] : Fin 2 → ZMod 2) ∈ binaryGround 2 :=
    mem_binaryGround_iff.mpr (by decide)
  have hu₁ : (![0, 1] : Fin 2 → ZMod 2) ∈ binaryGround 2 :=
    mem_binaryGround_iff.mpr (by decide)
  have hu₂ : (![1, 1] : Fin 2 → ZMod 2) ∈ binaryGround 2 :=
    mem_binaryGround_iff.mpr (by decide)
  have hne01 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
  have hne02 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hne12 : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
  have hchrNat : (binaryMatroid 2).chromaticNumber.toNat = 2 := by
    rw [hchr]
    rfl
  rw [isBCDecompositionFull_def, isNonemptyGroundPartition_def, isGroundPartition_def]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun i ↦ ?_, fun v hv ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · dsimp [Function.onFun]
      simp [disjoint_left, hne02, hne12]
    · dsimp [Function.onFun]
      simp [hne02.symm, hne12.symm]
    · exact (hij rfl).elim
  · ext w
    simp only [mem_iUnion, binaryMatroid_ground, mem_binaryGround_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · dsimp at hi
        rcases hi with rfl | rfl <;> decide
      · dsimp at hi
        rw [mem_singleton_iff] at hi
        subst hi
        decide
    · intro hw
      have hcases : w = ![1, 0] ∨ w = ![0, 1] ∨ w = ![1, 1] := by
        have hw_eq : ∀ a b : ZMod 2, w 0 = a → w 1 = b → w = ![a, b] := fun a b ha hb ↦
          funext fun k ↦ by fin_cases k <;> simp [ha, hb]
        obtain ⟨a, ha⟩ : ∃ a : ZMod 2, w 0 = a := ⟨w 0, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b : ZMod 2, w 1 = b := ⟨w 1, rfl⟩
        fin_cases a <;> fin_cases b
        · exact (hw ((hw_eq 0 0 ha hb).trans (by decide))).elim
        · exact Or.inr (Or.inl (hw_eq 0 1 ha hb))
        · exact Or.inl (hw_eq 1 0 ha hb)
        · exact Or.inr (Or.inr (hw_eq 1 1 ha hb))
      rcases hcases with rfl | rfl | rfl
      · exact ⟨0, by dsimp; exact Or.inl rfl⟩
      · exact ⟨0, by dsimp; exact Or.inr rfl⟩
      · exact ⟨1, by dsimp; rfl⟩
  · intro i
    fin_cases i
    · exact ⟨![1, 0], mem_insert _ _⟩
    · exact ⟨![1, 1], rfl⟩
  · fin_cases i
    · rw [ncard_pair hne01, hchrNat]
      norm_num
    · rw [ncard_singleton, hchrNat]
      norm_num
  · have hv1 : v 1 = ![1, 1] := by simpa using hv 1
    have hv0 : v 0 = ![1, 0] ∨ v 0 = ![0, 1] := by simpa using hv 0
    have hrng : range v = {v 0, v 1} := by
      ext x
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [isColorable_one_iff, hrng]
    rcases hv0 with hv0' | hv0' <;> rw [hv0', hv1]
    · exact (binaryMatroid 2).pair_indep (by simp [hu₀]) (by simp [hu₂])
    · exact (binaryMatroid 2).pair_indep (by simp [hu₁]) (by simp [hu₂])

/-- Explicit 3-part partition of `binaryGround 3` into parts of sizes `3, 3, 1` for proving that
the Fano matroid `binaryMatroid 3` is `(2, 1)`-decomposable. -/
private def fanoThreePart : Fin 3 → Set (Fin 3 → ZMod 2)
  | 0 => {![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}
  | 1 => {![0, 0, 1], ![1, 0, 1], ![0, 1, 1]}
  | 2 => {![1, 1, 1]}

/-- Concrete intended-domain `(2, 1)`-decomposability witness on the Fano matroid
`binaryMatroid 3` (`k = 3`, `b = 2`, `c = 1`). -/
theorem binaryMatroid_three_two_one_decomposable :
    IsBCDecomposableFull (binaryMatroid 3) (binaryMatroid 3).chromaticNumber.toNat 2 (1 : ℝ) := by
  have hchr : (binaryMatroid 3).chromaticNumber.toNat = 3 := by
    rw [fano_binaryMatroid_three_properties.2.2.1]
    rfl
  rw [isBCDecomposableFull_def]
  refine ⟨colorable_chromaticNumber_toNat (binaryMatroid 3), 3, fanoThreePart, ?_⟩
  rw [isBCDecompositionFull_def, isNonemptyGroundPartition_def, isGroundPartition_def]
  have hdisj : Pairwise (Disjoint on fanoThreePart) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [Function.onFun, fanoThreePart, disjoint_left]
    · simp [Function.onFun, fanoThreePart, disjoint_left]
    · simp [Function.onFun, fanoThreePart, disjoint_left]
    · exact (hij rfl).elim
    · simp [Function.onFun, fanoThreePart, disjoint_left]
    · simp [Function.onFun, fanoThreePart]
    · simp [Function.onFun, fanoThreePart]
    · exact (hij rfl).elim
  have hcov : (⋃ i, fanoThreePart i) = (binaryMatroid 3).E := by
    ext w
    simp only [mem_iUnion, binaryMatroid_ground, mem_binaryGround_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        simp only [fanoThreePart, mem_insert_iff, mem_singleton_iff] at hi
      · rcases hi with rfl | rfl | rfl <;> decide
      · rcases hi with rfl | rfl | rfl <;> decide
      · subst hi
        decide
    · intro hw
      have hw_eq : ∀ a b c : ZMod 2, w 0 = a → w 1 = b → w 2 = c → w = ![a, b, c] :=
        fun a b c ha hb hc ↦ funext fun k ↦ by fin_cases k <;> simp [ha, hb, hc]
      obtain ⟨a, ha⟩ : ∃ a : ZMod 2, w 0 = a := ⟨w 0, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ZMod 2, w 1 = b := ⟨w 1, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : ZMod 2, w 2 = c := ⟨w 2, rfl⟩
      fin_cases a <;> fin_cases b <;> fin_cases c
      · exact (hw ((hw_eq 0 0 0 ha hb hc).trans (by decide))).elim
      · exact ⟨1, Or.inl (hw_eq 0 0 1 ha hb hc)⟩
      · exact ⟨0, Or.inr (Or.inl (hw_eq 0 1 0 ha hb hc))⟩
      · exact ⟨1, Or.inr (Or.inr (hw_eq 0 1 1 ha hb hc))⟩
      · exact ⟨0, Or.inl (hw_eq 1 0 0 ha hb hc)⟩
      · exact ⟨1, Or.inr (Or.inl (hw_eq 1 0 1 ha hb hc))⟩
      · exact ⟨0, Or.inr (Or.inr (hw_eq 1 1 0 ha hb hc))⟩
      · exact ⟨2, hw_eq 1 1 1 ha hb hc⟩
  have hsubE : ∀ i, fanoThreePart i ⊆ (binaryMatroid 3).E := fun i ↦
    hcov ▸ subset_iUnion fanoThreePart i
  refine ⟨⟨⟨hdisj, hcov⟩, fun i ↦ ?_⟩, fun i ↦ ?_, fun v hv ↦ ?_⟩
  · fin_cases i
    · exact ⟨![1, 0, 0], mem_insert _ _⟩
    · exact ⟨![0, 0, 1], mem_insert _ _⟩
    · exact ⟨![1, 1, 1], rfl⟩
  · have hle3 : (fanoThreePart i).ncard ≤ 3 := by
      fin_cases i
      · exact (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans
          (Nat.succ_le_succ (ncard_singleton _).le)))
      · exact (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans
          (Nat.succ_le_succ (ncard_singleton _).le)))
      · dsimp [fanoThreePart]
        rw [ncard_singleton]
        decide
    rw [hchr]
    exact_mod_cast (by omega : (fanoThreePart i).ncard ≤ 1 * 3)
  · have hv_mem : ∀ i, v i ∈ (binaryMatroid 3).E := fun i ↦ hsubE i (hv i)
    have hne02 : v 2 ≠ v 0 := fun hEq ↦ (hdisj (by decide : (2 : Fin 3) ≠ 0)).le_bot
      ⟨hv 2, hEq ▸ hv 0⟩
    have hne12 : v 2 ≠ v 1 := fun hEq ↦ (hdisj (by decide : (2 : Fin 3) ≠ 1)).le_bot
      ⟨hv 2, hEq ▸ hv 1⟩
    let C : Fin 2 → Set (Fin 3 → ZMod 2) := fun t ↦ match t with
      | 0 => {v 0, v 1}
      | 1 => {v 2}
    rw [isColorable_def]
    refine ⟨C, fun t ↦ ?_, fun s t hst ↦ ?_, ?_⟩
    · fin_cases t
      · exact (binaryMatroid 3).pair_indep (hv_mem 0) (hv_mem 1)
      · exact ((binaryMatroid 3).isNonloop_of_loopless (hv_mem 2)).indep
    · fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · dsimp [Function.onFun, C]
        rw [disjoint_left]
        rintro x (rfl | rfl) (hx : _ = _)
        · exact hne02 hx.symm
        · exact hne12 hx.symm
      · dsimp [Function.onFun, C]
        rw [disjoint_right]
        rintro x (rfl | rfl) (hx : _ = _)
        · exact hne02 hx.symm
        · exact hne12 hx.symm
      · exact (hst rfl).elim
    · ext x
      simp only [mem_iUnion, mem_range]
      constructor
      · rintro ⟨t, hxt⟩
        dsimp [C] at hxt
        fin_cases t
        · rcases hxt with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rw [mem_singleton_iff] at hxt
          exact ⟨2, hxt.symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, by dsimp [C]; exact Or.inl rfl⟩
        · exact ⟨0, by dsimp [C]; exact Or.inr rfl⟩
        · exact ⟨1, by dsimp [C]; rfl⟩

/-- The Fano matroid `binaryMatroid 3` is NOT `(1, 1)`-decomposable (`k = 3`), proved by exact
pair-counting across the 7 lines of the Fano plane (`7` is not divisible by `3`). -/
theorem not_isBCDecomposable_three_one_one :
    ¬ IsBCDecomposable (binaryMatroid 3) (binaryMatroid 3).chromaticNumber.toNat 1 (1 : ℝ) := by
  intro hdec
  have hchr : (binaryMatroid 3).chromaticNumber.toNat = 3 := by
    rw [fano_binaryMatroid_three_properties.2.2.1]
    rfl
  obtain ⟨-, ℓ, X, hX⟩ := (isBCDecomposable_def _ _ _ _).mp hdec
  have hXd := (isBCDecomposition_def _ _ _ _ X).mp hX
  have hcard3 : ∀ i : Fin ℓ, (X i).ncard ≤ 3 := fun i ↦ by
    have hci := hXd.2.1 i
    rw [hchr] at hci
    exact_mod_cast (by linarith : ((X i).ncard : ℝ) ≤ ((3 : ℕ) : ℝ))
  have hsub :
      rankDFlats 3 2 ⊆
        ⋃ i ∈ ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)),
          {F ∈ rankDFlats 3 2 | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y} := by
    intro F hFd
    have hFmem := mem_rankDFlats_iff.mp hFd
    have hnot : ¬ IsColorable (binaryMatroid 3) F 1 :=
      not_isColorable_flat_of_gt hFmem.1 hFmem.2 (by decide)
    obtain ⟨i, hi⟩ := exists_part_flatCoveredBy hX hFmem.1 hnot
    rw [mem_iUnion₂]
    exact ⟨i, Finset.mem_univ i, hFd, hi⟩
  have hcov7 : 7 ≤ ∑ i : Fin ℓ, (X i).ncard.choose 2 := by
    have h7 : (rankDFlats 3 2).ncard = 7 := fano_binaryMatroid_three_properties.2.2.2
    rw [← h7]
    calc (rankDFlats 3 2).ncard
        ≤ (⋃ i ∈ ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)),
            {F ∈ rankDFlats 3 2 | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y}).ncard :=
          ncard_le_ncard hsub (Finset.univ.finite_toSet.biUnion fun _ _ ↦ toFinite _)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin ℓ)),
            {F ∈ rankDFlats 3 2 | ∃ x ∈ F ∩ X i, ∃ y ∈ F ∩ X i, x ≠ y}.ncard :=
          ncard_biUnion_finset_le Finset.univ _
      _ ≤ ∑ i : Fin ℓ, (X i).ncard.choose 2 * qBinom 2 (3 - 2) (2 - 2) :=
          Finset.sum_le_sum fun i _ ↦ ncard_rankDFlats_coveredBy_set_le_qBinom (X i) (by decide)
      _ = ∑ i : Fin ℓ, (X i).ncard.choose 2 := by
          simp [qBinom_zero_right]
  have hgp := (isGroundPartition_def (binaryMatroid 3).E X).mp hXd.1
  have hsum7 : (∑ i : Fin ℓ, (X i).ncard) = 7 := by
    rw [sum_ncard_eq_ncard_iUnion (fun i ↦ toFinite (X i)) hgp.1, hgp.2,
      fano_binaryMatroid_three_properties.1]
  have hle_each : ∀ i : Fin ℓ, (X i).ncard.choose 2 ≤ (X i).ncard := fun i ↦ by
    have hi := hcard3 i
    interval_cases (X i).ncard <;> decide
  have hex_lt : ∃ i : Fin ℓ, (X i).ncard.choose 2 < (X i).ncard := by
    by_contra! hge
    have hdvd : ∀ i : Fin ℓ, 3 ∣ (X i).ncard := fun i ↦ by
      have h1 := hcard3 i
      have h2 := hge i
      interval_cases hsz : (X i).ncard <;> simp_all
    have hsum_dvd : 3 ∣ ∑ i : Fin ℓ, (X i).ncard :=
      Finset.dvd_sum fun i _ ↦ hdvd i
    rw [hsum7] at hsum_dvd
    omega
  obtain ⟨i₀, hi₀⟩ := hex_lt
  have hlt : (∑ i : Fin ℓ, (X i).ncard.choose 2) < ∑ i : Fin ℓ, (X i).ncard :=
    Finset.sum_lt_sum (fun i _ ↦ hle_each i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  omega

/-- **Strict Generalization of Partition Reductions (Abstract line 100)**:
`(b, c)`-decomposability strictly generalizes `(1, c)`-decomposability (partition decompositions):
the Fano matroid `binaryMatroid 3` (`k = 3`) admits a `(2, 1)`-decomposition while admitting no
`(1, 1)`-decomposition. -/
theorem strict_generalization_binaryMatroid_three :
    ∃ (n k : ℕ) (c : ℝ),
      IsBCDecomposableFull (binaryMatroid n) k 2 c ∧
      ¬ IsBCDecomposableFull (binaryMatroid n) k 1 c :=
  ⟨3, (binaryMatroid 3).chromaticNumber.toNat, 1,
    binaryMatroid_three_two_one_decomposable,
    fun h ↦ not_isBCDecomposable_three_one_one
      (isBCDecomposable_iff_isBCDecomposableFull.mpr h)⟩

end NonVacuityWitnesses

end Papers.arxiv_2206_12896
