module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Computation of P(n,m),
   the Number of Integer Partitions of n into Exactly m Parts", arXiv:2205.04988 (v4),
   https://arxiv.org/abs/2205.04988v4. Original paper copyright (c) 2022 M. J. Kronenburg, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, algorithms, and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_04988.Basic

import PaperLib.NumberTheory.QSeries.Lebesgue

/-!
# List Recurrences for $P(n)$ and $Q(n)$ (`arXiv:2205.04988v4`, Section 6)

Formalization of Section 6 (*Computing a List of $P(n)$ and $Q(n)$*) of
M. J. Kronenburg, *"Computation of $P(n,m)$, the Number of Integer Partitions of $n$ into Exactly
$m$ Parts"* (`arXiv:2205.04988v4`, 2022-06-06), under standard Lean axioms.

## Main declarations

- **Eq. (6.1)**: `card_partition_eq_euler_int`, `card_partition_eq_euler_nat_filter`, `kmaxEuler`,
  `pentagonal_neg_le_iff_le_kmaxEuler`, `le_kmaxEuler_succ_of_pentagonal_le`,
  `card_partition_eq_euler_kmax`.
- **Eq. (6.2)**: `expand_two_rescale_neg_one_ramanujanPhi_mul_partitionSeries`,
  `card_partition_eq_ewell`, `card_partition_eq_ewell_int`, `kmaxEwellTri`, `kmaxEwellSq`,
  `tri_le_iff_le_kmaxEwellTri`, `two_mul_sq_le_iff_le_kmaxEwellSq`, `card_partition_eq_ewell_kmax`.
- **Eq. (6.3)**: `tri_mod_four`, `sub_tri_mod_four_eq_zero_iff`, `dvd_sub_tri_iff_mod_four_eq`,
  `tri_add_eight_sub_tri`, `tri_add_eight_step_div_four`, `ewell_arg_sub_step`, `ewellStartPair`,
  `tri_mod_four_eq_iff_mod_eight`, `ewell_decrement_diff`, `sum_ewell_tri_eq_split`,
  `card_partition_eq_ewell_split`.
- **Eq. (6.4)**: `distinctsSeries_eq_partitionSeries_mul_expand_two_pentagonalSeries`,
  `card_distincts_eq_ewell_int`, `card_distincts_eq_ewell_nat_filter`, `kmaxEwellQ`,
  `two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ`, `le_kmaxEwellQ_succ_of_two_mul_pentagonal_le`,
  `card_distincts_eq_ewell_kmax`.
- **Eqs. (6.5)–(6.6) (Merca's `Q(n)` recurrence, added in `v4`)**: `distinctsCountInt`, `mercaS`,
  `mercaS_eq_one_iff`, `mercaS_eq_one_iff_pentagonal`, `kmaxMercaQ`,
  `three_mul_sq_le_iff_le_kmaxMercaQ`,
  `expand_three_rescale_neg_one_ramanujanPhi_mul_distinctsSeries`,
  `card_distincts_eq_merca_int`, `card_distincts_eq_merca`, `card_distincts_eq_merca_kmax`.
- **Complexity & witnesses**: `eulerPListSteps`, `ewellPListSteps`, `ewellQListSteps`,
  `mercaQListSteps`, `*_le_rpow`, `*_isBigO`, `listRecurrences_witnesses`, `merca_witnesses`.

## Source correspondence

`mjk34paper.ltx` lines 315–365,
lines 455–483: Eqs. (6.1)–(6.6), mod-$4$ progression, loop bounds, and $O(n^{3/2})$ bounds.

## Formalization notes

None.
-/

@[expose] public section

open scoped Asymptotics Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2205_04988

open Nat.Partition

/-! ### Private Arithmetic and Summation Helpers -/

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
private lemma two_mul_pentagonal_natCast (k : ℕ) : 2 * pentagonal (k : ℤ) = k * (3 * k - 1) := by
  rcases k with _ | k; · simp [pentagonal_def]
  · have h := two_mul_natCast_pentagonal (k + 1 : ℕ); zify [show 1 ≤ 3 * (k + 1) by omega]; exact h
private lemma two_mul_pentagonal_neg_natCast (k : ℕ) :
    2 * pentagonal (-(k : ℤ)) = k * (3 * k + 1) := by
  have h := two_mul_natCast_pentagonal_neg (k : ℤ); zify; exact h
private lemma pentagonal_natCast (k : ℕ) : pentagonal (k : ℤ) = k * (3 * k - 1) / 2 := by
  rw [← two_mul_pentagonal_natCast k]; omega
private lemma pentagonal_neg_natCast (k : ℕ) : pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
  rw [← two_mul_pentagonal_neg_natCast k]; omega
private lemma pentagonal_int_sub {k : ℕ} (hk : 1 ≤ k) :
    ((k * (3 * k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) / 2 ∧
      ((k * (3 * k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) / 2 :=
  ⟨by rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl,
   by rw [Int.natCast_ediv]; push_cast; rfl⟩
private lemma extendZero_card_partition (z : ℤ) :
    Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ)) z = (partitionCountInt z : ℤ) := by
  rcases le_or_gt 0 z with hz | hz
  · rw [Int.extendZero_of_nonneg _ hz, partitionCountInt_of_nonneg hz]
  · rw [Int.extendZero_of_neg _ hz, partitionCountInt_of_neg hz, Nat.cast_zero]
private lemma negOnePow_natCast (k : ℕ) : ((k : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
  simp [Int.negOnePow_def]
private lemma negOnePow_neg_natCast (k : ℕ) : ((-(k : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
  rw [Int.negOnePow_neg, negOnePow_natCast]

private lemma sum_Icc_symm_split (n : ℕ) (f : ℤ → ℤ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k =
      f 0 + ∑ k ∈ Finset.Icc 1 n, (f (k : ℤ) + f (-(k : ℤ))) := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have herase : (Finset.Icc (-(n : ℤ)) n).erase 0 =
      Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) n := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-1)) (Finset.Icc (1 : ℤ) n) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hneg : ∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), f k = ∑ k ∈ Finset.Icc 1 n, f (-(k : ℤ)) :=
    Finset.sum_nbij' (fun k ↦ (-k).toNat) (fun k ↦ -(k : ℤ))
      (fun _ h ↦ by rw [Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by rw [Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by rw [Finset.mem_Icc] at h; omega)
      (fun _ h ↦ by rw [Finset.mem_Icc] at h; omega)
      (fun _ h ↦ by rw [Finset.mem_Icc] at h; congr 1; omega)
  have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) n, f k = ∑ k ∈ Finset.Icc 1 n, f (k : ℤ) :=
    Finset.sum_nbij' Int.toNat Nat.cast
      (fun _ h ↦ by rw [Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by rw [Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by rw [Finset.mem_Icc] at h; omega)
      (fun _ _ ↦ by simp) (fun _ h ↦ by rw [Finset.mem_Icc] at h; congr 1; omega)
  rw [herase, Finset.sum_union hdisj, hneg, hpos, add_comm (∑ k ∈ _, _), ← Finset.sum_add_distrib]

private lemma le_floor_toNat_iff_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    k ≤ ⌊x⌋.toNat ↔ (k : ℝ) ≤ x := by rw [Int.floor_toNat, Nat.le_floor_iff hx]
private lemma sqrt_add_one_ge_one {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (1 : ℝ) ≤ Real.sqrt (a * n + 1) := by
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by have : 0 ≤ a * (n : ℝ) := mul_nonneg ha (Nat.cast_nonneg n); linarith)
private lemma le_floor_toNat_sqrt_sub_div {a b c : ℕ} (hb : 0 < b) (k n : ℕ)
    (hsq : (2 * b * k + 1) ^ 2 ≤ a * n + 1 ↔ c ≤ n) :
    c ≤ n ↔ k ≤ ⌊(Real.sqrt (a * n + 1) - 1) / (2 * b)⌋.toNat := by
  have hb0 : (0 : ℝ) < 2 * b := by positivity
  rw [le_floor_toNat_iff_of_nonneg
    (div_nonneg (sub_nonneg.mpr (sqrt_add_one_ge_one (Nat.cast_nonneg a) n)) hb0.le), ← hsq]
  have hreal : (2 * b * k + 1) ^ 2 ≤ a * n + 1 ↔ ((2 * (b : ℝ) * k + 1) ^ 2 ≤ a * n + 1) :=
    ⟨fun hk ↦ by exact_mod_cast hk, fun hr ↦ by exact_mod_cast hr⟩
  rw [hreal, ← Real.le_sqrt' (x := 2 * (b : ℝ) * k + 1) (by positivity), le_div_iff₀ hb0]
  constructor <;> intro h <;> linarith

private lemma sum_Icc_negOnePow_add_partitionCountInt (n : ℕ) (a b : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        (partitionCountInt ((n : ℤ) - a k) + partitionCountInt ((n : ℤ) - b k)) =
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ a k ≤ n),
          (-1 : ℤ) ^ k * (Fintype.card (n - a k).Partition : ℤ)) +
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ b k ≤ n),
        (-1 : ℤ) ^ k * (Fintype.card (n - b k).Partition : ℤ) := by
  have hsingle (c : ℕ → ℕ) : ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ k * (partitionCountInt ((n : ℤ) - c k) : ℤ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c k ≤ n),
        (-1 : ℤ) ^ k * (Fintype.card (n - c k).Partition : ℤ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with hk
    · rw [show (n : ℤ) - (c k : ℕ) = ((n - c k : ℕ) : ℤ) by omega, partitionCountInt_natCast]
    · rw [partitionCountInt_of_neg (by omega), Nat.cast_zero, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib, hsingle a, hsingle b]

private lemma sum_Icc_filter_pair_kmax {n K : ℕ} (a b : ℕ → ℕ) (hKn : K ≤ n)
    (hb : ∀ k, b k ≤ n ↔ k ≤ K) (ha : ∀ k, a k ≤ n → k ≤ K + 1)
    (hab : ∀ k, 1 ≤ k → k ≤ K → a k ≤ b k) (han : a (K + 1) ≤ n → K + 1 ≤ n) (f : ℕ → ℤ) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ a k ≤ n), (-1 : ℤ) ^ k * f (n - a k)) +
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ b k ≤ n), (-1 : ℤ) ^ k * f (n - b k)) =
    (∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k * (f (n - a k) + f (n - b k))) -
      (if a (K + 1) ≤ n then (-1 : ℤ) ^ K * f (n - a (K + 1)) else 0) := by
  have hsub2 : (Finset.Icc 1 n).filter (fun k ↦ b k ≤ n) = Finset.Icc 1 K := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hb]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hKn⟩, h2⟩⟩
  have hsub1 : (Finset.Icc 1 n).filter (fun k ↦ a k ≤ n) =
      Finset.Icc 1 K ∪ (if a (K + 1) ≤ n then {K + 1} else ∅) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; constructor
    · rintro ⟨⟨hk1, _⟩, hl⟩; rcases eq_or_lt_of_le (ha k hl) with rfl | hlt
      · right; simp [hl]
      · left; exact ⟨hk1, Nat.lt_succ_iff.mp hlt⟩
    · rintro (⟨hk1, hkm⟩ | htail)
      · exact ⟨⟨hk1, hkm.trans hKn⟩, (hab k hk1 hkm).trans ((hb k).mpr hkm)⟩
      · split_ifs at htail with hc
        · rw [Finset.mem_singleton] at htail; subst htail; exact ⟨⟨by omega, han hc⟩, hc⟩
        · simp at htail
  have hdisj : Disjoint (Finset.Icc 1 K) (if a (K + 1) ≤ n then {K + 1} else ∅) := by
    rw [Finset.disjoint_right]; intro k hk; split_ifs at hk
    · rw [Finset.mem_singleton] at hk; rw [Finset.mem_Icc]; omega
    · simp at hk
  have hpair : (∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k * f (n - a k)) +
      ∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k * f (n - b k) =
      ∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k * (f (n - a k) + f (n - b k)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub1, hsub2, Finset.sum_union hdisj]; split_ifs with htail
  · rw [Finset.sum_singleton, add_assoc, add_comm ((-1 : ℤ) ^ (K + 1) * f (n - a (K + 1))),
      ← add_assoc, hpair, pow_succ, mul_neg_one]; ring
  · rw [Finset.sum_empty, add_zero, hpair, sub_zero]

/-! ### Eq. (6.1): Euler's Pentagonal Recurrence for `P(n)` -/

/-- Euler's pentagonal recurrence for `P(n)` in signed `partitionCountInt` form:
for every `n : ℕ`, `P(n) = δ_{n,0} - ∑_{k=1}^n (-1)^k (P(n - k(3k-1)/2) + P(n - k(3k+1)/2))`. -/
theorem card_partition_eq_euler_int (n : ℕ) :
    (Fintype.card n.Partition : ℤ) = (if n = 0 then 1 else 0) -
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        (partitionCountInt ((n : ℤ) - k * (3 * k - 1) / 2) +
         partitionCountInt ((n : ℤ) - k * (3 * k + 1) / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [Fintype.card_unique]
  have hsum := card_partition_eq_sum_pentagonal hn; simp only [hn.ne', ↓reduceIte, zero_sub] at *
  have hrewrite : ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        Int.negOnePow (k - 1) * (Fintype.card (n - pentagonal k).Partition : ℤ) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, if k = 0 then 0
        else -Int.negOnePow k * (partitionCountInt ((n : ℤ) - pentagonal k) : ℤ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (Int.negOnePow (k - 1) : ℤ) = -Int.negOnePow k := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]; push_cast; ring
    split_ifs with hc hk0 hk0
    · exact absurd hk0 hc.1
    · rw [hpow, show (n : ℤ) - pentagonal k = ((n - pentagonal k : ℕ) : ℤ) by omega,
        partitionCountInt_natCast]
    · simp
    · have hgt : (n : ℤ) - pentagonal k < 0 := by
        have : ¬ pentagonal k ≤ n := fun h ↦ hc ⟨hk0, h⟩
        omega
      rw [partitionCountInt_of_neg hgt, Nat.cast_zero, mul_zero]
  rw [hrewrite, sum_Icc_symm_split] at hsum; simp only [↓reduceIte, zero_add] at hsum
  have hpair : ∑ k ∈ Finset.Icc 1 n,
        ((if (k : ℤ) = 0 then 0 else -Int.negOnePow (k : ℤ) *
            (partitionCountInt ((n : ℤ) - pentagonal (k : ℤ)) : ℤ)) +
         (if -(k : ℤ) = 0 then 0 else -Int.negOnePow (-(k : ℤ)) *
            (partitionCountInt ((n : ℤ) - pentagonal (-(k : ℤ))) : ℤ))) =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        (partitionCountInt ((n : ℤ) - k * (3 * k - 1) / 2) +
         partitionCountInt ((n : ℤ) - k * (3 * k + 1) / 2)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have ⟨ha, hb⟩ := pentagonal_int_sub hk1
    simp only [show (k : ℤ) ≠ 0 by omega, show -(k : ℤ) ≠ 0 by omega, ↓reduceIte]
    rw [negOnePow_natCast, negOnePow_neg_natCast, pentagonal_natCast, pentagonal_neg_natCast,
      ha, hb]; ring
  rw [hsum, hpair]

/-- Filtered nonnegative `ℕ`-argument form of Euler's pentagonal recurrence:
separates the recurrence into filtered sums over `k(3k-1)/2 ≤ n` and `k(3k+1)/2 ≤ n`. -/
theorem card_partition_eq_euler_nat_filter (n : ℕ) :
    (Fintype.card n.Partition : ℤ) = (if n = 0 then 1 else 0) -
      ((∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k * (3 * k - 1) / 2 ≤ n),
          (-1 : ℤ) ^ k * (Fintype.card (n - k * (3 * k - 1) / 2).Partition : ℤ)) +
       ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k * (3 * k + 1) / 2 ≤ n),
         (-1 : ℤ) ^ k * (Fintype.card (n - k * (3 * k + 1) / 2).Partition : ℤ)) := by
  rw [card_partition_eq_euler_int n, ← sum_Icc_negOnePow_add_partitionCountInt]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have ⟨ha, hb⟩ := pentagonal_int_sub (Finset.mem_Icc.mp hk).1; rw [ha, hb]

/-- Sharp loop upper bound `⌊(√(24n + 1) - 1) / 6⌋` for Euler's pentagonal recurrence. -/
noncomputable def kmaxEuler (n : ℕ) : ℕ := ⌊(Real.sqrt (24 * n + 1) - 1) / 6⌋.toNat
/-- Definitional unfolding of `kmaxEuler`. -/
theorem kmaxEuler_def (n : ℕ) : kmaxEuler n = ⌊(Real.sqrt (24 * n + 1) - 1) / 6⌋.toNat := rfl
@[simp, grind =] theorem kmaxEuler_zero : kmaxEuler 0 = 0 := by rw [kmaxEuler_def]; norm_num
/-- Sharp bound characterization for the upper pentagonal branch `k(3k + 1)/2 ≤ n`. -/
theorem pentagonal_neg_le_iff_le_kmaxEuler (n k : ℕ) :
    k * (3 * k + 1) / 2 ≤ n ↔ k ≤ kmaxEuler n := by
  have h2 := two_mul_pentagonal_neg_natCast k; rw [pentagonal_neg_natCast] at h2
  have hsq : (2 * 3 * k + 1) ^ 2 = 12 * (k * (3 * k + 1)) + 1 := by ring
  simpa [kmaxEuler_def, show (2 : ℝ) * 3 = 6 by norm_num] using
    le_floor_toNat_sqrt_sub_div (a := 24) (b := 3) (c := k * (3 * k + 1) / 2)
      (by decide) k n (by rw [hsq]; omega)
/-- Any index `k` with `k(3k - 1)/2 ≤ n` satisfies `k ≤ kmaxEuler n + 1`. -/
theorem le_kmaxEuler_succ_of_pentagonal_le {n k : ℕ} (hk : k * (3 * k - 1) / 2 ≤ n) :
    k ≤ kmaxEuler n + 1 := by
  rcases k with _ | m; · exact Nat.zero_le _
  · have h2m := two_mul_pentagonal_neg_natCast m; rw [pentagonal_neg_natCast] at h2m
    have h2k := two_mul_pentagonal_natCast (m + 1); rw [pentagonal_natCast] at h2k
    have hdiff : (m + 1) * (3 * (m + 1) - 1) = m * (3 * m + 1) + (4 * m + 2) := by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring
    exact Nat.succ_le_succ ((pentagonal_neg_le_iff_le_kmaxEuler n m).mp (by omega))
/-- Real upper bound `(kmaxEuler n : ℝ) ≤ (√(24n + 1) - 1) / 6`. -/
theorem kmaxEuler_le_real (n : ℕ) : (kmaxEuler n : ℝ) ≤ (Real.sqrt (24 * n + 1) - 1) / 6 :=
  (le_floor_toNat_iff_of_nonneg
    (by linarith [sqrt_add_one_ge_one (a := 24) (by positivity) n]) _).mp le_rfl
/-- Linear upper bound `kmaxEuler n ≤ n`. -/
theorem kmaxEuler_le (n : ℕ) : kmaxEuler n ≤ n := by
  have h := (pentagonal_neg_le_iff_le_kmaxEuler n (kmaxEuler n)).mpr le_rfl
  have h2 := two_mul_pentagonal_neg_natCast (kmaxEuler n); rw [pentagonal_neg_natCast] at h2
  have hm : 2 * kmaxEuler n ≤ kmaxEuler n * (3 * kmaxEuler n + 1) := by
    rcases eq_or_ne (kmaxEuler n) 0 with h0 | _; · simp [h0]
    · rw [mul_comm (kmaxEuler n)]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Sharp square-root loop bound form of Euler's pentagonal recurrence, splitting into paired terms
for `1 ≤ k ≤ kmaxEuler n` plus the optional tail term at `k = kmaxEuler n + 1`. -/
theorem card_partition_eq_euler_kmax (n : ℕ) :
    (Fintype.card n.Partition : ℤ) = (if n = 0 then 1 else 0) -
      (∑ k ∈ Finset.Icc 1 (kmaxEuler n), (-1 : ℤ) ^ k *
        ((Fintype.card (n - k * (3 * k - 1) / 2).Partition : ℤ) +
         (Fintype.card (n - k * (3 * k + 1) / 2).Partition : ℤ))) +
      (let k := kmaxEuler n + 1
       if k * (3 * k - 1) / 2 ≤ n then
         (-1 : ℤ) ^ kmaxEuler n * (Fintype.card (n - k * (3 * k - 1) / 2).Partition : ℤ)
       else 0) := by
  rw [card_partition_eq_euler_nat_filter n, sum_Icc_filter_pair_kmax (n := n) (K := kmaxEuler n)
    (fun k ↦ k * (3 * k - 1) / 2) (fun k ↦ k * (3 * k + 1) / 2) (kmaxEuler_le n)
    (pentagonal_neg_le_iff_le_kmaxEuler n) (fun _ h ↦ le_kmaxEuler_succ_of_pentagonal_le h)
    (fun k _ _ ↦ Nat.div_le_div_right (Nat.mul_le_mul_left k (by omega)))
    (fun h ↦ by
      have h2 := two_mul_pentagonal_natCast (kmaxEuler n + 1); rw [pentagonal_natCast] at h2
      have hm : 2 * (kmaxEuler n + 1) ≤ (kmaxEuler n + 1) * (3 * (kmaxEuler n + 1) - 1) := by
        rw [mul_comm (kmaxEuler n + 1)]; exact Nat.mul_le_mul_right _ (by omega)
      omega) (fun m ↦ (Fintype.card m.Partition : ℤ))]; dsimp only; ring

/-! ### Eq. (6.2): Ewell's Recurrence for `P(n)` -/

/-- Generating-series identity for Ewell's recurrence for `P(n)`:
`φ(-X^2) * P(X) = ψ(X) * P(X^4)` in `ℤ⟦X⟧`. -/
theorem expand_two_rescale_neg_one_ramanujanPhi_mul_partitionSeries :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) *
        partitionSeries ℤ =
      PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ) := by
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  set P := PowerSeries.pentagonalSeries ℤ
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) P; set E4 := PowerSeries.expand 4 (NeZero.ne 4) P
  set Q := ∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * n + 2))
  have hphi := PowerSeries.expand_two_rescale_neg_one_ramanujanPhi_eq_tprod (R := ℤ)
  have hQE4 : Q * E4 = E2 := PowerSeries.tprod_one_sub_four_add_two_mul_expand_four
  have hPpsi : P * PowerSeries.ramanujanPsi ℤ = E2 ^ 2 :=
    PowerSeries.pentagonalSeries_mul_ramanujanPsi
  have hpartP : partitionSeries ℤ * P = 1 := partitionSeries_mul_pentagonalSeries ℤ
  have hpartE4 : PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ) * E4 = 1 := by
    dsimp only [E4]; rw [← map_mul, hpartP, map_one]
  have hmul : PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) * E4 =
      P * PowerSeries.ramanujanPsi ℤ := by
    rw [hphi, show (Q ^ 2 * E4) * E4 = (Q * E4) ^ 2 by ring, hQE4, ← hPpsi]
  calc PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) * partitionSeries ℤ
      = (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) * E4) *
          (partitionSeries ℤ * PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ)) := by
        rw [← mul_one (_ * partitionSeries ℤ), ← hpartE4]; ring
    _ = (partitionSeries ℤ * P) * (PowerSeries.ramanujanPsi ℤ *
          PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ)) := by rw [hmul]; ring
    _ = PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ) := by
        rw [hpartP, one_mul]

/-- Ewell's recurrence for `P(n)` in filtered nonnegative `ℕ`-argument form:
`P(n) = ∑_{k ≥ 0, k(k+1)/2 ≤ n, 4 ∣ n - k(k+1)/2} P((n - k(k+1)/2)/4)
- 2 ∑_{k ≥ 1, 2k^2 ≤ n} (-1)^k P(n - 2k^2)`. -/
theorem card_partition_eq_ewell (n : ℕ) :
    (Fintype.card n.Partition : ℤ) =
      (∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 ≤ n ∧ 4 ∣ (n - k * (k + 1) / 2) then
          (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ)
        else 0) -
      2 * ∑ k ∈ Finset.Icc 1 n,
        if 2 * k ^ 2 ≤ n then (-1 : ℤ) ^ k * (Fintype.card (n - 2 * k ^ 2).Partition : ℤ)
        else 0 := by
  have hcomm : partitionSeries ℤ * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) =
      PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ) * PowerSeries.ramanujanPsi ℤ := by
    rw [mul_comm, expand_two_rescale_neg_one_ramanujanPhi_mul_partitionSeries, mul_comm]
  have hcoeff := congrArg (PowerSeries.coeff n) hcomm
  rw [PowerSeries.coeff_mul_expand_two_rescale_neg_one_ramanujanPhi,
    PowerSeries.coeff_mul_ramanujanPsi] at hcoeff
  have hlhs_fin : (∑ᶠ k : ℤ, k.negOnePow • Int.extendZero
        (fun m ↦ PowerSeries.coeff m (partitionSeries ℤ)) ((n : ℤ) - 2 * k ^ 2)) =
      (Fintype.card n.Partition : ℤ) + 2 * ∑ k ∈ Finset.Icc 1 n,
        if 2 * k ^ 2 ≤ n then (-1 : ℤ) ^ k * (Fintype.card (n - 2 * k ^ 2).Partition : ℤ)
        else 0 := by
    have hvan : ∀ k : ℤ, (n : ℤ) < |k| → k.negOnePow • Int.extendZero
        (fun m ↦ PowerSeries.coeff m (partitionSeries ℤ)) ((n : ℤ) - 2 * k ^ 2) = 0 := by
      intro k hk; have hk2 : n + 1 ≤ k.natAbs := by rw [← Int.natCast_natAbs] at hk; omega
      have hk2sq : n + 1 ≤ k.natAbs ^ 2 := hk2.trans (Nat.le_self_pow two_ne_zero _)
      have hsq : (n : ℤ) < 2 * k ^ 2 := by
        rw [← Int.natAbs_sq k]; exact_mod_cast (by omega : n < 2 * k.natAbs ^ 2)
      rw [Int.extendZero_of_neg _ (by omega), smul_zero]
    rw [Int.finsum_eq_sum_Icc_symm hvan, sum_Icc_symm_split]
    simp only [coeff_partitionSeries, Int.negOnePow_zero, one_smul]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, negOnePow_natCast,
      negOnePow_neg_natCast, neg_sq, extendZero_card_partition]; simp only [Int.cast_id]
    by_cases hk : 2 * k ^ 2 ≤ n
    · simp only [hk, ↓reduceIte]
      rw [show (n : ℤ) - 2 * (k : ℤ) ^ 2 = ((n - 2 * k ^ 2 : ℕ) : ℤ) by zify [hk],
        partitionCountInt_natCast]; ring
    · have hgt : (n : ℤ) < 2 * (k : ℤ) ^ 2 := by exact_mod_cast not_le.mp hk
      simp only [hk, ↓reduceIte, partitionCountInt_of_neg (sub_neg.mpr hgt), Nat.cast_zero,
        mul_zero, add_zero]
  have hrhs_fin : (∑ᶠ k : ℕ, Int.extendZero
        (fun m ↦ PowerSeries.coeff m (PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ)))
        ((n : ℤ) - (k * (k + 1) / 2 : ℕ))) =
      ∑ k ∈ Finset.range (n + 1), if k * (k + 1) / 2 ≤ n ∧ 4 ∣ (n - k * (k + 1) / 2) then
        (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ) else 0 := by
    have hvan : ∀ k : ℕ, n + 1 ≤ k → Int.extendZero
        (fun m ↦ PowerSeries.coeff m (PowerSeries.expand 4 (NeZero.ne 4) (partitionSeries ℤ)))
        ((n : ℤ) - (k * (k + 1) / 2 : ℕ)) = 0 := fun k hk ↦ by
      have hle : k ≤ k * (k + 1) / 2 := by
        rcases k with _ | m; · omega
        · have := two_mul_tri_nat (m + 1)
          have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by
            rw [mul_comm (m + 1)]; exact Nat.mul_le_mul_right _ (by omega)
          omega
      rw [Int.extendZero_of_neg _ (by omega)]
    rw [Int.finsum_eq_sum_range hvan]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : k * (k + 1) / 2 ≤ n
    · rw [show (n : ℤ) - (k * (k + 1) / 2 : ℕ) = ((n - k * (k + 1) / 2 : ℕ) : ℤ) by omega,
        Int.extendZero_natCast]
      by_cases hdvd : 4 ∣ (n - k * (k + 1) / 2)
      · have ⟨q, hq⟩ := hdvd; simp only [hle, hq, Nat.dvd_mul_right, and_self, ↓reduceIte,
          show 4 * q / 4 = q by omega, PowerSeries.coeff_expand_mul, coeff_partitionSeries]
      · simp only [hle, hdvd, and_false, ↓reduceIte]
        exact PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hdvd
    · simp only [hle, false_and, ↓reduceIte]; exact Int.extendZero_of_neg _ (by omega)
  rw [hlhs_fin, hrhs_fin] at hcoeff; omega

/-- Ewell's recurrence for `P(n)` in signed `partitionCountInt` form,
using `4 ∣ (n : ℤ) - k(k+1)/2` directly. -/
theorem card_partition_eq_ewell_int (n : ℕ) :
    (Fintype.card n.Partition : ℤ) =
      (∑ k ∈ Finset.range (n + 1), if (4 : ℤ) ∣ (n : ℤ) - (k * (k + 1) / 2 : ℕ) then
          (partitionCountInt (((n : ℤ) - (k * (k + 1) / 2 : ℕ)) / 4) : ℤ) else 0) -
      2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ k * (partitionCountInt ((n : ℤ) - (2 * k ^ 2 : ℕ)) : ℤ) := by
  rw [card_partition_eq_ewell n]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hle : k * (k + 1) / 2 ≤ n
    · have hdvd_iff : ((4 : ℤ) ∣ (n : ℤ) - (k * (k + 1) / 2 : ℕ)) ↔ 4 ∣ (n - k * (k + 1) / 2) := by
        rw [show (n : ℤ) - (k * (k + 1) / 2 : ℕ) = ((n - k * (k + 1) / 2 : ℕ) : ℤ) by omega]
        exact Int.ofNat_dvd
      by_cases hdvd : 4 ∣ (n - k * (k + 1) / 2)
      · have ⟨q, hq⟩ := hdvd; simp only [hle, hdvd, and_self, ↓reduceIte, hdvd_iff.mpr hdvd]
        rw [show (n : ℤ) - (k * (k + 1) / 2 : ℕ) = 4 * (q : ℤ) by omega,
          Int.mul_ediv_cancel_left _ (by decide), show (n - k * (k + 1) / 2) / 4 = q by omega,
          partitionCountInt_natCast]
      · simp only [hle, hdvd, and_false, ↓reduceIte, mt hdvd_iff.mp hdvd]
    · simp only [hle, false_and, ↓reduceIte]
      split_ifs <;> [rw [partitionCountInt_of_neg (by omega), Nat.cast_zero]; rfl]
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with hk
    · rw [show (n : ℤ) - (2 * k ^ 2 : ℕ) = ((n - 2 * k ^ 2 : ℕ) : ℤ) by omega,
        partitionCountInt_natCast]
    · rw [partitionCountInt_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Sharp triangular loop upper bound `⌊(√(8n + 1) - 1) / 2⌋` for Ewell's `P(n)` recurrence. -/
noncomputable def kmaxEwellTri (n : ℕ) : ℕ := ⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋.toNat
/-- Definitional unfolding of `kmaxEwellTri`. -/
theorem kmaxEwellTri_def (n : ℕ) :
    kmaxEwellTri n = ⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋.toNat := rfl
@[simp, grind =] theorem kmaxEwellTri_zero : kmaxEwellTri 0 = 0 := by
  rw [kmaxEwellTri_def]; norm_num
/-- Sharp triangular bound equivalence: `k(k + 1)/2 ≤ n ↔ k ≤ kmaxEwellTri n`. -/
theorem tri_le_iff_le_kmaxEwellTri (n k : ℕ) :
    k * (k + 1) / 2 ≤ n ↔ k ≤ kmaxEwellTri n := by
  have h2 := two_mul_tri_nat k; have hsq : (2 * 1 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  simpa [kmaxEwellTri_def] using le_floor_toNat_sqrt_sub_div (a := 8) (b := 1)
    (c := k * (k + 1) / 2) (by decide) k n (by rw [hsq]; omega)
/-- Real upper bound `(kmaxEwellTri n : ℝ) ≤ (√(8n + 1) - 1) / 2`. -/
theorem kmaxEwellTri_le_real (n : ℕ) :
    (kmaxEwellTri n : ℝ) ≤ (Real.sqrt (8 * n + 1) - 1) / 2 :=
  (le_floor_toNat_iff_of_nonneg
    (by linarith [sqrt_add_one_ge_one (a := 8) (by positivity) n]) _).mp le_rfl
/-- Linear upper bound `kmaxEwellTri n ≤ n`. -/
theorem kmaxEwellTri_le (n : ℕ) : kmaxEwellTri n ≤ n := by
  have h := (tri_le_iff_le_kmaxEwellTri n (kmaxEwellTri n)).mpr le_rfl
  have h2 := two_mul_tri_nat (kmaxEwellTri n)
  have hm : 2 * kmaxEwellTri n ≤ kmaxEwellTri n * (kmaxEwellTri n + 1) := by
    rcases eq_or_ne (kmaxEwellTri n) 0 with h0 | _; · simp [h0]
    · rw [mul_comm (kmaxEwellTri n)]; exact Nat.mul_le_mul_right _ (by omega)
  omega
/-- Sharp double-square loop upper bound `⌊√(n / 2)⌋` for Ewell's `P(n)` recurrence. -/
noncomputable def kmaxEwellSq (n : ℕ) : ℕ := ⌊Real.sqrt ((n : ℝ) / 2)⌋.toNat
/-- Definitional unfolding of `kmaxEwellSq`. -/
theorem kmaxEwellSq_def (n : ℕ) : kmaxEwellSq n = ⌊Real.sqrt ((n : ℝ) / 2)⌋.toNat := rfl
@[simp, grind =] theorem kmaxEwellSq_zero : kmaxEwellSq 0 = 0 := by rw [kmaxEwellSq_def]; norm_num
/-- Sharp double-square bound equivalence: `2k^2 ≤ n ↔ k ≤ kmaxEwellSq n`. -/
theorem two_mul_sq_le_iff_le_kmaxEwellSq (n k : ℕ) : 2 * k ^ 2 ≤ n ↔ k ≤ kmaxEwellSq n := by
  rw [kmaxEwellSq_def, le_floor_toNat_iff_of_nonneg (Real.sqrt_nonneg _)]
  have hreal : 2 * k ^ 2 ≤ n ↔ (k : ℝ) ^ 2 ≤ (n : ℝ) / 2 := by
    have hcast : (2 * (k : ℝ) ^ 2 ≤ n) ↔ 2 * k ^ 2 ≤ n := by exact_mod_cast Iff.rfl
    rw [← hcast]; constructor <;> intro h <;> linarith
  rw [hreal, ← Real.le_sqrt (Nat.cast_nonneg k) (by positivity)]
/-- Real upper bound `(kmaxEwellSq n : ℝ) ≤ √(n / 2)`. -/
theorem kmaxEwellSq_le_real (n : ℕ) : (kmaxEwellSq n : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) :=
  (le_floor_toNat_iff_of_nonneg (Real.sqrt_nonneg _) _).mp le_rfl
/-- Linear upper bound `kmaxEwellSq n ≤ n`. -/
theorem kmaxEwellSq_le (n : ℕ) : kmaxEwellSq n ≤ n := by
  have h := (two_mul_sq_le_iff_le_kmaxEwellSq n (kmaxEwellSq n)).mpr le_rfl
  have hm := Nat.le_self_pow two_ne_zero (kmaxEwellSq n); omega

/-- Sharp square-root loop bound form of Ewell's recurrence for `P(n)`,
summing over `Finset.range (kmaxEwellTri n + 1)` and `Finset.Icc 1 (kmaxEwellSq n)`. -/
theorem card_partition_eq_ewell_kmax (n : ℕ) :
    (Fintype.card n.Partition : ℤ) =
      (∑ k ∈ Finset.range (kmaxEwellTri n + 1), if 4 ∣ (n - k * (k + 1) / 2) then
          (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ) else 0) -
      2 * ∑ k ∈ Finset.Icc 1 (kmaxEwellSq n),
        (-1 : ℤ) ^ k * (Fintype.card (n - 2 * k ^ 2).Partition : ℤ) := by
  rw [card_partition_eq_ewell n]; congr 1
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (kmaxEwellTri_le n)))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(tri_le_iff_le_kmaxEwellTri n k).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot; have hk_gt : ¬ k * (k + 1) / 2 ≤ n := by
        rw [tri_le_iff_le_kmaxEwellTri]
        exact fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hk_gt]
  · congr 1; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (kmaxEwellSq_le n))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(two_mul_sq_le_iff_le_kmaxEwellSq n k).mpr (Finset.mem_Icc.mp hk).2]
    · intro k hk hnot; have hk_gt : ¬ 2 * k ^ 2 ≤ n := by
        rw [two_mul_sq_le_iff_le_kmaxEwellSq]
        exact fun h ↦ hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, h⟩)
      simp [hk_gt]

/-! ### Eq. (6.3): Mod-4 Triangular Pattern and Step Increments -/

/-- The mod-`4` periodicity of triangular numbers:
`k(k + 1)/2 mod 4` repeats with period `8` as `[0, 1, 3, 2, 2, 3, 1, 0]`. -/
theorem tri_mod_four (k : ℕ) : (k * (k + 1) / 2) % 4 = #[0, 1, 3, 2, 2, 3, 1, 0][k % 8]! := by
  have h2 := two_mul_tri_nat k; have h2r := two_mul_tri_nat (k % 8)
  have hkr : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  have hmul : k * (k + 1) =
      2 * (4 * (8 * (k / 8) ^ 2 + 2 * (k / 8) * (k % 8) + k / 8)) + (k % 8) * (k % 8 + 1) := by
    conv_lhs => rw [hkr]
    ring
  have htri : k * (k + 1) / 2 =
      4 * (8 * (k / 8) ^ 2 + 2 * (k / 8) * (k % 8) + k / 8) + (k % 8) * (k % 8 + 1) / 2 := by
    omega
  rw [htri, Nat.mul_add_mod]
  have hm : ∀ m : Fin 8, (m.1 * (m.1 + 1) / 2) % 4 = #[0, 1, 3, 2, 2, 3, 1, 0][m.1]! := by decide
  exact hm ⟨k % 8, Nat.mod_lt k (by decide)⟩
/-- Divisibility characterization of `(n - k(k+1)/2) % 4 = 0` when `k(k+1)/2 ≤ n`. -/
theorem sub_tri_mod_four_eq_zero_iff {n k : ℕ} (hk : k * (k + 1) / 2 ≤ n) :
    ((n - k * (k + 1) / 2 : ℕ) : ℤ) % 4 = 0 ↔ n % 4 = (k * (k + 1) / 2) % 4 := by omega
/-- Natural-number divisibility characterization `4 ∣ n - k(k+1)/2` when `k(k+1)/2 ≤ n`. -/
theorem dvd_sub_tri_iff_mod_four_eq {n k : ℕ} (hk : k * (k + 1) / 2 ≤ n) :
    4 ∣ (n - k * (k + 1) / 2) ↔ n % 4 = (k * (k + 1) / 2) % 4 := by omega
/-- Triangular-number difference identity over step `8`:
`(k + 8)(k + 9)/2 - k(k + 1)/2 = 8k + 36` for all `k : ℕ`. -/
theorem tri_add_eight_sub_tri (k : ℕ) : (k + 8) * (k + 9) / 2 - k * (k + 1) / 2 = 8 * k + 36 := by
  have h1 := two_mul_tri_nat k; have h2 := two_mul_tri_nat (k + 8)
  have hmul : (k + 8) * (k + 9) = k * (k + 1) + 2 * (8 * k + 36) := by ring
  omega
/-- Step-decrement identity for Ewell's recurrence along mod-`8` progressions:
`(T(k₀ + 8(t + 1)) - T(k₀ + 8t)) / 4 = 2k₀ + 16t + 9`. -/
theorem tri_add_eight_step_div_four (k₀ t : ℕ) :
    ((k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) / 2 -
      (k₀ + 8 * t) * (k₀ + 8 * t + 1) / 2) / 4 = 2 * k₀ + 16 * t + 9 := by
  have h := tri_add_eight_sub_tri (k₀ + 8 * t)
  rw [show k₀ + 8 * t + 8 = k₀ + 8 * (t + 1) by omega,
    show k₀ + 8 * t + 9 = k₀ + 8 * (t + 1) + 1 by omega] at h; omega
/-- Argument decrement identity in Ewell's split loop: when `n % 4 = (k₀(k₀+1)/2) % 4`,
`(n - T(k₀ + 8t)) / 4` decreases by `2k₀ + 16t + 9` on each `t ↦ t + 1` step. -/
theorem ewell_arg_sub_step {n k₀ t : ℕ} (hmod : n % 4 = (k₀ * (k₀ + 1) / 2) % 4)
    (hle : (k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) / 2 ≤ n) :
    (n - (k₀ + 8 * t) * (k₀ + 8 * t + 1) / 2) / 4 -
      (n - (k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) / 2) / 4 = 2 * k₀ + 16 * t + 9 := by
  have hstep := tri_add_eight_sub_tri (k₀ + 8 * t)
  rw [show k₀ + 8 * t + 8 = k₀ + 8 * (t + 1) by omega,
    show k₀ + 8 * t + 9 = k₀ + 8 * (t + 1) + 1 by omega] at hstep
  have hmod_step : ((k₀ + 8 * t) * (k₀ + 8 * t + 1) / 2) % 4 = (k₀ * (k₀ + 1) / 2) % 4 := by
    rw [tri_mod_four, tri_mod_four, Nat.add_mul_mod_self_left]
  omega
/-- Starting mod-`8` residues `(k₁, k₂)` for `n % 4 = r`:
`(0, 7)` for `r = 0`, `(1, 6)` for `r = 1`, `(3, 4)` for `r = 2`, `(2, 5)` for `r = 3`. -/
def ewellStartPair (r : Fin 4) : ℕ × ℕ :=
  match r with | 0 => (0, 7) | 1 => (1, 6) | 2 => (3, 4) | 3 => (2, 5)
/-- Definitional characterization of `ewellStartPair`. -/
theorem ewellStartPair_def (r : Fin 4) :
    ewellStartPair r = match r with | 0 => (0, 7) | 1 => (1, 6) | 2 => (3, 4) | 3 => (2, 5) := rfl
@[simp, grind =] theorem ewellStartPair_zero : ewellStartPair 0 = (0, 7) := rfl
@[simp, grind =] theorem ewellStartPair_one : ewellStartPair 1 = (1, 6) := rfl
@[simp, grind =] theorem ewellStartPair_two : ewellStartPair 2 = (3, 4) := rfl
@[simp, grind =] theorem ewellStartPair_three : ewellStartPair 3 = (2, 5) := rfl
private lemma ewellStartPair_bounds (r : Fin 4) :
    (ewellStartPair r).1 < (ewellStartPair r).2 ∧ (ewellStartPair r).2 < 8 := by
  fin_cases r <;> decide
/-- `k(k + 1)/2 % 4 = r` holds iff `k % 8` is one of the two residues in `ewellStartPair r`. -/
theorem tri_mod_four_eq_iff_mod_eight (r : Fin 4) (k : ℕ) :
    (k * (k + 1) / 2) % 4 = r.1 ↔
      k % 8 = (ewellStartPair r).1 ∨ k % 8 = (ewellStartPair r).2 := by
  rw [tri_mod_four]
  have hm : ∀ (r : Fin 4) (m : Fin 8), (#[0, 1, 3, 2, 2, 3, 1, 0][m.1]! = r.1) ↔
      m.1 = (ewellStartPair r).1 ∨ m.1 = (ewellStartPair r).2 := by decide
  exact hm r ⟨k % 8, Nat.mod_lt k (by decide)⟩
/-- Difference between the second and first step decrements in Ewell's split loop:
`(2k₂ + 16t + 9) - (2k₁ + 16t + 9) = 2(k₂ - k₁)`. -/
theorem ewell_decrement_diff (r : Fin 4) (t : ℕ) :
    (2 * (ewellStartPair r).2 + 16 * t + 9) - (2 * (ewellStartPair r).1 + 16 * t + 9) =
      2 * ((ewellStartPair r).2 - (ewellStartPair r).1) := by
  have hb := (ewellStartPair_bounds r).1; omega

/-- Splitting the triangular sum in Ewell's `P(n)` recurrence into the two `8`-step progressions
`k₁ + 8t` and `k₂ + 8t` given by `ewellStartPair ⟨n % 4, _⟩`. -/
theorem sum_ewell_tri_eq_split (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      if k * (k + 1) / 2 ≤ n ∧ 4 ∣ (n - k * (k + 1) / 2) then
        (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ)
      else 0) =
    (let p := ewellStartPair ⟨n % 4, Nat.mod_lt n (by decide)⟩
     (∑ t ∈ (Finset.range (n + 1)).filter
         (fun t ↦ (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2 ≤ n),
       (Fintype.card ((n - (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2) / 4).Partition : ℤ)) +
     (∑ t ∈ (Finset.range (n + 1)).filter
         (fun t ↦ (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2 ≤ n),
       (Fintype.card ((n - (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2) / 4).Partition : ℤ))) := by
  dsimp only; set r : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩; set p := ewellStartPair r
  have hp_lt : p.1 < p.2 := (ewellStartPair_bounds r).1
  have hp2_lt : p.2 < 8 := (ewellStartPair_bounds r).2; have hp1_lt : p.1 < 8 := hp_lt.trans hp2_lt
  rw [(Finset.sum_filter (fun k ↦ k * (k + 1) / 2 ≤ n ∧ 4 ∣ (n - k * (k + 1) / 2))
    (fun k ↦ (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ))).symm]
  set S := (Finset.range (n + 1)).filter
    (fun k ↦ k * (k + 1) / 2 ≤ n ∧ 4 ∣ (n - k * (k + 1) / 2))
  set S₁ := (Finset.range (n + 1)).filter (fun t ↦ (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2 ≤ n)
  set S₂ := (Finset.range (n + 1)).filter (fun t ↦ (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2 ≤ n)
  have hm (a t : ℕ) (ha : a < 8) (ht_le : (a + 8 * t) * (a + 8 * t + 1) / 2 ≤ n)
      (hor : a = (ewellStartPair r).1 ∨ a = (ewellStartPair r).2) :
      a + 8 * t < n + 1 ∧ (a + 8 * t) * (a + 8 * t + 1) / 2 ≤ n ∧
        4 ∣ n - (a + 8 * t) * (a + 8 * t + 1) / 2 := by
    have h2 := two_mul_tri_nat (a + 8 * t)
    have hlin : a + 8 * t ≤ (a + 8 * t) * (a + 8 * t + 1) / 2 := by
      rcases eq_or_ne (a + 8 * t) 0 with h0 | _; · omega
      · have hmul : 2 * (a + 8 * t) ≤ (a + 8 * t) * (a + 8 * t + 1) := by
          rw [mul_comm (a + 8 * t)]; exact Nat.mul_le_mul_right _ (by omega)
        omega
    have hmod : ((a + 8 * t) * (a + 8 * t + 1) / 2) % 4 = n % 4 := by
      change _ = r.1; rw [tri_mod_four_eq_iff_mod_eight, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha]; exact hor
    exact ⟨by omega, ht_le, (dvd_sub_tri_iff_mod_four_eq ht_le).mpr hmod.symm⟩
  have hS_eq : S = S₁.image (fun t ↦ p.1 + 8 * t) ∪ S₂.image (fun t ↦ p.2 + 8 * t) := by
    ext k; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]; constructor
    · rintro ⟨hk_rg, hk_le, hk_dvd⟩; have hk_div : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
      have hmod : (k * (k + 1) / 2) % 4 = r.1 :=
        ((dvd_sub_tri_iff_mod_four_eq hk_le).mp hk_dvd).symm
      rw [tri_mod_four_eq_iff_mod_eight r k] at hmod
      have hdiv_le : k / 8 < n + 1 := Nat.lt_succ_of_le ((Nat.div_le_self k 8).trans (by omega))
      rcases hmod with h1 | h2
      · rw [show (ewellStartPair r).1 = p.1 from rfl] at h1
        left; exact ⟨k / 8, ⟨hdiv_le, by rwa [show p.1 + 8 * (k / 8) = k by omega]⟩, by omega⟩
      · rw [show (ewellStartPair r).2 = p.2 from rfl] at h2
        right; exact ⟨k / 8, ⟨hdiv_le, by rwa [show p.2 + 8 * (k / 8) = k by omega]⟩, by omega⟩
    · rintro (⟨t, ⟨_, ht_le⟩, rfl⟩ | ⟨t, ⟨_, ht_le⟩, rfl⟩)
      · exact hm p.1 t hp1_lt ht_le (Or.inl rfl)
      · exact hm p.2 t hp2_lt ht_le (Or.inr rfl)
  have hdisj : Disjoint (S₁.image (fun t ↦ p.1 + 8 * t)) (S₂.image (fun t ↦ p.2 + 8 * t)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2; omega
  rw [hS_eq, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Split mod-`8` progression form of Ewell's recurrence for `P(n)`, replacing the triangular
sum in `card_partition_eq_ewell` by the two progressions determined by `ewellStartPair`. -/
theorem card_partition_eq_ewell_split (n : ℕ) :
    (Fintype.card n.Partition : ℤ) =
      (let p := ewellStartPair ⟨n % 4, Nat.mod_lt n (by decide)⟩
       (∑ t ∈ (Finset.range (n + 1)).filter
           (fun t ↦ (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2 ≤ n),
         (Fintype.card ((n - (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2) / 4).Partition : ℤ)) +
       (∑ t ∈ (Finset.range (n + 1)).filter
           (fun t ↦ (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2 ≤ n),
         (Fintype.card ((n - (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2) / 4).Partition : ℤ))) -
      2 * ∑ k ∈ Finset.Icc 1 (kmaxEwellSq n),
        (-1 : ℤ) ^ k * (Fintype.card (n - 2 * k ^ 2).Partition : ℤ) := by
  rw [card_partition_eq_ewell n, sum_ewell_tri_eq_split n]
  congr 2; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (kmaxEwellSq_le n))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [(two_mul_sq_le_iff_le_kmaxEwellSq n k).mpr (Finset.mem_Icc.mp hk).2]
  · intro k hk hnot; have hk_gt : ¬ 2 * k ^ 2 ≤ n := by
      rw [two_mul_sq_le_iff_le_kmaxEwellSq]
      exact fun h ↦ hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, h⟩)
    simp [hk_gt]

/-! ### Eq. (6.4): Ewell's Recurrence for `Q(n)` -/

/-- Generating-series identity for Ewell's `Q(n)` recurrence over any commutative ring `R`:
`distinctsSeries R = partitionSeries R * expand 2 (pentagonalSeries R)`. -/
theorem distinctsSeries_eq_partitionSeries_mul_expand_two_pentagonalSeries
    (R : Type*) [CommRing R] :
    distinctsSeries R =
      partitionSeries R * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) := by
  calc distinctsSeries R
      = (distinctsSeries R * PowerSeries.pentagonalSeries R) * partitionSeries R := by
        rw [mul_assoc, pentagonalSeries_mul_partitionSeries, mul_one]
    _ = partitionSeries R *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) := by
        rw [distinctsSeries_mul_pentagonalSeries, mul_comm]

/-- Ewell's recurrence for `Q(n)` in signed `partitionCountInt` form:
for every `n : ℕ`, `Q(n) = P(n) + ∑_{k=1}^n (-1)^k (P(n - k(3k-1)) + P(n - k(3k+1)))`. -/
theorem card_distincts_eq_ewell_int (n : ℕ) :
    (#(distincts n) : ℤ) = (Fintype.card n.Partition : ℤ) +
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        (partitionCountInt ((n : ℤ) - k * (3 * k - 1)) +
         partitionCountInt ((n : ℤ) - k * (3 * k + 1))) := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (distinctsSeries_eq_partitionSeries_mul_expand_two_pentagonalSeries ℤ)
  rw [coeff_distinctsSeries, PowerSeries.coeff_mul_expand_two_pentagonalSeries] at hcoeff
  have hvan : ∀ k : ℤ, (n : ℤ) < |k| →
      k.negOnePow • Int.extendZero (fun m ↦ PowerSeries.coeff m (partitionSeries ℤ))
        ((n : ℤ) - 2 * pentagonal k) = 0 := fun k hk ↦ by
    have hlt : n < pentagonal k := by
      by_contra! hle; have hle' := natAbs_le_of_pentagonal_le hle
      rw [← Int.natCast_natAbs] at hk; omega
    have hlt2 : (n : ℤ) < 2 * (pentagonal k : ℤ) := by omega
    rw [Int.extendZero_of_neg _ (by omega), smul_zero]
  rw [Int.finsum_eq_sum_Icc_symm hvan, sum_Icc_symm_split] at hcoeff
  have h0 : (pentagonal 0 : ℤ) = 0 := by simp [pentagonal_def]
  simp only [h0, mul_zero, coeff_partitionSeries, Int.negOnePow_zero, one_smul] at hcoeff
  rw [hcoeff]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, negOnePow_natCast,
    negOnePow_neg_natCast, extendZero_card_partition, extendZero_card_partition]
  simp only [Int.cast_id]
  have h2a : (2 : ℤ) * (pentagonal (k : ℤ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
    rw [show (2 : ℤ) * (pentagonal (k : ℤ) : ℤ) = ((k * (3 * k - 1) : ℕ) : ℤ) by
      exact_mod_cast two_mul_pentagonal_natCast k, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; rfl
  have h2b : (2 : ℤ) * (pentagonal (-(k : ℤ)) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) := by
    exact_mod_cast two_mul_pentagonal_neg_natCast k
  rw [h2a, h2b]; ring

/-- Filtered nonnegative `ℕ`-argument form of Ewell's recurrence for `Q(n)`,
separating the sum into `k(3k - 1) ≤ n` and `k(3k + 1) ≤ n`. -/
theorem card_distincts_eq_ewell_nat_filter (n : ℕ) :
    (#(distincts n) : ℤ) = (Fintype.card n.Partition : ℤ) +
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k * (3 * k - 1) ≤ n),
          (-1 : ℤ) ^ k * (Fintype.card (n - k * (3 * k - 1)).Partition : ℤ)) +
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k * (3 * k + 1) ≤ n),
        (-1 : ℤ) ^ k * (Fintype.card (n - k * (3 * k + 1)).Partition : ℤ) := by
  rw [card_distincts_eq_ewell_int n, add_assoc]
  congr 1; rw [← sum_Icc_negOnePow_add_partitionCountInt n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ha : ((k * (3 * k - 1) : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
  have hb : ((k * (3 * k + 1) : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) := by push_cast; rfl
  rw [ha, hb]

/-- Sharp loop upper bound `⌊(√(12n + 1) - 1) / 6⌋` for Ewell's `Q(n)` recurrence. -/
noncomputable def kmaxEwellQ (n : ℕ) : ℕ := ⌊(Real.sqrt (12 * n + 1) - 1) / 6⌋.toNat
/-- Definitional unfolding of `kmaxEwellQ`. -/
theorem kmaxEwellQ_def (n : ℕ) : kmaxEwellQ n = ⌊(Real.sqrt (12 * n + 1) - 1) / 6⌋.toNat := rfl
@[simp, grind =] theorem kmaxEwellQ_zero : kmaxEwellQ 0 = 0 := by rw [kmaxEwellQ_def]; norm_num
/-- Sharp bound characterization for `2 * pentagonal (-k) = k(3k + 1) ≤ n`. -/
theorem two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ (n k : ℕ) :
    k * (3 * k + 1) ≤ n ↔ k ≤ kmaxEwellQ n := by
  have hsq : (2 * 3 * k + 1) ^ 2 = 12 * (k * (3 * k + 1)) + 1 := by ring
  simpa [kmaxEwellQ_def, show (2 : ℝ) * 3 = 6 by norm_num] using
    le_floor_toNat_sqrt_sub_div (a := 12) (b := 3) (c := k * (3 * k + 1))
      (by decide) k n (by rw [hsq]; omega)
/-- Any index `k` with `k(3k - 1) ≤ n` satisfies `k ≤ kmaxEwellQ n + 1`. -/
theorem le_kmaxEwellQ_succ_of_two_mul_pentagonal_le {n k : ℕ} (hk : k * (3 * k - 1) ≤ n) :
    k ≤ kmaxEwellQ n + 1 := by
  rcases k with _ | m; · exact Nat.zero_le _
  · have hdiff : (m + 1) * (3 * (m + 1) - 1) = m * (3 * m + 1) + (4 * m + 2) := by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring
    exact Nat.succ_le_succ ((two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ n m).mp (by omega))
/-- Real upper bound `(kmaxEwellQ n : ℝ) ≤ (√(12n + 1) - 1) / 6`. -/
theorem kmaxEwellQ_le_real (n : ℕ) : (kmaxEwellQ n : ℝ) ≤ (Real.sqrt (12 * n + 1) - 1) / 6 :=
  (le_floor_toNat_iff_of_nonneg
    (by linarith [sqrt_add_one_ge_one (a := 12) (by positivity) n]) _).mp le_rfl
/-- Linear upper bound `kmaxEwellQ n ≤ n`. -/
theorem kmaxEwellQ_le (n : ℕ) : kmaxEwellQ n ≤ n := by
  have h := (two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ n (kmaxEwellQ n)).mpr le_rfl
  have hm : kmaxEwellQ n ≤ kmaxEwellQ n * (3 * kmaxEwellQ n + 1) := by
    rw [mul_comm (kmaxEwellQ n)]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Sharp square-root loop bound form of Ewell's recurrence for `Q(n)`, splitting into
paired terms for `1 ≤ k ≤ kmaxEwellQ n` plus the optional tail term at `k = kmaxEwellQ n + 1`. -/
theorem card_distincts_eq_ewell_kmax (n : ℕ) :
    (#(distincts n) : ℤ) = (Fintype.card n.Partition : ℤ) +
      (∑ k ∈ Finset.Icc 1 (kmaxEwellQ n), (-1 : ℤ) ^ k *
        ((Fintype.card (n - k * (3 * k - 1)).Partition : ℤ) +
         (Fintype.card (n - k * (3 * k + 1)).Partition : ℤ))) -
      (let k := kmaxEwellQ n + 1
       if k * (3 * k - 1) ≤ n then
         (-1 : ℤ) ^ kmaxEwellQ n * (Fintype.card (n - k * (3 * k - 1)).Partition : ℤ)
       else 0) := by
  rw [card_distincts_eq_ewell_nat_filter n, add_assoc]
  rw [sum_Icc_filter_pair_kmax (n := n) (K := kmaxEwellQ n)
    (fun k ↦ k * (3 * k - 1)) (fun k ↦ k * (3 * k + 1)) (kmaxEwellQ_le n)
    (two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ n)
    (fun _ h ↦ le_kmaxEwellQ_succ_of_two_mul_pentagonal_le h)
    (fun k _ _ ↦ Nat.mul_le_mul_left k (by omega))
    (fun h ↦ by
      have hm : kmaxEwellQ n + 1 ≤ (kmaxEwellQ n + 1) * (3 * (kmaxEwellQ n + 1) - 1) := by
        rw [mul_comm (kmaxEwellQ n + 1)]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega) (fun m ↦ (Fintype.card m.Partition : ℤ))]; dsimp only; ring

/-! ### Eqs. (6.5)–(6.6): Merca's Recurrence for `Q(n)` -/

/-- Zero-extension of the distinct-parts partition count `n ↦ #(distincts n)` to `ℤ`. -/
def distinctsCountInt (n : ℤ) : ℕ := Int.extendZero (fun k ↦ #(distincts k)) n
theorem distinctsCountInt_def (n : ℤ) :
    distinctsCountInt n = Int.extendZero (fun k ↦ #(distincts k)) n := rfl
@[simp, grind =] theorem distinctsCountInt_natCast (n : ℕ) :
    distinctsCountInt n = #(distincts n) := Int.extendZero_natCast _ n
@[simp, grind =] theorem distinctsCountInt_of_neg {n : ℤ} (hn : n < 0) :
    distinctsCountInt n = 0 := Int.extendZero_of_neg _ hn
theorem distinctsCountInt_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    distinctsCountInt n = #(distincts n.toNat) := Int.extendZero_of_nonneg _ hn
private lemma extendZero_card_distincts (z : ℤ) :
    Int.extendZero (fun m ↦ ((distincts m).card : ℤ)) z = (distinctsCountInt z : ℤ) :=
  (Int.natCast_extendZero _ z).symm
/-- Generalized pentagonal numbers `k ↦ pentagonal k` are injective on `ℤ`. -/
theorem pentagonal_injective : Function.Injective pentagonal := fun k₁ k₂ h ↦ by
  have hsq (k : ℤ) : 24 * (pentagonal k : ℤ) + 1 = (6 * k - 1) ^ 2 := by
    have hpoly : (6 * k - 1) ^ 2 = 12 * (k * (3 * k - 1)) + 1 := by ring
    linarith [hpoly, two_mul_natCast_pentagonal k]
  have heq : (6 * k₁ - 1) ^ 2 = (6 * k₂ - 1) ^ 2 := by rw [← hsq k₁, ← hsq k₂, h]
  have hfac : (6 * k₁ - 1 - (6 * k₂ - 1)) * (6 * k₁ - 1 + (6 * k₂ - 1)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega

/-- Generalized pentagonal indicator `s(n)` from Merca's recurrence for `Q(n)`:
`mercaS n = 1` when `n` is a generalized pentagonal number, and `0` otherwise. -/
def mercaS (n : ℕ) : ℕ :=
  let s := Nat.sqrt (24 * n + 1)
  if s ^ 2 = 24 * n + 1 ∧ ((s + 1) % 6 = 0 ∨ (s - 1) % 6 = 0) then 1 else 0
theorem mercaS_def (n : ℕ) :
    mercaS n = let s := Nat.sqrt (24 * n + 1)
      if s ^ 2 = 24 * n + 1 ∧ ((s + 1) % 6 = 0 ∨ (s - 1) % 6 = 0) then 1 else 0 := rfl
@[simp] theorem mercaS_zero : mercaS 0 = 1 := by decide
/-- `mercaS n` takes values in `{0, 1}`. -/
theorem mercaS_le_one (n : ℕ) : mercaS n ≤ 1 := by
  rw [mercaS_def]; dsimp only; split_ifs <;> omega

/-- `mercaS n = 1` holds iff `n` is a generalized pentagonal number `pentagonal k`. -/
theorem mercaS_eq_one_iff_pentagonal (n : ℕ) : mercaS n = 1 ↔ ∃ k : ℤ, pentagonal k = n := by
  constructor
  · intro hn; rw [mercaS_def] at hn; dsimp only at hn; set s := Nat.sqrt (24 * n + 1)
    have hc : s ^ 2 = 24 * n + 1 ∧ ((s + 1) % 6 = 0 ∨ (s - 1) % 6 = 0) := by
      by_contra hnc; simp [hnc] at hn
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hc; omega
    have h1 : (s : ℤ) ^ 2 = 24 * (n : ℤ) + 1 := by exact_mod_cast hc.1
    rcases hc.2 with hm | hm
    · set m := (s + 1) / 6; rw [show (s : ℤ) = 6 * (m : ℤ) - 1 by omega] at h1
      have hpoly : (6 * (m : ℤ) - 1) ^ 2 = 12 * ((m : ℤ) * (3 * (m : ℤ) - 1)) + 1 := by ring
      exact ⟨(m : ℤ), by exact_mod_cast
        (by linarith [two_mul_natCast_pentagonal (m : ℤ)] : (pentagonal (m : ℤ) : ℤ) = n)⟩
    · set m := (s - 1) / 6; rw [show (s : ℤ) = 6 * (m : ℤ) + 1 by omega] at h1
      have hpoly : (6 * (m : ℤ) + 1) ^ 2 = 12 * ((m : ℤ) * (3 * (m : ℤ) + 1)) + 1 := by ring
      exact ⟨-(m : ℤ), by exact_mod_cast
        (by linarith [two_mul_natCast_pentagonal_neg (m : ℤ)] : (pentagonal (-(m : ℤ)) : ℤ) = n)⟩
  · rintro ⟨k, rfl⟩; set a : ℕ := (6 * k - 1).natAbs
    have ha2 : (a : ℤ) ^ 2 = (6 * k - 1) ^ 2 := by exact_mod_cast Int.natAbs_sq (6 * k - 1)
    have ha_sq : a ^ 2 = 24 * pentagonal k + 1 := by
      have hpoly : (6 * k - 1) ^ 2 = 12 * (k * (3 * k - 1)) + 1 := by ring
      exact_mod_cast show (a : ℤ) ^ 2 = 24 * (pentagonal k : ℤ) + 1 by
        rw [ha2, hpoly, ← two_mul_natCast_pentagonal k]; ring
    have hsqrt : Nat.sqrt (24 * pentagonal k + 1) = a := by
      have hle : a ≤ Nat.sqrt (24 * pentagonal k + 1) := Nat.le_sqrt.mpr (by rw [← ha_sq, sq])
      have hge := Nat.sqrt_le (24 * pentagonal k + 1); nlinarith
    have hmod : (a + 1) % 6 = 0 ∨ (a - 1) % 6 = 0 := by
      have ha_def : (a : ℤ) = (6 * k - 1).natAbs := rfl
      rcases le_or_gt 0 (6 * k - 1) with hk | hk <;> [left; right] <;> omega
    rw [mercaS_def]; dsimp only; rw [hsqrt]; simp [ha_sq, hmod]

/-- `mercaS n = 1` holds iff `n = m * (3 * m - 1) / 2` or `n = m * (3 * m + 1) / 2` for some
`m : ℕ`. -/
theorem mercaS_eq_one_iff (n : ℕ) :
    mercaS n = 1 ↔ ∃ m : ℕ, n = m * (3 * m - 1) / 2 ∨ n = m * (3 * m + 1) / 2 := by
  rw [mercaS_eq_one_iff_pentagonal]; constructor
  · rintro ⟨k, rfl⟩; rcases le_or_gt 0 k with hk | hk
    · exact ⟨k.toNat, Or.inl (by rw [← pentagonal_natCast k.toNat, Int.toNat_of_nonneg hk])⟩
    · exact ⟨(-k).toNat, Or.inr (by
        rw [← pentagonal_neg_natCast (-k).toNat, Int.toNat_of_nonneg (by omega), neg_neg])⟩
  · rintro ⟨m, rfl | rfl⟩ <;> [exact ⟨(m : ℤ), pentagonal_natCast m⟩;
      exact ⟨-(m : ℤ), pentagonal_neg_natCast m⟩]

/-- Indicator representation of `mercaS n`. -/
theorem mercaS_eq_ite (n : ℕ)
    [Decidable (∃ m : ℕ, n = m * (3 * m - 1) / 2 ∨ n = m * (3 * m + 1) / 2)] :
    mercaS n = if ∃ m : ℕ, n = m * (3 * m - 1) / 2 ∨ n = m * (3 * m + 1) / 2 then 1 else 0 := by
  split_ifs with hp
  · exact (mercaS_eq_one_iff n).mpr hp
  · have := (mercaS_eq_one_iff n).not.mpr hp; have := mercaS_le_one n; omega
/-- `mercaS` evaluates to `1` on every generalized pentagonal number `pentagonal k`. -/
theorem mercaS_pentagonal (k : ℤ) : mercaS (pentagonal k) = 1 :=
  (mercaS_eq_one_iff_pentagonal (pentagonal k)).mpr ⟨k, rfl⟩

private lemma jacobiTerm_X_X_sq (R : Type*) [CommRing R] (k : ℤ) :
    QAnalogue.jacobiTerm (PowerSeries.X : R⟦X⟧) ((PowerSeries.X : R⟦X⟧) ^ 2) k =
      (PowerSeries.X : R⟦X⟧) ^ pentagonal k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add,
      pentagonal_natCast]; congr 1
    rcases n with _ | m; · simp
    · have h1 := two_mul_tri_nat (m + 1); have h2 := two_mul_tri_nat m
      have h3 := two_mul_pentagonal_natCast (m + 1); rw [pentagonal_natCast] at h3
      rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
      have : (m + 1) * (m + 1 + 1) + 2 * (m * (m + 1)) = (m + 1) * (3 * (m + 1) - 1) := by
        rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring
      omega
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add,
      show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, pentagonal_neg_natCast]; congr 1
    have h1 := two_mul_tri_nat n; have h2 := two_mul_tri_nat (n + 1)
    have h3 := two_mul_pentagonal_neg_natCast (n + 1); rw [pentagonal_neg_natCast] at h3
    rw [show n + 1 + 1 = n + 2 by omega] at h2
    have : n * (n + 1) + 2 * ((n + 1) * (n + 2)) = (n + 1) * (3 * (n + 1) + 1) := by ring
    omega

/-- Generating-series identity for Merca's recurrence for `Q(n)` over any commutative ring `R`:
`φ(-X^3) * Q(X) = ∑_{n ≥ 0} mercaS(n) X^n`. -/
theorem expand_three_rescale_neg_one_ramanujanPhi_mul_distinctsSeries (R : Type*) [CommRing R] :
    PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) *
        distinctsSeries R =
      PowerSeries.mk fun n ↦ (mercaS n : R) := open PowerSeries in by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hbase : rescale (-1) (ramanujanPhi R) * distinctsSeries R = pentagonalSeries R := by
    rw [rescale_neg_one_ramanujanPhi_eq_tprod, distinctsSeries_eq_tprod]
    calc _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by ring
      _ = pentagonalSeries R := by
        rw [tprod_one_add_succ_mul_tprod_one_sub_odd, one_mul, tprod_one_sub_odd_mul_expand_two]
  have hexp := congrArg (expand 3 (NeZero.ne 3)) hbase; rw [map_mul] at hexp
  have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
  have hexp_dist : expand 3 (NeZero.ne 3) (distinctsSeries R) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2 + 1)) := by
    rw [distinctsSeries_eq_tprod,
      expand_tprod (hasProd_distinctsSeries R).multipliable 3 (NeZero.ne 3)]
    congr 1; funext n; rw [map_add, map_one, map_pow, expand_X, ← pow_mul,
      show 3 * (n + 1) = 3 * n + 2 + 1 by omega]
  have hsplit : distinctsSeries R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) * expand 3 (NeZero.ne 3) (distinctsSeries R) := by
    conv_lhs => rw [distinctsSeries_eq_tprod, tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hdvd,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    rw [hexp_dist]
  have hp0 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * (n + 1)))) =
      ∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3) ^ (n + 1)) := by congr 1; funext n; rw [← pow_mul]
  have hp1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n) := by
    congr 1; funext n; rw [← pow_mul, ← pow_succ']
  have hp2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 3) ^ n) := by
    congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 2 (3 * n)]
  have hjtp := jacobi_triple_product (a := (X : R⟦X⟧)) (b := (X : R⟦X⟧) ^ 2) (by simp) (by simp)
  have hmul : expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R)) * distinctsSeries R =
      (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R)) *
        expand 3 (NeZero.ne 3) (distinctsSeries R)) * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) := by (conv_lhs => rw [hsplit]); ring
  rw [hmul, hexp, expand_pentagonalSeries_eq_tprod (NeZero.ne 3), hp0, hp1, hp2,
    ← show (X : R⟦X⟧) * (X : R⟦X⟧) ^ 2 = (X : R⟦X⟧) ^ 3 by ring, hjtp]
  ext m; rw [coeff_tsum_jacobiTerm (by simp) (by simp), coeff_mk, map_sum]
  simp_rw [jacobiTerm_X_X_sq, coeff_X_pow]
  by_cases hm : mercaS m = 1
  · obtain ⟨k, hk⟩ := (mercaS_eq_one_iff_pentagonal m).mp hm
    rw [hm, Nat.cast_one, Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj; simp [show m ≠ pentagonal j from
        fun h ↦ hj (Papers.arxiv_2205_04988.pentagonal_injective (h.symm.trans hk.symm))]
    · exact fun h ↦ absurd (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le hk.le)) h
  · rw [show mercaS m = 0 by have := mercaS_le_one m; omega, Nat.cast_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp [mt (fun h : m = pentagonal k ↦ (mercaS_eq_one_iff_pentagonal m).mpr ⟨k, h.symm⟩) hm]

private lemma coeff_mul_expand_three_phi {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.expand 3 (NeZero.ne 3)
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R))) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((k.negOnePow : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - (3 * k.natAbs ^ 2 : ℕ)) :=
  open PowerSeries in by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hs : HasSum (fun k : ℤ ↦ ((k.negOnePow : ℤ) : R) • (X : R⟦X⟧) ^ (3 * k.natAbs ^ 2))
      (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R))) :=
    (hasSum_expand hasSum_rescale_neg_one_ramanujanPhi 3 (NeZero.ne 3)).congr_fun fun k ↦ by
      rw [Units.smul_def, map_zsmul, map_pow, expand_X, ← pow_mul, zsmul_eq_mul,
        Algebra.smul_def, algebraMap_eq]; simp
  rw [← hs.tsum_eq]
  exact coeff_mul_tsum_int_eq_sum_Icc f hs.summable (B := (n : ℤ)) fun k hk ↦ by
    rw [← Int.natCast_natAbs] at hk; have := Nat.le_self_pow two_ne_zero k.natAbs; omega

/-- Merca's recurrence for `Q(n)` in signed `distinctsCountInt` form:
for every `n : ℕ`, `Q(n) = mercaS(n) - 2 * ∑_{k=1}^n (-1)^k Q(n - 3k^2)`. -/
theorem card_distincts_eq_merca_int (n : ℕ) :
    (#(distincts n) : ℤ) = (mercaS n : ℤ) -
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        (distinctsCountInt ((n : ℤ) - (3 * k ^ 2 : ℕ)) : ℤ) := by
  have hcomm : distinctsSeries ℤ * PowerSeries.expand 3 (NeZero.ne 3)
      (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) =
      PowerSeries.mk fun m ↦ (mercaS m : ℤ) := by
    rw [mul_comm, expand_three_rescale_neg_one_ramanujanPhi_mul_distinctsSeries]
  have hcoeff := congrArg (PowerSeries.coeff n) hcomm
  rw [coeff_mul_expand_three_phi, PowerSeries.coeff_mk, sum_Icc_symm_split] at hcoeff
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, CharP.cast_eq_zero, sub_zero, Int.extendZero_natCast, coeff_distinctsSeries,
    Int.negOnePow_zero, Units.val_one, Int.cast_id, one_mul, extendZero_card_distincts,
    Int.natAbs_natCast, Int.natAbs_neg, negOnePow_natCast, negOnePow_neg_natCast,
    ← two_mul] at hcoeff
  rw [← Finset.mul_sum] at hcoeff; omega

/-- Filtered nonnegative `ℕ`-argument form of Merca's recurrence for `Q(n)`. -/
theorem card_distincts_eq_merca (n : ℕ) :
    (#(distincts n) : ℤ) = (mercaS n : ℤ) -
      2 * ∑ k ∈ Finset.Icc 1 n,
        if 3 * k ^ 2 ≤ n then (-1 : ℤ) ^ k * (#(distincts (n - 3 * k ^ 2)) : ℤ) else 0 := by
  rw [card_distincts_eq_merca_int n]; congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [show (n : ℤ) - (3 * k ^ 2 : ℕ) = ((n - 3 * k ^ 2 : ℕ) : ℤ) by omega,
      distinctsCountInt_natCast]
  · rw [distinctsCountInt_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Sharp square-root loop upper bound `⌊√(n / 3)⌋` for Merca's `Q(n)` recurrence. -/
noncomputable def kmaxMercaQ (n : ℕ) : ℕ := ⌊Real.sqrt ((n : ℝ) / 3)⌋.toNat
theorem kmaxMercaQ_def (n : ℕ) : kmaxMercaQ n = ⌊Real.sqrt ((n : ℝ) / 3)⌋.toNat := rfl
@[simp, grind =] theorem kmaxMercaQ_zero : kmaxMercaQ 0 = 0 := by rw [kmaxMercaQ_def]; norm_num
/-- Sharp bound equivalence: `3 * k ^ 2 ≤ n ↔ k ≤ kmaxMercaQ n`. -/
theorem three_mul_sq_le_iff_le_kmaxMercaQ (n k : ℕ) : 3 * k ^ 2 ≤ n ↔ k ≤ kmaxMercaQ n := by
  rw [kmaxMercaQ_def, le_floor_toNat_iff_of_nonneg (Real.sqrt_nonneg _)]
  have hreal : 3 * k ^ 2 ≤ n ↔ (k : ℝ) ^ 2 ≤ (n : ℝ) / 3 := by
    have hcast : (3 * (k : ℝ) ^ 2 ≤ n) ↔ 3 * k ^ 2 ≤ n := by exact_mod_cast Iff.rfl
    rw [← hcast]; constructor <;> intro h <;> linarith
  rw [hreal, ← Real.le_sqrt (Nat.cast_nonneg k) (by positivity)]
/-- Real upper bound `(kmaxMercaQ n : ℝ) ≤ √(n / 3)`. -/
theorem kmaxMercaQ_le_real (n : ℕ) : (kmaxMercaQ n : ℝ) ≤ Real.sqrt ((n : ℝ) / 3) :=
  (le_floor_toNat_iff_of_nonneg (Real.sqrt_nonneg _) _).mp le_rfl
/-- Linear upper bound `kmaxMercaQ n ≤ n`. -/
theorem kmaxMercaQ_le (n : ℕ) : kmaxMercaQ n ≤ n := by
  have h := (three_mul_sq_le_iff_le_kmaxMercaQ n (kmaxMercaQ n)).mpr le_rfl
  have hm := Nat.le_self_pow two_ne_zero (kmaxMercaQ n); omega
/-- Sharp square-root loop bound form of Merca's recurrence for `Q(n)`,
summing over `Finset.Icc 1 (kmaxMercaQ n)`. -/
theorem card_distincts_eq_merca_kmax (n : ℕ) :
    (#(distincts n) : ℤ) = (mercaS n : ℤ) -
      2 * ∑ k ∈ Finset.Icc 1 (kmaxMercaQ n),
        (-1 : ℤ) ^ k * (#(distincts (n - 3 * k ^ 2)) : ℤ) := by
  rw [card_distincts_eq_merca n]; congr 2
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (kmaxMercaQ_le n))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [(three_mul_sq_le_iff_le_kmaxMercaQ n k).mpr (Finset.mem_Icc.mp hk).2]
  · intro k hk hnot
    simp [show ¬ 3 * k ^ 2 ≤ n from fun h ↦ hnot
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (three_mul_sq_le_iff_le_kmaxMercaQ n k).mp h⟩)]

/-! ### Complexity of the Four List Algorithms ($O(n^{3/2})$) -/

/-- Exact cumulative term count over `i = 1 .. n` for Euler's `P(0)..P(n)` list algorithm. -/
def eulerPListSteps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (#((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) / 2 ≤ i)) +
    #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) / 2 ≤ i)))
/-- Definitional unfolding of `eulerPListSteps`. -/
theorem eulerPListSteps_def (n : ℕ) :
    eulerPListSteps n = ∑ i ∈ Finset.Icc 1 n,
      (#((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) / 2 ≤ i)) +
       #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) / 2 ≤ i))) := rfl
@[simp, grind =] theorem eulerPListSteps_zero : eulerPListSteps 0 = 0 := by
  simp [eulerPListSteps_def]
/-- Exact cumulative term count over `i = 1 .. n` for Ewell's `P(0)..P(n)` list algorithm. -/
def ewellPListSteps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (#((Finset.range (i + 1)).filter
      (fun k ↦ k * (k + 1) / 2 ≤ i ∧ 4 ∣ (i - k * (k + 1) / 2))) +
    #((Finset.Icc 1 i).filter (fun k ↦ 2 * k ^ 2 ≤ i)))
/-- Definitional unfolding of `ewellPListSteps`. -/
theorem ewellPListSteps_def (n : ℕ) :
    ewellPListSteps n = ∑ i ∈ Finset.Icc 1 n,
      (#((Finset.range (i + 1)).filter
          (fun k ↦ k * (k + 1) / 2 ≤ i ∧ 4 ∣ (i - k * (k + 1) / 2))) +
       #((Finset.Icc 1 i).filter (fun k ↦ 2 * k ^ 2 ≤ i))) := rfl
@[simp, grind =] theorem ewellPListSteps_zero : ewellPListSteps 0 = 0 := by
  simp [ewellPListSteps_def]
/-- Exact cumulative term count over `i = 1 .. n` for Ewell's `Q(0)..Q(n)` list algorithm. -/
def ewellQListSteps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (1 + #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) ≤ i)) +
    #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) ≤ i)))
/-- Definitional unfolding of `ewellQListSteps`. -/
theorem ewellQListSteps_def (n : ℕ) :
    ewellQListSteps n = ∑ i ∈ Finset.Icc 1 n,
      (1 + #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) ≤ i)) +
       #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) ≤ i))) := rfl
@[simp, grind =] theorem ewellQListSteps_zero : ewellQListSteps 0 = 0 := by
  simp [ewellQListSteps_def]

private lemma card_Icc_filter_le_bound (i B : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hB : ∀ k ∈ Finset.Icc 1 i, p k → k ≤ B) : #((Finset.Icc 1 i).filter p) ≤ B := by
  have hsub : (Finset.Icc 1 i).filter p ⊆ Finset.Icc 1 B := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    exact Finset.mem_Icc.mpr ⟨hk.1.1, hB k (Finset.mem_Icc.mpr hk.1) hk.2⟩
  simpa using Finset.card_le_card hsub

private lemma listSteps_le_of_step_bound {step : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i, 1 ≤ i → (step i : ℝ) ≤ C * Real.sqrt i) (n : ℕ) :
    ((∑ i ∈ Finset.Icc 1 n, step i : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
      rw [Real.rpow_div_two_eq_sqrt 3 (Nat.cast_nonneg n),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ((∑ i ∈ Finset.Icc 1 n, step i : ℕ) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n, (step i : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ Finset.Icc 1 n, C * Real.sqrt n := Finset.sum_le_sum fun i hi ↦
          (hbound i (Finset.mem_Icc.mp hi).1).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2)) hC)
      _ = (n : ℝ) * (C * Real.sqrt n) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ = C * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hrpow]; ring

private lemma listSteps_isBigO_of_le {steps : ℕ → ℕ} {C : ℝ}
    (hle : ∀ n : ℕ, (steps n : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)) :
    (fun n ↦ (steps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]; exact hle n

private lemma sqrt_linear_add_one_le {c d i : ℕ} (hi : 1 ≤ i) (hcd : c + 1 ≤ d ^ 2) :
    Real.sqrt ((c : ℝ) * i + 1) ≤ d * Real.sqrt i := by
  have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
  have hsq : Real.sqrt (((d : ℝ) ^ 2) * i) = d * Real.sqrt i := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [← hsq]; apply Real.sqrt_le_sqrt; have : (c : ℝ) + 1 ≤ (d : ℝ) ^ 2 := by exact_mod_cast hcd
  nlinarith
private lemma one_le_sqrt_nat {i : ℕ} (hi : 1 ≤ i) : (1 : ℝ) ≤ Real.sqrt i := by
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hi)
private lemma listSteps_sqrt_div6_le {c d b : ℕ} {C : ℝ} (hC : 0 ≤ C) (hcd : c + 1 ≤ d ^ 2)
    (hb : 1 ≤ b) (hdiv : (d : ℝ) / 3 + b - 1 / 3 ≤ C) {s₁ s₂ : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ i → (s₁ i : ℝ) + (s₂ i : ℝ) ≤
      2 * ((Real.sqrt ((c : ℝ) * i + 1) - 1) / 6) + b) (n : ℕ) :
    ((∑ i ∈ Finset.Icc 1 n, (s₁ i + s₂ i) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine listSteps_le_of_step_bound hC (fun i hi ↦ ?_) n
  have h1 := one_le_sqrt_nat hi; have hsq := sqrt_linear_add_one_le hi hcd
  have hs' := hs i hi; have hb1 : (0 : ℝ) ≤ (b : ℝ) - 1 / 3 := by
    have : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb; linarith
  push_cast
  calc (s₁ i : ℝ) + s₂ i ≤ 2 * ((Real.sqrt ((c : ℝ) * i + 1) - 1) / 6) + b := hs'
    _ ≤ 2 * ((d * Real.sqrt i - 1) / 6) + b := by linarith
    _ = ((d : ℝ) / 3) * Real.sqrt i + ((b : ℝ) - 1 / 3) := by ring
    _ ≤ ((d : ℝ) / 3) * Real.sqrt i + ((b : ℝ) - 1 / 3) * Real.sqrt i := by nlinarith
    _ = ((d : ℝ) / 3 + b - 1 / 3) * Real.sqrt i := by ring
    _ ≤ C * Real.sqrt i := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)

/-- Explicit `O(n^{3/2})` step bound for Euler's pentagonal list algorithm:
`eulerPListSteps n ≤ (7 / 3) * n ^ (3 / 2)`. -/
theorem eulerPListSteps_le_rpow (n : ℕ) :
    (eulerPListSteps n : ℝ) ≤ (7 / 3 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [eulerPListSteps_def]
  refine listSteps_sqrt_div6_le (c := 24) (d := 5) (b := 1) (by norm_num) (by decide)
    le_rfl (by norm_num) (fun i _ ↦ ?_) n
  have hc1 := card_Icc_filter_le_bound i (kmaxEuler i + 1)
    (fun k ↦ k * (3 * k - 1) / 2 ≤ i) fun _ _ h ↦ le_kmaxEuler_succ_of_pentagonal_le h
  have hc2 := card_Icc_filter_le_bound i (kmaxEuler i)
    (fun k ↦ k * (3 * k + 1) / 2 ≤ i) fun _ _ h ↦ (pentagonal_neg_le_iff_le_kmaxEuler i _).mp h
  have hr : (#((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) / 2 ≤ i)) : ℝ) +
      (#((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) / 2 ≤ i)) : ℝ) ≤
      2 * (kmaxEuler i : ℝ) + 1 := by exact_mod_cast (by omega : _ ≤ 2 * kmaxEuler i + 1)
  have hk := kmaxEuler_le_real i; norm_num at hk ⊢; linarith

/-- Explicit `O(n^{3/2})` step bound for Ewell's `P` list algorithm:
`ewellPListSteps n ≤ 3 * n ^ (3 / 2)`. -/
theorem ewellPListSteps_le_rpow (n : ℕ) :
    (ewellPListSteps n : ℝ) ≤ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [ewellPListSteps_def]; refine listSteps_le_of_step_bound (by norm_num) (fun i hi ↦ ?_) n
  have hc1 : #((Finset.range (i + 1)).filter
      (fun k ↦ k * (k + 1) / 2 ≤ i ∧ 4 ∣ (i - k * (k + 1) / 2))) ≤ kmaxEwellTri i + 1 := by
    simpa using Finset.card_le_card (show (Finset.range (i + 1)).filter
        (fun k ↦ k * (k + 1) / 2 ≤ i ∧ 4 ∣ (i - k * (k + 1) / 2)) ⊆
        Finset.range (kmaxEwellTri i + 1) from fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range, Nat.lt_succ_iff, ← tri_le_iff_le_kmaxEwellTri]; exact hk.2.1)
  have hc2 := card_Icc_filter_le_bound i (kmaxEwellSq i)
    (fun k ↦ 2 * k ^ 2 ≤ i) fun _ _ h ↦ (two_mul_sq_le_iff_le_kmaxEwellSq i _).mp h
  have htri_real := kmaxEwellTri_le_real i; have hsq_real := kmaxEwellSq_le_real i
  have hsqrt1 := sqrt_linear_add_one_le (c := 8) (d := 3) hi (by decide); norm_num at hsqrt1
  have hsqrt2 : Real.sqrt ((i : ℝ) / 2) ≤ Real.sqrt i :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have h1 := one_le_sqrt_nat hi
  have hr : ((#((Finset.range (i + 1)).filter
        (fun k ↦ k * (k + 1) / 2 ≤ i ∧ 4 ∣ (i - k * (k + 1) / 2))) +
      #((Finset.Icc 1 i).filter (fun k ↦ 2 * k ^ 2 ≤ i)) : ℕ) : ℝ) ≤
      (kmaxEwellTri i : ℝ) + 1 + (kmaxEwellSq i : ℝ) := by
    exact_mod_cast (by omega : _ ≤ kmaxEwellTri i + 1 + kmaxEwellSq i)
  linarith

/-- Explicit `O(n^{3/2})` step bound for Ewell's `Q` list algorithm:
`ewellQListSteps n ≤ (10 / 3) * n ^ (3 / 2)`. -/
theorem ewellQListSteps_le_rpow (n : ℕ) :
    (ewellQListSteps n : ℝ) ≤ (10 / 3 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [ewellQListSteps_def]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 n,
      (1 + #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) ≤ i)) +
        #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) ≤ i))) =
      ∑ i ∈ Finset.Icc 1 n, ((1 + #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) ≤ i))) +
        #((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) ≤ i))) := rfl
  rw [hsum_eq]
  refine listSteps_sqrt_div6_le (c := 12) (d := 4) (b := 2) (by norm_num) (by decide)
    (by omega) (by norm_num) (fun i _ ↦ ?_) n
  have hc1 := card_Icc_filter_le_bound i (kmaxEwellQ i + 1)
    (fun k ↦ k * (3 * k - 1) ≤ i) fun _ _ h ↦ le_kmaxEwellQ_succ_of_two_mul_pentagonal_le h
  have hc2 := card_Icc_filter_le_bound i (kmaxEwellQ i)
    (fun k ↦ k * (3 * k + 1) ≤ i) fun _ _ h ↦ (two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ i _).mp h
  have hr : (1 : ℝ) + (#((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k - 1) ≤ i)) : ℝ) +
      (#((Finset.Icc 1 i).filter (fun k ↦ k * (3 * k + 1) ≤ i)) : ℝ) ≤
      2 * (kmaxEwellQ i : ℝ) + 2 := by exact_mod_cast (by omega : 1 + _ + _ ≤ 2 * kmaxEwellQ i + 2)
  have hk := kmaxEwellQ_le_real i; norm_num at hk ⊢; linarith

/-- Euler's `P(0)..P(n)` list algorithm takes `O(n^{3/2})` steps. -/
theorem eulerPListSteps_isBigO :
    (fun n ↦ (eulerPListSteps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) :=
  listSteps_isBigO_of_le eulerPListSteps_le_rpow
/-- Ewell's `P(0)..P(n)` list algorithm takes `O(n^{3/2})` steps. -/
theorem ewellPListSteps_isBigO :
    (fun n ↦ (ewellPListSteps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) :=
  listSteps_isBigO_of_le ewellPListSteps_le_rpow
/-- Ewell's `Q(0)..Q(n)` list algorithm takes `O(n^{3/2})` steps. -/
theorem ewellQListSteps_isBigO :
    (fun n ↦ (ewellQListSteps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) :=
  listSteps_isBigO_of_le ewellQListSteps_le_rpow

/-- Exact cumulative term count over `i = 1 .. n` for Merca's `Q(0)..Q(n)` list algorithm. -/
def mercaQListSteps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (1 + #((Finset.Icc 1 i).filter (fun k ↦ 3 * k ^ 2 ≤ i)))
theorem mercaQListSteps_def (n : ℕ) :
    mercaQListSteps n =
      ∑ i ∈ Finset.Icc 1 n, (1 + #((Finset.Icc 1 i).filter (fun k ↦ 3 * k ^ 2 ≤ i))) := rfl
@[simp, grind =] theorem mercaQListSteps_zero : mercaQListSteps 0 = 0 := by
  simp [mercaQListSteps_def]
/-- Explicit `O(n^{3/2})` step bound for Merca's `Q` list algorithm:
`mercaQListSteps n ≤ 2 * n ^ (3 / 2)`. -/
theorem mercaQListSteps_le_rpow (n : ℕ) :
    (mercaQListSteps n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [mercaQListSteps_def]; refine listSteps_le_of_step_bound (by norm_num) (fun i hi ↦ ?_) n
  have hc := card_Icc_filter_le_bound i (kmaxMercaQ i)
    (fun k ↦ 3 * k ^ 2 ≤ i) fun _ _ h ↦ (three_mul_sq_le_iff_le_kmaxMercaQ i _).mp h
  have := kmaxMercaQ_le_real i; have := one_le_sqrt_nat hi
  have : Real.sqrt ((i : ℝ) / 3) ≤ Real.sqrt i :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have : ((1 + #((Finset.Icc 1 i).filter (fun k ↦ 3 * k ^ 2 ≤ i)) : ℕ) : ℝ) ≤
      1 + (kmaxMercaQ i : ℝ) := by exact_mod_cast (by omega : 1 + _ ≤ 1 + kmaxMercaQ i)
  linarith
/-- Merca's `Q(0)..Q(n)` list algorithm takes `O(n^{3/2})` steps. -/
theorem mercaQListSteps_isBigO :
    (fun n ↦ (mercaQListSteps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) :=
  listSteps_isBigO_of_le mercaQListSteps_le_rpow

/-! ### Concrete Witnesses (`P(0..8)` and `Q(0..8)` via Ewell Recurrences) -/

private lemma sum_range_eq_of_zero {n m : ℕ} (f : ℕ → ℤ)
    (h1 : ∀ k, n ≤ k → f k = 0) (h2 : ∀ k, m ≤ k → f k = 0) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range m, f k := by
  wlog hnm : n ≤ m; · exact (this f h2 h1 (le_of_not_ge hnm)).symm
  exact Finset.sum_subset (Finset.range_mono hnm) fun k _ hnot ↦
    h1 k (by simp only [Finset.mem_range, not_lt] at hnot; exact hnot)
private lemma sum_Icc_one_eq_of_zero {n m : ℕ} (f : ℕ → ℤ)
    (h1 : ∀ k, n < k → f k = 0) (h2 : ∀ k, m < k → f k = 0) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.Icc 1 m, f k := by
  wlog hnm : n ≤ m; · exact (this f h2 h1 (le_of_not_ge hnm)).symm
  exact Finset.sum_subset (Finset.Icc_subset_Icc_right hnm) fun k _ hnot ↦
    h1 k (by simp only [Finset.mem_Icc, not_and, not_le] at hnot; exact hnot (by grind))
private lemma ewell_tri_if_eq {n k t v : ℕ} (ht : k * (k + 1) / 2 = t)
    (h : (if t ≤ n ∧ 4 ∣ n - t then Fintype.card ((n - t) / 4).Partition else 0) = v) :
    (if k * (k + 1) / 2 ≤ n ∧ 4 ∣ n - k * (k + 1) / 2 then
      (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ) else 0) = v := by
  rw [ht, ← h]; split_ifs <;> simp

private lemma ewell_P_step (n a b c d e f : ℕ) (hn : n ≤ 8)
    (ha : (if 4 ∣ n then Fintype.card (n / 4).Partition else 0) = a)
    (hb : (if 1 ≤ n ∧ 4 ∣ (n - 1) then Fintype.card ((n - 1) / 4).Partition else 0) = b)
    (hc : (if 3 ≤ n ∧ 4 ∣ (n - 3) then Fintype.card ((n - 3) / 4).Partition else 0) = c)
    (hd : (if 6 ≤ n ∧ 4 ∣ (n - 6) then Fintype.card ((n - 6) / 4).Partition else 0) = d)
    (he : (if 2 ≤ n then Fintype.card (n - 2).Partition else 0) = e)
    (hf : (if 8 ≤ n then Fintype.card (n - 8).Partition else 0) = f) :
    Fintype.card n.Partition = a + b + c + d + 2 * e - 2 * f := by
  have hew := card_partition_eq_ewell n
  have h1 : (∑ k ∈ Finset.range (n + 1), if k * (k + 1) / 2 ≤ n ∧ 4 ∣ (n - k * (k + 1) / 2) then
        (Fintype.card ((n - k * (k + 1) / 2) / 4).Partition : ℤ) else 0) = (a : ℤ) + b + c + d := by
    rw [sum_range_eq_of_zero _ (fun k hk ↦ by
        rcases k with _ | m; · omega
        · have := two_mul_tri_nat (m + 1)
          have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by
            rw [mul_comm (m + 1)]; exact Nat.mul_le_mul_right _ (by omega)
          simp [show ¬ (m + 1) * (m + 1 + 1) / 2 ≤ n by omega])
      (fun k hk ↦ by
        have := two_mul_tri_nat k
        have : 4 * 5 ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
        simp [show ¬ k * (k + 1) / 2 ≤ n by omega])]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [ewell_tri_if_eq (k := 0) rfl (by simpa using ha), ewell_tri_if_eq (k := 1) rfl hb,
      ewell_tri_if_eq (k := 2) rfl hc, ewell_tri_if_eq (k := 3) rfl hd]
  have h2 : (∑ k ∈ Finset.Icc 1 n, if 2 * k ^ 2 ≤ n then
      (-1 : ℤ) ^ k * (Fintype.card (n - 2 * k ^ 2).Partition : ℤ) else 0) = -(e : ℤ) + f := by
    rw [sum_Icc_one_eq_of_zero (m := 2) _ (fun k hk ↦ by
        have : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_self k
        simp [show ¬ 2 * k ^ 2 ≤ n by omega])
      (fun k hk ↦ by
        have : 9 ≤ k ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (show 3 ≤ k by omega) (show 3 ≤ k by omega)
        simp [show ¬ 2 * k ^ 2 ≤ n by omega]),
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), ← he, ← hf]
    simp only [show 2 * 1 ^ 2 = 2 by rfl, show 2 * 2 ^ 2 = 8 by rfl, pow_one, neg_one_mul,
      show (-1 : ℤ) ^ 2 = 1 by rfl, one_mul]; split_ifs <;> simp
  omega

private lemma ewell_Q_step (n a b c : ℕ) (hn : n ≤ 8) (ha : Fintype.card n.Partition = a)
    (hb : (if 2 ≤ n then Fintype.card (n - 2).Partition else 0) = b)
    (hc : (if 4 ≤ n then Fintype.card (n - 4).Partition else 0) = c) :
    #(distincts n) = a - b - c := by
  have hew := card_distincts_eq_ewell_int n
  have hneg (k : ℕ) (hk2 : 2 ≤ k) : (-1 : ℤ) ^ k * (partitionCountInt ((n : ℤ) - k * (3 * k - 1)) +
      partitionCountInt ((n : ℤ) - k * (3 * k + 1))) = 0 := by
    have := Nat.mul_le_mul hk2 (show 5 ≤ 3 * k - 1 by omega)
    have := Nat.mul_le_mul hk2 (show 7 ≤ 3 * k + 1 by omega)
    have hc1 : (k : ℤ) * (3 * (k : ℤ) - 1) = ((k * (3 * k - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    have hc2 : (k : ℤ) * (3 * (k : ℤ) + 1) = ((k * (3 * k + 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [hc1, hc2, partitionCountInt_of_neg (by omega), partitionCountInt_of_neg (by omega),
      Nat.cast_zero, add_zero, mul_zero]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
      (partitionCountInt ((n : ℤ) - k * (3 * k - 1)) +
       partitionCountInt ((n : ℤ) - k * (3 * k + 1))) = -(b : ℤ) - c := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp at hb hc; simp [← hb, ← hc]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩), Finset.sum_eq_zero
          (fun k hk ↦ hneg k (by rw [Finset.mem_erase, Finset.mem_Icc] at hk; omega)),
        add_zero, ← hb, ← hc]; norm_num
      rcases lt_or_ge n 2 with hn2 | hn2 <;> rcases lt_or_ge n 4 with hn4 | hn4
      · simp [show ¬ 2 ≤ n by omega, show ¬ 4 ≤ n by omega,
          partitionCountInt_of_neg (by omega : (n : ℤ) - 2 < 0),
          partitionCountInt_of_neg (by omega : (n : ℤ) - 4 < 0)]
      · omega
      · simp only [hn2, show ¬ 4 ≤ n by omega, ↓reduceIte, Nat.cast_zero, sub_zero,
          show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, partitionCountInt_natCast,
          partitionCountInt_of_neg (by omega : (n : ℤ) - 4 < 0)]; ring
      · simp only [hn2, hn4, ↓reduceIte, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
          show (n : ℤ) - 4 = ((n - 4 : ℕ) : ℤ) by omega, partitionCountInt_natCast]; ring
  omega

private lemma z0 {P : Prop} [Decidable P] (h : ¬ P := by decide) {x : ℕ} :
    (if P then x else 0) = 0 := by simp [h]
private lemma o1 {P : Prop} [Decidable P] {x y : ℕ} (hxy : x = y) (h : P := by decide) :
    (if P then x else 0) = y := by simp [h, hxy]
private lemma eq_of_le_iff_lt {f : ℕ → ℕ} {a b : ℕ} (h1 : a ≤ f b) (h2 : ¬ a + 1 ≤ f b) :
    f b = a := by omega

/-- Concrete witnesses checking `P(0..8)` via Ewell's recurrence for `P(n)`, `Q(0..8)` via
Ewell's recurrence for `Q(n)`, and sharp square-root loop bounds. -/
theorem listRecurrences_witnesses :
    Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
    Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧
    Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 ∧
    Fintype.card (Nat.Partition 6) = 11 ∧ Fintype.card (Nat.Partition 7) = 15 ∧
    Fintype.card (Nat.Partition 8) = 22 ∧
    #(distincts 0) = 1 ∧ #(distincts 1) = 1 ∧ #(distincts 2) = 1 ∧
    #(distincts 3) = 2 ∧ #(distincts 4) = 2 ∧ #(distincts 5) = 3 ∧
    #(distincts 6) = 4 ∧ #(distincts 7) = 5 ∧ #(distincts 8) = 6 ∧
    kmaxEuler 5 = 1 ∧ kmaxEuler 7 = 2 ∧ kmaxEwellTri 6 = 3 ∧
    kmaxEwellSq 8 = 2 ∧ kmaxEwellQ 10 = 1 := by
  have hp0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have hp1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
  have hp2 : Fintype.card (Nat.Partition 2) = 2 :=
    ewell_P_step 2 0 0 0 0 1 0 (by decide) z0 z0 z0 z0 (o1 hp0) z0
  have hp3 : Fintype.card (Nat.Partition 3) = 3 :=
    ewell_P_step 3 0 0 1 0 1 0 (by decide) z0 z0 (o1 hp0) z0 (o1 hp1) z0
  have hp4 : Fintype.card (Nat.Partition 4) = 5 :=
    ewell_P_step 4 1 0 0 0 2 0 (by decide) (o1 hp1) z0 z0 z0 (o1 hp2) z0
  have hp5 : Fintype.card (Nat.Partition 5) = 7 :=
    ewell_P_step 5 0 1 0 0 3 0 (by decide) z0 (o1 hp1) z0 z0 (o1 hp3) z0
  have hp6 : Fintype.card (Nat.Partition 6) = 11 :=
    ewell_P_step 6 0 0 0 1 5 0 (by decide) z0 z0 z0 (o1 hp0) (o1 hp4) z0
  have hp7 : Fintype.card (Nat.Partition 7) = 15 :=
    ewell_P_step 7 0 0 1 0 7 0 (by decide) z0 z0 (o1 hp1) z0 (o1 hp5) z0
  have hp8 : Fintype.card (Nat.Partition 8) = 22 :=
    ewell_P_step 8 2 0 0 0 11 1 (by decide) (o1 hp2) z0 z0 z0 (o1 hp6) (o1 hp0)
  have hq0 : #(distincts 0) = 1 := ewell_Q_step 0 1 0 0 (by decide) hp0 z0 z0
  have hq1 : #(distincts 1) = 1 := ewell_Q_step 1 1 0 0 (by decide) hp1 z0 z0
  have hq2 : #(distincts 2) = 1 := ewell_Q_step 2 2 1 0 (by decide) hp2 (o1 hp0) z0
  have hq3 : #(distincts 3) = 2 := ewell_Q_step 3 3 1 0 (by decide) hp3 (o1 hp1) z0
  have hq4 : #(distincts 4) = 2 := ewell_Q_step 4 5 2 1 (by decide) hp4 (o1 hp2) (o1 hp0)
  have hq5 : #(distincts 5) = 3 := ewell_Q_step 5 7 3 1 (by decide) hp5 (o1 hp3) (o1 hp1)
  have hq6 : #(distincts 6) = 4 := ewell_Q_step 6 11 5 2 (by decide) hp6 (o1 hp4) (o1 hp2)
  have hq7 : #(distincts 7) = 5 := ewell_Q_step 7 15 7 3 (by decide) hp7 (o1 hp5) (o1 hp3)
  have hq8 : #(distincts 8) = 6 := ewell_Q_step 8 22 11 5 (by decide) hp8 (o1 hp6) (o1 hp4)
  have hk1 : kmaxEuler 5 = 1 := eq_of_le_iff_lt ((pentagonal_neg_le_iff_le_kmaxEuler 5 1).mp
    (by decide)) (mt (pentagonal_neg_le_iff_le_kmaxEuler 5 2).mpr (by decide))
  have hk2 : kmaxEuler 7 = 2 := eq_of_le_iff_lt ((pentagonal_neg_le_iff_le_kmaxEuler 7 2).mp
    (by decide)) (mt (pentagonal_neg_le_iff_le_kmaxEuler 7 3).mpr (by decide))
  have hk3 : kmaxEwellTri 6 = 3 := eq_of_le_iff_lt ((tri_le_iff_le_kmaxEwellTri 6 3).mp
    (by decide)) (mt (tri_le_iff_le_kmaxEwellTri 6 4).mpr (by decide))
  have hk4 : kmaxEwellSq 8 = 2 := eq_of_le_iff_lt ((two_mul_sq_le_iff_le_kmaxEwellSq 8 2).mp
    (by decide)) (mt (two_mul_sq_le_iff_le_kmaxEwellSq 8 3).mpr (by decide))
  have hk5 : kmaxEwellQ 10 = 1 := eq_of_le_iff_lt
    ((two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ 10 1).mp (by decide))
    (mt (two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ 10 2).mpr (by decide))
  exact ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8,
    hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hk1, hk2, hk3, hk4, hk5⟩

private lemma merca_Q_step (n s b : ℕ) (hs : mercaS n = s)
    (hb : (if 3 ≤ n then #(distincts (n - 3)) else 0) = b) (hn : n ≤ 8 := by decide) :
    #(distincts n) = s + 2 * b := by
  have hm := card_distincts_eq_merca_kmax n
  have hkmax : kmaxMercaQ n = if 3 ≤ n then 1 else 0 := by
    split_ifs with hn3
    · exact eq_of_le_iff_lt ((three_mul_sq_le_iff_le_kmaxMercaQ n 1).mp (by omega))
        (mt (three_mul_sq_le_iff_le_kmaxMercaQ n 2).mpr (by omega))
    · by_contra hne
      have := (three_mul_sq_le_iff_le_kmaxMercaQ n 1).mpr (Nat.one_le_iff_ne_zero.mpr hne); omega
  rw [hkmax] at hm; split_ifs at hm hb with hn3
  · rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hm
    simp only [pow_one, neg_one_mul] at hm; rw [show 3 * 1 ^ 2 = 3 by decide] at hm; omega
  · simp only [Finset.Icc_eq_empty_of_lt (by decide : 1 > 0), Finset.sum_empty, mul_zero,
      sub_zero] at hm; omega

private lemma mercaS_of_pent {n : ℕ} (k : ℤ) (hk : (k * (3 * k - 1) / 2).toNat = n := by decide) :
    mercaS n = 1 := by rw [← hk, ← pentagonal_def, mercaS_pentagonal]
private lemma mercaS_zero_of_lt (n a : ℕ) (h1 : a ^ 2 < 24 * n + 1 := by decide)
    (h2 : 24 * n + 1 < (a + 1) ^ 2 := by decide) : mercaS n = 0 := by
  rw [mercaS_def]; dsimp only
  have := Nat.sqrt_le (24 * n + 1); have := Nat.le_sqrt.mpr (by nlinarith : a * a ≤ 24 * n + 1)
  rw [show Nat.sqrt (24 * n + 1) = a by nlinarith, ite_eq_right_iff.mpr fun _ ↦ by omega]
private lemma mercaQListSteps_eight : mercaQListSteps 8 = 14 := by
  rw [mercaQListSteps_def, show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
  have hc (i : ℕ) (hi : i ≤ 2 := by decide) : #((Finset.Icc 1 i).filter (3 * · ^ 2 ≤ i)) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk; rw [Finset.mem_Icc] at hk; nlinarith
  have hd (i : ℕ) (h3 : 3 ≤ i := by decide) (h8 : i ≤ 8 := by decide) :
      #((Finset.Icc 1 i).filter (3 * · ^ 2 ≤ i)) = 1 := by
    rw [show (Finset.Icc 1 i).filter (3 * · ^ 2 ≤ i) = {1} by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by subst h; omega⟩, Finset.card_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    hc 1, hc 2, hd 3, hd 4, hd 5, hd 6, hd 7, hd 8]; norm_num

/-- Concrete witnesses checking `mercaS` on `0..15`, `kmaxMercaQ 12 = 2`,
`card_distincts_eq_merca_kmax` on `0..8`, and `mercaQListSteps 8 = 14`. -/
theorem merca_witnesses :
    mercaS 0 = 1 ∧ mercaS 1 = 1 ∧ mercaS 2 = 1 ∧ mercaS 3 = 0 ∧ mercaS 4 = 0 ∧ mercaS 5 = 1 ∧
    mercaS 6 = 0 ∧ mercaS 7 = 1 ∧ mercaS 8 = 0 ∧ mercaS 9 = 0 ∧ mercaS 10 = 0 ∧
    mercaS 11 = 0 ∧ mercaS 12 = 1 ∧ mercaS 13 = 0 ∧ mercaS 14 = 0 ∧ mercaS 15 = 1 ∧
    kmaxMercaQ 12 = 2 ∧ #(distincts 0) = 1 ∧ #(distincts 1) = 1 ∧ #(distincts 2) = 1 ∧
    #(distincts 3) = 2 ∧ #(distincts 4) = 2 ∧ #(distincts 5) = 3 ∧ #(distincts 6) = 4 ∧
    #(distincts 7) = 5 ∧ #(distincts 8) = 6 ∧ mercaQListSteps 8 = 14 := by
  have hk12 := eq_of_le_iff_lt ((three_mul_sq_le_iff_le_kmaxMercaQ 12 2).mp (by decide))
    (mt (three_mul_sq_le_iff_le_kmaxMercaQ 12 3).mpr (by decide))
  have hq0 := merca_Q_step 0 1 0 mercaS_zero z0
  have hq1 := merca_Q_step 1 1 0 (mercaS_of_pent 1) z0
  have hq2 := merca_Q_step 2 1 0 (mercaS_of_pent (-1)) z0
  have hq3 := merca_Q_step 3 0 1 (mercaS_zero_of_lt 3 8) (o1 hq0)
  have hq4 := merca_Q_step 4 0 1 (mercaS_zero_of_lt 4 9) (o1 hq1)
  have hq5 := merca_Q_step 5 1 1 (mercaS_of_pent 2) (o1 hq2)
  exact ⟨mercaS_zero, mercaS_of_pent 1, mercaS_of_pent (-1), mercaS_zero_of_lt 3 8,
    mercaS_zero_of_lt 4 9, mercaS_of_pent 2, mercaS_zero_of_lt 6 12, mercaS_of_pent (-2),
    mercaS_zero_of_lt 8 13, mercaS_zero_of_lt 9 14, mercaS_zero_of_lt 10 15,
    mercaS_zero_of_lt 11 16, mercaS_of_pent 3, mercaS_zero_of_lt 13 17, mercaS_zero_of_lt 14 18,
    mercaS_of_pent (-3), hk12, hq0, hq1, hq2, hq3, hq4, hq5,
    merca_Q_step 6 0 2 (mercaS_zero_of_lt 6 12) (o1 hq3),
    merca_Q_step 7 1 2 (mercaS_of_pent (-2)) (o1 hq4),
    merca_Q_step 8 0 3 (mercaS_zero_of_lt 8 13) (o1 hq5), mercaQListSteps_eight⟩

end Papers.arxiv_2205_04988
