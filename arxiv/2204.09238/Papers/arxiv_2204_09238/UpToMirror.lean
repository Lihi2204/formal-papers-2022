module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Suzuki, Anh T. Tran, "Genera and
   crossing numbers of $2$-bridge knots", arXiv:2204.09238 (v1),
   https://arxiv.org/abs/2204.09238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09238.EvenCrossings
public import Papers.arxiv_2204_09238.OddCrossings
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Up-to-Mirror Counts, Total Genera, Average Genera, and Table 1

This module formalizes the Appendix (Section 5) of Masaaki Suzuki and Anh T. Tran, *Genera and
crossing numbers of $2$-bridge knots* (`arXiv:2204.09238v1`), establishing closed-form formulas
for the amphicheiral knot counts and genus sums at even crossing numbers, the up-to-mirror
Ernst–Sumners knot count formula (Theorem 5.1), the up-to-mirror total genus formula
(Proposition 5.2), the up-to-mirror average genus formula and its asymptotic behavior
(Theorem 5.3), and the concrete numerical values in Table 1 for $3 \le c \le 15$, using only
standard Lean axioms.

## Main results

* `three_mul_card_amphicheiral_mod4_zero`, `three_mul_card_amphicheiral_mod4_two`,
  `thirty_six_mul_sum_genus_amphicheiral_mod4_zero`,
  `thirty_six_mul_sum_genus_amphicheiral_mod4_two`: exact counts and genus sums of amphicheiral
  $2$-bridge knots with crossing number $4n$ and $4n + 2$.
* `theorem_5_1_ernst_sumners_up_to_mirror`, `TKStar_pos`: exact formula and positivity of
  $TK^*(c)$ for $c \ge 3$ (Theorem 5.1).
* `proposition_5_2_total_genus_up_to_mirror`: exact formula for $TG^*(c)$ for $c \ge 3$
  (Proposition 5.2).
* `theorem_5_3_avg_genus_up_to_mirror`, `theorem_5_3_oblique_asymptote`,
  `theorem_5_3_asymptotic_ratio`: exact formula and asymptotics of $\overline{g}^*_c$
  (Theorem 5.3).
* `table_1_TK`, `table_1_TG`, `table_1_avgGenus`, `table_1_TKStar`, `table_1_TGStar`,
  `table_1_avgGenusStar`: exact verification of Table 1 for $3 \le c \le 15$.
-/

namespace Papers.arxiv_2204_09238

public section

/-! ### Private reindexing, parity, and power helpers -/

private theorem sum_range_reflect_amphi {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range n, f l = ∑ q ∈ Finset.range n, f (n - 1 - q) := by
  refine Finset.sum_bij (fun l _ ↦ n - 1 - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl ⊢
    omega
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_range] at hl₁ hl₂
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    exact ⟨n - 1 - q, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l hl
    rw [Finset.mem_range] at hl
    congr 1
    omega

private theorem sum_Icc_even_eq_range {k l : ℕ} (hl : l < k) (he : Even (k + l)) (g : ℕ → ℕ) :
    ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2), g m =
      ∑ q ∈ Finset.range ((k - l - 2) / 2 + 1), g (q + l + 1) := by
  obtain ⟨M, hM⟩ := he
  refine Finset.sum_bij (fun m _ ↦ m - (l + 1)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    exact ⟨q + l + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm
    congr 1
    omega

private theorem sum_range_two_mul_ite_even {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (2 * n), (if Even l then f l else 0) =
      ∑ p ∈ Finset.range n, f (2 * p) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hev : Even (2 * m) := ⟨m, by omega⟩
    have hodd : ¬Even (2 * m + 1) := by
      rintro ⟨r, hr⟩
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), ite_eq_right_iff.mpr (fun h ↦ absurd h hodd),
      add_zero]

private theorem sum_range_two_mul_add_one_ite_odd {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (2 * n + 1), (if Odd l then f l else 0) =
      ∑ p ∈ Finset.range n, f (2 * p + 1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have h : ¬Odd 0 := by
      rintro ⟨r, hr⟩
      omega
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
    have hev : ¬Odd (2 * m + 1 + 1) := by
      rintro ⟨r, hr⟩
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), ite_eq_right_iff.mpr (fun h ↦ absurd h hev),
      add_zero]

private theorem even_two_mul_add_iff (n l : ℕ) : Even (2 * n + l) ↔ Even l := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r - n, by omega⟩
  · rintro ⟨r, hr⟩
    exact ⟨n + r, by omega⟩

private theorem even_two_mul_add_one_add_iff (n l : ℕ) : Even (2 * n + 1 + l) ↔ Odd l := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r - n - 1, by omega⟩
  · rintro ⟨r, hr⟩
    exact ⟨n + r + 1, by omega⟩

private theorem four_pow_eq_two_pow_two_mul_amphi (n : ℕ) : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private theorem four_pow_real_eq_two_pow_two_mul_amphi (n : ℕ) :
    (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

private theorem inner_amphi_count {k l : ℕ} (hl : l < k) (he : Even (k + l)) :
    ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        ((k + l) / 2 - 1).choose (m - 1) * (m - 1).choose l =
      ((k + l) / 2 - 1).choose l * 2 ^ ((k - l - 2) / 2) := by
  set r := (k - l - 2) / 2 with hr_def
  obtain ⟨M, hM⟩ := he
  have h2r : 2 * r = k - l - 2 := by omega
  rw [sum_Icc_even_eq_range hl ⟨M, hM⟩]
  have hrew :
      ∑ q ∈ Finset.range (r + 1),
          ((k + l) / 2 - 1).choose (q + l + 1 - 1) * (q + l + 1 - 1).choose l =
        ∑ q ∈ Finset.range (r + 1), ((k + l) / 2 - 1).choose l * r.choose q := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [choose_mul_choose_eq ((k + l) / 2 - 1) (q + l + 1 - 1) l (by omega)]
    have h1 : (k + l) / 2 - 1 - l = r := by omega
    have h2 : q + l + 1 - 1 - l = q := by omega
    rw [h1, h2]
  rw [hrew, ← Finset.mul_sum, sum_choose_eq_two_pow]

private theorem four_mul_inner_amphi_genus {k l : ℕ} (hl : l < k) (he : Even (k + l)) :
    4 * ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        m * (((k + l) / 2 - 1).choose (m - 1) * (m - 1).choose l) =
      (k + 3 * l + 2) * 2 ^ ((k - l - 2) / 2) * ((k + l) / 2 - 1).choose l := by
  set r := (k - l - 2) / 2 with hr_def
  obtain ⟨M, hM⟩ := he
  have h2r : 2 * r = k - l - 2 := by omega
  rw [sum_Icc_even_eq_range hl ⟨M, hM⟩]
  have hsplit :
      ∑ q ∈ Finset.range (r + 1),
          (q + l + 1) *
            (((k + l) / 2 - 1).choose (q + l + 1 - 1) * (q + l + 1 - 1).choose l) =
        ((k + l) / 2 - 1).choose l *
          ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
            (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [choose_mul_choose_eq ((k + l) / 2 - 1) (q + l + 1 - 1) l (by omega)]
    have h1 : (k + l) / 2 - 1 - l = r := by omega
    have h2 : q + l + 1 - 1 - l = q := by omega
    rw [h1, h2]
    ring
  rw [hsplit]
  have hsum4 :
      4 * ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
          (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q) =
        (2 * r + 4 * (l + 1)) * 2 ^ r := by
    rw [sum_choose_eq_two_pow]
    cases r with
    | zero => simp
    | succ r' =>
      rw [sum_mul_choose (r' + 1) (by omega), Nat.add_sub_cancel]
      have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
      rw [hpow]
      ring
  have hcoeff : 2 * r + 4 * (l + 1) = k + 3 * l + 2 := by omega
  calc
    4 * (((k + l) / 2 - 1).choose l *
        ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
          (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q))
      = ((k + l) / 2 - 1).choose l *
          (4 * ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
            (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q)) := by ring
    _ = ((k + l) / 2 - 1).choose l * ((2 * r + 4 * (l + 1)) * 2 ^ r) := by rw [hsum4]
    _ = (k + 3 * l + 2) * 2 ^ r * ((k + l) / 2 - 1).choose l := by rw [hcoeff]; ring

/-! ### Amphicheiral counts and genus sums for even crossing numbers -/

private theorem card_amphicheiral_even_eq_sum_ite {k : ℕ} (hk : 2 ≤ k) :
    (amphicheiralWithCrossings (2 * k)).card =
      ∑ l ∈ Finset.range k,
        if Even (k + l) then ((k + l) / 2 - 1).choose l * 2 ^ ((k - l - 2) / 2) else 0 := by
  classical
  rw [card_amphicheiral_even_eq_sum hk]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hcongr :
      ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
          ((knotsSlice (2 * k) (2 * l) m).filter
            KnotTheory.TwoBridge.TwoBridgeKnot.IsAmphicheiral).card =
        ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
          if Even (k + l) then ((k + l) / 2 - 1).choose (m - 1) * (m - 1).choose l else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact card_amphicheiral_slice_even hk (by omega)
  rw [hcongr]
  split_ifs with he
  · exact inner_amphi_count hl he
  · simp

private theorem four_mul_sum_genus_amphicheiral_even_eq_sum_ite {k : ℕ} (hk : 2 ≤ k) :
    4 * (∑ K ∈ amphicheiralWithCrossings (2 * k), K.genus) =
      ∑ l ∈ Finset.range k,
        if Even (k + l) then
          (k + 3 * l + 2) * 2 ^ ((k - l - 2) / 2) * ((k + l) / 2 - 1).choose l
        else 0 := by
  classical
  rw [sum_genus_amphicheiral_even_eq_sum hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hcongr :
      ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
          m * ((knotsSlice (2 * k) (2 * l) m).filter
            KnotTheory.TwoBridge.TwoBridgeKnot.IsAmphicheiral).card =
        ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
          m * (if Even (k + l) then ((k + l) / 2 - 1).choose (m - 1) * (m - 1).choose l
          else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [card_amphicheiral_slice_even hk (by omega)]
  rw [hcongr]
  split_ifs with he
  · exact four_mul_inner_amphi_genus hl he
  · simp

/-- Exact amphicheiral knot count identity for crossing number $4n$ ($n \ge 1$). -/
theorem three_mul_card_amphicheiral_mod4_zero {n : ℕ} (hn : 1 ≤ n) :
    3 * (amphicheiralWithCrossings (4 * n)).card = 2 ^ (2 * n - 1) + 1 := by
  have hk : 2 ≤ 2 * n := by omega
  have h4n : 4 * n = 2 * (2 * n) := by omega
  rw [h4n, card_amphicheiral_even_eq_sum_ite hk]
  simp_rw [even_two_mul_add_iff]
  rw [sum_range_two_mul_ite_even]
  have hrefl :
      ∑ p ∈ Finset.range n,
          ((2 * n + 2 * p) / 2 - 1).choose (2 * p) * 2 ^ ((2 * n - 2 * p - 2) / 2) =
        ∑ q ∈ Finset.range ((n - 1) + 1), 2 ^ q * (2 * (n - 1) - q).choose q := by
    have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by
      congr 1
      omega
    rw [sum_range_reflect_amphi, hrange]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : (2 * n + 2 * (n - 1 - q)) / 2 - 1 = 2 * (n - 1) - q := by omega
    have h2 : (2 * n - 2 * (n - 1 - q) - 2) / 2 = q := by omega
    have h3 : 2 * (n - 1 - q) = (2 * (n - 1) - q) - q := by omega
    rw [h1, h2, h3, Nat.choose_symm (by omega), mul_comm]
  rw [hrefl, three_mul_sum_beta_two (n - 1), four_pow_eq_two_pow_two_mul_amphi]
  have hpow : 2 * 2 ^ (2 * (n - 1)) = 2 ^ (2 * n - 1) := by
    have hexp : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hpow]

/-- Exact amphicheiral total genus identity for crossing number $4n$ ($n \ge 1$). -/
theorem thirty_six_mul_sum_genus_amphicheiral_mod4_zero {n : ℕ} (hn : 1 ≤ n) :
    36 * (∑ K ∈ amphicheiralWithCrossings (4 * n), K.genus) =
      (12 * n + 2) * 2 ^ (2 * n - 1) + 8 := by
  have hk : 2 ≤ 2 * n := by omega
  have h4n : 4 * n = 2 * (2 * n) := by omega
  have h4 :
      4 * (∑ K ∈ amphicheiralWithCrossings (4 * n), K.genus) =
        2 * ∑ p ∈ Finset.range n,
          (n + 3 * p + 1) * 2 ^ (n - p - 1) * (n + p - 1).choose (2 * p) := by
    rw [h4n, four_mul_sum_genus_amphicheiral_even_eq_sum_ite hk]
    simp_rw [even_two_mul_add_iff]
    rw [sum_range_two_mul_ite_even, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have h1 : (2 * n - 2 * p - 2) / 2 = n - p - 1 := by omega
    have h2 : (2 * n + 2 * p) / 2 - 1 = n + p - 1 := by omega
    have h3 : 2 * n + 3 * (2 * p) + 2 = 2 * (n + 3 * p + 1) := by omega
    rw [h1, h2, h3]
    ring
  have hrefl :
      ∑ p ∈ Finset.range n,
          ((n + 3 * p + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p - 1) * ((n + p - 1).choose (2 * p) : ℝ) =
        ∑ q ∈ Finset.range ((n - 1) + 1),
          ((4 * ((n - 1 : ℕ) : ℝ) + 2) * ((2 : ℝ) ^ q * ((2 * (n - 1) - q).choose q : ℝ)) -
            3 * ((q : ℝ) * (2 : ℝ) ^ q * ((2 * (n - 1) - q).choose q : ℝ))) := by
    have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by
      congr 1
      omega
    rw [sum_range_reflect_amphi, hrange]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : n - (n - 1 - q) - 1 = q := by omega
    have h2 : n + (n - 1 - q) - 1 = 2 * (n - 1) - q := by omega
    have h3 : 2 * (n - 1 - q) = (2 * (n - 1) - q) - q := by omega
    have h4' :
        ((n + 3 * (n - 1 - q) + 1 : ℕ) : ℝ) = 4 * ((n - 1 : ℕ) : ℝ) + 2 - 3 * (q : ℝ) := by
      have hnat : n + 3 * (n - 1 - q) + 1 + 3 * q = 4 * (n - 1) + 2 := by omega
      have hreal :
          ((n + 3 * (n - 1 - q) + 1 : ℕ) : ℝ) + 3 * (q : ℝ) = 4 * ((n - 1 : ℕ) : ℝ) + 2 := by
        exact_mod_cast hnat
      linarith
    rw [h1, h2, h3, Nat.choose_symm (by omega), h4']
    ring
  have h4_real :
      (4 : ℝ) * ((∑ K ∈ amphicheiralWithCrossings (4 * n), K.genus : ℕ) : ℝ) =
        2 * ∑ p ∈ Finset.range n,
          ((n + 3 * p + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p - 1) *
            ((n + p - 1).choose (2 * p) : ℝ) := by
    exact_mod_cast h4
  rw [hrefl, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    lemma_2_2_beta_two (n - 1), lemma_2_3_beta (n - 1),
    four_pow_real_eq_two_pow_two_mul_amphi] at h4_real
  have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hpow : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ (2 * (n - 1)) := by
    have hexp : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hnsub] at h4_real
  have h36 :
      (36 : ℝ) * ((∑ K ∈ amphicheiralWithCrossings (4 * n), K.genus : ℕ) : ℝ) =
        (12 * (n : ℝ) + 2) * (2 : ℝ) ^ (2 * n - 1) + 8 := by
    rw [hpow]
    linarith
  exact_mod_cast h36

/-- Exact amphicheiral knot count identity for crossing number $4n + 2$ ($n \ge 1$). -/
theorem three_mul_card_amphicheiral_mod4_two {n : ℕ} (hn : 1 ≤ n) :
    3 * (amphicheiralWithCrossings (4 * n + 2)).card = 2 ^ (2 * n) - 1 := by
  have hk : 2 ≤ 2 * n + 1 := by omega
  have h4n2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  rw [h4n2, card_amphicheiral_even_eq_sum_ite hk]
  simp_rw [even_two_mul_add_one_add_iff]
  rw [sum_range_two_mul_add_one_ite_odd]
  have hrefl :
      ∑ p ∈ Finset.range n,
          ((2 * n + 1 + (2 * p + 1)) / 2 - 1).choose (2 * p + 1) *
            2 ^ ((2 * n + 1 - (2 * p + 1) - 2) / 2) =
        ∑ q ∈ Finset.range n, 2 ^ q * (2 * n - 1 - q).choose q := by
    rw [sum_range_reflect_amphi]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : (2 * n + 1 + (2 * (n - 1 - q) + 1)) / 2 - 1 = 2 * n - 1 - q := by omega
    have h2 : (2 * n + 1 - (2 * (n - 1 - q) + 1) - 2) / 2 = q := by omega
    have h3 : 2 * (n - 1 - q) + 1 = (2 * n - 1 - q) - q := by omega
    rw [h1, h2, h3, Nat.choose_symm (by omega), mul_comm]
  rw [hrefl, three_mul_sum_alpha_two n, four_pow_eq_two_pow_two_mul_amphi]

/-- Exact amphicheiral total genus identity for crossing number $4n + 2$ ($n \ge 1$). -/
theorem thirty_six_mul_sum_genus_amphicheiral_mod4_two {n : ℕ} (hn : 1 ≤ n) :
    36 * (∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus) =
      (12 * n + 8) * 2 ^ (2 * n) - 8 := by
  have hk : 2 ≤ 2 * n + 1 := by omega
  have h4n2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  have h4 :
      4 * (∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus) =
        2 * ∑ p ∈ Finset.range n,
          (n + 3 * p + 3) * 2 ^ (n - p - 1) * (n + p).choose (2 * p + 1) := by
    rw [h4n2, four_mul_sum_genus_amphicheiral_even_eq_sum_ite hk]
    simp_rw [even_two_mul_add_one_add_iff]
    rw [sum_range_two_mul_add_one_ite_odd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have h1 : (2 * n + 1 - (2 * p + 1) - 2) / 2 = n - p - 1 := by omega
    have h2 : (2 * n + 1 + (2 * p + 1)) / 2 - 1 = n + p := by omega
    have h3 : 2 * n + 1 + 3 * (2 * p + 1) + 2 = 2 * (n + 3 * p + 3) := by omega
    rw [h1, h2, h3]
    ring
  have hrefl :
      ∑ p ∈ Finset.range n,
          ((n + 3 * p + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p - 1) * ((n + p).choose (2 * p + 1) : ℝ) =
        ∑ q ∈ Finset.range n,
          (4 * (n : ℝ) * ((2 : ℝ) ^ q * ((2 * n - 1 - q).choose q : ℝ)) -
            3 * ((q : ℝ) * (2 : ℝ) ^ q * ((2 * n - 1 - q).choose q : ℝ))) := by
    rw [sum_range_reflect_amphi]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : n - (n - 1 - q) - 1 = q := by omega
    have h2 : n + (n - 1 - q) = 2 * n - 1 - q := by omega
    have h3 : 2 * (n - 1 - q) + 1 = (2 * n - 1 - q) - q := by omega
    have h4' : ((n + 3 * (n - 1 - q) + 3 : ℕ) : ℝ) = 4 * (n : ℝ) - 3 * (q : ℝ) := by
      have hnat : n + 3 * (n - 1 - q) + 3 + 3 * q = 4 * n := by omega
      have hreal : ((n + 3 * (n - 1 - q) + 3 : ℕ) : ℝ) + 3 * (q : ℝ) = 4 * (n : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [h1, h2, h3, Nat.choose_symm (by omega), h4']
    ring
  have h4_real :
      (4 : ℝ) * ((∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus : ℕ) : ℝ) =
        2 * ∑ p ∈ Finset.range n,
          ((n + 3 * p + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p - 1) *
            ((n + p).choose (2 * p + 1) : ℝ) := by
    exact_mod_cast h4
  rw [hrefl, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    lemma_2_2_alpha_two n, lemma_2_3_alpha n, four_pow_real_eq_two_pow_two_mul_amphi] at h4_real
  have h36_real :
      (36 : ℝ) * ((∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus : ℕ) : ℝ) + 8 =
        (12 * (n : ℝ) + 8) * (2 : ℝ) ^ (2 * n) := by
    linarith
  have h36_nat :
      36 * (∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus) + 8 =
        (12 * n + 8) * 2 ^ (2 * n) := by
    exact_mod_cast h36_real
  omega

/-! ### Up-to-mirror Ernst–Sumners count (Theorem 5.1) -/

/-- Closed-form count of $2$-bridge knots with crossing number `c ≥ 3` up to mirror image. -/
theorem theorem_5_1_ernst_sumners_up_to_mirror {c : ℕ} (hc : 3 ≤ c) :
    (TKStar c : ℝ) =
      if c % 4 = 0 then ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2)) / 3
      else if c % 4 = 1 then ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2)) / 3
      else if c % 4 = 2 then ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1) / 3
      else ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1) / 3 := by
  set n := c / 4
  have hdiv : c = 4 * n + c % 4 := (Nat.div_add_mod c 4).symm
  have hmod : c % 4 < 4 := Nat.mod_lt c (by omega)
  split_ifs with h0 h1 h2
  · have hc4 : c = 4 * n := by omega
    have hn : 1 ≤ n := by omega
    have hburn : (2 : ℝ) * (TKStar (4 * n) : ℝ) =
        (TK (4 * n) : ℝ) + ((amphicheiralWithCrossings (4 * n)).card : ℝ) := by
      exact_mod_cast two_mul_TKStar_eq (4 * n)
    have hTK := TK_even_real (k := 2 * n) (by omega)
    have h4n : 2 * (2 * n) = 4 * n := by omega
    rw [h4n] at hTK
    have hamp :
        (3 : ℝ) * ((amphicheiralWithCrossings (4 * n)).card : ℝ) =
          (2 : ℝ) ^ (2 * n - 1) + 1 := by
      exact_mod_cast three_mul_card_amphicheiral_mod4_zero hn
    have hp1 : (2 : ℝ) ^ (4 * n - 2) = 2 * (2 : ℝ) ^ (4 * n - 3) := by
      have hexp : 4 * n - 2 = (4 * n - 3) + 1 := by omega
      rw [hexp, pow_succ']
    have hp2 : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ ((4 * n - 4) / 2) := by
      have hexp : 2 * n - 1 = (4 * n - 4) / 2 + 1 := by omega
      rw [hexp, pow_succ']
    rw [hc4]
    rw [hp1] at hTK
    rw [hp2] at hamp
    linarith
  · have hc4 : c = 4 * n + 1 := by omega
    have hn : 1 ≤ n := by omega
    have hburn : (2 : ℝ) * (TKStar (4 * n + 1) : ℝ) = (TK (4 * n + 1) : ℝ) := by
      exact_mod_cast two_mul_TKStar_of_odd (c := 4 * n + 1) ⟨2 * n, by omega⟩
    have hTK := TK_mod4_one_real hn
    have hp1 : (2 : ℝ) ^ (4 * n - 1) = 2 * (2 : ℝ) ^ (4 * n + 1 - 3) := by
      have hexp : 4 * n - 1 = (4 * n + 1 - 3) + 1 := by omega
      rw [hexp, pow_succ']
    have hp2 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ ((4 * n + 1 - 3) / 2) := by
      have hexp : 2 * n = (4 * n + 1 - 3) / 2 + 1 := by omega
      rw [hexp, pow_succ']
    rw [hc4]
    rw [hp1, hp2] at hTK
    linarith
  · have hc4 : c = 4 * n + 2 := by omega
    have hn : 1 ≤ n := by omega
    have hburn : (2 : ℝ) * (TKStar (4 * n + 2) : ℝ) =
        (TK (4 * n + 2) : ℝ) + ((amphicheiralWithCrossings (4 * n + 2)).card : ℝ) := by
      exact_mod_cast two_mul_TKStar_eq (4 * n + 2)
    have hTK := TK_even_real (k := 2 * n + 1) (by omega)
    have h4n2 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
    rw [h4n2] at hTK
    have hamp_nat := three_mul_card_amphicheiral_mod4_two hn
    have hpow_ge : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
    have hamp_add : 3 * (amphicheiralWithCrossings (4 * n + 2)).card + 1 = 2 ^ (2 * n) := by omega
    have hamp :
        (3 : ℝ) * ((amphicheiralWithCrossings (4 * n + 2)).card : ℝ) + 1 = (2 : ℝ) ^ (2 * n) := by
      exact_mod_cast hamp_add
    have hp1 : (2 : ℝ) ^ (4 * n + 2 - 2) = 2 * (2 : ℝ) ^ (4 * n + 2 - 3) := by
      have hexp : 4 * n + 2 - 2 = (4 * n + 2 - 3) + 1 := by omega
      rw [hexp, pow_succ']
    have hp2 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ ((4 * n + 2 - 4) / 2) := by
      have hexp : 2 * n = (4 * n + 2 - 4) / 2 + 1 := by omega
      rw [hexp, pow_succ']
    rw [hc4]
    rw [hp1] at hTK
    rw [hp2] at hamp
    linarith
  · have hc4 : c = 4 * n + 3 := by omega
    have hburn : (2 : ℝ) * (TKStar (4 * n + 3) : ℝ) = (TK (4 * n + 3) : ℝ) := by
      exact_mod_cast two_mul_TKStar_of_odd (c := 4 * n + 3) ⟨2 * n + 1, by omega⟩
    have hTK := TK_mod4_three_real n
    have hp1 : (2 : ℝ) ^ (4 * n + 1) = 2 * (2 : ℝ) ^ (4 * n + 3 - 3) := by
      have hexp : 4 * n + 1 = (4 * n + 3 - 3) + 1 := by omega
      rw [hexp, pow_succ']
    have hp2 : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ ((4 * n + 3 - 3) / 2) := by
      have hexp : 2 * n + 1 = (4 * n + 3 - 3) / 2 + 1 := by omega
      rw [hexp, pow_succ']
    rw [hc4]
    rw [hp1, hp2] at hTK
    linarith

/-- Positivity of `TKStar c` for all crossing numbers `c ≥ 3`. -/
theorem TKStar_pos {c : ℕ} (hc : 3 ≤ c) : 0 < TKStar c := by
  have hreal : (0 : ℝ) < (TKStar c : ℝ) := by
    rw [theorem_5_1_ernst_sumners_up_to_mirror hc]
    split_ifs with h0 h1 h2
    · positivity
    · positivity
    · have hge : (1 : ℝ) ≤ (2 : ℝ) ^ ((c - 4) / 2) := by
        exact_mod_cast Nat.one_le_pow ((c - 4) / 2) 2 (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (c - 3) := by positivity
      linarith
    · positivity
  exact_mod_cast hreal

/-! ### Up-to-mirror total genus (Proposition 5.2) -/

/-- Closed-form total genus of $2$-bridge knots with crossing number `c ≥ 3` up to mirror image. -/
theorem proposition_5_2_total_genus_up_to_mirror {c : ℕ} (hc : 3 ≤ c) :
    (TGStar c : ℝ) =
      if c % 4 = 0 then
        ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) +
          (3 * (c : ℝ) + 2) * (2 : ℝ) ^ ((c - 2) / 2) - 8) / 72
      else if c % 4 = 1 then
        ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) +
          (3 * (c : ℝ) + 5) * (2 : ℝ) ^ ((c - 1) / 2) + 8) / 72
      else if c % 4 = 2 then
        ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) +
          (3 * (c : ℝ) + 2) * (2 : ℝ) ^ ((c - 2) / 2) - 24) / 72
      else
        ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) +
          (3 * (c : ℝ) + 5) * (2 : ℝ) ^ ((c - 1) / 2) + 24) / 72 := by
  set n := c / 4
  have hdiv : c = 4 * n + c % 4 := (Nat.div_add_mod c 4).symm
  have hmod : c % 4 < 4 := Nat.mod_lt c (by omega)
  split_ifs with h0 h1 h2
  · have hc4 : c = 4 * n := by omega
    have hn : 1 ≤ n := by omega
    have hburn : (2 : ℝ) * (TGStar (4 * n) : ℝ) =
        (TG (4 * n) : ℝ) + ((∑ K ∈ amphicheiralWithCrossings (4 * n), K.genus : ℕ) : ℝ) := by
      exact_mod_cast two_mul_TGStar_eq (4 * n)
    have hTG := TG_even_real (k := 2 * n) (by omega)
    have h4n : 2 * (2 * n) = 4 * n := by omega
    rw [h4n] at hTG
    have hamp :
        (36 : ℝ) * ((∑ K ∈ amphicheiralWithCrossings (4 * n), K.genus : ℕ) : ℝ) =
          (12 * (n : ℝ) + 2) * (2 : ℝ) ^ (2 * n - 1) + 8 := by
      exact_mod_cast thirty_six_mul_sum_genus_amphicheiral_mod4_zero hn
    have hexp : (4 * n - 2) / 2 = 2 * n - 1 := by omega
    rw [hc4, hexp]
    push_cast at hTG ⊢
    linarith
  · have hc4 : c = 4 * n + 1 := by omega
    have hn : 1 ≤ n := by omega
    have hburn : (2 : ℝ) * (TGStar (4 * n + 1) : ℝ) = (TG (4 * n + 1) : ℝ) := by
      exact_mod_cast two_mul_TGStar_of_odd (c := 4 * n + 1) ⟨2 * n, by omega⟩
    have hTG := TG_mod4_one_real hn
    have he1 : 4 * n + 1 - 2 = 4 * n - 1 := by omega
    have he2 : (4 * n + 1 - 1) / 2 = 2 * n := by omega
    rw [hc4, he1, he2]
    linarith
  · have hc4 : c = 4 * n + 2 := by omega
    have hn : 1 ≤ n := by omega
    have hburn :
        (2 : ℝ) * (TGStar (4 * n + 2) : ℝ) =
          (TG (4 * n + 2) : ℝ) +
            ((∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus : ℕ) : ℝ) := by
      exact_mod_cast two_mul_TGStar_eq (4 * n + 2)
    have hTG := TG_even_real (k := 2 * n + 1) (by omega)
    have h4n2 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
    rw [h4n2] at hTG
    have hamp_nat := thirty_six_mul_sum_genus_amphicheiral_mod4_two hn
    have hpow_ge : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
    have hamp_ge : 8 ≤ (12 * n + 8) * 2 ^ (2 * n) := by nlinarith
    have hamp_add :
        36 * (∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus) + 8 =
          (12 * n + 8) * 2 ^ (2 * n) := by omega
    have hamp :
        (36 : ℝ) * ((∑ K ∈ amphicheiralWithCrossings (4 * n + 2), K.genus : ℕ) : ℝ) + 8 =
          (12 * (n : ℝ) + 8) * (2 : ℝ) ^ (2 * n) := by
      exact_mod_cast hamp_add
    have hexp : (4 * n + 2 - 2) / 2 = 2 * n := by omega
    rw [hc4, hexp]
    push_cast at hTG ⊢
    linarith
  · have hc4 : c = 4 * n + 3 := by omega
    have hburn : (2 : ℝ) * (TGStar (4 * n + 3) : ℝ) = (TG (4 * n + 3) : ℝ) := by
      exact_mod_cast two_mul_TGStar_of_odd (c := 4 * n + 3) ⟨2 * n + 1, by omega⟩
    have hTG := TG_mod4_three_real n
    have he1 : 4 * n + 3 - 2 = 4 * n + 1 := by omega
    have he2 : (4 * n + 3 - 1) / 2 = 2 * n + 1 := by omega
    rw [hc4, he1, he2]
    linarith

/-! ### Up-to-mirror average genus and asymptotics (Theorem 5.3) -/

/-- Closed-form average genus of $2$-bridge knots with crossing number `c ≥ 3` up to mirror
image. -/
theorem theorem_5_3_avg_genus_up_to_mirror {c : ℕ} (hc : 3 ≤ c) :
    avgGenusStar c =
      if c % 4 = 0 then
        (1 / 4 : ℝ) * c + 1 / 12 +
          ((2 : ℝ) ^ ((c - 4) / 2) - 4) / (3 * ((2 : ℝ) ^ (c - 1) + (2 : ℝ) ^ (c / 2)))
      else if c % 4 = 1 then
        (1 / 4 : ℝ) * c + 1 / 12 + 1 / (3 * (2 : ℝ) ^ ((c - 3) / 2))
      else if c % 4 = 2 then
        (1 / 4 : ℝ) * c + 1 / 12 +
          ((2 : ℝ) ^ ((c - 4) / 2) + 3 * (c : ℝ) - 11) /
            (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1))
      else
        (1 / 4 : ℝ) * c + 1 / 12 +
          ((2 : ℝ) ^ ((c + 1) / 2) - 3 * (c : ℝ) + 11) /
            (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1)) := by
  have hTK_pos : (0 : ℝ) < (TKStar c : ℝ) := by exact_mod_cast TKStar_pos hc
  have hTK_ne : (TKStar c : ℝ) ≠ 0 := hTK_pos.ne'
  have hTK := theorem_5_1_ernst_sumners_up_to_mirror hc
  have hTG := proposition_5_2_total_genus_up_to_mirror hc
  rw [congrFun avgGenusStar_def c]
  split_ifs with h0 h1 h2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hTK hTG
    have hden_ne : (3 : ℝ) * ((2 : ℝ) ^ (c - 1) + (2 : ℝ) ^ (c / 2)) ≠ 0 := by positivity
    have hp1 : (2 : ℝ) ^ (c - 2) = 2 * (2 : ℝ) ^ (c - 3) := by
      have : c - 2 = (c - 3) + 1 := by omega
      rw [this, pow_succ']
    have hp2 : (2 : ℝ) ^ (c - 1) = 4 * (2 : ℝ) ^ (c - 3) := by
      have : c - 1 = (c - 3) + 2 := by omega
      rw [this, pow_add]
      ring
    have hp3 : (2 : ℝ) ^ ((c - 2) / 2) = 2 * (2 : ℝ) ^ ((c - 4) / 2) := by
      have : (c - 2) / 2 = (c - 4) / 2 + 1 := by omega
      rw [this, pow_succ']
    have hp4 : (2 : ℝ) ^ (c / 2) = 4 * (2 : ℝ) ^ ((c - 4) / 2) := by
      have : c / 2 = (c - 4) / 2 + 2 := by omega
      rw [this, pow_add]
      ring
    rw [div_eq_iff hTK_ne]
    apply mul_right_cancel₀ hden_ne
    rw [hTG, hTK, hp1, hp2, hp3, hp4]
    field_simp
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at hTK hTG
    have hden_ne : (3 : ℝ) * (2 : ℝ) ^ ((c - 3) / 2) ≠ 0 := by positivity
    have hp1 : (2 : ℝ) ^ (c - 2) = 2 * (2 : ℝ) ^ (c - 3) := by
      have : c - 2 = (c - 3) + 1 := by omega
      rw [this, pow_succ']
    have hp2 : (2 : ℝ) ^ ((c - 1) / 2) = 2 * (2 : ℝ) ^ ((c - 3) / 2) := by
      have : (c - 1) / 2 = (c - 3) / 2 + 1 := by omega
      rw [this, pow_succ']
    have hp3 : (2 : ℝ) ^ (c - 3) = (2 : ℝ) ^ ((c - 3) / 2) * (2 : ℝ) ^ ((c - 3) / 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_eq_iff hTK_ne]
    apply mul_right_cancel₀ hden_ne
    rw [hTG, hTK, hp1, hp2, hp3]
    field_simp
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hTK hTG
    have hden0 : (2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1 ≠ 0 := by linarith
    have hden_ne : 12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1) ≠ 0 := by
      exact mul_ne_zero (by norm_num) hden0
    have hp1 : (2 : ℝ) ^ (c - 2) = 2 * (2 : ℝ) ^ (c - 3) := by
      have : c - 2 = (c - 3) + 1 := by omega
      rw [this, pow_succ']
    have hp2 : (2 : ℝ) ^ ((c - 2) / 2) = 2 * (2 : ℝ) ^ ((c - 4) / 2) := by
      have : (c - 2) / 2 = (c - 4) / 2 + 1 := by omega
      rw [this, pow_succ']
    rw [div_eq_iff hTK_ne]
    apply mul_right_cancel₀ hden_ne
    rw [hTG, hTK, hp1, hp2]
    field_simp [hden0]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hTK hTG
    have hden_ne : 12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1) ≠ 0 := by positivity
    have hp1 : (2 : ℝ) ^ (c - 2) = 2 * (2 : ℝ) ^ (c - 3) := by
      have : c - 2 = (c - 3) + 1 := by omega
      rw [this, pow_succ']
    have hp2 : (2 : ℝ) ^ ((c - 1) / 2) = 2 * (2 : ℝ) ^ ((c - 3) / 2) := by
      have : (c - 1) / 2 = (c - 3) / 2 + 1 := by omega
      rw [this, pow_succ']
    have hp3 : (2 : ℝ) ^ ((c + 1) / 2) = 4 * (2 : ℝ) ^ ((c - 3) / 2) := by
      have : (c + 1) / 2 = (c - 3) / 2 + 2 := by omega
      rw [this, pow_add]
      ring
    rw [div_eq_iff hTK_ne]
    apply mul_right_cancel₀ hden_ne
    rw [hTG, hTK, hp1, hp2, hp3]
    field_simp
    ring

private theorem le_two_pow_half_sub_two {c : ℕ} (hc : 10 ≤ c) : c ≤ 2 ^ ((c - 2) / 2) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases h12 : c < 12
    · interval_cases c <;> decide
    · have hc2 : 10 ≤ c - 2 := by omega
      have hprev := ih (c - 2) (by omega) hc2
      have hexp : (c - 2) / 2 = (c - 2 - 2) / 2 + 1 := by omega
      rw [hexp, pow_succ']
      omega

private theorem avgGenusStar_sub_bounds {c : ℕ} (hc : 10 ≤ c) :
    0 ≤ avgGenusStar c - ((1 / 4 : ℝ) * c + 1 / 12) ∧
      avgGenusStar c - ((1 / 4 : ℝ) * c + 1 / 12) ≤ (1 / 2 : ℝ) ^ ((c - 4) / 2) := by
  rw [theorem_5_3_avg_genus_up_to_mirror (by omega)]
  have hcle : (c : ℝ) ≤ (2 : ℝ) ^ ((c - 2) / 2) := by
    exact_mod_cast le_two_pow_half_sub_two hc
  have hhalf : (1 / 2 : ℝ) ^ ((c - 4) / 2) = ((2 : ℝ) ^ ((c - 4) / 2))⁻¹ := by
    rw [one_div, inv_pow]
  rw [hhalf]
  split_ifs with h0 h1 h2
  · have hsub : (1 / 4 : ℝ) * c + 1 / 12 +
        ((2 : ℝ) ^ ((c - 4) / 2) - 4) / (3 * ((2 : ℝ) ^ (c - 1) + (2 : ℝ) ^ (c / 2))) -
        ((1 / 4 : ℝ) * c + 1 / 12) =
        ((2 : ℝ) ^ ((c - 4) / 2) - 4) / (3 * ((2 : ℝ) ^ (c - 1) + (2 : ℝ) ^ (c / 2))) := by ring
    rw [hsub]
    have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ ((c - 4) / 2) := by
      have hnat : 2 ^ 2 ≤ 2 ^ ((c - 4) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have : (4 : ℕ) ≤ 2 ^ ((c - 4) / 2) := by omega
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < 3 * ((2 : ℝ) ^ (c - 1) + (2 : ℝ) ^ (c / 2)) := by positivity
    refine ⟨div_nonneg (by linarith) hden_pos.le, ?_⟩
    rw [div_le_iff₀ hden_pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hpow_le : (2 : ℝ) ^ ((c - 4) / 2) * (2 : ℝ) ^ ((c - 4) / 2) ≤ (2 : ℝ) ^ (c - 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c / 2) := by positivity
    nlinarith
  · have hsub : (1 / 4 : ℝ) * c + 1 / 12 + 1 / (3 * (2 : ℝ) ^ ((c - 3) / 2)) -
        ((1 / 4 : ℝ) * c + 1 / 12) = 1 / (3 * (2 : ℝ) ^ ((c - 3) / 2)) := by ring
    rw [hsub]
    have hden_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ ((c - 3) / 2) := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hden_pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hpow_le : (2 : ℝ) ^ ((c - 4) / 2) ≤ (2 : ℝ) ^ ((c - 3) / 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · have hsub : (1 / 4 : ℝ) * c + 1 / 12 +
        ((2 : ℝ) ^ ((c - 4) / 2) + 3 * (c : ℝ) - 11) /
          (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1)) -
        ((1 / 4 : ℝ) * c + 1 / 12) =
        ((2 : ℝ) ^ ((c - 4) / 2) + 3 * (c : ℝ) - 11) /
          (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1)) := by ring
    rw [hsub]
    have hc10 : (10 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((c - 4) / 2) := by
      exact_mod_cast Nat.one_le_pow ((c - 4) / 2) 2 (by omega)
    have hden_pos : (0 : ℝ) < 12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1) := by
      have : (0 : ℝ) < (2 : ℝ) ^ (c - 3) := by positivity
      linarith
    have hnum_nonneg : 0 ≤ (2 : ℝ) ^ ((c - 4) / 2) + 3 * (c : ℝ) - 11 := by linarith
    refine ⟨div_nonneg hnum_nonneg hden_pos.le, ?_⟩
    rw [div_le_iff₀ hden_pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hpow_eq :
        (2 : ℝ) ^ ((c - 2) / 2) * (2 : ℝ) ^ ((c - 4) / 2) = (2 : ℝ) ^ (c - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow_le : (2 : ℝ) ^ ((c - 4) / 2) ≤ (2 : ℝ) ^ ((c - 2) / 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos_half : (0 : ℝ) ≤ (2 : ℝ) ^ ((c - 4) / 2) := by positivity
    nlinarith
  · have hsub : (1 / 4 : ℝ) * c + 1 / 12 +
        ((2 : ℝ) ^ ((c + 1) / 2) - 3 * (c : ℝ) + 11) /
          (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1)) -
        ((1 / 4 : ℝ) * c + 1 / 12) =
        ((2 : ℝ) ^ ((c + 1) / 2) - 3 * (c : ℝ) + 11) /
          (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1)) := by ring
    rw [hsub]
    have hc10 : (10 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hden_pos : (0 : ℝ) < 12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1) := by
      positivity
    have hp_up : (2 : ℝ) ^ ((c + 1) / 2) = 4 * (2 : ℝ) ^ ((c - 2) / 2) := by
      have : (c + 1) / 2 = (c - 2) / 2 + 2 := by omega
      rw [this, pow_add]
      ring
    have hnum_nonneg : 0 ≤ (2 : ℝ) ^ ((c + 1) / 2) - 3 * (c : ℝ) + 11 := by linarith
    refine ⟨div_nonneg hnum_nonneg hden_pos.le, ?_⟩
    rw [div_le_iff₀ hden_pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hpow_le :
        (2 : ℝ) ^ ((c - 2) / 2) * (2 : ℝ) ^ ((c - 4) / 2) ≤ (2 : ℝ) ^ (c - 3) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos_half : (0 : ℝ) ≤ (2 : ℝ) ^ ((c - 4) / 2) := by positivity
    have hpos_mid : (0 : ℝ) ≤ (2 : ℝ) ^ ((c - 3) / 2) := by positivity
    nlinarith

/-- Oblique asymptote: `avgGenusStar c - (c / 4 + 1 / 12) → 0` as `c → ∞`. -/
theorem theorem_5_3_oblique_asymptote :
    Filter.Tendsto (fun c : ℕ ↦ avgGenusStar c - ((1 / 4 : ℝ) * c + 1 / 12))
      Filter.atTop (nhds 0) := by
  have hidx : Filter.Tendsto (fun c : ℕ ↦ (c - 4) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b + 4, fun c hc ↦ by omega⟩
  have hpow :
      Filter.Tendsto (fun c : ℕ ↦ (1 / 2 : ℝ) ^ ((c - 4) / 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hidx
  refine squeeze_zero' ?_ ?_ hpow
  · exact Filter.eventually_atTop.mpr ⟨10, fun c hc ↦ (avgGenusStar_sub_bounds hc).1⟩
  · exact Filter.eventually_atTop.mpr ⟨10, fun c hc ↦ (avgGenusStar_sub_bounds hc).2⟩

/-- Asymptotic ratio: `avgGenusStar c / (c / 4 + 1 / 12) → 1` as `c → ∞`. -/
theorem theorem_5_3_asymptotic_ratio :
    Filter.Tendsto (fun c : ℕ ↦ avgGenusStar c / ((1 / 4 : ℝ) * c + 1 / 12))
      Filter.atTop (nhds 1) := by
  have hlin : Filter.Tendsto (fun c : ℕ ↦ (1 / 4 : ℝ) * c + 1 / 12) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun c : ℕ ↦ (1 / 4 : ℝ) * (c : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.atTop_add h1 tendsto_const_nhds
  have hinv :
      Filter.Tendsto (fun c : ℕ ↦ ((1 / 4 : ℝ) * c + 1 / 12)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlin
  have hmul :
      Filter.Tendsto
        (fun c : ℕ ↦ (avgGenusStar c - ((1 / 4 : ℝ) * c + 1 / 12)) *
          ((1 / 4 : ℝ) * c + 1 / 12)⁻¹)
        Filter.atTop (nhds (0 * 0)) :=
    theorem_5_3_oblique_asymptote.mul hinv
  have hadd :
      Filter.Tendsto
        (fun c : ℕ ↦ 1 + (avgGenusStar c - ((1 / 4 : ℝ) * c + 1 / 12)) *
          ((1 / 4 : ℝ) * c + 1 / 12)⁻¹)
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hmul
  refine hadd.congr fun c ↦ ?_
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * c + 1 / 12 := by positivity
  have hne : (1 / 4 : ℝ) * c + 1 / 12 ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-! ### Verification of Table 1 ($3 \le c \le 15$) -/

private theorem TK_eq_of_three_mul {c v : ℕ} (h : 3 * TK c = 3 * v) : TK c = v := by omega

private theorem TG_eq_of_thirty_six_mul {c v : ℕ} (h : 36 * TG c = 36 * v) : TG c = v := by omega

private theorem TKStar_eq_of_real {c v : ℕ} (h : (TKStar c : ℝ) = (v : ℝ)) : TKStar c = v := by
  exact_mod_cast h

private theorem TGStar_eq_of_real {c v : ℕ} (h : (TGStar c : ℝ) = (v : ℝ)) : TGStar c = v := by
  exact_mod_cast h

/-- Exact values of `TK c` for `3 ≤ c ≤ 15`. -/
theorem table_1_TK :
    TK 3 = 2 ∧ TK 4 = 1 ∧ TK 5 = 4 ∧ TK 6 = 5 ∧ TK 7 = 14 ∧ TK 8 = 21 ∧ TK 9 = 48 ∧
      TK 10 = 85 ∧ TK 11 = 182 ∧ TK 12 = 341 ∧ TK 13 = 704 ∧ TK 14 = 1365 ∧ TK 15 = 2774 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_three 0)
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_even (k := 2) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_one (n := 1) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_even (k := 3) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_three 1)
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_even (k := 4) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_one (n := 2) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_even (k := 5) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_three 2)
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_even (k := 6) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_one (n := 3) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_even (k := 7) (by omega))
  · exact TK_eq_of_three_mul (by simpa using three_mul_TK_mod4_three 3)

/-- Exact values of `TG c` for `3 ≤ c ≤ 15`. -/
theorem table_1_TG :
    TG 3 = 2 ∧ TG 4 = 1 ∧ TG 5 = 6 ∧ TG 6 = 8 ∧ TG 7 = 26 ∧ TG 8 = 44 ∧ TG 9 = 114 ∧
      TG 10 = 220 ∧ TG 11 = 518 ∧ TG 12 = 1052 ∧ TG 13 = 2354 ∧ TG 14 = 4892 ∧
      TG 15 = 10646 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_three 0)
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_even (k := 2) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_one (n := 1) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_even (k := 3) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_three 1)
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_even (k := 4) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_one (n := 2) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_even (k := 5) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_three 2)
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_even (k := 6) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_one (n := 3) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_even (k := 7) (by omega))
  · exact TG_eq_of_thirty_six_mul (by simpa using thirty_six_mul_TG_mod4_three 3)

/-- Exact values of `avgGenus c` for `3 ≤ c ≤ 15`. -/
theorem table_1_avgGenus :
    avgGenus 3 = 1 ∧ avgGenus 4 = 1 ∧ avgGenus 5 = 3 / 2 ∧ avgGenus 6 = 8 / 5 ∧
      avgGenus 7 = 13 / 7 ∧ avgGenus 8 = 44 / 21 ∧ avgGenus 9 = 19 / 8 ∧
      avgGenus 10 = 44 / 17 ∧ avgGenus 11 = 37 / 13 ∧ avgGenus 12 = 1052 / 341 ∧
      avgGenus 13 = 107 / 32 ∧ avgGenus 14 = 4892 / 1365 ∧ avgGenus 15 = 5323 / 1387 := by
  rcases table_1_TK with ⟨k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩
  rcases table_1_TG with ⟨g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩
  simp only [avgGenus_def, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15,
    g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
  norm_num

/-- Exact values of `TKStar c` for `3 ≤ c ≤ 15`. -/
theorem table_1_TKStar :
    TKStar 3 = 1 ∧ TKStar 4 = 1 ∧ TKStar 5 = 2 ∧ TKStar 6 = 3 ∧ TKStar 7 = 7 ∧ TKStar 8 = 12 ∧
      TKStar 9 = 24 ∧ TKStar 10 = 45 ∧ TKStar 11 = 91 ∧ TKStar 12 = 176 ∧ TKStar 13 = 352 ∧
      TKStar 14 = 693 ∧ TKStar 15 = 1387 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact TKStar_eq_of_real (by rw [theorem_5_1_ernst_sumners_up_to_mirror (by omega)]; norm_num)

/-- Exact values of `TGStar c` for `3 ≤ c ≤ 15`. -/
theorem table_1_TGStar :
    TGStar 3 = 1 ∧ TGStar 4 = 1 ∧ TGStar 5 = 3 ∧ TGStar 6 = 5 ∧ TGStar 7 = 13 ∧ TGStar 8 = 25 ∧
      TGStar 9 = 57 ∧ TGStar 10 = 117 ∧ TGStar 11 = 259 ∧ TGStar 12 = 543 ∧ TGStar 13 = 1177 ∧
      TGStar 14 = 2485 ∧ TGStar 15 = 5323 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact TGStar_eq_of_real (by rw [proposition_5_2_total_genus_up_to_mirror (by omega)]; norm_num)

/-- Exact values of `avgGenusStar c` for `3 ≤ c ≤ 15`. -/
theorem table_1_avgGenusStar :
    avgGenusStar 3 = 1 ∧ avgGenusStar 4 = 1 ∧ avgGenusStar 5 = 3 / 2 ∧ avgGenusStar 6 = 5 / 3 ∧
      avgGenusStar 7 = 13 / 7 ∧ avgGenusStar 8 = 25 / 12 ∧ avgGenusStar 9 = 19 / 8 ∧
      avgGenusStar 10 = 13 / 5 ∧ avgGenusStar 11 = 37 / 13 ∧ avgGenusStar 12 = 543 / 176 ∧
      avgGenusStar 13 = 107 / 32 ∧ avgGenusStar 14 = 355 / 99 ∧
      avgGenusStar 15 = 5323 / 1387 := by
  rcases table_1_TKStar with ⟨k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩
  rcases table_1_TGStar with ⟨g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩
  simp only [avgGenusStar_def, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15,
    g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
  norm_num

end

end Papers.arxiv_2204_09238
