module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2204_05287.GeneralPatternBound

import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Limit Points of $A_v(0, d) / d$ and Dyadic Formulas (`arxiv-2204.05287`)

Limit points of $(A_v(0, d) / d)_{d \ge 1}$, asymptotic and exact dyadic formulas for $A_v(0, d_k)$
along $d_k = 2^{l + j} (2^k + 1) m$, and the exact table of $(C_v, B_v)$ for $|v| \le 4$ from
Bartosz Sobolewski, *On monochromatic arithmetic progressions in binary words associated with
pattern sequences* (`arXiv:2204.05287v2`).

## Main declarations
- `Papers.arxiv_2204_05287.exists_isLimitCongSolution_of_isNonZeroPattern`,
  `Papers.arxiv_2204_05287.patternConstC_pos_of_isNonZeroPattern`,
  `Papers.arxiv_2204_05287.patternConstC_lt_one_of_isNonZeroPattern`,
  `Papers.arxiv_2204_05287.patternWord_dyadic_mul_iff_isLimitCongSolution`,
  `Papers.arxiv_2204_05287.patternProgLenFrom_zero_dyadic_asymptotic`,
  `Papers.arxiv_2204_05287.tendsto_patternProgLenFrom_zero_dyadic_div`,
  `Papers.arxiv_2204_05287.tendsto_patternProgLenFrom_zero_dyadic_div_ennreal`,
  `Papers.arxiv_2204_05287.patternProgLenFrom_zero_dyadic_exact`,
  `Papers.arxiv_2204_05287.patternProgLenFrom_zero_dyadic_exact_rat`.
- `Papers.arxiv_2204_05287.mapClusterPt_patternProgLenFrom_zero_div`,
  `Papers.arxiv_2204_05287.mapClusterPt_patternProgLenFrom_zero_div_ennreal`,
  `Papers.arxiv_2204_05287.table_patternConstC_B_length_le_four`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- :
  `exists_isLimitCongSolution_of_isNonZeroPattern`, `patternConstC_pos_of_isNonZeroPattern`,
  `patternConstC_lt_one_of_isNonZeroPattern`, `patternWord_dyadic_mul_iff_isLimitCongSolution`,
  `patternProgLenFrom_zero_dyadic_asymptotic`, `tendsto_patternProgLenFrom_zero_dyadic_div`,
  `tendsto_patternProgLenFrom_zero_dyadic_div_ennreal`, `patternProgLenFrom_zero_dyadic_exact`,
  `patternProgLenFrom_zero_dyadic_exact_rat`.
- , : `mapClusterPt_patternProgLenFrom_zero_div`,
  `mapClusterPt_patternProgLenFrom_zero_div_ennreal`, `table_patternConstC_B_length_le_four`.

## Formalization Notes
None. -/

public section
open scoped ENNReal Topology
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Word-Occurrence Helpers and Solutions to  -/

private lemma trailingZeros_eq_leadingZeros_reverse' (v : List Bool) :
    trailingZeros v = leadingZeros v.reverse := by rw [trailingZeros_def, leadingZeros_def]
private lemma leadingZeros_reverse' (v : List Bool) :
    leadingZeros v.reverse = trailingZeros v := (trailingZeros_eq_leadingZeros_reverse' v).symm
private lemma trailingZeros_reverse' (v : List Bool) :
    trailingZeros v.reverse = leadingZeros v := by
  rw [trailingZeros_eq_leadingZeros_reverse', List.reverse_reverse]
/-- If no slice of `w` of length `v.length` equals `v`, then `v` occurs `0` times in `w`. -/
lemma wordOccurrenceCount_eq_zero_of_forall {v w : List Bool}
    (h : ∀ k, k + v.length ≤ w.length → (w.drop k).take v.length ≠ v) :
    InfiniteWord.wordOccurrenceCount v w = 0 := by
  rw [InfiniteWord.wordOccurrenceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hle, heq⟩; exact h k hle heq
/-- If `v ≠ []` occurs in `w` at a unique index `k₀`, then `wordOccurrenceCount v w = 1`. -/
lemma wordOccurrenceCount_eq_one_of_unique {v w : List Bool} {k₀ : ℕ}
    (hv : v ≠ []) (hfit : k₀ + v.length ≤ w.length) (hmatch : (w.drop k₀).take v.length = v)
    (huniq : ∀ k, k + v.length ≤ w.length → (w.drop k).take v.length = v → k = k₀) :
    InfiniteWord.wordOccurrenceCount v w = 1 := by
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
  rw [InfiniteWord.wordOccurrenceCount_def]
  have hset : ((Finset.range w.length).filter
      fun k ↦ k + v.length ≤ w.length ∧ (w.drop k).take v.length = v) = {k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨_, hf, hm⟩ ↦ huniq k hf hm, fun hk ↦ by subst hk; exact ⟨by omega, hfit, hmatch⟩⟩
  rw [hset, Finset.card_singleton]
/-- A pattern starting with `false` does not occur in `1^{|v|-1} ++ r` when `|r| ≤ |v| - 1`. -/
lemma wordOccurrenceCount_replicate_true_append_eq_zero {v r : List Bool}
    (hv : 1 ≤ v.length) (hv0 : v[0]? = some false) (hr : r.length ≤ v.length - 1) :
    InfiniteWord.wordOccurrenceCount v (List.replicate (v.length - 1) true ++ r) = 0 := by
  refine wordOccurrenceCount_eq_zero_of_forall fun k hfit hmatch ↦ ?_
  have hk_lt : k < v.length - 1 := by simp at hfit; omega
  have hget := congrArg (·[0]?) hmatch
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, add_zero,
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate, hv0] at hget
  simp [hk_lt] at hget
private lemma isLimitCongSolution_reverse_iff (v x y : List Bool) :
    IsLimitCongSolution v.reverse y.reverse x.reverse ↔ IsLimitCongSolution v x y := by
  simp only [isLimitCongSolution_iff, List.length_reverse, leadingZeros_reverse',
    trailingZeros_reverse']
  have h1 : InfiniteWord.wordOccurrenceCount v.reverse
      (List.replicate (trailingZeros v) false ++ y.reverse) =
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (trailingZeros v) false) := by
    rw [← wordOccurrenceCount_reverse v, List.reverse_append, List.reverse_replicate]
  have h2 : InfiniteWord.wordOccurrenceCount v.reverse (x.reverse ++ y.reverse) =
      InfiniteWord.wordOccurrenceCount v (y ++ x) := by
    rw [← wordOccurrenceCount_reverse v, List.reverse_append]
  have h3 : InfiniteWord.wordOccurrenceCount v.reverse
      (x.reverse ++ List.replicate (leadingZeros v) false) =
      InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ x) := by
    rw [← wordOccurrenceCount_reverse v, List.reverse_append, List.reverse_replicate]
  rw [h1, h2, h3]; constructor <;> intro ⟨h1', h2', h3'⟩ <;> exact ⟨h2', h1', by omega⟩
private lemma wordOccurrenceCount_cons_false_lead {v c : List Bool} (hv : true ∈ v) :
    InfiniteWord.wordOccurrenceCount v (false :: List.replicate (leadingZeros v) false ++ c) =
      InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ c) := by
  obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp hv
  set lz := leadingZeros v; set rest := List.replicate lz false ++ c
  change InfiniteWord.wordOccurrenceCount v ([false] ++ rest) = _
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, List.length_append, List.length_singleton,
    Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]
  have h0 : ¬ (0 + v.length ≤ 1 + rest.length ∧ (([false] ++ rest).drop 0).take v.length = v) := by
    rintro ⟨_, heq⟩; have hlhs := congrArg (·[lz]?) heq
    have hlt_v : lz < v.length := by
      have hlen := congrArg List.length hv_eq
      have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
      simp only [List.length_append, List.length_replicate] at hlen; omega
    have hw_eq : ([false] ++ rest).drop 0 = List.replicate (lz + 1) false ++ c := by
      simp [rest, List.replicate_succ]
    have hv_idx : v[lz]? = some true := by
      have hv_lz : v = List.replicate lz false ++ (u ++ List.replicate (trailingZeros v) false) :=
        by simpa [lz, List.append_assoc] using hv_eq
      rw [hv_lz, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      cases u with
      | nil => simp at hu_head
      | cons b us => simp only [List.head?_cons, Option.some.injEq] at hu_head; subst hu_head; simp
    rw [hw_eq, List.getElem?_take_of_lt hlt_v, List.getElem?_append_left (by simp),
      List.getElem?_replicate, hv_idx] at hlhs; simp at hlhs
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdrop : ([false] ++ rest).drop (1 + j) = rest.drop j := by simp [Nat.add_comm 1 j]
  rw [hdrop]; exact if_congr (and_congr_left' (by omega)) rfl rfl
private lemma wordOccurrenceCount_replicate_false_append_lead {v c : List Bool} (hv : true ∈ v)
    (t : ℕ) :
    InfiniteWord.wordOccurrenceCount v
      (List.replicate t false ++ List.replicate (leadingZeros v) false ++ c) =
      InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ c) := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [show List.replicate (t + 1) false ++ List.replicate (leadingZeros v) false ++ c =
        false :: List.replicate (leadingZeros v) false ++ (List.replicate t false ++ c) by
      simp only [List.replicate_succ, List.cons_append, List.append_assoc]; congr 1
      rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add,
        Nat.add_comm],
      wordOccurrenceCount_cons_false_lead hv,
      show List.replicate (leadingZeros v) false ++ (List.replicate t false ++ c) =
        List.replicate t false ++ List.replicate (leadingZeros v) false ++ c by
        rw [← List.append_assoc, ← List.replicate_add, ← List.replicate_add, Nat.add_comm], ih]
private lemma wordOccurrenceCount_append_replicate_false_trail {v c : List Bool} (hv : true ∈ v)
    (t : ℕ) :
    InfiniteWord.wordOccurrenceCount v
      (c ++ List.replicate (trailingZeros v) false ++ List.replicate t false) =
      InfiniteWord.wordOccurrenceCount v (c ++ List.replicate (trailingZeros v) false) := by
  rw [← wordOccurrenceCount_reverse v, ← wordOccurrenceCount_reverse v (c ++ _)]
  simpa [List.reverse_append, List.reverse_replicate, leadingZeros_reverse', List.append_assoc,
    Nat.add_comm] using
    wordOccurrenceCount_replicate_false_append_lead (c := c.reverse) (List.mem_reverse.mpr hv) t
/-- A pattern `v` containing `true` with `i = leadingZeros v ≥ 1` occurs once in `0^{i-1} ++ v`. -/
lemma wordOccurrenceCount_lead_self_pred {v : List Bool} (hv : true ∈ v)
    (hi : 1 ≤ leadingZeros v) :
    InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v - 1) false ++ v) = 1 := by
  obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp hv
  set i := leadingZeros v; set j := trailingZeros v
  have hv_len : v.length = i + u.length + j := by
    have := congrArg List.length hv_eq; simp at this; omega
  have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
  have hvi : v[i]? = some true := by
    rw [show v = List.replicate i false ++ (u ++ List.replicate j false) by
      simpa [i, j, List.append_assoc] using hv_eq,
      List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    cases u with
    | nil => simp at hu_head
    | cons b us => simp only [List.head?_cons, Option.some.injEq] at hu_head; subst hu_head; simp
  refine wordOccurrenceCount_eq_one_of_unique (k₀ := i - 1)
    (List.ne_nil_of_length_pos (by omega)) (by simp) (by simp) fun k hfit hmatch ↦ ?_
  have hle : k ≤ i - 1 := by simp at hfit; omega
  by_contra hne; have hget := congrArg (·[i]?) hmatch
  rw [show List.replicate (i - 1) false ++ v =
      List.replicate (2 * i - 1) false ++ (u ++ List.replicate j false) by
    rw [hv_eq]; simp only [← List.append_assoc, ← List.replicate_add]
    rw [show i - 1 + i = 2 * i - 1 by omega, List.append_assoc],
    List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate, hvi] at hget
  simp [show k + i < 2 * i - 1 by omega] at hget
private lemma exists_isLimitCongSolution_of_leadingZeros_pos {v : List Bool}
    (hv : IsNonZeroPattern v) (hi : 1 ≤ leadingZeros v) :
    ∃ x y : List Bool, IsLimitCongSolution v x y := by
  have ⟨hv2, htrue⟩ := isNonZeroPattern_iff.mp hv
  obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp htrue
  set i := leadingZeros v; set j := trailingZeros v
  have hv_len : v.length = i + u.length + j := by
    have := congrArg List.length hv_eq
    simp only [List.length_append, List.length_replicate] at this; omega
  have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
  set x := List.replicate (i - 1) false ++ u ++ List.replicate j false
  set y := List.replicate (v.length - 1) true
  have hx_len : x.length = v.length - 1 := by simp [x]; omega
  have hv0 : v[0]? = some false := by
    rw [hv_eq, show i = (i - 1) + 1 by omega, List.replicate_succ]; simp
  have hc1 : InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) = 1 := by
    have hcat : List.replicate i false ++ x = List.replicate (i - 1) false ++ v := by
      simp only [x]; rw [hv_eq]; simp only [← List.append_assoc, ← List.replicate_add]
      congr 3; omega
    rw [hcat]; exact wordOccurrenceCount_lead_self_pred htrue hi
  have hc2 := wordOccurrenceCount_replicate_true_append_eq_zero (by omega) hv0 hx_len.le
  have hc3 := wordOccurrenceCount_replicate_true_append_eq_zero (by omega) hv0
    (r := List.replicate j false) (by simp; omega)
  exact ⟨x, y, isLimitCongSolution_iff.mpr ⟨hx_len, by simp [y], by simp [i, j, y, hc1, hc2, hc3]⟩⟩
/-- Every pattern `v ∈ V` (`IsNonZeroPattern v`) admits a solution to the congruence
`|0^i x|_v + |y x|_v + |y 0^j|_v ≡ 1 (mod 2)`. -/
theorem exists_isLimitCongSolution_of_isNonZeroPattern {v : List Bool} (hv : IsNonZeroPattern v) :
    ∃ x y : List Bool, IsLimitCongSolution v x y := by
  have ⟨hv2, htrue⟩ := isNonZeroPattern_iff.mp hv
  by_cases hi : 1 ≤ leadingZeros v
  · exact exists_isLimitCongSolution_of_leadingZeros_pos hv hi
  · by_cases hj : 1 ≤ trailingZeros v
    · have hv_rev : IsNonZeroPattern v.reverse :=
        isNonZeroPattern_iff.mpr ⟨by simpa using hv2, List.mem_reverse.mpr htrue⟩
      obtain ⟨x, y, hxy⟩ := exists_isLimitCongSolution_of_leadingZeros_pos hv_rev
        (by rwa [leadingZeros_reverse'])
      exact ⟨y.reverse, x.reverse, (isLimitCongSolution_reverse_iff v y.reverse x.reverse).mp
        (by simpa using hxy)⟩
    · have hi0 : leadingZeros v = 0 := by omega
      have hj0 : trailingZeros v = 0 := by omega
      have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hv_last : v[v.length - 1]? = some true := by
        have hgl := trailingZeros_eq_zero_iff.mp hj0
        cases h : v.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) hv_ne
        | some b => cases b <;> [exact absurd h hgl; rw [← h, List.getLast?_eq_getElem?]]
      set y := v.take (v.length - 1)
      set x := v.drop (v.length - 1) ++ List.replicate (v.length - 2) false
      have hy_len : y.length = v.length - 1 := by simp [y]
      have hx_len : x.length = v.length - 1 := by simp [x]; omega
      have hyx : y ++ x = v ++ List.replicate (v.length - 2) false := by
        simp only [y, x, ← List.append_assoc, List.take_append_drop]
      have hc1 : InfiniteWord.wordOccurrenceCount v x = 0 :=
        wordOccurrenceCount_eq_zero_of_lt (by omega)
      have hc3 : InfiniteWord.wordOccurrenceCount v y = 0 :=
        wordOccurrenceCount_eq_zero_of_lt (by omega)
      have hc2 : InfiniteWord.wordOccurrenceCount v (y ++ x) = 1 := by
        rw [hyx]; refine wordOccurrenceCount_eq_one_of_unique (k₀ := 0) hv_ne (by simp) (by simp) ?_
        intro k hfit hmatch; by_contra hk0
        have hget := congrArg (·[v.length - 1]?) hmatch
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          List.getElem?_append_right (by omega), List.getElem?_replicate, hv_last] at hget
        simp [show k + (v.length - 1) - v.length < v.length - 2 by simp at hfit; omega] at hget
      exact ⟨x, y, isLimitCongSolution_iff.mpr ⟨hx_len, hy_len, by simp [hi0, hj0, hc1, hc2, hc3]⟩⟩
private lemma not_isLimitCongSolution_replicate_false {v y : List Bool} (hv : IsNonZeroPattern v) :
    ¬ IsLimitCongSolution v (List.replicate (v.length - 1) false) y := by
  have ⟨hv2, htrue⟩ := isNonZeroPattern_iff.mp hv; intro hsol
  have ⟨_, _, hmod⟩ := isLimitCongSolution_iff.mp hsol
  obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp htrue
  set i := leadingZeros v; set j := trailingZeros v
  have hv_len : v.length = i + u.length + j := by
    have := congrArg List.length hv_eq
    simp only [List.length_append, List.length_replicate] at this; omega
  have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
  have hj_le : j ≤ v.length - 1 := by omega
  have hc1 : InfiniteWord.wordOccurrenceCount v
      (List.replicate i false ++ List.replicate (v.length - 1) false) = 0 := by
    refine wordOccurrenceCount_eq_zero_of_forall fun k _ hmatch ↦ ?_
    have hsub : true ∈ List.replicate i false ++ List.replicate (v.length - 1) false :=
      List.mem_of_mem_drop (List.mem_of_mem_take (hmatch.symm ▸ htrue))
    simp at hsub
  have hc2 : InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (v.length - 1) false) =
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate j false) := by
    rw [show List.replicate (v.length - 1) false =
        List.replicate j false ++ List.replicate (v.length - 1 - j) false by
      rw [← List.replicate_add, Nat.add_sub_cancel' hj_le], ← List.append_assoc]
    exact wordOccurrenceCount_append_replicate_false_trail htrue (v.length - 1 - j)
  rw [hc1, hc2] at hmod; omega
private lemma binWordVal_minLimitCongPair_fst_pos {v : List Bool} (hv : IsNonZeroPattern v) :
    0 < binWordVal (minLimitCongPair v).1 := by
  have hsol := (minLimitCongPair_spec (exists_isLimitCongSolution_of_isNonZeroPattern hv)).1
  have hsol' := isLimitCongSolution_iff.mp hsol
  by_contra h0; push Not at h0
  have hrep : (minLimitCongPair v).1 = List.replicate (v.length - 1) false :=
    binWordVal_inj_of_length_eq (by rw [hsol'.1, List.length_replicate])
      (by simp [Nat.eq_zero_of_le_zero h0])
  rw [hrep] at hsol; exact not_isLimitCongSolution_replicate_false hv hsol
/-- The constant $C_v$ is strictly positive for every $v \in V$. -/
theorem patternConstC_pos_of_isNonZeroPattern {v : List Bool} (hv : IsNonZeroPattern v) :
    0 < patternConstC v := by
  rw [patternConstC_of_isNonZeroPattern hv]
  exact div_pos (Nat.cast_pos.mpr (binWordVal_minLimitCongPair_fst_pos hv)) (by positivity)
/-- The constant $C_v$ is strictly less than $1$ for every $v \in V$. -/
theorem patternConstC_lt_one_of_isNonZeroPattern {v : List Bool} (hv : IsNonZeroPattern v) :
    patternConstC v < 1 := by
  have ⟨hv2, _⟩ := isNonZeroPattern_iff.mp hv
  rw [patternConstC_of_isNonZeroPattern hv, div_lt_one (by positivity)]
  have hsol := isLimitCongSolution_iff.mp
    (minLimitCongPair_spec (exists_isLimitCongSolution_of_isNonZeroPattern hv)).1
  have hlt : binWordVal (minLimitCongPair v).1 < 2 ^ (v.length - 1) := by
    simpa [hsol.1] using binWordVal_lt_two_pow (minLimitCongPair v).1
  exact_mod_cast lt_of_lt_of_le hlt (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

/-! ### 2. Dyadic Asymptotic and Exact Formulas -/

private lemma binExpansion_mul_two_pow_of_pos {a n : ℕ} (hn : 0 < n) :
    binExpansion (2 ^ a * n) = binExpansion n ++ List.replicate a false := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, binExpansion_two_mul_of_pos (by positivity), ih, List.append_assoc,
      ← List.replicate_succ']
/-- Exact congruence criterion for `patternWord v (d_k * n)` along `d_k = 2^(l+j) * (2^k + 1) * m`
(`1 ≤ n`, `m * n < 2^k`, `2 * v.length - 2 ≤ k`). -/
theorem patternWord_dyadic_mul_iff_isLimitCongSolution {v : List Bool} (hv : IsNonZeroPattern v)
    {l m k n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (hmn : m * n < 2 ^ k) (hk : 2 * v.length - 2 ≤ k) :
    patternWord v (2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m * n) = true ↔
      IsLimitCongSolution v ((paddedBinWord k (m * n)).take (v.length - 1))
        ((paddedBinWord k (m * n)).drop (k - (v.length - 1))) := by
  have ⟨hv2, htrue⟩ := isNonZeroPattern_iff.mp hv
  set i := leadingZeros v; set j := trailingZeros v; set w := paddedBinWord k (m * n)
  set x := w.take (v.length - 1); set z := (w.drop (v.length - 1)).take (k - 2 * (v.length - 1))
  set y := w.drop (k - (v.length - 1))
  have hw_len : w.length = k := length_paddedBinWord k (m * n)
  have hx_len : x.length = v.length - 1 := by simp [x, hw_len]; omega
  have hy_len : y.length = v.length - 1 := by simp [y, hw_len]; omega
  have hw_split : w = x ++ z ++ y := by
    have h2 := List.take_append_drop (k - 2 * (v.length - 1)) (w.drop (v.length - 1))
    rw [List.drop_drop, show v.length - 1 + (k - 2 * (v.length - 1)) = k - (v.length - 1) by omega]
      at h2
    rw [List.append_assoc, h2, List.take_append_drop]
  have hmn_pos : 0 < m * n := Nat.mul_pos hm (by omega)
  have hbe : binExpansion (2 ^ (l + j) * (2 ^ k + 1) * m * n) =
      binExpansion (m * n) ++ w ++ List.replicate (l + j) false := by
    rw [show 2 ^ (l + j) * (2 ^ k + 1) * m * n = 2 ^ (l + j) * (2 ^ k * (m * n) + m * n) by ring,
      binExpansion_mul_two_pow_of_pos (by positivity), binExpansion_two_pow_mul_add hmn_pos hmn]
  have hcnt : patternCount v (2 ^ (l + j) * (2 ^ k + 1) * m * n) =
      InfiniteWord.wordOccurrenceCount v
        (List.replicate i false ++ w ++ w ++ List.replicate (l + j) false) := by
    simp only [patternCount_def, htrue, ↓reduceIte, hbe]
    have hpad : w = List.replicate (k - (binExpansion (m * n)).length) false ++
        binExpansion (m * n) := paddedBinWord_eq_replicate_append_binExpansion hmn
    set t := k - (binExpansion (m * n)).length
    have heq2 : List.replicate i false ++ w ++ w ++ List.replicate (l + j) false =
        List.replicate t false ++ List.replicate i false ++
          (binExpansion (m * n) ++ w ++ List.replicate (l + j) false) := by
      rw [show List.replicate i false ++ w =
          List.replicate t false ++ List.replicate i false ++ binExpansion (m * n) by
        rw [hpad, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add,
          Nat.add_comm i t]]
      simp [List.append_assoc]
    rw [heq2, wordOccurrenceCount_replicate_false_append_lead htrue t]
  have htrail_eq : InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (l + j) false) =
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate j false) := by
    rw [show l + j = j + l by omega, List.replicate_add, ← List.append_assoc]
    exact wordOccurrenceCount_append_replicate_false_trail htrue l
  have hsplit_cnt : InfiniteWord.wordOccurrenceCount v
      (List.replicate i false ++ w ++ w ++ List.replicate (l + j) false) =
      InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) +
      2 * InfiniteWord.wordOccurrenceCount v w +
      InfiniteWord.wordOccurrenceCount v (y ++ x) +
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate j false) := by
    have h1 := wordOccurrenceCount_append_mid_of_length_eq hv2 hx_len (List.replicate i false)
      (z ++ y ++ (x ++ z ++ y) ++ List.replicate (l + j) false)
    have h2 := wordOccurrenceCount_append_mid_of_length_eq hv2 hy_len (x ++ z)
      (x ++ z ++ y ++ List.replicate (l + j) false)
    have h3 := wordOccurrenceCount_append_mid_of_length_eq hv2 hx_len y
      (z ++ y ++ List.replicate (l + j) false)
    have h4 := wordOccurrenceCount_append_mid_of_length_eq hv2 hy_len (x ++ z)
      (List.replicate (l + j) false)
    have ha1 : List.replicate i false ++ w ++ w ++ List.replicate (l + j) false =
        List.replicate i false ++ x ++ (z ++ y ++ (x ++ z ++ y) ++ List.replicate (l + j) false) :=
      by rw [hw_split]; simp [List.append_assoc]
    have ha2 : x ++ (z ++ y ++ (x ++ z ++ y) ++ List.replicate (l + j) false) =
        x ++ z ++ y ++ (x ++ z ++ y ++ List.replicate (l + j) false) := by simp [List.append_assoc]
    have ha3 : y ++ (x ++ z ++ y ++ List.replicate (l + j) false) =
        y ++ x ++ (z ++ y ++ List.replicate (l + j) false) := by simp [List.append_assoc]
    have ha4 : x ++ (z ++ y ++ List.replicate (l + j) false) =
        x ++ z ++ y ++ List.replicate (l + j) false := by simp [List.append_assoc]
    rw [ha1, h1, ha2, h2, ha3, h3, ha4, h4, ← hw_split, htrail_eq]; omega
  rw [patternWord_def, decide_eq_true_iff, isLimitCongSolution_iff, hcnt, hsplit_cnt]
  simp only [hx_len, hy_len, true_and, i, j]; omega
private lemma exists_cong_mul_in_interval {m M r : ℕ} (hm : Odd m) (hr : r < 2 ^ M) (A : ℕ) :
    ∃ n : ℕ, A ≤ m * n ∧ m * n < A + 2 ^ M * m ∧ (m * n) % 2 ^ M = r := by
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  have hcop : Nat.Coprime (2 ^ M) m := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
    Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hdvd)).pow_left M
  set q₀ := (A + m - 1) / m
  have hdm : m * q₀ + (A + m - 1) % m = A + m - 1 := Nat.div_add_mod (A + m - 1) m
  have hq₀_lo : A ≤ m * q₀ := by have := Nat.mod_lt (A + m - 1) hm_pos; omega
  have hq₀_hi : m * q₀ < A + m := by omega
  let f : Fin (2 ^ M) → Fin (2 ^ M) := fun j ↦
    ⟨(m * (q₀ + j.1)) % 2 ^ M, Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hmod : (m * (q₀ + j₁.1)) % 2 ^ M = (m * (q₀ + j₂.1)) % 2 ^ M := congrArg Fin.val hfeq
    wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
    · exact (this hfeq.symm hmod.symm (le_of_not_ge hle)).symm
    have hcong : m * (q₀ + j₁.1) ≡ m * (q₀ + j₁.1) + m * (j₂.1 - j₁.1) [MOD 2 ^ M] := by
      rwa [show m * (q₀ + j₁.1) + m * (j₂.1 - j₁.1) = m * (q₀ + j₂.1) by zify [hle]; ring]
    have h0 : 0 ≡ m * (j₂.1 - j₁.1) [MOD 2 ^ M] := by
      simpa using Nat.ModEq.add_left_cancel' (m * (q₀ + j₁.1)) hcong
    have hzero := Nat.eq_zero_of_dvd_of_lt
      (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0.symm)) (by omega)
    exact Fin.ext (by omega)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  refine ⟨q₀ + j.1, hq₀_lo.trans (Nat.mul_le_mul_left m (Nat.le_add_right _ _)), ?_,
    congrArg Fin.val hj⟩
  have hj_le : j.1 + 1 ≤ 2 ^ M := j.2
  calc m * (q₀ + j.1) = m * q₀ + m * j.1 := by ring
    _ < A + m + m * j.1 := by omega
    _ = A + (j.1 + 1) * m := by ring
    _ ≤ A + 2 ^ M * m := Nat.add_le_add_left (Nat.mul_le_mul_right m hj_le) A
private lemma binWordVal_take_paddedBinWord {k a n : ℕ} (hn : n < 2 ^ k) :
    binWordVal ((paddedBinWord k n).take a) = n / 2 ^ (k - a) := by
  have hval := congrArg binWordVal (List.take_append_drop a (paddedBinWord k n))
  rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hn, binWordVal_append] at hval
  have hdrop_len : ((paddedBinWord k n).drop a).length = k - a := by simp
  have hdrop_lt : binWordVal ((paddedBinWord k n).drop a) < 2 ^ (k - a) := by
    simpa [hdrop_len] using binWordVal_lt_two_pow ((paddedBinWord k n).drop a)
  rw [hdrop_len] at hval
  have hdiv := Nat.mul_add_div (show 0 < 2 ^ (k - a) by positivity)
    (binWordVal ((paddedBinWord k n).take a)) (binWordVal ((paddedBinWord k n).drop a))
  rw [hval, Nat.div_eq_of_lt hdrop_lt, add_zero] at hdiv; exact hdiv.symm
private lemma binWordVal_drop_paddedBinWord {k a n : ℕ} (ha : a ≤ k) (hn : n < 2 ^ k) :
    binWordVal ((paddedBinWord k n).drop (k - a)) = n % 2 ^ a := by
  have hval := congrArg binWordVal (List.take_append_drop (k - a) (paddedBinWord k n))
  rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hn, binWordVal_append] at hval
  have hdrop_len : ((paddedBinWord k n).drop (k - a)).length = a := by simp; omega
  have hdrop_lt : binWordVal ((paddedBinWord k n).drop (k - a)) < 2 ^ a := by
    simpa [hdrop_len] using binWordVal_lt_two_pow ((paddedBinWord k n).drop (k - a))
  rw [hdrop_len] at hval
  conv_rhs => rw [← hval]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hdrop_lt]
private lemma dyadic_progLen_sandwich {v : List Bool} (hv : IsNonZeroPattern v) {l m k : ℕ}
    (hm : Odd m) (hk : 2 * v.length - 2 ≤ k) (hmk : m < 2 ^ (k - (2 * v.length - 2))) :
    let d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
    2 ^ (k - v.length + 1) * binWordVal (minLimitCongPair v).1 ≤
        m * (patternProgLenFrom v 0 d).toNat ∧
      m * (patternProgLenFrom v 0 d).toNat <
        2 ^ (k - v.length + 1) * binWordVal (minLimitCongPair v).1 + 2 ^ (v.length - 1) * m := by
  intro d; have ⟨hv2, _⟩ := isNonZeroPattern_iff.mp hv
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hd_pos : 1 ≤ d := Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hm_pos
  obtain ⟨hsol, hmin⟩ := minLimitCongPair_spec (exists_isLimitCongSolution_of_isNonZeroPattern hv)
  have ⟨hx_len, hy_len, _⟩ := isLimitCongSolution_iff.mp hsol
  set xmin := (minLimitCongPair v).1; set ymin := (minLimitCongPair v).2
  have hxmin_pos : 0 < binWordVal xmin := binWordVal_minLimitCongPair_fst_pos hv
  have hxmin_lt : binWordVal xmin < 2 ^ (v.length - 1) := by
    simpa [hx_len] using binWordVal_lt_two_pow xmin
  have hymin_lt : binWordVal ymin < 2 ^ (v.length - 1) := by
    simpa [hy_len] using binWordVal_lt_two_pow ymin
  have hgap : 2 ^ (v.length - 1) * m < 2 ^ (k - v.length + 1) := by
    calc 2 ^ (v.length - 1) * m < 2 ^ (v.length - 1) * 2 ^ (k - (2 * v.length - 2)) :=
          Nat.mul_lt_mul_of_pos_left hmk (by positivity)
      _ = 2 ^ (k - v.length + 1) := by rw [← pow_add]; congr 1; omega
  obtain ⟨n₀, hn₀_lo, hn₀_hi, hn₀_mod⟩ :=
    exists_cong_mul_in_interval hm hymin_lt (2 ^ (k - v.length + 1) * binWordVal xmin)
  have hmn₀_lt : m * n₀ < 2 ^ k := by
    calc m * n₀ < 2 ^ (k - v.length + 1) * binWordVal xmin + 2 ^ (v.length - 1) * m := hn₀_hi
      _ < 2 ^ (k - v.length + 1) * (binWordVal xmin + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ 2 ^ (k - v.length + 1) * 2 ^ (v.length - 1) := Nat.mul_le_mul_left _ hxmin_lt
      _ = 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hn₀_pos : 1 ≤ n₀ := by
    by_contra! h0; rw [show n₀ = 0 by omega, mul_zero] at hn₀_lo
    have : 0 < 2 ^ (k - v.length + 1) * binWordVal xmin := Nat.mul_pos (by positivity) hxmin_pos
    omega
  have hx_n₀ : (paddedBinWord k (m * n₀)).take (v.length - 1) = xmin := by
    refine binWordVal_inj_of_length_eq (by simp [hx_len]; omega) ?_
    rw [binWordVal_take_paddedBinWord hmn₀_lt,
      show k - (v.length - 1) = k - v.length + 1 by omega]
    have hlt_step : m * n₀ < 2 ^ (k - v.length + 1) * (binWordVal xmin + 1) := by
      rw [mul_add, mul_one]; omega
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by simpa [mul_comm] using hlt_step)))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hn₀_lo))
  have hy_n₀ : (paddedBinWord k (m * n₀)).drop (k - (v.length - 1)) = ymin :=
    binWordVal_inj_of_length_eq (by simp [hy_len]; omega)
      (by rw [binWordVal_drop_paddedBinWord (by omega) hmn₀_lt, hn₀_mod])
  have hw_n₀ : patternWord v (d * n₀) = true :=
    (patternWord_dyadic_mul_iff_isLimitCongSolution hv hm_pos hn₀_pos hmn₀_lt hk).mpr
      (by rw [hx_n₀, hy_n₀]; exact hsol)
  have hfin : patternProgLenFrom v 0 d ≠ ⊤ := patternProgLenFrom_ne_top hv_ne hd_pos
  set N := (patternProgLenFrom v 0 d).toNat
  have hcoe : (N : ℕ∞) = patternProgLenFrom v 0 d := ENat.natCast_toNat hfin
  have hN_ge1 : 1 ≤ N := by
    have h1 := one_le_monoProgLenFrom (patternWord v) 0 d
    rw [← patternProgLenFrom_def, ← hcoe] at h1; exact_mod_cast h1
  have hN_spec := (monoProgLenFrom_eq_natCast_iff hN_ge1).mp
    (by rw [← patternProgLenFrom_def, hcoe])
  have hN_le : N ≤ n₀ := by
    have hle : patternProgLenFrom v 0 d ≤ (n₀ : ℕ∞) := by
      rw [patternProgLenFrom_def, monoProgLenFrom_le_natCast_iff]
      refine ⟨n₀, hn₀_pos, le_rfl, ?_⟩
      rw [zero_add, mul_comm n₀ d, hw_n₀, patternWord_zero hv_ne]; decide
    rw [← hcoe] at hle; exact_mod_cast hle
  have hN_true : patternWord v (d * N) = true := by
    have hne := hN_spec.2; rw [zero_add, mul_comm N d, patternWord_zero hv_ne] at hne
    cases h : patternWord v (d * N) <;> simp_all
  have hmN_lt : m * N < 2 ^ k := lt_of_le_of_lt (Nat.mul_le_mul_left m hN_le) hmn₀_lt
  have hsol_N := (patternWord_dyadic_mul_iff_isLimitCongSolution hv hm_pos hN_ge1 hmN_lt hk).mp
    hN_true
  have hval_le : binWordVal xmin ≤ binWordVal ((paddedBinWord k (m * N)).take (v.length - 1)) :=
    (wordLexLe_iff_binWordVal_le (by simp [hx_len]; omega)).mp (hmin _ _ hsol_N).1
  rw [binWordVal_take_paddedBinWord hmN_lt,
    show k - (v.length - 1) = k - v.length + 1 by omega] at hval_le
  have hlo : 2 ^ (k - v.length + 1) * binWordVal xmin ≤ m * N := by
    have := (Nat.le_div_iff_mul_le (by positivity)).mp hval_le; linarith
  exact ⟨hlo, lt_of_le_of_lt (Nat.mul_le_mul_left m hN_le) hn₀_hi⟩
/-- Asymptotic formula: for every `v ∈ V`, `l : ℕ`, and odd `m`,
along `d_k = 2^{l + j} (2^k + 1) m`, `|A_v(0, d_k) - (C_v / (2^l m^2)) d_k| ≤ K` for a constant
`K : ℚ` depending only on `v, l, m`. -/
theorem patternProgLenFrom_zero_dyadic_asymptotic {v : List Bool} (hv : IsNonZeroPattern v)
    (l m : ℕ) (hm : Odd m) :
    ∃ K : ℚ, ∀ k : ℕ,
      let d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
      |((patternProgLenFrom v 0 d).toNat : ℚ) -
        (patternConstC v / (2 ^ l * (m : ℚ) ^ 2)) * (d : ℚ)| ≤ K := by
  have ⟨hv2, _⟩ := isNonZeroPattern_iff.mp hv
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  have hm_q : (0 : ℚ) < m := Nat.cast_pos.mpr hm_pos
  set K₀ := 2 * v.length + m
  let err : ℕ → ℚ := fun k ↦
    let d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
    |((patternProgLenFrom v 0 d).toNat : ℚ) -
      (patternConstC v / (2 ^ l * (m : ℚ) ^ 2)) * (d : ℚ)|
  let K_init : ℚ := (Finset.range K₀).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ err
  refine ⟨max (2 ^ (v.length - 1) : ℚ) K_init, fun k ↦ ?_⟩
  by_cases hk : k < K₀
  · exact (Finset.le_sup' err (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  · push Not at hk
    have hmk : m < 2 ^ (k - (2 * v.length - 2)) :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := m))
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    obtain ⟨hlo, hhi⟩ := dyadic_progLen_sandwich hv hm (by omega) hmk
    set d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
    set N := (patternProgLenFrom v 0 d).toNat; set xval := binWordVal (minLimitCongPair v).1
    have hx_lt : xval < 2 ^ (v.length - 1) := by
      have hsol := isLimitCongSolution_iff.mp
        (minLimitCongPair_spec (exists_isLimitCongSolution_of_isNonZeroPattern hv)).1
      simpa [xval, hsol.1] using binWordVal_lt_two_pow (minLimitCongPair v).1
    have hlin : (patternConstC v / (2 ^ l * (m : ℚ) ^ 2)) * (d : ℚ) =
        ((2 ^ (k - v.length + 1) * xval : ℕ) : ℚ) / (m : ℚ) +
          (xval : ℚ) / ((2 : ℚ) ^ (v.length - 1) * (m : ℚ)) := by
      rw [patternConstC_of_isNonZeroPattern hv]
      have hd_q : (d : ℚ) = (2 : ℚ) ^ l * (2 : ℚ) ^ trailingZeros v *
          ((2 : ℚ) ^ k + 1) * (m : ℚ) := by dsimp [d]; push_cast; rw [pow_add]
      have hpow_d : (2 : ℚ) ^ (trailingZeros v + v.length - 1) =
          (2 : ℚ) ^ trailingZeros v * (2 : ℚ) ^ (v.length - 1) := by rw [← pow_add]; congr 1; omega
      have hpow_k : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - v.length + 1) * (2 : ℚ) ^ (v.length - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hd_q, hpow_d, hpow_k]; push_cast; field_simp; ring
    have hlo_q : ((2 ^ (k - v.length + 1) * xval : ℕ) : ℚ) / (m : ℚ) ≤ (N : ℚ) := by
      rw [div_le_iff₀ hm_q]; exact_mod_cast (by simpa [mul_comm] using hlo)
    have hhi_q : (N : ℚ) < ((2 ^ (k - v.length + 1) * xval : ℕ) : ℚ) / (m : ℚ) +
        (2 : ℚ) ^ (v.length - 1) := by
      rw [lt_iff_not_ge]; intro hge; have h1 := mul_le_mul_of_nonneg_left hge hm_q.le
      rw [show (m : ℚ) * (((2 ^ (k - v.length + 1) * xval : ℕ) : ℚ) / (m : ℚ) +
          (2 : ℚ) ^ (v.length - 1)) =
          ((2 ^ (k - v.length + 1) * xval + 2 ^ (v.length - 1) * m : ℕ) : ℚ) by
        push_cast; field_simp] at h1
      have hnat : 2 ^ (k - v.length + 1) * xval + 2 ^ (v.length - 1) * m ≤ m * N := by
        exact_mod_cast h1
      omega
    have hrem_nn : 0 ≤ (xval : ℚ) / ((2 : ℚ) ^ (v.length - 1) * (m : ℚ)) := by positivity
    have hrem_le : (xval : ℚ) / ((2 : ℚ) ^ (v.length - 1) * (m : ℚ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (xval : ℚ) ≤ (2 : ℚ) ^ (v.length - 1) := by exact_mod_cast hx_lt.le
      have h2 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
      nlinarith
    have h1_le_pow : (1 : ℚ) ≤ (2 : ℚ) ^ (v.length - 1) := by
      exact_mod_cast (Nat.one_le_two_pow (n := v.length - 1))
    refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_max_left _ _)
    · change -((2 : ℚ) ^ (v.length - 1)) ≤ (N : ℚ) - _; rw [hlin]; linarith
    · change (N : ℚ) - _ ≤ (2 : ℚ) ^ (v.length - 1); rw [hlin]; linarith
/-- Exact `ℕ∞` formula for `m = 1`: for `v ∈ V` and
`k ≥ 2 * v.length - 2`, `A_v(0, 2^{l + j} (2^k + 1)) = 2^{k - |v| + 1} [x_min]_2 + [y_min]_2`. -/
theorem patternProgLenFrom_zero_dyadic_exact {v : List Bool} (hv : IsNonZeroPattern v)
    {l k : ℕ} (hk : 2 * v.length - 2 ≤ k) :
    patternProgLenFrom v 0 (2 ^ (l + trailingZeros v) * (2 ^ k + 1)) =
      ((2 ^ (k - v.length + 1) * binWordVal (minLimitCongPair v).1 +
        binWordVal (minLimitCongPair v).2 : ℕ) : ℕ∞) := by
  have ⟨hv2, _⟩ := isNonZeroPattern_iff.mp hv
  set d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1)
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hsol, hmin⟩ := minLimitCongPair_spec (exists_isLimitCongSolution_of_isNonZeroPattern hv)
  have ⟨hx_len, hy_len, _⟩ := isLimitCongSolution_iff.mp hsol
  set xmin := (minLimitCongPair v).1; set ymin := (minLimitCongPair v).2
  have hxmin_pos : 0 < binWordVal xmin := binWordVal_minLimitCongPair_fst_pos hv
  have hxmin_lt : binWordVal xmin < 2 ^ (v.length - 1) := by
    simpa [hx_len] using binWordVal_lt_two_pow xmin
  have hymin_lt : binWordVal ymin < 2 ^ (v.length - 1) := by
    simpa [hy_len] using binWordVal_lt_two_pow ymin
  have hpow_le : 2 ^ (v.length - 1) ≤ 2 ^ (k - v.length + 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  set n₀ := 2 ^ (k - v.length + 1) * binWordVal xmin + binWordVal ymin
  have hn₀_pos : 1 ≤ n₀ := by
    have := Nat.mul_pos (show 0 < 2 ^ (k - v.length + 1) by positivity) hxmin_pos; omega
  have hn₀_lt : n₀ < 2 ^ k := by
    calc n₀ < 2 ^ (k - v.length + 1) * (binWordVal xmin + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ 2 ^ (k - v.length + 1) * 2 ^ (v.length - 1) := Nat.mul_le_mul_left _ hxmin_lt
      _ = 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hsplit : 2 ^ (k - v.length + 1) = 2 ^ (v.length - 1) * 2 ^ (k - (2 * v.length - 2)) := by
    rw [← pow_add]; congr 1; omega
  have hmod_n₀ : n₀ % 2 ^ (v.length - 1) = binWordVal ymin := by
    rw [show n₀ = 2 ^ (v.length - 1) * (2 ^ (k - (2 * v.length - 2)) * binWordVal xmin) +
        binWordVal ymin by simp only [n₀]; rw [hsplit]; ring,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hymin_lt]
  have hdiv_n₀ : n₀ / 2 ^ (k - v.length + 1) = binWordVal xmin := by
    rw [show n₀ = 2 ^ (k - v.length + 1) * binWordVal xmin + binWordVal ymin from rfl,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (lt_of_lt_of_le hymin_lt hpow_le), add_zero]
  rw [patternProgLenFrom_def, monoProgLenFrom_eq_natCast_iff hn₀_pos]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [zero_add, patternWord_zero hv_ne, mul_comm i d]; by_contra hne
      have ht : patternWord v (d * 1 * i) = true := by
        rw [mul_one]; cases h : patternWord v (d * i) <;> simp_all
      have hmin_i := hmin _ _ ((patternWord_dyadic_mul_iff_isLimitCongSolution hv Nat.zero_lt_one
        (Nat.pos_of_ne_zero hi0) (by simpa using lt_trans hi hn₀_lt) hk).mp ht)
      set xi := (paddedBinWord k (1 * i)).take (v.length - 1)
      set yi := (paddedBinWord k (1 * i)).drop (k - (v.length - 1))
      have hxi_val : binWordVal xi = i / 2 ^ (k - v.length + 1) := by
        simpa [xi, show k - (v.length - 1) = k - v.length + 1 by omega] using
          binWordVal_take_paddedBinWord (k := k) (a := v.length - 1) (n := i) (lt_trans hi hn₀_lt)
      have hyi_val : binWordVal yi = i % 2 ^ (v.length - 1) := by
        simpa [yi] using binWordVal_drop_paddedBinWord (k := k) (a := v.length - 1) (n := i)
          (by omega) (lt_trans hi hn₀_lt)
      have hle_x : binWordVal xmin ≤ i / 2 ^ (k - v.length + 1) := by
        rw [← hxi_val]
        exact (wordLexLe_iff_binWordVal_le (by simp [xi, hx_len]; omega)).mp hmin_i.1
      have hdiv_i := Nat.div_add_mod i (2 ^ (k - v.length + 1))
      have hge_x : i / 2 ^ (k - v.length + 1) ≤ binWordVal xmin := by
        by_contra! hgt
        have := Nat.mul_le_mul_left (2 ^ (k - v.length + 1))
          (show binWordVal xmin + 1 ≤ i / 2 ^ (k - v.length + 1) by omega)
        have : n₀ < 2 ^ (k - v.length + 1) * (binWordVal xmin + 1) := by
          simp only [n₀]; rw [mul_add, mul_one]; omega
        omega
      have heq_x : i / 2 ^ (k - v.length + 1) = binWordVal xmin := le_antisymm hge_x hle_x
      have hxi_eq : xmin = xi :=
        binWordVal_inj_of_length_eq (by simp [xi, hx_len]; omega) (by rw [hxi_val, heq_x])
      have hle_y : binWordVal ymin ≤ i % 2 ^ (v.length - 1) := by
        rw [← hyi_val]
        exact (wordLexLe_iff_binWordVal_le (by simp [yi, hy_len]; omega)).mp (hmin_i.2 hxi_eq)
      have hrem_lt : i % 2 ^ (k - v.length + 1) < binWordVal ymin := by
        rw [heq_x] at hdiv_i; simp only [n₀] at hi; omega
      have hmod_eq : i % 2 ^ (v.length - 1) = i % 2 ^ (k - v.length + 1) := by
        conv_lhs => rw [show i = 2 ^ (v.length - 1) * (2 ^ (k - (2 * v.length - 2)) *
            (i / 2 ^ (k - v.length + 1))) + i % 2 ^ (k - v.length + 1) by
          rw [← mul_assoc, ← hsplit, hdiv_i]]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (lt_trans hrem_lt hymin_lt)]
      omega
  · rw [zero_add, patternWord_zero hv_ne, mul_comm n₀ d]
    have ht : patternWord v (d * 1 * n₀) = true := by
      rw [patternWord_dyadic_mul_iff_isLimitCongSolution hv Nat.zero_lt_one hn₀_pos
        (by simpa using hn₀_lt) hk,
        show (paddedBinWord k (1 * n₀)).take (v.length - 1) = xmin from
          binWordVal_inj_of_length_eq (by simp [hx_len]; omega) (by
            rw [one_mul, binWordVal_take_paddedBinWord hn₀_lt,
              show k - (v.length - 1) = k - v.length + 1 by omega, hdiv_n₀]),
        show (paddedBinWord k (1 * n₀)).drop (k - (v.length - 1)) = ymin from
          binWordVal_inj_of_length_eq (by simp [hy_len]; omega)
            (by simpa using (binWordVal_drop_paddedBinWord (by omega) hn₀_lt).trans hmod_n₀)]
      exact hsol
    rw [mul_one] at ht; rw [ht]; decide
/-- Exact rational linear formula for `m = 1`: for `v ∈ V` and
`k ≥ 2 * v.length - 2`, `A_v(0, d_k) = (C_v / 2^l) * d_k + B_v`. -/
theorem patternProgLenFrom_zero_dyadic_exact_rat {v : List Bool} (hv : IsNonZeroPattern v)
    {l k : ℕ} (hk : 2 * v.length - 2 ≤ k) :
    let d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1)
    ((patternProgLenFrom v 0 d).toNat : ℚ) =
      (patternConstC v / (2 : ℚ) ^ l) * (d : ℚ) + patternConstB v := by
  intro d; have ⟨hv2, _⟩ := isNonZeroPattern_iff.mp hv
  rw [patternProgLenFrom_zero_dyadic_exact hv hk, ENat.toNat_natCast, patternConstB_def,
    patternConstC_of_isNonZeroPattern hv,
    show (d : ℚ) = (2 : ℚ) ^ l * (2 : ℚ) ^ trailingZeros v * ((2 : ℚ) ^ k + 1) by
      dsimp [d]; push_cast; rw [pow_add],
    show (2 : ℚ) ^ (trailingZeros v + v.length - 1) =
      (2 : ℚ) ^ trailingZeros v * (2 : ℚ) ^ (v.length - 1) by rw [← pow_add]; congr 1; omega,
    show (2 : ℚ) ^ k = (2 : ℚ) ^ (k - v.length + 1) * (2 : ℚ) ^ (v.length - 1) by
      rw [← pow_add]; congr 1; omega]
  push_cast; field_simp; ring
/-- Real convergence along `d_k = 2^{l + j} (2^k + 1) m` to `C_v / (2^l m^2)`. -/
theorem tendsto_patternProgLenFrom_zero_dyadic_div {v : List Bool} (hv : IsNonZeroPattern v)
    (l m : ℕ) (hm : Odd m) :
    Filter.Tendsto
      (fun k : ℕ ↦
        let d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
        ((patternProgLenFrom v 0 d).toNat : ℝ) / (d : ℝ))
      Filter.atTop (nhds ((patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2))) := by
  obtain ⟨K, hK⟩ := patternProgLenFrom_zero_dyadic_asymptotic hv l m hm
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (K : ℝ) 1) / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  set d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
  have hd_ge : k < d := calc
    k < 2 ^ k + 1 := Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_succ_self _)
    _ ≤ 2 ^ (l + trailingZeros v) * (2 ^ k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d := Nat.le_mul_of_pos_right _ hm_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hKq : |((patternProgLenFrom v 0 d).toNat : ℝ) -
      ((patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2)) * (d : ℝ)| ≤ (K : ℝ) := by
    have := hK k; exact_mod_cast this
  rw [Real.dist_eq, show ((patternProgLenFrom v 0 d).toNat : ℝ) / (d : ℝ) -
      (patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2) =
      (((patternProgLenFrom v 0 d).toNat : ℝ) -
        ((patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2)) * (d : ℝ)) / (d : ℝ) by field_simp,
    abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]
  have hN_lt : max (K : ℝ) 1 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
  have hNd : (N : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_le_of_lt hk hd_ge)
  have := hKq.trans (le_max_left (K : ℝ) 1); nlinarith
/-- `ℝ≥0∞` convergence along `d_k = 2^{l + j} (2^k + 1) m` to `ENNReal.ofReal (C_v / (2^l m^2))`. -/
theorem tendsto_patternProgLenFrom_zero_dyadic_div_ennreal {v : List Bool}
    (hv : IsNonZeroPattern v) (l m : ℕ) (hm : Odd m) :
    Filter.Tendsto
      (fun k : ℕ ↦
        let d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
        ENat.toENNReal (patternProgLenFrom v 0 d) / (d : ℝ≥0∞))
      Filter.atTop (nhds (ENNReal.ofReal ((patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2)))) := by
  have ⟨hv2, _⟩ := isNonZeroPattern_iff.mp hv
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_patternProgLenFrom_zero_dyadic_div hv l m hm)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  set d := 2 ^ (l + trailingZeros v) * (2 ^ k + 1) * m
  have hd_pos : 1 ≤ d := Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hm_pos
  have hfin : patternProgLenFrom v 0 d ≠ ⊤ := patternProgLenFrom_ne_top hv_ne hd_pos
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hd_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.natCast_toNat hfin]
private lemma mapClusterPt_of_tendsto_comp {X : Type*} [TopologicalSpace X] {f : ℕ → X}
    {d : ℕ → ℕ} {L : X} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hf : Filter.Tendsto (f ∘ d) Filter.atTop (nhds L)) :
    MapClusterPt L Filter.atTop f := by
  rw [mapClusterPt_def, ClusterPt]
  exact Filter.neBot_of_le (le_inf hf (by rw [← Filter.map_map]; exact Filter.map_mono hd))
private lemma two_pow_padicValNat_mul_odd' {m : ℕ} (hm : m ≠ 0) :
    Odd (m.divMaxPow 2) ∧ 2 ^ padicValNat 2 m * m.divMaxPow 2 = m := by
  have hndvd : ¬ 2 ∣ m.divMaxPow 2 := Nat.not_dvd_divMaxPow Nat.one_lt_two hm
  exact ⟨Nat.not_even_iff_odd.mp fun he ↦ hndvd (even_iff_two_dvd.mp he),
    (mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 m)⟩
private lemma tendsto_dyadic_seq (a m' : ℕ) (hm' : 0 < m') :
    Filter.Tendsto (fun k ↦ 2 ^ a * (2 ^ k + 1) * m') Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ ?_⟩
  calc b ≤ k := hk
    _ ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    _ ≤ 2 ^ k + 1 := Nat.le_succ _
    _ ≤ 2 ^ a * (2 ^ k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2 ^ a * (2 ^ k + 1) * m' := Nat.le_mul_of_pos_right _ hm'
private lemma dyadic_denom_eq (l r m' : ℕ) :
    (2 : ℝ) ^ l * ((2 ^ r * m' : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (l + 2 * r) * (m' : ℝ) ^ 2 := by
  push_cast; rw [mul_pow, pow_add, pow_mul']; ring
/-- Limit points: for all `v ∈ V`, `l : ℕ`, and `1 ≤ m`,
`C_v / (2^l m^2)` is a limit point of `(A_v(0, d) / d)_{d ≥ 1}` in `ℝ`. -/
theorem mapClusterPt_patternProgLenFrom_zero_div {v : List Bool} (hv : IsNonZeroPattern v)
    (l m : ℕ) (hm : 1 ≤ m) :
    MapClusterPt ((patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2)) Filter.atTop
      (fun d : ℕ ↦ ((patternProgLenFrom v 0 d).toNat : ℝ) / (d : ℝ)) := by
  obtain ⟨hm'_odd, hm_eq⟩ := two_pow_padicValNat_mul_odd' (show m ≠ 0 by omega)
  set r := padicValNat 2 m; set m' := m.divMaxPow 2
  have hm'_pos : 0 < m' := by obtain ⟨t, ht⟩ := hm'_odd; omega
  rw [← hm_eq, dyadic_denom_eq]
  exact mapClusterPt_of_tendsto_comp (tendsto_dyadic_seq _ _ hm'_pos)
    (tendsto_patternProgLenFrom_zero_dyadic_div hv (l + 2 * r) m' hm'_odd)
/-- `ℝ≥0∞` limit points. -/
theorem mapClusterPt_patternProgLenFrom_zero_div_ennreal {v : List Bool} (hv : IsNonZeroPattern v)
    (l m : ℕ) (hm : 1 ≤ m) :
    MapClusterPt (ENNReal.ofReal ((patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2))) Filter.atTop
      (fun d : ℕ ↦ ENat.toENNReal (patternProgLenFrom v 0 d) / (d : ℝ≥0∞)) := by
  obtain ⟨hm'_odd, hm_eq⟩ := two_pow_padicValNat_mul_odd' (show m ≠ 0 by omega)
  set r := padicValNat 2 m; set m' := m.divMaxPow 2
  have hm'_pos : 0 < m' := by obtain ⟨t, ht⟩ := hm'_odd; omega
  rw [← hm_eq, dyadic_denom_eq]
  exact mapClusterPt_of_tendsto_comp (tendsto_dyadic_seq _ _ hm'_pos)
    (tendsto_patternProgLenFrom_zero_dyadic_div_ennreal hv (l + 2 * r) m' hm'_odd)

/-! ### 3. Explicit Table of $(C_v, B_v)$ for $|v| \le 4$ -/

private def fastOcc (v : List Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if v.isPrefixOf (b :: bs) then 1 else 0) + fastOcc v bs
private lemma fastOcc_eq (v w : List Bool) :
    fastOcc v w = InfiniteWord.wordOccurrenceCount v w := by
  induction w with
  | nil => simp [fastOcc]
  | cons b bs ih =>
    rw [fastOcc, ih, InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
      Finset.card_filter, Finset.card_filter, List.length_cons,
      show bs.length + 1 = 1 + bs.length by omega, Finset.sum_range_add, Finset.range_one,
      Finset.sum_singleton, zero_add, List.drop_zero]
    congr 1
    · refine if_congr ?_ rfl rfl
      rw [List.isPrefixOf_iff_prefix]
      exact ⟨fun h ↦ ⟨by have := h.length_le; simp at this; omega,
          (List.prefix_iff_eq_take.mp h).symm⟩, fun ⟨_, h⟩ ↦ List.prefix_iff_eq_take.mpr h.symm⟩
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (b :: bs).drop (1 + j) = bs.drop j by simp [Nat.add_comm 1 j]]
      exact if_congr (and_congr_left' (by omega)) rfl rfl
private def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWords k).map (false :: ·) ++ (allWords k).map (true :: ·)
private lemma mem_allWords {k : ℕ} {w : List Bool} : w ∈ allWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [allWords]
  | succ k ih =>
    cases w with | nil => simp [allWords] | cons b ws => cases b <;> simp [allWords, ih]
private def fastLexLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then fastLexLe as bs else !a
private lemma fastLexLe_eq_true_iff (a b : List Bool) :
    fastLexLe a b = true ↔ List.WordLexLe a b := by
  induction a generalizing b with
  | nil => exact iff_of_true rfl (List.wordLexLe_nil_left b)
  | cons x xs ih =>
    cases b with
    | nil => simp [fastLexLe, List.wordLexLe_iff]
    | cons y ys =>
      cases x <;> cases y
      · simpa [fastLexLe] using ih ys
      · exact iff_of_true rfl (Or.inr (List.Lex.rel Bool.false_lt_true))
      · refine iff_of_false (by simp [fastLexLe]) fun h ↦ ?_
        rcases List.wordLexLe_iff.mp h with heq | hlex
        · cases heq
        · cases hlex with | rel hr => cases hr
      · simpa [fastLexLe] using ih ys
private def fastBinVal (w : List Bool) : ℕ := w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
private def fastIsSol (v x y : List Bool) : Bool :=
  (fastOcc v (List.replicate (v.takeWhile (! ·)).length false ++ x) + fastOcc v (y ++ x) +
    fastOcc v (y ++ List.replicate (v.reverse.takeWhile (! ·)).length false)) % 2 == 1
private def fastMinPair (v : List Bool) : List Bool × List Bool :=
  let ws := allWords (v.length - 1)
  (ws.findSome? fun x ↦ (ws.find? fun y ↦ fastIsSol v x y).map (x, ·)).getD ([], [])
private def fastCBCheck (v : List Bool) (cn cd bn bd : ℕ) : Bool :=
  let p := fastMinPair v; let ws := allWords (v.length - 1)
  let tz := (v.reverse.takeWhile (! ·)).length
  let x := fastBinVal p.1; let y := fastBinVal p.2
  let dC := 2 ^ (tz + v.length - 1); let dB := 2 ^ (v.length - 1)
  p.1.length == v.length - 1 && p.2.length == v.length - 1 && fastIsSol v p.1 p.2 &&
  (ws.all fun a ↦ ws.all fun b ↦
    !fastIsSol v a b || (fastLexLe p.1 a && (p.1 != a || fastLexLe p.2 b))) &&
  (cd != 0 && bd != 0 && x * cd == cn * dC && y * dB * bd == bn * dB + x * bd)
private lemma checkCB {v : List Bool} {c b : ℚ} (cn cd bn bd : ℕ)
    (h1 : 2 ≤ v.length ∧ true ∈ v := by decide)
    (h2 : fastCBCheck v cn cd bn bd = true := by decide)
    (hc : (cn : ℚ) / (cd : ℚ) = c := by norm_num)
    (hb : (bn : ℚ) / (bd : ℚ) = b := by norm_num) :
    (patternConstC v, patternConstB v) = (c, b) := by
  have hv : IsNonZeroPattern v := isNonZeroPattern_iff.mpr h1
  have hsol_iff : ∀ x y, x.length = v.length - 1 → y.length = v.length - 1 →
      (fastIsSol v x y = true ↔ IsLimitCongSolution v x y) := fun x y hx hy ↦ by
    simp only [fastIsSol, fastOcc_eq, ← leadingZeros_def, leadingZeros_reverse',
      isLimitCongSolution_iff, hx, hy, true_and, beq_iff_eq]
  simp only [fastCBCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    beq_iff_eq, bne_iff_ne] at h2
  obtain ⟨⟨⟨⟨hp1, hp2⟩, hps⟩, hmin⟩, ⟨⟨⟨hcd, hbd⟩, hC_nat⟩, hB_nat⟩⟩ := h2
  have hmp : minLimitCongPair v = fastMinPair v := by
    rw [minLimitCongPair_eq_iff (exists_isLimitCongSolution_of_isNonZeroPattern hv)]
    refine ⟨(hsol_iff _ _ hp1 hp2).mp hps, fun x y hxy ↦ ?_⟩
    have ⟨hxl, hyl, _⟩ := isLimitCongSolution_iff.mp hxy
    rcases hmin x (mem_allWords.mpr hxl) y (mem_allWords.mpr hyl) with hf | ⟨hle1, hle2⟩
    · simp [(hsol_iff x y hxl hyl).mpr hxy] at hf
    · exact ⟨(fastLexLe_eq_true_iff _ _).mp hle1, fun heq ↦
        (fastLexLe_eq_true_iff _ _).mp (hle2.resolve_left (not_not.mpr heq))⟩
  rw [(trailingZeros_def v).symm] at hC_nat; rw [← hmp] at hC_nat hB_nat
  simp only [fastBinVal, ← binWordVal_def] at hC_nat hB_nat
  refine Prod.ext (Eq.trans ?_ hc) (Eq.trans ?_ hb)
  · rw [patternConstC_of_isNonZeroPattern hv,
      div_eq_div_iff (by positivity) (by exact_mod_cast hcd)]
    exact_mod_cast hC_nat
  · rw [patternConstB_def, patternConstC_of_isNonZeroPattern hv,
      show (2 : ℚ) ^ (trailingZeros v + v.length - 1) =
        (2 : ℚ) ^ trailingZeros v * (2 : ℚ) ^ (v.length - 1) by rw [← pow_add]; congr 1; omega]
    have hB_q : ((binWordVal (minLimitCongPair v).2 : ℚ) * (2 : ℚ) ^ (v.length - 1)) * (bd : ℚ) =
        (bn : ℚ) * (2 : ℚ) ^ (v.length - 1) + (binWordVal (minLimitCongPair v).1 : ℚ) * (bd : ℚ) :=
      by exact_mod_cast hB_nat
    have hbd_q : (bd : ℚ) ≠ 0 := by exact_mod_cast hbd
    field_simp; linarith
/-- Exact verification of all 25 entries of `(C_v, B_v)` for `v ∈ V` with `|v| ≤ 4`. -/
theorem table_patternConstC_B_length_le_four :
    (patternConstC [false, true], patternConstB [false, true]) = (1 / 2, 1 / 2) ∧
    (patternConstC [true, false], patternConstB [true, false]) = (1 / 4, 1 / 2) ∧
    (patternConstC [true, true], patternConstB [true, true]) = (1 / 2, 1 / 2) ∧
    (patternConstC [false, false, true], patternConstB [false, false, true]) = (1 / 4, 3 / 4) ∧
    (patternConstC [false, true, false], patternConstB [false, true, false]) = (1 / 4, 5 / 2) ∧
    (patternConstC [false, true, true], patternConstB [false, true, true]) = (1 / 2, 1 / 2) ∧
    (patternConstC [true, false, false], patternConstB [true, false, false]) = (1 / 16, 3 / 4) ∧
    (patternConstC [true, false, true], patternConstB [true, false, true]) = (1 / 4, 3 / 4) ∧
    (patternConstC [true, true, false], patternConstB [true, true, false]) = (1 / 4, 1 / 2) ∧
    (patternConstC [true, true, true], patternConstB [true, true, true]) = (1 / 2, 5 / 2) ∧
    (patternConstC [false, false, false, true], patternConstB [false, false, false, true]) =
      (1 / 8, 7 / 8) ∧
    (patternConstC [false, false, true, false], patternConstB [false, false, true, false]) =
      (1 / 8, 3 / 4) ∧
    (patternConstC [false, false, true, true], patternConstB [false, false, true, true]) =
      (3 / 8, 5 / 8) ∧
    (patternConstC [false, true, false, false], patternConstB [false, true, false, false]) =
      (1 / 16, 3 / 4) ∧
    (patternConstC [false, true, false, true], patternConstB [false, true, false, true]) =
      (1 / 4, 3 / 4) ∧
    (patternConstC [false, true, true, false], patternConstB [false, true, true, false]) =
      (1 / 4, 1 / 2) ∧
    (patternConstC [false, true, true, true], patternConstB [false, true, true, true]) =
      (1 / 2, 5 / 2) ∧
    (patternConstC [true, false, false, false], patternConstB [true, false, false, false]) =
      (1 / 64, 7 / 8) ∧
    (patternConstC [true, false, false, true], patternConstB [true, false, false, true]) =
      (1 / 8, 7 / 8) ∧
    (patternConstC [true, false, true, false], patternConstB [true, false, true, false]) =
      (1 / 8, 3 / 4) ∧
    (patternConstC [true, false, true, true], patternConstB [true, false, true, true]) =
      (3 / 8, 5 / 8) ∧
    (patternConstC [true, true, false, false], patternConstB [true, true, false, false]) =
      (1 / 16, 11 / 4) ∧
    (patternConstC [true, true, false, true], patternConstB [true, true, false, true]) =
      (1 / 4, 11 / 4) ∧
    (patternConstC [true, true, true, false], patternConstB [true, true, true, false]) =
      (1 / 4, 5 / 2) ∧
    (patternConstC [true, true, true, true], patternConstB [true, true, true, true]) =
      (1 / 2, 13 / 2) :=
  ⟨checkCB 1 2 1 2, checkCB 1 4 1 2, checkCB 1 2 1 2, checkCB 1 4 3 4, checkCB 1 4 5 2,
    checkCB 1 2 1 2, checkCB 1 16 3 4, checkCB 1 4 3 4, checkCB 1 4 1 2, checkCB 1 2 5 2,
    checkCB 1 8 7 8, checkCB 1 8 3 4, checkCB 3 8 5 8, checkCB 1 16 3 4, checkCB 1 4 3 4,
    checkCB 1 4 1 2, checkCB 1 2 5 2, checkCB 1 64 7 8, checkCB 1 8 7 8, checkCB 1 8 3 4,
    checkCB 3 8 5 8, checkCB 1 16 11 4, checkCB 1 4 11 4, checkCB 1 4 5 2, checkCB 1 2 13 2⟩

end Papers.arxiv_2204_05287
