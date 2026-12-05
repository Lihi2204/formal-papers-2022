module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.PhiPropAs
public import Papers.arxiv_2202_03329.PhiPropBs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Positivity of $F_1(q) - F_2(q)$ and Formal-to-Analytic Bridge for $\phi(q)$

This module formalizes in Lean under standard Lean axioms the combinatorial `PowerSeries ℤ` form of
Proposition 5.4, Corollary 5.5 ($F_2(q)\sum_{n=1}^\infty q^{n^2} - F_2(q) \succeq_V 0$ with
$V = \{1, 3, 4, 6, 8\}$), the coefficientwise positivity $F_1(q) - F_2(q) \succeq 0$, and the
formal-to-analytic evaluation bridge `evalComplexPS` identifying the `PowerSeries ℤ` series with
their complex $q$-series counterparts on the open unit disk $\lVert q \rVert < 1$.

## Main declarations

- **Positivity in $\mathbb{Z}\llbracket X \rrbracket$**:
  - `coeff_phiF2PS_le_sub_one_add_sub_four_comb`: combinatorial proof of
    $b_n \le b_{n-1} + b_{n-4}$ for $n \ge 9$.
  - `seriesNonnegExcept_phiF2PS_mul_squaresSumPS_sub`: Corollary 5.5
    ($F_2(q)\sum_{n=1}^\infty q^{n^2} - F_2(q) \succeq_{\{1,3,4,6,8\}} 0$).
  - `seriesNonneg_phiF1PS_sub_two_mul_phiF3PS_mul_squaresSumPS`:
    $F_1(q) - 2 F_3(q)\sum_{n=1}^\infty q^{n^2} \succeq 0$.
  - `seriesNonneg_phiF1PS_sub_phiF2PS`: $F_1(q) - F_2(q) \succeq 0$.
- **Formal-to-analytic evaluation bridge (`evalComplexPS`)**:
  - `evalComplexPS_oddDistinctProdPS`, `evalComplexPS_squaresSumPS`, `evalComplexPS_phiF2PS`,
    `evalComplexPS_phiF3PS`, `evalComplexPS_phiF1PS`, `evalComplexPS_phiF1PS_sub_phiF2PS`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.03329v1`), Section 5:

- Theorem 5.1 (, line 589) and Section 5.1.1 (,
  lines 646--650): `seriesNonneg_phiF1PS_sub_two_mul_phiF3PS_mul_squaresSumPS`,
  `seriesNonneg_phiF1PS_sub_phiF2PS`, and the `evalComplexPS` bridge.
- Proposition 5.4 (, lines 621--622):
  `coeff_phiF2PS_le_sub_one_add_sub_four_comb`.
- Corollary 5.5 (, `\eqref{def_sand3}`, lines 624--629):
  `seriesNonnegExcept_phiF2PS_mul_squaresSumPS_sub`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2202_03329

private abbrev PS := PowerSeries ℤ

/-! ### Finite Truncation Computation up to Degree 17 -/

private lemma list_sum_map_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private def stepOdd18 (a : ℕ) (v : List ℤ) : List ℤ :=
  (List.range 18).map fun d ↦ v.getD d 0 + if a ≤ d then v.getD (d - a) 0 else 0

private def oddProdVec18 (M : ℕ) : List ℤ :=
  (List.range M).foldl (fun v m ↦ stepOdd18 (2 * m + 1) v) (1 :: List.replicate 17 0)

private lemma getD_replicate_zero (k i : ℕ) : (List.replicate k (0 : ℤ)).getD i 0 = 0 := by
  by_cases hi : i < k
  · simp [hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    rfl

private lemma getD_oddProdVec18 (M d : ℕ) (hd : d < 18) :
    (oddProdVec18 M).getD d 0 =
      PowerSeries.coeff d (∏ m ∈ Finset.range M, (1 + (PowerSeries.X : PS) ^ (2 * m + 1))) := by
  induction M generalizing d with
  | zero =>
    rw [oddProdVec18, List.range_zero, List.foldl_nil, Finset.prod_range_zero,
      PowerSeries.coeff_one]
    rcases d with _ | d'
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero d'), List.getD_cons_succ,
        getD_replicate_zero]
  | succ m ih =>
    have hstep (a : ℕ) (v : List ℤ) :
        (stepOdd18 a v).getD d 0 = v.getD d 0 + if a ≤ d then v.getD (d - a) 0 else 0 := by
      have hlen : d < (stepOdd18 a v).length := by simp [stepOdd18, hd]
      rw [List.getD_eq_getElem _ _ hlen]
      simp [stepOdd18]
    rw [oddProdVec18, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← oddProdVec18, hstep, Finset.prod_range_succ, mul_add, mul_one,
      mul_comm _ ((PowerSeries.X : PS) ^ (2 * m + 1)), map_add, PowerSeries.coeff_X_pow_mul',
      ih d hd]
    by_cases hm : 2 * m + 1 ≤ d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hm h,
        ih (d - (2 * m + 1)) (by omega)]
    · simp [hm]

private lemma coeff_oddDistinctProdPS_eq_vec18 {d : ℕ} (hd : d < 18) :
    PowerSeries.coeff d oddDistinctProdPS = (oddProdVec18 9).getD d 0 := by
  rw [getD_oddProdVec18 9 d hd, coeff_oddDistinctProdPS]
  have hstab : ∀ M ≥ 9,
      PowerSeries.coeff d (∏ m ∈ Finset.range M, (1 + (PowerSeries.X : PS) ^ (2 * m + 1))) =
      PowerSeries.coeff d (∏ m ∈ Finset.range 9, (1 + (PowerSeries.X : PS) ^ (2 * m + 1))) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [Finset.prod_range_succ, mul_add, mul_one,
        mul_comm _ ((PowerSeries.X : PS) ^ (2 * k + 1)), map_add, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero, ih]
  have ht1 := ((PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).mp
    hasProd_oddDistinctProdPS d).comp Filter.tendsto_finset_range
  rw [PowerSeries.coeff_mk] at ht1
  exact tendsto_nhds_unique ht1
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨9, fun M hM ↦ (hstab M hM).symm⟩))

private def oddProdLit18 : List ℤ :=
  [1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 5, 5]

private lemma oddProdVec18_9_eq_lit : oddProdVec18 9 = oddProdLit18 := by decide

private def altGeomSumList (b r : ℕ) : ℤ :=
  ((List.range r).map fun m ↦
    if r % (2 * m + b) = 0 ∧ 1 ≤ r / (2 * m + b) then
      if (r / (2 * m + b) - 1) % 2 = 0 then (1 : ℤ) else -1
    else 0).sum

private lemma coeff_tsum_altGeom_eq_list (b : ℕ) (hb : 1 ≤ b) (r : ℕ) :
    PowerSeries.coeff r
        (∑' m : ℕ, (PowerSeries.X : PS) ^ (2 * m + b) *
          PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + b)) 1) =
      altGeomSumList b r := by
  have hsum := (summable_X_pow_mul_invOfUnit 2 b (by omega)).congr fun m ↦
    altGeomPS_mul (c := 2 * m + b) (by omega)
  rw [tsum_congr (fun m ↦ altGeomPS_mul (c := 2 * m + b) (by omega)),
    hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ r),
    tsum_eq_sum (s := Finset.range r) fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rw [altGeomPS_def, PowerSeries.coeff_mk, ite_eq_right_iff]
      rintro ⟨_, hq⟩
      have hle := (Nat.le_mul_of_pos_right (2 * m + b) hq).trans (Nat.mul_div_le r (2 * m + b))
      omega,
    altGeomSumList, list_sum_map_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [altGeomPS_def, PowerSeries.coeff_mk]
  by_cases hcond : (2 * m + b) ∣ r ∧ 1 ≤ r / (2 * m + b)
  · have hcond' : r % (2 * m + b) = 0 ∧ 1 ≤ r / (2 * m + b) :=
      ⟨Nat.mod_eq_zero_of_dvd hcond.1, hcond.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, ite_eq_left_iff.mpr fun h ↦ absurd hcond' h]
    set e := r / (2 * m + b) - 1
    rcases Nat.even_or_odd e with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : e % 2 = 0) h),
        show e = 2 * t by omega, pow_mul]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ht, pow_add, pow_mul]
      norm_num
  · have hcond' : ¬ (r % (2 * m + b) = 0 ∧ 1 ≤ r / (2 * m + b)) :=
      fun ⟨h1, h2⟩ ↦ hcond ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
      ite_eq_right_iff.mpr fun h ↦ absurd h hcond']

private def phiF2Lit18 : List ℤ :=
  [0, 1, 0, 1, 2, 1, 2, 1, 4, 4, 4, 4, 6, 7, 6, 10, 12, 13]

private def phiF3Lit18 : List ℤ :=
  [0, 0, 1, 1, 0, 1, 3, 3, 0, 2, 6, 5, 3, 5, 10, 10, 5, 8]

private lemma coeff_phiF2PS_eq_lit18 {n : ℕ} (hn : n < 18) :
    PowerSeries.coeff n phiF2PS = phiF2Lit18.getD n 0 := by
  have hmul : ∀ d < 18, ((List.range (d + 1)).map fun j ↦
      oddProdLit18.getD j 0 * altGeomSumList 1 (d - j)).sum = phiF2Lit18.getD d 0 := by decide
  rw [← hmul n hn, list_sum_map_range, phiF2PS_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i oddDistinctProdPS * PowerSeries.coeff j _) n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj18 : j < 18 := by rw [Finset.mem_range] at hj; omega
  rw [coeff_oddDistinctProdPS_eq_vec18 hj18, oddProdVec18_9_eq_lit,
    coeff_tsum_altGeom_eq_list 1 (by omega)]

private lemma coeff_phiF3PS_eq_lit18 {n : ℕ} (hn : n < 18) :
    PowerSeries.coeff n phiF3PS = phiF3Lit18.getD n 0 := by
  have hmul : ∀ d < 18, ((List.range (d + 1)).map fun j ↦
      oddProdLit18.getD j 0 * altGeomSumList 2 (d - j)).sum = phiF3Lit18.getD d 0 := by decide
  rw [← hmul n hn, list_sum_map_range, phiF3PS_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i oddDistinctProdPS * PowerSeries.coeff j _) n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj18 : j < 18 := by rw [Finset.mem_range] at hj; omega
  rw [coeff_oddDistinctProdPS_eq_vec18 hj18, oddProdVec18_9_eq_lit,
    coeff_tsum_altGeom_eq_list 2 (by omega)]

private lemma sum_squares_filter_eq_list (f : ℕ → ℤ) {n : ℕ} (hn : n < 18) :
    (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n), f (n - m ^ 2)) =
      (((List.range 5).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map fun m ↦ f (n - m ^ 2)).sum := by
  have hsub : (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n) =
      (Finset.range 5).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨h1, _⟩, hsq⟩ ↦ ⟨?_, h1, hsq⟩, fun ⟨_, h1, hsq⟩ ↦
      ⟨⟨h1, (Nat.le_self_pow two_ne_zero m).trans hsq⟩, hsq⟩⟩
    by_contra h5
    push Not at h5
    have : 5 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h5 2
    omega
  rw [hsub, Finset.sum_filter, ← list_sum_map_range]
  have hgen (l : List ℕ) :
      (l.map fun m ↦ if 1 ≤ m ∧ m ^ 2 ≤ n then f (n - m ^ 2) else 0).sum =
        ((l.filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map fun m ↦ f (n - m ^ 2)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.filter_cons]
      by_cases ha : 1 ≤ a ∧ a ^ 2 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          ite_eq_left_iff.mpr fun h ↦ absurd (decide_eq_true ha) h,
          List.map_cons, List.sum_cons, List.sum_cons, ih]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
          ite_eq_right_iff.mpr fun h ↦ absurd (of_decide_eq_true h) ha,
          List.sum_cons, zero_add, ih]
  exact hgen (List.range 5)

private lemma small_positivity_checks :
    (∀ n < 9, n ∉ ([1, 3, 4, 6, 8] : List ℕ) →
      phiF2Lit18.getD n 0 ≤
        (((List.range 5).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map
          fun m ↦ phiF2Lit18.getD (n - m ^ 2) 0).sum) ∧
    (∀ n < 18,
      0 ≤ (phiF3Lit18.getD n 0 - phiF2Lit18.getD n 0) +
        (((List.range 5).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map
          fun m ↦ 2 * (phiF3Lit18.getD (n - m ^ 2) 0 + oddProdLit18.getD (n - m ^ 2) 0)).sum) :=
  by decide

/-! ### Combinatorial Recurrence, Partial Positivity, and $F_1 - F_2 \succeq 0$ -/

/-- Combinatorial proof of the recurrence $b_n \le b_{n-1} + b_{n-4}$ for $n \ge 9$, where
$F_2(q) = \sum_{n=1}^\infty b_n q^n$. -/
theorem coeff_phiF2PS_le_sub_one_add_sub_four_comb {n : ℕ} (hn : 9 ≤ n) :
    PowerSeries.coeff n phiF2PS ≤
      PowerSeries.coeff (n - 1) phiF2PS + PowerSeries.coeff (n - 4) phiF2PS := by
  rw [coeff_phiF2PS_eq_sum_card_distinctOddPartitions,
    coeff_phiF2PS_eq_sum_card_distinctOddPartitions,
    coeff_phiF2PS_eq_sum_card_distinctOddPartitions]
  simp only [← Nat.cast_sum, ← Nat.cast_add]
  exact Nat.cast_le.mpr (sum_card_distinctOddPartitions_le hn)

/-- Partial coefficient positivity $F_2(q)\sum_{n=1}^\infty q^{n^2} - F_2(q) \succeq_V 0$
for $V = \{1, 3, 4, 6, 8\}$. -/
theorem seriesNonnegExcept_phiF2PS_mul_squaresSumPS_sub :
    SeriesNonnegExcept ({1, 3, 4, 6, 8} : Set ℕ) (phiF2PS * squaresSumPS - phiF2PS) := by
  refine seriesNonnegExcept_iff.mpr fun n hn ↦ ?_
  rw [map_sub, sub_nonneg, coeff_mul_squaresSumPS]
  by_cases hn9 : 9 ≤ n
  · have hsub : ({1, 2} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases hm with rfl | rfl <;> omega
    have hsum : PowerSeries.coeff (n - 1) phiF2PS + PowerSeries.coeff (n - 4) phiF2PS ≤
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n),
          PowerSeries.coeff (n - m ^ 2) phiF2PS := by
      have hpair : ∑ m ∈ ({1, 2} : Finset ℕ), PowerSeries.coeff (n - m ^ 2) phiF2PS =
          PowerSeries.coeff (n - 1) phiF2PS + PowerSeries.coeff (n - 4) phiF2PS := by
        rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        norm_num
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
        seriesNonneg_iff.mp seriesNonneg_phiF2PS _
    exact (coeff_phiF2PS_le_sub_one_add_sub_four_comb hn9).trans hsum
  · push Not at hn9
    have hn18 : n < 18 := by omega
    have hnotL : n ∉ ([1, 3, 4, 6, 8] : List ℕ) := by
      intro hmem
      exact hn (by simpa using hmem)
    rw [coeff_phiF2PS_eq_lit18 hn18]
    have hcongr : (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n),
        PowerSeries.coeff (n - m ^ 2) phiF2PS) =
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n),
          phiF2Lit18.getD (n - m ^ 2) 0 :=
      Finset.sum_congr rfl fun m _ ↦ coeff_phiF2PS_eq_lit18 (by omega)
    rw [hcongr, sum_squares_filter_eq_list (fun k ↦ phiF2Lit18.getD k 0) hn18]
    exact small_positivity_checks.1 n hn9 hnotL

/-- Coefficientwise non-negativity $F_1(q) - 2 F_3(q) \sum_{n=1}^\infty q^{n^2} \succeq 0$. -/
theorem seriesNonneg_phiF1PS_sub_two_mul_phiF3PS_mul_squaresSumPS :
    SeriesNonneg (phiF1PS - 2 * phiF3PS * squaresSumPS) := by
  have heq : phiF1PS - 2 * phiF3PS * squaresSumPS =
      phiF3PS + (oddDistinctProdPS + oddDistinctProdPS) * squaresSumPS := by
    rw [phiF1PS_def]; ring
  rw [heq]
  exact seriesNonneg_phiF3PS.add
    ((seriesNonneg_oddDistinctProdPS.add seriesNonneg_oddDistinctProdPS).mul
      seriesNonneg_squaresSumPS)

/-- Coefficientwise non-negativity $F_1(q) - F_2(q) \succeq 0$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem seriesNonneg_phiF1PS_sub_phiF2PS : SeriesNonneg (phiF1PS - phiF2PS) := by
  have hdecomp : phiF1PS - phiF2PS =
      (phiF1PS - 2 * phiF3PS * squaresSumPS) +
        (2 * phiF3PS - phiF2PS) * squaresSumPS +
        (phiF2PS * squaresSumPS - phiF2PS) := by ring
  have hcomb : SeriesNonnegExcept
      ((∅ ∪ ({2, 5, 9, 13, 17} : Set ℕ)) ∪ ({1, 3, 4, 6, 8} : Set ℕ)) (phiF1PS - phiF2PS) := by
    rw [hdecomp]
    exact ((seriesNonneg_phiF1PS_sub_two_mul_phiF3PS_mul_squaresSumPS.seriesNonnegExcept ∅).add
      seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS_mul_squaresSumPS).add
      seriesNonnegExcept_phiF2PS_mul_squaresSumPS_sub
  refine seriesNonneg_iff.mpr fun n ↦ ?_
  by_cases hn18 : 18 ≤ n
  · refine seriesNonnegExcept_iff.mp hcomb n fun hmem ↦ ?_
    rcases hmem with (hmem | hmem) | hmem
    · exact hmem
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega
  · push Not at hn18
    have hsplit : phiF1PS - phiF2PS =
        (phiF3PS - phiF2PS) + (2 * (phiF3PS + oddDistinctProdPS)) * squaresSumPS := by
      rw [phiF1PS_def]; ring
    rw [hsplit, map_add, map_sub, coeff_mul_squaresSumPS, coeff_phiF3PS_eq_lit18 hn18,
      coeff_phiF2PS_eq_lit18 hn18]
    have hcongr : (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n),
        PowerSeries.coeff (n - m ^ 2) (2 * (phiF3PS + oddDistinctProdPS))) =
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n),
          2 * (phiF3Lit18.getD (n - m ^ 2) 0 + oddProdLit18.getD (n - m ^ 2) 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [two_mul, map_add, map_add, coeff_phiF3PS_eq_lit18 (by omega),
        coeff_oddDistinctProdPS_eq_vec18 (by omega), oddProdVec18_9_eq_lit]
      ring
    rw [hcongr, sum_squares_filter_eq_list
      (fun k ↦ 2 * (phiF3Lit18.getD k 0 + oddProdLit18.getD k 0)) hn18]
    exact small_positivity_checks.2 n hn18

/-! ### Formal-to-Analytic Evaluation Bridge (`evalComplexPS`) -/

private lemma evalComplexPS_one_aux (q : ℂ) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (1 : PS) : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS 1 q = 1 := by
  have h0 : ∀ n : ℕ, n ≠ 0 → ((PowerSeries.coeff n (1 : PS) : ℤ) : ℂ) * q ^ n = 0 := fun n hn ↦ by
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    simp
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_, ?_⟩
  · simp only [Finset.mem_singleton] at hn
    rw [h0 n hn, norm_zero]
  · rw [evalComplexPS_def, tsum_eq_single 0 fun n hn ↦ h0 n hn]
    simp

private lemma evalComplexPS_add_aux {F G : PS} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n G : ℤ) : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (F + G) : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS (F + G) q = evalComplexPS F q + evalComplexPS G q := by
  have hterm (n : ℕ) : ((PowerSeries.coeff n (F + G) : ℤ) : ℂ) * q ^ n =
      ((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n + ((PowerSeries.coeff n G : ℤ) : ℂ) * q ^ n := by
    rw [map_add, Int.cast_add, add_mul]
  refine ⟨(hF.add hG).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_, ?_⟩
  · rw [hterm]; exact norm_add_le _ _
  · rw [evalComplexPS_def, evalComplexPS_def, evalComplexPS_def]
    simp_rw [hterm]
    exact hF.of_norm.tsum_add hG.of_norm

private lemma evalComplexPS_sub_aux {F G : PS} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n G : ℤ) : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (F - G) : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS (F - G) q = evalComplexPS F q - evalComplexPS G q := by
  have hterm (n : ℕ) : ((PowerSeries.coeff n (F - G) : ℤ) : ℂ) * q ^ n =
      ((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n - ((PowerSeries.coeff n G : ℤ) : ℂ) * q ^ n := by
    rw [map_sub, Int.cast_sub, sub_mul]
  refine ⟨(hF.add hG).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_, ?_⟩
  · rw [hterm]; exact norm_sub_le _ _
  · rw [evalComplexPS_def, evalComplexPS_def, evalComplexPS_def]
    simp_rw [hterm]
    exact hF.of_norm.tsum_sub hG.of_norm

private lemma evalComplexPS_mul_aux {F G : PS} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n G : ℤ) : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (F * G) : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS (F * G) q = evalComplexPS F q * evalComplexPS G q := by
  let f : ℕ → ℂ := fun n ↦ ((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n
  let g : ℕ → ℂ := fun n ↦ ((PowerSeries.coeff n G : ℤ) : ℂ) * q ^ n
  have hterm (n : ℕ) : ((PowerSeries.coeff n (F * G) : ℤ) : ℂ) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    simp only [f, g, Int.cast_mul, ← hadd, pow_add]
    ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG).congr fun n ↦
      by rw [hterm], ?_⟩
  rw [evalComplexPS_def, evalComplexPS_def, evalComplexPS_def]
  simp_rw [hterm]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG).symm

private lemma qPochhammer_neg_eq_sum_powerset (w Q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (-w) Q k = ∑ S ∈ (Finset.range k).powerset, ∏ j ∈ S, (w * Q ^ j) := by
  rw [← Finset.prod_one_add]
  induction k with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ k ih => rw [TauCeti.qPochhammer_succ, Finset.prod_range_succ, ih]; ring

private lemma hasSum_qPochhammerInf_neg {Q : ℂ} (hQ : ‖Q‖ < 1) (w : ℂ) :
    Summable (fun S : Finset ℕ ↦ ‖∏ j ∈ S, (w * Q ^ j)‖) ∧
      HasSum (fun S : Finset ℕ ↦ ∏ j ∈ S, (w * Q ^ j)) (TauCeti.qPochhammerInf (-w) Q) := by
  let B : ℝ := Real.exp (‖w‖ * ∑' j : ℕ, ‖Q‖ ^ j)
  have hmem (𝓕 : Finset (Finset ℕ)) {M : ℕ} (hM : (𝓕.biUnion id).sup id < M) :
      𝓕 ⊆ (Finset.range M).powerset := fun S hS ↦
    Finset.mem_powerset.mpr fun j hj ↦
      Finset.mem_range.mpr <| lt_of_le_of_lt
        (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨S, hS, hj⟩)) hM
  have hB (𝓕 : Finset (Finset ℕ)) : (∑ S ∈ 𝓕, ‖∏ j ∈ S, (w * Q ^ j)‖) ≤ B := by
    let M := (𝓕.biUnion id).sup id + 1
    have h1 : (∑ S ∈ 𝓕, ‖∏ j ∈ S, (w * Q ^ j)‖) ≤
        ∑ S ∈ (Finset.range M).powerset, ∏ j ∈ S, (‖w‖ * ‖Q‖ ^ j) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (hmem 𝓕 (Nat.lt_succ_self _))
        fun _ _ _ ↦ norm_nonneg _).trans_eq ?_
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp [norm_prod, norm_pow]
    have h2 : (∑ S ∈ (Finset.range M).powerset, ∏ j ∈ S, (‖w‖ * ‖Q‖ ^ j)) =
        ∏ j ∈ Finset.range M, (1 + ‖w‖ * ‖Q‖ ^ j) := (Finset.prod_one_add _).symm
    have h3 : (∏ j ∈ Finset.range M, (1 + ‖w‖ * ‖Q‖ ^ j)) ≤ B := by
      refine (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans (Real.exp_le_exp.mpr ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).sum_le_tsum _ fun _ _ ↦ by positivity)
        (norm_nonneg w)
    exact (h1.trans_eq h2).trans h3
  have hnorm : Summable fun S : Finset ℕ ↦ ‖∏ j ∈ S, (w * Q ^ j)‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hB
  have hsum := hnorm.of_norm
  have ht := hsum.hasSum.comp <| Filter.tendsto_atTop_atTop.mpr fun 𝓕 : Finset (Finset ℕ) ↦
    ⟨(𝓕.biUnion id).sup id + 1, fun M hM ↦ hmem 𝓕 hM⟩
  change Filter.Tendsto (fun M ↦ ∑ S ∈ (Finset.range M).powerset, ∏ j ∈ S, (w * Q ^ j))
    Filter.atTop _ at ht
  simp_rw [← qPochhammer_neg_eq_sum_powerset] at ht
  exact ⟨hnorm, tendsto_nhds_unique ht (TauCeti.tendsto_qPochhammer hQ (-w)) ▸ hsum.hasSum⟩

private def finsetEquivSigmaDistinctOdd : Finset ℕ ≃ Σ n : ℕ, distinctOddPartitions n where
  toFun S :=
    ⟨∑ j ∈ S, (2 * j + 1),
      ⟨⟨S.val.map (2 * · + 1),
        fun ha ↦ by obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ha; omega,
        by rw [Finset.sum_eq_multiset_sum]⟩,
        mem_distinctOddPartitions_iff.mpr
          ⟨S.nodup.map fun _ _ h ↦ by omega,
            fun a ha ↦ by obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ha; exact ⟨j, rfl⟩⟩⟩⟩
  invFun x := (Finset.range x.1).filter fun j ↦ 2 * j + 1 ∈ x.2.1.parts
  left_inv S := by
    ext j
    dsimp only
    simp only [Finset.mem_filter, Finset.mem_range, Multiset.mem_map, Finset.mem_val]
    refine ⟨fun ⟨_, i, hi, heq⟩ ↦ (by omega : i = j) ▸ hi, fun hj ↦ ?_⟩
    have hle : 2 * j + 1 ≤ ∑ i ∈ S, (2 * i + 1) :=
      Finset.single_le_sum (f := fun i ↦ 2 * i + 1) (fun _ _ ↦ Nat.zero_le _) hj
    exact ⟨by omega, j, hj, rfl⟩
  right_inv x := by
    rcases x with ⟨n, ⟨p, hp⟩⟩
    obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hp
    let S : Finset ℕ := (Finset.range n).filter fun j ↦ 2 * j + 1 ∈ p.parts
    have hparts : S.val.map (2 * · + 1) = p.parts := by
      refine (Multiset.Nodup.ext (S.nodup.map fun _ _ h ↦ by omega) hnd).mpr fun a ↦ ?_
      simp only [S, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨j, ⟨_, hm⟩, heq⟩ ↦ heq ▸ hm, fun ha ↦ ?_⟩
      obtain ⟨j, rfl⟩ := hodd a ha
      have hle : 2 * j + 1 ≤ n := by simpa [p.parts_sum] using Multiset.le_sum_of_mem ha
      exact ⟨j, ⟨by omega, ha⟩, rfl⟩
    have hsum : (∑ j ∈ S, (2 * j + 1)) = n := by
      rw [Finset.sum_eq_multiset_sum, hparts, p.parts_sum]
    have hheq : ∀ (m : ℕ) (hm : m = n) (q : m.Partition) (hq : q ∈ distinctOddPartitions m),
        q.parts = p.parts →
        (⟨q, hq⟩ : distinctOddPartitions m) ≍ (⟨p, hp⟩ : distinctOddPartitions n) := by
      rintro m rfl q hq hqp
      exact heq_of_eq (Subtype.ext (Nat.Partition.ext hqp))
    exact Sigma.ext hsum (hheq _ hsum _ _ hparts)

private lemma evalComplexPS_oddDistinctProdPS_aux {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n oddDistinctProdPS : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS oddDistinctProdPS q = TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    have h0 := norm_nonneg q
    nlinarith
  obtain ⟨hnormS, hsumS⟩ := hasSum_qPochhammerInf_neg hq2 q
  have hprod_eq (S : Finset ℕ) : (∏ j ∈ S, (q * (q ^ 2) ^ j)) = q ^ (∑ j ∈ S, (2 * j + 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_succ']
  simp_rw [hprod_eq] at hnormS hsumS
  let e := finsetEquivSigmaDistinctOdd
  have he_sum (x : Σ n : ℕ, distinctOddPartitions n) :
      (∑ j ∈ e.symm x, (2 * j + 1)) = x.1 := by
    have := congrArg Sigma.fst (e.apply_symm_apply x)
    exact this
  have hnormSig : Summable fun x : Σ n : ℕ, distinctOddPartitions n ↦ ‖q ^ x.1‖ := by
    have h1 := (e.symm.summable_iff (f := fun S : Finset ℕ ↦ ‖q ^ (∑ j ∈ S, (2 * j + 1))‖)).mpr
      hnormS
    exact h1.congr fun x ↦ by dsimp [Function.comp_def]; rw [he_sum x]
  have hsumSig : Summable fun x : Σ n : ℕ, distinctOddPartitions n ↦ q ^ x.1 := hnormSig.of_norm
  have hnormN :
      Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n oddDistinctProdPS : ℤ) : ℂ) * q ^ n‖ := by
    have h1 := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hnormSig).2
    refine h1.congr fun n ↦ ?_
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      coeff_oddDistinctProdPS, qOddCount_def, norm_mul, Complex.norm_intCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
  refine ⟨hnormN, ?_⟩
  rw [← hsumS.tsum_eq, ← e.symm.tsum_eq (fun S : Finset ℕ ↦ q ^ (∑ j ∈ S, (2 * j + 1)))]
  have hcongr : (∑' x : Σ n : ℕ, distinctOddPartitions n, q ^ (∑ j ∈ e.symm x, (2 * j + 1))) =
      ∑' x : Σ n : ℕ, distinctOddPartitions n, q ^ x.1 :=
    tsum_congr fun x ↦ by rw [he_sum x]
  rw [hcongr, hsumSig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable, evalComplexPS_def]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    coeff_oddDistinctProdPS, qOddCount_def, Int.cast_natCast]

/-- Evaluation bridge for `oddDistinctProdPS` on the open unit disk $\lVert q \rVert < 1$. -/
theorem evalComplexPS_oddDistinctProdPS {q : ℂ} (hq : ‖q‖ < 1) :
    evalComplexPS oddDistinctProdPS q = TauCeti.qPochhammerInf (-q) (q ^ 2) :=
  (evalComplexPS_oddDistinctProdPS_aux hq).2

private lemma evalComplexPS_squaresSumPS_aux {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n squaresSumPS : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS squaresSumPS q = ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  let f : ℕ → ℕ := fun m ↦ (m + 1) ^ 2
  have hf_inj : Function.Injective f := fun a b h ↦ by dsimp [f] at h; nlinarith
  have hcoeff_range (m : ℕ) : PowerSeries.coeff (f m) squaresSumPS = 1 := by
    rw [coeff_squaresSumPS]
    have hsing : ((Finset.Icc 1 (f m)).filter fun r ↦ r ^ 2 = f m) = {m + 1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, f]
      refine ⟨fun ⟨_, hr⟩ ↦ by nlinarith, ?_⟩
      rintro rfl
      exact ⟨⟨by omega, by nlinarith⟩, rfl⟩
    rw [hsing, Finset.card_singleton, Nat.cast_one]
  have hcoeff_nrange {n : ℕ} (hn : n ∉ Set.range f) : PowerSeries.coeff n squaresSumPS = 0 := by
    rw [coeff_squaresSumPS]
    have hemp : ((Finset.Icc 1 n).filter fun r ↦ r ^ 2 = n) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hr1, _⟩, hr2⟩
      exact hn ⟨r - 1, by dsimp [f]; rw [Nat.sub_add_cancel hr1]; exact hr2⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hsum_sq : Summable fun m : ℕ ↦ ‖q ^ f m‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by dsimp [f]; nlinarith)
  have hnormN : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n squaresSumPS : ℤ) : ℂ) * q ^ n‖ := by
    rw [← hf_inj.summable_iff (f := fun n ↦ ‖((PowerSeries.coeff n squaresSumPS : ℤ) : ℂ) * q ^ n‖)
      fun n hn ↦ by rw [hcoeff_nrange hn]; simp]
    exact hsum_sq.congr fun m ↦ by dsimp [Function.comp_def]; rw [hcoeff_range m]; simp
  refine ⟨hnormN, ?_⟩
  rw [evalComplexPS_def, ← hf_inj.tsum_eq
    (f := fun n ↦ ((PowerSeries.coeff n squaresSumPS : ℤ) : ℂ) * q ^ n)
    fun n hn ↦ by by_contra hnot; exact hn (by dsimp only; rw [hcoeff_nrange hnot]; simp)]
  refine tsum_congr fun m ↦ ?_
  rw [hcoeff_range m, Int.cast_one, one_mul]

/-- Evaluation bridge for `squaresSumPS` on the open unit disk $\lVert q \rVert < 1$. -/
theorem evalComplexPS_squaresSumPS {q : ℂ} (hq : ‖q‖ < 1) :
    evalComplexPS squaresSumPS q = ∑' n : ℕ, q ^ ((n + 1) ^ 2) :=
  (evalComplexPS_squaresSumPS_aux hq).2

private lemma evalComplexPS_altGeomSum_aux (b : ℕ) (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    let G : PS := ∑' m : ℕ, (PowerSeries.X : PS) ^ (2 * m + b) *
      PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + b)) 1
    Summable (fun r : ℕ ↦ ‖((PowerSeries.coeff r G : ℤ) : ℂ) * q ^ r‖) ∧
      evalComplexPS G q = ∑' m : ℕ, q ^ (2 * m + b) / (1 + q ^ (2 * m + b)) := by
  intro G
  let g : ℕ × ℕ → ℂ := fun p ↦ (-1 : ℂ) ^ p.2 * q ^ ((p.2 + 1) * (2 * p.1 + b))
  have hg_norm_le (p : ℕ × ℕ) : ‖g p‖ ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
    simp only [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← pow_add]
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    have h1 : p.2 ≤ p.2 * (2 * p.1 + b) := Nat.le_mul_of_pos_right p.2 (by omega)
    nlinarith
  have hprod_geom : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hg_norm : Summable fun p : ℕ × ℕ ↦ ‖g p‖ :=
    hprod_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm_le
  have hg_sum : Summable g := hg_norm.of_norm
  have hA : (∑' p : ℕ × ℕ, g p) = ∑' m : ℕ, q ^ (2 * m + b) / (1 + q ^ (2 * m + b)) := by
    rw [hg_sum.tsum_prod' fun m ↦ (hg_norm.comp_injective (Prod.mk_right_injective m)).of_norm]
    refine tsum_congr fun m ↦ ?_
    have hqm : ‖-q ^ (2 * m + b)‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ 2 * m + b)).trans_lt
        (by simpa using hq)
    have hfac (k : ℕ) : g (m, k) = q ^ (2 * m + b) * (-q ^ (2 * m + b)) ^ k := by
      dsimp [g]
      rw [neg_eq_neg_one_mul (q ^ (2 * m + b)), mul_pow, ← pow_mul,
        show (k + 1) * (2 * m + b) = 2 * m + b + (2 * m + b) * k by ring, pow_add]
      ring
    simp_rw [hfac]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqm, sub_neg_eq_add, div_eq_mul_inv]
  let fib (r : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range r ×ˢ Finset.range r).filter fun p ↦ (p.2 + 1) * (2 * p.1 + b) = r
  let e : (ℕ × ℕ) ≃ Σ r : ℕ, fib r :=
    { toFun := fun p ↦ ⟨(p.2 + 1) * (2 * p.1 + b), ⟨p, by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have h1 : 2 * p.1 + b ≤ (p.2 + 1) * (2 * p.1 + b) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h2 : p.2 + 1 ≤ (p.2 + 1) * (2 * p.1 + b) :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact ⟨⟨by omega, by omega⟩, rfl⟩⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨r, ⟨p, hp⟩⟩ ↦ by
        have hreq : (p.2 + 1) * (2 * p.1 + b) = r := (Finset.mem_filter.mp hp).2
        subst hreq
        rfl }
  have hfib_sum (r : ℕ) : (∑ p ∈ fib r, g p) = ((PowerSeries.coeff r G : ℤ) : ℂ) * q ^ r := by
    have hcoeffG : PowerSeries.coeff r G =
        ∑ m ∈ Finset.range r, if (2 * m + b) ∣ r ∧ 1 ≤ r / (2 * m + b) then
          (-1 : ℤ) ^ (r / (2 * m + b) - 1) else 0 := by
      have hsum := (summable_X_pow_mul_invOfUnit 2 b (by omega)).congr fun m ↦
        altGeomPS_mul (c := 2 * m + b) (by omega)
      dsimp only [G]
      rw [tsum_congr (fun m ↦ altGeomPS_mul (c := 2 * m + b) (by omega)),
        hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ r),
        tsum_eq_sum (s := Finset.range r) fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rw [altGeomPS_def, PowerSeries.coeff_mk, ite_eq_right_iff]
          rintro ⟨_, hq⟩
          have hle := (Nat.le_mul_of_pos_right (2 * m + b) hq).trans (Nat.mul_div_le r (2 * m + b))
          omega]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [altGeomPS_def, PowerSeries.coeff_mk]
    rw [hcoeffG, Int.cast_sum, Finset.sum_mul, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hcond : (2 * m + b) ∣ r ∧ 1 ≤ r / (2 * m + b)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      set k₀ := r / (2 * m + b) - 1
      have hmul : (k₀ + 1) * (2 * m + b) = r := by
        have h1 : k₀ + 1 = r / (2 * m + b) := Nat.sub_add_cancel hcond.2
        rw [h1, mul_comm, Nat.mul_div_cancel' hcond.1]
      have hk0_lt : k₀ < r := by
        have h1 : k₀ + 1 ≤ (k₀ + 1) * (2 * m + b) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmul h]
        simp [g, hmul]
      · intro k _ hne
        rw [ite_eq_right_iff.mpr]
        intro heq
        have hpos : 0 < 2 * m + b := by omega
        have := Nat.eq_of_mul_eq_mul_right hpos (heq.trans hmul.symm)
        omega
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk0_lt) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, Int.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff.mpr]
      intro heq
      exfalso
      apply hcond
      refine ⟨⟨k + 1, by rw [← heq, mul_comm]⟩, ?_⟩
      rw [← heq, Nat.mul_div_cancel _ (by omega : 0 < 2 * m + b)]
      omega
  have hnormSig : Summable fun x : Σ r : ℕ, fib r ↦ ‖g x.2.1‖ :=
    (e.symm.summable_iff (f := fun p ↦ ‖g p‖)).mpr hg_norm
  have hsumSig : Summable fun x : Σ r : ℕ, fib r ↦ g x.2.1 := hnormSig.of_norm
  have hnormR : Summable fun r : ℕ ↦ ‖((PowerSeries.coeff r G : ℤ) : ℂ) * q ^ r‖ := by
    have h1 := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hnormSig).2
    refine h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_coe_sort (fib r) (fun p ↦ ‖g p‖), ← hfib_sum r]
    exact norm_sum_le _ _
  refine ⟨hnormR, ?_⟩
  rw [← hA, ← e.symm.tsum_eq g]
  change evalComplexPS G q = ∑' x : Σ r : ℕ, fib r, g x.2.1
  rw [hsumSig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable, evalComplexPS_def]
  refine tsum_congr fun r ↦ ?_
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_coe_sort (fib r) g, hfib_sum r]

private lemma evalComplexPS_phiF2PS_aux {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n phiF2PS : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS phiF2PS q = phiF2Series q := by
  obtain ⟨h1n, h1e⟩ := evalComplexPS_oddDistinctProdPS_aux hq
  obtain ⟨h2n, h2e⟩ := evalComplexPS_altGeomSum_aux 1 (by omega) hq
  obtain ⟨hmn, hme⟩ := evalComplexPS_mul_aux h1n h2n
  refine ⟨by rwa [← phiF2PS_def] at hmn, ?_⟩
  rw [phiF2PS_def, hme, h1e, h2e, phiF2Series_def]

/-- Evaluation bridge for `phiF2PS` on the open unit disk $\lVert q \rVert < 1$. -/
theorem evalComplexPS_phiF2PS {q : ℂ} (hq : ‖q‖ < 1) :
    evalComplexPS phiF2PS q = phiF2Series q :=
  (evalComplexPS_phiF2PS_aux hq).2

private lemma evalComplexPS_phiF3PS_aux {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n phiF3PS : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS phiF3PS q = phiF3Series q := by
  obtain ⟨h1n, h1e⟩ := evalComplexPS_oddDistinctProdPS_aux hq
  obtain ⟨h2n, h2e⟩ := evalComplexPS_altGeomSum_aux 2 (by omega) hq
  obtain ⟨hmn, hme⟩ := evalComplexPS_mul_aux h1n h2n
  refine ⟨by rwa [← phiF3PS_def] at hmn, ?_⟩
  rw [phiF3PS_def, hme, h1e, h2e, phiF3Series_def]

/-- Evaluation bridge for `phiF3PS` on the open unit disk $\lVert q \rVert < 1$. -/
theorem evalComplexPS_phiF3PS {q : ℂ} (hq : ‖q‖ < 1) :
    evalComplexPS phiF3PS q = phiF3Series q :=
  (evalComplexPS_phiF3PS_aux hq).2

private lemma evalComplexPS_phiF1PS_aux {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n phiF1PS : ℤ) : ℂ) * q ^ n‖) ∧
      evalComplexPS phiF1PS q = phiF1Series q := by
  obtain ⟨hoddN, hoddE⟩ := evalComplexPS_oddDistinctProdPS_aux hq
  obtain ⟨hsqN, hsqE⟩ := evalComplexPS_squaresSumPS_aux hq
  obtain ⟨hf3N, hf3E⟩ := evalComplexPS_phiF3PS_aux hq
  obtain ⟨h1N, h1E⟩ := evalComplexPS_one_aux q
  obtain ⟨h2sqN, h2sqE⟩ := evalComplexPS_add_aux hsqN hsqN
  obtain ⟨hfacN, hfacE⟩ := evalComplexPS_add_aux h1N h2sqN
  obtain ⟨ht1N, ht1E⟩ := evalComplexPS_mul_aux hf3N hfacN
  obtain ⟨h2oddN, h2oddE⟩ := evalComplexPS_add_aux hoddN hoddN
  obtain ⟨ht2N, ht2E⟩ := evalComplexPS_mul_aux h2oddN hsqN
  obtain ⟨hallN, hallE⟩ := evalComplexPS_add_aux ht1N ht2N
  have hf1 : phiF1PS =
      phiF3PS * (1 + (squaresSumPS + squaresSumPS)) +
        (oddDistinctProdPS + oddDistinctProdPS) * squaresSumPS := by
    rw [phiF1PS_def]; ring
  refine ⟨by rwa [← hf1] at hallN, ?_⟩
  rw [hf1, hallE, ht1E, ht2E, hfacE, h1E, h2sqE, h2oddE, hf3E, hoddE, hsqE, phiF1Series_def]
  ring

/-- Evaluation bridge for `phiF1PS` on the open unit disk $\lVert q \rVert < 1$. -/
theorem evalComplexPS_phiF1PS {q : ℂ} (hq : ‖q‖ < 1) :
    evalComplexPS phiF1PS q = phiF1Series q :=
  (evalComplexPS_phiF1PS_aux hq).2

/-- Evaluation bridge for `phiF1PS - phiF2PS` on the open unit disk $\lVert q \rVert < 1$. -/
theorem evalComplexPS_phiF1PS_sub_phiF2PS {q : ℂ} (hq : ‖q‖ < 1) :
    evalComplexPS (phiF1PS - phiF2PS) q = phiF1Series q - phiF2Series q := by
  obtain ⟨h1N, h1E⟩ := evalComplexPS_phiF1PS_aux hq
  obtain ⟨h2N, h2E⟩ := evalComplexPS_phiF2PS_aux hq
  rw [(evalComplexPS_sub_aux h1N h2N).2, h1E, h2E]

end Papers.arxiv_2202_03329
