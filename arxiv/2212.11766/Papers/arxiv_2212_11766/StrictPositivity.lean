module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengjing Chen, Huaijin Liang, Wei Wang,
   Xiaodong Yan, "Long bet will lose: demystifying seemingly fair gambling via two-armed
   Futurity bandit", arXiv:2212.11766 (v1), https://arxiv.org/abs/2212.11766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11766.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign Factorizations, Minimal Parity Excursions, and Strict Positivity

This module establishes the extremal properties of the negative-block enumeration $c_k$, the four
product factorization identities for $\xi$ and $\eta$, the minimal balanced parity-excursion
theorem and uniqueness (together with concrete counterexamples to the un-repaired sign-minimality
wording), the rewritten Horner polynomial expansions and strict positivity $Q > 0$ of the strategy
structure factor, the positivity of the parameter factor $S$, and strict convexity and positivity
for random mixing strategies $C$.

## Main declarations

* `Papers.arxiv_2212_11766.negBlockIndex_one_isLeast`,
  `Papers.arxiv_2212_11766.negBlockIndex_succ_isLeast`,
  `Papers.arxiv_2212_11766.negBlockIndex_delta_isGreatest`: extremal characterizations of the
  negative-block enumeration $c_1$, $c_{k+1}$, and $c_\delta$.
* `Papers.arxiv_2212_11766.xiFactor_eq_prod_neg`,
  `Papers.arxiv_2212_11766.xiFactor_factor_right`,
  `Papers.arxiv_2212_11766.xiFactor_factor_left`: product representation and endpoint
  factorizations for $\xi(u, v)$.
* `Papers.arxiv_2212_11766.isMinimalBalancedNegPair_right_unique`,
  `Papers.arxiv_2212_11766.isMinimalBalancedNegPair_left_unique`,
  `Papers.arxiv_2212_11766.lemma4_minimal_balanced_negPair`: uniqueness and existence of minimal
  balanced parity-excursion pairs with the second and fourth factorizations of $\eta(i, i + j)$.
* `Papers.arxiv_2212_11766.lemma4_literal_counterexample`,
  `Papers.arxiv_2212_11766.lemma4_literal_counterexample_three`: concrete alternating strategies
  refuting the literal sign-minimality bullets for nesting depth at least two.
* `Papers.arxiv_2212_11766.structureFactorQ_eq_sum_even_xi`,
  `Papers.arxiv_2212_11766.structureFactorQ_eq_nested`,
  `Papers.arxiv_2212_11766.structureFactorQ_eq_nested_of_negBlockCount_one_odd`,
  `Papers.arxiv_2212_11766.structureFactorQ_eq_nested_abs_of_negBlockCount_one_odd`,
  `Papers.arxiv_2212_11766.structureFactorQ_pos`: even-index $\xi$-sum and Horner polynomial
  representations of $Q$, together with unconditional strict positivity $Q > 0$.
* `Papers.arxiv_2212_11766.parameterFactorS_nonneg`,
  `Papers.arxiv_2212_11766.parameterFactorS_pos_iff`,
  `Papers.arxiv_2212_11766.parameterFactorS_eq_zero_iff`: nonnegativity and strict positivity
  criteria for the parameter factor $S(r, s, p_A, p_B)$.
* `Papers.arxiv_2212_11766.strictConvexOn_futurityConvexFun`,
  `Papers.arxiv_2212_11766.randomStrategyCasinoProfit_nonneg`,
  `Papers.arxiv_2212_11766.randomStrategyCasinoProfit_pos_iff`,
  `Papers.arxiv_2212_11766.randomStrategyCasinoProfit_eq_zero_iff`,
  `Papers.arxiv_2212_11766.literalRandomStrategyFormula_eq_neg`,
  `Papers.arxiv_2212_11766.literalRandomStrategyFormula_counterexample`: strict convexity of
  $f(z) = 2z^2/(1 + z)$, strict positivity of casino profit under random arm mixing, and a
  concrete check of the reversed sign in the literal displayed difference.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Results" (, `reconstruction.tex:275-293`) and
  Section "Method" (, `reconstruction.tex:680-769`).

## Formalization Notes

* In `reconstruction.tex:715-721`, phrasing minimality solely in terms of
  $\eta(\cdot, \cdot) < 0$ fails when parity excursions nest to depth at least two
  (`lemma4_literal_counterexample`, `lemma4_literal_counterexample_three`); replacing it by
  `IsMinimalBalancedNegPair` yields both existence and endpoint uniqueness
  (`lemma4_minimal_balanced_negPair`, `isMinimalBalancedNegPair_right_unique`,
  `isMinimalBalancedNegPair_left_unique`).
* In `reconstruction.tex:291`, the displayed formula for random strategy $C$ subtracts in the
  player-profit order (`literalRandomStrategyFormula_eq_neg`,
  `literalRandomStrategyFormula_counterexample`).
-/

public section

namespace Papers.arxiv_2212_11766

/-! ### Interval and periodicity helpers -/

private lemma int_eq_emod_add_ediv (a d : ℤ) : a = a % d + a / d * d := by
  have h := Int.mul_ediv_add_emod a d
  linarith

private lemma prod_Icc_insert_left (f : ℤ → ℝ) {u v : ℤ} (huv : u ≤ v) :
    (∏ k ∈ Finset.Icc u v, f k) = f u * ∏ k ∈ Finset.Icc (u + 1) v, f k := by
  have hs : Finset.Icc u v = insert u (Finset.Icc (u + 1) v) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma prod_Icc_insert_right (f : ℤ → ℝ) {u v : ℤ} (huv : u ≤ v) :
    (∏ k ∈ Finset.Icc u v, f k) = f v * ∏ k ∈ Finset.Icc u (v - 1), f k := by
  have hs : Finset.Icc u v = insert v (Finset.Icc u (v - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma sum_nat_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {u w v : ℕ}
    (huw : u ≤ w) (hwv : w < v) :
    (∑ k ∈ Finset.Icc u v, f k) =
      (∑ k ∈ Finset.Icc u w, f k) + ∑ k ∈ Finset.Icc (w + 1) v, f k := by
  have hs : Finset.Icc u v = Finset.Icc u w ∪ Finset.Icc (w + 1) v := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc u w) (Finset.Icc (w + 1) v) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hs, Finset.sum_union hd]

private lemma periodic_add_mul {h : ℕ} {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (i q : ℤ) :
    b (i + q * (2 * (h : ℤ))) = b i := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + ((k : ℤ) + 1) * (2 * (h : ℤ)) = i + (k : ℤ) * (2 * (h : ℤ)) + 2 * (h : ℤ) by ring,
      hper, ih]
  | pred k ih =>
    rw [← hper (i + (-(k : ℤ) - 1) * (2 * (h : ℤ))),
      show i + (-(k : ℤ) - 1) * (2 * (h : ℤ)) + 2 * (h : ℤ) = i + (-(k : ℤ)) * (2 * (h : ℤ)) by
        ring, ih]

/-! ### Negative-block enumeration and $\xi$-factorizations -/

private lemma mem_negBlockList_iff (h : ℕ) (b : ℤ → ℝ) (i : ℤ) :
    i ∈ negBlockList h b ↔ 1 ≤ i ∧ i ≤ 2 * (h : ℤ) ∧ b i < 0 := by
  rw [negBlockList_def]
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨⟨t, ht, heq⟩, hn⟩ ↦ ⟨by omega, by omega, hn⟩,
    fun ⟨h1, h2, hn⟩ ↦ ⟨⟨(i - 1).toNat, by omega, by omega⟩, hn⟩⟩

private lemma negBlockList_pairwise_lt (h : ℕ) (b : ℤ → ℝ) :
    (negBlockList h b).Pairwise (· < ·) := by
  rw [negBlockList_def]
  have hr : (List.range (2 * h)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa using hij
  exact (hr.map (fun t : ℕ ↦ (t : ℤ) + 1) fun u v huv ↦ by omega).filter _

private lemma negBlockIndex_pos_and_neg {h : ℕ} {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (hδ : 0 < negBlockCount h b) (k : ℕ) :
    0 < negBlockIndex h b k ∧ b (negBlockIndex h b k) < 0 := by
  have hL : 0 < (negBlockList h b).length := by simpa [negBlockCount_def] using hδ
  rw [negBlockIndex_def]; simp only [hL, ↓reduceDIte]
  have hmem : (negBlockList h b)[(k - 1) % (negBlockList h b).length]'(Nat.mod_lt _ hL) ∈
      negBlockList h b := List.getElem_mem _
  obtain ⟨h1, _, hlt⟩ := (mem_negBlockList_iff h b _).mp hmem
  have hq : 0 ≤ (((k - 1) / (negBlockList h b).length : ℕ) : ℤ) * (2 * (h : ℤ)) := by positivity
  refine ⟨by linarith, ?_⟩
  rw [add_comm, periodic_add_mul hper]
  exact hlt

private lemma negBlockIndex_strictMono {h : ℕ} {b : ℤ → ℝ}
    (hδ : 0 < negBlockCount h b) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    negBlockIndex h b k₁ < negBlockIndex h b k₂ := by
  have hL : 0 < (negBlockList h b).length := by simpa [negBlockCount_def] using hδ
  rw [negBlockIndex_def, negBlockIndex_def]; simp only [hL, ↓reduceDIte]
  set L := negBlockList h b
  set u₁ := k₁ - 1; set u₂ := k₂ - 1
  have hu : u₁ < u₂ := by omega
  have hr₁_mem : L[u₁ % L.length]'(Nat.mod_lt u₁ hL) ∈ L := List.getElem_mem _
  have hr₂_mem : L[u₂ % L.length]'(Nat.mod_lt u₂ hL) ∈ L := List.getElem_mem _
  obtain ⟨_, hr₁_ub, _⟩ := (mem_negBlockList_iff h b _).mp hr₁_mem
  obtain ⟨hr₂_lb, _, _⟩ := (mem_negBlockList_iff h b _).mp hr₂_mem
  by_cases hq : u₁ / L.length < u₂ / L.length
  · have hq' : ((u₁ / L.length : ℕ) : ℤ) + 1 ≤ ((u₂ / L.length : ℕ) : ℤ) := by exact_mod_cast hq
    have hmul := mul_le_mul_of_nonneg_right hq' (show (0 : ℤ) ≤ 2 * (h : ℤ) by omega)
    linarith
  · have hqe : u₁ / L.length = u₂ / L.length := by
      have := Nat.div_le_div_right (c := L.length) (le_of_lt hu); omega
    have hre : u₁ % L.length < u₂ % L.length := by
      have h1 := Nat.div_add_mod u₁ L.length; have h2 := Nat.div_add_mod u₂ L.length
      rw [hqe] at h1; omega
    have hpair := List.pairwise_iff_getElem.mp (negBlockList_pairwise_lt h b)
      (u₁ % L.length) (u₂ % L.length) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hre
    rw [hqe]; linarith

private lemma negBlockIndex_le_of_le {h : ℕ} {b : ℤ → ℝ}
    (hδ : 0 < negBlockCount h b) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    negBlockIndex h b k₁ ≤ negBlockIndex h b k₂ :=
  (eq_or_lt_of_le hle).elim (fun e ↦ e ▸ le_rfl)
    (fun hlt ↦ le_of_lt (negBlockIndex_strictMono hδ hk₁ hlt))

private lemma exists_negBlockIndex_eq {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) {i : ℤ} (hi : 0 < i) (hbi : b i < 0) :
    0 < negBlockCount h b ∧ ∃ k ≥ 1, negBlockIndex h b k = i := by
  have h2h : (0 : ℤ) < 2 * (h : ℤ) := by omega
  set q : ℕ := ((i - 1) / (2 * (h : ℤ))).toNat
  set rem : ℤ := (i - 1) % (2 * (h : ℤ)) + 1
  have hq_cast : (q : ℤ) = (i - 1) / (2 * (h : ℤ)) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have hi_eq : i = rem + (q : ℤ) * (2 * (h : ℤ)) := by
    have := int_eq_emod_add_ediv (i - 1) (2 * (h : ℤ))
    dsimp only [rem]; rw [hq_cast]; linarith
  have hb_rem : b rem < 0 := by
    have hper_eq := periodic_add_mul hper rem q
    rw [← hi_eq] at hper_eq; linarith
  have hmem : rem ∈ negBlockList h b := (mem_negBlockList_iff h b rem).mpr
    ⟨by have := Int.emod_nonneg (i - 1) (ne_of_gt h2h); omega,
     by have := Int.emod_lt_of_pos (i - 1) h2h; omega, hb_rem⟩
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
  have hL : 0 < (negBlockList h b).length := Nat.zero_lt_of_lt hr
  refine ⟨by rwa [negBlockCount_def], (negBlockList h b).length * q + r + 1, by omega, ?_⟩
  rw [negBlockIndex_def]; simp only [hL, ↓reduceDIte]
  have hsub : (negBlockList h b).length * q + r + 1 - 1 = (negBlockList h b).length * q + r := by
    omega
  simp only [hsub, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, hget]
  linarith

/-- The first negative-point index $c_1$ is the least positive integer $i > 0$ satisfying
$b_i < 0$. -/
theorem negBlockIndex_one_isLeast {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (hδ : 0 < negBlockCount h b) :
    IsLeast {i : ℤ | 0 < i ∧ b i < 0} (negBlockIndex h b 1) := by
  refine ⟨negBlockIndex_pos_and_neg hper hδ 1, fun i ⟨hi, hbi⟩ ↦ ?_⟩
  obtain ⟨_, k, hk, rfl⟩ := exists_negBlockIndex_eq hh hper hi hbi
  exact negBlockIndex_le_of_le hδ (le_refl 1) hk

/-- For every $k \ge 1$, the negative-point index $c_{k+1}$ is the least integer strictly greater
than $c_k$ satisfying $b_i < 0$. -/
theorem negBlockIndex_succ_isLeast {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (hδ : 0 < negBlockCount h b) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {i : ℤ | negBlockIndex h b k < i ∧ b i < 0} (negBlockIndex h b (k + 1)) := by
  refine ⟨⟨negBlockIndex_strictMono hδ hk (Nat.lt_succ_self k),
    (negBlockIndex_pos_and_neg hper hδ (k + 1)).2⟩, fun i ⟨hck, hbi⟩ ↦ ?_⟩
  have hi_pos : 0 < i := lt_trans (negBlockIndex_pos_and_neg hper hδ k).1 hck
  obtain ⟨_, m, hm, rfl⟩ := exists_negBlockIndex_eq hh hper hi_pos hbi
  have hkm : k + 1 ≤ m := by
    by_contra hnot
    linarith [negBlockIndex_le_of_le hδ hm (by omega : m ≤ k)]
  exact negBlockIndex_le_of_le hδ (by omega) hkm

/-- When $\delta = \mathrm{negBlockCount}\ h\ b > 0$, the index $c_\delta$ is the greatest element
of the negative-point sequence $c_k$ ($k \ge 1$) satisfying $c_k \le 2h$. -/
theorem negBlockIndex_delta_isGreatest {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (hδ : 0 < negBlockCount h b) :
    IsGreatest {i : ℤ | (∃ k ≥ 1, i = negBlockIndex h b k) ∧ i ≤ 2 * (h : ℤ)}
      (negBlockIndex h b (negBlockCount h b)) := by
  have hL : 0 < (negBlockList h b).length := by simpa [negBlockCount_def] using hδ
  have hc1_pos : 0 < negBlockIndex h b 1 := (negBlockIndex_one_isLeast hh hper hδ).1.1
  have hcδ_le : negBlockIndex h b (negBlockCount h b) ≤ 2 * (h : ℤ) := by
    rw [negBlockCount_def, negBlockIndex_def]; simp only [hL, ↓reduceDIte]
    have hdiv : ((negBlockList h b).length - 1) / (negBlockList h b).length = 0 :=
      Nat.div_eq_of_lt (by omega)
    have hmem : (negBlockList h b)[((negBlockList h b).length - 1) %
        (negBlockList h b).length]'(Nat.mod_lt _ hL) ∈ negBlockList h b := List.getElem_mem _
    obtain ⟨_, hub, _⟩ := (mem_negBlockList_iff h b _).mp hmem
    simp only [hdiv, Nat.cast_zero, zero_mul, zero_add]; exact hub
  have hc_succ_eq : negBlockIndex h b (negBlockCount h b + 1) =
      2 * (h : ℤ) + negBlockIndex h b 1 := by
    rw [negBlockCount_def, negBlockIndex_def, negBlockIndex_def]
    simp only [hL, ↓reduceDIte, Nat.add_sub_cancel, Nat.div_self hL, Nat.mod_self, Nat.sub_self,
      Nat.zero_div, Nat.zero_mod, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_add]
  refine ⟨⟨⟨negBlockCount h b, hδ, rfl⟩, hcδ_le⟩, ?_⟩
  rintro i ⟨⟨k, hk, rfl⟩, hle⟩
  have hkδ : k ≤ negBlockCount h b := by
    by_contra hnot
    linarith [negBlockIndex_le_of_le hδ (by omega) (by omega : negBlockCount h b + 1 ≤ k)]
  exact negBlockIndex_le_of_le hδ hk hkδ

/-- For all integers $u - 1 \le v$, the signed adjacent product $\xi(u, v)$ equals the product of
$-b_k$ over $k \in [u, v]$. -/
theorem xiFactor_eq_prod_neg (b : ℤ → ℝ) {u v : ℤ} (huv : u - 1 ≤ v) :
    xiFactor b u v = ∏ k ∈ Finset.Icc u v, (-b k) := by
  by_cases heq : v = u - 1
  · subst heq; rw [xiFactor_pred, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  · rw [xiFactor_of_le b (by omega)]
    simp_rw [show ∀ k, -b k = (-1 : ℝ) * b k from fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Int.card_Icc,
      show v + 1 - u = v - u + 1 by ring]

/-- First factorization identity for $\xi$: for $j \ge 0$, peeling off the right endpoint gives
$\xi(i, i + j) = -\xi(i, i + j - 1) b_{i+j}$. -/
theorem xiFactor_factor_right (b : ℤ → ℝ) (i : ℤ) {j : ℤ} (hj : 0 ≤ j) :
    xiFactor b i (i + j) = -xiFactor b i (i + j - 1) * b (i + j) := by
  rw [xiFactor_eq_prod_neg b (by omega), xiFactor_eq_prod_neg b (by omega),
    prod_Icc_insert_right (fun k ↦ -b k) (by omega)]
  ring

/-- Third factorization identity for $\xi$: for $j \ge 0$, peeling off the left endpoint gives
$\xi(i, i + j) = -b_i \xi(i + 1, i + j)$. -/
theorem xiFactor_factor_left (b : ℤ → ℝ) (i : ℤ) {j : ℤ} (hj : 0 ≤ j) :
    xiFactor b i (i + j) = -b i * xiFactor b (i + 1) (i + j) := by
  rw [xiFactor_eq_prod_neg b (by omega), xiFactor_eq_prod_neg b (by omega),
    prod_Icc_insert_left (fun k ↦ -b k) (by omega)]

private lemma xiFactor_mul_split (b : ℤ → ℝ) {u w v : ℤ} (huw : u - 1 ≤ w) (hwv : w ≤ v) :
    xiFactor b u v = xiFactor b u w * xiFactor b (w + 1) v := by
  rw [xiFactor_eq_prod_neg b (by omega), xiFactor_eq_prod_neg b huw,
    xiFactor_eq_prod_neg b (by omega)]
  have hs : Finset.Icc u v = Finset.Icc u w ∪ Finset.Icc (w + 1) v := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc u w) (Finset.Icc (w + 1) v) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hs, Finset.prod_union hd]

/-! ### Minimal balanced parity excursions and repaired factorization lemma -/

/-- For any starting negative-point index $u$, there is at most one right endpoint $v$ forming a
minimal balanced parity-excursion pair $[u, v]$. -/
theorem isMinimalBalancedNegPair_right_unique {c : ℕ → ℤ} {u v₁ v₂ : ℕ}
    (h₁ : IsMinimalBalancedNegPair c u v₁) (h₂ : IsMinimalBalancedNegPair c u v₂) :
    v₁ = v₂ := by
  rw [isMinimalBalancedNegPair_iff] at h₁ h₂
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 v₁ (Finset.mem_Ico.mpr ⟨le_of_lt h₁.1, hlt⟩))
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 v₂ (Finset.mem_Ico.mpr ⟨le_of_lt h₂.1, hgt⟩))

/-- For any ending negative-point index $v$, there is at most one left endpoint $u$ forming a
minimal balanced parity-excursion pair $[u, v]$. -/
theorem isMinimalBalancedNegPair_left_unique {c : ℕ → ℤ} {u₁ u₂ v : ℕ}
    (h₁ : IsMinimalBalancedNegPair c u₁ v) (h₂ : IsMinimalBalancedNegPair c u₂ v) :
    u₁ = u₂ := by
  rw [isMinimalBalancedNegPair_iff] at h₁ h₂
  have key : ∀ {a b : ℕ}, a < b →
      (a < v ∧ ∑ k ∈ Finset.Icc a v, negParityStep c k = 0 ∧
        ∀ w ∈ Finset.Ico a v, ∑ k ∈ Finset.Icc a w, negParityStep c k ≠ 0) →
      (b < v ∧ ∑ k ∈ Finset.Icc b v, negParityStep c k = 0) → False := by
    intro a b hab ha hb
    have hsp := sum_nat_Icc_split (negParityStep c) (u := a) (w := b - 1) (v := v)
      (by omega) (by omega)
    rw [show b - 1 + 1 = b by omega, ha.2.1, hb.2, add_zero] at hsp
    exact ha.2.2 (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hsp.symm
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact False.elim (key hlt h₁ ⟨h₂.1, h₂.2.1⟩)
  · rfl
  · exact False.elim (key hgt h₂ ⟨h₁.1, h₁.2.1⟩)

private lemma filter_neg_Icc_negBlockIndex {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ k, b (k + 2 * (h : ℤ)) = b k) (hδ : 0 < negBlockCount h b)
    {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (Finset.Icc (negBlockIndex h b u) (negBlockIndex h b v)).filter
        (fun k ↦ decide (b k < 0)) =
      (Finset.Icc u v).image (negBlockIndex h b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨⟨hxu, hxv⟩, hbx⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (negBlockIndex_pos_and_neg hper hδ u).1 hxu
    obtain ⟨_, k, hk1, rfl⟩ := exists_negBlockIndex_eq hh hper hx_pos hbx
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · by_contra hku; linarith [negBlockIndex_strictMono hδ hk1 (by omega : k < u)]
    · by_contra hkv; linarith [negBlockIndex_strictMono hδ (by omega : 1 ≤ v) (by omega : v < k)]
  · rintro ⟨k, ⟨huk, hkv⟩, rfl⟩
    exact ⟨⟨negBlockIndex_le_of_le hδ hu huk, negBlockIndex_le_of_le hδ (by omega) hkv⟩,
      (negBlockIndex_pos_and_neg hper hδ k).2⟩

private lemma etaFactor_lt_zero_iff {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ k, b (k + 2 * (h : ℤ)) = b k) (hne : ∀ k, b k ≠ 0)
    (hδ : 0 < negBlockCount h b) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    etaFactor h b u v < 0 ↔
      negParityStep (negBlockIndex h b) u ≠ negParityStep (negBlockIndex h b) v := by
  have hcuv : negBlockIndex h b u ≤ negBlockIndex h b v := negBlockIndex_le_of_le hδ hu huv
  rw [etaFactor_def, xiFactor_eq_prod_neg b (by omega)]
  set I := Finset.Icc (negBlockIndex h b u) (negBlockIndex h b v)
  let p : ℤ → Bool := fun k ↦ decide (b k < 0)
  set Ineg := I.filter (fun k ↦ p k = true)
  set Ipos := I.filter (fun k ↦ ¬ p k = true)
  have hsplit : (∏ k ∈ I, (-b k)) = (∏ k ∈ Ineg, (-b k)) * (∏ k ∈ Ipos, (-b k)) :=
    (Finset.prod_filter_mul_prod_filter_not I (fun k ↦ p k = true) (fun k ↦ -b k)).symm
  have hneg_pos : 0 < ∏ k ∈ Ineg, (-b k) := Finset.prod_pos fun k hk ↦ by
    have hbk : b k < 0 := by simpa [Ineg, p] using (Finset.mem_filter.mp hk).2
    linarith
  have hpos_eq : (∏ k ∈ Ipos, (-b k)) = (-1 : ℝ) ^ Ipos.card * ∏ k ∈ Ipos, b k := by
    simp_rw [show ∀ k, -b k = (-1 : ℝ) * b k from fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpos_pos : 0 < ∏ k ∈ Ipos, b k := Finset.prod_pos fun k hk ↦ by
    have hnb : ¬ b k < 0 := by simpa [Ipos, p] using (Finset.mem_filter.mp hk).2
    exact lt_of_le_of_ne (not_lt.mp hnb) (hne k).symm
  have hP_pos : 0 < (∏ k ∈ Ineg, (-b k)) * (∏ k ∈ Ipos, b k) := mul_pos hneg_pos hpos_pos
  rw [hsplit, hpos_eq, show (∏ k ∈ Ineg, (-b k)) * ((-1 : ℝ) ^ Ipos.card * ∏ k ∈ Ipos, b k) =
      (-1 : ℝ) ^ Ipos.card * ((∏ k ∈ Ineg, (-b k)) * (∏ k ∈ Ipos, b k)) by ring]
  have hsign : (-1 : ℝ) ^ Ipos.card * ((∏ k ∈ Ineg, (-b k)) * (∏ k ∈ Ipos, b k)) < 0 ↔
      ¬ Even Ipos.card := by
    rcases Nat.even_or_odd Ipos.card with hev | hodd
    · simp [hev.neg_one_pow, not_lt_of_ge (le_of_lt hP_pos), hev]
    · simp [hodd.neg_one_pow, hP_pos, Nat.not_even_iff_odd.mpr hodd]
  rw [hsign]
  have hcard_sum : Ineg.card + Ipos.card = I.card :=
    Finset.card_filter_add_card_filter_not (fun k ↦ p k = true)
  have hinj : Set.InjOn (negBlockIndex h b) (Finset.Icc u v : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (ne_of_lt (negBlockIndex_strictMono hδ (by omega) hlt))
    · rfl
    · exact absurd hxy (ne_of_gt (negBlockIndex_strictMono hδ (by omega) hgt))
  have hIneg_card : Ineg.card = v + 1 - u := by
    rw [show Ineg = (Finset.Icc u v).image (negBlockIndex h b) from
        filter_neg_Icc_negBlockIndex hh hper hδ hu huv,
      Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hI_card : (I.card : ℤ) = negBlockIndex h b v - negBlockIndex h b u + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hIpos_cast :
      (Ipos.card : ℤ) = (negBlockIndex h b v - (v : ℤ)) - (negBlockIndex h b u - (u : ℤ)) := by
    have h1 : (Ineg.card : ℤ) + (Ipos.card : ℤ) = (I.card : ℤ) := by exact_mod_cast hcard_sum
    have h2 : (Ineg.card : ℤ) = (v : ℤ) - (u : ℤ) + 1 := by rw [hIneg_card]; omega
    linarith
  rw [← Int.even_natCast, hIpos_cast, Int.even_sub, negParityStep_def, negParityStep_def]
  by_cases heu : Even (negBlockIndex h b u - (u : ℤ)) <;>
    by_cases hev : Even (negBlockIndex h b v - (v : ℤ)) <;> simp [heu, hev]

private lemma negParityStep_eq_one_or_neg_one (c : ℕ → ℤ) (k : ℕ) :
    negParityStep c k = 1 ∨ negParityStep c k = -1 := by
  rw [negParityStep_def]; split_ifs <;> simp

private lemma odd_sub_of_sum_negParityStep_eq_zero {c : ℕ → ℤ} {u v : ℕ} (huv : u ≤ v)
    (hsum : ∑ k ∈ Finset.Icc u v, negParityStep c k = 0) :
    Odd (v - u) := by
  have hdvd : (2 : ℤ) ∣ ∑ k ∈ Finset.Icc u v, (negParityStep c k + 1) :=
    Finset.dvd_sum fun k _ ↦ by
      rcases negParityStep_eq_one_or_neg_one c k with h1 | h2
      · rw [h1]; exact ⟨1, by ring⟩
      · rw [h2]; exact ⟨0, by ring⟩
  rw [Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Icc] at hdvd
  obtain ⟨q, hq⟩ := hdvd; rw [Nat.odd_iff]; omega

private lemma exists_zero_of_step_pm_one (f : ℕ → ℤ) (hf0 : f 0 = 1)
    {N δ : ℕ} (hNδ : N < δ) (hstep : ∀ t < N, f (t + 1) - f t = 1 ∨ f (t + 1) - f t = -1)
    (hfN : f N ≤ 0) :
    ∃ m, 1 ≤ m ∧ m ≤ N ∧ f m = 0 ∧ (∀ r < m, 0 < f r) ∧ f (m - 1) = 1 := by
  have hprefix : ∀ k ≤ N, (∀ r ≤ k, 0 < f r) ∨ (∃ r ≤ k, f r = 0) := by
    intro k hk; induction k with
    | zero =>
      refine Or.inl fun r hr ↦ ?_
      have hr0 : r = 0 := by omega
      rw [hr0]; omega
    | succ k ih =>
      rcases ih (by omega) with hall | ⟨r, hr, hfr⟩
      · have hfk := hall k (le_refl k); have hst := hstep k (by omega)
        rcases eq_or_lt_of_le (by omega : 0 ≤ f (k + 1)) with heq | hpos
        · exact Or.inr ⟨k + 1, le_refl _, heq.symm⟩
        · exact Or.inl fun r hr ↦ (eq_or_lt_of_le hr).elim (· ▸ hpos) (fun h ↦ hall r (by omega))
      · exact Or.inr ⟨r, by omega, hfr⟩
  obtain ⟨r₀, hr₀N, hfr₀⟩ : ∃ r ≤ N, f r = 0 :=
    (hprefix N (le_refl N)).resolve_left fun hall ↦ by have := hall N (le_refl N); omega
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    rw [hr0] at hfr₀; omega
  let S := (Finset.Ico 1 δ).filter (fun m ↦ decide (m ≤ N ∧ f m = 0))
  have hr₀S : r₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
    exact ⟨⟨hr₀_pos, Nat.lt_of_le_of_lt hr₀N hNδ⟩, hr₀N, hfr₀⟩
  let m := S.min' ⟨r₀, hr₀S⟩
  have hmS : m ∈ S := Finset.min'_mem S ⟨r₀, hr₀S⟩
  simp only [S, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq] at hmS
  obtain ⟨⟨hm1, _⟩, hmN, hfm⟩ := hmS
  have hpos_lt : ∀ r < m, 0 < f r := by
    rcases hprefix (m - 1) (by omega) with hall | ⟨r, hr, hfr⟩
    · exact fun r hrm ↦ hall r (by omega)
    · exfalso; by_cases hr1 : 1 ≤ r
      · have hrS : r ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
          exact ⟨⟨hr1, Nat.lt_of_le_of_lt (by omega) hNδ⟩, by omega, hfr⟩
        have := Finset.min'_le S r hrS; omega
      · have hr0 : r = 0 := by omega
        rw [hr0] at hfr; omega
  have hfm1 : f (m - 1) = 1 := by
    have := hpos_lt (m - 1) (by omega); have hst := hstep (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, hfm] at hst; omega
  exact ⟨m, hm1, hmN, hfm, hpos_lt, hfm1⟩

/-- Repaired minimal parity-excursion factorization theorem for negative-endpoint products
$\eta(i, i + j)$: whenever $\delta = \mathrm{negBlockCount}\ h\ b > 1$, $i \ge 1$, $0 < j < \delta$,
and $\eta(i, i + j) < 0$, either there exists an odd $m \in [1, j]$ forming a minimal balanced
parity excursion $[i, i + m]$ with $\eta(i, i + m) < 0$ and the fourth factorization
$\eta(i, i + j) = -\lvert\eta(i, i + m)\rvert \xi(c_{i+m} + 1, c_{i+j})$, or there exists
$n \in [0, j)$ with $j - n$ odd forming a minimal balanced parity excursion $[i + n, i + j]$ with
$\eta(i + n, i + j) < 0$ and the second factorization
$\eta(i, i + j) = -\xi(c_i, c_{i+n} - 1) \lvert\eta(i + n, i + j)\rvert$. -/
theorem lemma4_minimal_balanced_negPair {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ k, b (k + 2 * (h : ℤ)) = b k) (hne : ∀ k, b k ≠ 0) (hδ : 1 < negBlockCount h b)
    {i j : ℕ} (hi : 1 ≤ i) (hj0 : 0 < j) (hjδ : j < negBlockCount h b)
    (heta : etaFactor h b i (i + j) < 0) :
    (∃ m, 0 < m ∧ m ≤ j ∧ Odd m ∧ etaFactor h b i (i + m) < 0 ∧
      IsMinimalBalancedNegPair (negBlockIndex h b) i (i + m) ∧
      etaFactor h b i (i + j) =
        -|etaFactor h b i (i + m)| *
          xiFactor b (negBlockIndex h b (i + m) + 1) (negBlockIndex h b (i + j))) ∨
    (∃ n, n < j ∧ Odd (j - n) ∧ etaFactor h b (i + n) (i + j) < 0 ∧
      IsMinimalBalancedNegPair (negBlockIndex h b) (i + n) (i + j) ∧
      etaFactor h b i (i + j) =
        -xiFactor b (negBlockIndex h b i) (negBlockIndex h b (i + n) - 1) *
          |etaFactor h b (i + n) (i + j)|) := by
  have hδ0 : 0 < negBlockCount h b := Nat.zero_lt_of_lt hδ
  have hs_ne : negParityStep (negBlockIndex h b) i ≠ negParityStep (negBlockIndex h b) (i + j) :=
    (etaFactor_lt_zero_iff hh hper hne hδ0 hi (le_of_lt (Nat.lt_add_of_pos_right hj0))).mp heta
  have hs₀_pm := negParityStep_eq_one_or_neg_one (negBlockIndex h b) i
  have hs₀_ne : negParityStep (negBlockIndex h b) i ≠ 0 := by rcases hs₀_pm with h1 | h2 <;> omega
  let d : ℕ → ℤ := fun k ↦
    negParityStep (negBlockIndex h b) i * negParityStep (negBlockIndex h b) k
  have hd_pm : ∀ k, d k = 1 ∨ d k = -1 := fun k ↦ by
    rcases hs₀_pm with h1 | h2
    · rcases negParityStep_eq_one_or_neg_one (negBlockIndex h b) k with hk1 | hk2
      · simp [d, h1, hk1]
      · simp [d, h1, hk2]
    · rcases negParityStep_eq_one_or_neg_one (negBlockIndex h b) k with hk1 | hk2
      · simp [d, h2, hk1]
      · simp [d, h2, hk2]
  have hdi : d i = 1 := by
    rcases hs₀_pm with h1 | h2
    · simp [d, h1]
    · simp [d, h2]
  have hdij : d (i + j) = -1 := by
    rcases hs₀_pm with h1 | h2 <;>
      rcases negParityStep_eq_one_or_neg_one (negBlockIndex h b) (i + j) with hj1 | hj2
    · exact absurd (h1.trans hj1.symm) hs_ne
    · simp [d, h1, hj2]
    · simp [d, h2, hj1]
    · exact absurd (h2.trans hj2.symm) hs_ne
  have hd_sum_iff : ∀ u v, ∑ k ∈ Finset.Icc u v, d k = 0 ↔
      ∑ k ∈ Finset.Icc u v, negParityStep (negBlockIndex h b) k = 0 := fun u v ↦ by
    simp only [d, ← Finset.mul_sum, mul_eq_zero, hs₀_ne, false_or]
  let D : ℕ → ℤ := fun t ↦ ∑ k ∈ Finset.Icc i (i + t), d k
  have hD0 : D 0 = 1 := by simp [D, hdi]
  have hD_step : ∀ t < j, D (t + 1) - D t = 1 ∨ D (t + 1) - D t = -1 := fun t _ ↦ by
    have hsp := sum_nat_Icc_split d (u := i) (w := i + t) (v := i + (t + 1)) (by omega) (by omega)
    rw [show i + (t + 1) = i + t + 1 by omega, Finset.Icc_self, Finset.sum_singleton] at hsp
    have hsub : D (t + 1) - D t = d (i + t + 1) := by
      dsimp only [D]; rw [show i + (t + 1) = i + t + 1 by omega]; linarith
    rw [hsub]; exact hd_pm (i + t + 1)
  by_cases hDj : D j ≤ 0
  · left
    obtain ⟨m, hm1, hmj, hDm, hDpos, hDm1⟩ := exists_zero_of_step_pm_one D hD0 hjδ hD_step hDj
    have hsum_m := (hd_sum_iff i (i + m)).mp hDm
    have hodd_m : Odd m := by
      simpa using odd_sub_of_sum_negParityStep_eq_zero (Nat.le_add_right i m) hsum_m
    have hdim : d (i + m) = -1 := by
      have hsp := sum_nat_Icc_split d (u := i) (w := i + (m - 1)) (v := i + m) (by omega) (by omega)
      rw [show i + (m - 1) + 1 = i + m by omega, Finset.Icc_self, Finset.sum_singleton] at hsp
      change D m = D (m - 1) + d (i + m) at hsp; omega
    have heta_m : etaFactor h b i (i + m) < 0 := by
      rw [etaFactor_lt_zero_iff hh hper hne hδ0 hi (Nat.le_add_right i m)]
      intro heq; have : d i = d (i + m) := by dsimp only [d]; rw [heq]
      omega
    have hmin_m : IsMinimalBalancedNegPair (negBlockIndex h b) i (i + m) := by
      rw [isMinimalBalancedNegPair_iff]; refine ⟨by omega, hsum_m, fun w hw hzero ↦ ?_⟩
      rw [Finset.mem_Ico] at hw
      have hdz := (hd_sum_iff i w).mpr hzero
      rw [show w = i + (w - i) by omega] at hdz
      exact absurd hdz (ne_of_gt (hDpos (w - i) (by omega)))
    have hfac_m : etaFactor h b i (i + j) = -|etaFactor h b i (i + m)| *
        xiFactor b (negBlockIndex h b (i + m) + 1) (negBlockIndex h b (i + j)) := by
      rw [abs_of_neg heta_m, neg_neg, etaFactor_def, etaFactor_def]
      exact xiFactor_mul_split b
        (by have := negBlockIndex_le_of_le hδ0 hi (Nat.le_add_right i m); omega)
        (negBlockIndex_le_of_le hδ0 (by omega) (by omega))
    exact ⟨m, hm1, hmj, hodd_m, heta_m, hmin_m, hfac_m⟩
  · right
    let B : ℕ → ℤ := fun t ↦ -(∑ k ∈ Finset.Icc (i + j - t) (i + j), d k)
    have hB0 : B 0 = 1 := by simp [B, hdij]
    have hBj : B j ≤ 0 := by
      have hBD : B j = -D j := by simp [B, D]
      omega
    have hB_step : ∀ t < j, B (t + 1) - B t = 1 ∨ B (t + 1) - B t = -1 := fun t ht ↦ by
      have hsp := sum_nat_Icc_split d (u := i + j - (t + 1)) (w := i + j - (t + 1)) (v := i + j)
        (le_refl _) (by omega)
      rw [Finset.Icc_self, Finset.sum_singleton,
        show i + j - (t + 1) + 1 = i + j - t by omega] at hsp
      have hsub : B (t + 1) - B t = -d (i + j - (t + 1)) := by dsimp only [B]; linarith
      rw [hsub]; rcases hd_pm (i + j - (t + 1)) with h1 | h2 <;> omega
    obtain ⟨t, ht1, htj, hBt, hBpos, hBt1⟩ := exists_zero_of_step_pm_one B hB0 hjδ hB_step hBj
    set n := j - t
    have hin_eq : i + n = i + j - t := by omega
    have hsum_d : ∑ k ∈ Finset.Icc (i + n) (i + j), d k = 0 := by
      rw [hin_eq]; have : -(∑ k ∈ Finset.Icc (i + j - t) (i + j), d k) = 0 := hBt; omega
    have hsum_n := (hd_sum_iff (i + n) (i + j)).mp hsum_d
    have hodd_n : Odd (j - n) := by
      rw [show j - n = (i + j) - (i + n) by omega]
      exact odd_sub_of_sum_negParityStep_eq_zero (by omega) hsum_n
    have hdin : d (i + n) = 1 := by
      have hsp := sum_nat_Icc_split d (u := i + j - t) (w := i + j - t) (v := i + j)
        (le_refl _) (by omega)
      rw [Finset.Icc_self, Finset.sum_singleton,
        show i + j - t + 1 = i + j - (t - 1) by omega] at hsp
      have hsub : B t = B (t - 1) - d (i + j - t) := by dsimp only [B]; linarith
      rw [← hin_eq] at hsub; omega
    have heta_n : etaFactor h b (i + n) (i + j) < 0 := by
      rw [etaFactor_lt_zero_iff hh hper hne hδ0 (by omega) (by omega)]
      intro heq; have : d (i + n) = d (i + j) := by dsimp only [d]; rw [heq]
      omega
    have hmin_n : IsMinimalBalancedNegPair (negBlockIndex h b) (i + n) (i + j) := by
      rw [isMinimalBalancedNegPair_iff]; refine ⟨by omega, hsum_n, fun w hw hzero ↦ ?_⟩
      rw [Finset.mem_Ico] at hw
      have hdz := (hd_sum_iff (i + n) w).mpr hzero
      have hsp := sum_nat_Icc_split d hw.1 hw.2
      rw [hsum_d, hdz, zero_add] at hsp
      have hBr : B (i + j - (w + 1)) = 0 := by
        simp [B, show i + j - (i + j - (w + 1)) = w + 1 by omega, hsp.symm]
      have := hBpos (i + j - (w + 1)) (by omega); omega
    have hfac_n : etaFactor h b i (i + j) =
        -xiFactor b (negBlockIndex h b i) (negBlockIndex h b (i + n) - 1) *
          |etaFactor h b (i + n) (i + j)| := by
      rw [abs_of_neg heta_n, etaFactor_def, etaFactor_def]
      have hcin := negBlockIndex_le_of_le hδ0 hi (Nat.le_add_right i n)
      have hcnj := negBlockIndex_le_of_le hδ0 (by omega : 1 ≤ i + n) (by omega : i + n ≤ i + j)
      have hsp := xiFactor_mul_split b (u := negBlockIndex h b i)
        (w := negBlockIndex h b (i + n) - 1) (v := negBlockIndex h b (i + j))
        (by omega) (by omega)
      rw [show negBlockIndex h b (i + n) - 1 + 1 = negBlockIndex h b (i + n) by ring] at hsp
      linarith
    exact ⟨n, by omega, hodd_n, heta_n, hmin_n, hfac_n⟩

private lemma blockTerm_eq_odd_or_even {h : ℕ} (hh : 0 < h) (rRun sRun : Fin h → ℕ)
    (pA pB : ℝ) (i : ℤ) :
    (∃ j : Fin h, blockTerm h rRun sRun pA pB i = (-1 : ℝ) ^ rRun j * (1 - pA) ^ rRun j) ∨
      (∃ j : Fin h, blockTerm h rRun sRun pA pB i = (-1 : ℝ) ^ sRun j * (1 - pB) ^ sRun j) := by
  have h2h : (0 : ℤ) < 2 * (h : ℤ) := by omega
  set q : ℤ := (i - 1) / (2 * (h : ℤ))
  set m : ℕ := ((i - 1) % (2 * (h : ℤ))).toNat
  have hm_lt : (i - 1) % (2 * (h : ℤ)) < 2 * (h : ℤ) := Int.emod_lt_of_pos _ h2h
  have hm_cast : (m : ℤ) = (i - 1) % (2 * (h : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt h2h))
  have hi_eq : i = ((m : ℤ) + 1) + q * (2 * (h : ℤ)) := by
    have := int_eq_emod_add_ediv (i - 1) (2 * (h : ℤ))
    rw [← hm_cast] at this; dsimp only [q]; linarith
  have hper_i : blockTerm h rRun sRun pA pB i = blockTerm h rRun sRun pA pB ((m : ℤ) + 1) := by
    rw [hi_eq, periodic_add_mul (blockTerm_periodic h rRun sRun pA pB)]
  let j : Fin h := ⟨m / 2, by omega⟩
  by_cases hmod : m % 2 = 0
  · exact Or.inl ⟨j, by rw [hper_i, show (m : ℤ) + 1 = 2 * (j.1 : ℤ) + 1 by simp [j]; omega,
      blockTerm_odd]⟩
  · exact Or.inr ⟨j, by rw [hper_i, show (m : ℤ) + 1 = 2 * ((j.1 : ℤ) + 1) by simp [j]; omega,
      blockTerm_even]⟩

private lemma blockTerm_ne_zero {h : ℕ} (hh : 0 < h) (rRun sRun : Fin h → ℕ)
    {pA pB : ℝ} (hpA : pA ≠ 1) (hpB : pB ≠ 1) (i : ℤ) :
    blockTerm h rRun sRun pA pB i ≠ 0 := by
  have hqA : 1 - pA ≠ 0 := sub_ne_zero.mpr hpA.symm
  have hqB : 1 - pB ≠ 0 := sub_ne_zero.mpr hpB.symm
  rcases blockTerm_eq_odd_or_even hh rRun sRun pA pB i with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    rw [hj] <;> positivity

/-- Concrete alternating strategy ($h = 4$, $r = (1, 1, 1, 1)$, $s = (1, 1, 1, 2)$, $p_A = 1/3$,
$p_B = 2/3$, $i = 4$, $j = 6$) refuting the literal sign-minimality condition when parity
excursions nest to depth two, even if interior indices have opposite parity. -/
theorem lemma4_literal_counterexample :
    let rRun : Fin 4 → ℕ := ![1, 1, 1, 1]
    let sRun : Fin 4 → ℕ := ![1, 1, 1, 2]
    let b := blockTerm 4 rRun sRun (1 / 3) (2 / 3)
    negBlockCount 4 b = 7 ∧ etaFactor 4 b 4 (4 + 6) < 0 ∧
      ¬ ((∃ m, 0 < m ∧ m ≤ 6 ∧ Odd m ∧ etaFactor 4 b 4 (4 + m) < 0 ∧
          ∀ m0, 0 < m0 → m0 < m →
            ¬ (etaFactor 4 b 4 (4 + m0) < 0 ∨ etaFactor 4 b (4 + m0) (4 + m) < 0)) ∨
        (∃ n, n < 6 ∧ Odd (6 - n) ∧ etaFactor 4 b (4 + n) (4 + 6) < 0 ∧
          ∀ m0p, n < m0p → m0p < 6 →
            ¬ (etaFactor 4 b (4 + n) (4 + m0p) < 0 ∨ etaFactor 4 b (4 + m0p) (4 + 6) < 0))) := by
  intro rRun sRun b
  have hb1 : b 1 = -2 / 3 := by
    have := blockTerm_odd 4 rRun sRun (1 / 3) (2 / 3) 0; norm_num [b, rRun] at this ⊢; exact this
  have hb2 : b 2 = -1 / 3 := by
    have := blockTerm_even 4 rRun sRun (1 / 3) (2 / 3) 0; norm_num [b, sRun] at this ⊢; exact this
  have hb3 : b 3 = -2 / 3 := by
    have := blockTerm_odd 4 rRun sRun (1 / 3) (2 / 3) 1; norm_num [b, rRun] at this ⊢; exact this
  have hb4 : b 4 = -1 / 3 := by
    have := blockTerm_even 4 rRun sRun (1 / 3) (2 / 3) 1; norm_num [b, sRun] at this ⊢; exact this
  have hb5 : b 5 = -2 / 3 := by
    have := blockTerm_odd 4 rRun sRun (1 / 3) (2 / 3) 2; norm_num [b, rRun] at this ⊢; exact this
  have hb6 : b 6 = -1 / 3 := by
    have := blockTerm_even 4 rRun sRun (1 / 3) (2 / 3) 2; norm_num [b, sRun] at this ⊢; exact this
  have hb7 : b 7 = -2 / 3 := by
    have := blockTerm_odd 4 rRun sRun (1 / 3) (2 / 3) 3; norm_num [b, rRun] at this ⊢; exact this
  have hb8 : b 8 = 1 / 9 := by
    have := blockTerm_even 4 rRun sRun (1 / 3) (2 / 3) 3; norm_num [b, sRun] at this ⊢; exact this
  have hL : negBlockList 4 b = [1, 2, 3, 4, 5, 6, 7] := by
    rw [negBlockList_def]
    rw [show (List.range (2 * 4)).map (fun t : ℕ ↦ (t : ℤ) + 1) = [1, 2, 3, 4, 5, 6, 7, 8] by
      decide]
    norm_num [List.filter, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
  have hδ : negBlockCount 4 b = 7 := by rw [negBlockCount_def, hL]; rfl
  have hc : ∀ k, negBlockIndex 4 b k = (((k - 1) / 7 : ℕ) : ℤ) * 8 +
      [1, 2, 3, 4, 5, 6, 7][(k - 1) % 7]'(Nat.mod_lt _ (by decide)) := fun k ↦ by
    rw [negBlockIndex_def]; simp [hL]
  have hs4 : negParityStep (negBlockIndex 4 b) 4 = 1 := by rw [negParityStep_def, hc 4]; decide
  have hs5 : negParityStep (negBlockIndex 4 b) 5 = 1 := by rw [negParityStep_def, hc 5]; decide
  have hs7 : negParityStep (negBlockIndex 4 b) 7 = 1 := by rw [negParityStep_def, hc 7]; decide
  have hs8 : negParityStep (negBlockIndex 4 b) 8 = -1 := by rw [negParityStep_def, hc 8]; decide
  have hs9 : negParityStep (negBlockIndex 4 b) 9 = -1 := by rw [negParityStep_def, hc 9]; decide
  have hs10 : negParityStep (negBlockIndex 4 b) 10 = -1 := by rw [negParityStep_def, hc 10]; decide
  have heta_iff := fun {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) ↦
    etaFactor_lt_zero_iff (by decide) (blockTerm_periodic 4 rRun sRun (1 / 3) (2 / 3))
      (blockTerm_ne_zero (by decide) rRun sRun (by norm_num) (by norm_num))
      (by rw [hδ]; decide) hu huv
  refine ⟨hδ, (heta_iff (by decide) (by decide)).mpr (by rw [hs4, hs10]; decide), ?_⟩
  rintro (⟨m, hm0, hm6, hmodd, hetam, hminm⟩ | ⟨n, hn6, hnodd, hetan, hminn⟩)
  · rw [Nat.odd_iff] at hmodd
    rcases (by omega : m = 1 ∨ m = 3 ∨ m = 5) with rfl | rfl | rfl
    · exact absurd ((heta_iff (by decide) (by decide)).mp hetam) (by rw [hs4, hs5]; decide)
    · exact absurd ((heta_iff (by decide) (by decide)).mp hetam) (by rw [hs4, hs7]; decide)
    · exact hminm 3 (by decide) (by decide)
        (Or.inr ((heta_iff (by decide) (by decide)).mpr (by rw [hs7, hs9]; decide)))
  · rw [Nat.odd_iff] at hnodd
    rcases (by omega : n = 1 ∨ n = 3 ∨ n = 5) with rfl | rfl | rfl
    · exact hminn 4 (by decide) (by decide)
        (Or.inl ((heta_iff (by decide) (by decide)).mpr (by rw [hs5, hs8]; decide)))
    · exact hminn 4 (by decide) (by decide)
        (Or.inl ((heta_iff (by decide) (by decide)).mpr (by rw [hs7, hs8]; decide)))
    · exact absurd ((heta_iff (by decide) (by decide)).mp hetan) (by rw [hs9, hs10]; decide)

/-- Smaller three-block alternating strategy ($h = 3$, $r = (1, 1, 1)$, $s = (1, 1, 2)$,
$p_A = 1/3$, $p_B = 2/3$, $i = 3$, $j = 4$) refuting the literal sign-minimality condition. -/
theorem lemma4_literal_counterexample_three :
    let rRun : Fin 3 → ℕ := ![1, 1, 1]
    let sRun : Fin 3 → ℕ := ![1, 1, 2]
    let b := blockTerm 3 rRun sRun (1 / 3) (2 / 3)
    negBlockCount 3 b = 5 ∧ etaFactor 3 b 3 (3 + 4) < 0 ∧
      ¬ ((∃ m, 0 < m ∧ m ≤ 4 ∧ Odd m ∧ etaFactor 3 b 3 (3 + m) < 0 ∧
          ∀ m0, 0 < m0 → m0 < m →
            ¬ (etaFactor 3 b 3 (3 + m0) < 0 ∨ etaFactor 3 b (3 + m0) (3 + m) < 0)) ∨
        (∃ n, n < 4 ∧ Odd (4 - n) ∧ etaFactor 3 b (3 + n) (3 + 4) < 0 ∧
          ∀ m0p, n < m0p → m0p < 4 →
            ¬ (etaFactor 3 b (3 + n) (3 + m0p) < 0 ∨ etaFactor 3 b (3 + m0p) (3 + 4) < 0))) := by
  intro rRun sRun b
  have hb1 : b 1 = -2 / 3 := by
    have := blockTerm_odd 3 rRun sRun (1 / 3) (2 / 3) 0; norm_num [b, rRun] at this ⊢; exact this
  have hb2 : b 2 = -1 / 3 := by
    have := blockTerm_even 3 rRun sRun (1 / 3) (2 / 3) 0; norm_num [b, sRun] at this ⊢; exact this
  have hb3 : b 3 = -2 / 3 := by
    have := blockTerm_odd 3 rRun sRun (1 / 3) (2 / 3) 1; norm_num [b, rRun] at this ⊢; exact this
  have hb4 : b 4 = -1 / 3 := by
    have := blockTerm_even 3 rRun sRun (1 / 3) (2 / 3) 1; norm_num [b, sRun] at this ⊢; exact this
  have hb5 : b 5 = -2 / 3 := by
    have := blockTerm_odd 3 rRun sRun (1 / 3) (2 / 3) 2; norm_num [b, rRun] at this ⊢; exact this
  have hb6 : b 6 = 1 / 9 := by
    have := blockTerm_even 3 rRun sRun (1 / 3) (2 / 3) 2; norm_num [b, sRun] at this ⊢; exact this
  have hL : negBlockList 3 b = [1, 2, 3, 4, 5] := by
    rw [negBlockList_def]
    rw [show (List.range (2 * 3)).map (fun t : ℕ ↦ (t : ℤ) + 1) = [1, 2, 3, 4, 5, 6] by decide]
    norm_num [List.filter, hb1, hb2, hb3, hb4, hb5, hb6]
  have hδ : negBlockCount 3 b = 5 := by rw [negBlockCount_def, hL]; rfl
  have hc : ∀ k, negBlockIndex 3 b k = (((k - 1) / 5 : ℕ) : ℤ) * 6 +
      [1, 2, 3, 4, 5][(k - 1) % 5]'(Nat.mod_lt _ (by decide)) := fun k ↦ by
    rw [negBlockIndex_def]; simp [hL]
  have hs3 : negParityStep (negBlockIndex 3 b) 3 = 1 := by rw [negParityStep_def, hc 3]; decide
  have hs4 : negParityStep (negBlockIndex 3 b) 4 = 1 := by rw [negParityStep_def, hc 4]; decide
  have hs5 : negParityStep (negBlockIndex 3 b) 5 = 1 := by rw [negParityStep_def, hc 5]; decide
  have hs6 : negParityStep (negBlockIndex 3 b) 6 = -1 := by rw [negParityStep_def, hc 6]; decide
  have hs7 : negParityStep (negBlockIndex 3 b) 7 = -1 := by rw [negParityStep_def, hc 7]; decide
  have heta_iff := fun {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) ↦
    etaFactor_lt_zero_iff (by decide) (blockTerm_periodic 3 rRun sRun (1 / 3) (2 / 3))
      (blockTerm_ne_zero (by decide) rRun sRun (by norm_num) (by norm_num))
      (by rw [hδ]; decide) hu huv
  refine ⟨hδ, (heta_iff (by decide) (by decide)).mpr (by rw [hs3, hs7]; decide), ?_⟩
  rintro (⟨m, hm0, hm4, hmodd, hetam, hminm⟩ | ⟨n, hn4, hnodd, hetan, hminn⟩)
  · rw [Nat.odd_iff] at hmodd
    rcases (by omega : m = 1 ∨ m = 3) with rfl | rfl
    · exact absurd ((heta_iff (by decide) (by decide)).mp hetam) (by rw [hs3, hs4]; decide)
    · exact hminm 2 (by decide) (by decide)
        (Or.inr ((heta_iff (by decide) (by decide)).mpr (by rw [hs5, hs6]; decide)))
  · rw [Nat.odd_iff] at hnodd
    rcases (by omega : n = 1 ∨ n = 3) with rfl | rfl
    · exact hminn 2 (by decide) (by decide)
        (Or.inr ((heta_iff (by decide) (by decide)).mpr (by rw [hs5, hs7]; decide)))
    · exact absurd ((heta_iff (by decide) (by decide)).mp hetan) (by rw [hs6, hs7]; decide)

/-! ### Rewritten $Q$ identities, Horner polynomials, and strict positivity $Q > 0$ and $S > 0$ -/

private def sumPeriodXi (h : ℕ) (b : ℤ → ℝ) (m : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (2 * h), xiFactor b m (m + (j : ℤ) - 1)

private lemma prod_Icc_period_eq {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (m : ℤ) :
    (∏ i ∈ Finset.Icc m (m + 2 * (h : ℤ) - 1), b i) =
      ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i := by
  have hstep : ∀ k : ℤ,
      (∏ i ∈ Finset.Icc (k + 1) (k + 1 + 2 * (h : ℤ) - 1), b i) =
        ∏ i ∈ Finset.Icc k (k + 2 * (h : ℤ) - 1), b i := fun k ↦ by
    rw [prod_Icc_insert_right b (u := k + 1) (v := k + 1 + 2 * (h : ℤ) - 1) (by omega),
      prod_Icc_insert_left b (u := k) (v := k + 2 * (h : ℤ) - 1) (by omega),
      show k + 1 + 2 * (h : ℤ) - 1 - 1 = k + 2 * (h : ℤ) - 1 by ring,
      show k + 1 + 2 * (h : ℤ) - 1 = k + 2 * (h : ℤ) by ring, hper k]
  have hshift : ∀ d : ℤ,
      (∏ i ∈ Finset.Icc (1 + d) (1 + d + 2 * (h : ℤ) - 1), b i) =
        ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i := by
    intro d; induction d using Int.induction_on with
    | zero => rw [add_zero, show (1 : ℤ) + 2 * (h : ℤ) - 1 = 2 * (h : ℤ) by ring]
    | succ k ih => rw [show (1 : ℤ) + ((k : ℤ) + 1) = (1 + (k : ℤ)) + 1 by ring, hstep, ih]
    | pred k ih =>
      rw [← hstep (1 + (-(k : ℤ) - 1)),
        show (1 : ℤ) + (-(k : ℤ) - 1) + 1 = 1 + (-(k : ℤ)) by ring, ih]
  simpa [show 1 + (m - 1) = m by ring] using hshift (m - 1)

private lemma xiFactor_periodic {h : ℕ} {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (u v : ℤ) :
    xiFactor b (u + 2 * (h : ℤ)) (v + 2 * (h : ℤ)) = xiFactor b u v := by
  by_cases huv : u - 1 ≤ v
  · rw [xiFactor_eq_prod_neg b (by omega), xiFactor_eq_prod_neg b huv]
    have himg : Finset.Icc (u + 2 * (h : ℤ)) (v + 2 * (h : ℤ)) =
        (Finset.Icc u v).image (fun k ↦ k + 2 * (h : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨x - 2 * (h : ℤ), ⟨by omega, by omega⟩, by ring⟩,
        fun ⟨k, hk, heq⟩ ↦ by subst heq; exact ⟨by omega, by omega⟩⟩
    rw [himg, Finset.prod_image (fun x _ y _ hxy ↦ by linarith)]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hper k]
  · have h1 : v + 2 * (h : ℤ) ≠ u + 2 * (h : ℤ) - 1 := by omega
    have h2 : ¬ u + 2 * (h : ℤ) ≤ v + 2 * (h : ℤ) := by omega
    have h3 : v ≠ u - 1 := by omega
    have h4 : ¬ u ≤ v := by omega
    simp [xiFactor_def, h1, h2, h3, h4]

private lemma sumPeriodXi_periodic {h : ℕ} {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (m : ℤ) :
    sumPeriodXi h b (m + 2 * (h : ℤ)) = sumPeriodXi h b m := by
  simp only [sumPeriodXi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show m + 2 * (h : ℤ) + (j : ℤ) - 1 = (m + (j : ℤ) - 1) + 2 * (h : ℤ) by ring]
  exact xiFactor_periodic hper m (m + (j : ℤ) - 1)

private lemma sumPeriodXi_step {h : ℕ} (hh : 0 < h) {b : ℤ → ℝ}
    (hper : ∀ i, b (i + 2 * (h : ℤ)) = b i) (m : ℤ) :
    sumPeriodXi h b m =
      (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i) - b m * sumPeriodXi h b (m + 1) := by
  set n := 2 * h - 1
  have hlen : 2 * h = n + 1 := by omega
  have h1 : sumPeriodXi h b m =
      1 - b m * ∑ k ∈ Finset.range n, xiFactor b (m + 1) (m + (k : ℤ)) := by
    conv_lhs => rw [sumPeriodXi, hlen, Finset.sum_range_succ']
    have h0 : xiFactor b m (m + ((0 : ℕ) : ℤ) - 1) = 1 := by simp
    have hsum : (∑ k ∈ Finset.range n, xiFactor b m (m + ((k + 1 : ℕ) : ℤ) - 1)) =
        -b m * ∑ k ∈ Finset.range n, xiFactor b (m + 1) (m + (k : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show m + ((k + 1 : ℕ) : ℤ) - 1 = m + (k : ℤ) by push_cast; ring]
      exact xiFactor_factor_left b m (Nat.cast_nonneg k)
    rw [h0, hsum]; ring
  have h2 : sumPeriodXi h b (m + 1) =
      (∑ k ∈ Finset.range n, xiFactor b (m + 1) (m + (k : ℤ))) +
        xiFactor b (m + 1) (m + (2 * (h : ℤ) - 1)) := by
    conv_lhs => rw [sumPeriodXi, hlen, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [show m + 1 + (k : ℤ) - 1 = m + (k : ℤ) by ring]
    · rw [show (n : ℤ) = 2 * (h : ℤ) - 1 by omega,
        show m + 1 + (2 * (h : ℤ) - 1) - 1 = m + (2 * (h : ℤ) - 1) by ring]
  have hlast : -b m * xiFactor b (m + 1) (m + (2 * (h : ℤ) - 1)) =
      ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i := by
    rw [← xiFactor_factor_left b m (j := 2 * (h : ℤ) - 1) (by omega),
      xiFactor_of_le b (by omega),
      show m + (2 * (h : ℤ) - 1) - m + 1 = (2 * h : ℕ) by push_cast; ring, Int.toNat_natCast,
      (even_two_mul h).neg_one_pow, one_mul,
      show m + (2 * (h : ℤ) - 1) = m + 2 * (h : ℤ) - 1 by ring,
      prod_Icc_period_eq hh hper m]
  rw [h1, h2]; linarith

private lemma structureFactorQ_eq_sumPeriodXi {h : ℕ} (hh : 0 < h)
    (rRun sRun : Fin h → ℕ) (pA pB : ℝ) :
    structureFactorQ h rRun sRun pA pB =
      (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
        sumPeriodXi h (blockTerm h rRun sRun pA pB) m) -
      (h : ℝ) * (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), blockTerm h rRun sRun pA pB i) := by
  let b := blockTerm h rRun sRun pA pB
  rw [structureFactorQ_def]
  have hinner : ∀ m : ℤ, sumPeriodXi h b m =
      1 + ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
        (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i := fun m ↦ by
    simp only [sumPeriodXi]
    have hs : Finset.range (2 * h) = insert 0 (Finset.Icc 1 (2 * h - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show m + ((0 : ℕ) : ℤ) - 1 = m - 1 by ring, xiFactor_pred]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [xiFactor_of_le b (by omega), show m + (j : ℤ) - 1 - m + 1 = (j : ℤ) by ring,
      Int.toNat_natCast]
  have hsum : (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), sumPeriodXi h b m) =
      2 * (h : ℝ) + ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
          (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc,
      show 2 * (h : ℤ) + 1 - 1 = ((2 * h : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      nsmul_eq_mul]
    push_cast; ring
  change (h : ℝ) + (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)),
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 * h - 1),
        (-1 : ℝ) ^ j * ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i) +
      (h : ℝ) * ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i =
    (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), sumPeriodXi h b m) -
      (h : ℝ) * (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i)
  linarith

private lemma sum_Icc_two_mul_split (h : ℕ) (f : ℤ → ℝ) :
    (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), f m) =
      ∑ l ∈ Finset.Icc (1 : ℕ) h, (f (2 * (l : ℤ) - 1) + f (2 * (l : ℤ))) := by
  induction h with
  | zero => simp
  | succ k ih =>
    have hsL : Finset.Icc (1 : ℤ) (2 * ((k + 1 : ℕ) : ℤ)) =
        insert (2 * (k : ℤ) + 2) (insert (2 * (k : ℤ) + 1) (Finset.Icc 1 (2 * (k : ℤ)))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsR : Finset.Icc (1 : ℕ) (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsL, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      hsR, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    push_cast
    rw [show 2 * ((k : ℤ) + 1) - 1 = 2 * (k : ℤ) + 1 by ring,
      show 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 by ring]
    ring

private lemma sum_odd_shift_eq {h : ℕ} (hh : 0 < h) (g : ℤ → ℝ)
    (hper : g (1 + 2 * (h : ℤ)) = g 1) :
    (∑ l ∈ Finset.Icc (1 : ℕ) h, g (2 * (l : ℤ) - 1)) =
      ∑ l ∈ Finset.Icc (1 : ℕ) h, g (2 * (l : ℤ) + 1) := by
  have htel : ∀ k : ℕ, 0 < k →
      (∑ l ∈ Finset.Icc (1 : ℕ) k, g (2 * (l : ℤ) + 1)) -
        (∑ l ∈ Finset.Icc (1 : ℕ) k, g (2 * (l : ℤ) - 1)) =
      g (1 + 2 * (k : ℤ)) - g 1 := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hs : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
        rw [hs, Finset.sum_insert hm, Finset.sum_insert hm]
        have hprev := ih (Nat.pos_of_ne_zero hm0)
        push_cast at hprev ⊢
        rw [show 2 * ((m : ℤ) + 1) - 1 = 1 + 2 * (m : ℤ) by ring,
          show 2 * ((m : ℤ) + 1) + 1 = 1 + 2 * ((m : ℤ) + 1) by ring]
        linarith
  linarith [htel h hh]

/-- Rewritten representation of the structure factor $Q$ grouping adjacent even and odd indices:
$Q = \sum_{l=1}^h (1 - b_{2l}) \sum_{j=0}^{2h-1} \xi(2l + 1, 2l + j)$. -/
theorem structureFactorQ_eq_sum_even_xi {h : ℕ} (hh : 0 < h) (rRun sRun : Fin h → ℕ)
    (pA pB : ℝ) :
    structureFactorQ h rRun sRun pA pB =
      ∑ l ∈ Finset.Icc (1 : ℕ) h,
        (1 - blockTerm h rRun sRun pA pB (2 * (l : ℤ))) *
          ∑ j ∈ Finset.range (2 * h),
            xiFactor (blockTerm h rRun sRun pA pB) (2 * (l : ℤ) + 1) (2 * (l : ℤ) + (j : ℤ)) := by
  let b := blockTerm h rRun sRun pA pB
  have hper := blockTerm_periodic h rRun sRun pA pB
  rw [structureFactorQ_eq_sumPeriodXi hh rRun sRun pA pB, sum_Icc_two_mul_split,
    Finset.sum_add_distrib, sum_odd_shift_eq hh (sumPeriodXi h b) (sumPeriodXi_periodic hper 1)]
  have heven : (∑ l ∈ Finset.Icc (1 : ℕ) h, sumPeriodXi h b (2 * (l : ℤ))) =
      (h : ℝ) * (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i) -
        ∑ l ∈ Finset.Icc (1 : ℕ) h, b (2 * (l : ℤ)) * sumPeriodXi h b (2 * (l : ℤ) + 1) := by
    have hstep_l : ∀ l : ℕ, sumPeriodXi h b (2 * (l : ℤ)) =
        (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i) -
          b (2 * (l : ℤ)) * sumPeriodXi h b (2 * (l : ℤ) + 1) := fun l ↦
      sumPeriodXi_step hh hper (2 * (l : ℤ))
    simp_rw [hstep_l, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show h + 1 - 1 = h by omega, nsmul_eq_mul]
    ring
  rw [heven]
  have hcomb : (∑ l ∈ Finset.Icc (1 : ℕ) h, sumPeriodXi h b (2 * (l : ℤ) + 1)) -
      (∑ l ∈ Finset.Icc (1 : ℕ) h, b (2 * (l : ℤ)) * sumPeriodXi h b (2 * (l : ℤ) + 1)) =
      ∑ l ∈ Finset.Icc (1 : ℕ) h, (1 - b (2 * (l : ℤ))) * sumPeriodXi h b (2 * (l : ℤ) + 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ l ∈ Finset.Icc (1 : ℕ) h, (1 - b (2 * (l : ℤ))) *
      ∑ j ∈ Finset.range (2 * h), xiFactor b (2 * (l : ℤ) + 1) (2 * (l : ℤ) + (j : ℤ))) =
      ∑ l ∈ Finset.Icc (1 : ℕ) h, (1 - b (2 * (l : ℤ))) * sumPeriodXi h b (2 * (l : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun l _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [show 2 * (l : ℤ) + 1 + (j : ℤ) - 1 = 2 * (l : ℤ) + (j : ℤ) by ring]
  change (∑ l ∈ Finset.Icc (1 : ℕ) h, sumPeriodXi h b (2 * (l : ℤ) + 1)) +
      ((h : ℝ) * (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i) -
        ∑ l ∈ Finset.Icc (1 : ℕ) h, b (2 * (l : ℤ)) * sumPeriodXi h b (2 * (l : ℤ) + 1)) -
      (h : ℝ) * (1 - ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i) =
    ∑ l ∈ Finset.Icc (1 : ℕ) h, (1 - b (2 * (l : ℤ))) *
      ∑ j ∈ Finset.range (2 * h), xiFactor b (2 * (l : ℤ) + 1) (2 * (l : ℤ) + (j : ℤ))
  rw [hrhs]; linarith

private lemma nestedBlockPoly_cons (b : ℤ → ℝ) {u v : ℤ} (huv : u ≤ v) :
    nestedBlockPoly b u v = 1 - b u * nestedBlockPoly b (u + 1) v := by
  set k : ℕ := (v - u).toNat
  have hk1 : (v - u + 1).toNat = k + 1 := by omega
  rw [nestedBlockPoly_def]; simp only [huv, ↓reduceIte, hk1, List.range_succ_eq_map,
    List.map_cons, List.map_map, Nat.cast_zero, add_zero, Function.comp_def, List.foldr_cons]
  have hfn : (fun x : ℕ ↦ b (u + ((x + 1 : ℕ) : ℤ))) = fun t : ℕ ↦ b (u + 1 + (t : ℤ)) := by
    ext t; congr 1; push_cast; ring
  rw [hfn, nestedBlockPoly_def]
  split_ifs with huv1
  · rw [show (v - (u + 1) + 1).toNat = k by omega]
  · simp [show k = 0 by omega]

private lemma nestedBlockPoly_eq_sum_xiFactor (b : ℤ → ℝ) {u v : ℤ} (huv : u - 1 ≤ v) :
    nestedBlockPoly b u v = ∑ w ∈ Finset.Icc (u - 1) v, xiFactor b u w := by
  have hgen : ∀ n : ℕ, ∀ u v : ℤ, v - u + 1 = (n : ℤ) →
      nestedBlockPoly b u v = ∑ w ∈ Finset.Icc (u - 1) v, xiFactor b u w := by
    intro n; induction n with
    | zero =>
      intro u v hn; replace hn : v = u - 1 := by omega
      subst hn; rw [nestedBlockPoly_of_lt b (by omega), Finset.Icc_self, Finset.sum_singleton,
        xiFactor_pred]
    | succ m ih =>
      intro u v hn
      rw [nestedBlockPoly_cons b (by omega), ih (u + 1) v (by omega)]
      have hs : Finset.Icc (u - 1) v = insert (u - 1) (Finset.Icc u v) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show u + 1 - 1 = u by ring, hs,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), xiFactor_pred]
      have htail : (∑ w ∈ Finset.Icc u v, xiFactor b u w) =
          -b u * ∑ w ∈ Finset.Icc u v, xiFactor b (u + 1) w := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwu : 0 ≤ w - u := by have := (Finset.mem_Icc.mp hw).1; omega
        simpa [show u + (w - u) = w by ring] using xiFactor_factor_left b u hwu
      rw [htail]; ring
  exact hgen (v - u + 1).toNat u v (Int.toNat_of_nonneg (by omega)).symm

/-- Full nested Horner polynomial representation of the structure factor $Q$ (corresponding in
particular to the $\delta = 0$ concatenation):
$Q = \sum_{l=1}^h (1 - b_{2l})(1 - b_{2l+1}(1 - \cdots (1 - b_{2h+2l-1})\cdots))$. -/
theorem structureFactorQ_eq_nested {h : ℕ} (hh : 0 < h) (rRun sRun : Fin h → ℕ) (pA pB : ℝ) :
    structureFactorQ h rRun sRun pA pB =
      ∑ l ∈ Finset.Icc (1 : ℕ) h,
        (1 - blockTerm h rRun sRun pA pB (2 * (l : ℤ))) *
          nestedBlockPoly (blockTerm h rRun sRun pA pB)
            (2 * (l : ℤ) + 1) (2 * (h : ℤ) + 2 * (l : ℤ) - 1) := by
  let b := blockTerm h rRun sRun pA pB
  rw [structureFactorQ_eq_sum_even_xi hh rRun sRun pA pB]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
  rw [nestedBlockPoly_eq_sum_xiFactor b (by omega)]
  have himg : Finset.Icc (2 * (l : ℤ) + 1 - 1) (2 * (h : ℤ) + 2 * (l : ℤ) - 1) =
      (Finset.range (2 * h)).image (fun j : ℕ ↦ 2 * (l : ℤ) + (j : ℤ)) := by
    ext w; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hw ↦ ⟨(w - 2 * (l : ℤ)).toNat, by omega, by omega⟩,
      fun ⟨j, hj, heq⟩ ↦ by subst heq; exact ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]

/-- Two-segment nested Horner polynomial decomposition of $Q$ around an odd index
$m^* \in [1, 2h]$, splitting each window $[2l, 2h + 2l - 1]$ at the unique period-shifted
representative of $m^*$. -/
theorem structureFactorQ_eq_nested_of_negBlockCount_one_odd {h : ℕ} (hh : 0 < h)
    (rRun sRun : Fin h → ℕ) (pA pB : ℝ) {mStar : ℤ} (hm1 : 1 ≤ mStar)
    (hm2 : mStar ≤ 2 * (h : ℤ)) (hodd : Odd mStar) :
    structureFactorQ h rRun sRun pA pB =
      ∑ l ∈ Finset.Icc (1 : ℕ) h,
        let b := blockTerm h rRun sRun pA pB
        let mRep : ℤ := if 2 * (l : ℤ) + 1 ≤ mStar then mStar else mStar + 2 * (h : ℤ)
        (1 - b (2 * (l : ℤ))) *
          (nestedBlockPoly b (2 * (l : ℤ) + 1) (mRep - 1) +
            xiFactor b (2 * (l : ℤ) + 1) mRep *
              nestedBlockPoly b (mRep + 1) (2 * (h : ℤ) + 2 * (l : ℤ) - 1)) := by
  rw [structureFactorQ_eq_nested hh rRun sRun pA pB]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hlh⟩ := Finset.mem_Icc.mp hl
  obtain ⟨q, hq⟩ := hodd
  let b := blockTerm h rRun sRun pA pB
  let u : ℤ := 2 * (l : ℤ) + 1
  let v : ℤ := 2 * (h : ℤ) + 2 * (l : ℤ) - 1
  let mRep : ℤ := if u ≤ mStar then mStar else mStar + 2 * (h : ℤ)
  have hu_le : u ≤ mRep := by dsimp only [mRep, u]; split_ifs <;> omega
  have hm_le : mRep ≤ v := by dsimp only [mRep, u, v]; split_ifs <;> omega
  change (1 - b (2 * (l : ℤ))) * nestedBlockPoly b u v =
    (1 - b (2 * (l : ℤ))) * (nestedBlockPoly b u (mRep - 1) +
      xiFactor b u mRep * nestedBlockPoly b (mRep + 1) v)
  congr 1
  rw [nestedBlockPoly_eq_sum_xiFactor b (by omega), nestedBlockPoly_eq_sum_xiFactor b (by omega),
    nestedBlockPoly_eq_sum_xiFactor b (by omega)]
  have hs : Finset.Icc (u - 1) v = Finset.Icc (u - 1) (mRep - 1) ∪ Finset.Icc mRep v := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc (u - 1) (mRep - 1)) (Finset.Icc mRep v) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hs, Finset.sum_union hd, show mRep + 1 - 1 = mRep by ring, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun w hw ↦
    xiFactor_mul_split b (by omega) (Finset.mem_Icc.mp hw).1)

/-- When $\delta = \mathrm{negBlockCount}\ h\ b = 1$ with unique negative point $m^* \in [1, 2h]$
odd and $p_A, p_B < 1$, the factor $\xi(2l + 1, m_{\mathrm{rep}})$ in the $\delta = 1$ expansion is
strictly positive for every $l \in [1, h]$. -/
theorem xiFactor_mRep_pos_of_negBlockCount_one_odd {h : ℕ} (hh : 0 < h)
    (rRun sRun : Fin h → ℕ) {pA pB : ℝ} (hpA1 : pA < 1) (hpB1 : pB < 1) {mStar : ℤ}
    (hm1 : 1 ≤ mStar) (hm2 : mStar ≤ 2 * (h : ℤ)) (hodd : Odd mStar)
    (hδ1 : negBlockCount h (blockTerm h rRun sRun pA pB) = 1)
    (hmneg : blockTerm h rRun sRun pA pB mStar < 0) {l : ℕ} (hl : l ∈ Finset.Icc 1 h) :
    let b := blockTerm h rRun sRun pA pB
    let mRep : ℤ := if 2 * (l : ℤ) + 1 ≤ mStar then mStar else mStar + 2 * (h : ℤ)
    0 < xiFactor b (2 * (l : ℤ) + 1) mRep := by
  intro b mRep
  obtain ⟨hl1, hlh⟩ := Finset.mem_Icc.mp hl
  obtain ⟨q, hq⟩ := hodd
  have hper : ∀ i, b (i + 2 * (h : ℤ)) = b i := blockTerm_periodic h rRun sRun pA pB
  have hne : ∀ k, b k ≠ 0 := blockTerm_ne_zero hh rRun sRun (ne_of_lt hpA1) (ne_of_lt hpB1)
  have hu_le : 2 * (l : ℤ) + 1 ≤ mRep := by dsimp only [mRep]; split_ifs <;> omega
  have hm_lt : mRep < 2 * (l : ℤ) + 1 + 2 * (h : ℤ) := by dsimp only [mRep]; split_ifs <;> omega
  have hb_mRep : b mRep < 0 := by
    dsimp only [mRep]; split_ifs
    · exact hmneg
    · rw [hper]; exact hmneg
  have hL_len : (negBlockList h b).length = 1 := by simpa [negBlockCount_def, b] using hδ1
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hL_len
  have ha_eq : a = mStar := by
    have hm_in : mStar ∈ negBlockList h b := (mem_negBlockList_iff h b mStar).mpr ⟨hm1, hm2, hmneg⟩
    rw [ha, List.mem_singleton] at hm_in; exact hm_in.symm
  rw [xiFactor_eq_prod_neg b (by omega), prod_Icc_insert_right (fun k ↦ -b k) hu_le]
  have hrest_pos : ∀ k ∈ Finset.Icc (2 * (l : ℤ) + 1) (mRep - 1), 0 < b k := by
    intro k hk; obtain ⟨hkl, hkr⟩ := Finset.mem_Icc.mp hk
    by_contra hnot
    have hbk_neg : b k < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hne k)
    have h2h : (0 : ℤ) < 2 * (h : ℤ) := by omega
    set rem : ℤ := (k - 1) % (2 * (h : ℤ)) + 1
    set qk : ℤ := (k - 1) / (2 * (h : ℤ))
    have hk_eq : k = rem + qk * (2 * (h : ℤ)) := by
      have := int_eq_emod_add_ediv (k - 1) (2 * (h : ℤ)); dsimp only [rem, qk]; linarith
    have hb_rem : b rem < 0 := by
      have hpe := periodic_add_mul hper rem qk; rw [← hk_eq] at hpe; linarith
    have hrem_in : rem ∈ negBlockList h b := (mem_negBlockList_iff h b rem).mpr
      ⟨by have := Int.emod_nonneg (k - 1) (ne_of_gt h2h); omega,
       by have := Int.emod_lt_of_pos (k - 1) h2h; omega, hb_rem⟩
    rw [ha, ha_eq, List.mem_singleton] at hrem_in; subst hrem_in
    by_cases hq_neg : qk ≤ -1
    · have := mul_le_mul_of_nonneg_right hq_neg (le_of_lt h2h); linarith
    · dsimp only [mRep] at hkr; split_ifs at hkr with hcond
      · have hq_ge : 0 ≤ qk := by omega
        have hq0 : qk ≠ 0 := fun hz ↦ by rw [hz] at hk_eq; linarith
        have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ qk) (le_of_lt h2h); linarith
      · have hq0 : qk ≠ 0 := fun hz ↦ by rw [hz] at hk_eq; linarith
        have hq1 : qk ≠ 1 := fun h1 ↦ by rw [h1] at hk_eq; linarith
        have := mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ qk) (le_of_lt h2h); linarith
  have hprod_rest : 0 < ∏ k ∈ Finset.Icc (2 * (l : ℤ) + 1) (mRep - 1), (-b k) := by
    simp_rw [show ∀ k, -b k = (-1 : ℝ) * b k from fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hev : Even (Finset.Icc (2 * (l : ℤ) + 1) (mRep - 1)).card := by
      rw [Int.card_Icc, ← Int.even_natCast, Int.toNat_of_nonneg (by omega)]
      dsimp only [mRep]; split_ifs
      · exact ⟨q - l, by omega⟩
      · exact ⟨q + h - l, by omega⟩
    rw [hev.neg_one_pow, one_mul]; exact Finset.prod_pos hrest_pos
  exact mul_pos (by linarith) hprod_rest

/-- Exact $\delta = 1$ Horner polynomial expansion of $Q$ with absolute-value weight
$\lvert\xi(2l + 1, m_{\mathrm{rep}})\rvert$ when the unique negative block $m^* \in [1, 2h]$ is odd
and $p_A, p_B < 1$. -/
theorem structureFactorQ_eq_nested_abs_of_negBlockCount_one_odd {h : ℕ} (hh : 0 < h)
    (rRun sRun : Fin h → ℕ) {pA pB : ℝ} (hpA1 : pA < 1) (hpB1 : pB < 1) {mStar : ℤ}
    (hm1 : 1 ≤ mStar) (hm2 : mStar ≤ 2 * (h : ℤ)) (hodd : Odd mStar)
    (hδ1 : negBlockCount h (blockTerm h rRun sRun pA pB) = 1)
    (hmneg : blockTerm h rRun sRun pA pB mStar < 0) :
    structureFactorQ h rRun sRun pA pB =
      ∑ l ∈ Finset.Icc (1 : ℕ) h,
        let b := blockTerm h rRun sRun pA pB
        let mRep : ℤ := if 2 * (l : ℤ) + 1 ≤ mStar then mStar else mStar + 2 * (h : ℤ)
        (1 - b (2 * (l : ℤ))) *
          (nestedBlockPoly b (2 * (l : ℤ) + 1) (mRep - 1) +
            |xiFactor b (2 * (l : ℤ) + 1) mRep| *
              nestedBlockPoly b (mRep + 1) (2 * (h : ℤ) + 2 * (l : ℤ) - 1)) := by
  rw [structureFactorQ_eq_nested_of_negBlockCount_one_odd hh rRun sRun pA pB hm1 hm2 hodd]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hpos := xiFactor_mRep_pos_of_negBlockCount_one_odd hh rRun sRun hpA1 hpB1
    hm1 hm2 hodd hδ1 hmneg hl
  dsimp only; rw [abs_of_pos hpos]

private lemma blockTerm_abs_lt_one {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) (i : ℤ) :
    |blockTerm h rRun sRun pA pB i| < 1 := by
  rcases blockTerm_eq_odd_or_even hh rRun sRun pA pB i with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos (by linarith)]
    exact pow_lt_one₀ (by linarith) (by linarith) (ne_of_gt (hr j))
  · rw [hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos (by linarith)]
    exact pow_lt_one₀ (by linarith) (by linarith) (ne_of_gt (hs j))

/-- For every positive number of alternating block pairs $h > 0$, strictly positive run lengths
$r_k, s_k > 0$, and arm winning probabilities $p_A, p_B \in (0, 1)$, the strategy structure factor
$Q$ is strictly positive. -/
theorem structureFactorQ_pos {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 < structureFactorQ h rRun sRun pA pB := by
  let b := blockTerm h rRun sRun pA pB
  let P := ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), b i
  let Y := sumPeriodXi h b
  have hper := blockTerm_periodic h rRun sRun pA pB
  have habs_b : ∀ m : ℤ, |b m| < 1 := blockTerm_abs_lt_one hh hr hs hpA0 hpA1 hpB0 hpB1
  have hsq_b : ∀ m : ℤ, b m ^ 2 < 1 := fun m ↦ by
    obtain ⟨h1, h2⟩ := abs_lt.mp (habs_b m); nlinarith
  have habs_P : |P| < 1 := by
    have hprod_le : ∀ s : Finset ℤ, (∏ i ∈ s, |b i|) ≤ 1 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.prod_cons]
        have hnn : 0 ≤ ∏ i ∈ t, |b i| := Finset.prod_nonneg fun i _ ↦ abs_nonneg _
        nlinarith [habs_b a, abs_nonneg (b a)]
    have h1_mem : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)) :=
      Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hP_abs : |P| = |b 1| * ∏ i ∈ (Finset.Icc (1 : ℤ) (2 * (h : ℤ))).erase 1, |b i| := by
      dsimp only [P]; rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ h1_mem]
    have herase := hprod_le ((Finset.Icc (1 : ℤ) (2 * (h : ℤ))).erase 1)
    have herase_nn : 0 ≤ ∏ i ∈ (Finset.Icc (1 : ℤ) (2 * (h : ℤ))).erase 1, |b i| :=
      Finset.prod_nonneg fun i _ ↦ abs_nonneg _
    nlinarith [habs_b 1, abs_nonneg (b 1)]
  have h1P_pos : 0 < 1 - P := by linarith [le_abs_self P]
  have hY_rec : ∀ m : ℤ, Y m - (1 - P) = -b m * Y (m + 1) := fun m ↦ by
    have := sumPeriodXi_step hh hper m; dsimp only [Y, P] at this ⊢; linarith
  have hY_per : Y (1 + 2 * (h : ℤ)) = Y 1 := sumPeriodXi_periodic hper 1
  have hex_nz : ∃ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y (m + 1) ≠ 0 := by
    by_cases hY2 : Y 2 ≠ 0
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, hY2⟩
    · push Not at hY2
      have hY1 : Y 1 = 1 - P := by
        have h1 := hY_rec 1; rw [show (1 : ℤ) + 1 = 2 by ring, hY2] at h1; linarith
      refine ⟨2 * (h : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, ?_⟩
      rw [show 2 * (h : ℤ) + 1 = 1 + 2 * (h : ℤ) by ring, hY_per, hY1]
      exact ne_of_gt h1P_pos
  have hsq_lt : (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), (Y m - (1 - P)) ^ 2) <
      ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y (m + 1) ^ 2 := by
    apply Finset.sum_lt_sum
    · intro m _
      rw [show (Y m - (1 - P)) ^ 2 = b m ^ 2 * Y (m + 1) ^ 2 by rw [hY_rec m]; ring]
      nlinarith [hsq_b m, sq_nonneg (Y (m + 1))]
    · obtain ⟨m₀, hm₀, hnz⟩ := hex_nz
      refine ⟨m₀, hm₀, ?_⟩
      rw [show (Y m₀ - (1 - P)) ^ 2 = b m₀ ^ 2 * Y (m₀ + 1) ^ 2 by rw [hY_rec m₀]; ring]
      nlinarith [hsq_b m₀, sq_pos_of_ne_zero hnz]
  have hshift_sq : (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y (m + 1) ^ 2) =
      ∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y m ^ 2 := by
    have htel : ∀ n : ℕ, 0 < n →
        (∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y (m + 1) ^ 2) -
          (∑ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y m ^ 2) =
        Y (1 + (n : ℤ)) ^ 2 - Y 1 ^ 2 := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hs : Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) =
              insert ((k : ℤ) + 1) (Finset.Icc 1 (k : ℤ)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hm : (k : ℤ) + 1 ∉ Finset.Icc 1 (k : ℤ) := by simp only [Finset.mem_Icc]; omega
          rw [hs, Finset.sum_insert hm, Finset.sum_insert hm]
          have hprev := ih (Nat.pos_of_ne_zero hk0)
          push_cast at hprev ⊢
          rw [show (k : ℤ) + 1 + 1 = 1 + ((k : ℤ) + 1) by ring,
            show (k : ℤ) + 1 = 1 + (k : ℤ) by ring]
          linarith
    have h2h := htel (2 * h) (by omega)
    rw [show ((2 * h : ℕ) : ℤ) = 2 * (h : ℤ) by push_cast; ring, hY_per, sub_self] at h2h
    linarith
  have hexpand : (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), (Y m - (1 - P)) ^ 2) =
      (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y m ^ 2) -
        2 * (1 - P) * (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y m) +
        2 * (h : ℝ) * (1 - P) ^ 2 := by
    simp_rw [show ∀ m : ℤ, (Y m - (1 - P)) ^ 2 = Y m ^ 2 + (-(2 * (1 - P) * Y m) + (1 - P) ^ 2)
        from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const,
      Int.card_Icc, show 2 * (h : ℤ) + 1 - 1 = ((2 * h : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, nsmul_eq_mul]
    push_cast; ring
  have hQ_eq : structureFactorQ h rRun sRun pA pB =
      (∑ m ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ)), Y m) - (h : ℝ) * (1 - P) :=
    structureFactorQ_eq_sumPeriodXi hh rRun sRun pA pB
  rw [hshift_sq, hexpand] at hsq_lt
  have hmul_pos : 0 < 2 * (1 - P) * structureFactorQ h rRun sRun pA pB := by rw [hQ_eq]; nlinarith
  nlinarith

private lemma parameterFactorS_core_pos {r s : ℕ} (hrs : 0 < r + s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 < (1 + (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s) /
      (((r + s : ℕ) : ℝ) * (2 - pA) ^ 2 * (2 - pB) ^ 2 *
        (1 - (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s))) := by
  set x : ℝ := (1 - pA) ^ r * (1 - pB) ^ s
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lt : x < 1 := by
    dsimp only [x]
    by_cases hr0 : 0 < r
    · have h1 := pow_lt_one₀ (show 0 ≤ 1 - pA by linarith) (by linarith) (ne_of_gt hr0)
      have h2 := pow_le_one₀ (n := s) (show 0 ≤ 1 - pB by linarith) (by linarith)
      nlinarith [pow_pos (show 0 < 1 - pB by linarith) s]
    · have h1 := pow_le_one₀ (n := r) (show 0 ≤ 1 - pA by linarith) (by linarith)
      have h2 := pow_lt_one₀ (show 0 ≤ 1 - pB by linarith) (by linarith) (by omega : s ≠ 0)
      nlinarith [pow_pos (show 0 < 1 - pA by linarith) r]
  have hnum : 0 < 1 + (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s := by
    rw [show 1 + (-1 : ℝ) ^ (r + s) * (1 - pA) ^ r * (1 - pB) ^ s =
        1 + (-1 : ℝ) ^ (r + s) * x by dsimp only [x]; ring]
    rcases neg_one_pow_eq_or ℝ (r + s) with h1 | h2
    · rw [h1]; linarith
    · rw [h2]; linarith
  have hden1 : 0 < ((r + s : ℕ) : ℝ) := Nat.cast_pos.mpr hrs
  have hden2 : 0 < (2 - pA) ^ 2 := sq_pos_of_pos (by linarith)
  have hden3 : 0 < (2 - pB) ^ 2 := sq_pos_of_pos (by linarith)
  have hden4 : 0 < 1 - (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s) := by
    rw [show (1 - pA) ^ (2 * r) * (1 - pB) ^ (2 * s) = x ^ 2 by
      dsimp only [x]; rw [mul_comm 2 r, mul_comm 2 s, pow_mul, pow_mul]; ring]
    nlinarith
  positivity

/-- For $r + s > 0$ and $p_A, p_B \in (0, 1)$, the parameter factor $S(r, s, p_A, p_B)$ is
nonnegative. -/
theorem parameterFactorS_nonneg {r s : ℕ} (hrs : 0 < r + s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 ≤ parameterFactorS r s pA pB := by
  rw [parameterFactorS_def, mul_div_assoc]
  exact mul_nonneg (sq_nonneg _) (le_of_lt (parameterFactorS_core_pos hrs hpA0 hpA1 hpB0 hpB1))

/-- For $r + s > 0$ and $p_A, p_B \in (0, 1)$, the parameter factor $S(r, s, p_A, p_B)$ is strictly
positive if and only if $p_A \neq p_B$. -/
theorem parameterFactorS_pos_iff {r s : ℕ} (hrs : 0 < r + s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 < parameterFactorS r s pA pB ↔ pA ≠ pB := by
  have hcore := parameterFactorS_core_pos hrs hpA0 hpA1 hpB0 hpB1
  rw [parameterFactorS_def, mul_div_assoc, mul_pos_iff_of_pos_right hcore, sq_pos_iff, sub_ne_zero]

/-- For $r + s > 0$ and $p_A, p_B \in (0, 1)$, the parameter factor $S(r, s, p_A, p_B)$ vanishes
if and only if $p_A = p_B$. -/
theorem parameterFactorS_eq_zero_iff {r s : ℕ} (hrs : 0 < r + s) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    parameterFactorS r s pA pB = 0 ↔ pA = pB := by
  have hnn := parameterFactorS_nonneg hrs hpA0 hpA1 hpB0 hpB1
  have hpos := parameterFactorS_pos_iff hrs hpA0 hpA1 hpB0 hpB1
  exact ⟨fun hz ↦ by_contra fun hne ↦ by linarith [hpos.mpr hne],
    fun heq ↦ by_contra fun hnz ↦
      absurd (hpos.mp (lt_of_le_of_ne hnn (Ne.symm hnz))) (by simpa using heq)⟩

/-! ### Random strategy $C$: strict convexity and casino profit positivity -/

private lemma futurityConvexFun_comb_sub {x y a b : ℝ} (hx : -1 < x) (hy : -1 < y)
    (hcomb : -1 < a * x + b * y) (hab : a + b = 1) :
    a * futurityConvexFun x + b * futurityConvexFun y - futurityConvexFun (a * x + b * y) =
      2 * a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hy1 : 1 + y ≠ 0 := by linarith
  have hc1 : 1 + (a * x + b * y) ≠ 0 := by linarith
  have hb : b = 1 - a := by linarith
  subst hb; rw [futurityConvexFun_def, futurityConvexFun_def, futurityConvexFun_def]
  field_simp; ring

/-- The auxiliary function $f(z) = 2z^2/(1 + z)$ is strictly convex on $(0, 1)$. -/
theorem strictConvexOn_futurityConvexFun :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) futurityConvexFun := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioo] at hx hy; simp only [smul_eq_mul]
  have hcomb_pos : 0 < a * x + b * y := by nlinarith [hx.1, hy.1]
  have hsub : 0 < a * futurityConvexFun x + b * futurityConvexFun y -
      futurityConvexFun (a * x + b * y) := by
    rw [futurityConvexFun_comb_sub (by linarith [hx.1]) (by linarith [hy.1]) (by linarith) hab]
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hd1 : 0 < 1 + x := by linarith [hx.1]
    have hd2 : 0 < 1 + y := by linarith [hy.1]
    have hd3 : 0 < 1 + (a * x + b * y) := by linarith
    positivity
  linarith

/-- For any mixing probability $p_\gamma \in [0, 1]$ and arm winning probabilities
$p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation $R_C$ under random strategy $C$
is nonnegative. -/
theorem randomStrategyCasinoProfit_nonneg {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1)
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 ≤ randomStrategyCasinoProfit pGamma pA pB := by
  rw [randomStrategyCasinoProfit_def]
  have hconv := strictConvexOn_futurityConvexFun.convexOn.2
    (show 1 - pA ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show 1 - pB ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    hpG.1 (show 0 ≤ 1 - pGamma by linarith [hpG.2]) (by ring)
  simp only [smul_eq_mul] at hconv; linarith

/-- For any non-degenerate mixing probability $p_\gamma \in (0, 1)$ and arm winning probabilities
$p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation $R_C$ under random strategy $C$
is strictly positive if and only if $p_A \neq p_B$. -/
theorem randomStrategyCasinoProfit_pos_iff {pGamma pA pB : ℝ}
    (hpG0 : 0 < pGamma) (hpG1 : pGamma < 1)
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 < randomStrategyCasinoProfit pGamma pA pB ↔ pA ≠ pB := by
  constructor
  · intro hpos heq; subst heq
    rw [randomStrategyCasinoProfit_def,
      show pGamma * (1 - pA) + (1 - pGamma) * (1 - pA) = 1 - pA by ring] at hpos
    linarith
  · intro hne; rw [randomStrategyCasinoProfit_def]
    have hsc := strictConvexOn_futurityConvexFun.2
      (show 1 - pA ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show 1 - pB ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (fun h ↦ hne (by linarith)) hpG0 (show 0 < 1 - pGamma by linarith) (by ring)
    simp only [smul_eq_mul] at hsc; linarith

/-- For any non-degenerate mixing probability $p_\gamma \in (0, 1)$ and arm winning probabilities
$p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation $R_C$ under random strategy $C$
equals zero if and only if $p_A = p_B$. -/
theorem randomStrategyCasinoProfit_eq_zero_iff {pGamma pA pB : ℝ}
    (hpG0 : 0 < pGamma) (hpG1 : pGamma < 1)
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    randomStrategyCasinoProfit pGamma pA pB = 0 ↔ pA = pB := by
  have hnn := randomStrategyCasinoProfit_nonneg ⟨le_of_lt hpG0, le_of_lt hpG1⟩ hpA0 hpA1 hpB0 hpB1
  have hpos := randomStrategyCasinoProfit_pos_iff hpG0 hpG1 hpA0 hpA1 hpB0 hpB1
  refine ⟨fun hz ↦ by_contra fun hne ↦ by linarith [hpos.mpr hne], fun heq ↦ ?_⟩
  subst heq
  rw [randomStrategyCasinoProfit_def,
    show pGamma * (1 - pA) + (1 - pGamma) * (1 - pA) = 1 - pA by ring]
  ring

/-- The literal displayed difference for random strategy $C$ is the exact negation of the casino's
asymptotic profit expectation $R_C$. -/
theorem literalRandomStrategyFormula_eq_neg (pGamma pA pB : ℝ) :
    literalRandomStrategyFormula pGamma pA pB = -randomStrategyCasinoProfit pGamma pA pB := by
  rw [literalRandomStrategyFormula_def, randomStrategyCasinoProfit_def]; ring

/-- Concrete parameter check ($p_\gamma = 1/2$, $p_A = 4/5$, $p_B = 1/5$) showing that the true
casino profit expectation is $+1/18 > 0$, whereas the literal reversed difference equals
$-1/18 < 0$. -/
theorem literalRandomStrategyFormula_counterexample :
    randomStrategyCasinoProfit (1 / 2) (4 / 5) (1 / 5) = 1 / 18 ∧
      literalRandomStrategyFormula (1 / 2) (4 / 5) (1 / 5) = -(1 / 18) ∧
      literalRandomStrategyFormula (1 / 2) (4 / 5) (1 / 5) < 0 := by
  rw [randomStrategyCasinoProfit_def, literalRandomStrategyFormula_def, futurityConvexFun_def,
    futurityConvexFun_def, futurityConvexFun_def]
  norm_num

end Papers.arxiv_2212_11766
