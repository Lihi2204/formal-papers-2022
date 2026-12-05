module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.PeriodicPerformance
public import Papers.arxiv_2204_14123.ThresholdOptimality
import Mathlib.Tactic

/-!
# Linear Periodic Optimality, Naive Scaling, and Asymptotic Regimes

This module formalizes the linear-cost periodic-policy optimality characterization, the naive
policy threshold $\Delta^* = \lceil p \rceil$ and $\Theta(p)$ vs. $O(\sqrt{p})$ scaling, and the
$\lambda \to 0^+$ and $\lambda = 1$ boundary regimes from Section VII (`sec:simulation`,
`main.tex:926-957`) of `arXiv:2204.14123v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.periodicAvgCostFormula_linear`: closed-form average cost
  $(p + \lambda d (d - 1) / 2) / (\lambda d)$ for linear staleness cost $f(\Delta) = \Delta$.
* `Papers.arxiv_2204_14123.periodicAvgCostFormula_linear_opt_iff`: exact integer period
  optimality condition $d^* (d^* - 1) \le 2 p / \lambda \le d^* (d^* + 1)$.
* `Papers.arxiv_2204_14123.counterexample_ceil_sqrt_periodic_suboptimal` and
  `Papers.arxiv_2204_14123.counterexample_ceil_sqrt_periodic_suboptimal_at_one`: concrete
  counterexamples at $(p, \lambda) = (50, 1/2)$ and $(100, 1)$ showing that
  $\lceil \sqrt{2 p / \lambda} \rceil = 15$ can be strictly suboptimal compared to $d^* = 14$.
* `Papers.arxiv_2204_14123.deltaStar_linear_eq_ceil`: for linear staleness cost and $p \ge 0$,
  the naive capped-reactive threshold satisfies $\Delta^* = \lceil p \rceil$.
* `Papers.arxiv_2204_14123.naive_linear_cost_ge` and
  `Papers.arxiv_2204_14123.opt_linear_cost_le`: $\Omega(p)$ lower bound for the naive policy
  versus $O(\sqrt{p / \lambda})$ upper bound for threshold policies.
* `Papers.arxiv_2204_14123.tendsto_linearRealCost_lam_zero`,
  `Papers.arxiv_2204_14123.linear_eq_periodic_at_one`, and
  `Papers.arxiv_2204_14123.linearRealCost_at_one_opt`: $\lambda \to 0^+$ limit $p$,
  $\lambda = 1$ equality between threshold and periodic policies, and continuous minimum
  $\sqrt{2 p} - 1/2$.

## Source correspondence

* Section VII (`sec:simulation`, `main.tex:926-957`): `periodicAvgCostFormula_linear`,
  `periodicAvgCostFormula_linear_opt_iff`, `counterexample_ceil_sqrt_periodic_suboptimal`,
  `counterexample_ceil_sqrt_periodic_suboptimal_at_one`, `deltaStar_linear_eq_ceil`,
  `naive_linear_cost_ge`, `opt_linear_cost_le`, `tendsto_linearRealCost_lam_zero`,
  `linear_eq_periodic_at_one`, `linearRealCost_at_one_opt`.

## Formalization notes

* **Integer periodic threshold formula (`main.tex:931`, `main.tex:949`)**: The source writes
  $d^* = \lceil \sqrt{2 p / \lambda} \rceil$ (and $\tau^* = d^* = \lceil \sqrt{2 p} \rceil$ at
  $\lambda = 1$) for the optimal integer period under linear staleness cost. Whenever
  $k^2 < 2 p / \lambda < k (k + 1)$ for a positive integer $k$, $\lceil \sqrt{2 p / \lambda} \rceil
  = k + 1$ is strictly suboptimal compared to $d^* = k$; concrete counterexamples are proved at
  $(p, \lambda) = (50, 1/2)$ (`counterexample_ceil_sqrt_periodic_suboptimal`) and at
  $(p, \lambda) = (100, 1)$ (`counterexample_ceil_sqrt_periodic_suboptimal_at_one`). The exact
  integer optimality characterization $d^* (d^* - 1) \le 2 p / \lambda \le d^* (d^* + 1)$ for
  $p \ge 0$ is proved in `periodicAvgCostFormula_linear_opt_iff`.
-/

public section

namespace Papers.arxiv_2204_14123

open Filter
open scoped Topology BigOperators

/-- For linear staleness cost $f(\Delta) = \Delta$, the periodic average cost formula equals
`(p + lam * d * (d - 1) / 2) / (lam * d)` (`main.tex:930`). -/
theorem periodicAvgCostFormula_linear (p lam : ℝ) (d : ℕ) :
    periodicAvgCostFormula linearStalenessCost p lam d =
      (p + lam * (d : ℝ) * ((d : ℝ) - 1) / 2) / (lam * (d : ℝ)) := by
  rw [periodicAvgCostFormula_def]
  have hsum : 2 * ∑ t ∈ Finset.Icc 1 (d - 1), linearStalenessCost t =
      (d : ℝ) * ((d : ℝ) - 1) := by
    have h2 : 2 * ∑ t ∈ Finset.Icc 1 (d - 1), t = d * (d - 1) := by
      induction d with
      | zero => simp
      | succ d ih =>
        cases d with
        | zero => simp
        | succ m =>
          have hsum' :
              ∑ t ∈ Finset.Icc 1 ((m + 1 + 1) - 1), t =
                (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), t) + (m + 1) := by
            simpa [Nat.add_sub_cancel] using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) id
          rw [hsum', mul_add, ih]
          simp only [Nat.add_sub_cancel]
          ring
    have hnat : ((2 * ∑ t ∈ Finset.Icc 1 (d - 1), t : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast h2
    cases d with
    | zero => simp
    | succ m =>
      push_cast at hnat ⊢
      simpa [Nat.add_sub_cancel] using hnat
  have hsum' : ∑ t ∈ Finset.Icc 1 (d - 1), linearStalenessCost t =
      (d : ℝ) * ((d : ℝ) - 1) / 2 := by linarith
  rw [hsum']
  ring

private theorem periodicAvgCostFormula_linear_sub {p lam : ℝ} (h0 : 0 < lam)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    periodicAvgCostFormula linearStalenessCost p lam b -
      periodicAvgCostFormula linearStalenessCost p lam a =
      ((b : ℝ) - (a : ℝ)) * (lam * (a : ℝ) * (b : ℝ) - 2 * p) /
        (2 * lam * (a : ℝ) * (b : ℝ)) := by
  rw [periodicAvgCostFormula_linear, periodicAvgCostFormula_linear]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [h0.ne', ha0, hb0]
  ring

/-- Exact integer optimality characterization for the periodic policy under linear staleness cost
and `p ≥ 0`: a positive integer period `dStar ≥ 1` minimizes the linear periodic average cost if
and only if `dStar * (dStar - 1) ≤ 2 * p / lam ≤ dStar * (dStar + 1)`. -/
theorem periodicAvgCostFormula_linear_opt_iff {p lam : ℝ} (h0 : 0 < lam) (hp : 0 ≤ p)
    {dStar : ℕ} (hd : 1 ≤ dStar) :
    (∀ d ≥ 1,
      periodicAvgCostFormula linearStalenessCost p lam dStar ≤
        periodicAvgCostFormula linearStalenessCost p lam d) ↔
      (dStar : ℝ) * ((dStar : ℝ) - 1) ≤ 2 * p / lam ∧
        2 * p / lam ≤ (dStar : ℝ) * ((dStar : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < dStar := Nat.cast_pos.2 hd
  rw [le_div_iff₀ h0, div_le_iff₀ h0]
  constructor
  · intro hmin
    have hsucc : periodicAvgCostFormula linearStalenessCost p lam dStar ≤
        periodicAvgCostFormula linearStalenessCost p lam (dStar + 1) := hmin (dStar + 1) (by omega)
    rw [← sub_nonneg, periodicAvgCostFormula_linear_sub h0 hd (by omega)] at hsucc
    have hden_succ : 0 < 2 * lam * (dStar : ℝ) * ((dStar + 1 : ℕ) : ℝ) := by positivity
    have hnum_succ : 0 ≤ (((dStar + 1 : ℕ) : ℝ) - (dStar : ℝ)) *
        (lam * (dStar : ℝ) * ((dStar + 1 : ℕ) : ℝ) - 2 * p) :=
      (div_nonneg_iff.1 hsucc).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    push_cast at hnum_succ
    have hupper : 2 * p ≤ (dStar : ℝ) * ((dStar : ℝ) + 1) * lam := by linarith
    refine ⟨?_, hupper⟩
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simp only [Nat.cast_one, sub_self, mul_zero, zero_mul]
      linarith
    · have hprev : periodicAvgCostFormula linearStalenessCost p lam dStar ≤
          periodicAvgCostFormula linearStalenessCost p lam (dStar - 1) :=
        hmin (dStar - 1) (by omega)
      rw [← sub_nonneg, periodicAvgCostFormula_linear_sub h0 hd (by omega)] at hprev
      have hd1_pos : (0 : ℝ) < ((dStar - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hden_prev : 0 < 2 * lam * (dStar : ℝ) * ((dStar - 1 : ℕ) : ℝ) := by positivity
      have hnum_prev : 0 ≤ (((dStar - 1 : ℕ) : ℝ) - (dStar : ℝ)) *
          (lam * (dStar : ℝ) * ((dStar - 1 : ℕ) : ℝ) - 2 * p) :=
        (div_nonneg_iff.1 hprev).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      have hcast_prev : ((dStar - 1 : ℕ) : ℝ) = (dStar : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      rw [hcast_prev] at hnum_prev
      linarith
  · rintro ⟨hlo, hhi⟩ d hd1
    rw [← sub_nonneg, periodicAvgCostFormula_linear_sub h0 hd hd1]
    have hd1_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
    have hden : 0 < 2 * lam * (dStar : ℝ) * (d : ℝ) := by positivity
    rcases le_total d dStar with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have hle_prev : (d : ℝ) ≤ (dStar : ℝ) - 1 := by
          have : d ≤ dStar - 1 := by omega
          have h1' : (d : ℝ) ≤ ((dStar - 1 : ℕ) : ℝ) := Nat.cast_le.2 this
          rwa [Nat.cast_sub hd, Nat.cast_one] at h1'
        have hprod : lam * (dStar : ℝ) * (d : ℝ) ≤ 2 * p := by
          have : (dStar : ℝ) * (d : ℝ) ≤ (dStar : ℝ) * ((dStar : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hle_prev hd_pos.le
          nlinarith
        exact div_nonneg
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hlt.le))
            (sub_nonpos.2 hprod))
          hden.le
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp
      · have hge_succ : (dStar : ℝ) + 1 ≤ (d : ℝ) := by
          have : dStar + 1 ≤ d := by omega
          exact_mod_cast this
        have hprod : 2 * p ≤ lam * (dStar : ℝ) * (d : ℝ) := by
          have : (dStar : ℝ) * ((dStar : ℝ) + 1) ≤ (dStar : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hge_succ hd_pos.le
          nlinarith
        exact div_nonneg
          (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hgt.le)) (sub_nonneg.2 hprod))
          hden.le

/-- **Case-1 Counterexample (`main.tex:931`)**: at `p = 50`, `lam = 1 / 2`, we have
`⌈√(2p/λ)⌉ = ⌈√200⌉ = 15`, yet `d = 14` achieves strictly lower periodic average cost and is
globally optimal among all positive integer periods `d ≥ 1`. -/
theorem counterexample_ceil_sqrt_periodic_suboptimal :
    (14 : ℝ) < Real.sqrt (2 * 50 / (1 / 2)) ∧
      Real.sqrt (2 * 50 / (1 / 2)) < 15 ∧
      ⌈Real.sqrt (2 * 50 / (1 / 2))⌉₊ = 15 ∧
      periodicAvgCostFormula linearStalenessCost 50 (1 / 2) 14 <
        periodicAvgCostFormula linearStalenessCost 50 (1 / 2) 15 ∧
      ∀ d ≥ 1,
        periodicAvgCostFormula linearStalenessCost 50 (1 / 2) 14 ≤
          periodicAvgCostFormula linearStalenessCost 50 (1 / 2) d := by
  have hrad : (2 : ℝ) * 50 / (1 / 2) = 200 := by norm_num
  have h14 : (14 : ℝ) < Real.sqrt (2 * 50 / (1 / 2)) := by
    rw [hrad]
    calc (14 : ℝ) = Real.sqrt (14 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 200 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h15 : Real.sqrt (2 * 50 / (1 / 2)) < 15 := by
    rw [hrad]
    calc Real.sqrt 200 < Real.sqrt (15 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 15 := Real.sqrt_sq (by norm_num)
  have hceil : ⌈Real.sqrt (2 * 50 / (1 / 2))⌉₊ = 15 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using h14, by simpa using h15.le⟩
  have hlt : periodicAvgCostFormula linearStalenessCost 50 (1 / 2) 14 <
      periodicAvgCostFormula linearStalenessCost 50 (1 / 2) 15 := by
    rw [periodicAvgCostFormula_linear, periodicAvgCostFormula_linear]
    norm_num
  have hopt : ∀ d ≥ 1,
      periodicAvgCostFormula linearStalenessCost 50 (1 / 2) 14 ≤
        periodicAvgCostFormula linearStalenessCost 50 (1 / 2) d := by
    rw [periodicAvgCostFormula_linear_opt_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨h14, h15, hceil, hlt, hopt⟩

/-- **Case-1 Counterexample (`main.tex:949`)**: at `p = 100`, `lam = 1`, we have
`⌈√(2p)⌉ = ⌈√200⌉ = 15`, yet `d = 14` strictly beats `d = 15` and is globally optimal for both
periodic and threshold-based policies. -/
theorem counterexample_ceil_sqrt_periodic_suboptimal_at_one :
    ⌈Real.sqrt (2 * 100)⌉₊ = 15 ∧
      periodicAvgCostFormula linearStalenessCost 100 1 14 <
        periodicAvgCostFormula linearStalenessCost 100 1 15 ∧
      (∀ d ≥ 1,
        periodicAvgCostFormula linearStalenessCost 100 1 14 ≤
          periodicAvgCostFormula linearStalenessCost 100 1 d) ∧
      thresholdAvgCostFormula linearStalenessCost 100 1 14 <
        thresholdAvgCostFormula linearStalenessCost 100 1 15 := by
  have h14 : (14 : ℝ) < Real.sqrt (2 * 100) := by
    calc (14 : ℝ) = Real.sqrt (14 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (2 * 100) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h15 : Real.sqrt (2 * 100) < 15 := by
    calc Real.sqrt (2 * 100) < Real.sqrt (15 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 15 := Real.sqrt_sq (by norm_num)
  have hceil : ⌈Real.sqrt (2 * 100)⌉₊ = 15 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using h14, by simpa using h15.le⟩
  have hlt_per : periodicAvgCostFormula linearStalenessCost 100 1 14 <
      periodicAvgCostFormula linearStalenessCost 100 1 15 := by
    rw [periodicAvgCostFormula_linear, periodicAvgCostFormula_linear]
    norm_num
  have hopt : ∀ d ≥ 1,
      periodicAvgCostFormula linearStalenessCost 100 1 14 ≤
        periodicAvgCostFormula linearStalenessCost 100 1 d := by
    rw [periodicAvgCostFormula_linear_opt_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hlt_thr : thresholdAvgCostFormula linearStalenessCost 100 1 14 <
      thresholdAvgCostFormula linearStalenessCost 100 1 15 := by
    rw [thresholdAvgCostFormula_linear, thresholdAvgCostFormula_linear, linearRealCost_def,
      linearRealCost_def]
    norm_num
  exact ⟨hceil, hlt_per, hopt, hlt_thr⟩

/-- For linear staleness cost $f(\Delta) = \Delta$ and `p ≥ 0`, the naive capped-reactive
threshold $\Delta^*$ equals $\lceil p \rceil$ (`main.tex:927`). -/
theorem deltaStar_linear_eq_ceil {p : ℝ} (h : ∃ d : ℕ, p ≤ linearStalenessCost d) :
    deltaStar linearStalenessCost p h = ⌈p⌉₊ := by
  apply le_antisymm
  · exact deltaStar_le_of_p_le_f h (by simpa [linearStalenessCost_apply] using Nat.le_ceil p)
  · exact Nat.ceil_le.2 (by simpa [linearStalenessCost_apply] using p_le_f_deltaStar _ _ h)

/-- Lower bound $\Omega(p)$ for the naive threshold policy with $\tau = \lceil p \rceil$
(`main.tex:956`). -/
theorem naive_linear_cost_ge {p lam : ℝ} (h0 : 0 < lam) (hp : 1 ≤ p) :
    p / 2 ≤ thresholdAvgCostFormula linearStalenessCost p lam (Nat.ceil p) := by
  rw [thresholdAvgCostFormula_linear, linearRealCost_def]
  set k := Nat.ceil p
  have hk_ge : p ≤ (k : ℝ) := Nat.le_ceil p
  have hk_lt : (k : ℝ) < p + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hden_pos : 0 < 2 * (lam * ((k : ℝ) - 1) + 1) := by nlinarith
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  have h1' : p * (lam * ((k : ℝ) - 1) + 1) ≤ (k : ℝ) * (lam * ((k : ℝ) - 1) + 1) :=
    mul_le_mul_of_nonneg_right hk_ge (by nlinarith)
  have h2' : (k : ℝ) ≤ 2 * p := by linarith
  nlinarith

/-- Upper bound $O(\sqrt{p / \lambda})$ for threshold policies under linear staleness cost
(`main.tex:957`). -/
theorem opt_linear_cost_le {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 1 ≤ p) :
    thresholdAvgCostFormula linearStalenessCost p lam (Nat.ceil (Real.sqrt (2 * p / lam))) ≤
      3 * Real.sqrt (p / lam) := by
  rw [thresholdAvgCostFormula_linear, linearRealCost_def]
  set k := Nat.ceil (Real.sqrt (2 * p / lam))
  have hs_pos : 0 < Real.sqrt (2 * p / lam) := Real.sqrt_pos.2 (by positivity)
  have hk_ge : Real.sqrt (2 * p / lam) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < Real.sqrt (2 * p / lam) + 1 := Nat.ceil_lt_add_one hs_pos.le
  have hk1 : (1 : ℝ) ≤ k := by
    have h2 : 2 ≤ 2 * p / lam := (le_div_iff₀ h0).2 (by nlinarith)
    have hs1 : 1 ≤ Real.sqrt (2 * p / lam) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * p / lam) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hden_pos : 0 < 2 * (lam * ((k : ℝ) - 1) + 1) := by nlinarith
  have hden_ge : 2 * lam * Real.sqrt (2 * p / lam) ≤ 2 * (lam * ((k : ℝ) - 1) + 1) := by
    nlinarith
  have hk_sq : (k : ℝ) ^ 2 ≤ (Real.sqrt (2 * p / lam) + 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hk_lt.le 2
  have hsq_eq : Real.sqrt (2 * p / lam) ^ 2 = 2 * p / lam := Real.sq_sqrt (by positivity)
  have hnum_le : lam * (k : ℝ) * ((k : ℝ) - 1) + 2 * p ≤
      4 * p + 2 * lam * Real.sqrt (2 * p / lam) := by
    have hlamk : lam * (k : ℝ) * ((k : ℝ) - 1) ≤ lam * (k : ℝ) ^ 2 := by
      nlinarith
    have hlam_sq : lam * (k : ℝ) ^ 2 ≤ lam * (2 * p / lam + 2 * Real.sqrt (2 * p / lam) + 1) := by
      have : (Real.sqrt (2 * p / lam) + 1) ^ 2 = 2 * p / lam + 2 * Real.sqrt (2 * p / lam) + 1 := by
        nlinarith [hsq_eq]
      nlinarith
    have hlam_div : lam * (2 * p / lam) = 2 * p := by field_simp [h0.ne']
    have hsqrt2 : 2 * Real.sqrt (2 * p / lam) = 2 * Real.sqrt 2 * Real.sqrt (p / lam) := by
      rw [show 2 * p / lam = 2 * (p / lam) by ring, Real.sqrt_mul (by norm_num)]
      ring
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1_le_sqrt : 1 ≤ Real.sqrt (p / lam) := by
      have hp_lam : 1 ≤ p / lam := (one_le_div h0).2 (by linarith)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p / lam) := Real.sqrt_le_sqrt hp_lam
    nlinarith
  have hfrac1 : (lam * (k : ℝ) * ((k : ℝ) - 1) + 2 * p) / (2 * (lam * ((k : ℝ) - 1) + 1)) ≤
      (4 * p + 2 * lam * Real.sqrt (2 * p / lam)) / (2 * lam * Real.sqrt (2 * p / lam)) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have hfrac2 : (4 * p + 2 * lam * Real.sqrt (2 * p / lam)) / (2 * lam * Real.sqrt (2 * p / lam)) =
      Real.sqrt 2 * Real.sqrt (p / lam) + 1 := by
    have hsqrt2 : Real.sqrt (2 * p / lam) = Real.sqrt 2 * Real.sqrt (p / lam) := by
      rw [show 2 * p / lam = 2 * (p / lam) by ring, Real.sqrt_mul (by norm_num)]
    have hsp : 0 < Real.sqrt (p / lam) := Real.sqrt_pos.2 (by positivity)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hp_eq : p = lam * Real.sqrt (p / lam) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp [h0.ne']
    have h2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsqrt2, div_eq_iff (by positivity)]
    nlinarith [hp_eq, h2_eq]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_le_sqrt : 1 ≤ Real.sqrt (p / lam) := by
    have hp_lam : 1 ≤ p / lam := (one_le_div h0).2 (by linarith)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (p / lam) := Real.sqrt_le_sqrt hp_lam
  nlinarith [Real.sqrt_nonneg (p / lam)]

/-- As $\lambda \to 0^+$, the linear threshold average cost approaches $p$ (`main.tex:944`). -/
theorem tendsto_linearRealCost_lam_zero (p x : ℝ) :
    Tendsto (fun lam : ℝ ↦ linearRealCost p lam x) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have hfn : (fun lam : ℝ ↦ linearRealCost p lam x) =
      fun lam : ℝ ↦ (lam * x * (x - 1) + 2 * p) / (2 * (lam * (x - 1) + 1)) := by
    funext lam; exact linearRealCost_def p lam x
  rw [hfn]
  have hcont : ContinuousAt
      (fun lam : ℝ ↦ (lam * x * (x - 1) + 2 * p) / (2 * (lam * (x - 1) + 1))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h0 : ((0 : ℝ) * x * (x - 1) + 2 * p) / (2 * (0 * (x - 1) + 1)) = p := by ring
  simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- At $\lambda = 1$, threshold-based and periodic policies with parameter `d ≥ 1` have the exact
same linear average cost (`main.tex:949`). -/
theorem linear_eq_periodic_at_one (p : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    thresholdAvgCostFormula linearStalenessCost p 1 d =
      periodicAvgCostFormula linearStalenessCost p 1 d := by
  rw [thresholdAvgCostFormula_linear, linearRealCost_def, periodicAvgCostFormula_linear]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [hd0]
  ring

/-- At $\lambda = 1$, evaluating the continuous linear average cost at the real minimizer
`linearOptRealThreshold p 1 = √(2p)` yields `√(2p) - 1/2` (`main.tex:949`). -/
theorem linearRealCost_at_one_opt {p : ℝ} (hp : 0 < p) :
    linearRealCost p 1 (linearOptRealThreshold p 1) = Real.sqrt (2 * p) - 1 / 2 := by
  rw [linearOptRealThreshold_def, linearRealCost_def]
  have hrad : (2 : ℝ) * p * 1 - 1 + 1 = 2 * p := by ring
  rw [hrad]
  have hs : Real.sqrt (2 * p) ^ 2 = 2 * p := Real.sq_sqrt (by positivity)
  have hsp : Real.sqrt (2 * p) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hsp]
  nlinarith [hs]

end Papers.arxiv_2204_14123
