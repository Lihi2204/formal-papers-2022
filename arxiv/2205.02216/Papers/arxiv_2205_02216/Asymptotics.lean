module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua
   Geng, Syed A. Jafar, "The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$
   User Interference Networks Is $\Theta(\sqrt{K})$", arXiv:2205.02216 (v1),
   https://arxiv.org/abs/2205.02216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2205_02216.GdofBasic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2205_02216.HierarchicalNetwork
import Papers.arxiv_2205_02216.KeyLemmas
import Papers.arxiv_2205_02216.SmallNetworks
import Papers.arxiv_2205_02216.SquareUpperBound

/-!
# $\Theta(\sqrt{K})$ Scaling and Non-Asymptotic Bounds for Extremal GDoF Gain

This module establishes the non-asymptotic all-$K$ bounds, tightened perfect-square bounds, and
exact asymptotic $\Theta(\sqrt{K})$ order scaling of the extremal sum-GDoF gain $\mu_K$ of optimal
power control over binary power control in $K$-user Gaussian interference networks.

For $K \ge 4$, choosing the unique integer $m \ge 2$ with $m - 1 < \sqrt{K} \le m$ and combining
the recursive bound $\mu_K \le \max\{\mu_{K-1}, \mu_K^+\}$, monotonicity of $\mu_K^+$ from $K$ to
$m^2$, and the active perfect-square bound $\mu_{m^2}^+ \le \frac{3}{2} m - \frac{1}{2}$ yields the
inductive step $\mu_K / \sqrt{K} \le \max\{\mu_{K-1} / \sqrt{K-1}, 5 / 2\}$. Together with the
small-network values at $K \le 4$ and the hierarchical-network lower bound, this proves
$\lfloor\sqrt{K}\rfloor \le \mu_K \le \frac{5}{2}\sqrt{K}$ for every $K$, the sharpened interval
$m \le \mu_{m^2} \le \frac{3}{2} m - \frac{1}{2}$ at perfect squares $K = m^2$, and the asymptotic
scaling $1 \le \liminf_{K \to \infty} (\mu_K / \sqrt{K}) \le \limsup_{K \to \infty}
(\mu_K / \sqrt{K}) \le 5 / 2$ ($\mu_K = \Theta(\sqrt{K})$).

## Main declarations

* `Papers.arxiv_2205_02216.extremalGdofGain_div_sqrt_le_max_pred_active`,
  `Papers.arxiv_2205_02216.extremalGdofGain_div_sqrt_le_max_pred_sq`,
  `Papers.arxiv_2205_02216.extremalGdofGain_div_sqrt_le_max_pred_linear`,
  `Papers.arxiv_2205_02216.extremalGdofGain_div_sqrt_step`:
  step-by-step inductive upper bounds on $\mu_K / \sqrt{K}$ for $K \ge 4$.
* `Papers.arxiv_2205_02216.extremalGdofGain_div_sqrt_le`,
  `Papers.arxiv_2205_02216.extremalGdofGain_le_five_halves_mul_sqrt`,
  `Papers.arxiv_2205_02216.extremalGdofGain_sandwich`:
  non-asymptotic all-$K$ upper bound $\mu_K / \sqrt{K} \le 5 / 2$ and two-sided sandwich
  $\lfloor\sqrt{K}\rfloor \le \mu_K \le \frac{5}{2}\sqrt{K}$.
* `Papers.arxiv_2205_02216.extremalGdofGain_le_of_le_sq`,
  `Papers.arxiv_2205_02216.extremalGdofGain_sq_bounds`,
  `Papers.arxiv_2205_02216.extremalGdofGain_sq_factor_three_halves`:
  inductive upper bound $\mu_K \le \frac{3}{2} m - \frac{1}{2}$ for $1 \le K \le m^2$ and
  tightened factor-$1.5$ bounds at perfect squares $K = m^2$.
* `Papers.arxiv_2205_02216.div_le_extremalGdofGain_div_sqrt`:
  ceiling-root ratio lower bound $(m - 1) / m \le (m - 1) / \sqrt{K} \le \mu_K / \sqrt{K}$.
* `Papers.arxiv_2205_02216.isBoundedUnder_le_extremalGdofGain_div_sqrt`,
  `Papers.arxiv_2205_02216.isBoundedUnder_ge_extremalGdofGain_div_sqrt`,
  `Papers.arxiv_2205_02216.isCoboundedUnder_le_extremalGdofGain_div_sqrt`,
  `Papers.arxiv_2205_02216.isCoboundedUnder_ge_extremalGdofGain_div_sqrt`:
  explicit `atTop` boundedness and coboundedness witnesses for $\mu_K / \sqrt{K}$ in $\mathbb{R}$.
* `Papers.arxiv_2205_02216.one_le_liminf_extremalGdofGain_div_sqrt`,
  `Papers.arxiv_2205_02216.liminf_le_limsup_extremalGdofGain_div_sqrt`,
  `Papers.arxiv_2205_02216.limsup_extremalGdofGain_div_sqrt_le`,
  `Papers.arxiv_2205_02216.extremalGdofGain_liminf_limsup_bounds`,
  `Papers.arxiv_2205_02216.extremalGdofGain_abs_div_sqrt_liminf_limsup_bounds`,
  `Papers.arxiv_2205_02216.extremalGdofGain_isTheta_sqrt`:
  asymptotic `liminf`/`limsup` bounds and canonical $\mu_K = \Theta(\sqrt{K})$ scaling.

## Source correspondence

* `arXiv:2205.02216v1`, Section `Introduction`: asymptotic $\Theta$ convention via `liminf`/`limsup`
  of $|f(x) / g(x)|$.
* `arXiv:2205.02216v1`, Section `sec:results`: Theorem `thm:OsqrtK` and Observation 4.
* `arXiv:2205.02216v1`, Section `sec:proofSqrtK`: step inequalities `eq:muK-1`–`eq:muK-4`,
  inductive descent to $K = 4$, and lower-bound chain $(m - 1) / \sqrt{K} \ge (m - 1) / m$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02216

open Asymptotics Filter

/-! ### 1. Integer Root Helpers and Inductive Step Inequalities -/

private lemma natFloor_sqrt_eq_natSqrt (K : ℕ) : ⌊Real.sqrt K⌋₊ = Nat.sqrt K := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg K)]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt K))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' K)
  · have hlt : (K : ℝ) < ((Nat.sqrt K : ℝ) + 1) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' K
    calc
      Real.sqrt K < Real.sqrt (((Nat.sqrt K : ℝ) + 1) ^ 2) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg K) hlt
      _ = (Nat.sqrt K : ℝ) + 1 := Real.sqrt_sq (by positivity)

private def ceilSqrt (K : ℕ) : ℕ := Nat.sqrt (K - 1) + 1

private lemma ceilSqrt_pos (K : ℕ) : 0 < ceilSqrt K := Nat.succ_pos _

private lemma two_le_ceilSqrt_of_two_le {K : ℕ} (hK : 2 ≤ K) : 2 ≤ ceilSqrt K := by
  have h1 : 1 ≤ Nat.sqrt (K - 1) := Nat.le_sqrt.mpr (by omega)
  dsimp [ceilSqrt]
  omega

private lemma ceilSqrt_bounds {K : ℕ} (hK : 0 < K) :
    (ceilSqrt K : ℝ) - 1 < Real.sqrt K ∧ Real.sqrt K ≤ ceilSqrt K := by
  have hsub_eq : (ceilSqrt K : ℝ) - 1 = (Nat.sqrt (K - 1) : ℝ) := by
    dsimp [ceilSqrt]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hsub_eq, ← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt (K - 1)))]
    have hsq_lt : ((Nat.sqrt (K - 1) : ℝ)) ^ 2 < (K : ℝ) := by
      have hnat : Nat.sqrt (K - 1) ^ 2 ≤ K - 1 := Nat.sqrt_le' (K - 1)
      have hklt : K - 1 < K := by omega
      exact_mod_cast hnat.trans_lt hklt
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  · rw [← Real.sqrt_sq (Nat.cast_nonneg (ceilSqrt K))]
    have hsq_le : (K : ℝ) ≤ (ceilSqrt K : ℝ) ^ 2 := by
      have hnat : K - 1 < ceilSqrt K ^ 2 := Nat.lt_succ_sqrt' (K - 1)
      have hkle : K ≤ ceilSqrt K ^ 2 := by omega
      exact_mod_cast hkle
    exact Real.sqrt_le_sqrt hsq_le

private lemma le_mul_self_of_sqrt_le {K m : ℕ} (hle : Real.sqrt K ≤ m) : K ≤ m * m := by
  have hsq : (K : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg K) hle
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg K)] at hmul
  exact_mod_cast hsq

private lemma pred_mul_self_le_of_lt_sqrt {K m : ℕ} (hm : 1 ≤ m) (hlt : (m : ℝ) - 1 < Real.sqrt K) :
    (m - 1) * (m - 1) ≤ K := by
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hlt' : ((m - 1 : ℕ) : ℝ) < Real.sqrt K := hm_sub.trans_lt hlt
  have hsq : ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) < (K : ℝ) := by
    have hmul := mul_self_lt_mul_self (Nat.cast_nonneg (m - 1)) hlt'
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg K)] at hmul
  have hnat : (m - 1) * (m - 1) < K := by exact_mod_cast hsq
  exact hnat.le

/-- At $K = 0$ users, the extremal sum-GDoF gain equals `0`. -/
@[simp]
theorem extremalGdofGain_zero : extremalGdofGain 0 = 0 :=
  le_antisymm (by simpa using extremalGdofGain_le_natCast 0)
    (by simpa using natSqrt_le_extremalGdofGain 0)

/-- The extremal sum-GDoF gain $\mu_K$ is nonnegative for every `K : ℕ`. -/
theorem extremalGdofGain_nonneg (K : ℕ) : 0 ≤ extremalGdofGain K :=
  (Nat.cast_nonneg (Nat.sqrt K)).trans (natSqrt_le_extremalGdofGain K)

/-- For `2 ≤ K`, dividing the recursive bound on $\mu_K$ by $\sqrt{K}$ bounds $\mu_K / \sqrt{K}$ by
the maximum of $\mu_{K-1} / \sqrt{K}$ and $\mu_K^+ / \sqrt{K}$. -/
theorem extremalGdofGain_div_sqrt_le_max_pred_active {K : ℕ} (hK : 2 ≤ K) :
    extremalGdofGain K / Real.sqrt K ≤
      max (extremalGdofGain (K - 1) / Real.sqrt K)
        (extremalActiveGdofGain K / Real.sqrt K) := by
  have hrec := extremalGdofGain_le_max_pred hK
  have hs0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  rcases max_choice (extremalGdofGain (K - 1)) (extremalActiveGdofGain K) with hmax | hmax
  · rw [hmax] at hrec
    exact (div_le_div_of_nonneg_right hrec hs0).trans (le_max_left _ _)
  · rw [hmax] at hrec
    exact (div_le_div_of_nonneg_right hrec hs0).trans (le_max_right _ _)

/-- For `4 ≤ K` and an integer `2 ≤ m` satisfying `m - 1 < √K ≤ m`, monotonicity of
`extremalActiveGdofGain` from `K` to `m * m` and monotonicity of `Real.sqrt` yield
`μ_K / √K ≤ max (μ_{K-1} / √(K-1)) (μ_{m^2}^+ / (m - 1))`. -/
theorem extremalGdofGain_div_sqrt_le_max_pred_sq {K m : ℕ} (hK : 4 ≤ K) (hm : 2 ≤ m)
    (hlt : (m : ℝ) - 1 < Real.sqrt K) (hle : Real.sqrt K ≤ m) :
    extremalGdofGain K / Real.sqrt K ≤
      max (extremalGdofGain (K - 1) / Real.sqrt (K - 1 : ℕ))
        (extremalActiveGdofGain (m * m) / ((m : ℝ) - 1)) := by
  refine (extremalGdofGain_div_sqrt_le_max_pred_active (by omega)).trans (max_le_max ?_ ?_)
  · have hpred_pos : 0 < (K - 1 : ℕ) := by omega
    have hs_pos : 0 < Real.sqrt ((K - 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpred_pos)
    have hs_le : Real.sqrt ((K - 1 : ℕ) : ℝ) ≤ Real.sqrt (K : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le K 1)
    exact div_le_div_of_nonneg_left (extremalGdofGain_nonneg (K - 1)) hs_pos hs_le
  · have hKm : K ≤ m * m := le_mul_self_of_sqrt_le hle
    have hact_mono : extremalActiveGdofGain K ≤ extremalActiveGdofGain (m * m) :=
      extremalActiveGdofGain_mono (by omega) hKm
    have hm1_pos : 0 < (m : ℝ) - 1 := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hact_nonneg : 0 ≤ extremalActiveGdofGain (m * m) :=
      (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_extremalActiveGdofGain (by positivity))
    calc
      extremalActiveGdofGain K / Real.sqrt K ≤
          extremalActiveGdofGain (m * m) / Real.sqrt K :=
        div_le_div_of_nonneg_right hact_mono (Real.sqrt_nonneg K)
      _ ≤ extremalActiveGdofGain (m * m) / ((m : ℝ) - 1) :=
        div_le_div_of_nonneg_left hact_nonneg hm1_pos hlt.le

/-- Applying the perfect-square active upper bound $\mu_{m^2}^+ \le \frac{3}{2} m - \frac{1}{2}$ to
`extremalGdofGain_div_sqrt_le_max_pred_sq` yields
`μ_K / √K ≤ max (μ_{K-1} / √(K-1)) ((3 / 2 * m - 1 / 2) / (m - 1))`. -/
theorem extremalGdofGain_div_sqrt_le_max_pred_linear {K m : ℕ} (hK : 4 ≤ K) (hm : 2 ≤ m)
    (hlt : (m : ℝ) - 1 < Real.sqrt K) (hle : Real.sqrt K ≤ m) :
    extremalGdofGain K / Real.sqrt K ≤
      max (extremalGdofGain (K - 1) / Real.sqrt (K - 1 : ℕ))
        (((3 : ℝ) / 2 * m - 1 / 2) / ((m : ℝ) - 1)) := by
  refine (extremalGdofGain_div_sqrt_le_max_pred_sq hK hm hlt hle).trans (max_le_max le_rfl ?_)
  have hm_pos : 0 < m := by omega
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact div_le_div_of_nonneg_right (extremalActiveGdofGain_sq_le hm_pos) hm1_nonneg

/-- Inductive step inequality for `4 ≤ K`:
`extremalGdofGain K / Real.sqrt K ≤ max (extremalGdofGain (K - 1) / Real.sqrt (K - 1)) (5 / 2)`. -/
theorem extremalGdofGain_div_sqrt_step {K : ℕ} (hK : 4 ≤ K) :
    extremalGdofGain K / Real.sqrt K ≤
      max (extremalGdofGain (K - 1) / Real.sqrt (K - 1 : ℕ)) (5 / 2) := by
  let m := ceilSqrt K
  have hm : 2 ≤ m := two_le_ceilSqrt_of_two_le (by omega)
  obtain ⟨hlt, hle⟩ := ceilSqrt_bounds (by omega : 0 < K)
  refine (extremalGdofGain_div_sqrt_le_max_pred_linear hK hm hlt hle).trans
    (max_le_max le_rfl ?_)
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hm1_pos]
  linarith

/-! ### 2. Non-Asymptotic All-$K$ Bounds and Perfect-Square Tightening -/

/-- At $K = 4$ users, the normalized extremal sum-GDoF gain satisfies $\mu_4 / \sqrt{4} = 1$. -/
theorem extremalGdofGain_four_div_sqrt : extremalGdofGain 4 / Real.sqrt (4 : ℕ) = 1 := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [extremalGdofGain_four, hsqrt4]
  norm_num

private lemma one_le_sqrt_nat_of_pos {K : ℕ} (hK : 1 ≤ K) : (1 : ℝ) ≤ Real.sqrt K := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hK)

/-- Non-asymptotic normalized upper bound: for every positive integer `K`,
`extremalGdofGain K / Real.sqrt K ≤ 5 / 2`. -/
theorem extremalGdofGain_div_sqrt_le {K : ℕ} (hK : 0 < K) :
    extremalGdofGain K / Real.sqrt K ≤ 5 / 2 := by
  induction K with
  | zero => exact absurd hK (lt_irrefl 0)
  | succ n ih =>
    rcases n with _ | _ | _ | n
    · rw [Nat.zero_add, extremalGdofGain_one]
      norm_num
    · have hs : (1 : ℝ) ≤ Real.sqrt (2 : ℕ) := one_le_sqrt_nat_of_pos (by omega)
      have hle1 : (1 : ℝ) / Real.sqrt (2 : ℕ) ≤ 1 := (div_le_one (by positivity)).mpr hs
      rw [show 1 + 1 = 2 from rfl, extremalGdofGain_two]
      linarith
    · have hs : (1 : ℝ) ≤ Real.sqrt (3 : ℕ) := one_le_sqrt_nat_of_pos (by omega)
      have hle32 : (3 / 2 : ℝ) / Real.sqrt (3 : ℕ) ≤ (3 / 2 : ℝ) / 1 :=
        div_le_div_of_nonneg_left (by norm_num) zero_lt_one hs
      rw [show 2 + 1 = 3 from rfl, extremalGdofGain_three]
      linarith
    · have hstep := extremalGdofGain_div_sqrt_step (K := n + 3 + 1) (by omega)
      rw [Nat.add_sub_cancel] at hstep
      exact hstep.trans (max_le (ih (by omega)) le_rfl)

/-- Non-asymptotic upper bound valid for every `K : ℕ`:
`extremalGdofGain K ≤ (5 / 2) * Real.sqrt K`. -/
theorem extremalGdofGain_le_five_halves_mul_sqrt (K : ℕ) :
    extremalGdofGain K ≤ (5 / 2 : ℝ) * Real.sqrt K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hs_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    exact (div_le_iff₀ hs_pos).mp (extremalGdofGain_div_sqrt_le hK)

/-- Two-sided non-asymptotic bounds valid for every `K : ℕ`:
`⌊√K⌋₊ ≤ extremalGdofGain K ≤ (5 / 2) * √K`. -/
theorem extremalGdofGain_sandwich (K : ℕ) :
    (Nat.floor (Real.sqrt K) : ℝ) ≤ extremalGdofGain K ∧
      extremalGdofGain K ≤ (5 / 2 : ℝ) * Real.sqrt K := by
  rw [natFloor_sqrt_eq_natSqrt]
  exact ⟨natSqrt_le_extremalGdofGain K, extremalGdofGain_le_five_halves_mul_sqrt K⟩

/-- For any positive integers `K` and `m` with `K ≤ m * m`, combining the recursive bound on
`extremalGdofGain`, monotonicity of `extremalActiveGdofGain`, and the active square upper bound
gives `extremalGdofGain K ≤ 3 / 2 * m - 1 / 2`. -/
theorem extremalGdofGain_le_of_le_sq {K m : ℕ} (hK : 0 < K) (hm : 0 < m) (hKm : K ≤ m * m) :
    extremalGdofGain K ≤ (3 : ℝ) / 2 * m - 1 / 2 := by
  induction K with
  | zero => exact absurd hK (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Nat.zero_add, extremalGdofGain_one]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    · have hrec := extremalGdofGain_le_max_pred (K := n + 1) (by omega)
      rw [Nat.add_sub_cancel] at hrec
      have hact : extremalActiveGdofGain (n + 1) ≤ (3 : ℝ) / 2 * m - 1 / 2 :=
        (extremalActiveGdofGain_mono (Nat.succ_pos n) hKm).trans (extremalActiveGdofGain_sq_le hm)
      exact hrec.trans (max_le (ih hn_pos (Nat.le_of_succ_le hKm)) hact)

/-- Tightened two-sided bounds on the extremal sum-GDoF gain at any nonzero perfect square
`K = m * m`: `m ≤ extremalGdofGain (m * m) ≤ 3 / 2 * m - 1 / 2`. -/
theorem extremalGdofGain_sq_bounds {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ≤ extremalGdofGain (m * m) ∧
      extremalGdofGain (m * m) ≤ (3 : ℝ) / 2 * m - 1 / 2 :=
  ⟨natCast_le_extremalGdofGain_sq hm,
    extremalGdofGain_le_of_le_sq (Nat.mul_pos hm hm) hm le_rfl⟩

/-- At every perfect square `K = m * m`, the floor-root lower bound and the tightened upper bound
are within a multiplicative factor of `3 / 2` ($1.5$) of each other:
`⌊√(m * m)⌋₊ ≤ extremalGdofGain (m * m) ≤ (3 / 2) * ⌊√(m * m)⌋₊`. -/
theorem extremalGdofGain_sq_factor_three_halves (m : ℕ) :
    (Nat.floor (Real.sqrt (m * m : ℕ)) : ℝ) ≤ extremalGdofGain (m * m) ∧
      extremalGdofGain (m * m) ≤ (3 / 2 : ℝ) * (Nat.floor (Real.sqrt (m * m : ℕ)) : ℝ) := by
  rw [natFloor_sqrt_eq_natSqrt, Nat.sqrt_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨hlb, hub⟩ := extremalGdofGain_sq_bounds hm
    exact ⟨hlb, by linarith⟩

/-! ### 3. Ceiling-Root Lower Bound, Filter Boundedness Guards, and $\Theta(\sqrt{K})$ Scaling -/

/-- For `0 < K` and an integer `m` with `m - 1 < √K ≤ m`, the hierarchical-network lower bound
implies `(m - 1) / m ≤ (m - 1) / √K ≤ extremalGdofGain K / √K`. -/
theorem div_le_extremalGdofGain_div_sqrt {K m : ℕ} (hK : 0 < K)
    (hlt : (m : ℝ) - 1 < Real.sqrt K) (hle : Real.sqrt K ≤ m) :
    ((m : ℝ) - 1) / (m : ℝ) ≤ ((m : ℝ) - 1) / Real.sqrt K ∧
      ((m : ℝ) - 1) / Real.sqrt K ≤ extremalGdofGain K / Real.sqrt K := by
  have hs_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hm_pos_real : (0 : ℝ) < m := hs_pos.trans_le hle
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  refine ⟨div_le_div_of_nonneg_left hm1_nonneg hs_pos hle, ?_⟩
  have hm1_le_mu : (m : ℝ) - 1 ≤ extremalGdofGain K := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm_eq1 | hm2
    · have hm1_zero : (m : ℝ) - 1 = 0 := by
        rw [← hm_eq1]
        norm_num
      rw [hm1_zero]
      exact extremalGdofGain_nonneg K
    · have hm_sub_pos : 0 < m - 1 := by omega
      have hm_le : 1 ≤ m := hm_pos
      have hsq_le : (m - 1) * (m - 1) ≤ K := pred_mul_self_le_of_lt_sqrt hm_le hlt
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_le, Nat.cast_one]
      rw [← hcast]
      exact natCast_le_extremalGdofGain_of_sq_le hm_sub_pos hsq_le
  exact div_le_div_of_nonneg_right hm1_le_mu hs_pos.le

/-- The normalized sequence `K ↦ extremalGdofGain K / Real.sqrt K` is bounded above along
`Filter.atTop` (with upper bound `5 / 2`). -/
theorem isBoundedUnder_le_extremalGdofGain_div_sqrt :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) :=
  Filter.isBoundedUnder_of_eventually_le (a := (5 / 2 : ℝ))
    (Filter.eventually_atTop.mpr ⟨1, fun _ hK ↦ extremalGdofGain_div_sqrt_le hK⟩)

/-- The normalized sequence `K ↦ extremalGdofGain K / Real.sqrt K` is bounded below along
`Filter.atTop` (with lower bound `0`). -/
theorem isBoundedUnder_ge_extremalGdofGain_div_sqrt :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) :=
  Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    (Filter.eventually_atTop.mpr ⟨1, fun K _ ↦
      div_nonneg (extremalGdofGain_nonneg K) (Real.sqrt_nonneg K)⟩)

/-- The normalized sequence `K ↦ extremalGdofGain K / Real.sqrt K` is cobounded above along
`Filter.atTop`. -/
theorem isCoboundedUnder_le_extremalGdofGain_div_sqrt :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) :=
  isBoundedUnder_ge_extremalGdofGain_div_sqrt.isCoboundedUnder_le

/-- The normalized sequence `K ↦ extremalGdofGain K / Real.sqrt K` is cobounded below along
`Filter.atTop`. -/
theorem isCoboundedUnder_ge_extremalGdofGain_div_sqrt :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) :=
  isBoundedUnder_le_extremalGdofGain_div_sqrt.isCoboundedUnder_ge

private lemma tendsto_ceilSqrt_ratio_atTop :
    Filter.Tendsto (fun K : ℕ ↦ ((ceilSqrt K : ℝ) - 1) / (ceilSqrt K : ℝ))
      Filter.atTop (nhds 1) := by
  have hm_atTop : Filter.Tendsto ceilSqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b + 1, fun K hK ↦ by
      have hb : b ≤ Nat.sqrt (K - 1) := Nat.le_sqrt.mpr (by omega)
      dsimp [ceilSqrt]
      omega⟩
  have hmR_atTop : Filter.Tendsto (fun K : ℕ ↦ (ceilSqrt K : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hm_atTop
  have hinv : Filter.Tendsto (fun K : ℕ ↦ (ceilSqrt K : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hmR_atTop
  have hsub : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) - (ceilSqrt K : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have heq : (fun K : ℕ ↦ ((ceilSqrt K : ℝ) - 1) / (ceilSqrt K : ℝ)) =
      fun K : ℕ ↦ (1 : ℝ) - (ceilSqrt K : ℝ)⁻¹ := by
    ext K
    have hm0 : (ceilSqrt K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ceilSqrt_pos K).ne'
    rw [sub_div, div_self hm0, one_div]
  rwa [heq]

/-- Asymptotic lower bound on the normalized extremal sum-GDoF gain:
`1 ≤ liminf_{K → ∞} (extremalGdofGain K / Real.sqrt K)`. -/
theorem one_le_liminf_extremalGdofGain_div_sqrt :
    (1 : ℝ) ≤ Filter.liminf (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop := by
  let lbd : ℕ → ℝ := fun K ↦ ((ceilSqrt K : ℝ) - 1) / (ceilSqrt K : ℝ)
  have hlbd_liminf : Filter.liminf lbd Filter.atTop = 1 :=
    tendsto_ceilSqrt_ratio_atTop.liminf_eq
  have hlbd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop lbd :=
    Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Filter.Eventually.of_forall fun K ↦ by
        have hm1 : (1 : ℝ) ≤ (ceilSqrt K : ℝ) := by exact_mod_cast ceilSqrt_pos K
        exact div_nonneg (by linarith) (by positivity))
  have hev : lbd ≤ᶠ[Filter.atTop] fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K :=
    Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ by
      obtain ⟨hlt, hle⟩ := ceilSqrt_bounds hK
      have hchain := div_le_extremalGdofGain_div_sqrt hK hlt hle
      exact hchain.1.trans hchain.2⟩
  rw [← hlbd_liminf]
  exact Filter.liminf_le_liminf hev hlbd_ge isCoboundedUnder_ge_extremalGdofGain_div_sqrt

/-- The limit inferior of `extremalGdofGain K / Real.sqrt K` along `Filter.atTop` does not exceed
its limit superior. -/
theorem liminf_le_limsup_extremalGdofGain_div_sqrt :
    Filter.liminf (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop ≤
      Filter.limsup (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop :=
  Filter.liminf_le_limsup isBoundedUnder_le_extremalGdofGain_div_sqrt
    isBoundedUnder_ge_extremalGdofGain_div_sqrt

/-- Asymptotic upper bound on the normalized extremal sum-GDoF gain:
`limsup_{K → ∞} (extremalGdofGain K / Real.sqrt K) ≤ 5 / 2`. -/
theorem limsup_extremalGdofGain_div_sqrt_le :
    Filter.limsup (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop ≤ 5 / 2 :=
  Filter.limsup_le_of_le isCoboundedUnder_le_extremalGdofGain_div_sqrt
    (Filter.eventually_atTop.mpr ⟨1, fun _ hK ↦ extremalGdofGain_div_sqrt_le hK⟩)

/-- Complete asymptotic `liminf`/`limsup` sandwich for the normalized extremal sum-GDoF gain:
`1 ≤ liminf_{K → ∞} (μ_K / √K) ≤ limsup_{K → ∞} (μ_K / √K) ≤ 5 / 2`. -/
theorem extremalGdofGain_liminf_limsup_bounds :
    (1 : ℝ) ≤ Filter.liminf (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop ∧
      Filter.liminf (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop ≤
        Filter.limsup (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop ∧
      Filter.limsup (fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K) Filter.atTop ≤ 5 / 2 :=
  ⟨one_le_liminf_extremalGdofGain_div_sqrt,
    liminf_le_limsup_extremalGdofGain_div_sqrt,
    limsup_extremalGdofGain_div_sqrt_le⟩

/-- Absolute-value ratio formulation of the asymptotic `liminf`/`limsup` bounds:
`1 ≤ liminf_{K → ∞} |μ_K / √K| ≤ limsup_{K → ∞} |μ_K / √K| ≤ 5 / 2`. -/
theorem extremalGdofGain_abs_div_sqrt_liminf_limsup_bounds :
    (1 : ℝ) ≤ Filter.liminf (fun K : ℕ ↦ |extremalGdofGain K / Real.sqrt K|) Filter.atTop ∧
      Filter.liminf (fun K : ℕ ↦ |extremalGdofGain K / Real.sqrt K|) Filter.atTop ≤
        Filter.limsup (fun K : ℕ ↦ |extremalGdofGain K / Real.sqrt K|) Filter.atTop ∧
      Filter.limsup (fun K : ℕ ↦ |extremalGdofGain K / Real.sqrt K|) Filter.atTop ≤ 5 / 2 := by
  have habs : (fun K : ℕ ↦ |extremalGdofGain K / Real.sqrt K|) =
      fun K : ℕ ↦ extremalGdofGain K / Real.sqrt K := by
    ext K
    exact abs_of_nonneg (div_nonneg (extremalGdofGain_nonneg K) (Real.sqrt_nonneg K))
  rw [habs]
  exact extremalGdofGain_liminf_limsup_bounds

/-- Exact asymptotic order scaling of the extremal sum-GDoF gain:
`(fun K : ℕ ↦ extremalGdofGain K) =Θ[Filter.atTop] (fun K : ℕ ↦ Real.sqrt K)`. -/
theorem extremalGdofGain_isTheta_sqrt :
    (fun K : ℕ ↦ extremalGdofGain K) =Θ[Filter.atTop] (fun K : ℕ ↦ Real.sqrt K) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigOWith.isBigO (c := (5 / 2 : ℝ))
      (Asymptotics.IsBigOWith.of_bound (Filter.Eventually.of_forall fun K ↦ ?_))
    rw [Real.norm_of_nonneg (extremalGdofGain_nonneg K),
      Real.norm_of_nonneg (Real.sqrt_nonneg K)]
    exact extremalGdofGain_le_five_halves_mul_sqrt K
  · refine Asymptotics.IsBigOWith.isBigO (c := (2 : ℝ))
      (Asymptotics.IsBigOWith.of_bound (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg K),
      Real.norm_of_nonneg (extremalGdofGain_nonneg K)]
    have hns_pos : 1 ≤ Nat.sqrt K := Nat.sqrt_pos.mpr hK
    have hns_real : (1 : ℝ) ≤ (Nat.sqrt K : ℝ) := by exact_mod_cast hns_pos
    have hlt_succ : Real.sqrt K < (Nat.sqrt K : ℝ) + 1 := by
      have hsq : (K : ℝ) < ((Nat.sqrt K : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' K
      calc
        Real.sqrt K < Real.sqrt (((Nat.sqrt K : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt (Nat.cast_nonneg K) hsq
        _ = (Nat.sqrt K : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hlb := natSqrt_le_extremalGdofGain K
    linarith

end Papers.arxiv_2205_02216

end
