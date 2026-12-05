module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer,
   "Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO
   Systems", arXiv:2211.09395 (v1), https://arxiv.org/abs/2211.09395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09395.Optimization
public import Papers.arxiv_2211_09395.ChannelDivergence
public import PaperLib.NumericalAnalysis.SemiLagrangian.Displacement

/-!
# Bisection Algorithm for Optimal Multi-Level Energy Ratio and Domain Instantiation

Formalizes Algorithm 1 (`alg.1`, lines 266–286) of Son T. Duong, Ha H. Nguyen, and Ebrahim
Bedeer, *Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive
SIMO Systems* (`arXiv:2211.09395v1`), together with a concrete non-degenerate domain instantiation
at `K = 2, M = 4, l_α = 1, l_v = 2`.

## Main declarations

- `Papers.arxiv_2211_09395.alg1AlphaZeroSq`, `Papers.arxiv_2211_09395.alg1Objective`,
  `Papers.arxiv_2211_09395.alg1Interval`, and `Papers.arxiv_2211_09395.alg1Midpoint`:
  Closed-form Algorithm 1 updates, branch residual, recursive bisection brackets, and midpoints.
- `Papers.arxiv_2211_09395.alg1AlphaZeroSq_eq_alphaZeroSq`,
  `Papers.arxiv_2211_09395.alg1Objective_eq_optimalRatioFun`,
  `Papers.arxiv_2211_09395.alg1Interval_eq_bisectionInterval`, and
  `Papers.arxiv_2211_09395.alg1Interval_length`: Algebraic equivalence with `alphaZeroSq` and
  `optimalRatioFun` and structural bridge to `NumericalAnalysis.bisectionInterval`.
- `Papers.arxiv_2211_09395.rMaxRatio_satisfies_paper_param_eq`,
  `Papers.arxiv_2211_09395.alg1Interval_invariants`,
  `Papers.arxiv_2211_09395.alg1_terminates`, `Papers.arxiv_2211_09395.tendsto_alg1Midpoint`,
  and `Papers.arxiv_2211_09395.tendsto_alg1AlphaZero`: Upper bracket validity at `r_max`,
  inductive bracket and error invariants, finite termination for any `ε > 0`, and convergence of
  iterates `(r^{(k)}, α_0^{(k)})` to `(r_star, α_star 0)`.
- `Papers.arxiv_2211_09395.witnessUnitary2x4`, `Papers.arxiv_2211_09395.unitaryMinDist_witness`,
  and `Papers.arxiv_2211_09395.domain_witness_end_to_end`: Concrete 4-point unitary
  constellation in `ℂ²` with `T_v = 1 / 2` and simultaneous instantiation of all main theorems.

## Source correspondence

- `main-Final.tex` (`section:optimization`, Algorithm 1, lines
  266–286):
  - `alg1AlphaZeroSq`: line 275
    (`\alpha_0^2 = 2^{l_\alpha}\frac{(1+\sigma^2)(1-r)}{1-r^{2^{l_\alpha}}} - \sigma^2`).
  - `alg1Objective`: line 276
    (`\frac{\alpha_0^4}{(\alpha_0^2+\sigma^2)\sigma^2} T_v - (\frac{1}{r}-\ln(\frac{1}{r})-1)`).
  - `alg1Interval`, `alg1Midpoint`: lines 274–282 (`while r_u - r_l \ge \epsilon` loop).
  - `rMaxRatio_satisfies_paper_param_eq`: line 273
    (`\frac{1-r_u^{2^{l_\alpha}}}{1-r_u} \le 2^{l_\alpha}\frac{1+\sigma^2}{\sigma^2}`).
  - `alg1Interval_invariants`, `alg1_terminates`, `tendsto_alg1Midpoint`,
    `tendsto_alg1AlphaZero`: convergence of Algorithm 1 to `(r_star, \alpha_star 0)`.
-/

namespace Papers.arxiv_2211_09395

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Algorithm 1 Iteration & Bridge to `NumericalAnalysis.bisectionInterval` -/

/-- Closed-form update for `α_0²` in Algorithm 1 (`alg.1`, line 275) with `N = 2^{l_α}` levels:
`N (1 + σ²) (1 - r) / (1 - r^N) - σ²`. -/
noncomputable def alg1AlphaZeroSq (N : ℕ) (σSq r : ℝ) : ℝ :=
  (N : ℝ) * (1 + σSq) * (1 - r) / (1 - r ^ N) - σSq

theorem alg1AlphaZeroSq_def (N : ℕ) (σSq r : ℝ) :
    alg1AlphaZeroSq N σSq r = (N : ℝ) * (1 + σSq) * (1 - r) / (1 - r ^ N) - σSq := by
  simp only [alg1AlphaZeroSq]

/-- Agreement of the closed-form quotient `alg1AlphaZeroSq` with the geometric-sum formula
`alphaZeroSq` away from `r = 1`. -/
theorem alg1AlphaZeroSq_eq_alphaZeroSq {N : ℕ} (hN : 1 ≤ N) {σSq r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) :
    alg1AlphaZeroSq N σSq r = alphaZeroSq N σSq r := by
  have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  have hg_pos : 0 < geomSum N r := geomSum_pos hN hr_pos.le
  have hg_eq : geomSum N r = (r ^ N - 1) / (r - 1) := geomSum_eq_div hr_ne
  have hrN_sub : r ^ N - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hg_eq
    linarith
  have h1rN : 1 - r ^ N ≠ 0 := by
    intro h0
    apply hrN_sub
    linarith
  rw [alg1AlphaZeroSq_def, alphaZeroSq_def, hg_eq]
  field_simp [hr_sub, hrN_sub, h1rN]
  ring

/-- Algorithm 1 branch residual (`alg.1`, line 276):
`(α_0²(r))² T_v / ((α_0²(r) + σ²) σ²) - (r⁻¹ - ln(r⁻¹) - 1)`. -/
noncomputable def alg1Objective (N : ℕ) (σSq T_v r : ℝ) : ℝ :=
  (alg1AlphaZeroSq N σSq r) ^ 2 * T_v / ((alg1AlphaZeroSq N σSq r + σSq) * σSq) -
    dInterOfRatio r

theorem alg1Objective_def (N : ℕ) (σSq T_v r : ℝ) :
    alg1Objective N σSq T_v r =
      (alg1AlphaZeroSq N σSq r) ^ 2 * T_v / ((alg1AlphaZeroSq N σSq r + σSq) * σSq) -
        dInterOfRatio r := by
  simp only [alg1Objective]

/-- On `(1, ∞)`, `alg1Objective` coincides identically with `optimalRatioFun`. -/
theorem alg1Objective_eq_optimalRatioFun {N : ℕ} (hN : 1 ≤ N) (σSq T_v : ℝ)
    {r : ℝ} (hr : 1 < r) :
    alg1Objective N σSq T_v r = optimalRatioFun N σSq T_v r := by
  rw [alg1Objective_def, optimalRatioFun_def,
    alg1AlphaZeroSq_eq_alphaZeroSq hN (zero_lt_one.trans hr) hr.ne']
  ring

/-- Recursive bracket `(r_l^{(k)}, r_u^{(k)})` produced after `k` bisection steps of Algorithm 1
(`alg.1`, lines 274–282) starting from `[r_l, r_u]`. -/
noncomputable def alg1Interval (N : ℕ) (σSq T_v r_l r_u : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r_l, r_u)
  | k + 1 =>
    let ab := alg1Interval N σSq T_v r_l r_u k
    let r := (ab.1 + ab.2) / 2
    if 0 < alg1Objective N σSq T_v r then (r, ab.2) else (ab.1, r)

@[simp]
theorem alg1Interval_zero (N : ℕ) (σSq T_v r_l r_u : ℝ) :
    alg1Interval N σSq T_v r_l r_u 0 = (r_l, r_u) := by
  simp only [alg1Interval]

theorem alg1Interval_succ (N : ℕ) (σSq T_v r_l r_u : ℝ) (k : ℕ) :
    alg1Interval N σSq T_v r_l r_u (k + 1) =
      let ab := alg1Interval N σSq T_v r_l r_u k
      let r := (ab.1 + ab.2) / 2
      if 0 < alg1Objective N σSq T_v r then (r, ab.2) else (ab.1, r) := by
  simp only [alg1Interval]

/-- Midpoint `r^{(k)} = (r_l^{(k)} + r_u^{(k)}) / 2` evaluated at step `k` of Algorithm 1. -/
noncomputable def alg1Midpoint (N : ℕ) (σSq T_v r_l r_u : ℝ) (k : ℕ) : ℝ :=
  ((alg1Interval N σSq T_v r_l r_u k).1 + (alg1Interval N σSq T_v r_l r_u k).2) / 2

@[simp]
theorem alg1Midpoint_apply (N : ℕ) (σSq T_v r_l r_u : ℝ) (k : ℕ) :
    alg1Midpoint N σSq T_v r_l r_u k =
      ((alg1Interval N σSq T_v r_l r_u k).1 + (alg1Interval N σSq T_v r_l r_u k).2) / 2 := by
  simp only [alg1Midpoint]

theorem alg1Midpoint_def (N : ℕ) (σSq T_v r_l r_u : ℝ) :
    alg1Midpoint N σSq T_v r_l r_u =
      fun k ↦ ((alg1Interval N σSq T_v r_l r_u k).1 + (alg1Interval N σSq T_v r_l r_u k).2) / 2 :=
  funext (alg1Midpoint_apply N σSq T_v r_l r_u)

private lemma alg1Interval_ordered {N : ℕ} {σSq T_v r_l r_u : ℝ} (hlu : r_l < r_u) (k : ℕ) :
    r_l ≤ (alg1Interval N σSq T_v r_l r_u k).1 ∧
      (alg1Interval N σSq T_v r_l r_u k).1 < (alg1Interval N σSq T_v r_l r_u k).2 ∧
      (alg1Interval N σSq T_v r_l r_u k).2 ≤ r_u := by
  induction k with
  | zero => exact ⟨le_rfl, hlu, le_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [alg1Interval_succ]
    dsimp only
    split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Exact equivalence between `alg1Interval` and `NumericalAnalysis.bisectionInterval` on the
continuous extension of `alg1Objective` to `r = 1` whenever no earlier midpoint hits a zero of
`alg1Objective`. -/
theorem alg1Interval_eq_bisectionInterval (N : ℕ) (σSq T_v : ℝ) {r_l r_u : ℝ}
    (hrl : 1 ≤ r_l) (hlu : r_l < r_u) (k : ℕ)
    (hne : ∀ j < k, alg1Objective N σSq T_v (alg1Midpoint N σSq T_v r_l r_u j) ≠ 0) :
    alg1Interval N σSq T_v r_l r_u k =
      NumericalAnalysis.bisectionInterval
        (fun r ↦ if r = 1 then optimalRatioFun N σSq T_v 1 else alg1Objective N σSq T_v r)
        r_l r_u k := by
  let g : ℝ → ℝ := fun r ↦ if r = 1 then optimalRatioFun N σSq T_v 1 else alg1Objective N σSq T_v r
  change alg1Interval N σSq T_v r_l r_u k = NumericalAnalysis.bisectionInterval g r_l r_u k
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
    rw [alg1Interval_succ, NumericalAnalysis.bisectionInterval_succ, ih']
    dsimp only
    set ab := NumericalAnalysis.bisectionInterval g r_l r_u k
    set m := (ab.1 + ab.2) / 2
    have hm_gt1 : 1 < m := by
      obtain ⟨h1, h2, _⟩ := alg1Interval_ordered (N := N) (σSq := σSq) (T_v := T_v) hlu k
      rw [ih'] at h1 h2
      dsimp only [m]
      linarith
    have hgm : g m = alg1Objective N σSq T_v m := ite_eq_right_iff.mpr fun h ↦ absurd h hm_gt1.ne'
    have hm_ne : alg1Objective N σSq T_v m ≠ 0 := by
      have h0 := hne k (Nat.lt_succ_self k)
      rw [alg1Midpoint_apply, ih'] at h0
      exact h0
    rw [hgm]
    by_cases hpos : 0 < alg1Objective N σSq T_v m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
        ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h]
    · have hlt : alg1Objective N σSq T_v m < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hm_ne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)]

/-- Exact bracket width `(r_u^{(k)} - r_l^{(k)}) = (r_u - r_l) / 2 ^ k` for Algorithm 1. -/
theorem alg1Interval_length (N : ℕ) (σSq T_v r_l r_u : ℝ) (k : ℕ) :
    (alg1Interval N σSq T_v r_l r_u k).2 - (alg1Interval N σSq T_v r_l r_u k).1 =
      (r_u - r_l) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [alg1Interval_succ, pow_succ, ← div_div, ← ih]
    dsimp only
    split_ifs <;> ring

/-! ### 2. Bracket Validity & Convergence Theorem -/

/-- At `r_max = rMaxRatio hN hσ`, the geometric sum equals `N (1 + σ²) / σ²` (saturating the
parameter bound on line 273) and both `optimalRatioFun` and `alg1Objective` are strictly
negative. -/
theorem rMaxRatio_satisfies_paper_param_eq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    (T_v : ℝ) :
    geomSum N (rMaxRatio hN hσ) = (N : ℝ) * (1 + σSq) / σSq ∧
      (1 - (rMaxRatio hN hσ) ^ N) / (1 - rMaxRatio hN hσ) = (N : ℝ) * (1 + σSq) / σSq ∧
      optimalRatioFun N σSq T_v (rMaxRatio hN hσ) < 0 ∧
      alg1Objective N σSq T_v (rMaxRatio hN hσ) < 0 := by
  set rmax := rMaxRatio hN hσ
  have hrmax_gt1 : 1 < rmax := one_lt_rMaxRatio hN hσ
  have hg_pos : 0 < geomSum N rmax := geomSum_pos (by omega) (zero_le_one.trans hrmax_gt1.le)
  have haz : alphaZeroSq N σSq rmax = 0 := alphaZeroSq_rMaxRatio hN hσ
  have hg_eq : geomSum N rmax = (N : ℝ) * (1 + σSq) / σSq := by
    rw [alphaZeroSq_def] at haz
    have hdiv : (N : ℝ) * (σSq + 1) / geomSum N rmax = σSq := by linarith
    rw [div_eq_iff hg_pos.ne'] at hdiv
    rw [eq_div_iff hσ.ne']
    linarith
  have hquot_eq : (1 - rmax ^ N) / (1 - rmax) = (N : ℝ) * (1 + σSq) / σSq := by
    rw [← hg_eq, geomSum_eq_div hrmax_gt1.ne']
    have h1 : rmax - 1 ≠ 0 := sub_ne_zero.mpr hrmax_gt1.ne'
    have h2 : 1 - rmax ≠ 0 := sub_ne_zero.mpr hrmax_gt1.ne
    field_simp [h1, h2]
    ring
  have hopt_neg : optimalRatioFun N σSq T_v rmax < 0 := by
    rw [optimalRatioFun_def, haz]
    have hd_pos : 0 < dInterOfRatio rmax := by
      rw [← dInterOfRatio_one]
      exact strictMonoOn_dInterOfRatio (Set.mem_Ici.mpr le_rfl) hrmax_gt1.le hrmax_gt1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      zero_sub, Left.neg_neg_iff]
    exact hd_pos
  have halg_neg : alg1Objective N σSq T_v rmax < 0 := by
    rwa [alg1Objective_eq_optimalRatioFun (by omega) σSq T_v hrmax_gt1]
  exact ⟨hg_eq, hquot_eq, hopt_neg, halg_neg⟩

/-- Any upper ratio `r_u > 1` satisfying the paper's parameter condition
`(1 - r_u^N) / (1 - r_u) ≤ N (1 + σ²) / σ²` satisfies `0 ≤ alphaZeroSq N σSq r_u` and
`r_u ≤ rMaxRatio hN hσ`. -/
theorem le_rMaxRatio_of_paper_param_le {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {r_u : ℝ} (hr_u1 : 1 < r_u)
    (hparam : (1 - r_u ^ N) / (1 - r_u) ≤ (N : ℝ) * (1 + σSq) / σSq) :
    0 ≤ alphaZeroSq N σSq r_u ∧ r_u ≤ rMaxRatio hN hσ := by
  have hg_pos : 0 < geomSum N r_u := geomSum_pos (by omega) (zero_le_one.trans hr_u1.le)
  have hg_le : geomSum N r_u ≤ (N : ℝ) * (1 + σSq) / σSq := by
    have h1 : r_u - 1 ≠ 0 := sub_ne_zero.mpr hr_u1.ne'
    have h2 : 1 - r_u ≠ 0 := sub_ne_zero.mpr hr_u1.ne
    have hdiv : (1 - r_u ^ N) / (1 - r_u) = (r_u ^ N - 1) / (r_u - 1) := by
      field_simp [h1, h2]
      ring
    rwa [geomSum_eq_div hr_u1.ne', ← hdiv]
  have ha_nonneg : 0 ≤ alphaZeroSq N σSq r_u := by
    rw [le_div_iff₀ hσ] at hg_le
    rw [alphaZeroSq_def, sub_nonneg, le_div_iff₀ hg_pos]
    linarith
  have hle_max : r_u ≤ rMaxRatio hN hσ := by
    by_contra! hgt
    have hstrict := strictAntiOn_alphaZeroSq hN hσ (one_lt_rMaxRatio hN hσ).le hr_u1.le hgt
    rw [alphaZeroSq_rMaxRatio] at hstrict
    linarith
  exact ⟨ha_nonneg, hle_max⟩

/-- Inductive bracket, sign, positivity, length, and midpoint error invariants for Algorithm 1
(`alg.1`, lines 273–282) starting from `r_l = 1` and any valid upper bracket `r_u > 1`. -/
theorem alg1Interval_invariants {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) {r_u : ℝ} (hr_u1 : 1 < r_u)
    (hr_u_obj : optimalRatioFun N σSq T_v r_u ≤ 0)
    (hr_u_alpha : 0 ≤ alphaZeroSq N σSq r_u) (k : ℕ) :
    let ab := alg1Interval N σSq T_v 1 r_u k
    let m := alg1Midpoint N σSq T_v 1 r_u k
    let r_star := optimalRatio hN hσ hT
    (1 ≤ ab.1 ∧ ab.1 < r_star ∧ r_star ≤ ab.2 ∧ ab.2 ≤ r_u) ∧
      (0 < optimalRatioFun N σSq T_v ab.1 ∧ optimalRatioFun N σSq T_v ab.2 ≤ 0) ∧
      (0 < alphaZeroSq N σSq m ∧ 0 ≤ alphaZeroSq N σSq ab.2) ∧
      (ab.2 - ab.1 = (r_u - 1) / (2 : ℝ) ^ k) ∧
      (|m - r_star| ≤ (r_u - 1) / (2 : ℝ) ^ (k + 1)) := by
  set rmax := rMaxRatio hN hσ
  set r_star := optimalRatio hN hσ hT
  have hr_u_le_max : r_u ≤ rmax := by
    by_contra! hgt
    have hstrict := strictAntiOn_alphaZeroSq hN hσ (one_lt_rMaxRatio hN hσ).le hr_u1.le hgt
    rw [alphaZeroSq_rMaxRatio] at hstrict
    linarith
  have hstar_gt1 : 1 < r_star := one_lt_optimalRatio hN hσ hT
  have hstar_lt_max : r_star < rmax := optimalRatio_lt_rMaxRatio hN hσ hT
  have hstar_le_u : r_star ≤ r_u := by
    by_contra! hgt
    have hstrict := strictAntiOn_optimalRatioFun hN hσ hT
      ⟨hr_u1.le, hr_u_le_max⟩ ⟨hstar_gt1.le, hstar_lt_max.le⟩ hgt
    rw [optimalRatioFun_optimalRatio] at hstrict
    linarith
  have hval1_pos : 0 < optimalRatioFun N σSq T_v 1 := by
    rw [optimalRatioFun_def, alphaZeroSq_one (by omega), dInterOfRatio_one]
    have : 0 < (1 : ℝ) ^ 2 * T_v / (σSq * (σSq + 1)) := by positivity
    linarith
  have hcore : ∀ n : ℕ,
      let ab := alg1Interval N σSq T_v 1 r_u n
      (1 ≤ ab.1 ∧ ab.1 < r_star ∧ r_star ≤ ab.2 ∧ ab.2 ≤ r_u) ∧
        (0 < optimalRatioFun N σSq T_v ab.1 ∧ optimalRatioFun N σSq T_v ab.2 ≤ 0) := by
    intro n
    induction n with
    | zero =>
      exact ⟨⟨le_rfl, hstar_gt1, hstar_le_u, le_rfl⟩, ⟨hval1_pos, hr_u_obj⟩⟩
    | succ n ih =>
      obtain ⟨⟨ha1, ha_star, hstar_b, hb_u⟩, ⟨hfa_pos, hfb_nonpos⟩⟩ := ih
      rw [alg1Interval_succ]
      dsimp only
      set ab := alg1Interval N σSq T_v 1 r_u n
      set m := (ab.1 + ab.2) / 2
      have hm_gt1 : 1 < m := by
        dsimp only [m]
        linarith
      have hm_lt_max : m < rmax := by
        dsimp only [m]
        linarith
      have halg_eq : alg1Objective N σSq T_v m = optimalRatioFun N σSq T_v m :=
        alg1Objective_eq_optimalRatioFun (by omega) σSq T_v hm_gt1
      split_ifs with hpos
      · rw [halg_eq] at hpos
        have hm_lt_star : m < r_star := by
          by_contra! hge
          have hanti := (strictAntiOn_optimalRatioFun hN hσ hT).antitoneOn
            ⟨hstar_gt1.le, hstar_lt_max.le⟩ ⟨hm_gt1.le, hm_lt_max.le⟩ hge
          rw [optimalRatioFun_optimalRatio] at hanti
          linarith
        exact ⟨⟨hm_gt1.le, hm_lt_star, hstar_b, hb_u⟩, ⟨hpos, hfb_nonpos⟩⟩
      · rw [halg_eq] at hpos
        have hfm_nonpos : optimalRatioFun N σSq T_v m ≤ 0 := le_of_not_gt hpos
        have hstar_le_m : r_star ≤ m := by
          by_contra! hlt
          have hstrict := strictAntiOn_optimalRatioFun hN hσ hT
            ⟨hm_gt1.le, hm_lt_max.le⟩ ⟨hstar_gt1.le, hstar_lt_max.le⟩ hlt
          rw [optimalRatioFun_optimalRatio] at hstrict
          linarith
        have hm_le_u : m ≤ r_u := by
          dsimp only [m]
          linarith
        exact ⟨⟨ha1, ha_star, hstar_le_m, hm_le_u⟩, ⟨hfa_pos, hfm_nonpos⟩⟩
  intro ab m _
  obtain ⟨⟨ha1, ha_star, hstar_b, hb_u⟩, hsigns⟩ := hcore k
  have hm_gt1 : 1 < m := by
    dsimp only [m, ab]
    rw [alg1Midpoint_apply]
    linarith
  have hm_lt_max : m < rmax := by
    dsimp only [m, ab]
    rw [alg1Midpoint_apply]
    linarith
  have ham_pos : 0 < alphaZeroSq N σSq m :=
    alphaZeroSq_pos_of_lt_rMaxRatio hN hσ hm_gt1.le hm_lt_max
  have hab_nonneg : 0 ≤ alphaZeroSq N σSq ab.2 :=
    hr_u_alpha.trans ((strictAntiOn_alphaZeroSq hN hσ).antitoneOn
      (by linarith : 1 ≤ ab.2) hr_u1.le hb_u)
  have hlen : ab.2 - ab.1 = (r_u - 1) / (2 : ℝ) ^ k := alg1Interval_length N σSq T_v 1 r_u k
  have herr : |m - r_star| ≤ (r_u - 1) / (2 : ℝ) ^ (k + 1) := by
    dsimp only [m, ab]
    rw [alg1Midpoint_apply, abs_le, pow_succ]
    have hhalf : ((alg1Interval N σSq T_v 1 r_u k).2 -
        (alg1Interval N σSq T_v 1 r_u k).1) / 2 =
        (r_u - 1) / ((2 : ℝ) ^ k * 2) := by
      rw [hlen, div_div]
    constructor <;> linarith [ha_star, hstar_b, hhalf]
  exact ⟨⟨ha1, ha_star, hstar_b, hb_u⟩, hsigns, ⟨ham_pos, hab_nonneg⟩, hlen, herr⟩

/-- Specialization of `alg1Interval_invariants` to the canonical upper bound
`r_u = rMaxRatio hN hσ`. -/
theorem alg1Interval_invariants_rMaxRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (k : ℕ) :
    let r_u := rMaxRatio hN hσ
    let ab := alg1Interval N σSq T_v 1 r_u k
    let m := alg1Midpoint N σSq T_v 1 r_u k
    let r_star := optimalRatio hN hσ hT
    (1 ≤ ab.1 ∧ ab.1 < r_star ∧ r_star ≤ ab.2 ∧ ab.2 ≤ r_u) ∧
      (0 < optimalRatioFun N σSq T_v ab.1 ∧ optimalRatioFun N σSq T_v ab.2 ≤ 0) ∧
      (0 < alphaZeroSq N σSq m ∧ 0 ≤ alphaZeroSq N σSq ab.2) ∧
      (ab.2 - ab.1 = (r_u - 1) / (2 : ℝ) ^ k) ∧
      (|m - r_star| ≤ (r_u - 1) / (2 : ℝ) ^ (k + 1)) :=
  alg1Interval_invariants hN hσ hT (one_lt_rMaxRatio hN hσ)
    (rMaxRatio_satisfies_paper_param_eq hN hσ T_v).2.2.1.le
    (alphaZeroSq_rMaxRatio hN hσ).ge k

/-- Finite termination of Algorithm 1 (`alg.1`, line 274): for every tolerance `ε > 0`, there
exists an iteration index `k : ℕ` where `r_u^{(k)} - r_l^{(k)} < ε` and the midpoint `r^{(k)}`
approximates `r_star` within `ε / 2`. -/
theorem alg1_terminates {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) {r_u : ℝ} (hr_u1 : 1 < r_u)
    (hr_u_obj : optimalRatioFun N σSq T_v r_u ≤ 0)
    (hr_u_alpha : 0 ≤ alphaZeroSq N σSq r_u) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      (alg1Interval N σSq T_v 1 r_u k).2 - (alg1Interval N σSq T_v 1 r_u k).1 < ε ∧
        |alg1Midpoint N σSq T_v 1 r_u k - optimalRatio hN hσ hT| < ε / 2 := by
  have hru_sub : 0 < r_u - 1 := sub_pos.mpr hr_u1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hru_sub) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow : (r_u - 1) / (2 : ℝ) ^ k < ε := by
    rw [one_div, inv_pow] at hk
    calc (r_u - 1) / (2 : ℝ) ^ k
      _ = (r_u - 1) * ((2 : ℝ) ^ k)⁻¹ := div_eq_mul_inv _ _
      _ < (r_u - 1) * (ε / (r_u - 1)) := mul_lt_mul_of_pos_left hk hru_sub
      _ = ε := mul_div_cancel₀ _ hru_sub.ne'
  have hinv := alg1Interval_invariants hN hσ hT hr_u1 hr_u_obj hr_u_alpha k
  refine ⟨k, ?_, ?_⟩
  · rw [hinv.2.2.2.1]
    exact hpow
  · refine hinv.2.2.2.2.trans_lt ?_
    rw [pow_succ, ← div_div]
    linarith

/-- Geometric convergence of the Algorithm 1 ratio iterates `alg1Midpoint` to `optimalRatio`. -/
theorem tendsto_alg1Midpoint {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) {r_u : ℝ} (hr_u1 : 1 < r_u)
    (hr_u_obj : optimalRatioFun N σSq T_v r_u ≤ 0)
    (hr_u_alpha : 0 ≤ alphaZeroSq N σSq r_u) :
    Filter.Tendsto (alg1Midpoint N σSq T_v 1 r_u) Filter.atTop
      (nhds (optimalRatio hN hσ hT)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbase : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (r_u - 1) * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hbase.const_mul (r_u - 1)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  have herr := (alg1Interval_invariants hN hσ hT hr_u1 hr_u_obj hr_u_alpha k).2.2.2.2
  have hle : (r_u - 1) / (2 : ℝ) ^ (k + 1) ≤ (r_u - 1) * (1 / 2 : ℝ) ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, pow_succ]
    have hru_pos : 0 ≤ r_u - 1 := sub_nonneg.mpr hr_u1.le
    exact div_le_div_of_nonneg_left hru_pos (by positivity)
      (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity])
  exact herr.trans hle

/-- Convergence of the Algorithm 1 base-amplitude iterates `√(alg1AlphaZeroSq ...)` to the optimal
base level `optimalAmplitudes hN hσ hT 0`. -/
theorem tendsto_alg1AlphaZero {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) {r_u : ℝ} (hr_u1 : 1 < r_u)
    (hr_u_obj : optimalRatioFun N σSq T_v r_u ≤ 0)
    (hr_u_alpha : 0 ≤ alphaZeroSq N σSq r_u) :
    Filter.Tendsto
      (fun k ↦ Real.sqrt (alg1AlphaZeroSq N σSq (alg1Midpoint N σSq T_v 1 r_u k)))
      Filter.atTop (nhds (optimalAmplitudes hN hσ hT ⟨0, by omega⟩)) := by
  set r_star := optimalRatio hN hσ hT
  have hr_star_pos : 0 < r_star := zero_lt_one.trans (one_lt_optimalRatio hN hσ hT)
  have hg_pos : 0 < geomSum N r_star := geomSum_pos (by omega) hr_star_pos.le
  have hcont_az : ContinuousAt (alphaZeroSq N σSq) r_star := by
    have heq : alphaZeroSq N σSq = fun r ↦ (N : ℝ) * (σSq + 1) / geomSum N r - σSq :=
      funext (alphaZeroSq_def N σSq)
    rw [heq]
    exact (continuousAt_const.div (continuous_geomSum N).continuousAt hg_pos.ne').sub
      continuousAt_const
  have htarget : Real.sqrt (alphaZeroSq N σSq r_star) =
      optimalAmplitudes hN hσ hT ⟨0, by omega⟩ := by
    rw [optimalAmplitudes_def]
    simp [r_star]
  have htend_az : Filter.Tendsto
      (fun k ↦ Real.sqrt (alphaZeroSq N σSq (alg1Midpoint N σSq T_v 1 r_u k)))
      Filter.atTop (nhds (optimalAmplitudes hN hσ hT ⟨0, by omega⟩)) := by
    rw [← htarget]
    exact (Real.continuous_sqrt.continuousAt.comp hcont_az).tendsto.comp
      (tendsto_alg1Midpoint hN hσ hT hr_u1 hr_u_obj hr_u_alpha)
  refine htend_az.congr fun k ↦ ?_
  have hinv := (alg1Interval_invariants hN hσ hT hr_u1 hr_u_obj hr_u_alpha k).1
  have hm_gt1 : 1 < alg1Midpoint N σSq T_v 1 r_u k := by
    rw [alg1Midpoint_apply]
    linarith [hinv.1, hinv.2.1, hinv.2.2.1]
  rw [alg1AlphaZeroSq_eq_alphaZeroSq (by omega) (zero_lt_one.trans hm_gt1) hm_gt1.ne']

/-! ### 3. Concrete Non-Degenerate Domain Witness (`K = 2, M = 4, l_α = 1, l_v = 2`) -/

private noncomputable def witnessScale : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ)

/-- First unit vector `(1/√2, 1/√2) ∈ ℂ²` of the 4-point witness constellation. -/
noncomputable def witnessVec0 : Fin 2 → ℂ :=
  ![witnessScale, witnessScale]

/-- Second unit vector `(1/√2, -1/√2) ∈ ℂ²` of the 4-point witness constellation. -/
noncomputable def witnessVec1 : Fin 2 → ℂ :=
  ![witnessScale, -witnessScale]

/-- Third unit vector `(1/√2, i/√2) ∈ ℂ²` of the 4-point witness constellation. -/
noncomputable def witnessVec2 : Fin 2 → ℂ :=
  ![witnessScale, witnessScale * Complex.I]

/-- Fourth unit vector `(1/√2, -i/√2) ∈ ℂ²` of the 4-point witness constellation. -/
noncomputable def witnessVec3 : Fin 2 → ℂ :=
  ![witnessScale, -witnessScale * Complex.I]

/-- Concrete 4-point unitary constellation in `ℂ²` (`K = 2`, `l_v = 2`, `2^{l_v} = 4`). -/
noncomputable def witnessUnitary2x4 : Finset (Fin 2 → ℂ) :=
  {witnessVec0, witnessVec1, witnessVec2, witnessVec3}

theorem witnessUnitary2x4_def :
    witnessUnitary2x4 = {witnessVec0, witnessVec1, witnessVec2, witnessVec3} := by
  simp only [witnessUnitary2x4]

private lemma witnessScale_normSq :
    Complex.normSq witnessScale = 1 / 2 := by
  dsimp only [witnessScale]
  rw [Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma witnessVec_sqNorm :
    sqNorm witnessVec0 = 1 ∧ sqNorm witnessVec1 = 1 ∧
      sqNorm witnessVec2 = 1 ∧ sqNorm witnessVec3 = 1 := by
  simp only [sqNorm_def, Fin.sum_univ_two, witnessVec0, witnessVec1, witnessVec2, witnessVec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_neg,
    Complex.normSq_mul, Complex.normSq_I, mul_one, witnessScale_normSq]
  norm_num

private lemma witnessVec_pairwise_ne :
    witnessVec0 ≠ witnessVec1 ∧ witnessVec0 ≠ witnessVec2 ∧ witnessVec0 ≠ witnessVec3 ∧
      witnessVec1 ≠ witnessVec2 ∧ witnessVec1 ≠ witnessVec3 ∧ witnessVec2 ≠ witnessVec3 := by
  have hs_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).re) h
    simp [witnessVec0, witnessVec1, witnessScale] at h1
    linarith
  · intro h
    have h1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).re) h
    simp [witnessVec0, witnessVec2, witnessScale] at h1
  · intro h
    have h1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).re) h
    simp [witnessVec0, witnessVec3, witnessScale] at h1
  · intro h
    have h1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).re) h
    simp [witnessVec1, witnessVec2, witnessScale] at h1
  · intro h
    have h1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).re) h
    simp [witnessVec1, witnessVec3, witnessScale] at h1
  · intro h
    have h1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).im) h
    simp [witnessVec2, witnessVec3, witnessScale] at h1
    linarith

/-- Every vector in `witnessUnitary2x4` has unit squared norm `sqNorm v = 1`. -/
theorem sqNorm_witnessUnitary2x4 {v : Fin 2 → ℂ} (hv : v ∈ witnessUnitary2x4) :
    sqNorm v = 1 := by
  simp only [witnessUnitary2x4_def, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact witnessVec_sqNorm.1
  · exact witnessVec_sqNorm.2.1
  · exact witnessVec_sqNorm.2.2.1
  · exact witnessVec_sqNorm.2.2.2

/-- Cardinality of `witnessUnitary2x4` equals `4 = 2 ^ 2`. -/
theorem card_witnessUnitary2x4 :
    witnessUnitary2x4.card = 4 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := witnessVec_pairwise_ne
  rw [witnessUnitary2x4_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

private lemma witnessVec_chordal_bounds :
    1 - Complex.normSq (hermitianInner witnessVec0 witnessVec2) = 1 / 2 ∧
      ∀ v₁ ∈ witnessUnitary2x4, ∀ v₂ ∈ witnessUnitary2x4, v₁ ≠ v₂ →
        1 / 2 ≤ 1 - Complex.normSq (hermitianInner v₁ v₂) := by
  have hsq_half : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h01_inner : hermitianInner witnessVec0 witnessVec1 = 0 := by
    simp only [hermitianInner_def, Fin.sum_univ_two, witnessVec0, witnessVec1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_neg]
    ring
  have h23_inner : hermitianInner witnessVec2 witnessVec3 = 0 := by
    simp only [hermitianInner_def, Fin.sum_univ_two, witnessVec2, witnessVec3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, map_neg, Complex.conj_I]
    calc witnessScale * (starRingEnd ℂ) witnessScale +
        witnessScale * Complex.I * (-(starRingEnd ℂ) witnessScale * -Complex.I)
      _ = witnessScale * (starRingEnd ℂ) witnessScale * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have h02_inner : hermitianInner witnessVec0 witnessVec2 =
      ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [hermitianInner_def, Fin.sum_univ_two, witnessVec0, witnessVec2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, witnessScale, ← mul_assoc, ← sq,
      ← Complex.ofReal_pow, hsq_half]
    ring
  have h03_inner : hermitianInner witnessVec0 witnessVec3 =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [hermitianInner_def, Fin.sum_univ_two, witnessVec0, witnessVec3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, witnessScale, mul_neg, neg_mul,
      ← mul_assoc, ← sq, ← Complex.ofReal_pow, hsq_half]
    ring
  have h12_inner : hermitianInner witnessVec1 witnessVec2 =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [hermitianInner_def, Fin.sum_univ_two, witnessVec1, witnessVec2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, witnessScale, mul_neg, neg_mul,
      ← mul_assoc, ← sq, ← Complex.ofReal_pow, hsq_half]
    ring
  have h13_inner : hermitianInner witnessVec1 witnessVec3 =
      ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [hermitianInner_def, Fin.sum_univ_two, witnessVec1, witnessVec3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, witnessScale, mul_neg, neg_mul,
      ← mul_assoc, ← sq, ← Complex.ofReal_pow, hsq_half]
    ring
  have h02_val : 1 - Complex.normSq (hermitianInner witnessVec0 witnessVec2) = 1 / 2 := by
    rw [h02_inner, Complex.normSq_apply]
    simp
    norm_num
  have h03_val : 1 - Complex.normSq (hermitianInner witnessVec0 witnessVec3) = 1 / 2 := by
    rw [h03_inner, Complex.normSq_apply]
    simp
    norm_num
  have h12_val : 1 - Complex.normSq (hermitianInner witnessVec1 witnessVec2) = 1 / 2 := by
    rw [h12_inner, Complex.normSq_apply]
    simp
    norm_num
  have h13_val : 1 - Complex.normSq (hermitianInner witnessVec1 witnessVec3) = 1 / 2 := by
    rw [h13_inner, Complex.normSq_apply]
    simp
    norm_num
  have hsymm : ∀ u w : Fin 2 → ℂ,
      Complex.normSq (hermitianInner w u) = Complex.normSq (hermitianInner u w) := by
    intro u w
    have hstar : hermitianInner w u = star (hermitianInner u w) := by
      simp only [hermitianInner_def, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hstar, Complex.star_def, Complex.normSq_conj]
  refine ⟨h02_val, ?_⟩
  intro v₁ hv₁ v₂ hv₂ hne
  simp only [witnessUnitary2x4_def, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
  rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [h01_inner, Complex.normSq_zero]; norm_num
  · linarith [h02_val]
  · linarith [h03_val]
  · rw [hsymm, h01_inner, Complex.normSq_zero]; norm_num
  · exact absurd rfl hne
  · linarith [h12_val]
  · linarith [h13_val]
  · rw [hsymm]; linarith [h02_val]
  · rw [hsymm]; linarith [h12_val]
  · exact absurd rfl hne
  · rw [h23_inner, Complex.normSq_zero]; norm_num
  · rw [hsymm]; linarith [h03_val]
  · rw [hsymm]; linarith [h13_val]
  · rw [hsymm, h23_inner, Complex.normSq_zero]; norm_num
  · exact absurd rfl hne

/-- The unitary minimum distance of `witnessUnitary2x4` equals `1 / 2 > 0`. -/
theorem unitaryMinDist_witness :
    unitaryMinDist witnessUnitary2x4 = 1 / 2 := by
  have hcard : 2 ≤ witnessUnitary2x4.card := by
    rw [card_witnessUnitary2x4]
    norm_num
  have hv0 : witnessVec0 ∈ witnessUnitary2x4 := by simp [witnessUnitary2x4_def]
  have hv2 : witnessVec2 ∈ witnessUnitary2x4 := by simp [witnessUnitary2x4_def]
  apply le_antisymm
  · exact (unitaryMinDist_le hv0 hv2 witnessVec_pairwise_ne.2.1).trans_eq
      witnessVec_chordal_bounds.1
  · exact (le_unitaryMinDist_iff hcard).mpr witnessVec_chordal_bounds.2

/-- End-to-end non-degenerate instantiation of the channel law, KL divergence bridge, product
constellation cardinality (`2^{1+2} = 8`), sequential ML decoupling, global max-min KL
optimality, and Algorithm 1 bisection convergence on `(K = 2, M = 4, σ² = 1, l_α = 1, l_v = 2)`.
-/
theorem domain_witness_end_to_end :
    let hN : 2 ≤ (2 : ℕ) := by decide
    let hσ : (0 : ℝ) < 1 := zero_lt_one
    let T_v := unitaryMinDist witnessUnitary2x4
    let hT : 0 < T_v := by
      dsimp only [T_v]
      rw [unitaryMinDist_witness]
      norm_num
    let α_star := optimalAmplitudes hN hσ hT
    let r_u := rMaxRatio hN hσ
    (((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 4 → ℂ) 1).prod
        (simoNoiseMeasure 4 2 1)).map (simoChannelMap witnessVec0) =
      simoCondMeasure 4 2 1 witnessVec0) ∧
    ((4 : ℝ)⁻¹ *
        (InformationTheory.klDiv (simoCondMeasure 4 2 1 witnessVec0)
          (simoCondMeasure 4 2 1 witnessVec2)).toReal =
      gaussianKLPerAntenna 1 witnessVec0 witnessVec2) ∧
    ((multiLevelConstellation α_star witnessUnitary2x4).card = 2 ^ (1 + 2)) ∧
    (∀ (Y : Matrix (Fin 4) (Fin 2) ℂ) {v_ML : Fin 2 → ℂ},
      v_ML ∈ witnessUnitary2x4 →
      (∀ v ∈ witnessUnitary2x4, signalQuadForm Y v ≤ signalQuadForm Y v_ML) →
      ∀ {n_ML : Fin 2},
      (∀ n : Fin 2,
        exactLogLikelihoodScore 1 Y ((α_star n : ℂ) • v_ML) ≤
          exactLogLikelihoodScore 1 Y ((α_star n_ML : ℂ) • v_ML)) →
      ∀ s ∈ multiLevelConstellation α_star witnessUnitary2x4,
        exactLogLikelihoodScore 1 Y s ≤ exactLogLikelihoodScore 1 Y ((α_star n_ML : ℂ) • v_ML)) ∧
    (∀ {α : Fin 2 → ℝ},
      0 < α ⟨0, by omega⟩ → StrictMono α →
      (2 : ℝ)⁻¹ * ∑ n : Fin 2, (α n) ^ 2 = 1 →
      minKL 1 (multiLevelConstellation α witnessUnitary2x4) ≤
        minKL 1 (multiLevelConstellation α_star witnessUnitary2x4) ∧
      (minKL 1 (multiLevelConstellation α witnessUnitary2x4) =
        minKL 1 (multiLevelConstellation α_star witnessUnitary2x4) ↔ α = α_star)) ∧
    (∀ k : ℕ,
      let ab := alg1Interval 2 1 T_v 1 r_u k
      let m := alg1Midpoint 2 1 T_v 1 r_u k
      let r_star := optimalRatio hN hσ hT
      (1 ≤ ab.1 ∧ ab.1 < r_star ∧ r_star ≤ ab.2 ∧ ab.2 ≤ r_u) ∧
        (0 < optimalRatioFun 2 1 T_v ab.1 ∧ optimalRatioFun 2 1 T_v ab.2 ≤ 0) ∧
        (0 < alphaZeroSq 2 1 m ∧ 0 ≤ alphaZeroSq 2 1 ab.2) ∧
        (ab.2 - ab.1 = (r_u - 1) / (2 : ℝ) ^ k) ∧
        (|m - r_star| ≤ (r_u - 1) / (2 : ℝ) ^ (k + 1))) := by
  intro hN hσ T_v hT α_star r_u
  have hK : 1 ≤ (2 : ℕ) := by decide
  have hM : 1 ≤ (4 : ℕ) := by decide
  have hΩ : 2 ≤ witnessUnitary2x4.card := by
    rw [card_witnessUnitary2x4]
    norm_num
  refine ⟨map_simoChannelMap_eq 4 2 hσ.le witnessVec0,
    toReal_klDiv_simoCondMeasure hM hK hσ witnessVec0 witnessVec2,
    card_multiLevelConstellation_pow_two rfl card_witnessUnitary2x4
      (fun _ hv ↦ sqNorm_witnessUnitary2x4 hv) (optimalAmplitudes_pos hN hσ hT)
      (optimalAmplitudes_strictMono hN hσ hT).injective,
    fun Y {v_ML} hv_mem hv_max {n_ML} hn_max ↦
      ml_decoupling_exactLogLikelihoodScore hσ Y α_star
        (fun _ hv ↦ sqNorm_witnessUnitary2x4 hv) hv_mem hv_max hn_max,
    fun {α} hα₀ hmono hpow ↦
      minKL_multiLevelConstellation_le_optimal hK hN hσ hΩ
        (fun _ hv ↦ sqNorm_witnessUnitary2x4 hv) hT hα₀ hmono hpow,
    fun k ↦ alg1Interval_invariants_rMaxRatio hN hσ hT k⟩

end

end Papers.arxiv_2211_09395
