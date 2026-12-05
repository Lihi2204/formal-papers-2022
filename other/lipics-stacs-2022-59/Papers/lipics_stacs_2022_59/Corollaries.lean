module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Sharp
   Indistinguishability Bounds from Non-Uniform Approximations", lipics-stacs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Papers.lipics_stacs_2022_59.SharpLowerBound
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries: Indistinguishability Game and Fourier Bounds

This module formalizes Appendices C and D and Corollaries 3 and 4 of the paper:
- **Lemma 21** (`gameFactor_three_fifths`, `gameFactor_strictAntiOn`, `gameFactor_strictMonoOn`,
  `lemma21_g_gt_four_fifths`): calculus analysis of $g(x) = (1 - x)^{(1 - x)/2}
  (1 + x)^{(1 + x)/2} / 2^x$ on $[0, 1)$, showing its unique global minimum $4/5$ is attained at
  $x = 3/5$.
- **Lemma 22** (`lemma22_asymptotic_comparison`, `lemma22_paper_form`): polynomial factors are
  strictly dominated by any exponential gap $(a / b)^n$ for sufficiently large $n$.
- **Corollary 3** (`player2Payoff`, `player1Payoff`, `IsOptimalStrategy`,
  `corollary3_optimal_strategy`, `corollary3_k_zero_witness`): in the indistinguishability game
  over $1 \le k < n$, every optimal strategy $k^*$ of Player 1 satisfies $|k^* - 0.6 n| \le
  \varepsilon n$ for sufficiently large $n$ (together with the $k = 0$ boundary witness).
- **Corollary 4** (`corollary4_fourier_bound`, `corollary4_fourier_bound_expect_one`): Fourier
  coefficient upper bound for symmetric real-valued functions on $\{0, 1\}^n$ with vanishing
  Fourier coefficients of degree $< k$ and bounded $\ell_1$ norm.
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset Set
open Cslib Cslib.BitString
open scoped BigOperators Cslib.Probability.PMF Nat

/-! ### Appendix C: Lemma 21 (analysis of the game factor $g$) -/

/-- Exact value of the game factor at $x = 3 / 5$: $g(3 / 5) = 4 / 5$. -/
theorem gameFactor_three_fifths : gameFactor (3 / 5 : ℝ) = 4 / 5 := by
  rw [gameFactor_formula]
  have h1 : (1 : ℝ) - 3 / 5 = 2 / 5 := by norm_num
  have h2 : (1 : ℝ) + 3 / 5 = 8 / 5 := by norm_num
  have h3 : ((1 : ℝ) - 3 / 5) / 2 = 1 / 5 := by norm_num
  have h4 : ((1 : ℝ) + 3 / 5) / 2 = 4 / 5 := by norm_num
  rw [h3, h4, h1, h2]
  have hpos2 : (0 : ℝ) < 2 := by norm_num
  have hpos5 : (0 : ℝ) < 5 := by norm_num
  have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
  rw [Real.div_rpow (by norm_num) hpos5.le, Real.div_rpow (by norm_num) hpos5.le, h8,
    ← Real.rpow_mul hpos2.le]
  have h2pow : (2 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (4 / 5 : ℝ)) /
      (2 : ℝ) ^ (3 / 5 : ℝ) = 4 := by
    rw [← Real.rpow_add hpos2, ← Real.rpow_sub hpos2]
    norm_num
  have h5pow : (5 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (4 / 5 : ℝ) = 5 := by
    rw [← Real.rpow_add hpos5]
    norm_num
  have hne1 : (5 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos5 _).ne'
  have hne2 : (5 : ℝ) ^ (4 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos5 _).ne'
  have hne3 : (2 : ℝ) ^ (3 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos2 _).ne'
  rw [div_mul_div_comm, h5pow, div_div, div_eq_div_iff (by positivity) (by norm_num)]
  have hmul : (2 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * (4 / 5 : ℝ)) =
      4 * (2 : ℝ) ^ (3 / 5 : ℝ) := by
    rwa [div_eq_iff hne3] at h2pow
  linarith

/-- Logarithm of `gameFactor`: for $x \in (-1, 1)$,
$$\log g(x) = \frac{1 - x}{2} \log(1 - x) + \frac{1 + x}{2} \log(1 + x) - x \log 2.$$ -/
private lemma log_gameFactor {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    Real.log (gameFactor x) =
      ((1 - x) / 2) * Real.log (1 - x) + ((1 + x) / 2) * Real.log (1 + x) - x * Real.log 2 := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 + x := by linarith
  have h3 : (0 : ℝ) < 2 := by norm_num
  rw [gameFactor_formula, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h1, Real.log_rpow h2, Real.log_rpow h3]

/-- Derivative of `log ∘ gameFactor` on `(-1, 1)`:
$$\frac{d}{dx} \log g(x) = \frac{1}{2} \log \frac{1 + x}{4 (1 - x)}.$$ -/
private lemma hasDerivAt_log_gameFactor {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => Real.log (gameFactor t))
      ((1 / 2 : ℝ) * Real.log ((1 + x) / (4 * (1 - x)))) x := by
  let L : ℝ → ℝ := fun t =>
    ((1 - t) / 2) * Real.log (1 - t) + ((1 + t) / 2) * Real.log (1 + t) - t * Real.log 2
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 + x := by linarith
  have hL_deriv : HasDerivAt L ((1 / 2 : ℝ) * Real.log ((1 + x) / (4 * (1 - x)))) x := by
    have hd1 : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2
      simpa using this
    have hd2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have := hsub.log h1.ne'
      simpa using this
    have hd3 : HasDerivAt (fun t => (1 + t) / 2) (1 / 2) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div_const 2
      simpa using this
    have hd4 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have := hadd.log h2.ne'
      simpa using this
    have hd5 : HasDerivAt (fun t => t * Real.log 2) (Real.log 2) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log 2)
    have hcomb := ((hd1.mul hd2).add (hd3.mul hd4)).sub hd5
    have hval :
        (-1 / 2) * Real.log (1 - x) + ((1 - x) / 2) * (-1 / (1 - x)) +
          ((1 / 2) * Real.log (1 + x) + ((1 + x) / 2) * (1 / (1 + x))) - Real.log 2 =
        (1 / 2 : ℝ) * Real.log ((1 + x) / (4 * (1 - x))) := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [Real.log_div h2.ne' (by positivity), Real.log_mul (by norm_num) h1.ne', hlog4]
      have hne1 : 1 - x ≠ 0 := h1.ne'
      have hne2 : 1 + x ≠ 0 := h2.ne'
      field_simp
      ring
    rw [hval] at hcomb
    exact hcomb
  refine hL_deriv.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx0 hx1
  exact Filter.eventually_of_mem hmem fun t ht => log_gameFactor ht.1 ht.2

/-- `gameFactor` is continuous on `[0, 1)`. -/
theorem continuousOn_gameFactor : ContinuousOn gameFactor (Set.Ico 0 1) := by
  intro x hx
  have hderiv := hasDerivAt_log_gameFactor (by linarith [hx.1]) hx.2
  have hexp : ContinuousAt (fun t => Real.exp (Real.log (gameFactor t))) x :=
    Real.continuous_exp.continuousAt.comp hderiv.continuousAt
  have heq : (fun t => Real.exp (Real.log (gameFactor t))) =ᶠ[nhds x] gameFactor := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) hx.2
    refine Filter.eventually_of_mem hmem fun t ht => ?_
    have hpos : 0 < gameFactor t := by
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      rw [gameFactor_formula]; positivity
    exact Real.exp_log hpos
  exact (hexp.congr heq).continuousWithinAt

/-- `gameFactor` is strictly decreasing on `[0, 3 / 5]`. -/
theorem gameFactor_strictAntiOn : StrictAntiOn gameFactor (Set.Icc 0 (3 / 5 : ℝ)) := by
  have hlog_anti : StrictAntiOn (fun t => Real.log (gameFactor t)) (Set.Icc 0 (3 / 5 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (3 / 5 : ℝ)) ?_ ?_
    · intro x hx
      have hd := hasDerivAt_log_gameFactor (by linarith [hx.1]) (by linarith [hx.2])
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := hasDerivAt_log_gameFactor (by linarith [hx.1]) (by linarith [hx.2])
      rw [hd.deriv]
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have hlt : (1 + x) / (4 * (1 - x)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [hx.2]
      have hlog_neg : Real.log ((1 + x) / (4 * (1 - x))) < 0 :=
        Real.log_neg (by positivity) hlt
      linarith
  intro x hx y hy hxy
  have hlt := hlog_anti hx hy hxy
  have hxpos := gameFactor_pos hx.1 (by linarith [hx.2])
  have hypos := gameFactor_pos hy.1 (by linarith [hy.2])
  exact (Real.log_lt_log_iff hypos hxpos).mp hlt

/-- `gameFactor` is strictly increasing on `[3 / 5, 1)`. -/
theorem gameFactor_strictMonoOn : StrictMonoOn gameFactor (Set.Ico (3 / 5 : ℝ) 1) := by
  have hlog_mono : StrictMonoOn (fun t => Real.log (gameFactor t)) (Set.Ico (3 / 5 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (3 / 5 : ℝ) 1) ?_ ?_
    · intro x hx
      exact (hasDerivAt_log_gameFactor (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hd := hasDerivAt_log_gameFactor (by linarith [hx.1]) hx.2
      rw [hd.deriv]
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have hgt : 1 < (1 + x) / (4 * (1 - x)) := by
        rw [one_lt_div (by positivity)]; linarith [hx.1]
      have hlog_pos : 0 < Real.log ((1 + x) / (4 * (1 - x))) := Real.log_pos hgt
      linarith
  intro x hx y hy hxy
  have hlt := hlog_mono hx hy hxy
  have hxpos := gameFactor_pos (by linarith [hx.1]) hx.2
  have hypos := gameFactor_pos (by linarith [hy.1]) hy.2
  exact (Real.log_lt_log_iff hxpos hypos).mp hlt

/-- The shifted function $g(\epsilon)$ of Appendix C (Lemma 21):
$$g(\epsilon) = \frac{(1.6 + \epsilon)^{0.8 + \epsilon / 2} (0.4 - \epsilon)^{0.2 - \epsilon / 2}}
  {2^{0.6 + \epsilon}}.$$ -/
@[expose] noncomputable def lemma21G (ε : ℝ) : ℝ :=
  ((1.6 + ε) ^ (0.8 + ε / 2) * (0.4 - ε) ^ (0.2 - ε / 2)) / (2 : ℝ) ^ (0.6 + ε)

theorem lemma21G_eq_gameFactor (ε : ℝ) : lemma21G ε = gameFactor (3 / 5 + ε) := by
  rw [lemma21G, gameFactor_formula]
  have h1 : (1 : ℝ) - (3 / 5 + ε) = 0.4 - ε := by norm_num; ring
  have h2 : (1 : ℝ) + (3 / 5 + ε) = 1.6 + ε := by norm_num; ring
  have h3 : (1 - (3 / 5 + ε)) / 2 = 0.2 - ε / 2 := by norm_num; ring
  have h4 : (1 + (3 / 5 + ε)) / 2 = 0.8 + ε / 2 := by norm_num; ring
  have h5 : (3 / 5 : ℝ) + ε = 0.6 + ε := by norm_num
  rw [h3, h4, h1, h2, h5, mul_comm]

/-- **Lemma 21**: For any $\epsilon \in (0, 0.4)$, $g(\epsilon) > 4 / 5$. -/
theorem lemma21_g_gt_four_fifths {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.4) :
    (4 / 5 : ℝ) < lemma21G ε := by
  rw [lemma21G_eq_gameFactor, ← gameFactor_three_fifths]
  exact gameFactor_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-! ### Appendix C: Lemma 22 (asymptotic comparison) -/

/-- **Lemma 22 (general form)**: For any $0 < a < b$, $C \in \mathbb{R}$, and $d \in \mathbb{N}$,
eventually $C n^d a^n < b^n$ for all sufficiently large $n$. -/
theorem lemma22_asymptotic_comparison {a b : ℝ} (ha : 0 < a) (hab : a < b) (C : ℝ) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n : ℝ) ^ d * a ^ n < b ^ n := by
  have hb : 0 < b := ha.trans hab
  have hr_pos : 0 < a / b := div_pos ha hb
  have hr_lt1 : a / b < 1 := (div_lt_one hb).mpr hab
  have hc_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have htend_exp : Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) ^ d) * Real.exp (-Real.log (b / a) * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
    have hcomp := h.comp (Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
    have hscaled : Filter.Tendsto
        (fun n : ℕ => (Real.log (b / a)) ^ d *
          ((n : ℝ) ^ d * Real.exp (-Real.log (b / a) * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      refine hcomp.congr fun n => ?_
      simp only [Function.comp, mul_pow, neg_mul]
      ring
    have hdiv := hscaled.const_mul ((Real.log (b / a)) ^ d)⁻¹
    rw [mul_zero] at hdiv
    refine hdiv.congr fun n => ?_
    have hne : (Real.log (b / a)) ^ d ≠ 0 := pow_ne_zero d hc_pos.ne'
    field_simp
  have hpow_eq : ∀ n : ℕ, (a / b) ^ n = Real.exp (-Real.log (b / a) * (n : ℝ)) := by
    intro n
    rw [neg_mul, mul_comm (Real.log (b / a)), Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (div_pos hb ha), ← inv_pow, inv_div]
  have htend_full : Filter.Tendsto
      (fun n : ℕ => C * (n : ℝ) ^ d * (a / b) ^ n) Filter.atTop (nhds 0) := by
    have h := htend_exp.const_mul C
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [hpow_eq n]; ring
  have hev := (tendsto_order.mp htend_full).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [div_pow] at h1
  have hbn : 0 < b ^ n := pow_pos hb n
  have hmul : C * (n : ℝ) ^ d * (a ^ n / b ^ n) * b ^ n < 1 * b ^ n :=
    mul_lt_mul_of_pos_right h1 hbn
  have hsimpl : C * (n : ℝ) ^ d * (a ^ n / b ^ n) * b ^ n = C * (n : ℝ) ^ d * a ^ n := by
    field_simp [hbn.ne']
  linarith

/-- **Lemma 22 (paper form)**: For any $\epsilon \in (0, 0.4)$, the upper-bound expression at
$k_0 = \lfloor 0.6 n \rfloor$ is strictly smaller than the lower-bound expression at every
$k \in [\lceil (0.6 + \epsilon) n \rceil, n - 1]$ for sufficiently large $n$. -/
theorem lemma22_paper_form {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.4) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, k < n → (0.6 + ε) * (n : ℝ) ≤ (k : ℝ) →
      16 * (n : ℝ) ^ 3 * boundFun n (Nat.floor ((3 / 5 : ℝ) * (n : ℝ))) < boundFun n k := by
  set b : ℝ := gameFactor (3 / 5 + ε)
  have hb_gt : (4 / 5 : ℝ) < b := by
    simpa [b, lemma21G_eq_gameFactor] using lemma21_g_gt_four_fifths hε0 hε1
  set a : ℝ := (4 / 5 + b) / 2
  have ha_gt : (4 / 5 : ℝ) < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hcont : ContinuousAt gameFactor (3 / 5 : ℝ) :=
    continuousOn_gameFactor.continuousAt (Ico_mem_nhds (by norm_num) (by norm_num))
  have hlt_a : gameFactor (3 / 5 : ℝ) < a := by rw [gameFactor_three_fifths]; exact ha_gt
  have hev_a : ∀ᶠ x in nhds (3 / 5 : ℝ), gameFactor x < a := hcont.eventually (gt_mem_nhds hlt_a)
  rw [Metric.eventually_nhds_iff] at hev_a
  obtain ⟨η, hη_pos, hη⟩ := hev_a
  obtain ⟨N₁, hN₁⟩ := lemma22_asymptotic_comparison ha_pos hab 16 3
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / η)
  refine ⟨max (max N₁ N₂) 5, fun n hn k hkn hk_ge => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set k₀ : ℕ := Nat.floor ((3 / 5 : ℝ) * (n : ℝ))
  have hk₀_le : (k₀ : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hk₀_gt : (3 / 5 : ℝ) * (n : ℝ) - 1 < (k₀ : ℝ) := Nat.sub_one_lt_floor _
  have hk₀_lt_n : k₀ < n := by
    have : (k₀ : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hdist : dist ((k₀ : ℝ) / (n : ℝ)) (3 / 5 : ℝ) < η := by
    rw [Real.dist_eq, abs_lt]
    have h1n : 1 / (n : ℝ) < η := by
      have hN2_lt : 1 / η < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
      rw [div_lt_iff₀ hη_pos] at hN2_lt
      rw [div_lt_iff₀ hn_pos]; linarith
    constructor
    · have : (3 / 5 : ℝ) - 1 / (n : ℝ) < (k₀ : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ hn_pos]; field_simp; linarith
      linarith
    · have : (k₀ : ℝ) / (n : ℝ) ≤ 3 / 5 := by rw [div_le_iff₀ hn_pos]; linarith
      linarith
  have hg_k₀_lt : gameFactor ((k₀ : ℝ) / (n : ℝ)) < a := hη hdist
  have hg_k₀_nn : 0 ≤ gameFactor ((k₀ : ℝ) / (n : ℝ)) :=
    (gameFactor_pos (by positivity) ((div_lt_one hn_pos).mpr (by exact_mod_cast hk₀_lt_n))).le
  have hkn_ge : (3 / 5 : ℝ) + ε ≤ (k : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have : (3 / 5 : ℝ) + ε = 0.6 + ε := by norm_num
    linarith
  have hkn_lt1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hg_k_ge : b ≤ gameFactor ((k : ℝ) / (n : ℝ)) := by
    rcases eq_or_lt_of_le hkn_ge with heq | hlt
    · rw [← heq]
    · exact (gameFactor_strictMonoOn ⟨by linarith, by linarith⟩
        ⟨by linarith, hkn_lt1⟩ hlt).le
  calc
    16 * (n : ℝ) ^ 3 * boundFun n k₀
      = 16 * (n : ℝ) ^ 3 * (gameFactor ((k₀ : ℝ) / (n : ℝ))) ^ n := by
        rw [boundFun_eq_gameFactor_pow hk₀_lt_n]
    _ ≤ 16 * (n : ℝ) ^ 3 * a ^ n := by
        gcongr
    _ < b ^ n := hN₁ n hn1
    _ ≤ (gameFactor ((k : ℝ) / (n : ℝ))) ^ n := pow_le_pow_left₀ (by linarith) hg_k_ge n
    _ = boundFun n k := (boundFun_eq_gameFactor_pow hkn).symm

/-! ### Corollary 3: Optimal Strategy in the Indistinguishability Game -/

/-- Player 2's optimal payoff in the indistinguishability game when Player 1 selects `k`: the
supremum of `dist (marginal μ S) (marginal ν S)` over symmetric `(k - 1)`-wise indistinguishable
distributions `μ, ν` on `{0, 1}^n` and `k`-element subsets `S`. -/
@[expose] noncomputable def player2Payoff (n k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ μ ν : PMF (BitString n),
    IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (k - 1) μ ν ∧
    ∃ S : Finset (Fin n), S.card = k ∧ dist (marginal μ S) (marginal ν S) = v}

/-- Player 1's payoff in the indistinguishability game: `p₁(n, k) = 1 - p₂(n, k)`. -/
@[expose] noncomputable def player1Payoff (n k : ℕ) : ℝ :=
  1 - player2Payoff n k

/-- `k` is an optimal strategy for Player 1 in the indistinguishability game over $1 \le k < n$. -/
@[expose] def IsOptimalStrategy (n k : ℕ) : Prop :=
  1 ≤ k ∧ k < n ∧ ∀ k', 1 ≤ k' → k' < n → player1Payoff n k' ≤ player1Payoff n k

/-- For every `n ≥ 2`, there exists an optimal strategy `k` for Player 1 in the
indistinguishability game. -/
theorem exists_isOptimalStrategy {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, IsOptimalStrategy n k := by
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.Ico 1 n) (player1Payoff n)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
  rw [Finset.mem_Ico] at hk
  exact ⟨k, hk.1, hk.2, fun k' hk1 hkn => hkmax k' (Finset.mem_Ico.mpr ⟨hk1, hkn⟩)⟩

private lemma exists_subset_card {n k : ℕ} (hkn : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k := by
  refine ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), ?_⟩
  have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij; exact Fin.ext hij
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma player2Payoff_bddAbove {n k : ℕ} (hkn : k < n) :
    BddAbove {v : ℝ | ∃ μ ν : PMF (BitString n),
      IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (k - 1) μ ν ∧
      ∃ S : Finset (Fin n), S.card = k ∧ dist (marginal μ S) (marginal ν S) = v} := by
  refine ⟨16 * (n : ℝ) ^ 3 * boundFun n k, ?_⟩
  rintro v ⟨μ, ν, hμ, hν, hind, S, hS, rfl⟩
  exact theorem18_upper_bound hkn hμ hν hind S hS

theorem player2Payoff_le_upper {n k : ℕ} (hkn : k < n) :
    player2Payoff n k ≤ 16 * (n : ℝ) ^ 3 * boundFun n k := by
  obtain ⟨S, hS⟩ := exists_subset_card hkn.le
  have hne : {v : ℝ | ∃ μ ν : PMF (BitString n),
      IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (k - 1) μ ν ∧
      ∃ S : Finset (Fin n), S.card = k ∧ dist (marginal μ S) (marginal ν S) = v}.Nonempty := by
    refine ⟨0, PMF.pure (fun _ => false), PMF.pure (fun _ => false), ?_, ?_, ?_, S, hS, by simp⟩
    · intro x y hxy
      have h1 : (x = fun _ => false) ↔ (y = fun _ => false) := by
        have hw : ∀ z : BitString n, (z = fun _ => false) ↔ weight z = 0 := fun z => by
          constructor
          · rintro rfl; simp [weight]
          · intro hz
            rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
            funext i; cases hzi : z i
            · rfl
            · exact (hz (Finset.mem_univ i) hzi).elim
        rw [hw, hw, hxy]
      simp [PMF.pure_apply, h1]
    · intro x y hxy
      have h1 : (x = fun _ => false) ↔ (y = fun _ => false) := by
        have hw : ∀ z : BitString n, (z = fun _ => false) ↔ weight z = 0 := fun z => by
          constructor
          · rintro rfl; simp [weight]
          · intro hz
            rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
            funext i; cases hzi : z i
            · rfl
            · exact (hz (Finset.mem_univ i) hzi).elim
        rw [hw, hw, hxy]
      simp [PMF.pure_apply, h1]
    · intro T _; rfl
  refine csSup_le hne ?_
  rintro v ⟨μ, ν, hμ, hν, hind, T, hT, rfl⟩
  exact theorem18_upper_bound hkn hμ hν hind T hT

theorem boundFun_le_player2Payoff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    boundFun n k ≤ player2Payoff n k := by
  obtain ⟨μ, ν, hμ, hν, hind, hdist⟩ := theorem2_lower_bound_dist hk1 hkn
  obtain ⟨S, hS⟩ := exists_subset_card hkn.le
  refine (hdist S hS).trans ?_
  exact le_csSup (player2Payoff_bddAbove hkn) ⟨μ, ν, hμ, hν, hind, S, hS, rfl⟩

/-- **Corollary 3**: For every $\epsilon > 0$, there exists $N$ such that for all $n \ge N$,
every optimal strategy $k^*$ of Player 1 in the indistinguishability game satisfies
$|k^* - 0.6 n| \le \epsilon n$. -/
theorem corollary3_optimal_strategy {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k_opt : ℕ, IsOptimalStrategy n k_opt →
      |(k_opt : ℝ) - (3 / 5 : ℝ) * (n : ℝ)| ≤ ε * (n : ℝ) := by
  set δ : ℝ := min ε (1 / 5 : ℝ)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_fifth : δ ≤ 1 / 5 := min_le_right _ _
  set b : ℝ := min (gameFactor (3 / 5 - δ)) (gameFactor (3 / 5 + δ))
  have hb_gt : (4 / 5 : ℝ) < b := by
    refine lt_min ?_ ?_
    · rw [← gameFactor_three_fifths]
      exact gameFactor_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
    · rw [← gameFactor_three_fifths]
      exact gameFactor_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  set a : ℝ := (4 / 5 + b) / 2
  have ha_gt : (4 / 5 : ℝ) < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hcont : ContinuousAt gameFactor (3 / 5 : ℝ) :=
    continuousOn_gameFactor.continuousAt (Ico_mem_nhds (by norm_num) (by norm_num))
  have hlt_a : gameFactor (3 / 5 : ℝ) < a := by rw [gameFactor_three_fifths]; exact ha_gt
  have hev_a : ∀ᶠ x in nhds (3 / 5 : ℝ), gameFactor x < a := hcont.eventually (gt_mem_nhds hlt_a)
  rw [Metric.eventually_nhds_iff] at hev_a
  obtain ⟨η, hη_pos, hη⟩ := hev_a
  obtain ⟨N₁, hN₁⟩ := lemma22_asymptotic_comparison ha_pos hab 16 3
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / η)
  refine ⟨max (max N₁ N₂) 5, fun n hn k_opt hopt => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra hfar
  push Not at hfar
  set k₀ : ℕ := Nat.floor ((3 / 5 : ℝ) * (n : ℝ))
  have hk₀_le : (k₀ : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hk₀_gt : (3 / 5 : ℝ) * (n : ℝ) - 1 < (k₀ : ℝ) := Nat.sub_one_lt_floor _
  have hk₀_ge1 : 1 ≤ k₀ := by
    have : ((1 : ℕ) : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      push_cast; linarith
    exact Nat.le_floor this
  have hk₀_lt_n : k₀ < n := by
    have : (k₀ : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hdist : dist ((k₀ : ℝ) / (n : ℝ)) (3 / 5 : ℝ) < η := by
    rw [Real.dist_eq, abs_lt]
    have h1n : 1 / (n : ℝ) < η := by
      have hN2_lt : 1 / η < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
      rw [div_lt_iff₀ hη_pos] at hN2_lt
      rw [div_lt_iff₀ hn_pos]; linarith
    constructor
    · have : (3 / 5 : ℝ) - 1 / (n : ℝ) < (k₀ : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ hn_pos]; field_simp; linarith
      linarith
    · have : (k₀ : ℝ) / (n : ℝ) ≤ 3 / 5 := by rw [div_le_iff₀ hn_pos]; linarith
      linarith
  have hg_k₀_lt : gameFactor ((k₀ : ℝ) / (n : ℝ)) < a := hη hdist
  have hg_k₀_nn : 0 ≤ gameFactor ((k₀ : ℝ) / (n : ℝ)) :=
    (gameFactor_pos (by positivity) ((div_lt_one hn_pos).mpr (by exact_mod_cast hk₀_lt_n))).le
  have hp2_k₀ : player2Payoff n k₀ ≤ 16 * (n : ℝ) ^ 3 * a ^ n := by
    calc
      player2Payoff n k₀ ≤ 16 * (n : ℝ) ^ 3 * boundFun n k₀ := player2Payoff_le_upper hk₀_lt_n
      _ = 16 * (n : ℝ) ^ 3 * (gameFactor ((k₀ : ℝ) / (n : ℝ))) ^ n := by
          rw [boundFun_eq_gameFactor_pow hk₀_lt_n]
      _ ≤ 16 * (n : ℝ) ^ 3 * a ^ n := by gcongr
  have hratio_far : δ < |(k_opt : ℝ) / (n : ℝ) - 3 / 5| := by
    have h1 : ε < |(k_opt : ℝ) / (n : ℝ) - 3 / 5| := by
      have hdiv : (k_opt : ℝ) / (n : ℝ) - 3 / 5 =
          ((k_opt : ℝ) - (3 / 5 : ℝ) * (n : ℝ)) / (n : ℝ) := by field_simp
      rw [hdiv, abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos]
      exact hfar
    exact lt_of_le_of_lt hδ_le_ε h1
  have hopt_nn : 0 ≤ (k_opt : ℝ) / (n : ℝ) := by positivity
  have hopt_lt1 : (k_opt : ℝ) / (n : ℝ) < 1 :=
    (div_lt_one hn_pos).mpr (by exact_mod_cast hopt.2.1)
  have hg_opt_ge : b ≤ gameFactor ((k_opt : ℝ) / (n : ℝ)) := by
    rw [lt_abs] at hratio_far
    rcases hratio_far with hpos | hneg
    · have hgt : (3 / 5 : ℝ) + δ < (k_opt : ℝ) / (n : ℝ) := by linarith
      exact (min_le_right _ _).trans
        (gameFactor_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, hopt_lt1⟩ hgt).le
    · have hlt : (k_opt : ℝ) / (n : ℝ) < (3 / 5 : ℝ) - δ := by linarith
      exact (min_le_left _ _).trans
        (gameFactor_strictAntiOn ⟨hopt_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hlt).le
  have hp2_opt : b ^ n ≤ player2Payoff n k_opt := by
    calc
      b ^ n ≤ (gameFactor ((k_opt : ℝ) / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by linarith) hg_opt_ge n
      _ = boundFun n k_opt := (boundFun_eq_gameFactor_pow hopt.2.1).symm
      _ ≤ player2Payoff n k_opt := boundFun_le_player2Payoff hopt.1 hopt.2.1
  have hp2_lt : player2Payoff n k₀ < player2Payoff n k_opt :=
    lt_of_le_of_lt hp2_k₀ (lt_of_lt_of_le (hN₁ n hn1) hp2_opt)
  have hopt_le := hopt.2.2 k₀ hk₀_ge1 hk₀_lt_n
  simp only [player1Payoff] at hopt_le
  linarith

/-- Witness for `## Formalization Notes` (Corollary 3 at $k = 0$): for every $n \in \mathbb{N}$,
`player2Payoff n 0 = 0` and `player1Payoff n 0 = 1`, so permitting $k = 0$ makes $k = 0$ a trivial
maximizer of Player 1's payoff. Thus the game of Corollary 3 ranges over $1 \le k < n$. -/
theorem corollary3_k_zero_witness (n : ℕ) :
    player2Payoff n 0 = 0 ∧ player1Payoff n 0 = 1 := by
  have hset :
      {v : ℝ | ∃ μ ν : PMF (BitString n),
        IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (0 - 1) μ ν ∧
        ∃ S : Finset (Fin n), S.card = 0 ∧ dist (marginal μ S) (marginal ν S) = v} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, ν, _, _, _, S, hS, rfl⟩
      have hmar := isIndistinguishable_zero μ ν S (by omega)
      rw [hmar, dist_self]
    · rintro rfl
      refine ⟨PMF.pure (fun _ => false), PMF.pure (fun _ => false), ?_, ?_, ?_, ∅, rfl, by simp⟩
      · intro x y hxy
        have h1 : (x = fun _ => false) ↔ (y = fun _ => false) := by
          have hw : ∀ z : BitString n, (z = fun _ => false) ↔ weight z = 0 := fun z => by
            constructor
            · rintro rfl; simp [weight]
            · intro hz
              rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
              funext i; cases hzi : z i
              · rfl
              · exact (hz (Finset.mem_univ i) hzi).elim
          rw [hw, hw, hxy]
        simp [PMF.pure_apply, h1]
      · intro x y hxy
        have h1 : (x = fun _ => false) ↔ (y = fun _ => false) := by
          have hw : ∀ z : BitString n, (z = fun _ => false) ↔ weight z = 0 := fun z => by
            constructor
            · rintro rfl; simp [weight]
            · intro hz
              rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
              funext i; cases hzi : z i
              · rfl
              · exact (hz (Finset.mem_univ i) hzi).elim
          rw [hw, hw, hxy]
        simp [PMF.pure_apply, h1]
      · intro T _; rfl
  have hp2 : player2Payoff n 0 = 0 := by rw [player2Payoff, hset, csSup_singleton]
  exact ⟨hp2, by rw [player1Payoff, hp2, sub_zero]⟩

/-! ### Appendix D: Corollary 4 (Fourier Coefficient Bound) -/

/-- A function on `{0, 1}^n` whose Fourier coefficients depend only on subset cardinality is
symmetric (depends only on Hamming weight). -/
private lemma isSymmetricFun_of_fourierCoeff_symm {n : ℕ} {f : BitString n → ℝ}
    (hsym : ∀ S S' : Finset (Fin n), S.card = S'.card → fourierCoeff f S = fourierCoeff f S') :
    IsSymmetricFun f := by
  intro x y hxy
  obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_weight_eq hxy
  rw [← sum_fourierCoeff_mul_chi f (fun i => x (σ i)), ← sum_fourierCoeff_mul_chi f x]
  let eFinset : Finset (Fin n) ≃ Finset (Fin n) := Equiv.finsetCongr σ.symm
  refine Fintype.sum_equiv eFinset _ _ fun S => ?_
  have hcard : (eFinset S).card = S.card := by
    change (S.map σ.symm.toEmbedding).card = S.card
    exact Finset.card_map _
  have hfc : fourierCoeff f S = fourierCoeff f (eFinset S) := hsym S (eFinset S) hcard.symm
  have hchi : chi ℝ (eFinset S) (fun i => x (σ i)) = chi ℝ S x := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    change ∏ j ∈ S.map σ.symm.toEmbedding, signVal (x (σ j)) = ∏ i ∈ S, signVal (x i)
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [hfc, hchi]

/-- Helper: build a PMF on `BitString n` from nonnegative point masses summing to `1`. -/
private noncomputable def pmfOfWeights {n : ℕ} (w : BitString n → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : BitString n, w x = 1) : PMF (BitString n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), hsum, ENNReal.ofReal_one]

/-- Core Fourier bound for a symmetric function `f` with vanishing degree-`< k` Fourier
coefficients and total sum `∑ x, |f x| = M`: `|∑ x, f x * chi ℝ S x| ≤ M * 16 * n^3 * B(n, k)`. -/
private lemma abs_sum_mul_chi_le_of_fourier {n k : ℕ} (hkn : k < n)
    {f : BitString n → ℝ}
    (hsym : ∀ S S' : Finset (Fin n), S.card = S'.card → fourierCoeff f S = fourierCoeff f S')
    (hlow : ∀ S : Finset (Fin n), S.card ≤ k - 1 → fourierCoeff f S = 0)
    {M : ℝ} (hM_pos : 0 < M) (hL1 : ∑ x : BitString n, |f x| = M)
    (S : Finset (Fin n)) (hS : S.card = k) :
    |∑ x : BitString n, f x * chi ℝ S x| ≤ M * (16 * (n : ℝ) ^ 3 * boundFun n k) := by
  have hf_sym : IsSymmetricFun f := isSymmetricFun_of_fourierCoeff_symm hsym
  have hsum_zero : ∑ x : BitString n, f x = 0 := by
    have h0 := hlow ∅ (by simp)
    rw [fourierCoeff_eq_sum, div_eq_zero_iff] at h0
    have h2n : (2 : ℝ) ^ Fintype.card (Fin n) ≠ 0 := by positivity
    simpa [chi_empty] using h0.resolve_right h2n
  have hpos_sum : ∑ x : BitString n, (2 / M) * max (f x) 0 = 1 := by
    have hdecomp : ∀ x, max (f x) 0 = (|f x| + f x) / 2 := fun x => by
      rcases le_total (f x) 0 with hle | hge
      · rw [max_eq_right hle, abs_of_nonpos hle]; ring
      · rw [max_eq_left hge, abs_of_nonneg hge]; ring
    simp_rw [hdecomp]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hL1, hsum_zero, add_zero]
    field_simp [hM_pos.ne']
  have hneg_sum : ∑ x : BitString n, (2 / M) * max (-f x) 0 = 1 := by
    have hdecomp : ∀ x, max (-f x) 0 = (|f x| - f x) / 2 := fun x => by
      rcases le_total (f x) 0 with hle | hge
      · rw [max_eq_left (by linarith), abs_of_nonpos hle]; ring
      · rw [max_eq_right (by linarith), abs_of_nonneg hge]; ring
    simp_rw [hdecomp]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, hL1, hsum_zero, sub_zero]
    field_simp [hM_pos.ne']
  let μ := pmfOfWeights (fun x => (2 / M) * max (f x) 0)
    (fun x => mul_nonneg (by positivity) (le_max_right _ _)) hpos_sum
  let ν := pmfOfWeights (fun x => (2 / M) * max (-f x) 0)
    (fun x => mul_nonneg (by positivity) (le_max_right _ _)) hneg_sum
  have hμ_sym : IsSymmetricPMF μ := fun x y hxy => by
    simp only [μ, pmfOfWeights, PMF.ofFintype_apply, hf_sym x y hxy]
  have hν_sym : IsSymmetricPMF ν := fun x y hxy => by
    simp only [ν, pmfOfWeights, PMF.ofFintype_apply, hf_sym x y hxy]
  have hdiff_exp : ∀ g : BitString n → ℝ,
      pmfExpect μ g - pmfExpect ν g = (2 / M) * ∑ x : BitString n, f x * g x := by
    intro g
    simp only [pmfExpect_eq_sum, μ, ν, pmfOfWeights, PMF.ofFintype_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (le_max_right _ _)),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (le_max_right _ _))]
    have hsub : max (f x) 0 - max (-f x) 0 = f x := by
      rcases le_total (f x) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    calc
      (2 / M) * max (f x) 0 * g x - (2 / M) * max (-f x) 0 * g x
        = (2 / M) * ((max (f x) 0 - max (-f x) 0) * g x) := by ring
      _ = (2 / M) * (f x * g x) := by rw [hsub]
  -- Show `μ, ν` are `(k - 1)`-wise indistinguishable via Fourier expansion of `lowDegree (k - 1)`
  have hind : IsIndistinguishable (k - 1) μ ν := by
    rw [isIndistinguishable_iff_expect_lowDegree]
    intro p hp
    suffices h0 : pmfExpect μ p - pmfExpect ν p = 0 by linarith
    rw [hdiff_exp]
    have hchi_zero : ∀ T : Finset (Fin n), T.card ≤ k - 1 →
        ∑ x : BitString n, f x * chi ℝ T x = 0 := by
      intro T hT
      have h := hlow T hT
      rw [fourierCoeff_eq_sum, div_eq_zero_iff] at h
      exact h.resolve_right (by positivity)
    have hmon_zero : ∀ T : Finset (Fin n), T.card ≤ k - 1 →
        ∑ x : BitString n, f x * BitString.monomial ℝ T x = 0 := by
      intro T hT
      have hexp : ∀ x : BitString n,
          BitString.monomial ℝ T x =
            ∑ U ∈ T.powerset, ((1 / 2 : ℝ) ^ T.card * (-1 : ℝ) ^ U.card) * chi ℝ U x := by
        intro x
        have hbit : ∀ i : Fin n, bitVal ℝ (x i) = (1 - signVal (x i)) / 2 := fun i => by
          cases x i <;> simp [bitVal, signVal]
        have hprod : BitString.monomial ℝ T x =
            ∏ i ∈ T, ((-(1 / 2 : ℝ)) * signVal (x i) + (1 : ℝ) / 2) := by
          simp only [BitString.monomial]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hbit i]; ring
        rw [hprod, Finset.prod_add]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hUT : U ⊆ T := Finset.mem_powerset.mp hU
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          ← chi_eq_prod_signVal U x]
        have hsub : (T \ U).card + U.card = T.card := Finset.card_sdiff_add_card_eq_card hUT
        have hneg : (-(1 / 2 : ℝ)) ^ U.card = (-1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ U.card := by
          rw [← mul_pow]; ring_nf
        rw [hneg]
        calc
          (-1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ U.card * chi ℝ U x * (1 / 2 : ℝ) ^ (T \ U).card
            = (-1 : ℝ) ^ U.card * ((1 / 2 : ℝ) ^ (T \ U).card * (1 / 2 : ℝ) ^ U.card) *
                chi ℝ U x := by ring
          _ = (1 / 2 : ℝ) ^ T.card * (-1 : ℝ) ^ U.card * chi ℝ U x := by
                rw [← pow_add, hsub]; ring
      have hsum :
          ∑ x : BitString n, f x * BitString.monomial ℝ T x =
            ∑ U ∈ T.powerset, ((1 / 2 : ℝ) ^ T.card * (-1 : ℝ) ^ U.card) *
              ∑ x : BitString n, f x * chi ℝ U x := by
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hU_le : U.card ≤ k - 1 := (Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hT
      rw [hchi_zero U hU_le, mul_zero]
    have hp_zero : ∑ x : BitString n, f x * p x = 0 := by
      induction hp using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨T, hT, rfl⟩ := hg
        exact hmon_zero T hT
      | zero => simp
      | add g₁ g₂ _ _ h1 h2 =>
        change ∑ x : BitString n, f x * (g₁ x + g₂ x) = 0
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, h1, h2, add_zero]
      | smul c g _ hg =>
        change ∑ x : BitString n, f x * (c * g x) = 0
        have h : ∑ x : BitString n, f x * (c * g x) = c * ∑ x : BitString n, f x * g x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h, hg, mul_zero]
    rw [hp_zero, mul_zero]
  -- Relate `chi ℝ S` to the parity test on `S` and apply Theorem 18
  let TS : (S → Bool) → Bool := fun u => decide (Odd (weight u))
  have hchi_par : ∀ x : BitString n,
      chi ℝ S x = 1 - 2 * bitVal ℝ (TS (restrictBits S x)) := by
    intro x
    have hprod : chi ℝ S x = (-1 : ℝ) ^ weight (restrictBits S x) := by
      rw [chi_eq_prod_signVal]
      have h1 : ∏ i ∈ S, signVal (x i) = ∏ i : S, signVal (restrictBits S x i) :=
        (Finset.prod_coe_sort S (fun i => signVal (x i))).symm
      rw [h1]
      have hsplit :
          ∏ i : S, signVal (restrictBits S x i) =
            (∏ i ∈ Finset.univ.filter (fun i : S => restrictBits S x i = true),
              signVal (restrictBits S x i)) *
            (∏ i ∈ Finset.univ.filter (fun i : S => ¬ restrictBits S x i = true),
              signVal (restrictBits S x i)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : S => restrictBits S x i = true) _).symm
      rw [hsplit]
      have ht : ∏ i ∈ Finset.univ.filter (fun i : S => restrictBits S x i = true),
          signVal (restrictBits S x i) = (-1 : ℝ) ^ weight (restrictBits S x) := by
        have hcongr :
            ∏ i ∈ Finset.univ.filter (fun i : S => restrictBits S x i = true),
              signVal (restrictBits S x i) =
            ∏ _i ∈ Finset.univ.filter (fun i : S => restrictBits S x i = true), (-1 : ℝ) :=
          Finset.prod_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]; simp [signVal]
        rw [hcongr, Finset.prod_const]; rfl
      have hf : ∏ i ∈ Finset.univ.filter (fun i : S => ¬ restrictBits S x i = true),
          signVal (restrictBits S x i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hne : restrictBits S x i ≠ true := (Finset.mem_filter.mp hi).2
          cases h : restrictBits S x i <;> simp_all [signVal]
      rw [ht, hf, mul_one]
    rw [hprod]
    by_cases hodd : Odd (weight (restrictBits S x))
    · rw [hodd.neg_one_pow]; simp [TS, hodd, bitVal]; norm_num
    · have heven : Even (weight (restrictBits S x)) := Nat.not_odd_iff_even.mp hodd
      rw [heven.neg_one_pow]; simp [TS, hodd, bitVal]
  have hsum1 : ∀ ρ : PMF (BitString n), ∑ x : BitString n, (ρ x).toReal = 1 := fun ρ => by
    rw [← ENNReal.toReal_one, ← ρ.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ => ρ.apply_ne_top a]
  have hexp_par : ∀ ρ : PMF (BitString n),
      pmfExpect ρ (chi ℝ S) = 1 - 2 * pmfExpect (marginal ρ S) (fun u => bitVal ℝ (TS u)) := by
    intro ρ
    rw [marginal_eq_map, pmfExpect_map]
    simp only [pmfExpect_eq_sum, Function.comp, hchi_par]
    have h1 :
        ∑ x : BitString n, (ρ x).toReal * (1 - 2 * bitVal ℝ (TS (restrictBits S x))) =
          (∑ x : BitString n, (ρ x).toReal) -
          2 * ∑ x : BitString n, (ρ x).toReal * bitVal ℝ (TS (restrictBits S x)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hsum1 ρ]
  have hdiff_par :
      |(2 / M) * ∑ x : BitString n, f x * chi ℝ S x| =
        2 * boolAdvantage (marginal μ S) (marginal ν S) TS := by
    rw [← hdiff_exp (chi ℝ S), hexp_par μ, hexp_par ν, boolAdvantage_eq_abs_sub]
    have h1 :
        (1 - 2 * pmfExpect (marginal μ S) (fun u => bitVal ℝ (TS u))) -
        (1 - 2 * pmfExpect (marginal ν S) (fun u => bitVal ℝ (TS u))) =
        (-2) * (pmfExpect (marginal μ S) (fun u => bitVal ℝ (TS u)) -
          pmfExpect (marginal ν S) (fun u => bitVal ℝ (TS u))) := by ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hba_le : boolAdvantage (marginal μ S) (marginal ν S) TS ≤ 16 * (n : ℝ) ^ 3 * boundFun n k :=
    (boolAdvantage_le_dist _ _ TS).trans (theorem18_upper_bound hkn hμ_sym hν_sym hind S hS)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / M)] at hdiff_par
  have hle : (2 / M) * |∑ x : BitString n, f x * chi ℝ S x| ≤
      2 * (16 * (n : ℝ) ^ 3 * boundFun n k) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ M / 2)
  have hcancel1 : (M / 2) * ((2 / M) * |∑ x : BitString n, f x * chi ℝ S x|) =
      |∑ x : BitString n, f x * chi ℝ S x| := by field_simp [hM_pos.ne']
  have hcancel2 : (M / 2) * (2 * (16 * (n : ℝ) ^ 3 * boundFun n k)) =
      M * (16 * (n : ℝ) ^ 3 * boundFun n k) := by ring
  linarith

/-- **Corollary 4 (expectation-norm form)**: If $f : \{0, 1\}^n \to \mathbb{R}$ has symmetric
Fourier coefficients, vanishes on all subsets of size $\le k - 1$, and satisfies
$\mathbb{E}_{z}[|f(z)|] = 1$, then for every $S \subseteq [n]$ of size $k$ ($k < n$),
$$|\hat{f}(S)| \le 16 n^3 B(n, k).$$ -/
theorem corollary4_fourier_bound_expect_one {n k : ℕ} (hkn : k < n)
    {f : BitString n → ℝ}
    (hsym : ∀ S S' : Finset (Fin n), S.card = S'.card → fourierCoeff f S = fourierCoeff f S')
    (hlow : ∀ S : Finset (Fin n), S.card ≤ k - 1 → fourierCoeff f S = 0)
    (hL1 : (∑ x : BitString n, |f x|) / (2 : ℝ) ^ n = 1)
    (S : Finset (Fin n)) (hS : S.card = k) :
    |fourierCoeff f S| ≤ 16 * (n : ℝ) ^ 3 * boundFun n k := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_eq : ∑ x : BitString n, |f x| = (2 : ℝ) ^ n := by
    rwa [div_eq_one_iff_eq h2n_pos.ne'] at hL1
  have hcore := abs_sum_mul_chi_le_of_fourier hkn hsym hlow h2n_pos hsum_eq S hS
  rw [fourierCoeff_eq_sum, Fintype.card_fin, abs_div, abs_of_pos h2n_pos, div_le_iff₀ h2n_pos]
  linarith

/-- **Corollary 4 (sum-norm form, literal statement)**: If $f : \{0, 1\}^n \to \mathbb{R}$ has
symmetric Fourier coefficients, vanishes on all subsets of size $\le k - 1$, and satisfies
$\sum_{z} |f(z)| = 1$, then for every $S \subseteq [n]$ of size $k$ ($k < n$),
$$|\hat{f}(S)| \le 16 n^3 B(n, k)$$
(and in fact $|\hat{f}(S)| \le 2^{-n} \cdot 16 n^3 B(n, k)$). -/
theorem corollary4_fourier_bound {n k : ℕ} (hkn : k < n)
    {f : BitString n → ℝ}
    (hsym : ∀ S S' : Finset (Fin n), S.card = S'.card → fourierCoeff f S = fourierCoeff f S')
    (hlow : ∀ S : Finset (Fin n), S.card ≤ k - 1 → fourierCoeff f S = 0)
    (hL1 : ∑ x : BitString n, |f x| = 1)
    (S : Finset (Fin n)) (hS : S.card = k) :
    |fourierCoeff f S| ≤ 16 * (n : ℝ) ^ 3 * boundFun n k := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hcore := abs_sum_mul_chi_le_of_fourier hkn hsym hlow zero_lt_one hL1 S hS
  rw [fourierCoeff_eq_sum, Fintype.card_fin, abs_div, abs_of_pos h2n_pos, div_le_iff₀ h2n_pos]
  have hpos : 0 ≤ 16 * (n : ℝ) ^ 3 * boundFun n k := by
    have := boundFun_pos hkn; positivity
  nlinarith

end Papers.lipics_stacs_2022_59
