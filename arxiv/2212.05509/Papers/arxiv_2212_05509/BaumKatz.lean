module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryna Ilienko, Anastasiia Polishchuk, "On
   the convergence of Baum-Katz series for sums of linear 2-nd order autoregressive sequences of
   random variables", arXiv:2212.05509, https://arxiv.org/abs/2212.05509, DOI:
   https://doi.org/10.24144/2616-7700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import «Papers».arxiv_2212_05509.Moments

/-!
# Baum--Katz Series Convergence for Uniformly Bounded Weighted i.i.d. Sums

This module formalizes the truncation decomposition and Rosenthal-based tail summability argument
proving that for $0 < p < 2$, $r \ge p$, $\mathbb{E}|\theta|^r < \infty$ (with
$\mathbb{E}\theta = 0$ when $r \ge 1$), and uniformly bounded deterministic weights
$|w_{n,k}| \le L$, the Baum--Katz series $\sum_{n=1}^\infty n^{r/p - 2}
\mathbb{P}(|\sum_{k=1}^n w_{n,k} \theta_k| > \varepsilon n^{1/p})$ converges for every
$\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2212_05509.summable_baum_katz_weighted_iid`

## Source correspondence

- `IlienkoPolishchuk2022.tex` (`arXiv:2212.05509`, Section
  `Proof`, equation `\eqref{BKseries}`, lines 256–310):
  - Reduction of uniformly bounded weighted i.i.d. sums to Baum--Katz series convergence:
    `summable_baum_katz_weighted_iid`.
-/

public section

namespace Papers.arxiv_2212_05509

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

private lemma rpow_abs_add_le_bk {x y r : ℝ} (hr : 1 ≤ r) :
    |x + y| ^ r ≤ 2 ^ r * (|x| ^ r + |y| ^ r) := by
  have h1 : |x + y| ≤ 2 * max |x| |y| := by
    linarith [abs_add_le x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have h2 : (max |x| |y|) ^ r ≤ |x| ^ r + |y| ^ r := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg y) r]
  calc |x + y| ^ r ≤ (2 * max |x| |y|) ^ r := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ = 2 ^ r * (max |x| |y|) ^ r := Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg x))
    _ ≤ 2 ^ r * (|x| ^ r + |y| ^ r) := by gcongr

private lemma memLp_of_integrable_abs_rpow_bk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {r : ℝ} (hr0 : 0 < r)
    (hint : Integrable (fun ω ↦ |f ω| ^ r) P) : MemLp f (ENNReal.ofReal r) P := by
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp [hr0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le, lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le],
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  · exact ENNReal.ofReal_lt_top
  · exact hf.aestronglyMeasurable

private lemma integrable_abs_rpow_and_eLpNorm_rpow_bk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {r : ℝ} (hr0 : 0 < r)
    (hLp : MemLp f (ENNReal.ofReal r) P) :
    Integrable (fun ω ↦ |f ω| ^ r) P ∧
      (eLpNorm f (ENNReal.ofReal r) P) ^ r = ENNReal.ofReal (∫ ω, |f ω| ^ r ∂P) := by
  have hint : Integrable (fun ω ↦ |f ω| ^ r) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hLp.integrable_norm_rpow (by simp [hr0]) ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  rw [eLpNorm_eq_eLpNorm' (by simp [hr0]) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]

private noncomputable def trunc (a x : ℝ) : ℝ := (Set.Icc (-a) a).indicator id x

private lemma measurable_trunc (a : ℝ) : Measurable (trunc a) :=
  measurable_id.indicator measurableSet_Icc

private lemma trunc_eq_self_of_abs_le {a x : ℝ} (h : |x| ≤ a) : trunc a x = x :=
  Set.indicator_of_mem (abs_le.mp h) id

private lemma trunc_eq_zero_of_lt_abs {a x : ℝ} (h : a < |x|) : trunc a x = 0 :=
  Set.indicator_of_notMem (fun hx ↦ h.not_ge (abs_le.mpr hx)) id

private lemma abs_trunc_le {a x : ℝ} (ha : 0 ≤ a) : |trunc a x| ≤ a := by
  by_cases hx : |x| ≤ a
  · rwa [trunc_eq_self_of_abs_le hx]
  · rw [trunc_eq_zero_of_lt_abs (lt_of_not_ge hx), abs_zero]; exact ha

private lemma abs_trunc_le_abs (a x : ℝ) : |trunc a x| ≤ |x| := by
  by_cases hx : |x| ≤ a
  · rw [trunc_eq_self_of_abs_le hx]
  · rw [trunc_eq_zero_of_lt_abs (lt_of_not_ge hx), abs_zero]; exact abs_nonneg x

private lemma integrable_abs_trunc_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {θ : Ω → ℝ} (hθ : Measurable θ) (a q : ℝ) (hq0 : 0 < q) :
    Integrable (fun ω ↦ |trunc a (θ ω)| ^ q) P := by
  by_cases ha : 0 ≤ a
  · refine (integrable_const (a ^ q)).mono'
      (((measurable_trunc a).comp hθ).norm.pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_trunc_le ha) hq0.le
  · push Not at ha
    have h0 : (fun ω ↦ |trunc a (θ ω)| ^ q) = 0 := by
      ext ω; rw [trunc_eq_zero_of_lt_abs (ha.trans_le (abs_nonneg _)), abs_zero,
        Real.zero_rpow hq0.ne']; rfl
    rw [h0]; exact integrable_zero _ _ _

private lemma tendsto_nat_mul_trunc_mean_div_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p r : ℝ} (hp0 : 0 < p) (hpr : p ≤ r)
    {θ : Ω → ℝ} (hθ : Measurable θ) (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P)
    (h_mean : 1 ≤ r → ∫ ω, θ ω ∂P = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * |∫ ω, trunc ((n : ℝ) ^ (1 / p)) (θ ω) ∂P| /
      (n : ℝ) ^ (1 / p)) atTop (𝓝 0) := by
  have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
  have hna_eq : ∀ {n : ℕ}, 0 < n → (n : ℝ) / (n : ℝ) ^ (1 / p) = ((n : ℝ) ^ (1 / p)) ^ (p - 1) :=
    fun {n} hn ↦ by
      have ha_pos : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have hn_eq : (n : ℝ) = ((n : ℝ) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
      conv_lhs => arg 1; rw [hn_eq]
      rw [← Real.rpow_sub_one ha_pos.ne']
  have hdom_gen : ∀ (f : ℕ → Ω → ℝ), (∀ n, Measurable (f n)) →
      (∀ n ω, 0 < n → |f n ω| ≤ |θ ω| ^ r) → (∀ ω, f 0 ω = 0) →
      (∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 0)) →
      Tendsto (fun n : ℕ ↦ |∫ ω, f n ω ∂P|) atTop (𝓝 0) := by
    intro f hf_m hf_dom hf_zero hf_lim
    have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, f n ω ∂P) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := P)]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |θ ω| ^ r)
        (fun n ↦ (hf_m n).aestronglyMeasurable) h_mom (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall hf_lim)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hf_zero, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) r
      · rw [Real.norm_eq_abs]; exact hf_dom n ω hn
    simpa only [Real.norm_eq_abs, norm_zero] using hlim.norm
  by_cases hr1 : 1 ≤ r
  · have hθ_int : Integrable θ P := (memLp_of_integrable_abs_rpow_bk hθ hr0 h_mom).integrable
      (by simpa using ENNReal.ofReal_le_ofReal hr1)
    let f : ℕ → Ω → ℝ := fun n ω ↦
      ((n : ℝ) / (n : ℝ) ^ (1 / p)) * (trunc ((n : ℝ) ^ (1 / p)) (θ ω) - θ ω)
    refine (hdom_gen f (fun n ↦ measurable_const.mul (((measurable_trunc _).comp hθ).sub hθ))
      (fun n ω hn ↦ by
        set a : ℝ := (n : ℝ) ^ (1 / p)
        have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
        have ha_pos : 0 < a := by linarith
        dsimp only [f]; by_cases hx : |θ ω| ≤ a
        · rw [trunc_eq_self_of_abs_le hx, sub_self, mul_zero, abs_zero]
          exact Real.rpow_nonneg (abs_nonneg _) r
        · push Not at hx
          have h1 : a ^ (p - 1) ≤ |θ ω| ^ (r - 1) :=
            (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)).trans
              (Real.rpow_le_rpow ha_pos.le hx.le (by linarith))
          have h2 : |θ ω| ^ (r - 1) * |θ ω| = |θ ω| ^ r := by
            rw [← Real.rpow_add_one (lt_trans ha_pos hx).ne']; congr 1; ring
          rw [trunc_eq_zero_of_lt_abs hx, zero_sub, abs_mul, abs_neg,
            abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ha_pos.le), hna_eq hn]
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq h2)
      (fun ω ↦ by dsimp only [f]; simp)
      (fun ω ↦ by
        have h_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / p)) atTop atTop :=
          (tendsto_rpow_atTop (by positivity : 0 < 1 / p)).comp tendsto_natCast_atTop_atTop
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [h_atTop.eventually_ge_atTop |θ ω|] with n hn
        dsimp only [f]; rw [trunc_eq_self_of_abs_le hn, sub_self, mul_zero])).congr fun n ↦ ?_
    have heq_int : ∫ ω, f n ω ∂P =
        ((n : ℝ) / (n : ℝ) ^ (1 / p)) * ∫ ω, trunc ((n : ℝ) ^ (1 / p)) (θ ω) ∂P := by
      dsimp only [f]
      have htr_int : Integrable (fun ω ↦ trunc ((n : ℝ) ^ (1 / p)) (θ ω)) P :=
        (integrable_const _).mono' ((measurable_trunc _).comp hθ).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_trunc_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      rw [integral_const_mul, integral_sub htr_int hθ_int, h_mean hr1, sub_zero]
    rw [heq_int, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)), div_mul_eq_mul_div]
  · push Not at hr1
    let g : ℕ → Ω → ℝ := fun n ω ↦
      ((n : ℝ) / (n : ℝ) ^ (1 / p)) * trunc ((n : ℝ) ^ (1 / p)) (θ ω)
    refine (hdom_gen g (fun n ↦ measurable_const.mul ((measurable_trunc _).comp hθ))
      (fun n ω hn ↦ by
        set a : ℝ := (n : ℝ) ^ (1 / p)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
        have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ha_pos.le), hna_eq hn]
        by_cases hx : |θ ω| ≤ a
        · rcases eq_or_lt_of_le (abs_nonneg (θ ω)) with h0 | hθ_pos
          · rw [trunc_eq_self_of_abs_le hx, ← h0, mul_zero]
            exact Real.rpow_nonneg le_rfl r
          · have h1 : a ^ (p - 1) ≤ |θ ω| ^ (r - 1) :=
              (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)).trans
                (Real.rpow_le_rpow_of_nonpos hθ_pos hx (by linarith))
            have h2 : |θ ω| ^ (r - 1) * |θ ω| = |θ ω| ^ r := by
              rw [← Real.rpow_add_one hθ_pos.ne']; congr 1; ring
            rw [trunc_eq_self_of_abs_le hx]
            exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq h2
        · push Not at hx
          rw [trunc_eq_zero_of_lt_abs hx, abs_zero, mul_zero]
          exact Real.rpow_nonneg (abs_nonneg _) r)
      (fun ω ↦ by dsimp only [g]; simp)
      (fun ω ↦ by
        have h1p : 1 < 1 / p := (one_lt_div hp0).mpr (by linarith)
        have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / p) * |θ ω|) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - 1 / p))).comp
            tendsto_natCast_atTop_atTop).mul_const |θ ω|
        refine squeeze_zero_norm (fun n ↦ ?_) hlim0
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · dsimp only [g]; rw [Nat.cast_zero, zero_div, zero_mul, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg le_rfl _) (abs_nonneg _)
        · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          dsimp only [g]; rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg hn_pos.le (Real.rpow_nonneg hn_pos.le _)),
            ← Real.rpow_one_sub' hn_pos.le (by linarith : 1 - 1 / p ≠ 0)]
          exact mul_le_mul_of_nonneg_left (abs_trunc_le_abs _ _)
            (Real.rpow_nonneg hn_pos.le _))).congr
      fun n ↦ ?_
    dsimp only [g]; rw [integral_const_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)), div_mul_eq_mul_div]

private lemma summable_tail_rpow_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p r : ℝ} (hp0 : 0 < p) (hpr : p ≤ r)
    {θ : Ω → ℝ} (hθ : Measurable θ) (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ (r / p - 1) * P.real {ω | (n : ℝ) ^ (1 / p) < |θ ω|} := by
  have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
  have hα : 0 ≤ r / p - 1 := by have := (one_le_div hp0).mpr hpr; linarith
  let f : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
    {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) (θ ω))
  have hdet : ∀ x : ℝ, 0 ≤ x → ∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
      {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) x) ≤
      ENNReal.ofReal (x ^ r) := by
    intro x hx; by_cases hx1 : x ≤ 1
    · have h0 : ∀ m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
          {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
        fun m ↦ by
          have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / p) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by positivity)
          rw [Set.indicator_of_notMem (by simp only [mem_ofPred_eq, abs_of_nonneg hx]; linarith),
            mul_zero, ENNReal.ofReal_zero]
      simp only [h0, tsum_zero, zero_le]
    · push Not at hx1; let M : ℕ := ⌊x ^ p⌋₊
      have hM_le : (M : ℝ) ≤ x ^ p := Nat.floor_le (Real.rpow_nonneg hx p)
      have hsupp : ∀ m ∉ Finset.range M, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
          {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) x) = 0 := by
        intro m hm; rw [Finset.mem_range, not_lt] at hm
        have hnot : x ∉ {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|} := by
          simp only [mem_ofPred_eq, abs_of_nonneg hx, not_lt]; by_contra hlt; push Not at hlt
          have hnp : ((m + 1 : ℕ) : ℝ) < x ^ p := by
            have := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt hp0
            rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne',
              Real.rpow_one] at this
          have hfl : ((m + 1 : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by
            calc ((m + 1 : ℕ) : ℝ) < x ^ p := hnp
              _ < (M : ℝ) + 1 := Nat.lt_floor_add_one (x ^ p)
              _ = ((M + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]
          have := Nat.cast_lt.mp hfl; omega
        rw [Set.indicator_of_notMem hnot, mul_zero, ENNReal.ofReal_zero]
      rw [tsum_eq_sum hsupp]
      calc ∑ m ∈ Finset.range M, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
            {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) x)
          ≤ ∑ _m ∈ Finset.range M, ENNReal.ofReal ((M : ℝ) ^ (r / p - 1)) :=
            Finset.sum_le_sum fun m hm ↦ ENNReal.ofReal_le_ofReal (by
              have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
                exact_mod_cast (by have := Finset.mem_range.mp hm; omega : m + 1 ≤ M)
              by_cases hmem : x ∈ {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}
              · rw [Set.indicator_of_mem hmem, mul_one]
                exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le hα
              · rw [Set.indicator_of_notMem hmem, mul_zero]
                exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ENNReal.ofReal ((M : ℝ) * (M : ℝ) ^ (r / p - 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (x ^ r) := ENNReal.ofReal_le_ofReal (by
            rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
            · simp [hM0, Real.rpow_nonneg hx r]
            · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_pos)
              have hM_pow : (M : ℝ) * (M : ℝ) ^ (r / p - 1) = (M : ℝ) ^ (r / p) := by
                rw [mul_comm, ← Real.rpow_add_one hM_ne]; congr 1; ring
              rw [hM_pow]
              exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by positivity)).trans_eq
                (by rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hp0.ne']))
  have htsum_lt : ∑' m : ℕ, ∫⁻ ω, f m ω ∂P < ⊤ := by
    rw [← lintegral_tsum]
    · refine (lintegral_mono (g := fun ω ↦ ENNReal.ofReal (|θ ω| ^ r)) fun ω ↦ ?_).trans_lt ?_
      · have h1 : ∀ m, f m ω = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
            {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) |θ ω|) :=
          fun m ↦ by dsimp only [f]; congr 2; simp only [Set.indicator, Set.mem_ofPred_eq, abs_abs]
        simp_rw [h1]; exact hdet |θ ω| (abs_nonneg _)
      · rw [← ofReal_integral_eq_lintegral_ofReal h_mom
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
        exact ENNReal.ofReal_lt_top
    · exact fun m ↦ (ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_const.indicator (measurableSet_lt measurable_const measurable_id.norm)).comp
          hθ))).aemeasurable
  refine (summable_nat_add_iff 1).mp ((ENNReal.summable_toReal htsum_lt.ne).congr fun m ↦ ?_)
  have hset : MeasurableSet {ω | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |θ ω|} :=
    measurableSet_lt measurable_const hθ.norm
  have hind_eq : ∀ ω, ((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
      {y : ℝ | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |y|}.indicator (fun _ ↦ (1 : ℝ)) (θ ω) =
      ((m + 1 : ℕ) : ℝ) ^ (r / p - 1) *
        {ω' | ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |θ ω'|}.indicator (fun _ ↦ (1 : ℝ)) ω :=
    fun ω ↦ by simp [Set.indicator]
  dsimp only [f]; simp_rw [hind_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (((integrable_const (1 : ℝ)).indicator
    hset).const_mul _) (Eventually.of_forall fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)),
    integral_const_mul, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real]

private lemma summable_trunc_moment_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p r q : ℝ} (hp0 : 0 < p) (hpr : p ≤ r) (hrq : r < q)
    {θ : Ω → ℝ} (hθ : Measurable θ) (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P) :
    Summable fun n : ℕ ↦
      (n : ℝ) ^ (r / p - 1 - q / p) * ∫ ω, |trunc ((n : ℝ) ^ (1 / p)) (θ ω)| ^ q ∂P := by
  have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
  have hq0 : 0 < q := lt_trans hr0 hrq
  have hexp_lt : r / p - 1 - q / p < -1 := by
    have hneg : (r - q) / p < 0 := div_neg_of_neg_of_pos (by linarith) hp0
    rw [sub_div] at hneg; linarith
  let C : ℝ := 1 + p / (q - r)
  have hC_pos : 0 < C := by positivity
  let f : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
    |trunc (((m + 1 : ℕ) : ℝ) ^ (1 / p)) (θ ω)| ^ q)
  have hdet : ∀ x : ℝ, 0 ≤ x → ∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
      |trunc (((m + 1 : ℕ) : ℝ) ^ (1 / p)) x| ^ q) ≤ ENNReal.ofReal (C * x ^ r) := by
    intro x hx; rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have h0 : ∀ m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
          |trunc (((m + 1 : ℕ) : ℝ) ^ (1 / p)) 0| ^ q) = 0 := fun m ↦ by
        have hle := abs_trunc_le_abs (((m + 1 : ℕ) : ℝ) ^ (1 / p)) 0; rw [abs_zero] at hle
        rw [le_antisymm hle (abs_nonneg _), Real.zero_rpow hq0.ne', mul_zero, ENNReal.ofReal_zero]
      simp only [h0, tsum_zero, zero_le]
    · let N0 : ℕ := max 1 ⌈x ^ p⌉₊
      have hN0_1 : 1 ≤ N0 := le_max_left 1 _
      have hterm_le : ∀ m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
          |trunc (((m + 1 : ℕ) : ℝ) ^ (1 / p)) x| ^ q) ≤
          if N0 ≤ m + 1 then ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) * x ^ q)
          else 0 := fun m ↦ by
        split_ifs with hn
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) ((abs_trunc_le_abs _ x).trans_eq (abs_of_pos hx_pos))
              hq0.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        · push Not at hn
          have hlt_n : ((m + 1 : ℕ) : ℝ) < x ^ p := by
            rcases lt_max_iff.mp hn with h1 | h2
            · omega
            · exact Nat.lt_ceil.mp h2
          have hlt_a : ((m + 1 : ℕ) : ℝ) ^ (1 / p) < |x| := by
            rw [abs_of_pos hx_pos]
            have := Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt_n (by positivity : 0 < 1 / p)
            rwa [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at this
          rw [trunc_eq_zero_of_lt_abs hlt_a, abs_zero, Real.zero_rpow hq0.ne', mul_zero,
            ENNReal.ofReal_zero]
      have hdec : ∀ k : ℕ, ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p)) ≤
          if k = 0 then ENNReal.ofReal ((N0 : ℝ) ^ (r / p - 1 - q / p))
          else ∫⁻ t in Set.Ioc (((k - 1 + N0 : ℕ) : ℝ)) (((k + N0 : ℕ) : ℝ)),
            ENNReal.ofReal (t ^ (r / p - 1 - q / p)) := fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk
        · simp
        · simp only [hk, ↓reduceIte]
          have ht0 : (0 : ℝ) < ((k - 1 + N0 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < k - 1 + N0)
          calc ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p))
              = ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p)) *
                  volume (Set.Ioc (((k - 1 + N0 : ℕ) : ℝ)) (((k + N0 : ℕ) : ℝ))) := by
                have hsub1 : ((k + N0 : ℕ) : ℝ) - ((k - 1 + N0 : ℕ) : ℝ) = 1 := by
                  have : k + N0 = (k - 1 + N0) + 1 := by omega
                  rw [this, Nat.cast_add, Nat.cast_one]; ring
                rw [Real.volume_Ioc, hsub1, ENNReal.ofReal_one, mul_one]
            _ ≤ ∫⁻ t in Set.Ioc (((k - 1 + N0 : ℕ) : ℝ)) (((k + N0 : ℕ) : ℝ)),
                  ENNReal.ofReal (t ^ (r / p - 1 - q / p)) := by
                rw [← setLIntegral_const]
                exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
                  (Real.rpow_le_rpow_of_nonpos (ht0.trans ht.1) ht.2 (by linarith))
      have hunion : (⋃ k : ℕ, Set.Ioc (((k + N0 : ℕ) : ℝ)) (((k + 1 + N0 : ℕ) : ℝ))) =
          Set.Ioi (N0 : ℝ) := by
        ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
        refine ⟨fun ⟨k, h1, _⟩ ↦ lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left N0 k) h1,
          fun ht ↦ ?_⟩
        have hceil1 : 1 ≤ ⌈t - (N0 : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
        refine ⟨⌈t - (N0 : ℝ)⌉₊ - 1, ?_, ?_⟩
        · have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ t - (N0 : ℝ))
          rw [Nat.cast_add, Nat.cast_sub hceil1, Nat.cast_one]; linarith
        · have hle := Nat.le_ceil (t - (N0 : ℝ))
          have hk1 : ⌈t - (N0 : ℝ)⌉₊ - 1 + 1 = ⌈t - (N0 : ℝ)⌉₊ := by omega
          rw [Nat.cast_add, hk1]; linarith
      have hdisj : Pairwise fun i j : ℕ ↦
          Disjoint (Set.Ioc (((i + N0 : ℕ) : ℝ)) (((i + 1 + N0 : ℕ) : ℝ)))
            (Set.Ioc (((j + N0 : ℕ) : ℝ)) (((j + 1 + N0 : ℕ) : ℝ))) := by
        intro i j hij; rw [Set.disjoint_left]; intro t hi hj
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have : ((i + 1 + N0 : ℕ) : ℝ) ≤ ((j + N0 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith [hi.2, hj.1]
        · exact hij rfl
        · have : ((j + 1 + N0 : ℕ) : ℝ) ≤ ((i + N0 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith [hj.2, hi.1]
      have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
      have hval_Ioi : ∫ t : ℝ in Set.Ioi (N0 : ℝ), t ^ (r / p - 1 - q / p) =
          (p / (q - r)) * (N0 : ℝ) ^ ((r - q) / p) := by
        rw [integral_Ioi_rpow_of_lt hexp_lt hN0_pos]
        have hden : r / p - 1 - q / p + 1 = -((q - r) / p) := by ring
        rw [hden, neg_div_neg_eq, div_div_eq_mul_div]; ring
      have htail_sum : ∑' k : ℕ, ∫⁻ t in Set.Ioc (((k + N0 : ℕ) : ℝ)) (((k + 1 + N0 : ℕ) : ℝ)),
            ENNReal.ofReal (t ^ (r / p - 1 - q / p)) =
          ENNReal.ofReal ((p / (q - r)) * (N0 : ℝ) ^ ((r - q) / p)) := by
        rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj, hunion,
          ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp_lt hN0_pos)
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
              Real.rpow_nonneg (le_of_lt (hN0_pos.trans ht)) _),
          hval_Ioi]
      have hshift_eq : ∑' k : ℕ, (if k = 0 then ENNReal.ofReal ((N0 : ℝ) ^ (r / p - 1 - q / p))
            else ∫⁻ t in Set.Ioc (((k - 1 + N0 : ℕ) : ℝ)) (((k + N0 : ℕ) : ℝ)),
              ENNReal.ofReal (t ^ (r / p - 1 - q / p))) =
          ENNReal.ofReal ((N0 : ℝ) ^ (r / p - 1 - q / p)) +
            ENNReal.ofReal ((p / (q - r)) * (N0 : ℝ) ^ ((r - q) / p)) := by
        rw [tsum_eq_add_tsum_ite 0]; simp only [↓reduceIte]; congr 1
        rw [← (add_left_injective 1).tsum_eq (fun k hk ↦ by
          simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hk
          exact ⟨k - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.1)⟩), ← htail_sum]
        refine tsum_congr fun k ↦ ?_
        simp
      have hN0_rq : (N0 : ℝ) ^ ((r - q) / p) ≤ x ^ (r - q) :=
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx_pos p)
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le)).trans_eq
          (by rw [← Real.rpow_mul hx_pos.le, mul_div_cancel₀ _ hp0.ne'])
      have hexp_le : r / p - 1 - q / p ≤ (r - q) / p := by rw [sub_div]; linarith
      have hsum_Ioi : ∑' k : ℕ, ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p)) ≤
          ENNReal.ofReal (C * x ^ (r - q)) :=
        ((tsum_le_tsum hdec).trans_eq hshift_eq).trans
          ((add_le_add (ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast hN0_1) hexp_le).trans hN0_rq))
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN0_rq (by positivity)))).trans_eq
            (by rw [← ENNReal.ofReal_add (Real.rpow_nonneg hx_pos.le _)
                  (mul_nonneg (by positivity) (Real.rpow_nonneg hx_pos.le _))]
                congr 1; dsimp only [C]; ring))
      have hshift_m : ∑' m : ℕ, (if N0 ≤ m + 1 then
            ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) * x ^ q) else 0) =
          ∑' k : ℕ, ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p) * x ^ q) := by
        rw [← (add_left_injective (N0 - 1)).tsum_eq (fun m hm ↦ by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
          have hN0_le : N0 ≤ m + 1 := hm.1
          exact ⟨m - (N0 - 1), Nat.sub_add_cancel (by have := hN0_1; omega)⟩)]
        refine tsum_congr fun k ↦ ?_
        have hk_eq : k + (N0 - 1) + 1 = k + N0 := by omega
        simp [hk_eq]
      calc ∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
            |trunc (((m + 1 : ℕ) : ℝ) ^ (1 / p)) x| ^ q)
          ≤ ∑' k : ℕ, ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p) * x ^ q) :=
            (tsum_le_tsum hterm_le).trans_eq hshift_m
        _ = (∑' k : ℕ, ENNReal.ofReal (((k + N0 : ℕ) : ℝ) ^ (r / p - 1 - q / p))) *
              ENNReal.ofReal (x ^ q) := by
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun k ↦ by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        _ ≤ ENNReal.ofReal (C * x ^ r) :=
            (mul_le_mul_of_nonneg_right hsum_Ioi bot_le).trans_eq (by
              rw [← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hx_pos.le _))]
              congr 1; calc C * x ^ (r - q) * x ^ q = C * (x ^ (r - q) * x ^ q) := by ring
                _ = C * x ^ r := by rw [← Real.rpow_add hx_pos]; ring)
  have htsum_lt : ∑' m : ℕ, ∫⁻ ω, f m ω ∂P < ⊤ := by
    rw [← lintegral_tsum]
    · refine (lintegral_mono (g := fun ω ↦ ENNReal.ofReal (C * |θ ω| ^ r)) fun ω ↦ ?_).trans_lt ?_
      · have h1 : ∀ m, f m ω = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
            abs (trunc (((m + 1 : ℕ) : ℝ) ^ (1 / p)) |θ ω|) ^ q) := fun m ↦ by
          dsimp only [f]; congr 2
          by_cases hx : |θ ω| ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / p)
          · rw [trunc_eq_self_of_abs_le hx, trunc_eq_self_of_abs_le (by simpa using hx), abs_abs]
          · push Not at hx
            rw [trunc_eq_zero_of_lt_abs hx, trunc_eq_zero_of_lt_abs (by simpa using hx)]
        simp_rw [h1]; exact hdet |θ ω| (abs_nonneg _)
      · rw [← ofReal_integral_eq_lintegral_ofReal (h_mom.const_mul C)
          (Eventually.of_forall fun _ ↦ mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) r))]
        exact ENNReal.ofReal_lt_top
    · exact fun m ↦ (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((measurable_trunc _).comp hθ).norm.pow_const q))).aemeasurable
  refine (summable_nat_add_iff 1).mp ((ENNReal.summable_toReal htsum_lt.ne).congr fun m ↦ ?_)
  dsimp only [f]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_abs_trunc_rpow hθ _ q hq0).const_mul _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) q)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) q)),
    integral_const_mul]

private lemma rosenthal_centered_trunc_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p L ε q : ℝ} (hL_pos : 0 < L)
    (hε : 0 < ε) (hq : 2 ≤ q) {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ}
    (hθ : Measurable θ) (hθSeq : ∀ k, Measurable (θSeq k)) (hind : iIndepFun θSeq P)
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    {w : ℕ → ℕ → ℝ} (hw : ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ n → |w n k| ≤ L)
    (n : ℕ) (hn1 : 1 ≤ n) :
    P.real {ω | (ε / 2) * (n : ℝ) ^ (1 / p) <
      |∑ k ∈ Finset.Icc 1 n, w n k * (trunc ((n : ℝ) ^ (1 / p)) (θSeq k ω) -
        ∫ ω', trunc ((n : ℝ) ^ (1 / p)) (θ ω') ∂P)|} ≤
      (rosenthalExplicitConst * rosenthalOrderScale q / (ε / 2)) ^ q *
        (2 ^ (3 * q / 2 + 1) * L ^ q) *
        (((n : ℝ) ^ (q / 2 - q / p)) *
          (∫ ω', |trunc ((n : ℝ) ^ (1 / p)) (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2) +
          (n : ℝ) ^ (1 - q / p) * ∫ ω', |trunc ((n : ℝ) ^ (1 / p)) (θ ω')| ^ q ∂P) := by
  have hq0 : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set a : ℝ := (n : ℝ) ^ (1 / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  set μ' : ℝ := ∫ ω', trunc a (θ ω') ∂P
  let s : Finset ℕ := Finset.Icc 1 n
  let w' : ℕ → ℝ := fun k ↦ if k ∈ s then w n k else 0
  have hw' : ∀ k, |w' k| ≤ L := fun k ↦ by
    dsimp only [w']; split_ifs with hk
    · have hm := Finset.mem_Icc.mp hk; exact hw n k hn1 hm.1 hm.2
    · rw [abs_zero]; exact hL_pos.le
  let Y : ℕ → Ω → ℝ := fun k ω ↦ w' k * (trunc a (θSeq k ω) - μ')
  have hsum_Y : ∀ ω, ∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ') = ∑ k ∈ s, Y k ω :=
    fun ω ↦ Finset.sum_congr rfl fun k hk ↦ by simp [Y, w', hk]
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    measurable_const.mul (((measurable_trunc a).comp (hθSeq k)).sub measurable_const)
  have hY_indep : iIndepFun Y P := hind.comp (fun k x ↦ w' k * (trunc a x - μ')) fun _ ↦
    measurable_const.mul ((measurable_trunc a).sub measurable_const)
  have hY_id : ∀ k, IdentDistrib (fun ω ↦ trunc a (θSeq k ω)) (fun ω ↦ trunc a (θ ω)) P P :=
    fun k ↦ (hident k).comp (measurable_trunc a)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    dsimp only [Y]; have ht_int : Integrable (fun ω ↦ trunc a (θ ω)) P := (integrable_const a).mono'
      ((measurable_trunc a).comp hθ).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_trunc_le ha_pos.le)
    rw [integral_const_mul, integral_sub ((hY_id k).integrable_iff.mpr ht_int)
      (integrable_const _), (hY_id k).integral_eq, integral_const, probReal_univ, one_smul]
    change w' k * (μ' - μ') = 0; ring
  have hY_mom : ∀ {u : ℝ}, 2 ≤ u → ∀ k, Integrable (fun ω ↦ |Y k ω| ^ u) P ∧
      ∫ ω, |Y k ω| ^ u ∂P ≤ (2 ^ (u + 1) * L ^ u) * ∫ ω', |trunc a (θ ω')| ^ u ∂P := by
    intro u hu k
    have hu0 : 0 < u := by linarith
    have hu1 : 1 ≤ u := by linarith
    have h1u : (1 : ℝ≥0∞) ≤ ENNReal.ofReal u := by simpa using ENNReal.ofReal_le_ofReal hu1
    have hbase_int : Integrable (fun ω' ↦ |trunc a (θ ω')| ^ u) P :=
      integrable_abs_trunc_rpow hθ a u hu0
    have hμ'_pow : |μ'| ^ u ≤ ∫ ω', |trunc a (θ ω')| ^ u ∂P := by
      have hf_meas : AEStronglyMeasurable (fun ω' ↦ trunc a (θ ω')) P :=
        ((measurable_trunc a).comp hθ).aestronglyMeasurable
      have h1 := ENNReal.rpow_le_rpow
        (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := fun ω' ↦ trunc a (θ ω')) h1u) hu0.le
      rw [eLpNorm_one_eq_lintegral_eNorm hf_meas] at h1
      have hnorm_u := (integrable_abs_rpow_and_eLpNorm_rpow_bk ((measurable_trunc a).comp hθ) hu0
        (memLp_of_integrable_abs_rpow_bk ((measurable_trunc a).comp hθ) hu0 hbase_int)).2
      dsimp only [Function.comp_apply] at hnorm_u
      have hle : ENNReal.ofReal |μ'| ≤ ∫⁻ ω', ‖trunc a (θ ω')‖ₑ ∂P := by
        rw [← Real.eNorm_eq_ofReal_abs]
        exact eNorm_integral_le_lintegral_eNorm (μ := P) (fun ω' ↦ trunc a (θ ω'))
      have hpow := (ENNReal.rpow_le_rpow hle hu0.le).trans (h1.trans_eq hnorm_u)
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hu0.le] at hpow
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) u)).mp hpow
    have hk_id_u : IdentDistrib (fun ω ↦ |trunc a (θSeq k ω)| ^ u)
        (fun ω' ↦ |trunc a (θ ω')| ^ u) P P :=
      ((hY_id k).comp continuous_abs.measurable).comp (continuous_id.measurable.pow_const u)
    have hk_int := hk_id_u.integrable_iff.mpr hbase_int
    have hdom_int :
        Integrable (fun ω ↦ L ^ u * (2 ^ u * (|trunc a (θSeq k ω)| ^ u + |μ'| ^ u))) P :=
      ((hk_int.add (integrable_const _)).const_mul _).const_mul _
    have hpt_u : ∀ ω, |Y k ω| ^ u ≤ L ^ u * (2 ^ u * (|trunc a (θSeq k ω)| ^ u + |μ'| ^ u)) :=
      fun ω ↦ by
        dsimp only [Y]
        calc |w' k * (trunc a (θSeq k ω) - μ')| ^ u
            = |w' k| ^ u * |trunc a (θSeq k ω) + -μ'| ^ u := by
              rw [sub_eq_add_neg, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          _ ≤ L ^ u * (2 ^ u * (|trunc a (θSeq k ω)| ^ u + |μ'| ^ u)) :=
              mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hw' k) hu0.le)
                ((rpow_abs_add_le_bk hu1).trans_eq (by simp [abs_neg]))
                (Real.rpow_nonneg (abs_nonneg _) u) (Real.rpow_nonneg hL_pos.le u)
    have hYu_int : Integrable (fun ω ↦ |Y k ω| ^ u) P :=
      hdom_int.mono' ((hY_meas k).norm.pow_const u).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) u)]; exact hpt_u ω)
    refine ⟨hYu_int, ?_⟩
    calc ∫ ω, |Y k ω| ^ u ∂P
        ≤ ∫ ω, L ^ u * (2 ^ u * (|trunc a (θSeq k ω)| ^ u + |μ'| ^ u)) ∂P :=
          integral_mono hYu_int hdom_int hpt_u
      _ = L ^ u * (2 ^ u * (∫ ω', |trunc a (θ ω')| ^ u ∂P + |μ'| ^ u)) := by
          rw [integral_const_mul, integral_const_mul, integral_add hk_int (integrable_const _),
            hk_id_u.integral_eq, integral_const, probReal_univ, one_smul]
      _ ≤ L ^ u * (2 ^ u * (∫ ω', |trunc a (θ ω')| ^ u ∂P + ∫ ω', |trunc a (θ ω')| ^ u ∂P)) := by
          gcongr
      _ = (2 ^ (u + 1) * L ^ u) * ∫ ω', |trunc a (θ ω')| ^ u ∂P := by
          rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  have hY_Lp : ∀ k, MemLp (Y k) (ENNReal.ofReal q) P := fun k ↦
    memLp_of_integrable_abs_rpow_bk (hY_meas k) hq0 (hY_mom hq k).1
  obtain ⟨hS_int, hS_norm_q⟩ := integrable_abs_rpow_and_eLpNorm_rpow_bk
    (Finset.measurable_sum s fun k _ ↦ hY_meas k) hq0 (memLp_finsetSum s fun k _ ↦ hY_Lp k)
  have hros := ENNReal.rpow_le_rpow (eLpNorm_sum_le_explicit_rosenthal (s := s) hq hY_indep
    (fun k _ ↦ hY_mean k) (fun k _ ↦ hY_Lp k)) hq0.le
  have hc_nn : 0 ≤ rosenthalExplicitConst * rosenthalOrderScale q :=
    mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hq).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hc_nn hq0.le,
    hS_norm_q, (ENNReal.monotone_rpow_of_nonneg hq0.le).map_max, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hros
  have h2le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hL2 : ∀ k ∈ s, MemLp (Y k) 2 P := fun k _ ↦ (hY_Lp k).mono_exponent h2le_q
  have hcard : (s.card : ℝ) = (n : ℝ) := by simp [s]
  have h2_nn : 0 ≤ ∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hq_nn : 0 ≤ ∫ ω', |trunc a (θ ω')| ^ q ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hL2_term : ∀ k, (eLpNorm (Y k) 2 P) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 : ℝ) * L ^ (2 : ℝ) * ∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) :=
    fun k ↦ by
      have h2 := (integrable_abs_rpow_and_eLpNorm_rpow_bk (hY_meas k) (by norm_num)
        (by simpa using (hY_Lp k).mono_exponent h2le_q : MemLp (Y k) (ENNReal.ofReal 2) P)).2
      have h2' : (eLpNorm (Y k) 2 P) ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, |Y k ω| ^ (2 : ℝ) ∂P) := by
        convert h2 using 2; norm_num
      rw [h2']; exact ENNReal.ofReal_le_ofReal ((hY_mom le_rfl k).2.trans_eq (by norm_num))
  have hbranch1 : (eLpNorm (fun ω ↦ ∑ k ∈ s, Y k ω) 2 P) ^ q ≤
      ENNReal.ofReal ((2 ^ (3 * q / 2 + 1) * L ^ q) *
        ((n : ℝ) ^ (q / 2) * (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2))) := by
    rw [hY_indep.eLpNorm_sum_two_eq (fun k _ ↦ hY_mean k) hL2, ← ENNReal.rpow_mul,
      one_div_mul_eq_div]
    have hsum2 : ∑ k ∈ s, (eLpNorm (Y k) 2 P) ^ (2 : ℝ) ≤ ENNReal.ofReal ((n : ℝ) *
        ((2 : ℝ) ^ (3 : ℝ) * L ^ (2 : ℝ) * ∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P)) :=
      (Finset.sum_le_sum fun k _ ↦ hL2_term k).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
    refine (ENNReal.rpow_le_rpow hsum2 (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      Real.mul_rpow (by positivity) h2_nn]
    have hconst_q : ((2 : ℝ) ^ (3 : ℝ) * L ^ (2 : ℝ)) ^ (q / 2) ≤ 2 ^ (3 * q / 2 + 1) * L ^ q := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul hL_pos.le, show (2 : ℝ) * (q / 2) = q by ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith)) (Real.rpow_nonneg hL_pos.le q)
    calc (n : ℝ) ^ (q / 2) * (((2 : ℝ) ^ (3 : ℝ) * L ^ (2 : ℝ)) ^ (q / 2) *
          (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2))
        ≤ (n : ℝ) ^ (q / 2) * ((2 ^ (3 * q / 2 + 1) * L ^ q) *
            (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst_q (Real.rpow_nonneg h2_nn _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (2 ^ (3 * q / 2 + 1) * L ^ q) * ((n : ℝ) ^ (q / 2) *
            (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2)) := by ring
  have hbranch2 : ∑ k ∈ s, (eLpNorm (Y k) (ENNReal.ofReal q) P) ^ q ≤
      ENNReal.ofReal ((2 ^ (3 * q / 2 + 1) * L ^ q) *
        ((n : ℝ) * ∫ ω', |trunc a (θ ω')| ^ q ∂P)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦
      ENNReal.ofReal ((2 ^ (3 * q / 2 + 1) * L ^ q) * ∫ ω', |trunc a (θ ω')| ^ q ∂P))
      fun k _ ↦ ?_).trans_eq ?_
    · rw [(integrable_abs_rpow_and_eLpNorm_rpow_bk (hY_meas k) hq0 (hY_Lp k)).2]
      exact ENNReal.ofReal_le_ofReal ((hY_mom hq k).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (Real.rpow_nonneg hL_pos.le q)) hq_nn))
    · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  have hmax_le : max ((eLpNorm (fun ω ↦ ∑ k ∈ s, Y k ω) 2 P) ^ q)
      (∑ k ∈ s, (eLpNorm (Y k) (ENNReal.ofReal q) P) ^ q) ≤
      ENNReal.ofReal ((2 ^ (3 * q / 2 + 1) * L ^ q) *
        ((n : ℝ) ^ (q / 2) * (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2) +
          (n : ℝ) * ∫ ω', |trunc a (θ ω')| ^ q ∂P)) :=
    max_le (hbranch1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hq_nn)) (by positivity))))
      (hbranch2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg h2_nn _))) (by positivity))))
  have hros_real : ∫ ω, |∑ k ∈ s, Y k ω| ^ q ∂P ≤
      (rosenthalExplicitConst * rosenthalOrderScale q) ^ q * (2 ^ (3 * q / 2 + 1) * L ^ q) *
        ((n : ℝ) ^ (q / 2) * (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2) +
          (n : ℝ) * ∫ ω', |trunc a (θ ω')| ^ q ∂P) := by
    have h1 := hros.trans (mul_le_mul_of_nonneg_left hmax_le bot_le)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_nn q)] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by ring)
  have hmarkov : P.real {ω | (ε / 2) * a < |∑ k ∈ s, Y k ω|} ≤
      (∫ ω, |∑ k ∈ s, Y k ω| ^ q ∂P) / ((ε / 2) * a) ^ q := by
    have hcq_pos : 0 < ((ε / 2) * a) ^ q := Real.rpow_pos_of_pos (mul_pos (by positivity) ha_pos) q
    rw [le_div_iff₀ hcq_pos]
    have hset : MeasurableSet {ω | (ε / 2) * a < |∑ k ∈ s, Y k ω|} :=
      measurableSet_lt measurable_const (Finset.measurable_sum s fun k _ ↦ hY_meas k).norm
    calc P.real {ω | (ε / 2) * a < |∑ k ∈ s, Y k ω|} * ((ε / 2) * a) ^ q
        = ∫ ω, {ω | (ε / 2) * a < |∑ k ∈ s, Y k ω|}.indicator (fun _ ↦ ((ε / 2) * a) ^ q) ω ∂P := by
          rw [integral_indicator hset, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ ω, |∑ k ∈ s, Y k ω| ^ q ∂P := integral_mono ((integrable_const _).indicator hset) hS_int
          fun ω ↦ by by_cases hω : (ε / 2) * a < |∑ k ∈ s, Y k ω|
                     · simp [hω, Real.rpow_le_rpow (by positivity) hω.le hq0.le]
                     · simp [hω, Real.rpow_nonneg (abs_nonneg _) q]
  have haq : ((ε / 2) * a) ^ q = (ε / 2) ^ q * (n : ℝ) ^ (q / p) := by
    rw [Real.mul_rpow (by positivity) ha_pos.le]; dsimp only [a]
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
  change P.real {ω | (ε / 2) * a < |∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')|} ≤ _
  simp_rw [hsum_Y]; refine hmarkov.trans ?_; rw [haq, div_eq_mul_inv, mul_inv, ← mul_assoc]
  calc (∫ ω, |∑ k ∈ s, Y k ω| ^ q ∂P) * ((ε / 2) ^ q)⁻¹ * ((n : ℝ) ^ (q / p))⁻¹
      ≤ ((rosenthalExplicitConst * rosenthalOrderScale q) ^ q * (2 ^ (3 * q / 2 + 1) * L ^ q) *
          ((n : ℝ) ^ (q / 2) * (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2) +
            (n : ℝ) * ∫ ω', |trunc a (θ ω')| ^ q ∂P)) *
          ((ε / 2) ^ q)⁻¹ * ((n : ℝ) ^ (q / p))⁻¹ := by gcongr
    _ = (rosenthalExplicitConst * rosenthalOrderScale q / (ε / 2)) ^ q *
          (2 ^ (3 * q / 2 + 1) * L ^ q) *
          (((n : ℝ) ^ (q / 2 - q / p)) * (∫ ω', |trunc a (θ ω')| ^ (2 : ℝ) ∂P) ^ (q / 2) +
            (n : ℝ) ^ (1 - q / p) * ∫ ω', |trunc a (θ ω')| ^ q ∂P) := by
        rw [Real.div_rpow hc_nn (by positivity), Real.rpow_sub hn_pos, Real.rpow_sub hn_pos,
          Real.rpow_one]; simp only [div_eq_mul_inv]; ring

/-- **Baum--Katz series convergence for uniformly bounded weighted i.i.d. sums**: for
$0 < p < 2$, $r \ge p$, $\mathbb{E}|\theta|^r < \infty$ (with $\mathbb{E}\theta = 0$ when
$r \ge 1$), and deterministic weights $|w_{n,k}| \le L$, the Baum--Katz series
$\sum_{n=1}^\infty n^{r/p - 2} \mathbb{P}(|\sum_{k=1}^n w_{n,k} \theta_k| > \varepsilon n^{1/p})$
converges for every $\varepsilon > 0$. -/
theorem summable_baum_katz_weighted_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p r L : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hpr : p ≤ r) (hL : 0 ≤ L)
    {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ} (hθ : Measurable θ)
    (hθSeq : ∀ k, Measurable (θSeq k)) (hind : iIndepFun θSeq P)
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P)
    (h_mean : 1 ≤ r → ∫ ω, θ ω ∂P = 0)
    {w : ℕ → ℕ → ℝ} (hw : ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ n → |w n k| ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : {n : ℕ // 1 ≤ n} ↦
      ((n : ℕ) : ℝ) ^ (r / p - 2) *
        P.real {ω | ε < |∑ k ∈ Finset.Icc 1 (n : ℕ), w n k * θSeq k ω| /
          ((n : ℕ) : ℝ) ^ (1 / p)} := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hzero : (fun n : {n : ℕ // 1 ≤ n} ↦ ((n : ℕ) : ℝ) ^ (r / p - 2) *
        P.real {ω | ε < |∑ k ∈ Finset.Icc 1 (n : ℕ), w n k * θSeq k ω| /
          ((n : ℕ) : ℝ) ^ (1 / p)}) = 0 := by
      ext n; have hsum0 : ∀ ω, ∑ k ∈ Finset.Icc 1 (n : ℕ), w n k * θSeq k ω = 0 := fun ω ↦
        Finset.sum_eq_zero fun k hk ↦ by
          have hm := Finset.mem_Icc.mp hk; simp [abs_nonpos_iff.mp (hw n k n.2 hm.1 hm.2)]
      have hemp : {ω | ε < |∑ k ∈ Finset.Icc 1 (n : ℕ), w n k * θSeq k ω| /
          ((n : ℕ) : ℝ) ^ (1 / p)} = ∅ := by ext ω; simp [hsum0 ω, hε.not_gt]
      rw [Pi.zero_apply, hemp, measureReal_empty, mul_zero]
    rw [hzero]; exact summable_zero
  · have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp
      (tendsto_nat_mul_trunc_mean_div_rpow hp0 hpr hθ h_mom h_mean) ((ε / 4) / L) (by positivity)
    let N : ℕ := max 1 N0
    have htrunc_step : ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (r / p - 2) *
          P.real {ω | ε < |∑ k ∈ Finset.Icc 1 n, w n k * θSeq k ω| / (n : ℝ) ^ (1 / p)} ≤
        (n : ℝ) ^ (r / p - 1) * P.real {ω | (n : ℝ) ^ (1 / p) < |θ ω|} +
          (n : ℝ) ^ (r / p - 2) * P.real {ω | (ε / 2) * (n : ℝ) ^ (1 / p) <
            |∑ k ∈ Finset.Icc 1 n, w n k * (trunc ((n : ℝ) ^ (1 / p)) (θSeq k ω) -
              ∫ ω', trunc ((n : ℝ) ^ (1 / p)) (θ ω') ∂P)|} := by
      intro n hn; have hn1 : 1 ≤ n := (le_max_left 1 N0).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      set a : ℝ := (n : ℝ) ^ (1 / p); have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
      set μ' : ℝ := ∫ ω', trunc a (θ ω') ∂P
      have hμ'_bound : L * (n : ℝ) * |μ'| ≤ (ε / 4) * a := by
        have h1 := hN0 n ((le_max_right 1 N0).trans hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hn_pos.le (abs_nonneg _))
          ha_pos.le)] at h1
        have h2 : (n : ℝ) * |μ'| < ((ε / 4) / L) * a := (div_lt_iff₀ ha_pos).mp h1
        calc L * (n : ℝ) * |μ'| = L * ((n : ℝ) * |μ'|) := by ring
          _ ≤ L * (((ε / 4) / L) * a) := mul_le_mul_of_nonneg_left h2.le hL_pos.le
          _ = (ε / 4) * a := by field_simp [hL_pos.ne']
      let s : Finset ℕ := Finset.Icc 1 n
      have hsub : {ω | ε < |∑ k ∈ s, w n k * θSeq k ω| / a} ⊆
          (⋃ k ∈ s, {ω | a < |θSeq k ω|}) ∪
            {ω | (ε / 2) * a < |∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')|} := by
        intro ω hω; simp only [mem_ofPred_eq, lt_div_iff₀ ha_pos] at hω
        by_cases hex : ∃ k ∈ s, a < |θSeq k ω|
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩)
        · push Not at hex; refine Or.inr ?_; simp only [mem_ofPred_eq]
          have hsum_eq : ∑ k ∈ s, w n k * θSeq k ω =
              (∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')) + ∑ k ∈ s, w n k * μ' := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k hk ↦ by rw [trunc_eq_self_of_abs_le (hex k hk)]; ring
          have hmean_sum : |∑ k ∈ s, w n k * μ'| ≤ (ε / 4) * a := by
            have hcard : (s.card : ℝ) = (n : ℝ) := by simp [s]
            calc |∑ k ∈ s, w n k * μ'| ≤ ∑ k ∈ s, |w n k * μ'| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k ∈ s, L * |μ'| := Finset.sum_le_sum fun k hk ↦ by
                  have hm := Finset.mem_Icc.mp hk
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (hw n k hn1 hm.1 hm.2) (abs_nonneg _)
              _ = L * (n : ℝ) * |μ'| := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
              _ ≤ (ε / 4) * a := hμ'_bound
          have htri := abs_add_le (∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')) (∑ k ∈ s, w n k * μ')
          rw [← hsum_eq] at htri; nlinarith
      have hprob_le : P.real {ω | ε < |∑ k ∈ s, w n k * θSeq k ω| / a} ≤
          (n : ℝ) * P.real {ω | a < |θ ω|} +
            P.real {ω | (ε / 2) * a < |∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')|} := by
        refine (measureReal_mono hsub).trans
          ((measureReal_union_le _ _).trans (add_le_add ?_ le_rfl))
        refine (measureReal_biUnion_finset_le s fun k ↦ {ω | a < |θSeq k ω|}).trans ?_
        have hid : ∀ k, P.real {ω | a < |θSeq k ω|} = P.real {ω | a < |θ ω|} := fun k ↦ by
          simp only [Measure.real]; congr 1
          exact ((hident k).comp continuous_abs.measurable).measure_mem_eq
            (measurableSet_Ioi (a := a))
        have hcard : (s.card : ℝ) = (n : ℝ) := by simp [s]
        simp_rw [hid, Finset.sum_const, nsmul_eq_mul, hcard]; exact le_rfl
      have hpow_mul : (n : ℝ) ^ (r / p - 2) * (n : ℝ) = (n : ℝ) ^ (r / p - 1) := by
        rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
      calc (n : ℝ) ^ (r / p - 2) * P.real {ω | ε < |∑ k ∈ s, w n k * θSeq k ω| / a}
          ≤ (n : ℝ) ^ (r / p - 2) * ((n : ℝ) * P.real {ω | a < |θ ω|} +
              P.real {ω | (ε / 2) * a < |∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')|}) :=
            mul_le_mul_of_nonneg_left hprob_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (r / p - 1) * P.real {ω | a < |θ ω|} + (n : ℝ) ^ (r / p - 2) *
              P.real {ω | (ε / 2) * a < |∑ k ∈ s, w n k * (trunc a (θSeq k ω) - μ')|} := by
            rw [mul_add, ← mul_assoc, hpow_mul]
    have hsumm_nat : Summable fun n : ℕ ↦ (n : ℝ) ^ (r / p - 2) *
        P.real {ω | ε < |∑ k ∈ Finset.Icc 1 n, w n k * θSeq k ω| / (n : ℝ) ^ (1 / p)} := by
      refine (summable_nat_add_iff N).mp ?_
      by_cases hr2 : r < 2
      · let C2 : ℝ := (rosenthalExplicitConst * rosenthalOrderScale 2 / (ε / 2)) ^ (2 : ℝ) *
          (2 ^ (3 * (2 : ℝ) / 2 + 1) * L ^ (2 : ℝ))
        have hdom := ((summable_nat_add_iff N).mpr (summable_tail_rpow_measureReal hp0 hpr hθ
          h_mom)).add (Summable.mul_left (2 * C2) ((summable_nat_add_iff N).mpr
            (summable_trunc_moment_series hp0 hpr hr2 hθ h_mom)))
        refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          measureReal_nonneg) (fun m ↦ ?_) hdom
        have hmN : N ≤ m + N := Nat.le_add_left N m
        have hn1 : 1 ≤ m + N := (le_max_left 1 N0).trans hmN
        have hn_pos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + N)
        refine (htrunc_step (m + N) hmN).trans (add_le_add le_rfl ?_)
        have hb2 := rosenthal_centered_trunc_bound (p := p) hL_pos hε le_rfl hθ hθSeq
          hind hident hw (m + N) hn1
        simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at hb2
        have hpow_comb : ((m + N : ℕ) : ℝ) ^ (r / p - 2) * ((m + N : ℕ) : ℝ) ^ (1 - 2 / p) =
            ((m + N : ℕ) : ℝ) ^ (r / p - 1 - 2 / p) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        calc ((m + N : ℕ) : ℝ) ^ (r / p - 2) * P.real {ω | (ε / 2) * ((m + N : ℕ) : ℝ) ^ (1 / p) <
              |∑ k ∈ Finset.Icc 1 (m + N), w (m + N) k *
                (trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θSeq k ω) -
                  ∫ ω', trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω') ∂P)|}
            ≤ ((m + N : ℕ) : ℝ) ^ (r / p - 2) * (C2 *
                (((m + N : ℕ) : ℝ) ^ (1 - 2 / p) *
                  ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ (2 : ℝ) ∂P +
                  ((m + N : ℕ) : ℝ) ^ (1 - 2 / p) *
                    ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ (2 : ℝ) ∂P)) :=
              mul_le_mul_of_nonneg_left hb2 (Real.rpow_nonneg hn_pos.le _)
          _ = (2 * C2) * (((m + N : ℕ) : ℝ) ^ (r / p - 1 - 2 / p) *
                ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ (2 : ℝ) ∂P) := by
              rw [← hpow_comb]; ring
      · push Not at hr2
        let q : ℝ := max (r + 1) (2 * (r - p) / (2 - p) + 2)
        have hq2 : 2 ≤ q := le_trans hr2 (le_trans (by linarith) (le_max_left _ _))
        have hrq : r < q := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hq_exp : r / p - 2 + (q / 2 - q / p) < -1 := by
          have h2p : 0 < 2 - p := by linarith
          have hle : 2 * (r - p) / (2 - p) ≤ q - 2 := by
            have := le_max_right (r + 1) (2 * (r - p) / (2 - p) + 2)
            dsimp only [q]; linarith
          have h1 : 2 * (r - p) + 2 * (2 - p) ≤ q * (2 - p) := by
            have := (div_le_iff₀ h2p).mp hle; linarith
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * p)
          have h3 : 1 < 1 / p * 2 := by rw [one_div_mul_eq_div]; exact (one_lt_div hp0).mpr hp2
          have hlhs : (2 * (r - p) + 2 * (2 - p)) / (2 * p) = r / p - 2 + 1 / p * 2 := by
            field_simp [hp0.ne']; ring
          have hrhs : (q * (2 - p)) / (2 * p) = q / p - q / 2 := by field_simp [hp0.ne']
          linarith
        have hθ_L2 : Integrable (fun ω ↦ |θ ω| ^ (2 : ℝ)) P :=
          (integrable_abs_rpow_and_eLpNorm_rpow_bk hθ (by norm_num)
            ((memLp_of_integrable_abs_rpow_bk hθ hr0 h_mom).mono_exponent
              (by simpa using ENNReal.ofReal_le_ofReal hr2))).1
        let M2 : ℝ := (∫ ω', |θ ω'| ^ (2 : ℝ) ∂P) ^ (q / 2)
        let Cq : ℝ := (rosenthalExplicitConst * rosenthalOrderScale q / (ε / 2)) ^ q *
          (2 ^ (3 * q / 2 + 1) * L ^ q)
        have hCq_nn : 0 ≤ Cq := mul_nonneg (Real.rpow_nonneg (div_nonneg
          (mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hq2).le)
          (by positivity)) _) (mul_nonneg (by positivity) (Real.rpow_nonneg hL_pos.le _))
        have hdom := ((summable_nat_add_iff N).mpr (summable_tail_rpow_measureReal hp0 hpr hθ
          h_mom)).add ((Summable.mul_left (Cq * M2) ((summable_nat_add_iff N).mpr
            (Real.summable_nat_rpow.mpr hq_exp))).add (Summable.mul_left Cq
              ((summable_nat_add_iff N).mpr (summable_trunc_moment_series hp0 hpr hrq hθ h_mom))))
        refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          measureReal_nonneg) (fun m ↦ ?_) hdom
        have hmN : N ≤ m + N := Nat.le_add_left N m
        have hn1 : 1 ≤ m + N := (le_max_left 1 N0).trans hmN
        have hn_pos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + N)
        refine (htrunc_step (m + N) hmN).trans (add_le_add le_rfl ?_)
        have hb := rosenthal_centered_trunc_bound (p := p) hL_pos hε hq2 hθ hθSeq hind hident hw
          (m + N) hn1
        have htrunc2_le : (∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ (2 : ℝ) ∂P) ^
            (q / 2) ≤ M2 := Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (integral_mono (integrable_abs_trunc_rpow hθ _ (2 : ℝ) (by norm_num)) hθ_L2
            fun ω' ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_trunc_le_abs _ _) (by norm_num))
          (by positivity)
        have hp1 : ((m + N : ℕ) : ℝ) ^ (r / p - 2) * ((m + N : ℕ) : ℝ) ^ (q / 2 - q / p) =
            ((m + N : ℕ) : ℝ) ^ (r / p - 2 + (q / 2 - q / p)) := by rw [← Real.rpow_add hn_pos]
        have hp2_eq : ((m + N : ℕ) : ℝ) ^ (r / p - 2) * ((m + N : ℕ) : ℝ) ^ (1 - q / p) =
            ((m + N : ℕ) : ℝ) ^ (r / p - 1 - q / p) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        calc ((m + N : ℕ) : ℝ) ^ (r / p - 2) * P.real {ω | (ε / 2) * ((m + N : ℕ) : ℝ) ^ (1 / p) <
              |∑ k ∈ Finset.Icc 1 (m + N), w (m + N) k *
                (trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θSeq k ω) -
                  ∫ ω', trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω') ∂P)|}
            ≤ ((m + N : ℕ) : ℝ) ^ (r / p - 2) * (Cq *
                (((m + N : ℕ) : ℝ) ^ (q / 2 - q / p) * M2 +
                  ((m + N : ℕ) : ℝ) ^ (1 - q / p) *
                    ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ q ∂P)) :=
              mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left htrunc2_le (Real.rpow_nonneg hn_pos.le _)) le_rfl)
                hCq_nn)) (Real.rpow_nonneg hn_pos.le _)
          _ = (Cq * M2) * ((m + N : ℕ) : ℝ) ^ (r / p - 2 + (q / 2 - q / p)) +
                Cq * (((m + N : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
                  ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ q ∂P) := by
              have ha : ((m + N : ℕ) : ℝ) ^ (r / p - 2) * (Cq *
                  (((m + N : ℕ) : ℝ) ^ (q / 2 - q / p) * M2)) =
                  (Cq * M2) * ((m + N : ℕ) : ℝ) ^ (r / p - 2 + (q / 2 - q / p)) := by
                rw [← hp1]; ring
              have hb' : ((m + N : ℕ) : ℝ) ^ (r / p - 2) * (Cq *
                  (((m + N : ℕ) : ℝ) ^ (1 - q / p) *
                    ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ q ∂P)) =
                  Cq * (((m + N : ℕ) : ℝ) ^ (r / p - 1 - q / p) *
                    ∫ ω', |trunc (((m + N : ℕ) : ℝ) ^ (1 / p)) (θ ω')| ^ q ∂P) := by
                rw [← hp2_eq]; ring
              rw [mul_add, mul_add, ha, hb']
    exact hsumm_nat.subtype (fun n : ℕ ↦ 1 ≤ n)

end Papers.arxiv_2212_05509
