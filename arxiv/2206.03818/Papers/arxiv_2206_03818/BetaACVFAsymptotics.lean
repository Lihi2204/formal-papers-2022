module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v2, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03818.BetaDistribution

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Increment ACVF Asymptotics for Scaled Beta Hurst Exponent on `[H₁, H₂]`

Short-lag (`τ → 0+`), large-step (`Δ → ∞`), and three-term long-lag (`τ → ∞`) asymptotics for the
increment autocovariance function `C_ℋ(τ, Δ)` of fractional Brownian motion with random Hurst
exponent (FBMRE) when `ℋ` follows a scaled Beta distribution on `[H₁, H₂]` (`0 < H₁ < H₂ < 1`)
with shape parameters `α > 0` and `β > 0`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_shortLag_tendsto`,
  `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_shortLag_log_tendsto`:
  Short-lag (`τ → 0+`) Kummer and logarithmic ACVF asymptotics on `[H₁, H₂]`.
* `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto`,
  `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto_of_pos`,
  `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_largeDelta_twoFactor_tendsto`:
  Large-step (`Δ → ∞`) ACVF asymptotics for `τ = 0`, `τ > 0`, and `τ > 1`.
* `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_longLag_threeTerm_bound`:
  Three-term long-lag (`τ → ∞`) ACVF asymptotic expansion with explicit `O(Δ^3 / τ^{3 - 2 H₂})`
  remainder bound.

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v2`):
* Appendix D (`\label{app22}`, ll. 962–985): Short-lag (`τ → 0+`, ll. 965–973), large-step
  (`Δ → ∞`, ll. 975–978), and three-term long-lag (`τ → ∞`, ll. 982–984)
  ACVF asymptotics on `[H₁, H₂]`.

## Formalization notes

In `Chaos_text.tex` (`arXiv:2206.03818v2`), two Appendix D asymptotic prefactors differ from the
exact Taylor and Kummer expansions:
1. Appendix D (l. 976) prints `Γ(β)` instead of `Γ(α)` in the denominator of the large-step
   (`Δ ≫ τ ≫ 1`) ACVF asymptotic on `[H₁, H₂]`.
2. `\label{beta_app3}` (ll. 983–984) writes `(2 H₁ - 1)` in place of `(4 H₁ - 1)` in the cross
   term and `(H₂ - H₁)^2` in place of `2 (H₂ - H₁)^2` when expanding `h(2h - 1)` for
   `h = H₁ + (H₂ - H₁) u`.
Here we prove the sharp asymptotic formulas; see `## Formalization Notes` in
`Papers/arxiv_2206_03818/README.md` for full details and counterexample witnesses.
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real
open scoped ContDiff ENNReal NNReal Topology

/-! ### Private analytic, Kummer, and Taylor helpers -/

private lemma add_natCast_ne_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma kummerM_le_exp_of_nonneg {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : 0 ≤ x) :
    Real.kummerM a b x ≤ Real.exp x := by
  rw [kummerM_transformation a (ha.trans hab) x]
  exact mul_le_of_le_one_right (Real.exp_pos x).le
    (Real.kummerM_le_one (sub_pos.mpr hab) (by linarith) (neg_nonpos.mpr hx))

private lemma tendsto_rpow_pos_nhdsGT_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ t ^ y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ y) 0 := continuousAt_rpow_const 0 y (Or.inr hy.le)
  rw [ContinuousAt, Real.zero_rpow hy.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma tendsto_log_rpow_div_rpow_atTop {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Tendsto (fun Δ : ℝ ↦ (Real.log Δ) ^ β / Δ ^ a) atTop (nhds 0) := by
  have h_lo : Tendsto (fun Δ : ℝ ↦ Real.log Δ / Δ ^ (a / β)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
  have h_pow : Tendsto (fun Δ : ℝ ↦ (Real.log Δ / Δ ^ (a / β)) ^ β) atTop (nhds 0) := by
    have hc := (continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp h_lo
    simpa only [Function.comp_def, Real.zero_rpow hβ.ne'] using hc
  refine h_pow.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
  have hΔ0 : 0 < Δ := zero_lt_one.trans hΔ1
  rw [Real.div_rpow (Real.log_pos hΔ1).le (Real.rpow_pos_of_pos hΔ0 _).le,
    ← Real.rpow_mul hΔ0.le, div_mul_cancel₀ _ hβ.ne']

private lemma tendsto_rpow_mul_log_inv_rpow_nhdsGT_zero {y c α : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ y * (1 + c * Real.log (1 / t)) ^ α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt α
  have hk_pos : 0 < k := by exact_mod_cast hα.trans hk
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hlog_inv : Tendsto (fun t : ℝ ↦ t ^ (y / ((k : ℝ) + 1)) * Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hq_pos : 0 < y / ((k : ℝ) + 1) := div_pos hy hk1_pos
    have h_div : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (-(y / ((k : ℝ) + 1) / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (isLittleO_log_rpow_nhdsGT_zero (by linarith)).tendsto_div_nhds_zero
    have h_prod := ((tendsto_rpow_pos_nhdsGT_zero (half_pos hq_pos)).neg).mul h_div
    rw [neg_zero, zero_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    rw [one_div, Real.log_inv, Real.rpow_neg ht0.le, div_inv_eq_mul]
    have hmul : t ^ (y / ((k : ℝ) + 1) / 2) * t ^ (y / ((k : ℝ) + 1) / 2) =
        t ^ (y / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add ht0]; ring_nf
    calc -(t ^ (y / ((k : ℝ) + 1) / 2)) * (Real.log t * t ^ (y / ((k : ℝ) + 1) / 2))
        = (t ^ (y / ((k : ℝ) + 1) / 2) * t ^ (y / ((k : ℝ) + 1) / 2)) * (-Real.log t) := by ring
      _ = t ^ (y / ((k : ℝ) + 1)) * (-Real.log t) := by rw [hmul]
  have hbase : Tendsto (fun t : ℝ ↦ t ^ (y / ((k : ℝ) + 1)) * (1 + c * Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsum := (tendsto_rpow_pos_nhdsGT_zero (div_pos hy hk1_pos)).add (hlog_inv.const_mul c)
    rw [mul_zero, add_zero] at hsum
    exact hsum.congr fun t ↦ by ring
  have hpow : Tendsto (fun t : ℝ ↦ (t ^ (y / ((k : ℝ) + 1)) * (1 + c * Real.log (1 / t))) ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [zero_pow hk_pos.ne'] using hbase.pow k
  have hupper : Tendsto
      (fun t : ℝ ↦ t ^ (y / ((k : ℝ) + 1)) *
        (t ^ (y / ((k : ℝ) + 1)) * (1 + c * Real.log (1 / t))) ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (div_pos hy hk1_pos)).mul hpow
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t (ht0 : 0 < t) ht1
  have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht0).mpr ht1.2.le)
  have hbase_ge1 : 1 ≤ 1 + c * Real.log (1 / t) := by linarith [mul_nonneg hc.le hlog0]
  have hbase_pos : 0 < 1 + c * Real.log (1 / t) := by linarith
  have ht_pos : 0 < t ^ (y / ((k : ℝ) + 1)) := Real.rpow_pos_of_pos ht0 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
    abs_of_pos (Real.rpow_pos_of_pos hbase_pos _)]
  have hexp_eq : t ^ y = t ^ (y / ((k : ℝ) + 1)) * (t ^ (y / ((k : ℝ) + 1))) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    congr 1; field_simp [hk1_pos.ne']; ring
  rw [hexp_eq, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk.le

private lemma abs_sub_taylor_symm {f : ℝ → ℝ} {n : ℕ} {δ M x : ℝ}
    (hδ : 0 < δ) (hx : |x| = δ)
    (hf : ∀ u ∈ Set.Icc (-δ) δ, ContDiffAt ℝ (n + 1) f u)
    (hbound : ∀ u ∈ Set.Ioo (-δ) δ, |iteratedDeriv (n + 1) f u| ≤ M) :
    |f x - taylorWithinEval f n Set.univ 0 x| ≤
      M * δ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx.le
  have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := n) (M := M) (x₀ := 0) (x := x)
    (fun u hu ↦ hf u (by
      rcases Set.mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith))
    (fun u hu ↦ hbound u ⟨lt_of_le_of_lt (le_min (by linarith) hx1) hu.1,
      lt_of_lt_of_le hu.2 (max_le (by linarith) hx2)⟩)
  rwa [sub_zero, hx] at h1

private lemma symmetric_second_diff_le_of_iteratedDeriv_two {f : ℝ → ℝ} {δ M : ℝ}
    (hδ : 0 < δ) (hf : ∀ u ∈ Set.Icc (-δ) δ, ContDiffAt ℝ 2 f u)
    (hbound : ∀ u ∈ Set.Ioo (-δ) δ, |iteratedDeriv 2 f u| ≤ M) :
    |(1 / 2 : ℝ) * (f δ + f (-δ) - 2 * f 0)| ≤ M * δ ^ 2 / 2 := by
  have hpoly : ∀ x : ℝ, taylorWithinEval f 1 Set.univ 0 x = f 0 + deriv f 0 * x := fun x ↦ by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul,
      inv_one, pow_one, sub_zero, smul_eq_mul]
    ring
  have h_pos := abs_sub_taylor_symm (n := 1) hδ (abs_of_pos hδ) hf hbound
  have h_neg := abs_sub_taylor_symm (n := 1) hδ (by rw [abs_neg, abs_of_pos hδ]) hf hbound
  rw [hpoly δ] at h_pos
  rw [hpoly (-δ)] at h_neg
  have h_id : (1 / 2 : ℝ) * (f δ + f (-δ) - 2 * f 0) =
      (1 / 2 : ℝ) * ((f δ - (f 0 + deriv f 0 * δ)) + (f (-δ) - (f 0 + deriv f 0 * (-δ)))) := by
    ring
  rw [h_id, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have htri := abs_add_le (f δ - (f 0 + deriv f 0 * δ)) (f (-δ) - (f 0 + deriv f 0 * (-δ)))
  norm_num [Nat.factorial] at h_pos h_neg
  rw [mul_neg] at htri ⊢
  linarith

private lemma symmetric_second_diff_sub_le_of_iteratedDeriv_three {f : ℝ → ℝ} {δ M : ℝ}
    (hδ : 0 < δ) (hf : ∀ u ∈ Set.Icc (-δ) δ, ContDiffAt ℝ 3 f u)
    (hbound : ∀ u ∈ Set.Ioo (-δ) δ, |iteratedDeriv 3 f u| ≤ M) :
    |(1 / 2 : ℝ) * (f δ + f (-δ) - 2 * f 0) - (1 / 2 : ℝ) * deriv (deriv f) 0 * δ ^ 2| ≤
      M * δ ^ 3 / 6 := by
  have h_pos := abs_sub_taylor_symm (n := 2) hδ (abs_of_pos hδ) hf hbound
  have h_neg := abs_sub_taylor_symm (n := 2) hδ (by rw [abs_neg, abs_of_pos hδ]) hf hbound
  rw [TauCeti.taylorWithinEval_univ_two] at h_pos h_neg
  have h_id :
      (1 / 2 : ℝ) * (f δ + f (-δ) - 2 * f 0) - (1 / 2 : ℝ) * deriv (deriv f) 0 * δ ^ 2 =
        (1 / 2 : ℝ) * ((f δ - (f 0 + deriv f 0 * δ + 1 / 2 * deriv (deriv f) 0 * δ ^ 2)) +
          (f (-δ) - (f 0 + deriv f 0 * (-δ) + 1 / 2 * deriv (deriv f) 0 * (-δ) ^ 2))) := by
    ring
  rw [h_id, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have htri := abs_add_le
    (f δ - (f 0 + deriv f 0 * δ + 1 / 2 * deriv (deriv f) 0 * δ ^ 2))
    (f (-δ) - (f 0 + deriv f 0 * (-δ) + 1 / 2 * deriv (deriv f) 0 * (-δ) ^ 2))
  norm_num [Nat.factorial] at h_pos h_neg
  rw [mul_neg, neg_sq] at htri ⊢
  linarith

private noncomputable def kummerMExpKernel (H₁ d α β s : ℝ) : ℝ :=
  Real.exp (H₁ * s) * Real.kummerM α (α + β) (d * s)

private noncomputable def kummerMLogKernel (H₁ d α β τ u : ℝ) : ℝ :=
  kummerMExpKernel H₁ d α β (2 * Real.log (τ + u))

private lemma contDiff_kummerMExpKernel (H₁ d : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContDiff ℝ ∞ (kummerMExpKernel H₁ d α β) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    ((Real.contDiff_kummerM α (add_natCast_ne_zero_of_pos (add_pos hα hβ))).comp
      (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_kummerMExpKernel (H₁ d : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    HasDerivAt (kummerMExpKernel H₁ d α β)
      (H₁ * kummerMExpKernel H₁ d α β s +
        d * (α / (α + β)) * kummerMExpKernel H₁ d (α + 1) β s) s := by
  have hb : 0 < α + β := add_pos hα hβ
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (H₁ * x)) (H₁ * Real.exp (H₁ * s)) s :=
    (((hasDerivAt_id s).const_mul H₁).exp).congr_deriv (by simp only [id_eq, mul_one]; ring)
  have hd_m : HasDerivAt (fun x : ℝ ↦ Real.kummerM α (α + β) (d * x))
      (d * (α / (α + β)) * Real.kummerM (α + 1) (α + β + 1) (d * s)) s :=
    ((Real.hasDerivAt_kummerM α (add_natCast_ne_zero_of_pos hb) (d * s)).comp s
      ((hasDerivAt_id s).const_mul d)).congr_deriv (by simp only [mul_one]; ring)
  refine (hd_exp.mul hd_m).congr_deriv ?_
  simp only [kummerMExpKernel, show α + 1 + β = α + β + 1 by ring]
  ring

private lemma deriv_kummerMExpKernel_eq (H₁ d : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    deriv (kummerMExpKernel H₁ d α β) = fun s : ℝ ↦
      H₁ * kummerMExpKernel H₁ d α β s +
        d * (α / (α + β)) * kummerMExpKernel H₁ d (α + 1) β s :=
  funext fun s ↦ (hasDerivAt_kummerMExpKernel H₁ d hα hβ s).deriv

private lemma deriv_deriv_kummerMExpKernel_eq (H₁ d : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    deriv (deriv (kummerMExpKernel H₁ d α β)) = fun s : ℝ ↦
      H₁ ^ 2 * kummerMExpKernel H₁ d α β s +
        2 * H₁ * d * (α / (α + β)) * kummerMExpKernel H₁ d (α + 1) β s +
        d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1)) *
          kummerMExpKernel H₁ d (α + 2) β s := by
  have hα1 : 0 < α + 1 := by linarith
  rw [deriv_kummerMExpKernel_eq H₁ d hα hβ]
  ext s
  have h1 := (hasDerivAt_kummerMExpKernel H₁ d hα hβ s).const_mul H₁
  have h2 := (hasDerivAt_kummerMExpKernel H₁ d hα1 hβ s).const_mul (d * (α / (α + β)))
  change deriv ((fun y : ℝ ↦ H₁ * kummerMExpKernel H₁ d α β y) +
      fun y : ℝ ↦ d * (α / (α + β)) * kummerMExpKernel H₁ d (α + 1) β y) s = _
  rw [(h1.add h2).deriv, show α + 1 + 1 = α + 2 by ring, show α + 1 + β = α + β + 1 by ring]
  ring

private lemma iteratedDeriv_three_kummerMExpKernel_eq (H₁ d : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    iteratedDeriv 3 (kummerMExpKernel H₁ d α β) = fun s : ℝ ↦
      H₁ ^ 3 * kummerMExpKernel H₁ d α β s +
        3 * H₁ ^ 2 * d * (α / (α + β)) * kummerMExpKernel H₁ d (α + 1) β s +
        3 * H₁ * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1)) *
          kummerMExpKernel H₁ d (α + 2) β s +
        d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * ((α + 2) / (α + β + 2)) *
          kummerMExpKernel H₁ d (α + 3) β s := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_deriv_kummerMExpKernel_eq H₁ d hα hβ]
  ext s
  have h1 := (hasDerivAt_kummerMExpKernel H₁ d hα hβ s).const_mul (H₁ ^ 2)
  have h2 := (hasDerivAt_kummerMExpKernel H₁ d hα1 hβ s).const_mul
    (2 * H₁ * d * (α / (α + β)))
  have h3 := (hasDerivAt_kummerMExpKernel H₁ d hα2 hβ s).const_mul
    (d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1)))
  change deriv (((fun y : ℝ ↦ H₁ ^ 2 * kummerMExpKernel H₁ d α β y) +
      fun y : ℝ ↦ 2 * H₁ * d * (α / (α + β)) * kummerMExpKernel H₁ d (α + 1) β y) +
      fun y : ℝ ↦ d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1)) *
        kummerMExpKernel H₁ d (α + 2) β y) s = _
  rw [((h1.add h2).add h3).deriv, show α + 1 + 1 = α + 2 by ring,
    show α + 1 + β = α + β + 1 by ring, show α + 2 + 1 = α + 3 by ring,
    show α + 2 + β = α + β + 2 by ring]
  ring

private lemma hasDerivAt_two_mul_log_add {τ u : ℝ} (hu : 0 < τ + u) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.log (τ + x)) (2 * (τ + u)⁻¹) u := by
  simpa [mul_one] using
    ((Real.hasDerivAt_log hu.ne').comp u ((hasDerivAt_id u).const_add τ)).const_mul 2

private lemma differentiable_deriv_kummerMExpKernel (H₁ d : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) : Differentiable ℝ (deriv (kummerMExpKernel H₁ d α β)) := by
  rw [deriv_kummerMExpKernel_eq H₁ d hα hβ]
  intro s
  exact (((hasDerivAt_kummerMExpKernel H₁ d hα hβ s).const_mul H₁).add
    ((hasDerivAt_kummerMExpKernel H₁ d (by linarith) hβ s).const_mul _)).differentiableAt

private lemma contDiffAt_kummerMLogKernel {H₁ d α β τ u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < τ + u) :
    ContDiffAt ℝ 3 (kummerMLogKernel H₁ d α β τ) u :=
  (((contDiff_kummerMExpKernel H₁ d hα hβ).of_le (by norm_num)).contDiffAt).comp u
    (contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr hu.ne').comp u (contDiffAt_const.add contDiffAt_id)))

private lemma hasDerivAt_kummerMLogKernel {H₁ d α β τ u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < τ + u) :
    HasDerivAt (kummerMLogKernel H₁ d α β τ)
      (2 * (τ + u)⁻¹ * deriv (kummerMExpKernel H₁ d α β) (2 * Real.log (τ + u))) u := by
  have hG_at := hasDerivAt_kummerMExpKernel H₁ d hα hβ (2 * Real.log (τ + u))
  exact ((hG_at.congr_deriv hG_at.deriv.symm).comp u (hasDerivAt_two_mul_log_add hu)).congr_deriv
    (by ring)

private lemma hasDerivAt_deriv_kummerMLogKernel {H₁ d α β τ u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < τ + u) :
    HasDerivAt (deriv (kummerMLogKernel H₁ d α β τ))
      ((τ + u)⁻¹ ^ 2 *
        (4 * deriv (deriv (kummerMExpKernel H₁ d α β)) (2 * Real.log (τ + u)) -
          2 * deriv (kummerMExpKernel H₁ d α β) (2 * Real.log (τ + u)))) u := by
  let G := kummerMExpKernel H₁ d α β
  have hopen : {x : ℝ | 0 < τ + x} ∈ 𝓝 u :=
    ((continuous_const.add continuous_id).isOpen_preimage _ isOpen_Ioi).mem_nhds hu
  have hev : deriv (kummerMLogKernel H₁ d α β τ) =ᶠ[𝓝 u]
      fun x : ℝ ↦ 2 * (τ + x)⁻¹ * deriv G (2 * Real.log (τ + x)) :=
    Filter.eventually_of_mem hopen fun x hx ↦ (hasDerivAt_kummerMLogKernel hα hβ hx).deriv
  have hd_inv : HasDerivAt (fun x : ℝ ↦ 2 * (τ + x)⁻¹) (-(2 * (τ + u)⁻¹ ^ 2)) u := by
    have h1 := ((hasDerivAt_inv hu.ne').comp u ((hasDerivAt_id u).const_add τ)).const_mul 2
    refine h1.congr_deriv ?_
    simp only [mul_one]; rw [← inv_pow]; ring
  have hd_G1 := (differentiable_deriv_kummerMExpKernel H₁ d hα hβ).differentiableAt.hasDerivAt.comp
    u (hasDerivAt_two_mul_log_add hu)
  exact ((hd_inv.mul hd_G1).congr_of_eventuallyEq hev).congr_deriv
    (by dsimp only [Function.comp_apply]; ring)

private lemma iteratedDeriv_three_kummerMLogKernel {H₁ d α β τ u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < τ + u) :
    iteratedDeriv 3 (kummerMLogKernel H₁ d α β τ) u =
      (τ + u)⁻¹ ^ 3 *
        (8 * iteratedDeriv 3 (kummerMExpKernel H₁ d α β) (2 * Real.log (τ + u)) -
          12 * deriv (deriv (kummerMExpKernel H₁ d α β)) (2 * Real.log (τ + u)) +
          4 * deriv (kummerMExpKernel H₁ d α β) (2 * Real.log (τ + u))) := by
  let G := kummerMExpKernel H₁ d α β
  have hG2 : Differentiable ℝ (deriv (deriv G)) := by
    rw [deriv_deriv_kummerMExpKernel_eq H₁ d hα hβ]
    intro s
    exact ((((hasDerivAt_kummerMExpKernel H₁ d hα hβ s).const_mul (H₁ ^ 2)).add
      ((hasDerivAt_kummerMExpKernel H₁ d (by linarith) hβ s).const_mul _)).add
      ((hasDerivAt_kummerMExpKernel H₁ d (by linarith) hβ s).const_mul _)).differentiableAt
  have hopen : {x : ℝ | 0 < τ + x} ∈ 𝓝 u :=
    ((continuous_const.add continuous_id).isOpen_preimage _ isOpen_Ioi).mem_nhds hu
  have hev : deriv (deriv (kummerMLogKernel H₁ d α β τ)) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (τ + x)⁻¹ ^ 2 *
        (4 * deriv (deriv G) (2 * Real.log (τ + x)) - 2 * deriv G (2 * Real.log (τ + x))) :=
    Filter.eventually_of_mem hopen fun x hx ↦ (hasDerivAt_deriv_kummerMLogKernel hα hβ hx).deriv
  have hd_inv2 : HasDerivAt (fun x : ℝ ↦ (τ + x)⁻¹ ^ 2) (-2 * (τ + u)⁻¹ ^ 3) u := by
    have h_inv := (hasDerivAt_inv hu.ne').comp u ((hasDerivAt_id u).const_add τ)
    refine ((hasDerivAt_pow 2 (τ + u)⁻¹).comp u h_inv).congr_deriv ?_
    simp only [mul_one, Nat.cast_ofNat]; rw [← inv_pow]; ring
  have hd_G2 : HasDerivAt (fun x : ℝ ↦ deriv (deriv G) (2 * Real.log (τ + x)))
      (iteratedDeriv 3 G (2 * Real.log (τ + u)) * (2 * (τ + u)⁻¹)) u := by
    have h3 : deriv (deriv (deriv G)) (2 * Real.log (τ + u)) =
        iteratedDeriv 3 G (2 * Real.log (τ + u)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h3]
    exact (hG2.differentiableAt.hasDerivAt).comp u (hasDerivAt_two_mul_log_add hu)
  have hd_G1 := (differentiable_deriv_kummerMExpKernel H₁ d hα hβ).differentiableAt.hasDerivAt.comp
    u (hasDerivAt_two_mul_log_add hu)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  refine (((hd_inv2.mul ((hd_G2.const_mul 4).sub (hd_G1.const_mul 2))).congr_of_eventuallyEq
    hev).congr_deriv ?_).deriv
  dsimp only [Pi.sub_apply, Function.comp_apply, G]
  ring

private lemma kummerMExpKernel_nonneg_and_le {H₁ H₂ α β y : ℝ}
    (hH : H₁ ≤ H₂) (hα : 0 < α) (hβ : 0 < β) (hy : 1 ≤ y) :
    0 ≤ kummerMExpKernel H₁ (H₂ - H₁) α β (2 * Real.log y) ∧
      kummerMExpKernel H₁ (H₂ - H₁) α β (2 * Real.log y) ≤ y ^ (2 * H₂) := by
  have hy0 : 0 < y := by linarith
  have hds0 : 0 ≤ (H₂ - H₁) * (2 * Real.log y) :=
    mul_nonneg (sub_nonneg.mpr hH) (mul_nonneg zero_le_two (Real.log_nonneg hy))
  refine ⟨mul_nonneg (Real.exp_pos _).le
    (Real.kummerM_pos hα (by linarith : α < α + β) _).le, ?_⟩
  calc kummerMExpKernel H₁ (H₂ - H₁) α β (2 * Real.log y)
      ≤ Real.exp (H₁ * (2 * Real.log y)) * Real.exp ((H₂ - H₁) * (2 * Real.log y)) :=
        mul_le_mul_of_nonneg_left
          (kummerM_le_exp_of_nonneg hα (by linarith : α < α + β) hds0) (Real.exp_pos _).le
    _ = Real.exp (Real.log y * (2 * H₂)) := by rw [← Real.exp_add]; congr 1; ring
    _ = y ^ (2 * H₂) := (Real.rpow_def_of_pos hy0 (2 * H₂)).symm

private lemma abs_four_sum_le {c₀ c₁ c₂ c₃ g₀ g₁ g₂ g₃ A₀ A₁ A₂ A₃ B : ℝ}
    (hc0 : |c₀| ≤ A₀) (hc1 : |c₁| ≤ A₁) (hc2 : |c₂| ≤ A₂) (hc3 : |c₃| ≤ A₃)
    (hg0 : 0 ≤ g₀ ∧ g₀ ≤ B) (hg1 : 0 ≤ g₁ ∧ g₁ ≤ B)
    (hg2 : 0 ≤ g₂ ∧ g₂ ≤ B) (hg3 : 0 ≤ g₃ ∧ g₃ ≤ B) :
    |c₀ * g₀ + c₁ * g₁ + c₂ * g₂ + c₃ * g₃| ≤ (A₀ + A₁ + A₂ + A₃) * B := by
  have hm : ∀ c g A : ℝ, |c| ≤ A → 0 ≤ g ∧ g ≤ B → |c * g| ≤ A * B := fun c g A hc hg ↦ by
    rw [abs_mul, abs_of_nonneg hg.1]
    exact mul_le_mul hc hg.2 hg.1 ((abs_nonneg _).trans hc)
  have ht1 := abs_add_le (c₀ * g₀ + c₁ * g₁ + c₂ * g₂) (c₃ * g₃)
  have ht2 := abs_add_le (c₀ * g₀ + c₁ * g₁) (c₂ * g₂)
  have ht3 := abs_add_le (c₀ * g₀) (c₁ * g₁)
  linarith [hm c₀ g₀ A₀ hc0 hg0, hm c₁ g₁ A₁ hc1 hg1, hm c₂ g₂ A₂ hc2 hg2, hm c₃ g₃ A₃ hc3 hg3]

private lemma abs_iteratedDeriv_three_kummerMLogKernel_le {H₁ H₂ α β : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hα : 0 < α) (hβ : 0 < β) :
    ∃ K > 0, ∀ τ u : ℝ, 1 ≤ τ + u →
      |iteratedDeriv 3 (kummerMLogKernel H₁ (H₂ - H₁) α β τ) u| ≤
        K * (τ + u) ^ (2 * H₂ - 3) := by
  let d := H₂ - H₁
  have hd : 0 < d := sub_pos.mpr hH
  let A₀ := 2 * H₁ ^ 3 + 3 * H₁ ^ 2 + H₁
  let A₁ := (6 * H₁ ^ 2 + 6 * H₁ + 1) * d * (α / (α + β))
  let A₂ := (6 * H₁ + 3) * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1))
  let A₃ := 2 * d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * ((α + 2) / (α + β + 2))
  let K := 4 * (A₀ + A₁ + A₂ + A₃)
  have hK : 0 < K := by dsimp [K, A₀, A₁, A₂, A₃]; positivity
  refine ⟨K, hK, fun τ u hy ↦ ?_⟩
  have hy0 : 0 < τ + u := by linarith
  rw [iteratedDeriv_three_kummerMLogKernel hα hβ hy0,
    iteratedDeriv_three_kummerMExpKernel_eq H₁ d hα hβ,
    deriv_deriv_kummerMExpKernel_eq H₁ d hα hβ,
    deriv_kummerMExpKernel_eq H₁ d hα hβ]
  dsimp only
  set s := 2 * Real.log (τ + u)
  have hG₀ := kummerMExpKernel_nonneg_and_le hH.le hα hβ hy
  have hG₁ := kummerMExpKernel_nonneg_and_le hH.le (by linarith : 0 < α + 1) hβ hy
  have hG₂ := kummerMExpKernel_nonneg_and_le hH.le (by linarith : 0 < α + 2) hβ hy
  have hG₃ := kummerMExpKernel_nonneg_and_le hH.le (by linarith : 0 < α + 3) hβ hy
  set G₀ := kummerMExpKernel H₁ (H₂ - H₁) α β s
  set G₁ := kummerMExpKernel H₁ (H₂ - H₁) (α + 1) β s
  set G₂ := kummerMExpKernel H₁ (H₂ - H₁) (α + 2) β s
  set G₃ := kummerMExpKernel H₁ (H₂ - H₁) (α + 3) β s
  have hcomb :
      8 * (H₁ ^ 3 * G₀ + 3 * H₁ ^ 2 * d * (α / (α + β)) * G₁ +
          3 * H₁ * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * G₂ +
          d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * ((α + 2) / (α + β + 2)) * G₃) -
        12 * (H₁ ^ 2 * G₀ + 2 * H₁ * d * (α / (α + β)) * G₁ +
          d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * G₂) +
        4 * (H₁ * G₀ + d * (α / (α + β)) * G₁) =
      (8 * H₁ ^ 3 - 12 * H₁ ^ 2 + 4 * H₁) * G₀ +
        ((24 * H₁ ^ 2 - 24 * H₁ + 4) * d * (α / (α + β))) * G₁ +
        ((24 * H₁ - 12) * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1))) * G₂ +
        (8 * d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * ((α + 2) / (α + β + 2))) * G₃ := by
    dsimp [d]; ring
  rw [hcomb, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hy0)]
  have hc0 : |8 * H₁ ^ 3 - 12 * H₁ ^ 2 + 4 * H₁| ≤ 4 * A₀ := by
    dsimp [A₀]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg H₁, pow_pos hH₁ 3]
  have hc1 : |(24 * H₁ ^ 2 - 24 * H₁ + 4) * d * (α / (α + β))| ≤ 4 * A₁ := by
    have hq : |24 * H₁ ^ 2 - 24 * H₁ + 4| ≤ 4 * (6 * H₁ ^ 2 + 6 * H₁ + 1) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg H₁]
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos (div_pos hα (add_pos hα hβ))]
    dsimp [A₁]; nlinarith [mul_pos hd (div_pos hα (add_pos hα hβ))]
  have hc2 : |(24 * H₁ - 12) * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1))| ≤ 4 * A₂ := by
    have hq : |24 * H₁ - 12| ≤ 4 * (6 * H₁ + 3) := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hd),
      abs_of_pos (div_pos hα (add_pos hα hβ)),
      abs_of_pos (div_pos (by linarith : 0 < α + 1) (by linarith : 0 < α + β + 1))]
    dsimp [A₂]
    nlinarith [mul_pos (mul_pos (sq_pos_of_pos hd) (div_pos hα (add_pos hα hβ)))
      (div_pos (by linarith : 0 < α + 1) (by linarith : 0 < α + β + 1))]
  have hc3 : |8 * d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) *
      ((α + 2) / (α + β + 2))| ≤ 4 * A₃ := by
    have hp : 0 < A₃ := by dsimp [A₃]; positivity
    rw [abs_of_pos (by dsimp [A₃] at hp; linarith)]; dsimp [A₃]; linarith
  have h_abs_comb :
      |(8 * H₁ ^ 3 - 12 * H₁ ^ 2 + 4 * H₁) * G₀ +
        ((24 * H₁ ^ 2 - 24 * H₁ + 4) * d * (α / (α + β))) * G₁ +
        ((24 * H₁ - 12) * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1))) * G₂ +
        (8 * d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * ((α + 2) / (α + β + 2))) * G₃| ≤
      K * (τ + u) ^ (2 * H₂) := by
    simpa only [K, show 4 * A₀ + 4 * A₁ + 4 * A₂ + 4 * A₃ = 4 * (A₀ + A₁ + A₂ + A₃) by ring] using
      abs_four_sum_le hc0 hc1 hc2 hc3 hG₀ hG₁ hG₂ hG₃
  calc (τ + u)⁻¹ ^ 3 *
        |(8 * H₁ ^ 3 - 12 * H₁ ^ 2 + 4 * H₁) * G₀ +
          ((24 * H₁ ^ 2 - 24 * H₁ + 4) * d * (α / (α + β))) * G₁ +
          ((24 * H₁ - 12) * d ^ 2 * (α / (α + β)) * ((α + 1) / (α + β + 1))) * G₂ +
          (8 * d ^ 3 * (α / (α + β)) * ((α + 1) / (α + β + 1)) * ((α + 2) / (α + β + 2))) * G₃|
      ≤ (τ + u)⁻¹ ^ 3 * (K * (τ + u) ^ (2 * H₂)) := by gcongr
    _ = K * ((τ + u) ^ (2 * H₂) * ((τ + u) ^ (3 : ℕ))⁻¹) := by rw [inv_pow]; ring
    _ = K * (τ + u) ^ (2 * H₂ - 3) := by
        rw [← Real.rpow_natCast (τ + u) 3, ← div_eq_mul_inv, ← Real.rpow_sub hy0, Nat.cast_ofNat]

private lemma measurable_fgnACVF (τ Δ : ℝ) : Measurable (fun h : ℝ ↦ fgnACVF h τ Δ) := by
  simp only [fgnACVF_def]
  fun_prop

private lemma rpow_two_mul_le_max {x h Δ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * Δ)
    (hh0 : 0 < h) (hh1 : h < 1) : x ^ (2 * h) ≤ max 1 ((2 * Δ) ^ (2 : ℝ)) := by
  rcases le_or_gt x 1 with hle | hgt
  · exact (Real.rpow_le_one hx0 hle (by linarith)).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow hx0 hx (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 2 * h ≤ 2))).trans
      (le_max_right _ _)

private lemma abs_fgnACVF_zero_le {h Δ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hΔ : 0 < Δ) :
    |fgnACVF h 0 Δ| ≤ 2 * max 1 ((2 * Δ) ^ (2 : ℝ)) := by
  have hb1 := rpow_two_mul_le_max hΔ.le (by linarith : Δ ≤ 2 * Δ) hh0 hh1
  have hnn : (0 : ℝ) ≤ max 1 ((2 * Δ) ^ (2 : ℝ)) := by positivity
  simp only [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
    Real.zero_rpow (by linarith : 2 * h ≠ 0), mul_zero, sub_zero, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (by positivity : 0 ≤ Δ ^ (2 * h) + Δ ^ (2 * h))]
  linarith

private lemma abs_fgnACVF_le_of_lt {h τ Δ : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hτ0 : 0 < τ) (hΔ : 0 < Δ) (hτ_lt : τ < Δ) :
    |fgnACVF h τ Δ| ≤ 2 * max 1 ((2 * Δ) ^ (2 : ℝ)) := by
  have hb2 := rpow_two_mul_le_max (by linarith) (by linarith : τ + Δ ≤ 2 * Δ) hh0 hh1
  have hb3 := rpow_two_mul_le_max (abs_nonneg _)
    (by rw [abs_of_neg (by linarith)]; linarith : |τ - Δ| ≤ 2 * Δ) hh0 hh1
  have hb4 := rpow_two_mul_le_max hτ0.le (by linarith : τ ≤ 2 * Δ) hh0 hh1
  simp only [fgnACVF_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h1 := abs_sub ((τ + Δ) ^ (2 * h) + |τ - Δ| ^ (2 * h)) (2 * τ ^ (2 * h))
  rw [abs_of_nonneg (by positivity : 0 ≤ (τ + Δ) ^ (2 * h) + |τ - Δ| ^ (2 * h)),
    abs_of_nonneg (by positivity : 0 ≤ 2 * τ ^ (2 * h))] at h1
  linarith

private lemma abs_fgnACVF_zero_sub_le {h τ Δ : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hτ0 : 0 < τ) (hΔ : 0 < Δ) (hτ_lt : τ < Δ) :
    |fgnACVF h 0 Δ - fgnACVF h τ Δ| ≤ 4 * max 1 ((2 * Δ) ^ (2 : ℝ)) :=
  (abs_sub _ _).trans (by
    linarith [abs_fgnACVF_zero_le hh0 hh1 hΔ, abs_fgnACVF_le_of_lt hh0 hh1 hτ0 hΔ hτ_lt])

/-! ### Appendix D increment ACVF asymptotics on `[H₁, H₂]` -/

section BetaACVFAsymptotics

/-- **Short-lag (`τ → 0+`) ACVF asymptotic for scaled Beta distribution on `[H₁, H₂]`**
(Appendix D, ll. 965–967):
`(C_ℋ(0, Δ) - C_ℋ(τ, Δ)) / (τ^{2 H₁} {}_1 F_1(α, α + β, 2 (H₂ - H₁) log τ)) → 1` as `τ → 0+`. -/
theorem betaIntervalHurstMeasure_fbmreACVF_shortLag_tendsto {H₁ H₂ α β Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) :
    Tendsto
      (fun τ : ℝ ↦ (fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) 0 Δ -
        fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ) /
        (τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let μ := betaIntervalHurstMeasure H₁ H₂ α β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_betaIntervalHurstMeasure hα hβ H₁ H₂
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  have h_supp := betaIntervalHurstMeasure_compl_Ioo_zero_one_eq_zero hH₁.le hH hH₂.le α β
  have hae : ∀ᵐ h ∂μ, h ∈ Set.Ioo (0 : ℝ) 1 := by rwa [ae_iff]
  obtain ⟨c, hc_pos, _, _, h_kum_bd⟩ := Real.exists_bounds_kummerM_neg hα (by linarith : α < α + β)
  let M_Δ : ℝ := 2 * max 1 ((Δ / 2) ^ (-2 : ℝ))
  have hM_pos : 0 < M_Δ := by dsimp [M_Δ]; positivity
  have h_rem_bd : ∀ τ : ℝ, 0 < τ → τ ≤ Δ / 2 →
      |(fbmreACVF μ 0 Δ - fbmreACVF μ τ Δ) -
        τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)| ≤
      (M_Δ / 2) * τ ^ 2 := by
    intro τ hτ0 hτ_half
    have hτ_lt : τ < Δ := by linarith
    have hint_diff : Integrable (fun h : ℝ ↦ fgnACVF h 0 Δ - fgnACVF h τ Δ) μ := by
      refine Integrable.mono' (integrable_const (4 * max 1 ((2 * Δ) ^ (2 : ℝ))))
        ((measurable_fgnACVF 0 Δ).sub (measurable_fgnACVF τ Δ)).aestronglyMeasurable ?_
      filter_upwards [hae] with h hh
      exact abs_fgnACVF_zero_sub_le hh.1 hh.2 hτ0 hΔ hτ_lt
    have h_diff_int :
        (fbmreACVF μ 0 Δ - fbmreACVF μ τ Δ) -
          τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) =
        -∫ h, (1 / 2 : ℝ) * ((Δ + τ) ^ (2 * h) + (Δ - τ) ^ (2 * h) - 2 * Δ ^ (2 * h)) ∂μ := by
      have h_int_acvf : fbmreACVF μ 0 Δ - fbmreACVF μ τ Δ =
          ∫ h, (fgnACVF h 0 Δ - fgnACVF h τ Δ) ∂μ := by
        rw [fbmreACVF_apply, fbmreACVF_apply, ← integral_sub]
        · refine Integrable.mono' (integrable_const (2 * max 1 ((2 * Δ) ^ (2 : ℝ))))
            (measurable_fgnACVF 0 Δ).aestronglyMeasurable ?_
          filter_upwards [hae] with h hh
          exact abs_fgnACVF_zero_le hh.1 hh.2 hΔ
        · refine Integrable.mono' (integrable_const (2 * max 1 ((2 * Δ) ^ (2 : ℝ))))
            (measurable_fgnACVF τ Δ).aestronglyMeasurable ?_
          filter_upwards [hae] with h hh
          exact abs_fgnACVF_le_of_lt hh.1 hh.2 hτ0 hΔ hτ_lt
      rw [h_int_acvf, ← betaIntervalHurstMeasure_fbmreMSD hα hβ hτ0, fbmreMSD_apply,
        mgf, ← integral_neg]
      simp only [id_eq]
      rw [← integral_sub hint_diff (integrable_exp_mul_id_of_supported_Ioo h_supp _)]
      refine integral_congr_ae ?_
      filter_upwards [hae] with h hh
      simp only [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
        Real.zero_rpow (by linarith [hh.1] : 2 * h ≠ 0), mul_zero, sub_zero]
      rw [abs_of_neg (by linarith : τ - Δ < 0), neg_sub, add_comm τ Δ,
        show (2 * Real.log τ) * h = Real.log τ * (2 * h) by ring, ← Real.rpow_def_of_pos hτ0]
      ring
    rw [h_diff_int, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (M_Δ / 2) * τ ^ 2) ?_).trans ?_
    · filter_upwards [hae] with h hh
      rw [Real.norm_eq_abs]
      let g : ℝ → ℝ := fun u ↦ (Δ + u) ^ (2 * h)
      have hg_smooth : ∀ u ∈ Set.Icc (-τ) τ, ContDiffAt ℝ 2 g u := fun u hu ↦
        ContDiffAt.rpow_const_of_ne (contDiffAt_const.add contDiffAt_id) (by linarith [hu.1])
      have hg_d2 : ∀ u ∈ Set.Ioo (-τ) τ, |iteratedDeriv 2 g u| ≤ M_Δ := by
        intro u hu
        have hu_pos : 0 < Δ + u := by linarith [hu.1]
        have hd1 : deriv g =ᶠ[𝓝 u] fun x : ℝ ↦ 2 * h * (Δ + x) ^ (2 * h - 1) := by
          filter_upwards [(continuous_const.add continuous_id).isOpen_preimage _ isOpen_Ioi
            |>.mem_nhds hu_pos] with x hx
          exact (by simpa [g] using ((hasDerivAt_id x).const_add Δ).rpow_const (Or.inl hx.ne') :
            HasDerivAt g (2 * h * (Δ + x) ^ (2 * h - 1)) x).deriv
        have hd2_at : HasDerivAt (fun x : ℝ ↦ 2 * h * (Δ + x) ^ (2 * h - 1))
            (2 * h * ((2 * h - 1) * (Δ + u) ^ (2 * h - 1 - 1))) u := by
          simpa [one_mul] using
            (((hasDerivAt_id u).const_add Δ).rpow_const (Or.inl hu_pos.ne')).const_mul (2 * h)
        rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_at.congr_of_eventuallyEq hd1).deriv,
          abs_mul, abs_of_pos (by linarith [hh.1] : 0 < 2 * h),
          abs_mul (2 * h - 1), abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
        have h_coeff : |2 * h - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
        have h_pow_le : (Δ + u) ^ (2 * h - 1 - 1) ≤ max 1 ((Δ / 2) ^ (-2 : ℝ)) := by
          have hexp_neg : 2 * h - 1 - 1 < 0 := by linarith [hh.2]
          have hstep1 : (Δ + u) ^ (2 * h - 1 - 1) ≤ (Δ / 2) ^ (2 * h - 1 - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.1]) hexp_neg.le
          rcases le_or_gt (Δ / 2) 1 with hle | hgt
          · exact (hstep1.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) hle
              (by linarith [hh.1]))).trans (le_max_right _ _)
          · exact (hstep1.trans
              (Real.rpow_le_one_of_one_le_of_nonpos hgt.le hexp_neg.le)).trans (le_max_left _ _)
        dsimp [M_Δ]
        have hpow_nn : 0 ≤ (Δ + u) ^ (2 * h - 1 - 1) := (Real.rpow_pos_of_pos hu_pos _).le
        have hcoeff_nn : 0 ≤ |2 * h - 1| := abs_nonneg _
        calc 2 * h * (|2 * h - 1| * (Δ + u) ^ (2 * h - 1 - 1))
            ≤ 2 * 1 * (1 * max 1 ((Δ / 2) ^ (-2 : ℝ))) := by gcongr; exact hh.2.le
          _ = 2 * max 1 ((Δ / 2) ^ (-2 : ℝ)) := by ring
      simpa [g, sub_eq_add_neg, mul_div_right_comm] using
        symmetric_second_diff_le_of_iteratedDeriv_two hτ0 hg_smooth hg_d2
    · simp [measureReal_def]
  have h_err_tendsto :
      Tendsto (fun τ : ℝ ↦ (M_Δ / (2 * c)) *
          (τ ^ (2 - 2 * H₁) * (1 + 2 * (H₂ - H₁) * Real.log (1 / τ)) ^ α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_mul_log_inv_rpow_nhdsGT_zero (by linarith : 0 < 2 - 2 * H₁)
      (mul_pos two_pos hba) hα).const_mul (M_Δ / (2 * c))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err_tendsto
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ),
    Ioo_mem_nhdsGT (half_pos hΔ)] with τ (hτ0 : 0 < τ) hτ1 hτ_half
  have hlog0 : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr hτ1.2.le)
  have hu0 : 0 ≤ 2 * (H₂ - H₁) * Real.log (1 / τ) := mul_nonneg (by positivity) hlog0
  have hkum_lo : c * (1 + 2 * (H₂ - H₁) * Real.log (1 / τ)) ^ (-α) ≤
      Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) := by
    have h1 := (h_kum_bd (2 * (H₂ - H₁) * Real.log (1 / τ)) hu0).1
    rwa [show -(2 * (H₂ - H₁) * Real.log (1 / τ)) = 2 * (H₂ - H₁) * Real.log τ by
      rw [one_div, Real.log_inv]; ring] at h1
  have hden_pos : 0 < τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) :=
    mul_pos (Real.rpow_pos_of_pos hτ0 _) (Real.kummerM_pos hα (by linarith) _)
  rw [Real.norm_eq_abs, show (fbmreACVF μ 0 Δ - fbmreACVF μ τ Δ) /
      (τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)) - 1 =
      ((fbmreACVF μ 0 Δ - fbmreACVF μ τ Δ) -
        τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)) /
        (τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)) by
      conv_rhs => rw [sub_div, div_self hden_pos.ne'], abs_div, abs_of_pos hden_pos]
  have h_den_ge : c * (τ ^ (2 * H₁) * (1 + 2 * (H₂ - H₁) * Real.log (1 / τ)) ^ (-α)) ≤
      τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) := by
    have hmul := mul_le_mul_of_nonneg_left hkum_lo (Real.rpow_pos_of_pos hτ0 (2 * H₁)).le
    linarith
  have h1c_pos : 0 < 1 + 2 * (H₂ - H₁) * Real.log (1 / τ) := by linarith
  calc |(fbmreACVF μ 0 Δ - fbmreACVF μ τ Δ) -
        τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)| /
        (τ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ))
      ≤ ((M_Δ / 2) * τ ^ 2) /
          (c * (τ ^ (2 * H₁) * (1 + 2 * (H₂ - H₁) * Real.log (1 / τ)) ^ (-α))) :=
        div_le_div₀ (by positivity) (h_rem_bd τ hτ0 hτ_half.2.le)
          (mul_pos hc_pos (mul_pos (Real.rpow_pos_of_pos hτ0 _) (Real.rpow_pos_of_pos h1c_pos _)))
          h_den_ge
    _ = (M_Δ / (2 * c)) * (τ ^ (2 - 2 * H₁) * (1 + 2 * (H₂ - H₁) * Real.log (1 / τ)) ^ α) := by
        rw [Real.rpow_sub hτ0, Real.rpow_neg h1c_pos.le, Real.rpow_two]
        field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hτ0 (2 * H₁)).ne',
          (Real.rpow_pos_of_pos h1c_pos α).ne']

/-- **Short-lag (`τ → 0+`) logarithmic ACVF asymptotic for scaled Beta distribution on `[H₁, H₂]`**
(Appendix D, ll. 969–973, covering `0 < Δ < 1` and all `Δ > 0`):
`(C_ℋ(0, Δ) - C_ℋ(τ, Δ)) / (Γ(α + β) / (Γ(β) (2 (H₂ - H₁))^α) * (τ^{2 H₁} / log^α(1 / τ))) → 1`
as `τ → 0+`. -/
theorem betaIntervalHurstMeasure_fbmreACVF_shortLag_log_tendsto {H₁ H₂ α β Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) :
    Tendsto
      (fun τ : ℝ ↦ (fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) 0 Δ -
        fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ) /
        (Real.Gamma (α + β) / (Real.Gamma β * (2 * (H₂ - H₁)) ^ α) *
          (τ ^ (2 * H₁) / (Real.log (1 / τ)) ^ α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  have hprod := (betaIntervalHurstMeasure_fbmreACVF_shortLag_tendsto hH₁ hH hH₂ hα hβ hΔ).mul
    (betaIntervalHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero hH hα hβ)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ (hτ0 : 0 < τ) hτ1
  have hlog_pos : 0 < Real.log (1 / τ) := Real.log_pos ((one_lt_div hτ0).mpr hτ1.2)
  rw [betaIntervalHurstMeasure_fbmreMSD hα hβ hτ0,
    Real.mul_rpow (mul_pos two_pos hba).le hlog_pos.le,
    div_mul_div_cancel₀ (mul_ne_zero (Real.rpow_pos_of_pos hτ0 _).ne'
      (Real.kummerM_pos hα (by linarith) _).ne')]
  congr 1
  field_simp [(Real.Gamma_pos_of_pos hβ).ne',
    (Real.rpow_pos_of_pos (mul_pos two_pos hba) α).ne',
    (Real.rpow_pos_of_pos hlog_pos α).ne']

/-- **Large-step (`Δ → ∞`) zero-lag ACVF asymptotic for scaled Beta distribution on `[H₁, H₂]`**
(Appendix D, ll. 975–978):
`C_ℋ(0, Δ) / (Γ(α + β) / (Γ(α) (2 (H₂ - H₁))^β) * Δ^{2 H₂} / (log Δ)^β) → 1` as `Δ → ∞`
(with `Γ(α)` in the denominator; see `## Formalization Notes` in
`Papers/arxiv_2206_03818/README.md`). -/
theorem betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto {H₁ H₂ α β : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ < H₂) (hH₂ : H₂ ≤ 1) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto
      (fun Δ : ℝ ↦ fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) 0 Δ /
        (Real.Gamma (α + β) / (Real.Gamma α * (2 * (H₂ - H₁)) ^ β) *
          Δ ^ (2 * H₂) / (Real.log Δ) ^ β))
      atTop (nhds 1) := by
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  refine (betaIntervalHurstMeasure_fbmreMSD_tendsto_atTop hH hα hβ).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
  have hΔ0 : 0 < Δ := zero_lt_one.trans hΔ1
  have hlog_pos : 0 < Real.log Δ := Real.log_pos hΔ1
  rw [betaIntervalHurstMeasure_fbmreACVF_zero hH₁ hH hH₂ hα hβ hΔ0,
    ← betaIntervalHurstMeasure_fbmreMSD hα hβ hΔ0,
    Real.mul_rpow (mul_pos two_pos hba).le hlog_pos.le]
  congr 1
  field_simp [(Real.Gamma_pos_of_pos hα).ne',
    (Real.rpow_pos_of_pos (mul_pos two_pos hba) β).ne',
    (Real.rpow_pos_of_pos hlog_pos β).ne']

/-- **Large-step (`Δ → ∞`) ACVF asymptotic for scaled Beta distribution on `[H₁, H₂]` at
arbitrary positive lag `τ > 0`** (Appendix D, ll. 975–978):
`C_ℋ(τ, Δ) / (Γ(α + β) / (Γ(α) (2 (H₂ - H₁))^β) * Δ^{2 H₂} / (log Δ)^β) → 1` as `Δ → ∞`
(with `Γ(α)` in the denominator; see `## Formalization Notes` in
`Papers/arxiv_2206_03818/README.md`). -/
theorem betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto_of_pos {H₁ H₂ α β τ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ < H₂) (hH₂ : H₂ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto
      (fun Δ : ℝ ↦ fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ /
        (Real.Gamma (α + β) / (Real.Gamma α * (2 * (H₂ - H₁)) ^ β) *
          Δ ^ (2 * H₂) / (Real.log Δ) ^ β))
      atTop (nhds 1) := by
  let μ := betaIntervalHurstMeasure H₁ H₂ α β
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  have hH₂_pos : 0 < H₂ := lt_of_le_of_lt hH₁ hH
  let C_pref : ℝ := Real.Gamma (α + β) / (Real.Gamma α * (2 * (H₂ - H₁)) ^ β)
  let L : ℝ → ℝ := fun x ↦ C_pref * x ^ (2 * H₂) / (Real.log x) ^ β
  have hC_pos : 0 < C_pref :=
    div_pos (Real.Gamma_pos_of_pos (add_pos hα hβ))
      (mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos (mul_pos two_pos hba) _))
  have h_msd_L : Tendsto (fun x : ℝ ↦ fbmreMSD μ x / L x) atTop (nhds 1) := by
    refine (betaIntervalHurstMeasure_fbmreMSD_tendsto_atTop hH hα hβ).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    dsimp only [μ, L, C_pref]
    rw [Real.mul_rpow (mul_pos two_pos hba).le hlog_pos.le]
    field_simp [(Real.Gamma_pos_of_pos hα).ne',
      (Real.rpow_pos_of_pos (mul_pos two_pos hba) β).ne',
      (Real.rpow_pos_of_pos hlog_pos β).ne']
  have h_shift_pow : ∀ c : ℝ,
      Tendsto (fun Δ : ℝ ↦ (Δ + c) ^ (2 * H₂) / Δ ^ (2 * H₂)) atTop (nhds 1) := fun c ↦ by
    have h1 : Tendsto (fun Δ : ℝ ↦ 1 + c * Δ⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    have h2 : Tendsto (fun Δ : ℝ ↦ (1 + c * Δ⁻¹) ^ (2 * H₂)) atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (continuousAt_rpow_const 1 (2 * H₂) (Or.inl one_ne_zero)).tendsto.comp h1
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-c))] with Δ hΔ
    have hΔ0 : 0 < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    have hΔc : 0 < Δ + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hΔ]
    rw [show 1 + c * Δ⁻¹ = (Δ + c) / Δ by field_simp [hΔ0.ne'], Real.div_rpow hΔc.le hΔ0.le]
  have h_shift_log : ∀ c : ℝ,
      Tendsto (fun Δ : ℝ ↦ (Real.log (Δ + c) / Real.log Δ) ^ β) atTop (nhds 1) := fun c ↦ by
    have h1 : Tendsto (fun Δ : ℝ ↦ 1 + c * Δ⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    have hlog1 : Tendsto (fun Δ : ℝ ↦ Real.log (1 + c * Δ⁻¹)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hquo : Tendsto (fun Δ : ℝ ↦ 1 + Real.log (1 + c * Δ⁻¹) / Real.log Δ) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hlog1.div_atTop Real.tendsto_log_atTop)
    have hpow : Tendsto (fun Δ : ℝ ↦ (1 + Real.log (1 + c * Δ⁻¹) / Real.log Δ) ^ β)
        atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp hquo
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (-c))] with Δ hΔ
    have hΔ1 : 1 < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    have hΔ0 : 0 < Δ := zero_lt_one.trans hΔ1
    have hΔc : 0 < Δ + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hΔ]
    rw [show 1 + c * Δ⁻¹ = (Δ + c) / Δ by field_simp [hΔ0.ne'], Real.log_div hΔc.ne' hΔ0.ne']
    congr 1; field_simp [(Real.log_pos hΔ1).ne']; ring
  have h_term : ∀ c : ℝ, Tendsto (fun Δ : ℝ ↦ fbmreMSD μ (Δ + c) / L Δ) atTop (nhds 1) := fun c ↦ by
    have h_rat := ((h_msd_L.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).mul
      (h_shift_pow c)).div (h_shift_log c) one_ne_zero
    rw [one_mul, div_one] at h_rat
    refine h_rat.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (1 - c))] with Δ hΔ
    have hΔ1 : 1 < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    have hΔ0 : 0 < Δ := zero_lt_one.trans hΔ1
    have hΔc1 : 1 < Δ + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hΔ]
    have hΔc0 : 0 < Δ + c := zero_lt_one.trans hΔc1
    dsimp only [Function.comp_def, Pi.div_apply, id_eq, L]
    rw [Real.div_rpow (Real.log_pos hΔc1).le (Real.log_pos hΔ1).le]
    field_simp [hC_pos.ne', (Real.log_pos hΔ1).ne', (Real.log_pos hΔc1).ne',
      (Real.rpow_pos_of_pos hΔ0 (2 * H₂)).ne', (Real.rpow_pos_of_pos hΔc0 (2 * H₂)).ne',
      (Real.rpow_pos_of_pos (Real.log_pos hΔ1) β).ne',
      (Real.rpow_pos_of_pos (Real.log_pos hΔc1) β).ne']
  have h_const_zero : Tendsto (fun Δ : ℝ ↦ fbmreMSD μ τ / L Δ) atTop (nhds 0) := by
    have h0 := (tendsto_log_rpow_div_rpow_atTop (mul_pos two_pos hH₂_pos) hβ).const_mul
      (fbmreMSD μ τ / C_pref)
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
    have hΔ0 : 0 < Δ := zero_lt_one.trans hΔ1
    dsimp only [L]
    field_simp [hC_pos.ne', (Real.rpow_pos_of_pos hΔ0 (2 * H₂)).ne',
      (Real.rpow_pos_of_pos (Real.log_pos hΔ1) β).ne']
  have h_comb := (((h_term τ).add (h_term (-τ))).mul_const (1 / 2 : ℝ)).sub h_const_zero
  rw [show ((1 : ℝ) + 1) * (1 / 2 : ℝ) - 0 = 1 by norm_num] at h_comb
  refine h_comb.congr' ?_
  filter_upwards [eventually_gt_atTop (τ + 1)] with Δ hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hacvf : fbmreACVF μ τ Δ =
      (1 / 2 : ℝ) * (fbmreMSD μ (Δ + τ) + fbmreMSD μ (Δ + -τ)) - fbmreMSD μ τ := by
    dsimp only [μ]
    rw [betaIntervalHurstMeasure_fbmreACVF hH₁ hH hH₂ hα hβ hτ hΔ0 (by linarith),
      abs_of_neg (by linarith : τ - Δ < 0), neg_sub, add_comm τ Δ, ← sub_eq_add_neg,
      mul_assoc 2 (τ ^ (2 * H₁)) _,
      ← betaIntervalHurstMeasure_fbmreMSD hα hβ (by linarith : 0 < Δ + τ),
      ← betaIntervalHurstMeasure_fbmreMSD hα hβ (by linarith : 0 < Δ - τ),
      ← betaIntervalHurstMeasure_fbmreMSD hα hβ hτ]
    ring
  dsimp only [L, C_pref] at hacvf ⊢
  rw [hacvf]; ring

/-- **Two-factor large-step (`Δ ≫ τ ≫ 1`) ACVF asymptotic for scaled Beta distribution on
`[H₁, H₂]`** (Appendix D, ll. 975–978): for `1 < τ`, as `Δ → ∞`,
`C_ℋ(τ, Δ) / (Γ(α + β) / (Γ(α) (2 (H₂ - H₁))^β) * (Δ^{2 H₂} / (log Δ)^β) *`
`(1 - (τ / Δ)^{2 H₂} ((log Δ)^β / (log τ)^β))) → 1` (with `Γ(α)` in the denominator; see
`## Formalization Notes` in `Papers/arxiv_2206_03818/README.md`). -/
theorem betaIntervalHurstMeasure_fbmreACVF_largeDelta_twoFactor_tendsto {H₁ H₂ α β τ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ < H₂) (hH₂ : H₂ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hτ : 1 < τ) :
    Tendsto
      (fun Δ : ℝ ↦ fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ /
        (Real.Gamma (α + β) / (Real.Gamma α * (2 * (H₂ - H₁)) ^ β) *
          (Δ ^ (2 * H₂) / (Real.log Δ) ^ β) *
          (1 - (τ / Δ) ^ (2 * H₂) * ((Real.log Δ) ^ β / (Real.log τ) ^ β))))
      atTop (nhds 1) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hH₂_pos : 0 < H₂ := lt_of_le_of_lt hH₁ hH
  have h_lead := betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto_of_pos
    hH₁ hH hH₂ hα hβ hτ0
  have h_bracket : Tendsto
      (fun Δ : ℝ ↦ 1 - (τ / Δ) ^ (2 * H₂) * ((Real.log Δ) ^ β / (Real.log τ) ^ β))
      atTop (nhds 1) := by
    have h0 := (tendsto_log_rpow_div_rpow_atTop (mul_pos two_pos hH₂_pos) hβ).const_mul
      (τ ^ (2 * H₂) / (Real.log τ) ^ β)
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
    rw [Real.div_rpow hτ0.le (zero_lt_one.trans hΔ1).le]
    ring
  have h_div := h_lead.div h_bracket one_ne_zero
  rw [div_one] at h_div
  refine h_div.congr fun Δ ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_div]
  exact congr_arg₂ (· / ·) rfl (congr_arg₂ (· * ·) (mul_div_assoc _ _ _) rfl)

/-- **Three-term long-lag (`τ → ∞`) ACVF asymptotic expansion for scaled Beta distribution on
`[H₁, H₂]` (`\label{beta_app3}`, ll. 982–984)**:
for `0 < H₁ < H₂ < 1`, `0 < α`, `0 < β`, and `0 < Δ`, there exists `C > 0` such that eventually
as `τ → ∞`,
`|C_ℋ(τ, Δ) - (Δ^2 / τ^{2 - 2 H₁}) * (H₁ (2 H₁ - 1) M₀ + (H₂ - H₁) (4 H₁ - 1) α / (α + β) M₁`
`+ 2 (H₂ - H₁)^2 α (α + 1) / ((α + β)(α + β + 1)) M₂)| ≤ C * (Δ^3 / τ^{3 - 2 H₂})`.
See `## Formalization Notes` in `Papers/arxiv_2206_03818/README.md` for the binomial expansion
coefficients `(4 H₁ - 1)` and `2 (H₂ - H₁)^2`. -/
theorem betaIntervalHurstMeasure_fbmreACVF_longLag_threeTerm_bound {H₁ H₂ α β Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) :
    ∃ C > 0, ∀ᶠ τ : ℝ in atTop,
      |fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ -
        (Δ ^ 2 / τ ^ (2 - 2 * H₁)) *
          (H₁ * (2 * H₁ - 1) *
              Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) +
            (H₂ - H₁) * (4 * H₁ - 1) * α / (α + β) *
              Real.kummerM (α + 1) (α + β + 1) (2 * (H₂ - H₁) * Real.log τ) +
            2 * (H₂ - H₁) ^ 2 * α * (α + 1) / ((α + β) * (α + β + 1)) *
              Real.kummerM (α + 2) (α + β + 2) (2 * (H₂ - H₁) * Real.log τ))| ≤
        C * (Δ ^ 3 / τ ^ (3 - 2 * H₂)) := by
  let d := H₂ - H₁
  obtain ⟨K, hK, h_d3_bd⟩ := abs_iteratedDeriv_three_kummerMLogKernel_le hH₁ hH hα hβ
  let C : ℝ := K * (2 : ℝ) ^ (3 - 2 * H₂) / 6
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * Δ + 2)] with τ hτ_ge
  have hτ_pos : 0 < τ := by linarith
  have hτ_gt_Δ : Δ < τ := by linarith
  have h_acvf_eq : fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ =
      (1 / 2 : ℝ) *
        (kummerMLogKernel H₁ d α β τ Δ + kummerMLogKernel H₁ d α β τ (-Δ) -
          2 * kummerMLogKernel H₁ d α β τ 0) := by
    rw [betaIntervalHurstMeasure_fbmreACVF hH₁.le hH hH₂.le hα hβ hτ_pos hΔ hτ_gt_Δ.ne',
      abs_of_pos (sub_pos.mpr hτ_gt_Δ)]
    simp only [kummerMLogKernel, kummerMExpKernel, add_zero, sub_eq_add_neg, d]
    rw [Real.rpow_def_of_pos (by linarith : 0 < τ + Δ),
      Real.rpow_def_of_pos (by linarith : 0 < τ + -Δ), Real.rpow_def_of_pos hτ_pos,
      show Real.log (τ + Δ) * (2 * H₁) = H₁ * (2 * Real.log (τ + Δ)) by ring,
      show Real.log (τ + -Δ) * (2 * H₁) = H₁ * (2 * Real.log (τ + -Δ)) by ring,
      show Real.log τ * (2 * H₁) = H₁ * (2 * Real.log τ) by ring,
      show (H₂ + -H₁) * (2 * Real.log (τ + Δ)) = 2 * (H₂ + -H₁) * Real.log (τ + Δ) by ring,
      show (H₂ + -H₁) * (2 * Real.log (τ + -Δ)) = 2 * (H₂ + -H₁) * Real.log (τ + -Δ) by ring,
      show (H₂ + -H₁) * (2 * Real.log τ) = 2 * (H₂ + -H₁) * Real.log τ by ring]
    ring
  have h_d2_zero :
      (1 / 2 : ℝ) * deriv (deriv (kummerMLogKernel H₁ d α β τ)) 0 * Δ ^ 2 =
      (Δ ^ 2 / τ ^ (2 - 2 * H₁)) *
        (H₁ * (2 * H₁ - 1) *
            Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) +
          (H₂ - H₁) * (4 * H₁ - 1) * α / (α + β) *
            Real.kummerM (α + 1) (α + β + 1) (2 * (H₂ - H₁) * Real.log τ) +
          2 * (H₂ - H₁) ^ 2 * α * (α + 1) / ((α + β) * (α + β + 1)) *
            Real.kummerM (α + 2) (α + β + 2) (2 * (H₂ - H₁) * Real.log τ)) := by
    rw [(hasDerivAt_deriv_kummerMLogKernel hα hβ (by linarith : 0 < τ + 0)).deriv,
      deriv_deriv_kummerMExpKernel_eq H₁ d hα hβ, deriv_kummerMExpKernel_eq H₁ d hα hβ]
    dsimp only
    rw [add_zero]
    simp only [kummerMExpKernel, d]
    have h_inv_sq : τ⁻¹ ^ 2 = (τ ^ (2 - 2 * H₁))⁻¹ * Real.exp (-(H₁ * (2 * Real.log τ))) := by
      rw [inv_pow, Real.rpow_sub hτ_pos, inv_div, div_eq_mul_inv, mul_right_comm,
        Real.rpow_def_of_pos hτ_pos, ← Real.exp_add,
        show Real.log τ * (2 * H₁) + -(H₁ * (2 * Real.log τ)) = 0 by ring,
        Real.exp_zero, one_mul, Real.rpow_two]
    rw [h_inv_sq, show α + 1 + β = α + β + 1 by ring, show α + 2 + β = α + β + 2 by ring]
    field_simp [(add_pos hα hβ).ne', (by linarith : α + β + 1 ≠ 0)]
    rw [show 2 * Real.log τ * (H₂ - H₁) = 2 * (H₂ - H₁) * Real.log τ by ring,
      show Real.exp (-(2 * H₁ * Real.log τ)) * Real.exp (2 * H₁ * Real.log τ) = 1 by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
    ring
  have h_taylor := symmetric_second_diff_sub_le_of_iteratedDeriv_three hΔ
    (fun u hu ↦ contDiffAt_kummerMLogKernel hα hβ (by linarith [hu.1]))
    (fun u hu ↦ (h_d3_bd τ u (by linarith [hu.1])).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.1] : τ / 2 ≤ τ + u)
          (by linarith)) hK.le))
  rw [h_acvf_eq, ← h_d2_zero]
  refine h_taylor.trans_eq ?_
  dsimp only [C]
  rw [show (τ / 2) ^ (2 * H₂ - 3) = (2 : ℝ) ^ (3 - 2 * H₂) / τ ^ (3 - 2 * H₂) by
    rw [Real.div_rpow hτ_pos.le zero_le_two, show 2 * H₂ - 3 = -(3 - 2 * H₂) by ring,
      Real.rpow_neg hτ_pos.le, Real.rpow_neg zero_le_two,
      div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]]
  ring

end BetaACVFAsymptotics

end Papers.arxiv_2206_03818
