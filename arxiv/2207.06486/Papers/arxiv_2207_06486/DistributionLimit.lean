module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_2207_06486.SaddlePoint
public import TauCeti.MeasureTheory.Measure.LevyConvergence

import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Limiting Gamma Distribution and CDF Convergence for Hook-Length Counts

This module formalizes Section 3 and Theorem 1.5(a,b) of Lang–Wan–Xu (`arXiv:2207.06486v2`) for
all integers $t \ge 2$ under standard Lean axioms, deducing weak convergence of the normalized
hook-divisibility random variables $\widetilde{Y}_t(n)$ and repaired CDF convergence from the
saddle-point asymptotic in `Papers.arxiv_2207_06486.SaddlePoint`:

1. **Lévy's continuity theorem**: `levy_continuity_theorem` (given a candidate limit random
   variable) and `levy_continuity_theorem_exists` (constructing the unique limiting probability
   measure from continuity at $0$).
2. **Characteristic function convergence**: `charFun_normalizedHookDivRV_eq`,
   `tendsto_charFun_normalizedHookDivRV`, `charFun_limitingGammaMeasure_sub`, and
   `tendsto_charFun_centeredHookDivRV`.
3. **Theorem 1.5(a) — convergence in distribution and limit Gamma moments/mode**:
   `tendstoInDistribution_normalizedHookDivRV` (with $t = 2, 3$ specializations),
   `tendstoInDistribution_centeredHookDivRV`, `limitingGamma_shifted_mean_and_var`, and
   `limitingGamma_mode_and_shifted_mode`.
4. **Theorem 1.5(b) — repaired CDF convergence**: `tendsto_cdf_normalizedHookDivRV`,
   `tendsto_measureReal_lt_normalizedHookDivRV`, `intro_thm_convergence_in_distribution_b`,
   `intro_thm_convergence_in_distribution_b_regularizedGamma`, and $t = 2, 3$ specializations.

## Main declarations

- `levy_continuity_theorem`, `levy_continuity_theorem_exists`.
- `charFun_normalizedHookDivRV_eq`, `tendsto_charFun_normalizedHookDivRV`,
  `charFun_limitingGammaMeasure_sub`, `tendsto_charFun_centeredHookDivRV`.
- `tendstoInDistribution_normalizedHookDivRV`, `tendstoInDistribution_normalizedHookDivRV_two`,
  `tendstoInDistribution_normalizedHookDivRV_three`, `tendstoInDistribution_centeredHookDivRV`,
  `limitingGamma_shifted_mean_and_var`, `limitingGamma_mode_and_shifted_mode`.
- `tendsto_cdf_normalizedHookDivRV`, `tendsto_measureReal_lt_normalizedHookDivRV`,
  `intro_thm_convergence_in_distribution_b`,
  `intro_thm_convergence_in_distribution_b_regularizedGamma`,
  `intro_thm_convergence_in_distribution_b_two`, `intro_thm_convergence_in_distribution_b_three`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`):
- `\label{intro_thm:convergence_in_distribution}` (lines 375–388):
  `tendstoInDistribution_normalizedHookDivRV`, `tendstoInDistribution_centeredHookDivRV`,
  `limitingGamma_shifted_mean_and_var`, `limitingGamma_mode_and_shifted_mode`,
  `intro_thm_convergence_in_distribution_b`.
- `\label{sec:cdfs}` (lines 628–649): `levy_continuity_theorem`,
  `levy_continuity_theorem_exists`, `charFun_normalizedHookDivRV_eq`,
  `tendsto_charFun_normalizedHookDivRV`, `tendsto_charFun_centeredHookDivRV`.
-/

public section

namespace Papers.arxiv_2207_06486

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Lévy's continuity theorem -/

/-- **Lévy's continuity theorem**: if the characteristic functions of a sequence of real random
variables `X n` converge pointwise on `ℝ` to the characteristic function of a real random variable
`Z`, then `X n` converges in distribution to `Z`. (Continuity of `charFun (P'.map Z)` at `0`
holds automatically for any finite measure.) -/
theorem levy_continuity_theorem {Ω' : Type*} {Ω : ℕ → Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (h : ∀ r : ℝ,
      Tendsto (fun n ↦ charFun ((P n).map (X n)) r) atTop (𝓝 (charFun (P'.map Z) r))) :
    TendstoInDistribution X atTop Z P P' :=
  TendstoInDistribution.of_tendsto_charFun hX hZ h

/-- **Lévy's continuity theorem (existence form)**: if the characteristic functions of a sequence
of real random variables `X n` converge pointwise on `ℝ` to a function `f : ℝ → ℂ` continuous at
`0`, then there exists a unique limiting probability measure `μ₀ : ProbabilityMeasure ℝ` with
`charFun (μ₀ : Measure ℝ) = f` to which `X n` converges in distribution. -/
theorem levy_continuity_theorem_exists {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ r : ℝ, Tendsto (fun n ↦ charFun ((P n).map (X n)) r) atTop (𝓝 (f r))) :
    ∃! μ₀ : ProbabilityMeasure ℝ,
      charFun (μ₀ : Measure ℝ) = f ∧ TendstoInDistribution X atTop id P (μ₀ : Measure ℝ) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance⟩
  obtain ⟨μ₀, ⟨hchar, htend⟩, huniq⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := μ) hf h
  refine ⟨μ₀, ⟨hchar, ?_⟩, ?_⟩
  · refine ⟨hX, measurable_id.aemeasurable, ?_⟩
    have hid : (⟨(μ₀ : Measure ℝ).map id,
        (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr
          μ₀.prop⟩ : ProbabilityMeasure ℝ) = μ₀ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rwa [hid]
  · intro ν ⟨hν_char, hν_tend⟩
    refine huniq ν ⟨hν_char, ?_⟩
    have hid : (⟨(ν : Measure ℝ).map id,
        (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr
          ν.prop⟩ : ProbabilityMeasure ℝ) = ν :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hid] using hν_tend.tendsto

/-! ### Characteristic function identities and pointwise convergence -/

private lemma approxStd_pos {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) : 0 < approxStd t n := by
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  rw [approxStd_apply]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos Real.pi_pos ht0)

private lemma charFun_map_const_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (c r : ℝ) :
    charFun (μ.map (fun ω ↦ c - Y ω)) r =
      Complex.exp (Complex.I * (c : ℂ) * (r : ℂ)) * charFun (μ.map Y) (-r) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (hY.const_sub c) (by fun_prop),
    integral_map hY (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact polynomial-evaluation formula for the characteristic function of
`normalizedHookDivRV t n` at any `r : ℝ` when `2 ≤ t` and `1 ≤ n`. -/
theorem charFun_normalizedHookDivRV_eq {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (r : ℝ) :
    let α : ℂ :=
      -(Complex.I * (r : ℂ) * (t : ℂ) * (Real.pi : ℂ) /
        (Real.sqrt (3 * ((t : ℝ) - 1)) : ℂ))
    charFun ((Nat.Partition.uniformMeasure n).map (normalizedHookDivRV t n)) r =
      Polynomial.eval (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
        (Nat.Partition.hookDivPoly ℂ t n) /
      ((Fintype.card n.Partition : ℂ) *
        Complex.exp (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ))) := by
  intro α
  have ht1 : (0 : ℝ) < 3 * ((t : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hS : (Real.sqrt (3 * ((t : ℝ) - 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr ht1).ne'
  have hN : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hn0).ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hN_sq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt hn0.le
  have hsqrt_mul : Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) =
      Real.sqrt (3 * ((t : ℝ) - 1)) * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul ht1.le (n : ℝ)
  rw [charFun_apply_real,
    integral_map (measurable_normalizedHookDivRV t n).aemeasurable (by fun_prop)]
  have hint :
      (∫ π : n.Partition,
          Complex.exp ((r : ℂ) * (normalizedHookDivRV t n π : ℂ) * Complex.I)
          ∂Nat.Partition.uniformMeasure n) =
        Complex.exp (-(α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ))) *
          ∫ π : n.Partition,
            Complex.exp ((α / (Real.sqrt (n : ℝ) : ℂ)) * (hookDivRV t n π : ℂ))
            ∂Nat.Partition.uniformMeasure n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    rw [normalizedHookDivRV_eq_div, hookDivRV_apply, hsqrt_mul]
    dsimp only [α]
    push_cast
    rw [← hN_sq]
    field_simp [hS, hN, htC]
    ring
  rw [hint, integral_cexp_mul_hookDivRV, Complex.exp_neg]
  have hexp0 : Complex.exp (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hcard0 : (Fintype.card n.Partition : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hexp0, hcard0]

/-- Pointwise convergence of the characteristic function of `normalizedHookDivRV t n` to
`charFun (limitingGammaMeasure t) r` for every integer `t ≥ 2` and `r : ℝ`. -/
theorem tendsto_charFun_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) (r : ℝ) :
    Tendsto (fun n : ℕ ↦
        charFun ((Nat.Partition.uniformMeasure n).map (normalizedHookDivRV t n)) r)
      atTop (𝓝 (charFun (limitingGammaMeasure t) r)) := by
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  let α : ℂ :=
    -(Complex.I * (r : ℂ) * (t : ℂ) * (Real.pi : ℂ) /
      (Real.sqrt (3 * ((t : ℝ) - 1)) : ℂ))
  have hα : α.re = 0 := by
    have hEq : α = -((((r * (t : ℝ) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1))) : ℝ) : ℂ) *
        Complex.I) := by
      dsimp only [α]
      push_cast
      ring
    rw [hEq, Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im]; ring
  have hlim := tendsto_eval_hookDivPoly_div_card_partition ht hα
  have hbase :
      1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ)) =
        1 - Complex.I * (r : ℂ) * (gammaScale t : ℂ) := by
    have hS : (Real.sqrt (3 * ((t : ℝ) - 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) ht1)).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    have hscale : (Real.sqrt 6 / Real.sqrt (3 * ((t : ℝ) - 1)) : ℝ) = gammaScale t := by
      rw [gammaScale_apply, ← Real.sqrt_div (by norm_num)]
      congr 1
      field_simp [ht1.ne']
      ring
    calc
      1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ))
          = 1 - Complex.I * (r : ℂ) *
              (((Real.sqrt 6 / Real.sqrt (3 * ((t : ℝ) - 1)) : ℝ) : ℂ)) := by
            dsimp only [α]
            push_cast
            field_simp [hS, hpi, htC]
            ring
      _ = 1 - Complex.I * (r : ℂ) * (gammaScale t : ℂ) := by rw [hscale]
  have hexp : -(((t : ℂ) - 1) / 2) = -(((t : ℝ) - 1) / 2 : ℂ) := by push_cast; rfl
  rw [hbase, hexp, ← charFun_limitingGammaMeasure ht r] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (charFun_normalizedHookDivRV_eq ht hn r).symm

/-- Characteristic function of the reflected limiting law `(limitingGammaMeasure t).map
(fun x ↦ gammaRate t - x)` at `r : ℝ`. -/
theorem charFun_limitingGammaMeasure_sub {t : ℕ} (ht : 2 ≤ t) (r : ℝ) :
    charFun ((limitingGammaMeasure t).map (fun x ↦ gammaRate t - x)) r =
      Complex.exp (Complex.I * (gammaRate t : ℂ) * (r : ℂ)) *
        (1 + Complex.I * (gammaScale t : ℂ) * (r : ℂ)) ^ (-gammaShape t : ℂ) := by
  rw [show (fun x : ℝ ↦ gammaRate t - x) = (fun x : ℝ ↦ gammaRate t - id x) from rfl,
    charFun_map_const_sub (limitingGammaMeasure t) measurable_id.aemeasurable (gammaRate t) r,
    Measure.map_id, charFun_limitingGammaMeasure ht (-r)]
  congr 2
  · push_cast; ring
  · rw [gammaShape_apply]; push_cast; rfl

/-- Pointwise convergence of the characteristic function of the centered and rescaled variable
`(hookDivRV t n π - approxMean t n) / approxStd t n`. Note that the characteristic function of
`-X + b` carries `exp (I * b * r)` (the factor `I` is needed even where the informal shift
formula writes `e^{br}`). -/
theorem tendsto_charFun_centeredHookDivRV {t : ℕ} (ht : 2 ≤ t) (r : ℝ) :
    Tendsto (fun n : ℕ ↦
        charFun ((Nat.Partition.uniformMeasure n).map
          (fun π ↦ (hookDivRV t n π - approxMean t n) / approxStd t n)) r)
      atTop
      (𝓝 (Complex.exp (Complex.I * (gammaRate t : ℂ) * (r : ℂ)) *
        (1 + Complex.I * (gammaScale t : ℂ) * (r : ℂ)) ^ (-gammaShape t : ℂ))) := by
  have hlim :
      Tendsto (fun n : ℕ ↦
          Complex.exp (Complex.I * (gammaRate t : ℂ) * (r : ℂ)) *
            charFun ((Nat.Partition.uniformMeasure n).map (normalizedHookDivRV t n)) (-r))
        atTop
        (𝓝 (Complex.exp (Complex.I * (gammaRate t : ℂ) * (r : ℂ)) *
          charFun (limitingGammaMeasure t) (-r))) :=
    (tendsto_charFun_normalizedHookDivRV ht (-r)).const_mul _
  have htarget :
      Complex.exp (Complex.I * (gammaRate t : ℂ) * (r : ℂ)) *
          charFun (limitingGammaMeasure t) (-r) =
        Complex.exp (Complex.I * (gammaRate t : ℂ) * (r : ℂ)) *
          (1 + Complex.I * (gammaScale t : ℂ) * (r : ℂ)) ^ (-gammaShape t : ℂ) := by
    rw [charFun_limitingGammaMeasure ht (-r)]
    congr 2
    · push_cast; ring
    · rw [gammaShape_apply]; push_cast; rfl
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hσ_ne : approxStd t n ≠ 0 := (approxStd_pos ht hn).ne'
  have hfun : (fun π : n.Partition ↦ (hookDivRV t n π - approxMean t n) / approxStd t n) =
      fun π : n.Partition ↦ gammaRate t - normalizedHookDivRV t n π := by
    ext π
    rw [hookDivRV_eq_sub_approxStd_mul ht hn π, approxMean_eq_sub_approxStd_mul_gammaRate ht n]
    field_simp [hσ_ne]
    ring
  rw [hfun, charFun_map_const_sub _ (measurable_normalizedHookDivRV t n).aemeasurable]

/-! ### Theorem 1.5(a): Convergence in distribution and limiting moments/mode -/

/-- **Theorem 1.5(a) (convergence in distribution)**: for every integer `t ≥ 2`, the normalized
hook-divisibility random variables `normalizedHookDivRV t n` converge in distribution to
`limitingGammaMeasure t`. -/
theorem tendstoInDistribution_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (normalizedHookDivRV t) atTop id (fun n ↦ Nat.Partition.uniformMeasure n) _
      (limitingGammaMeasure t) (isProbabilityMeasure_limitingGammaMeasure ht) := by
  have : IsProbabilityMeasure (limitingGammaMeasure t) :=
    isProbabilityMeasure_limitingGammaMeasure ht
  refine levy_continuity_theorem (fun n ↦ (measurable_normalizedHookDivRV t n).aemeasurable)
    measurable_id.aemeasurable fun r ↦ ?_
  rw [Measure.map_id]
  exact tendsto_charFun_normalizedHookDivRV ht r

/-- Specialization of `tendstoInDistribution_normalizedHookDivRV` to `t = 2` (even hooks). -/
theorem tendstoInDistribution_normalizedHookDivRV_two :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (normalizedHookDivRV 2) atTop id (fun n ↦ Nat.Partition.uniformMeasure n) _
      (limitingGammaMeasure 2) (isProbabilityMeasure_limitingGammaMeasure (by decide)) :=
  tendstoInDistribution_normalizedHookDivRV (by decide)

/-- Specialization of `tendstoInDistribution_normalizedHookDivRV` to `t = 3` (hooks divisible by
three). -/
theorem tendstoInDistribution_normalizedHookDivRV_three :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (normalizedHookDivRV 3) atTop id (fun n ↦ Nat.Partition.uniformMeasure n) _
      (limitingGammaMeasure 3) (isProbabilityMeasure_limitingGammaMeasure (by decide)) :=
  tendstoInDistribution_normalizedHookDivRV (by decide)

/-- **Theorem 1.5(a) (centered convergence in distribution)**: for every integer `t ≥ 2`,
`(hookDivRV t n π - approxMean t n) / approxStd t n` converges in distribution to the reflected
limiting Gamma law `(limitingGammaMeasure t).map (fun x ↦ gammaRate t - x)`. -/
theorem tendstoInDistribution_centeredHookDivRV {t : ℕ} (ht : 2 ≤ t) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n π ↦ (hookDivRV t n π - approxMean t n) / approxStd t n) atTop id
      (fun n ↦ Nat.Partition.uniformMeasure n) _
      ((limitingGammaMeasure t).map (fun x ↦ gammaRate t - x))
      ((Measure.isProbabilityMeasure_map_iff
        (measurable_const.sub measurable_id).aemeasurable).mpr
        (isProbabilityMeasure_limitingGammaMeasure ht)) := by
  have : IsProbabilityMeasure (limitingGammaMeasure t) :=
    isProbabilityMeasure_limitingGammaMeasure ht
  have : IsProbabilityMeasure ((limitingGammaMeasure t).map (fun x ↦ gammaRate t - x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const.sub measurable_id).aemeasurable).mpr this
  refine levy_continuity_theorem (fun _ ↦ Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable fun r ↦ ?_
  rw [Measure.map_id, charFun_limitingGammaMeasure_sub ht r]
  exact tendsto_charFun_centeredHookDivRV ht r

/-- The mean and variance of the shifted limiting Gamma variable
`x ↦ (n : ℝ) / t - approxStd t n * x` under `limitingGammaMeasure t` equal `approxMean t n` and
`approxVar t n`. -/
theorem limitingGamma_shifted_mean_and_var {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    (∫ x : ℝ, ((n : ℝ) / (t : ℝ) - approxStd t n * x) ∂limitingGammaMeasure t =
        approxMean t n) ∧
      (ProbabilityTheory.variance (fun x : ℝ ↦ (n : ℝ) / (t : ℝ) - approxStd t n * x)
        (limitingGammaMeasure t) = approxVar t n) := by
  have : IsProbabilityMeasure (limitingGammaMeasure t) :=
    isProbabilityMeasure_limitingGammaMeasure ht
  have ha : 0 < gammaShape t := gammaShape_pos ht
  have hr : 0 < gammaRate t := gammaRate_pos ht
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hid_int : Integrable (fun x : ℝ ↦ x) (limitingGammaMeasure t) := by
    rw [limitingGammaMeasure_apply]
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  have hmul_int : Integrable (fun x : ℝ ↦ approxStd t n * x) (limitingGammaMeasure t) :=
    hid_int.const_mul (approxStd t n)
  have h_id_mean : ∫ x : ℝ, x ∂limitingGammaMeasure t = gammaRate t := by
    rw [limitingGammaMeasure_apply, TauCeti.Probability.integral_id_gammaMeasure ha hr,
      gammaShape_apply, gammaRate_apply]
    have hnn : 0 ≤ ((t : ℝ) - 1) / 2 := by linarith
    have hsqrt : Real.sqrt (((t : ℝ) - 1) / 2) ≠ 0 := by
      rw [← gammaRate_apply]; exact hr.ne'
    calc
      (((t : ℝ) - 1) / 2) / Real.sqrt (((t : ℝ) - 1) / 2)
          = (Real.sqrt (((t : ℝ) - 1) / 2) * Real.sqrt (((t : ℝ) - 1) / 2)) /
              Real.sqrt (((t : ℝ) - 1) / 2) := by rw [Real.mul_self_sqrt hnn]
      _ = Real.sqrt (((t : ℝ) - 1) / 2) := mul_div_cancel_right₀ _ hsqrt
  constructor
  · rw [integral_sub (integrable_const _) hmul_int, integral_const, probReal_univ,
      one_smul, integral_const_mul, h_id_mean, approxMean_eq_sub_approxStd_mul_gammaRate ht n]
  · rw [ProbabilityTheory.variance_const_sub
        (measurable_const_mul (approxStd t n)).aestronglyMeasurable,
      ProbabilityTheory.variance_const_mul, limitingGammaMeasure_apply,
      show (fun x : ℝ ↦ x) = id from rfl,
      TauCeti.Probability.variance_id_gammaMeasure ha hr, gammaShape_apply, gammaRate_apply,
      Real.sq_sqrt (by linarith), div_self (by linarith),
      mul_one, sq_approxStd (by omega : 1 ≤ t) n]

/-- For every integer `t ≥ 3`, the limiting Gamma density `limitingGammaPDF t` attains its global
maximum at the mode `(gammaShape t - 1) * gammaScale t`, and shifting that mode by
`x ↦ (n : ℝ) / t - approxStd t n * x` yields `approxModeFormula t n`. -/
theorem limitingGamma_mode_and_shifted_mode {t : ℕ} (ht : 3 ≤ t) (n : ℕ) :
    (∀ x : ℝ, limitingGammaPDF t x ≤
        limitingGammaPDF t ((gammaShape t - 1) * gammaScale t)) ∧
      ((n : ℝ) / (t : ℝ) - approxStd t n * ((gammaShape t - 1) * gammaScale t) =
        approxModeFormula t n) := by
  have ht2 : 2 ≤ t := by omega
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  constructor
  · intro x
    rcases lt_or_ge x 0 with hx | hx
    · rw [limitingGammaPDF_of_neg hx, limitingGammaPDF_apply]
      exact gammaPDFReal_nonneg (gammaShape_pos ht2) (gammaRate_pos ht2) _
    · rcases eq_or_lt_of_le ht with rfl | ht4
      · have hmode0 : (gammaShape 3 - 1) * gammaScale 3 = 0 := by
          rw [gammaShape_apply]; norm_num
        rw [hmode0, limitingGammaPDF_three_of_nonneg hx, limitingGammaPDF_three_zero,
          Real.exp_le_one_iff]
        linarith
      · have hk1 : 0 < gammaShape t - 1 := by
          rw [gammaShape_apply]
          have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
          linarith
        have hθ : 0 < gammaScale t := gammaScale_pos ht2
        have hr : 0 < gammaRate t := gammaRate_pos ht2
        let x₀ : ℝ := (gammaShape t - 1) * gammaScale t
        have hx₀ : 0 < x₀ := mul_pos hk1 hθ
        have hrx₀ : gammaRate t * x₀ = gammaShape t - 1 := by
          dsimp only [x₀]
          rw [gammaRate_eq_inv_gammaScale ht2, mul_left_comm, inv_mul_cancel₀ hθ.ne', mul_one]
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · rw [limitingGammaPDF_of_nonneg le_rfl, Real.zero_rpow hk1.ne', mul_zero, zero_mul,
            limitingGammaPDF_apply]
          exact gammaPDFReal_nonneg (gammaShape_pos ht2) hr x₀
        · rw [limitingGammaPDF_of_nonneg hxpos.le, limitingGammaPDF_of_nonneg hx₀.le]
          have hC : 0 ≤ gammaRate t ^ gammaShape t / Real.Gamma (gammaShape t) :=
            div_nonneg (Real.rpow_pos_of_pos hr _).le
              (Real.Gamma_pos_of_pos (gammaShape_pos ht2)).le
          have hexp_le : x / x₀ ≤ Real.exp (x / x₀ - 1) := by
            simpa [sub_eq_add_neg] using Real.add_one_le_exp (x / x₀ - 1)
          have hrpow_le : (x / x₀) ^ (gammaShape t - 1) ≤
              Real.exp (gammaRate t * x - gammaRate t * x₀) := by
            have hpow := Real.rpow_le_rpow (div_nonneg hxpos.le hx₀.le) hexp_le hk1.le
            rw [← Real.exp_mul] at hpow
            refine hpow.trans_eq ?_
            congr 1
            rw [← hrx₀]
            field_simp [hx₀.ne']
          rw [Real.div_rpow hxpos.le hx₀.le, Real.exp_sub, div_le_div_iff₀
            (Real.rpow_pos_of_pos hx₀ _) (Real.exp_pos _)] at hrpow_le
          have hcore : x ^ (gammaShape t - 1) * Real.exp (-(gammaRate t * x)) ≤
              x₀ ^ (gammaShape t - 1) * Real.exp (-(gammaRate t * x₀)) := by
            rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
              div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
            linarith
          calc
            gammaRate t ^ gammaShape t / Real.Gamma (gammaShape t) * x ^ (gammaShape t - 1) *
                Real.exp (-(gammaRate t * x))
                = (gammaRate t ^ gammaShape t / Real.Gamma (gammaShape t)) *
                    (x ^ (gammaShape t - 1) * Real.exp (-(gammaRate t * x))) := by ring
            _ ≤ (gammaRate t ^ gammaShape t / Real.Gamma (gammaShape t)) *
                    (x₀ ^ (gammaShape t - 1) * Real.exp (-(gammaRate t * x₀))) :=
                  mul_le_mul_of_nonneg_left hcore hC
            _ = gammaRate t ^ gammaShape t / Real.Gamma (gammaShape t) *
                    x₀ ^ (gammaShape t - 1) * Real.exp (-(gammaRate t * x₀)) := by ring
  · rw [approxStd_apply, gammaShape_apply, gammaScale_apply, approxModeFormula_apply]
    have hsqrt :
        Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * Real.sqrt (2 / ((t : ℝ) - 1)) =
          Real.sqrt (6 * (n : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [ht1.ne']
      ring
    calc
      (n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / (Real.pi * (t : ℝ)) *
          ((((t : ℝ) - 1) / 2 - 1) * Real.sqrt (2 / ((t : ℝ) - 1)))
          = (n : ℝ) / (t : ℝ) - (((t : ℝ) - 3) *
              (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * Real.sqrt (2 / ((t : ℝ) - 1)))) /
              (2 * Real.pi * (t : ℝ)) := by ring
      _ = (n : ℝ) / (t : ℝ) - ((t : ℝ) - 3) * Real.sqrt (6 * (n : ℝ)) /
            (2 * Real.pi * (t : ℝ)) := by rw [hsqrt]

/-! ### Theorem 1.5(b): Repaired CDF convergence -/

/-- **Theorem 1.5(b) (CDF convergence for $\widetilde{Y}_t(n)$)**: for every integer `t ≥ 2` and
`y : ℝ`, the cumulative distribution function of `normalizedHookDivRV t n` converges at `y` to
`TauCeti.regularizedGamma (gammaShape t) (gammaRate t * y)`. -/
theorem tendsto_cdf_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
        ProbabilityTheory.cdf ((Nat.Partition.uniformMeasure n).map (normalizedHookDivRV t n)) y)
      atTop (𝓝 (TauCeti.regularizedGamma (gammaShape t) (gammaRate t * y))) := by
  have : IsProbabilityMeasure (limitingGammaMeasure t) :=
    isProbabilityMeasure_limitingGammaMeasure ht
  have : NullSingletonClass ((limitingGammaMeasure t).map id) := by
    rw [Measure.map_id, limitingGammaMeasure_apply]
    infer_instance
  have hcdf := (tendstoInDistribution_normalizedHookDivRV ht).tendsto_cdf y
  rwa [Measure.map_id, cdf_limitingGammaMeasure ht y, ← TauCeti.regularizedGamma_eq_div] at hcdf

/-- **Strict-sublevel tail convergence for $\widetilde{Y}_t(n)$**: for every integer `t ≥ 2` and
`y : ℝ`, `(Nat.Partition.uniformMeasure n).real {π | normalizedHookDivRV t n π < y}` converges to
`TauCeti.regularizedGamma (gammaShape t) (gammaRate t * y)`. -/
theorem tendsto_measureReal_lt_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
        (Nat.Partition.uniformMeasure n).real {π : n.Partition | normalizedHookDivRV t n π < y})
      atTop (𝓝 (TauCeti.regularizedGamma (gammaShape t) (gammaRate t * y))) := by
  let Φ : ℝ → ℝ := fun z ↦ TauCeti.regularizedGamma (gammaShape t) (gammaRate t * z)
  have hcont : Continuous Φ := by
    have heq : Φ = cdf (limitingGammaMeasure t) := by
      ext z
      dsimp only [Φ]
      rw [cdf_limitingGammaMeasure ht z, TauCeti.regularizedGamma_eq_div]
    rw [heq, limitingGammaMeasure_apply]
    exact TauCeti.Probability.continuous_cdf_gammaMeasure (gammaShape_pos ht) (gammaRate_pos ht)
  have hupper : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.cdf ((Nat.Partition.uniformMeasure n).map (normalizedHookDivRV t n)) y)
      atTop (𝓝 (Φ y)) := tendsto_cdf_normalizedHookDivRV ht y
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨z, hzy, haz⟩ := (hcont.continuousAt.eventually (lt_mem_nhds ha)).exists_lt
    filter_upwards [(tendsto_order.1 (tendsto_cdf_normalizedHookDivRV ht z)).1 a haz] with n hn
    refine hn.trans_le ?_
    rw [Measure.cdf_map _ _ (measurable_normalizedHookDivRV t n).aemeasurable z]
    exact measureReal_mono fun π hπ ↦ lt_of_le_of_lt hπ hzy
  · filter_upwards [(tendsto_order.1 hupper).2 b hb] with n hn
    refine lt_of_le_of_lt ?_ hn
    rw [Measure.cdf_map _ _ (measurable_normalizedHookDivRV t n).aemeasurable y]
    exact measureReal_mono fun π hπ ↦ le_of_lt hπ

/-- **Theorem 1.5(b) (repaired CDF convergence, `regularizedGamma` form)**: for every integer
`t ≥ 2` and `x : ℝ`, `hookDivCDF t n (cdfShiftArg (approxMean t) (approxStd t) n x)` converges
to `1 - TauCeti.regularizedGamma (gammaShape t) (((t : ℝ) - 1) / 2 - √(((t : ℝ) - 1) / 2) * x)`.
-/
theorem intro_thm_convergence_in_distribution_b_regularizedGamma {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ hookDivCDF t n (cdfShiftArg (approxMean t) (approxStd t) n x))
      atTop
      (𝓝 (1 - TauCeti.regularizedGamma (gammaShape t)
        (((t : ℝ) - 1) / 2 - Real.sqrt (((t : ℝ) - 1) / 2) * x))) := by
  have hrate_mul : gammaRate t * (gammaRate t - x) =
      ((t : ℝ) - 1) / 2 - Real.sqrt (((t : ℝ) - 1) / 2) * x := by
    have hnn : 0 ≤ ((t : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    rw [gammaRate_apply, mul_sub, Real.mul_self_sqrt hnn]
  have hlim : Tendsto (fun n : ℕ ↦
      1 - (Nat.Partition.uniformMeasure n).real
        {π : n.Partition | normalizedHookDivRV t n π < gammaRate t - x})
      atTop
      (𝓝 (1 - TauCeti.regularizedGamma (gammaShape t)
        (((t : ℝ) - 1) / 2 - Real.sqrt (((t : ℝ) - 1) / 2) * x))) := by
    rw [← hrate_mul]
    exact tendsto_const_nhds.sub (tendsto_measureReal_lt_normalizedHookDivRV ht (gammaRate t - x))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hσ : 0 < approxStd t n := approxStd_pos ht hn
  have hset : {π : n.Partition | hookDivRV t n π ≤ cdfShiftArg (approxMean t) (approxStd t) n x} =
      ({π : n.Partition | normalizedHookDivRV t n π < gammaRate t - x})ᶜ := by
    ext π
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, cdfShiftArg_apply,
      hookDivRV_eq_sub_approxStd_mul ht hn π, approxMean_eq_sub_approxStd_mul_gammaRate ht n]
    constructor <;> intro h
    · nlinarith
    · nlinarith
  rw [hookDivCDF_eq_measureReal, hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- **Theorem 1.5(b) (repaired CDF convergence)**: for every integer `t ≥ 2` and `x : ℝ`,
`hookDivCDF t n (cdfShiftArg (approxMean t) (approxStd t) n x)` converges to
`1 - TauCeti.lowerIncompleteGamma (((t : ℝ) - 1) / 2)
  (((t : ℝ) - 1) / 2 - Real.sqrt (((t : ℝ) - 1) / 2) * x) / Real.Gamma (((t : ℝ) - 1) / 2)`. -/
theorem intro_thm_convergence_in_distribution_b {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ hookDivCDF t n (cdfShiftArg (approxMean t) (approxStd t) n x))
      atTop
      (𝓝 (1 - TauCeti.lowerIncompleteGamma (((t : ℝ) - 1) / 2)
        (((t : ℝ) - 1) / 2 - Real.sqrt (((t : ℝ) - 1) / 2) * x) /
        Real.Gamma (((t : ℝ) - 1) / 2))) := by
  simpa only [gammaShape_apply, TauCeti.regularizedGamma_eq_div] using
    intro_thm_convergence_in_distribution_b_regularizedGamma ht x

/-- Specialization of `intro_thm_convergence_in_distribution_b` to `t = 2` (even hooks). -/
theorem intro_thm_convergence_in_distribution_b_two (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ hookDivCDF 2 n (cdfShiftArg (approxMean 2) (approxStd 2) n x))
      atTop
      (𝓝 (1 - TauCeti.lowerIncompleteGamma (1 / 2)
        (1 / 2 - Real.sqrt (1 / 2) * x) / Real.Gamma (1 / 2))) := by
  simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num] using
    intro_thm_convergence_in_distribution_b (by decide : 2 ≤ 2) x

/-- Specialization of `intro_thm_convergence_in_distribution_b` to `t = 3` (hooks divisible by
three), where the limit simplifies to `if 1 ≤ x then 1 else Real.exp (x - 1)`. -/
theorem intro_thm_convergence_in_distribution_b_three (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ hookDivCDF 3 n (cdfShiftArg (approxMean 3) (approxStd 3) n x))
      atTop
      (𝓝 (if 1 ≤ x then 1 else Real.exp (x - 1))) := by
  have h := intro_thm_convergence_in_distribution_b (by decide : 2 ≤ 3) x
  have h1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [h1, Real.sqrt_one, one_mul, Real.Gamma_one, div_one] at h
  rcases le_or_gt 1 x with hx | hx
  · rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right 1 (by linarith), sub_zero] at h
    simpa [hx] using h
  · rw [TauCeti.lowerIncompleteGamma_one (by linarith)] at h
    have hexp : 1 - (1 - Real.exp (-(1 - x))) = Real.exp (x - 1) := by ring_nf
    rw [hexp] at h
    simpa [not_le.mpr hx] using h

end Papers.arxiv_2207_06486
