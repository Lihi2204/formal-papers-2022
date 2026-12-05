module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.Defs
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2207_08443.KreissCesaro
import Papers.arxiv_2207_08443.LpGrowth
import Papers.arxiv_2207_08443.LpOrbitIntegral
import Papers.arxiv_2207_08443.ResolventIntegral
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Semigroups.ExponentialShift

/-!
# $\alpha$-Kreiss Bounded Semigroups and Discrete $L^p$ Operator Growth (`Section 3`)

This module formalizes Remark 3.6 and Theorem 3.7 (`main.tex:527-558`) of `arXiv:2207.08443`
(L. Arnold and C. Coine, *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on
$L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ. 2022), proved under standard Lean axioms:

1. **$\alpha$-Kreiss bounded semigroups on `Lᵖ`** (`isAlphaKreissBounded_one_iff`,
   `isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one`,
   `isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one_of_positive`,
   `norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one`,
   `norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one_of_positive`): `Remark 3.6` for
   all $1 \le p < \infty$.
2. **Discrete $L^p$ operator growth** (`maintheorem_lp_discrete_growth`,
   `maintheorem_lp_discrete_growth_of_kreissBounded`): `Theorem 3.7`, proving
   $\|T^n\| = \mathcal{O}(n / (\log n)^{\max\{1/p, 1/q\}})$ on `Lp ℂ p μ`
   ($1 < p < \infty$, `[SigmaFinite μ]`).

## Main declarations

- `Papers.arxiv_2207_08443.isAlphaKreissBounded_one_iff`
- `Papers.arxiv_2207_08443.isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one`
- `isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one_of_positive`
- `Papers.arxiv_2207_08443.norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one`
- `Papers.arxiv_2207_08443.norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one_of_positive`
- `Papers.arxiv_2207_08443.maintheorem_lp_discrete_growth`
- `Papers.arxiv_2207_08443.maintheorem_lp_discrete_growth_of_kreissBounded`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
-  (`main.tex:527-540`): `isAlphaKreissBounded_one_iff`,
  `isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one`,
  `norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one` (and positive variants).
-  (`main.tex:549-553`): `maintheorem_lp_discrete_growth`,
  `maintheorem_lp_discrete_growth_of_kreissBounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. $\alpha$-Kreiss Boundedness on $L^p$ (`Remark 3.6`, $1 \le p < \infty$) -/

section AlphaKreissLp

private lemma posSMulMono_lp_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) :
    PosSMulMono ℝ (Lp ℝ p μ) :=
  PosSMulMono.of_smul_nonneg fun c hc f hf ↦ by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [Lp.coeFn_smul c f, hf] with ω hsmul hω
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc hω

private lemma two_pow_le_of_le_floor_log' {t : ℝ} (ht : 2 ≤ t) {l : ℕ}
    (hl : l ≤ ⌊Real.log t / Real.log 2⌋₊) :
    ((2 : ℕ) ^ l : ℝ) ≤ t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hle_div : (l : ℝ) ≤ Real.log t / Real.log 2 :=
    (Nat.cast_le.mpr hl).trans (Nat.floor_le (div_nonneg hlogt.le hlog2.le))
  have hmul : (l : ℝ) * Real.log 2 ≤ Real.log t := (le_div_iff₀ hlog2).mp hle_div
  have hpow : (2 : ℝ) ^ l = Real.exp ((l : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have he : ((2 : ℕ) ^ l : ℝ) = (2 : ℝ) ^ l := by norm_cast
  rw [he, hpow]
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by linarith))

private lemma floor_log_inv_rpow_le' {t p : ℝ} (ht : 4 ≤ t) (hp : 0 < p) :
    ((⌊Real.log t / Real.log 2⌋₊ : ℝ) ^ (1 / p))⁻¹ ≤
      (2 * Real.log 2) ^ (1 / p) * (Real.log t ^ (1 / p))⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have h_two_le : (2 : ℝ) ≤ Real.log t / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_rpow zero_lt_two]
    exact Real.log_le_log (by norm_num) (by norm_num at *; linarith)
  have hL_ge1 : (1 : ℝ) ≤ (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by
    have hfl : 1 ≤ ⌊Real.log t / Real.log 2⌋₊ := Nat.le_floor (by linarith)
    exact_mod_cast hfl
  have hL_pos : 0 < (⌊Real.log t / Real.log 2⌋₊ : ℝ) := zero_lt_one.trans_le hL_ge1
  have hlt : Real.log t / Real.log 2 < (⌊Real.log t / Real.log 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h1 : Real.log t ≤ (2 * Real.log 2) * (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by
    have h2 : Real.log t / Real.log 2 ≤ 2 * (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlog2.le
    rwa [div_mul_cancel₀ _ hlog2.ne', mul_assoc,
      mul_comm (⌊Real.log t / Real.log 2⌋₊ : ℝ), ← mul_assoc] at h3
  have hlog_inv : (⌊Real.log t / Real.log 2⌋₊ : ℝ)⁻¹ ≤
      (2 * Real.log 2) * (Real.log t)⁻¹ := by
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    calc (1 : ℝ) = Real.log t * (Real.log t)⁻¹ := (mul_inv_cancel₀ hlogt_pos.ne').symm
      _ ≤ ((2 * Real.log 2) * (⌊Real.log t / Real.log 2⌋₊ : ℝ)) * (Real.log t)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlogt_pos.le)
      _ = (2 * Real.log 2) * (Real.log t)⁻¹ * (⌊Real.log t / Real.log 2⌋₊ : ℝ) := by ring
  calc ((⌊Real.log t / Real.log 2⌋₊ : ℝ) ^ (1 / p))⁻¹
      = ((⌊Real.log t / Real.log 2⌋₊ : ℝ)⁻¹) ^ (1 / p) :=
        (Real.inv_rpow hL_pos.le _).symm
    _ ≤ ((2 * Real.log 2) * (Real.log t)⁻¹) ^ (1 / p) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) hlog_inv (one_div_nonneg.mpr hp.le)
    _ = (2 * Real.log 2) ^ (1 / p) * ((Real.log t)⁻¹) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hlogt_pos.le)
    _ = (2 * Real.log 2) ^ (1 / p) * (Real.log t ^ (1 / p))⁻¹ := by
        rw [Real.inv_rpow hlogt_pos.le]

/-- On any complex Banach space, $1$-Kreiss boundedness is equivalent to Kreiss boundedness
(`main.tex:531`). -/
theorem isAlphaKreissBounded_one_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) :
    IsAlphaKreissBounded 1 S hS ↔ IsKreissBounded S hS := by
  rw [isAlphaKreissBounded_iff, isKreissBounded_iff]
  constructor
  · rintro ⟨C, hC, hmem, hbound⟩
    obtain ⟨ω₀, M₀, hb₀⟩ := S.existsGrowthBound
    let ω : ℝ := max ω₀ 1
    let M : ℝ := max M₀ 1
    have hω : 1 ≤ ω := le_max_right _ _
    have hM : 1 ≤ M := le_max_right _ _
    have hb : S.HasGrowthBound ω M := hb₀.mono (le_max_left _ _) (le_max_left _ _)
    refine ⟨max (C * (1 + 2 * ω)) (2 * M), by positivity, hmem, fun lam hlam ↦ ?_⟩
    rcases le_or_gt lam.re (2 * ω) with hle | hgt
    · have h1 : 1 ≤ 2 * ω / lam.re := (one_le_div hlam).mpr hle
      have hb_lam := hbound lam hlam
      rw [Real.rpow_one] at hb_lam
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖
          ≤ C * (1 / lam.re + 1) := hb_lam
        _ ≤ C * (1 / lam.re + 2 * ω / lam.re) := by gcongr
        _ = (C * (1 + 2 * ω)) / lam.re := by ring
        _ ≤ max (C * (1 + 2 * ω)) (2 * M) / lam.re := by gcongr; exact le_max_left _ _
    · have hhalf : lam.re / 2 ≤ lam.re - ω := by linarith
      have hres := S.norm_resolvent_complexGenerator_le hS hb (by linarith)
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖
          ≤ M / (lam.re - ω) := hres
        _ ≤ M / (lam.re / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
        _ = (2 * M) / lam.re := by ring
        _ ≤ max (C * (1 + 2 * ω)) (2 * M) / lam.re := by gcongr; exact le_max_right _ _
  · rintro ⟨C, hC, hmem, hbound⟩
    refine ⟨C, hC, hmem, fun lam hlam ↦ (hbound lam hlam).trans ?_⟩
    rw [Real.rpow_one]
    calc C / lam.re = C * (1 / lam.re) := by ring
      _ ≤ C * (1 / lam.re + 1) := by gcongr; linarith

private lemma lp_norm_realOperator_le_of_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (S : StronglyContinuousSemigroup (Lp ℂ p μ)) {B : ℝ → ℝ}
    (hB_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ B t)
    (h_int : ∀ (z : Lp ℂ p μ) (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ^ p.toReal ≤ B t ^ p.toReal * ‖z‖ ^ p.toReal) :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ t : ℝ, 1 ≤ t → ‖S.realOperator t‖ ≤ M₁ * B t := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  obtain ⟨M₁, hM₁_ge1, hM₁⟩ := S.exists_norm_realOperator_le_on_unitInterval
  refine ⟨M₁, hM₁_ge1, fun t ht1 ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans hM₁_ge1) (hB_nn t ht1)) fun z ↦ ?_⟩
  have hpoint : ∀ u ∈ Icc (t - 1) t,
      ‖S.realOperator t z‖ ^ p.toReal ≤ M₁ ^ p.toReal * ‖S.realOperator u z‖ ^ p.toReal := by
    intro u hu
    have htu0 : 0 ≤ t - u := sub_nonneg.mpr hu.2
    have htu1 : t - u ≤ 1 := by linarith [hu.1]
    have hu0 : 0 ≤ u := by linarith [hu.1, ht1]
    have hle : ‖S.realOperator t z‖ ≤ M₁ * ‖S.realOperator u z‖ := by
      calc ‖S.realOperator t z‖
          = ‖S.realOperator (t - u) (S.realOperator u z)‖ := by
            rw [← S.realOperator_add_apply (t - u) u htu0 hu0 z, sub_add_cancel]
        _ ≤ ‖S.realOperator (t - u)‖ * ‖S.realOperator u z‖ := (S.realOperator (t - u)).le_opNorm _
        _ ≤ M₁ * ‖S.realOperator u z‖ :=
            mul_le_mul_of_nonneg_right (hM₁ (t - u) htu0 htu1) (norm_nonneg _)
    calc ‖S.realOperator t z‖ ^ p.toReal
        ≤ (M₁ * ‖S.realOperator u z‖) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hle hr_pos.le
      _ = M₁ ^ p.toReal * ‖S.realOperator u z‖ ^ p.toReal :=
          Real.mul_rpow (zero_le_one.trans hM₁_ge1) (norm_nonneg _)
  have hcont : Continuous fun u : ℝ ↦ ‖S.realOperator u z‖ ^ p.toReal :=
    (S.continuous_realOperator_apply z).norm.rpow_const fun _ ↦ Or.inr hr_pos.le
  have havg : ‖S.realOperator t z‖ ^ p.toReal ≤
      M₁ ^ p.toReal * ∫ u in (t - 1)..t, ‖S.realOperator u z‖ ^ p.toReal := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t)
      intervalIntegrable_const ((hcont.const_mul _).intervalIntegrable (μ := volume) (t - 1) t)
      hpoint
    simpa [intervalIntegral.integral_const_mul, sub_sub_cancel] using hmono
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (t - 1))
    (hcont.intervalIntegrable (μ := volume) (t - 1) t)).symm
  have h0_nn : 0 ≤ ∫ u in (0 : ℝ)..(t - 1), ‖S.realOperator u z‖ ^ p.toReal :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr ht1)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have htail_le : ∫ u in (t - 1)..t, ‖S.realOperator u z‖ ^ p.toReal ≤
      B t ^ p.toReal * ‖z‖ ^ p.toReal := by
    have := h_int z t ht1
    linarith
  have hrpow_le : ‖S.realOperator t z‖ ^ p.toReal ≤ (M₁ * B t * ‖z‖) ^ p.toReal := by
    calc ‖S.realOperator t z‖ ^ p.toReal
        ≤ M₁ ^ p.toReal * ∫ u in (t - 1)..t, ‖S.realOperator u z‖ ^ p.toReal := havg
      _ ≤ M₁ ^ p.toReal * (B t ^ p.toReal * ‖z‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left htail_le (Real.rpow_nonneg (zero_le_one.trans hM₁_ge1) _)
      _ = (M₁ * B t * ‖z‖) ^ p.toReal := by
          rw [Real.mul_rpow (mul_nonneg (zero_le_one.trans hM₁_ge1) (hB_nn t ht1)) (norm_nonneg z),
            Real.mul_rpow (zero_le_one.trans hM₁_ge1) (hB_nn t ht1)]
          ring
  have hnorm_le := (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (mul_nonneg (zero_le_one.trans hM₁_ge1) (hB_nn t ht1)) (norm_nonneg z)) hr_pos).mp
    hrpow_le
  exact hnorm_le

private lemma similar_expShift {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : StronglyContinuousSemigroup X)
    (e : X ≃L[ℝ] Y) (lam : ℝ) :
    (S.similar e).expShift lam = (S.expShift lam).similar e := by
  ext t y
  rw [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.similar_apply_apply,
    StronglyContinuousSemigroup.similar_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply, e.map_smul]

private lemma isComplexLinear_expShift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) (r : ℝ) :
    (S.expShift r).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c z
  rw [S.expShift_apply_apply, S.expShift_apply_apply, hS.map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]

/-- **Remark 3.6 (1)**: for any $1 \le p < \infty$ (without needing $\sigma$-finiteness), every
uniformly eventually positive $\alpha$-Kreiss bounded complex-linear $C_0$-semigroup with
$0 \le \alpha < 1$ on `Lp ℂ p μ` is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpUniformlyEventuallyPositive S)
    (hkreiss : IsAlphaKreissBounded α S hS) : S.IsUniformlyExponentiallyStable := by
  have : PosSMulMono ℝ (Lp ℝ p μ) := posSMulMono_lp_real μ p
  let e : TauCeti.Complexification (Lp ℝ p μ) ≃L[ℂ] Lp ℂ p μ :=
    MeasureTheory.Lp.complexificationEquiv p μ
  let S_c : StronglyContinuousSemigroup (TauCeti.Complexification (Lp ℝ p μ)) :=
    S.similar (e.symm.restrictScalars' ℝ)
  have hS_c : S_c.IsComplexLinear := isComplexLinear_similar hS e.symm
  have hpos_c : IsUniformlyEventuallyPositive S_c :=
    (isLpUniformlyEventuallyPositive_iff_similar S).mp hpos
  obtain ⟨η, C', hη, hC', hshift_bd⟩ := (hkreiss.similar e.symm).exists_expShift_norm_integral_le
    hα0 hα1 hpos_c.isIndividuallyEventuallyPositive
  let S' := S.expShift (-η)
  have hS' : S'.IsComplexLinear := isComplexLinear_expShift hS (-η)
  have hpos' : IsLpUniformlyEventuallyPositive S' := by
    obtain ⟨t₀, ht₀⟩ := isLpUniformlyEventuallyPositive_iff.mp hpos
    refine isLpUniformlyEventuallyPositive_iff.mpr ⟨t₀, fun t ht f hf ↦ ?_⟩
    filter_upwards [Lp.coeFn_smul (Real.exp (-(-η * (t : ℝ)))) (S t f), ht₀ t ht hf] with ω h2 h3
    rw [S.expShift_apply, smul_apply, h2]
    change (Real.exp (-(-η * (t : ℝ))) • ((S t f) ω)).im = 0 ∧
      0 ≤ (Real.exp (-(-η * (t : ℝ))) • ((S t f) ω)).re
    rw [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨by simp [h3.1], by simpa using mul_nonneg (Real.exp_pos _).le h3.2⟩
  let K_e : ℝ := max 1 (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
  have hKe : ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K_e := le_max_right _ _
  have hKe1 : 1 ≤ K_e := le_max_left _ _
  let C₀ : ℝ := K_e * C'
  have hC₀ : 0 < C₀ := by positivity
  have hS'_int : ∀ (t : ℝ), 1 ≤ t → ∀ (r : ℝ), 0 < r → r ≤ t → ∀ z : Lp ℂ p μ,
      ‖∫ s in (0 : ℝ)..r, S'.realOperator s z‖ ≤ C₀ * ‖z‖ := by
    intro t _ r hr0 _ z
    have hcomm : ∫ s in (0 : ℝ)..r, S'.realOperator s z =
        e (∫ s in (0 : ℝ)..r, (S_c.expShift (-η)).realOperator s (e.symm z)) := by
      have hcongr : (fun s : ℝ ↦ S'.realOperator s z) =
          fun s : ℝ ↦ e ((S_c.expShift (-η)).realOperator s (e.symm z)) := funext fun s ↦ by
        have hs : S_c.expShift (-η) = S'.similar (e.symm.restrictScalars' ℝ) :=
          similar_expShift S (e.symm.restrictScalars' ℝ) (-η)
        rw [hs, StronglyContinuousSemigroup.similar_realOperator_apply]
        simp [ContinuousLinearEquiv.coe_restrictScalars']
      rw [hcongr]
      exact (e.toContinuousLinearMap.restrictScalars ℝ).intervalIntegral_comp_comm
        (((S_c.expShift (-η)).continuous_realOperator_apply (e.symm z)).intervalIntegrable 0 r)
    rw [hcomm]
    calc ‖e (∫ s in (0 : ℝ)..r, (S_c.expShift (-η)).realOperator s (e.symm z))‖
        ≤ ‖e.toContinuousLinearMap‖ *
            ‖∫ s in (0 : ℝ)..r, (S_c.expShift (-η)).realOperator s (e.symm z)‖ :=
          e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * (C' * ‖e.symm z‖) :=
          mul_le_mul_of_nonneg_left (hshift_bd (e.symm z) r hr0) (norm_nonneg _)
      _ ≤ ‖e.toContinuousLinearMap‖ * (C' * (‖e.symm.toContinuousLinearMap‖ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (e.symm.toContinuousLinearMap.le_opNorm z) hC'.le) (norm_nonneg _)
      _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * C' * ‖z‖ := by ring
      _ ≤ C₀ * ‖z‖ := by dsimp [C₀]; gcongr
  obtain ⟨K, hK, h_rpow⟩ := integral_norm_rpow_le_of_lp_integral_bound hptop hS' hpos'
    (g := fun _ ↦ C₀) (c₀ := C₀) hC₀ (fun _ _ ↦ le_rfl) hS'_int
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let B₀ : ℝ := K ^ (1 / p.toReal) * C₀
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have h_rpow_B : ∀ (z : Lp ℂ p μ) (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S'.realOperator s z‖ ^ p.toReal ≤ B₀ ^ p.toReal * ‖z‖ ^ p.toReal := by
    intro z t ht1
    refine (h_rpow z t ht1).trans_eq ?_
    have hKp : (K ^ (1 / p.toReal)) ^ p.toReal = K := by
      rw [← Real.rpow_mul hK.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) hC₀.le, hKp]
  obtain ⟨M₁, hM₁_ge1, hM₁_bd⟩ := lp_norm_realOperator_le_of_integral_rpow_le hptop S'
    (fun _ _ ↦ hB₀_nn) h_rpow_B
  obtain ⟨M₀, hM₀_ge1, hM₀_unit⟩ := S'.exists_norm_realOperator_le_on_unitInterval
  let M_tot : ℝ := max (M₁ * B₀) M₀
  have hM_tot_ge1 : 1 ≤ M_tot := hM₀_ge1.trans (le_max_right _ _)
  have hS'_bd : ∀ t : ℝ, 0 ≤ t → ‖S'.realOperator t‖ ≤ M_tot := fun t ht0 ↦ by
    rcases le_or_gt 1 t with ht1 | ht_lt1
    · exact (hM₁_bd t ht1).trans (le_max_left _ _)
    · exact (hM₀_unit t ht0 ht_lt1.le).trans (le_max_right _ _)
  have hb_orig : S.HasGrowthBound (-η) M_tot := by
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM_tot_ge1 fun t ht0 ↦ ?_
    have h1 := hS'_bd t ht0
    have heq : S'.realOperator t = Real.exp (η * t) • S.realOperator t := by
      dsimp [S']
      simpa [neg_mul, neg_neg] using S.expShift_realOperator_of_nonneg (-η) t ht0
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-η * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero, one_mul,
      mul_comm (Real.exp (-η * t)) M_tot] at hmul
  exact (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S).mpr
    ⟨η, hη, M_tot, hb_orig⟩

/-- **Remark 3.6 (1) — positive semigroup specialization**: for $1 \le p < \infty$, every positive
$\alpha$-Kreiss bounded complex-linear $C_0$-semigroup with $0 \le \alpha < 1$ on `Lp ℂ p μ` is
uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one_of_positive {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpPositiveSemigroup S)
    (hkreiss : IsAlphaKreissBounded α S hS) : S.IsUniformlyExponentiallyStable :=
  isUniformlyExponentiallyStable_of_isAlphaKreissBounded_lt_one hptop hα0 hα1 hS
    hpos.isLpUniformlyEventuallyPositive hkreiss

/-- **Remark 3.6 (2)**: for any $1 \le p < \infty$ (without needing $\sigma$-finiteness), every
uniformly eventually positive $\alpha$-Kreiss bounded complex-linear $C_0$-semigroup with
$\alpha > 1$ on `Lp ℂ p μ` satisfies $\|S_t\| = \mathcal{O}(t^\alpha)$ as $t \to \infty$. -/
theorem norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {α : ℝ} (hα : 1 < α) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpUniformlyEventuallyPositive S)
    (hkreiss : IsAlphaKreissBounded α S hS) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ α) := by
  have : PosSMulMono ℝ (Lp ℝ p μ) := posSMulMono_lp_real μ p
  let e : TauCeti.Complexification (Lp ℝ p μ) ≃L[ℂ] Lp ℂ p μ :=
    MeasureTheory.Lp.complexificationEquiv p μ
  let S_c : StronglyContinuousSemigroup (TauCeti.Complexification (Lp ℝ p μ)) :=
    S.similar (e.symm.restrictScalars' ℝ)
  have hS_c : S_c.IsComplexLinear := isComplexLinear_similar hS e.symm
  have hpos_c : IsUniformlyEventuallyPositive S_c :=
    (isLpUniformlyEventuallyPositive_iff_similar S).mp hpos
  obtain ⟨C', hC', h_int_c⟩ := (hkreiss.similar e.symm).norm_integral_realOperator_le
    (zero_le_one.trans hα.le) hpos_c.isIndividuallyEventuallyPositive
  let K_e : ℝ := max 1 (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
  have hKe : ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K_e := le_max_right _ _
  have hKe_pos : 0 < K_e := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨M₀, hM₀_ge1, hM₀_unit⟩ := S.exists_norm_realOperator_le_on_unitInterval
  let C₀ : ℝ := max (K_e * C') M₀
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (zero_lt_one.trans_le hM₀_ge1) (le_max_right _ _)
  have h_large_int : ∀ (r : ℝ), 1 ≤ r → ∀ z : Lp ℂ p μ,
      ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖ ≤ K_e * C' * r ^ α * ‖z‖ := by
    intro r hr1 z
    have hcomm : ∫ s in (0 : ℝ)..r, S.realOperator s z =
        e (∫ s in (0 : ℝ)..r, S_c.realOperator s (e.symm z)) := by
      have hcongr : (fun s : ℝ ↦ S.realOperator s z) =
          fun s : ℝ ↦ e (S_c.realOperator s (e.symm z)) := funext fun s ↦ by
        dsimp [S_c]; rw [StronglyContinuousSemigroup.similar_realOperator_apply]
        simp [ContinuousLinearEquiv.coe_restrictScalars']
      rw [hcongr]
      exact (e.toContinuousLinearMap.restrictScalars ℝ).intervalIntegral_comp_comm
        ((S_c.continuous_realOperator_apply (e.symm z)).intervalIntegrable 0 r)
    have h_max : max α 1 = α := max_eq_left hα.le
    rw [hcomm]
    calc ‖e (∫ s in (0 : ℝ)..r, S_c.realOperator s (e.symm z))‖
        ≤ ‖e.toContinuousLinearMap‖ * ‖∫ s in (0 : ℝ)..r, S_c.realOperator s (e.symm z)‖ :=
          e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * (C' * r ^ max α 1 * ‖e.symm z‖) :=
          mul_le_mul_of_nonneg_left (h_int_c (e.symm z) r hr1) (norm_nonneg _)
      _ ≤ ‖e.toContinuousLinearMap‖ *
            (C' * r ^ α * (‖e.symm.toContinuousLinearMap‖ * ‖z‖)) := by
          rw [h_max]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (e.symm.toContinuousLinearMap.le_opNorm z)
            (mul_nonneg hC'.le (Real.rpow_nonneg (zero_le_one.trans hr1) _))) (norm_nonneg _)
      _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * C' * r ^ α * ‖z‖ := by
          ring
      _ ≤ K_e * C' * r ^ α * ‖z‖ := by gcongr
  have hS_int : ∀ (t : ℝ), 1 ≤ t → ∀ (r : ℝ), 0 < r → r ≤ t → ∀ z : Lp ℂ p μ,
      ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖ ≤ (C₀ * t ^ α) * ‖z‖ := by
    intro t ht1 r hr0 hrt z
    have htp : 1 ≤ t ^ α := Real.one_le_rpow ht1 (zero_le_one.trans hα.le)
    rcases le_or_gt 1 r with hr1 | hr_lt1
    · have hrα : r ^ α ≤ t ^ α :=
        Real.rpow_le_rpow (zero_le_one.trans hr1) hrt (zero_le_one.trans hα.le)
      calc ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖
          ≤ K_e * C' * r ^ α * ‖z‖ := h_large_int r hr1 z
        _ ≤ C₀ * t ^ α * ‖z‖ := by gcongr; exact le_max_left _ _
    · calc ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖
          ≤ ∫ s in (0 : ℝ)..r, ‖S.realOperator s z‖ :=
            intervalIntegral.norm_integral_le_integral_norm hr0.le
        _ ≤ ∫ _ in (0 : ℝ)..r, M₀ * ‖z‖ := by
            refine intervalIntegral.integral_mono_on hr0.le
              ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 r)
              intervalIntegrable_const fun s hs ↦ ((S.realOperator s).le_opNorm z).trans
                (mul_le_mul_of_nonneg_right (hM₀_unit s hs.1 (hs.2.trans hr_lt1.le))
                  (norm_nonneg z))
        _ = r * (M₀ * ‖z‖) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ 1 * (M₀ * ‖z‖) := mul_le_mul_of_nonneg_right hr_lt1.le (by positivity)
        _ ≤ t ^ α * (C₀ * ‖z‖) :=
            mul_le_mul htp (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
              (by positivity) (zero_le_one.trans htp)
        _ = C₀ * t ^ α * ‖z‖ := by ring
  obtain ⟨K, hK, h_rpow⟩ := integral_norm_rpow_le_of_lp_integral_bound hptop hS hpos
    (g := fun t ↦ C₀ * t ^ α) (c₀ := C₀) hC₀
    (fun t ht1 ↦ le_mul_of_one_le_right hC₀.le (Real.one_le_rpow ht1 (zero_le_one.trans hα.le)))
    hS_int
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let B : ℝ → ℝ := fun t ↦ (K ^ (1 / p.toReal) * C₀) * t ^ α
  have hB_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ B t := fun t ht1 ↦ by
    dsimp [B]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans ht1) _)
  have h_rpow_B : ∀ (z : Lp ℂ p μ) (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ^ p.toReal ≤ B t ^ p.toReal * ‖z‖ ^ p.toReal := by
    intro z t ht1
    refine (h_rpow z t ht1).trans_eq ?_
    have hKp : (K ^ (1 / p.toReal)) ^ p.toReal = K := by
      rw [← Real.rpow_mul hK.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    dsimp [B]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hK.le _) hC₀.le)
        (Real.rpow_nonneg (zero_le_one.trans ht1) _),
      Real.mul_rpow (Real.rpow_nonneg hK.le _) hC₀.le, hKp,
      Real.mul_rpow hC₀.le (Real.rpow_nonneg (zero_le_one.trans ht1) _)]
    ring
  obtain ⟨M₁, hM₁_ge1, hM₁_bd⟩ := lp_norm_realOperator_le_of_integral_rpow_le hptop S hB_nn h_rpow_B
  refine IsBigO.of_bound (M₁ * (K ^ (1 / p.toReal) * C₀))
    (eventually_atTop.mpr ⟨1, fun t ht1 ↦ ?_⟩)
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht1) _)]
  exact (hM₁_bd t ht1).trans_eq (by dsimp [B]; ring)

/-- **Remark 3.6 (2) — positive semigroup specialization**: for $1 \le p < \infty$, every positive
$\alpha$-Kreiss bounded complex-linear $C_0$-semigroup with $\alpha > 1$ on `Lp ℂ p μ` satisfies
$\|S_t\| = \mathcal{O}(t^\alpha)$ as $t \to \infty$. -/
theorem norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one_of_positive {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {α : ℝ} (hα : 1 < α) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpPositiveSemigroup S)
    (hkreiss : IsAlphaKreissBounded α S hS) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ α) :=
  norm_semigroup_isBigO_rpow_of_isAlphaKreissBounded_gt_one hptop hα hS
    hpos.isLpUniformlyEventuallyPositive hkreiss

end AlphaKreissLp

/-! ### 2. Discrete Single-Operator $L^p$ Growth Rate (`Theorem 3.7`) -/

section DiscreteLpGrowth

private lemma precomp_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (k : ℕ) (φ : StrongDual ℂ X) (y : X) :
    (((ContinuousLinearMap.precomp ℂ T) ^ k) φ) y = φ ((T ^ k) y) := by
  induction k generalizing φ y with
  | zero =>
      change ((1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ) y = φ ((1 : X →L[ℂ] X) y)
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.one_def]; rfl
  | succ m ihm =>
      rw [pow_succ', pow_succ]
      change ((ContinuousLinearMap.precomp ℂ T)
        (((ContinuousLinearMap.precomp ℂ T) ^ m) φ)) y = φ (((T ^ m) * T) y)
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, ihm φ (T y),
        ContinuousLinearMap.mul_def]
      rfl

private lemma precomp_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (k : ℕ) :
    ((ContinuousLinearMap.precomp ℂ T :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ^ k) =
      ContinuousLinearMap.precomp ℂ (T ^ k) :=
  ContinuousLinearMap.ext fun φ : StrongDual ℂ X ↦
    ContinuousLinearMap.ext fun y : X ↦ precomp_pow_apply T k φ y

private lemma discrete_dyadic_sum_pow_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {p q Cstar : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q) (hCstar : 0 ≤ Cstar)
    {n : ℕ} (hn : 2 ≤ n) (x : X)
    (hxstar_bd : ∀ (xstar : StrongDual ℂ X) (m : ℕ), 1 ≤ m → m ≤ n →
      ∑ k ∈ Finset.range m, ‖((ContinuousLinearMap.precomp ℂ T) ^ k) xstar‖ ^ q ≤
        (Cstar * (m : ℝ)) ^ q * ‖xstar‖ ^ q) :
    ((⌊Real.log (n : ℝ) / Real.log 2⌋₊ : ℝ) * ‖(T ^ n) x‖ ^ p) ≤
      (2 * Cstar) ^ p * ∑ m ∈ Finset.range n, ‖(T ^ m) x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hpq.symm.pos
  let T' : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ T
  let L : ℕ := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdyadic_l : ∀ l ∈ Finset.range L,
      ‖(T ^ n) x‖ ^ p ≤
        (2 * Cstar) ^ p *
          ∑ m ∈ Finset.Ioc (n - 2 ^ (l + 1)) (n - 2 ^ l), ‖(T ^ m) x‖ ^ p := by
    intro l hl
    have hl_lt : l < L := Finset.mem_range.mp hl
    have h2_le_real : ((2 ^ (l + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      simpa [Nat.cast_pow] using two_pow_le_of_le_floor_log' hn_real hl_lt
    have h2l1_le : 2 ^ (l + 1) ≤ n := by exact_mod_cast h2_le_real
    let a : ℕ := 2 ^ l
    let b : ℕ := 2 ^ (l + 1)
    have ha_pos : 0 < a := Nat.one_le_two_pow
    have hb_eq : b = 2 * a := by dsimp [a, b]; rw [pow_succ']
    obtain ⟨xstar, hxstar_norm, hxstar_eq⟩ := exists_dual_vector'' ℂ ((T ^ n) x)
    have hpair : ∀ k ∈ Finset.Ico a b, ((T' ^ k) xstar) ((T ^ (n - k)) x) = xstar ((T ^ n) x) :=
        fun k hk ↦ by
      have hk_le : k ≤ n := (Finset.mem_Ico.mp hk).2.le.trans h2l1_le
      rw [precomp_pow_apply T k xstar ((T ^ (n - k)) x)]
      have hpow : (T ^ k) ((T ^ (n - k)) x) = (T ^ n) x := by
        calc (T ^ k) ((T ^ (n - k)) x) = ((T ^ k * T ^ (n - k)) x) := rfl
          _ = (T ^ (k + (n - k))) x := by rw [← pow_add]
          _ = (T ^ n) x := by rw [Nat.add_sub_of_le hk_le]
      rw [hpow]
    have hsum_pair : ((b - a : ℕ) : ℝ) * ‖(T ^ n) x‖ ≤
        ∑ k ∈ Finset.Ico a b, ‖(T ^ (n - k)) x‖ * ‖(T' ^ k) xstar‖ := by
      have h1 : ((b - a : ℕ) : ℝ) * ‖(T ^ n) x‖ =
          ‖∑ k ∈ Finset.Ico a b, ((T' ^ k) xstar) ((T ^ (n - k)) x)‖ := by
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          hxstar_eq, norm_mul, Complex.norm_natCast]
        have hnorm_re : ‖((‖(T ^ n) x‖ : ℝ) : ℂ)‖ = ‖(T ^ n) x‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        change ((b - a : ℕ) : ℝ) * ‖(T ^ n) x‖ =
          ((b - a : ℕ) : ℝ) * ‖((‖(T ^ n) x‖ : ℝ) : ℂ)‖
        rw [hnorm_re]
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      exact (((T' ^ k) xstar).le_opNorm _).trans_eq (mul_comm _ _)
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Ico a b) hpq
      (f := fun k ↦ ‖(T ^ (n - k)) x‖) (g := fun k ↦ ‖(T' ^ k) xstar‖)
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    have hsum_q : ∑ k ∈ Finset.Ico a b, ‖(T' ^ k) xstar‖ ^ q ≤ (Cstar * (b : ℝ)) ^ q := by
      calc ∑ k ∈ Finset.Ico a b, ‖(T' ^ k) xstar‖ ^ q
          ≤ ∑ k ∈ Finset.range b, ‖(T' ^ k) xstar‖ ^ q :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
              fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        _ ≤ (Cstar * (b : ℝ)) ^ q * ‖xstar‖ ^ q :=
            hxstar_bd xstar b (by dsimp [b]; exact Nat.one_le_two_pow) h2l1_le
        _ ≤ (Cstar * (b : ℝ)) ^ q * (1 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxstar_norm hq0.le)
              (Real.rpow_nonneg (mul_nonneg hCstar (Nat.cast_nonneg b)) q)
        _ = (Cstar * (b : ℝ)) ^ q := by rw [Real.one_rpow, mul_one]
    have hq_rpow : (∑ k ∈ Finset.Ico a b, ‖(T' ^ k) xstar‖ ^ q) ^ (1 / q) ≤ Cstar * (b : ℝ) := by
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico a b, ‖(T' ^ k) xstar‖ ^ q :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      calc (∑ k ∈ Finset.Ico a b, ‖(T' ^ k) xstar‖ ^ q) ^ (1 / q)
          ≤ ((Cstar * (b : ℝ)) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow hnn hsum_q (one_div_nonneg.mpr hq0.le)
        _ = Cstar * (b : ℝ) := by
            rw [← Real.rpow_mul (mul_nonneg hCstar (Nat.cast_nonneg b)),
              mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hbij_p : ∑ k ∈ Finset.Ico a b, ‖(T ^ (n - k)) x‖ ^ p =
        ∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p :=
      Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ by
          rcases Finset.mem_Ico.mp hk with ⟨hka, hkb⟩
          rw [Finset.mem_Ioc]; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have hk₁' := (Finset.mem_Ico.mp hk₁).2.le.trans h2l1_le
          have hk₂' := (Finset.mem_Ico.mp hk₂).2.le.trans h2l1_le
          omega)
        (fun m hm ↦ by
          rw [Finset.mem_Ioc] at hm
          exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hsum_p_nn : 0 ≤ ∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have ha_real_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
    have hba_eq : ((b - a : ℕ) : ℝ) = (a : ℝ) := by
      have : b - a = a := by omega
      rw [this]
    have hb_real : (b : ℝ) = 2 * (a : ℝ) := by exact_mod_cast hb_eq
    have ha_mul : (a : ℝ) * ‖(T ^ n) x‖ ≤
        (a : ℝ) * ((2 * Cstar) *
          (∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p) ^ (1 / p)) := by
      calc (a : ℝ) * ‖(T ^ n) x‖
          = ((b - a : ℕ) : ℝ) * ‖(T ^ n) x‖ := by rw [hba_eq]
        _ ≤ ∑ k ∈ Finset.Ico a b, ‖(T ^ (n - k)) x‖ * ‖(T' ^ k) xstar‖ := hsum_pair
        _ ≤ (∑ k ∈ Finset.Ico a b, ‖(T ^ (n - k)) x‖ ^ p) ^ (1 / p) *
              (∑ k ∈ Finset.Ico a b, ‖(T' ^ k) xstar‖ ^ q) ^ (1 / q) := hholder
        _ ≤ (∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p) ^ (1 / p) * (Cstar * (b : ℝ)) := by
            rw [hbij_p]
            exact mul_le_mul_of_nonneg_left hq_rpow (Real.rpow_nonneg hsum_p_nn _)
        _ = (a : ℝ) * ((2 * Cstar) *
              (∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p) ^ (1 / p)) := by
            rw [hb_real]; ring
    have hnorm_le := le_of_mul_le_mul_left ha_mul ha_real_pos
    calc ‖(T ^ n) x‖ ^ p
        ≤ ((2 * Cstar) * (∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
      _ = (2 * Cstar) ^ p *
            ((∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p) ^ (1 / p)) ^ p :=
          Real.mul_rpow (mul_nonneg zero_le_two hCstar) (Real.rpow_nonneg hsum_p_nn _)
      _ = (2 * Cstar) ^ p * ∑ m ∈ Finset.Ioc (n - b) (n - a), ‖(T ^ m) x‖ ^ p := by
          rw [← Real.rpow_mul hsum_p_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsum_disj : ∑ l ∈ Finset.range L,
        ∑ m ∈ Finset.Ioc (n - 2 ^ (l + 1)) (n - 2 ^ l), ‖(T ^ m) x‖ ^ p ≤
      ∑ m ∈ Finset.range n, ‖(T ^ m) x‖ ^ p := by
    have htele : ∀ k : ℕ, k ≤ L →
        ∑ l ∈ Finset.range k,
            ∑ m ∈ Finset.Ioc (n - 2 ^ (l + 1)) (n - 2 ^ l), ‖(T ^ m) x‖ ^ p =
          ∑ m ∈ Finset.Ioc (n - 2 ^ k) (n - 1), ‖(T ^ m) x‖ ^ p := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
          have hj_lt : j < L := Nat.lt_of_succ_le hk
          have h2j1_le : 2 ^ (j + 1) ≤ n := by
            exact_mod_cast (by simpa [Nat.cast_pow] using
              two_pow_le_of_le_floor_log' hn_real hj_lt : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (n : ℝ))
          have h2j_le : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right zero_lt_two (Nat.le_succ j)
          have h1_le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have hIoc_eq : Finset.Ioc (n - 2 ^ (j + 1)) (n - 1) =
              Finset.Ioc (n - 2 ^ (j + 1)) (n - 2 ^ j) ∪
                Finset.Ioc (n - 2 ^ j) (n - 1) := by
            ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
          have hdisj : Disjoint (Finset.Ioc (n - 2 ^ (j + 1)) (n - 2 ^ j))
              (Finset.Ioc (n - 2 ^ j) (n - 1)) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2; simp only [Finset.mem_Ioc] at hm1 hm2; omega
          rw [hIoc_eq, Finset.sum_union hdisj, add_comm]
    rw [htele L le_rfl]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    intro m hm
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_range.mpr (by omega)
  calc ((L : ℝ) * ‖(T ^ n) x‖ ^ p)
      = ∑ _ ∈ Finset.range L, ‖(T ^ n) x‖ ^ p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ l ∈ Finset.range L, (2 * Cstar) ^ p *
          ∑ m ∈ Finset.Ioc (n - 2 ^ (l + 1)) (n - 2 ^ l), ‖(T ^ m) x‖ ^ p :=
        Finset.sum_le_sum hdyadic_l
    _ = (2 * Cstar) ^ p * ∑ l ∈ Finset.range L,
          ∑ m ∈ Finset.Ioc (n - 2 ^ (l + 1)) (n - 2 ^ l), ‖(T ^ m) x‖ ^ p :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Cstar) ^ p * ∑ m ∈ Finset.range n, ‖(T ^ m) x‖ ^ p :=
        mul_le_mul_of_nonneg_left hsum_disj (Real.rpow_nonneg (mul_nonneg zero_le_two hCstar) p)

private lemma discrete_norm_isBigO_div_log_rpow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) {p q C Cstar : ℝ} (hp : 1 < p)
    (hpq : p.HolderConjugate q) (hC : 0 ≤ C) (hCstar : 0 ≤ Cstar)
    (hx_bd : ∀ (x : X) (n : ℕ), 1 ≤ n →
      ∑ m ∈ Finset.range n, ‖(T ^ m) x‖ ^ p ≤ C * (n : ℝ) ^ p * ‖x‖ ^ p)
    (hxstar_bd : ∀ (xstar : StrongDual ℂ X) (m : ℕ), 1 ≤ m →
      ∑ k ∈ Finset.range m, ‖((ContinuousLinearMap.precomp ℂ T) ^ k) xstar‖ ^ q ≤
        (Cstar * (m : ℝ)) ^ q * ‖xstar‖ ^ q) :
    (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_big : ℝ := (2 * Cstar) * C ^ (1 / p) * (2 * Real.log 2) ^ (1 / p)
  refine IsBigO.of_bound C_big (eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let L : ℕ := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
  have hL_pos : 0 < (L : ℝ) := by
    have hfl : 1 ≤ L := Nat.le_floor <| by
      rw [le_div_iff₀ hlog2]
      calc ((1 : ℕ) : ℝ) * Real.log 2 = Real.log 2 := by simp
        _ ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two (by linarith)
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hop_le : ‖T ^ n‖ ≤ C_big * ((n : ℝ) / Real.log (n : ℝ) ^ (1 / p)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have h_dyad := (discrete_dyadic_sum_pow_norm_le T hp hpq hCstar (by omega : 2 ≤ n) x
      (fun xstar m hm _ ↦ hxstar_bd xstar m hm)).trans
      (mul_le_mul_of_nonneg_left (hx_bd x n hn1)
        (Real.rpow_nonneg (mul_nonneg zero_le_two hCstar) p))
    have hdiv_L : ‖(T ^ n) x‖ ^ p ≤
        ((2 * Cstar) * C ^ (1 / p) * (n : ℝ) * ‖x‖ / (L : ℝ) ^ (1 / p)) ^ p := by
      have h1 : ‖(T ^ n) x‖ ^ p ≤ (2 * Cstar) ^ p * (C * (n : ℝ) ^ p * ‖x‖ ^ p) / (L : ℝ) :=
        (le_div_iff₀' hL_pos).mpr h_dyad
      refine h1.trans_eq ?_
      have hL_rpow : ((L : ℝ) ^ (1 / p)) ^ p = (L : ℝ) := by
        rw [← Real.rpow_mul hL_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hCp : (C ^ (1 / p)) ^ p = C := by
        rw [← Real.rpow_mul hC, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _), hL_rpow,
        Real.mul_rpow (by positivity) (norm_nonneg x),
        Real.mul_rpow (by positivity) (Nat.cast_nonneg n),
        Real.mul_rpow (mul_nonneg zero_le_two hCstar) (Real.rpow_nonneg hC _), hCp]
      ring
    have hnorm_x : ‖(T ^ n) x‖ ≤
        (2 * Cstar) * C ^ (1 / p) * (n : ℝ) * ‖x‖ / (L : ℝ) ^ (1 / p) :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) (div_nonneg (by positivity)
        (Real.rpow_nonneg hL_pos.le _)) hp0).mp hdiv_L
    calc ‖(T ^ n) x‖
        ≤ (2 * Cstar) * C ^ (1 / p) * (n : ℝ) * ‖x‖ * ((L : ℝ) ^ (1 / p))⁻¹ := by
          rwa [div_eq_mul_inv] at hnorm_x
      _ ≤ (2 * Cstar) * C ^ (1 / p) * (n : ℝ) * ‖x‖ *
            ((2 * Real.log 2) ^ (1 / p) * (Real.log (n : ℝ) ^ (1 / p))⁻¹) :=
          mul_le_mul_of_nonneg_left (floor_log_inv_rpow_le' hn_real hp0) (by positivity)
      _ = C_big * ((n : ℝ) / Real.log (n : ℝ) ^ (1 / p)) * ‖x‖ := by
          dsimp [C_big]; rw [div_eq_mul_inv]; ring
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
    (div_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlogn_pos.le _))]
  exact hop_le

/-- **Theorem 3.7**: for $1 < p < \infty$ with conjugate exponent
$q$ and a $\sigma$-finite measure $\mu$, every uniformly eventually positive, Cesàro-bounded
bounded complex-linear operator $T$ on `Lp ℂ p μ` satisfies
$\|T^n\| = \mathcal{O}(n / (\log n)^{\max\{1/p, 1/q\}})$ as $n \to \infty$. -/
theorem maintheorem_lp_discrete_growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ}
    (hpos : IsLpDiscreteUniformlyEventuallyPositive T) (hces : IsDiscreteCesaroBounded T) :
    (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) ^ max (1 / p.toReal) (1 / q.toReal)) := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1 |>.ne
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_real : 1 < p.toReal := hpq_real.lt
  have hq_real : 1 < q.toReal := hpq_real.symm.lt
  have hp0 : 0 < p.toReal := hpq_real.pos
  have hq0 : 0 < q.toReal := hpq_real.symm.pos
  let eDual : Lp ℂ q μ ≃ₗᵢ[ℂ] StrongDual ℂ (Lp ℂ p μ) :=
    MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ q p hp_top
  let eDual_p : Lp ℂ p μ ≃ₗᵢ[ℂ] StrongDual ℂ (Lp ℂ q μ) :=
    MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p q hq_top
  let T' : StrongDual ℂ (Lp ℂ p μ) →L[ℂ] StrongDual ℂ (Lp ℂ p μ) :=
    ContinuousLinearMap.precomp ℂ T
  let T_q : Lp ℂ q μ →L[ℂ] Lp ℂ q μ := eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv T'
  have hTq_pow : ∀ k : ℕ, T_q ^ k =
      eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv (T' ^ k) :=
    fun k ↦ (map_pow eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv T' k).symm
  have hpos_q : IsLpDiscreteUniformlyEventuallyPositive T_q := by
    obtain ⟨n₀, hn₀⟩ := isLpDiscreteUniformlyEventuallyPositive_iff.mp hpos
    refine isLpDiscreteUniformlyEventuallyPositive_iff.mpr ⟨n₀, fun n hn g hg ↦ ?_⟩
    rw [MeasureTheory.Lp.dualEquivOfHolderConjugate_nonneg_iff (μ := μ) hp_top]
    intro f hf
    have hev : (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ q p hp_top) ((T_q ^ n) g) f =
        (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ q p hp_top) g ((T ^ n) f) := by
      have hTqn : (T_q ^ n) g = eDual.symm ((T' ^ n) (eDual g)) := by
        rw [hTq_pow n, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
        simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
        rfl
      rw [hTqn, eDual.apply_symm_apply]
      change ((T' ^ n) (eDual g)) f = eDual g ((T ^ n) f)
      rw [precomp_pow T n, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    rw [hev]
    exact (MeasureTheory.Lp.dualEquivOfHolderConjugate_nonneg_iff (μ := μ) hp_top g).mp hg
      ((T ^ n) f) (hn₀ n hn hf)
  have hnorm_sum_dual : ∀ A : Lp ℂ p μ →L[ℂ] Lp ℂ p μ,
      ‖eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
          (ContinuousLinearMap.precomp ℂ A)‖ = ‖A‖ := fun A ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
      rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        eDual.symm.norm_map, ContinuousLinearMap.precomp_apply]
      calc ‖(eDual g).comp A‖ ≤ ‖eDual g‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖A‖ * ‖g‖ := by rw [eDual.norm_map, mul_comm]
    · rw [← ContinuousLinearMap.norm_precomp (𝕜 := ℂ) A]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
      have happ : ContinuousLinearMap.precomp ℂ A φ =
          eDual ((eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
            (ContinuousLinearMap.precomp ℂ A)) (eDual.symm φ)) := by
        rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
        simp [eDual.apply_symm_apply]
      rw [happ, eDual.norm_map]
      calc ‖(eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
              (ContinuousLinearMap.precomp ℂ A)) (eDual.symm φ)‖
          ≤ ‖eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
              (ContinuousLinearMap.precomp ℂ A)‖ * ‖eDual.symm φ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
              (ContinuousLinearMap.precomp ℂ A)‖ * ‖φ‖ := by
            rw [eDual.symm.norm_map]
  have hces_q : IsDiscreteCesaroBounded T_q := by
    obtain ⟨C₀, hC₀, hbd⟩ := isDiscreteCesaroBounded_iff.mp hces
    refine isDiscreteCesaroBounded_iff.mpr ⟨C₀, hC₀, fun n hn ↦ ?_⟩
    have hsum_q : ∑ k ∈ Finset.range n, T_q ^ k =
        eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
          (ContinuousLinearMap.precomp ℂ (∑ k ∈ Finset.range n, T ^ k)) := by
      have hsum_T' : ∑ k ∈ Finset.range n, T' ^ k =
          ContinuousLinearMap.precomp ℂ (∑ k ∈ Finset.range n, T ^ k) := by
        ext φ f
        rw [sum_apply, sum_apply,
          ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          sum_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact precomp_pow_apply T k φ f
      calc ∑ k ∈ Finset.range n, T_q ^ k
          = ∑ k ∈ Finset.range n,
              eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv (T' ^ k) :=
            Finset.sum_congr rfl fun k _ ↦ hTq_pow k
        _ = eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
              (∑ k ∈ Finset.range n, T' ^ k) := (map_sum _ _ _).symm
        _ = eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
              (ContinuousLinearMap.precomp ℂ (∑ k ∈ Finset.range n, T ^ k)) := by
            rw [hsum_T']
    rw [hsum_q, hnorm_sum_dual]
    exact hbd n hn
  obtain ⟨Cp, hCp, hbd_p⟩ := sum_norm_rpow_le_of_lp_discreteCesaroBounded hp_top hpos hces
  obtain ⟨Cq, hCq, hbd_q⟩ := sum_norm_rpow_le_of_lp_discreteCesaroBounded hq_top hpos_q hces_q
  have hbd_star : ∀ (xstar : StrongDual ℂ (Lp ℂ p μ)) (m : ℕ), 1 ≤ m →
      ∑ k ∈ Finset.range m, ‖(T' ^ k) xstar‖ ^ q.toReal ≤
        (Cq ^ (1 / q.toReal) * (m : ℝ)) ^ q.toReal * ‖xstar‖ ^ q.toReal := by
    intro xstar m hm
    have hcongr : ∑ k ∈ Finset.range m, ‖(T' ^ k) xstar‖ ^ q.toReal =
        ∑ k ∈ Finset.range m, ‖(T_q ^ k) (eDual.symm xstar)‖ ^ q.toReal := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hTq_pow k, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
      simp [eDual.apply_symm_apply, eDual.symm.norm_map]
    rw [hcongr]
    refine (hbd_q (eDual.symm xstar) m hm).trans_eq ?_
    have hCqp : (Cq ^ (1 / q.toReal)) ^ q.toReal = Cq := by
      rw [← Real.rpow_mul hCq.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    rw [eDual.symm.norm_map,
      Real.mul_rpow (Real.rpow_nonneg hCq.le _) (Nat.cast_nonneg m), hCqp]
  have h_p := discrete_norm_isBigO_div_log_rpow T hp_real hpq_real hCp.le
    (Real.rpow_nonneg hCq.le _) hbd_p hbd_star
  let Tq' : StrongDual ℂ (Lp ℂ q μ) →L[ℂ] StrongDual ℂ (Lp ℂ q μ) :=
    ContinuousLinearMap.precomp ℂ T_q
  have hbd_q_star : ∀ (Φ : StrongDual ℂ (Lp ℂ q μ)) (m : ℕ), 1 ≤ m →
      ∑ k ∈ Finset.range m, ‖(Tq' ^ k) Φ‖ ^ p.toReal ≤
        (Cp ^ (1 / p.toReal) * (m : ℝ)) ^ p.toReal * ‖Φ‖ ^ p.toReal := by
    intro Φ m hm
    have hcongr : ∑ k ∈ Finset.range m, ‖(Tq' ^ k) Φ‖ ^ p.toReal =
        ∑ k ∈ Finset.range m, ‖(T ^ k) (eDual_p.symm Φ)‖ ^ p.toReal := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq_k : (Tq' ^ k) Φ = eDual_p ((T ^ k) (eDual_p.symm Φ)) := by
        ext g
        have h1 : ((Tq' ^ k) Φ) g = eDual_p (eDual_p.symm Φ) ((T_q ^ k) g) := by
          rw [precomp_pow T_q k, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
            eDual_p.apply_symm_apply]
        have hsymm : ∀ (f : Lp ℂ p μ) (h : Lp ℂ q μ), eDual_p f h = eDual h f := fun f h ↦ by
          dsimp [eDual_p, eDual]
          rw [MeasureTheory.Lp.dualEquivOfHolderConjugate_apply,
            MeasureTheory.Lp.dualEquivOfHolderConjugate_apply]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
        rw [h1, hsymm]
        have h2 : eDual ((T_q ^ k) g) (eDual_p.symm Φ) =
            ((T' ^ k) (eDual g)) (eDual_p.symm Φ) := by
          rw [hTq_pow k, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
          simp [eDual.apply_symm_apply]
        rw [h2, precomp_pow T k, ContinuousLinearMap.precomp_apply,
          ContinuousLinearMap.comp_apply, ← hsymm]
      rw [heq_k, eDual_p.norm_map]
    rw [hcongr]
    refine (hbd_p (eDual_p.symm Φ) m hm).trans_eq ?_
    have hCpp : (Cp ^ (1 / p.toReal)) ^ p.toReal = Cp := by
      rw [← Real.rpow_mul hCp.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [eDual_p.symm.norm_map,
      Real.mul_rpow (Real.rpow_nonneg hCp.le _) (Nat.cast_nonneg m), hCpp]
  have h_q_dual := discrete_norm_isBigO_div_log_rpow T_q hq_real hpq_real.symm hCq.le
    (Real.rpow_nonneg hCp.le _) hbd_q hbd_q_star
  have h_q : (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) ^ (1 / q.toReal)) := by
    have h_norm_eq : ∀ n : ℕ, ‖T ^ n‖ = ‖T_q ^ n‖ := fun n ↦ by
      rw [hTq_pow n]
      change ‖T ^ n‖ =
        ‖eDual.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv (T' ^ n)‖
      rw [show T' ^ n = ContinuousLinearMap.precomp ℂ (T ^ n) from precomp_pow T n,
        hnorm_sum_dual (T ^ n)]
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans h_q_dual
    rw [h_norm_eq n, one_mul]
  rcases le_total (1 / p.toReal) (1 / q.toReal) with hle | hge
  · simpa only [max_eq_right hle] using h_q
  · simpa only [max_eq_left hge] using h_p

/-- **Theorem 3.7 — Kreiss-bounded variant**: for $1 < p < \infty$
with conjugate exponent $q$ and a $\sigma$-finite measure $\mu$, every uniformly eventually
positive, discrete Kreiss-bounded complex-linear operator $T$ on `Lp ℂ p μ` satisfies
$\|T^n\| = \mathcal{O}(n / (\log n)^{\max\{1/p, 1/q\}})$ as $n \to \infty$. -/
theorem maintheorem_lp_discrete_growth_of_kreissBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp_top : p ≠ ∞) {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ}
    (hpos : IsLpDiscreteUniformlyEventuallyPositive T) (hkreiss : IsDiscreteKreissBounded T) :
    (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) ^ max (1 / p.toReal) (1 / q.toReal)) :=
  maintheorem_lp_discrete_growth hp1 hp_top hpos
    (hkreiss.isDiscreteCesaroBounded_of_lp hpos.isLpDiscreteIndividuallyEventuallyPositive)

end DiscreteLpGrowth

end Papers.arxiv_2207_08443

end
