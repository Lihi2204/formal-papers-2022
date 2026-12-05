module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2210_16589.SubsetSumBounds
public import Papers.arxiv_2210_16589.SubsetSumConcentration
public import Papers.arxiv_2210_16589.SubsetSumExtension
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset-Sum Errata Counterexamples (`arXiv:2210.16589v1`, Items 1–2)

Formalizes counterexamples on the canonical mathematical carriers (`rsspMeasure`, `feasibleSet`,
`IsEpsExtension`, `IsEpsExtensionOnIcc`, `HasPerturbedSubsetApprox`, `approxInd`) for the two
Appendix A compiled-source discrepancies in Xiong, Liao, and Kyrillidis (`arXiv:2210.16589v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.erratum_eps_gt_one_hoeffding_ineq`: Cramér/exponential-tilting
  counterexample showing that the displayed $\varepsilon > 1$ Hoeffding inequality
  $\mathbb{P}(|\sum_{i=1}^m x_i| \ge m\varepsilon/2) \le \exp(-m\varepsilon^2/2)$ fails at
  $\varepsilon = 21/20 > 1$ for sufficiently large $m \ge 1$.
- `Papers.arxiv_2210_16589.erratum_eps_gt_one_hoeffding_claim`: counterexample showing that for
  $m = 1$, $\varepsilon = 6/5 > 1$, and $s = \exp(-36/25)$, both $m = \varepsilon^{-2}\log(s^{-1})$
  and $m\varepsilon \ge 1$ hold, yet the exact-approximation event has `rsspMeasure 1` probability
  at most $7/10 < 1 - s$.
- `Papers.arxiv_2210_16589.paperHatF`,
  `Papers.arxiv_2210_16589.erratum_unperturbed_extension_overlap`,
  `Papers.arxiv_2210_16589.erratum_unperturbed_extension_gt_one`: counterexamples showing that
  choosing $S_k \in \Xi_\varepsilon(\mathcal{F}_{k,\eta})$ from the unperturbed feasible sets
  yields $\hat{f}_2(-2/5) + g_2(-2/5) = 2 > 1$ and $\hat{f}_3(-1/5) = 2 > 1 \ge f_{3,\eta}(-1/5)$.

## Source correspondence

- `sample_paper.tex`, Appendix A $\varepsilon > 1$ regime
  (L600–604): `erratum_eps_gt_one_hoeffding_ineq`, `erratum_eps_gt_one_hoeffding_claim`.
- `sample_paper.tex`, Appendix A Definition 1 & Lemma 3
  (L627–632, L666–692): `erratum_unperturbed_extension_overlap`,
  `erratum_unperturbed_extension_gt_one`.

## Formalization Notes

Documents Items 1–2 of `README.md#formalization-notes`, each paired with a proved repaired
theorem in `SubsetSumBounds.lean` or `SubsetSumExtension.lean`.
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2210_16589

noncomputable section

/-! ### Uniform-measure helpers -/

section UniformHelpers

private theorem uniformMeasure_Icc_real {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (TauCeti.Probability.uniformMeasure (-1) 1).real (Set.Icc a b) = (b - a) / 2 := by
  have hinter : Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1 =
      if a = -1 then Set.Ioc (-1 : ℝ) b else Set.Icc a b := by
    split_ifs with h
    · subst h
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨_, hxb⟩, hx1, _⟩; exact ⟨hx1, hxb⟩
      · rintro ⟨hx1, hxb⟩; exact ⟨⟨hx1.le, hxb⟩, hx1, hxb.trans hb⟩
    · ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · exact fun hx ↦ hx.1
      · intro hx
        have hlt : -1 < a := lt_of_le_of_ne ha (Ne.symm h)
        exact ⟨hx, hlt.trans_le hx.1, hx.2.trans hb⟩
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, hinter]
  have hvol : volume (if a = -1 then Set.Ioc (-1 : ℝ) b else Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
    split_ifs with h
    · subst h; rw [Real.volume_Ioc]
    · rw [Real.volume_Icc]
  rw [hvol, show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem uniform_exp_integral {s : ℝ} (hs : s ≠ 0) :
    ∫ y, Real.exp (s * y) ∂(TauCeti.Probability.uniformMeasure (-1) 1) =
      (Real.exp s - Real.exp (-s)) / (2 * s) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) / s) (Real.exp (s * y)) y := fun y _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ s * t) s y := by
      simpa using (hasDerivAt_id y).const_mul s
    have hdiv := (hmul.exp).div_const s
    rwa [mul_div_cancel_right₀ _ hs] at hdiv
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (s * y)) volume (-1 : ℝ) 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : s * (1 : ℝ) = s := mul_one s
  have h2 : s * (-1 : ℝ) = -s := mul_neg_one s
  rw [h1, h2]
  field_simp [hs]
  ring

private theorem rsspMeasure_exp_sum_integral {m : ℕ} {s : ℝ} (hs : s ≠ 0) :
    ∫ x : Fin m → ℝ, Real.exp (s * ∑ i : Fin m, x i) ∂(rsspMeasure m) =
      ((Real.exp s - Real.exp (-s)) / (2 * s)) ^ m := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hfn : (fun x : Fin m → ℝ ↦ Real.exp (s * ∑ i : Fin m, x i)) =
      fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (s * x i) := by
    ext x
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hfn, rsspMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_pow (f := fun y : ℝ ↦ Real.exp (s * y)),
    Fintype.card_fin, uniform_exp_integral hs]

private theorem integrable_exp_sum_rsspMeasure (m : ℕ) (s : ℝ) :
    Integrable (fun x : Fin m → ℝ ↦ Real.exp (s * ∑ i : Fin m, x i)) (rsspMeasure m) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmeas : Measurable (fun x : Fin m → ℝ ↦ Real.exp (s * ∑ i : Fin m, x i)) :=
    Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i))
  have hae_coord : ∀ i : Fin m, ∀ᵐ x ∂(rsspMeasure m), x i ∈ Set.Ioc (-1 : ℝ) 1 := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i : (Fin m → ℝ) → ℝ)
        (rsspMeasure m) (TauCeti.Probability.uniformMeasure (-1) 1) := by
      rw [rsspMeasure_def]
      exact MeasureTheory.measurePreserving_eval _ i
    exact hmp.quasiMeasurePreserving.ae TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae : ∀ᵐ x ∂(rsspMeasure m),
      ‖Real.exp (s * ∑ i : Fin m, x i)‖ ≤ Real.exp (|s| * (m : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hae_coord] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hsum_abs : |∑ i : Fin m, x i| ≤ (m : ℝ) := by
      calc |∑ i : Fin m, x i|
          ≤ ∑ i : Fin m, |x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            abs_le.mpr ⟨(hx i).1.le, (hx i).2⟩
        _ = (m : ℝ) := by simp
    calc s * ∑ i : Fin m, x i
        ≤ |s * ∑ i : Fin m, x i| := le_abs_self _
      _ = |s| * |∑ i : Fin m, x i| := abs_mul _ _
      _ ≤ |s| * (m : ℝ) := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg s)
  exact Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|s| * (m : ℝ))) hae

end UniformHelpers

/-! ### Erratum 1: Appendix A $\varepsilon > 1$ Hoeffding and exact-approximation bound -/

section EpsGtOneCounterexample

private theorem exp_two_bounds :
    (73441 / 10000 : ℝ) < Real.exp 2 ∧ Real.exp (-2 : ℝ) < 7 / 50 ∧
    (53 : ℝ) < Real.exp 4 ∧ Real.exp 4 < (55 : ℝ) := by
  have he_lo : (271 / 100 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < (272 / 100 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2_lo : (73441 / 10000 : ℝ) < Real.exp 2 := by
    have hsq : (271 / 100 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
    rw [← hexp2] at hsq
    norm_num at hsq
    exact hsq
  have hneg2_hi : Real.exp (-2 : ℝ) < 7 / 50 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_strictAnti₀ (by norm_num) h2_lo).trans (by norm_num)
  have h4_lo : (53 : ℝ) < Real.exp 4 := by
    rw [hexp4]
    have h2 : (27 / 10 : ℝ) < Real.exp 1 := by linarith
    have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
    norm_num at hpow
    linarith
  have h4_hi : Real.exp 4 < (55 : ℝ) := by
    rw [hexp4]
    have hpow : Real.exp 1 ^ 4 < (272 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
    norm_num at hpow
    linarith
  exact ⟨h2_lo, hneg2_hi, h4_lo, h4_hi⟩

private theorem hasDerivAt_unifMGF_two :
    HasDerivAt (fun s : ℝ ↦ (Real.exp s - Real.exp (-s)) / (2 * s))
      ((Real.exp 2 + 3 * Real.exp (-2)) / 8) 2 := by
  have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp s - Real.exp (-s))
      (Real.exp 2 - Real.exp (-2) * (-1)) 2 :=
    (Real.hasDerivAt_exp 2).sub ((hasDerivAt_neg (2 : ℝ)).exp)
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 2 := by
    simpa using (hasDerivAt_id (2 : ℝ)).const_mul (2 : ℝ)
  have hdiv := hnum.div hden (by norm_num : (2 : ℝ) * 2 ≠ 0)
  convert hdiv using 1
  ring

private theorem exists_tilt_left :
    ∃ u₁ : ℝ, 0 < u₁ ∧ u₁ < 2 ∧
      Real.exp (u₁ * (21 / 40)) * ((Real.exp (2 - u₁) - Real.exp (-(2 - u₁))) / (2 * (2 - u₁))) <
        (Real.exp 2 - Real.exp (-2)) / 4 := by
  let M : ℝ → ℝ := fun s ↦ (Real.exp s - Real.exp (-s)) / (2 * s)
  let g₁ : ℝ → ℝ := fun s ↦ Real.exp (-s * (21 / 40)) * M s
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * (21 / 40)))
      (Real.exp (-(2 : ℝ) * (21 / 40)) * -(21 / 40)) 2 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * (21 / 40)) (-(21 / 40)) 2 := by
      simpa using ((hasDerivAt_neg (2 : ℝ)).mul_const (21 / 40 : ℝ))
    exact hlin.exp
  have hg₁ : HasDerivAt g₁
      (Real.exp (-(2 : ℝ) * (21 / 40)) *
        ((Real.exp 2 + 3 * Real.exp (-2)) / 8 - (21 / 40) * M 2)) 2 := by
    have hprod := hexp_d.mul hasDerivAt_unifMGF_two
    convert hprod using 1
    dsimp only [M]
    ring
  have hd₁_pos : 0 < Real.exp (-(2 : ℝ) * (21 / 40)) *
      ((Real.exp 2 + 3 * Real.exp (-2)) / 8 - (21 / 40) * M 2) := by
    apply mul_pos (Real.exp_pos _)
    have h4_hi : Real.exp 4 < 55 := exp_two_bounds.2.2.2
    have hmul : Real.exp 4 * Real.exp (-2) = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    have hdiff : (Real.exp 2 + 3 * Real.exp (-2)) / 8 - (21 / 40) * M 2 =
        (81 - Real.exp 4) * Real.exp (-2) / 160 := by
      dsimp only [M]
      rw [sub_mul, hmul]
      ring
    rw [hdiff]
    have hneg2_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
    nlinarith
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hg₁).1
  have hev1 : ∀ᶠ s in 𝓝[<] (2 : ℝ), 0 < slope g₁ 2 s :=
    htend.eventually (Ioi_mem_nhds hd₁_pos)
  have hev2 : ∀ᶠ s in 𝓝[<] (2 : ℝ), 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hev3 : ∀ᶠ s in 𝓝[<] (2 : ℝ), s < 2 := self_mem_nhdsWithin
  obtain ⟨s₁, hs1_slope, hs1_pos, hs1_lt⟩ := (hev1.and (hev2.and hev3)).exists
  rw [slope_def_field] at hs1_slope
  have hsub_neg : s₁ - 2 < 0 := sub_neg.mpr hs1_lt
  have hglt : g₁ s₁ < g₁ 2 := by
    have hmul := mul_neg_of_pos_of_neg hs1_slope hsub_neg
    rw [div_mul_cancel₀ _ hsub_neg.ne] at hmul
    linarith
  refine ⟨2 - s₁, by linarith, by linarith, ?_⟩
  have h2sub : 2 - (2 - s₁) = s₁ := by ring
  rw [h2sub]
  dsimp only [g₁, M] at hglt
  have hfactor : Real.exp (-(2 : ℝ) * (21 / 40)) *
      (Real.exp ((2 - s₁) * (21 / 40)) * ((Real.exp s₁ - Real.exp (-s₁)) / (2 * s₁))) =
      Real.exp (-s₁ * (21 / 40)) * ((Real.exp s₁ - Real.exp (-s₁)) / (2 * s₁)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmul_lt : Real.exp (-(2 : ℝ) * (21 / 40)) *
      (Real.exp ((2 - s₁) * (21 / 40)) * ((Real.exp s₁ - Real.exp (-s₁)) / (2 * s₁))) <
      Real.exp (-(2 : ℝ) * (21 / 40)) * ((Real.exp 2 - Real.exp (-2)) / 4) := by
    rw [hfactor]
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hglt
  exact lt_of_mul_lt_mul_left hmul_lt (Real.exp_pos _).le

private theorem exists_tilt_right :
    ∃ u₂ : ℝ, 0 < u₂ ∧
      Real.exp (-u₂ * (11 / 20)) * ((Real.exp (2 + u₂) - Real.exp (-(2 + u₂))) / (2 * (2 + u₂))) <
        (Real.exp 2 - Real.exp (-2)) / 4 := by
  let M : ℝ → ℝ := fun s ↦ (Real.exp s - Real.exp (-s)) / (2 * s)
  let g₂ : ℝ → ℝ := fun s ↦ Real.exp (-s * (11 / 20)) * M s
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * (11 / 20)))
      (Real.exp (-(2 : ℝ) * (11 / 20)) * -(11 / 20)) 2 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * (11 / 20)) (-(11 / 20)) 2 := by
      simpa using ((hasDerivAt_neg (2 : ℝ)).mul_const (11 / 20 : ℝ))
    exact hlin.exp
  have hg₂ : HasDerivAt g₂
      (Real.exp (-(2 : ℝ) * (11 / 20)) *
        ((Real.exp 2 + 3 * Real.exp (-2)) / 8 - (11 / 20) * M 2)) 2 := by
    have hprod := hexp_d.mul hasDerivAt_unifMGF_two
    convert hprod using 1
    dsimp only [M]
    ring
  have hd₂_neg : Real.exp (-(2 : ℝ) * (11 / 20)) *
      ((Real.exp 2 + 3 * Real.exp (-2)) / 8 - (11 / 20) * M 2) < 0 := by
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    have h4_lo : 53 < Real.exp 4 := exp_two_bounds.2.2.1
    have hmul : Real.exp 4 * Real.exp (-2) = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    have hdiff : (Real.exp 2 + 3 * Real.exp (-2)) / 8 - (11 / 20) * M 2 =
        (41 - Real.exp 4) * Real.exp (-2) / 80 := by
      dsimp only [M]
      rw [sub_mul, hmul]
      ring
    rw [hdiff]
    have hneg2_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
    nlinarith
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hg₂).2
  have hev1 : ∀ᶠ s in 𝓝[>] (2 : ℝ), slope g₂ 2 s < 0 :=
    htend.eventually (Iio_mem_nhds hd₂_neg)
  have hev2 : ∀ᶠ s in 𝓝[>] (2 : ℝ), 2 < s := self_mem_nhdsWithin
  obtain ⟨s₂, hs2_slope, hs2_gt⟩ := (hev1.and hev2).exists
  rw [slope_def_field] at hs2_slope
  have hsub_pos : 0 < s₂ - 2 := sub_pos.mpr hs2_gt
  have hglt : g₂ s₂ < g₂ 2 := by
    have hmul := mul_neg_of_neg_of_pos hs2_slope hsub_pos
    rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
    linarith
  refine ⟨s₂ - 2, by linarith, ?_⟩
  have h2add : 2 + (s₂ - 2) = s₂ := by ring
  rw [h2add]
  dsimp only [g₂, M] at hglt
  have hfactor : Real.exp (-(2 : ℝ) * (11 / 20)) *
      (Real.exp (-(s₂ - 2) * (11 / 20)) * ((Real.exp s₂ - Real.exp (-s₂)) / (2 * s₂))) =
      Real.exp (-s₂ * (11 / 20)) * ((Real.exp s₂ - Real.exp (-s₂)) / (2 * s₂)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmul_lt : Real.exp (-(2 : ℝ) * (11 / 20)) *
      (Real.exp (-(s₂ - 2) * (11 / 20)) * ((Real.exp s₂ - Real.exp (-s₂)) / (2 * s₂))) <
      Real.exp (-(2 : ℝ) * (11 / 20)) * ((Real.exp 2 - Real.exp (-2)) / 4) := by
    rw [hfactor]
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hglt
  exact lt_of_mul_lt_mul_left hmul_lt (Real.exp_pos _).le

/-- Counterexample disproving the displayed $\varepsilon > 1$ Hoeffding inequality in Appendix A
(`sample_paper.tex`, line 602): at $\varepsilon = 21/20 > 1$, there exists $m \ge 1$ such that
$\exp(-m\varepsilon^2 / 2) < \mathbb{P}_{x \sim \mathrm{Unif}[-1,1]^m}(|\sum_{i=1}^m x_i| \ge
m\varepsilon / 2)$. -/
theorem erratum_eps_gt_one_hoeffding_ineq :
    ∃ m : ℕ, 1 ≤ m ∧
      let ε : ℝ := 21 / 20
      1 < ε ∧
        Real.exp (-(m : ℝ) * ε ^ 2 / 2) <
          (rsspMeasure m).real {x : Fin m → ℝ | (m : ℝ) * ε / 2 ≤ |∑ i : Fin m, x i|} := by
  let M : ℝ → ℝ := fun s ↦ (Real.exp s - Real.exp (-s)) / (2 * s)
  have hM2_eq : M 2 = (Real.exp 2 - Real.exp (-2)) / 4 := by dsimp only [M]; ring
  have hM2_pos : 0 < M 2 := by
    rw [hM2_eq]
    linarith [exp_two_bounds.1, exp_two_bounds.2.1]
  obtain ⟨u₁, hu₁_pos, hu₁_lt, hlt₁⟩ := exists_tilt_left
  obtain ⟨u₂, hu₂_pos, hlt₂⟩ := exists_tilt_right
  let r₁ : ℝ := Real.exp (u₁ * (21 / 40)) * M (2 - u₁) / M 2
  let r₂ : ℝ := Real.exp (-u₂ * (11 / 20)) * M (2 + u₂) / M 2
  have hM_pos_of_pos : ∀ s : ℝ, 0 < s → 0 < M s := fun s hs ↦ by
    dsimp only [M]
    apply div_pos _ (by positivity)
    have hlt : -s < s := by linarith
    linarith [Real.exp_lt_exp.mpr hlt]
  have hr₁_nn : 0 ≤ r₁ := by
    dsimp only [r₁]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hM_pos_of_pos (2 - u₁) (by linarith)).le)
      hM2_pos.le
  have hr₁_lt : r₁ < 1 := by
    dsimp only [r₁]
    rw [div_lt_one hM2_pos, hM2_eq]
    exact hlt₁
  have hr₂_nn : 0 ≤ r₂ := by
    dsimp only [r₂]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hM_pos_of_pos (2 + u₂) (by linarith)).le)
      hM2_pos.le
  have hr₂_lt : r₂ < 1 := by
    dsimp only [r₂]
    rw [div_lt_one hM2_pos, hM2_eq]
    exact hlt₂
  let base : ℝ := Real.exp (-2 * (11 / 20)) * M 2
  have hbase_pos : 0 < base := mul_pos (Real.exp_pos _) hM2_pos
  have hrate_lt : Real.exp (-(21 / 20 : ℝ) ^ 2 / 2) < base := by
    have hexp_47 : Real.exp (4 / 7 : ℝ) < 9 / 5 := by
      apply lt_of_pow_lt_pow_left₀ 7 (by norm_num)
      rw [← Real.exp_nat_mul, show (7 : ℕ) * (4 / 7 : ℝ) = 4 by norm_num]
      have h4_hi := exp_two_bounds.2.2.2
      norm_num
      linarith
    have hexp_439 : Real.exp (439 / 800 : ℝ) < 9 / 5 :=
      (Real.exp_lt_exp.mpr (by norm_num : (439 / 800 : ℝ) < 4 / 7)).trans hexp_47
    have h4_lt : 4 * Real.exp (439 / 800 : ℝ) < Real.exp 2 - Real.exp (-2) := by
      linarith [exp_two_bounds.1, exp_two_bounds.2.1]
    have hmul : Real.exp (-(11 / 10 : ℝ)) * Real.exp (439 / 800 : ℝ) =
        Real.exp (-(21 / 20 : ℝ) ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    dsimp only [base]
    rw [hM2_eq, show (-2 : ℝ) * (11 / 20) = -(11 / 10 : ℝ) by norm_num, ← hmul]
    have hdiv : Real.exp (439 / 800 : ℝ) < (Real.exp 2 - Real.exp (-2)) / 4 := by linarith
    exact mul_lt_mul_of_pos_left hdiv (Real.exp_pos _)
  let q : ℝ := Real.exp (-(21 / 20 : ℝ) ^ 2 / 2) / base
  have hq_nn : 0 ≤ q := div_nonneg (Real.exp_pos _).le hbase_pos.le
  have hq_lt : q < 1 := (div_lt_one hbase_pos).mpr hrate_lt
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_nn hr₁_lt
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr₂_nn hr₂_lt
  have htq := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  have hev1 : ∀ᶠ m : ℕ in atTop, r₁ ^ m < 1 / 4 := ht1.eventually (Iio_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ m : ℕ in atTop, r₂ ^ m < 1 / 4 := ht2.eventually (Iio_mem_nhds (by norm_num))
  have hevq : ∀ᶠ m : ℕ in atTop, q ^ m < 1 / 2 := htq.eventually (Iio_mem_nhds (by norm_num))
  have hev_ge1 : ∀ᶠ m : ℕ in atTop, 1 ≤ m := Filter.eventually_ge_atTop 1
  obtain ⟨m, hm1, hmr1, hmr2, hmq⟩ := (hev_ge1.and (hev1.and (hev2.and hevq))).exists
  refine ⟨m, hm1, by norm_num, ?_⟩
  let I : Set (Fin m → ℝ) :=
    {x | (m : ℝ) * (21 / 40) ≤ ∑ i : Fin m, x i ∧ ∑ i : Fin m, x i ≤ (m : ℝ) * (11 / 20)}
  have hsum_meas : Measurable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hI_meas : MeasurableSet I :=
    (measurableSet_le measurable_const hsum_meas).inter
      (measurableSet_le hsum_meas measurable_const)
  have hI_sub : I ⊆ {x : Fin m → ℝ | (m : ℝ) * (21 / 20) / 2 ≤ |∑ i : Fin m, x i|} := by
    intro x hx
    simp only [mem_ofPred_eq]
    have hnn : 0 ≤ ∑ i : Fin m, x i := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hx.1]
    rw [abs_of_nonneg hnn]
    linarith [hx.1]
  have hint2 := integrable_exp_sum_rsspMeasure m 2
  have hsplit : (∫ x in I, Real.exp (2 * ∑ i : Fin m, x i) ∂(rsspMeasure m)) +
      (∫ x in Iᶜ, Real.exp (2 * ∑ i : Fin m, x i) ∂(rsspMeasure m)) = (M 2) ^ m := by
    rw [integral_add_compl hI_meas hint2, rsspMeasure_exp_sum_integral (by norm_num)]
  have hI_upper : ∫ x in I, Real.exp (2 * ∑ i : Fin m, x i) ∂(rsspMeasure m) ≤
      (rsspMeasure m).real I * Real.exp (2 * ((m : ℝ) * (11 / 20))) := by
    have hmono : ∫ x in I, Real.exp (2 * ∑ i : Fin m, x i) ∂(rsspMeasure m) ≤
        ∫ _x in I, Real.exp (2 * ((m : ℝ) * (11 / 20))) ∂(rsspMeasure m) :=
      setIntegral_mono_on hint2.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hI_meas fun x hx ↦ Real.exp_le_exp.mpr (by linarith [hx.2])
    simpa [setIntegral_const, smul_eq_mul] using hmono
  let c₁ : ℝ := Real.exp (u₁ * ((m : ℝ) * (21 / 40)))
  let c₂ : ℝ := Real.exp (-u₂ * ((m : ℝ) * (11 / 20)))
  let dom : (Fin m → ℝ) → ℝ := fun x ↦
    c₁ * Real.exp ((2 - u₁) * ∑ i : Fin m, x i) + c₂ * Real.exp ((2 + u₂) * ∑ i : Fin m, x i)
  have hdom_int : Integrable dom (rsspMeasure m) :=
    ((integrable_exp_sum_rsspMeasure m (2 - u₁)).const_mul c₁).add
      ((integrable_exp_sum_rsspMeasure m (2 + u₂)).const_mul c₂)
  have hdom_nn : ∀ x, 0 ≤ dom x := fun x ↦ by
    dsimp only [dom, c₁, c₂]; positivity
  have hcompl_upper : ∫ x in Iᶜ, Real.exp (2 * ∑ i : Fin m, x i) ∂(rsspMeasure m) ≤
      (M 2) ^ m * (r₁ ^ m + r₂ ^ m) := by
    have hpt : ∀ x ∈ Iᶜ, Real.exp (2 * ∑ i : Fin m, x i) ≤ dom x := fun x hx ↦ by
      simp only [I, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
      dsimp only [dom, c₁, c₂]
      rcases hx with hlt | hgt
      · have h1 : Real.exp (2 * ∑ i : Fin m, x i) ≤
            Real.exp (u₁ * ((m : ℝ) * (21 / 40))) * Real.exp ((2 - u₁) * ∑ i : Fin m, x i) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have h2 : 0 ≤ Real.exp (-u₂ * ((m : ℝ) * (11 / 20))) *
            Real.exp ((2 + u₂) * ∑ i : Fin m, x i) := by positivity
        linarith
      · have h1 : Real.exp (2 * ∑ i : Fin m, x i) ≤
            Real.exp (-u₂ * ((m : ℝ) * (11 / 20))) * Real.exp ((2 + u₂) * ∑ i : Fin m, x i) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have h2 : 0 ≤ Real.exp (u₁ * ((m : ℝ) * (21 / 40))) *
            Real.exp ((2 - u₁) * ∑ i : Fin m, x i) := by positivity
        linarith
    have hstep1 : ∫ x in Iᶜ, Real.exp (2 * ∑ i : Fin m, x i) ∂(rsspMeasure m) ≤
        ∫ x in Iᶜ, dom x ∂(rsspMeasure m) :=
      setIntegral_mono_on hint2.integrableOn hdom_int.integrableOn hI_meas.compl hpt
    have hstep2 : ∫ x in Iᶜ, dom x ∂(rsspMeasure m) ≤ ∫ x, dom x ∂(rsspMeasure m) :=
      setIntegral_le_integral hdom_int (Filter.Eventually.of_forall hdom_nn)
    have hdom_eval : ∫ x, dom x ∂(rsspMeasure m) = (M 2) ^ m * (r₁ ^ m + r₂ ^ m) := by
      dsimp only [dom]
      rw [integral_add ((integrable_exp_sum_rsspMeasure m (2 - u₁)).const_mul c₁)
          ((integrable_exp_sum_rsspMeasure m (2 + u₂)).const_mul c₂),
        integral_const_mul, integral_const_mul,
        rsspMeasure_exp_sum_integral (by linarith : 2 - u₁ ≠ 0),
        rsspMeasure_exp_sum_integral (by linarith : 2 + u₂ ≠ 0)]
      have hc1_eq : c₁ = (Real.exp (u₁ * (21 / 40))) ^ m := by
        dsimp only [c₁]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hc2_eq : c₂ = (Real.exp (-u₂ * (11 / 20))) ^ m := by
        dsimp only [c₂]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hc1_eq, hc2_eq, ← mul_pow, ← mul_pow]
      have hr1_eq : Real.exp (u₁ * (21 / 40)) * M (2 - u₁) = M 2 * r₁ := by
        dsimp only [r₁]; field_simp [hM2_pos.ne']
      have hr2_eq : Real.exp (-u₂ * (11 / 20)) * M (2 + u₂) = M 2 * r₂ := by
        dsimp only [r₂]; field_simp [hM2_pos.ne']
      change (Real.exp (u₁ * (21 / 40)) * M (2 - u₁)) ^ m +
        (Real.exp (-u₂ * (11 / 20)) * M (2 + u₂)) ^ m = _
      rw [hr1_eq, hr2_eq, mul_pow, mul_pow, ← mul_add]
    exact (hstep1.trans hstep2).trans_eq hdom_eval
  have hI_lower : base ^ m * (1 - r₁ ^ m - r₂ ^ m) ≤ (rsspMeasure m).real I := by
    have hge : (M 2) ^ m * (1 - r₁ ^ m - r₂ ^ m) ≤
        (rsspMeasure m).real I * Real.exp (2 * ((m : ℝ) * (11 / 20))) := by
      linarith
    have hexp_inv : Real.exp (-(2 * ((m : ℝ) * (11 / 20)))) *
        ((M 2) ^ m * (1 - r₁ ^ m - r₂ ^ m)) ≤ (rsspMeasure m).real I := by
      have hmul := mul_le_mul_of_nonneg_left hge (Real.exp_pos (-(2 * ((m : ℝ) * (11 / 20))))).le
      have hcancel : Real.exp (-(2 * ((m : ℝ) * (11 / 20)))) *
          ((rsspMeasure m).real I * Real.exp (2 * ((m : ℝ) * (11 / 20)))) =
          (rsspMeasure m).real I := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hbase_pow : base ^ m = Real.exp (-(2 * ((m : ℝ) * (11 / 20)))) * (M 2) ^ m := by
      dsimp only [base]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hbase_pow, mul_assoc]
    exact hexp_inv
  have hfinal : Real.exp (-(m : ℝ) * (21 / 20 : ℝ) ^ 2 / 2) < base ^ m * (1 - r₁ ^ m - r₂ ^ m) := by
    have hlhs_eq : Real.exp (-(m : ℝ) * (21 / 20 : ℝ) ^ 2 / 2) = base ^ m * q ^ m := by
      dsimp only [q]
      rw [div_pow (Real.exp (-(21 / 20 : ℝ) ^ 2 / 2)) base m,
        mul_div_cancel₀ _ (pow_pos hbase_pos m).ne', ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hlhs_eq]
    exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hbase_pos m)
  exact hfinal.trans_le (hI_lower.trans (measureReal_mono hI_sub))

/-- Counterexample showing that for $m = 1$, $\varepsilon = 6/5 > 1$, and $s = \exp(-36/25)$,
both $m = \varepsilon^{-2} \log(s^{-1})$ and $m \varepsilon \ge 1$ hold, yet the exact-approximation
event $\{\forall z \in [-1/2, 1/2],\, \text{HasPerturbedSubsetApprox } x\, \varepsilon\, 0\, z\}$
has `rsspMeasure 1` probability at most $7/10 < 1 - s$ (`sample_paper.tex`, line 604). -/
theorem erratum_eps_gt_one_hoeffding_claim :
    let ε : ℝ := 6 / 5
    let s : ℝ := Real.exp (-36 / 25)
    1 < ε ∧ 0 < s ∧ s < 1 ∧
      (1 : ℝ) = (1 / ε ^ 2) * Real.log (1 / s) ∧
      1 ≤ (1 : ℕ) * ε ∧
      (rsspMeasure 1).real
          {x : Fin 1 → ℝ | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            HasPerturbedSubsetApprox x ε 0 z} ≤ 7 / 10 ∧
      (7 / 10 : ℝ) < 1 - s := by
  dsimp only
  have hlog : Real.log (1 / Real.exp (-36 / 25 : ℝ)) = 36 / 25 := by
    rw [one_div, ← Real.exp_neg, Real.log_exp]; norm_num
  have h36 : (10 / 3 : ℝ) < Real.exp (36 / 25 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 25) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
    norm_num at ht
    linarith
  have hexp_36 : Real.exp (-36 / 25 : ℝ) < 3 / 10 := by
    rw [show (-36 / 25 : ℝ) = -(36 / 25 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_strictAnti₀ (by norm_num) h36).trans_eq (by norm_num)
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ)
      (rsspMeasure 1) (TauCeti.Probability.uniformMeasure (-1) 1) := by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    rw [rsspMeasure_def]
    exact MeasureTheory.measurePreserving_eval _ 0
  have happrox_sub :
      {x : Fin 1 → ℝ | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasPerturbedSubsetApprox x (6 / 5) 0 z} ⊆
      Function.eval (0 : Fin 1) ⁻¹' Set.Icc (-7 / 10 : ℝ) (7 / 10) := by
    intro x hx
    simp only [mem_preimage, mem_Icc]
    have hneg := hx (-1 / 2) ⟨by norm_num, by norm_num⟩
    have hpos := hx (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hasPerturbedSubsetApprox_iff] at hneg hpos
    obtain ⟨s₁, y₁, hy₁, he₁⟩ := hneg
    obtain ⟨s₂, y₂, hy₂, he₂⟩ := hpos
    have hy₁0 := hy₁ 0
    have hy₂0 := hy₂ 0
    simp only [mem_Icc] at hy₁0 hy₂0
    rw [perturbedSubsetSum_def, Fin.sum_univ_one] at he₁ he₂
    have he₁' : (if s₁ 0 = true then x 0 + y₁ 0 else 0) = -1 / 2 := by
      have h0 : |(if s₁ 0 = true then x 0 + y₁ 0 else 0) - (-1 / 2)| = 0 :=
        le_antisymm he₁ (abs_nonneg _)
      linarith [abs_eq_zero.mp h0]
    have he₂' : (if s₂ 0 = true then x 0 + y₂ 0 else 0) = 1 / 2 := by
      have h0 : |(if s₂ 0 = true then x 0 + y₂ 0 else 0) - 1 / 2| = 0 :=
        le_antisymm he₂ (abs_nonneg _)
      linarith [abs_eq_zero.mp h0]
    have hs₁ : s₁ 0 = true := by
      cases h : s₁ 0
      · simp [h] at he₁'; norm_num at he₁'
      · rfl
    have hs₂ : s₂ 0 = true := by
      cases h : s₂ 0
      · simp [h] at he₂'
      · rfl
    simp only [hs₁, ↓reduceIte] at he₁'
    simp only [hs₂, ↓reduceIte] at he₂'
    exact ⟨by linarith, by linarith⟩
  have happrox_le : (rsspMeasure 1).real
      {x : Fin 1 → ℝ | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasPerturbedSubsetApprox x (6 / 5) 0 z} ≤ 7 / 10 := by
    calc (rsspMeasure 1).real
          {x : Fin 1 → ℝ | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            HasPerturbedSubsetApprox x (6 / 5) 0 z}
        ≤ (rsspMeasure 1).real (Function.eval (0 : Fin 1) ⁻¹' Set.Icc (-7 / 10 : ℝ) (7 / 10)) :=
          measureReal_mono happrox_sub
      _ = (TauCeti.Probability.uniformMeasure (-1) 1).real (Set.Icc (-7 / 10 : ℝ) (7 / 10)) :=
          hmp.measureReal_preimage measurableSet_Icc.nullMeasurableSet
      _ = 7 / 10 := by
          rw [uniformMeasure_Icc_real (by norm_num) (by norm_num) (by norm_num)]; norm_num
  refine ⟨by norm_num, Real.exp_pos _, by linarith, ?_, by norm_num, happrox_le, by linarith⟩
  rw [hlog]; norm_num

end EpsGtOneCounterexample

/-! ### Erratum 2: Unperturbed-extension recurrence counterexample -/

section UnperturbedExtensionCounterexample

/-- Lower-bound indicator recurrence $\hat{f}_k(z)$ defined from a sequence of candidate values
`x` and $\varepsilon$-extension sets `S`. -/
def paperHatF (x : ℕ → ℝ) (S : ℕ → Set ℝ) (η : ℝ) : ℕ → ℝ → ℝ
  | 0, z => by classical exact if |z| ≤ η then 1 else 0
  | k + 1, z =>
      paperHatF x S η k z +
        (1 - paperHatF x S η k z) *
          (paperHatF x S η k (z - x k) + (S k).indicator (fun _ => (1 : ℝ)) (z - x k))

@[simp]
theorem paperHatF_zero (x : ℕ → ℝ) (S : ℕ → Set ℝ) (η z : ℝ) :
    paperHatF x S η 0 z = by classical exact if |z| ≤ η then 1 else 0 := by
  rfl

@[simp]
theorem paperHatF_succ (x : ℕ → ℝ) (S : ℕ → Set ℝ) (η : ℝ) (k : ℕ) (z : ℝ) :
    paperHatF x S η (k + 1) z =
      paperHatF x S η k z +
        (1 - paperHatF x S η k z) *
          (paperHatF x S η k (z - x k) + (S k).indicator (fun _ => (1 : ℝ)) (z - x k)) := by
  rfl

/-- Candidate sequence $x_1 = 1/5$, $x_2 = -3/4$, $x_3 = 1/5$ (0-indexed). -/
def counterexampleCandSeq : ℕ → ℝ
  | 0 => 1 / 5
  | 1 => -3 / 4
  | 2 => 1 / 5
  | _ => 0

/-- First two candidates $x = (1/5, -3/4)$. -/
def counterexampleX : Fin 2 → ℝ := ![1 / 5, -3 / 4]

/-- Third candidate $x_3 = 1/5$. -/
def counterexampleX₃ : ℝ := 1 / 5

/-- Left $\varepsilon$-extension $S_0 = [-1/5, -1/10)$ of
$\mathcal{F}_{0, 1/10} = [-1/10, 1/10]$. -/
def counterexampleS₀ : Set ℝ := Set.Ico (-1 / 5 : ℝ) (-1 / 10)

/-- Right $\varepsilon$-extension $S_1 = (3/10, 4/10]$ of
$\mathcal{F}_{1, 1/10} = [-1/10, 3/10]$. -/
def counterexampleS₁ : Set ℝ := Set.Ioc (3 / 10 : ℝ) (4 / 10)

/-- Right $\varepsilon$-extension $S_2 = (-9/20, -7/20]$ of the left component $[-1/2, -9/20]$
of $\mathcal{F}_{2, 1/10} = [-1/2, -9/20] \cup [-1/10, 3/10]$. -/
def counterexampleS₂ : Set ℝ := Set.Ioc (-9 / 20 : ℝ) (-7 / 20)

/-- Sequence of $\varepsilon$-extensions $S_0, S_1, S_2$. -/
def counterexampleS : ℕ → Set ℝ
  | 0 => counterexampleS₀
  | 1 => counterexampleS₁
  | 2 => counterexampleS₂
  | _ => ∅

private theorem feasibleSet_zero_eq :
    feasibleSet (Fin.init (Fin.init counterexampleX)) (1 / 10) =
      Set.Icc (-1 / 10 : ℝ) (1 / 10) := by
  rw [feasibleSet_eq_iUnion]
  ext z
  simp only [mem_iUnion, mem_inter_iff, mem_Icc, subsetSum_zero]
  constructor
  · rintro ⟨_, _, h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro hz
    exact ⟨fun _ => false, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

private theorem feasibleSet_one_eq :
    feasibleSet (Fin.init counterexampleX) (1 / 10) = Set.Icc (-1 / 10 : ℝ) (3 / 10) := by
  rw [feasibleSet_eq_iUnion]
  ext z
  simp only [mem_iUnion, mem_inter_iff, mem_Icc]
  have hinit0 : Fin.init counterexampleX 0 = 1 / 5 := rfl
  constructor
  · rintro ⟨s, _, h1, h2⟩
    rw [subsetSum_snoc, subsetSum_zero, zero_add, Fin.last_zero, hinit0] at h1 h2
    cases hs : s 0 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hzIcc : -1 / 2 ≤ z ∧ z ≤ 1 / 2 := ⟨by linarith, by linarith⟩
    rcases le_total z (1 / 10) with hz_le | hz_ge
    · refine ⟨fun _ => false, hzIcc, ?_⟩
      rw [subsetSum_snoc, subsetSum_zero, zero_add]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨fun _ => true, hzIcc, ?_⟩
      rw [subsetSum_snoc, subsetSum_zero, zero_add, Fin.last_zero, hinit0]
      simp only [↓reduceIte]
      exact ⟨by linarith, by linarith⟩

private theorem feasibleSet_two_eq :
    feasibleSet counterexampleX (1 / 10) =
      Set.Icc (-1 / 2 : ℝ) (-9 / 20) ∪ Set.Icc (-1 / 10 : ℝ) (3 / 10) := by
  rw [feasibleSet_eq_iUnion]
  ext z
  simp only [mem_iUnion, mem_inter_iff, mem_union, mem_Icc]
  have hsum : ∀ s : Fin 2 → Bool,
      subsetSum counterexampleX s =
        (if s 0 then (1 / 5 : ℝ) else 0) + (if s 1 then (-3 / 4 : ℝ) else 0) := by
    intro s
    rw [subsetSum_snoc, subsetSum_snoc, subsetSum_zero, zero_add]
    rfl
  constructor
  · rintro ⟨s, hzIcc, h1, h2⟩
    rw [hsum s] at h1 h2
    cases hs0 : s 0 <;> cases hs1 : s 1 <;>
      simp only [hs0, hs1, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exfalso; linarith [hzIcc.1]
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨hzIcc.1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨![true, true], ⟨h1, by linarith⟩, ?_⟩
      rw [hsum]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · have hzIcc : -1 / 2 ≤ z ∧ z ≤ 1 / 2 := ⟨by linarith, by linarith⟩
      rcases le_total z (1 / 10) with hz_le | hz_ge
      · refine ⟨![false, false], hzIcc, ?_⟩
        rw [hsum]
        norm_num
        exact ⟨by linarith, by linarith⟩
      · refine ⟨![true, false], hzIcc, ?_⟩
        rw [hsum]
        norm_num
        exact ⟨by linarith, by linarith⟩

/-- $S_0 = [-1/5, -1/10)$ is an $\varepsilon$-extension of $\mathcal{F}_{0, 1/10}$ for
$\varepsilon = 1/10$. -/
theorem counterexampleS₀_isEpsExtension :
    IsEpsExtension (1 / 10)
      (feasibleSet (Fin.init (Fin.init counterexampleX)) (1 / 10)) counterexampleS₀ := by
  rw [feasibleSet_zero_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [counterexampleS₀, mem_Ico] at hz
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [mem_Icc, not_and_or, not_le]
    exact Or.inl hz.2
  · intro s hs
    simp only [counterexampleS₀, mem_Ico] at hs
    refine ⟨-1 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hvolF : (volume (Set.Icc (-1 / 10 : ℝ) (1 / 10))).toReal = 1 / 5 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hvolF]
    have hmin : min (1 / 10 : ℝ) (1 - 1 / 5) = 1 / 10 := min_eq_left (by norm_num)
    rw [hmin, counterexampleS₀, Real.volume_Ico]
    norm_num

/-- $S_1 = (3/10, 4/10]$ is an $\varepsilon$-extension of $\mathcal{F}_{1, 1/10}$ for
$\varepsilon = 1/10$. -/
theorem counterexampleS₁_isEpsExtension :
    IsEpsExtension (1 / 10)
      (feasibleSet (Fin.init counterexampleX) (1 / 10)) counterexampleS₁ := by
  rw [feasibleSet_one_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [counterexampleS₁, mem_Ioc] at hz
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [mem_Icc, not_and_or, not_le]
    exact Or.inr hz.1
  · intro s hs
    simp only [counterexampleS₁, mem_Ioc] at hs
    refine ⟨3 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hvolF : (volume (Set.Icc (-1 / 10 : ℝ) (3 / 10))).toReal = 2 / 5 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hvolF]
    have hmin : min (1 / 10 : ℝ) (1 - 2 / 5) = 1 / 10 := min_eq_left (by norm_num)
    rw [hmin, counterexampleS₁, Real.volume_Ioc]
    norm_num

/-- $S_2 = (-9/20, -7/20]$ is an $\varepsilon$-extension of $\mathcal{F}_{2, 1/10}$ for
$\varepsilon = 1/10$. -/
theorem counterexampleS₂_isEpsExtension :
    IsEpsExtension (1 / 10)
      (feasibleSet counterexampleX (1 / 10)) counterexampleS₂ := by
  rw [feasibleSet_two_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [counterexampleS₂, mem_Ioc] at hz
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [mem_union, mem_Icc, not_or, not_and_or, not_le]
    exact ⟨Or.inr hz.1, Or.inl (by linarith)⟩
  · intro s hs
    simp only [counterexampleS₂, mem_Ioc] at hs
    refine ⟨-9 / 20, Or.inl ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hdisj : Disjoint (Set.Icc (-1 / 2 : ℝ) (-9 / 20)) (Set.Icc (-1 / 10 : ℝ) (3 / 10)) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      linarith [hz1.2, hz2.1]
    have hvolF :
        (volume (Set.Icc (-1 / 2 : ℝ) (-9 / 20) ∪ Set.Icc (-1 / 10 : ℝ) (3 / 10))).toReal =
          9 / 20 := by
      rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hvolF]
    have hmin : min (1 / 10 : ℝ) (1 - 9 / 20) = 1 / 10 := min_eq_left (by norm_num)
    rw [hmin, counterexampleS₂, Real.volume_Ioc]
    norm_num

/-- $S_2 = (-9/20, -7/20]$ is also an $\varepsilon$-extension of the left closed interval
component $I_1 = [-1/2, -9/20]$ of $\mathcal{F}_{2, 1/10}$. -/
theorem counterexampleS₂_isEpsExtensionOnIcc :
    IsEpsExtensionOnIcc (1 / 10) (Set.Icc (-1 / 2 : ℝ) (-9 / 20)) counterexampleS₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [counterexampleS₂, mem_Ioc] at hz
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [mem_Icc, not_and_or, not_le]
    exact Or.inr hz.1
  · intro s hs
    simp only [counterexampleS₂, mem_Ioc] at hs
    refine ⟨-9 / 20, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hvolI : (volume (Set.Icc (-1 / 2 : ℝ) (-9 / 20))).toReal = 1 / 20 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hvolI]
    have hmin : min (1 / 10 : ℝ) (1 - 1 / 20) = 1 / 10 := min_eq_left (by norm_num)
    rw [hmin, counterexampleS₂, Real.volume_Ioc]
    norm_num

private theorem paperHatF_ex_one (z : ℝ) :
    paperHatF counterexampleCandSeq counterexampleS (1 / 10) 1 z =
      by classical exact if z ∈ Set.Icc (-1 / 10 : ℝ) (3 / 10) then 1 else 0 := by
  classical
  rw [paperHatF_succ, paperHatF_zero, paperHatF_zero]
  have hx0 : counterexampleCandSeq 0 = 1 / 5 := rfl
  have hs0 : counterexampleS 0 = Set.Ico (-1 / 5 : ℝ) (-1 / 10) := rfl
  rw [hx0, hs0]
  by_cases hz : z ∈ Set.Icc (-1 / 10 : ℝ) (3 / 10)
  · simp only [hz, ↓reduceIte]
    rcases le_total z (1 / 10) with hle | hge
    · have h0 : |z| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hz.1], hle⟩
      simp only [h0, ↓reduceIte, sub_self, zero_mul, add_zero]
    · have h1 : |z - 1 / 5| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith [hz.2]⟩
      have hnotS : z - 1 / 5 ∉ Set.Ico (-1 / 5 : ℝ) (-1 / 10) := by
        simp only [mem_Ico, not_and, not_lt]
        intro _; linarith
      simp only [h1, ↓reduceIte, hnotS, not_false_eq_true, indicator_of_notMem, add_zero, mul_one]
      ring
  · have hnotMem : z ∉ Set.Icc (-1 / 10 : ℝ) (3 / 10) := hz
    simp only [mem_Icc, not_and_or, not_le] at hz
    have h0 : ¬(|z| ≤ 1 / 10) := by
      rw [abs_le]; push Not
      rcases hz with hlt | hgt
      · exact fun _ ↦ by linarith
      · intro _; linarith
    have h1 : ¬(|z - 1 / 5| ≤ 1 / 10) := by
      rw [abs_le]; push Not
      rcases hz with hlt | hgt
      · exact fun _ ↦ by linarith
      · intro _; linarith
    have hnotS : z - 1 / 5 ∉ Set.Ico (-1 / 5 : ℝ) (-1 / 10) := by
      simp only [mem_Ico, not_and, not_lt]
      rcases hz with hlt | hgt
      · intro hge; exfalso; linarith
      · intro _; linarith
    simp only [hnotMem, h0, h1, hnotS, ↓reduceIte, not_false_eq_true, indicator_of_notMem,
      add_zero, mul_zero]

private theorem paperHatF_ex_two_neg_two_fifths :
    paperHatF counterexampleCandSeq counterexampleS (1 / 10) 2 (-2 / 5) = 1 := by
  classical
  rw [paperHatF_succ, paperHatF_ex_one, paperHatF_ex_one]
  have hx1 : counterexampleCandSeq 1 = -3 / 4 := rfl
  have hs1 : counterexampleS 1 = Set.Ioc (3 / 10 : ℝ) (4 / 10) := rfl
  rw [hx1, hs1]
  have h1 : (-2 / 5 : ℝ) ∉ Set.Icc (-1 / 10 : ℝ) (3 / 10) := by
    simp only [mem_Icc, not_and_or, not_le]; exact Or.inl (by norm_num)
  have h2 : (-2 / 5 : ℝ) - (-3 / 4) ∉ Set.Icc (-1 / 10 : ℝ) (3 / 10) := by
    simp only [mem_Icc, not_and_or, not_le]; exact Or.inr (by norm_num)
  have h3 : (-2 / 5 : ℝ) - (-3 / 4) ∈ Set.Ioc (3 / 10 : ℝ) (4 / 10) := by
    simp only [mem_Ioc]; norm_num
  simp [h1, h2, h3]

private theorem paperHatF_ex_two_neg_one_fifth :
    paperHatF counterexampleCandSeq counterexampleS (1 / 10) 2 (-1 / 5) = 0 := by
  classical
  rw [paperHatF_succ, paperHatF_ex_one, paperHatF_ex_one]
  have hx1 : counterexampleCandSeq 1 = -3 / 4 := rfl
  have hs1 : counterexampleS 1 = Set.Ioc (3 / 10 : ℝ) (4 / 10) := rfl
  rw [hx1, hs1]
  have h1 : (-1 / 5 : ℝ) ∉ Set.Icc (-1 / 10 : ℝ) (3 / 10) := by
    simp only [mem_Icc, not_and_or, not_le]; exact Or.inl (by norm_num)
  have h2 : (-1 / 5 : ℝ) - (-3 / 4) ∉ Set.Icc (-1 / 10 : ℝ) (3 / 10) := by
    simp only [mem_Icc, not_and_or, not_le]; exact Or.inr (by norm_num)
  have h3 : (-1 / 5 : ℝ) - (-3 / 4) ∉ Set.Ioc (3 / 10 : ℝ) (4 / 10) := by
    simp only [mem_Ioc, not_and, not_le]; intro _; norm_num
  simp [h1, h2, h3]

/-- Counterexample showing that choosing $S_k \in \Xi_\varepsilon(\mathcal{F}_{k,\eta})$ from
the unperturbed feasible sets allows $S_2$ to overlap $\{\hat{f}_2 = 1\}$ at $z = -2/5$, yielding
$\hat{f}_2(-2/5) + g_2(-2/5) = 2 > 1$. -/
theorem erratum_unperturbed_extension_overlap :
    (-2 / 5 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      IsEpsExtension (1 / 10)
        (feasibleSet (Fin.init (Fin.init counterexampleX)) (1 / 10)) counterexampleS₀ ∧
      IsEpsExtension (1 / 10)
        (feasibleSet (Fin.init counterexampleX) (1 / 10)) counterexampleS₁ ∧
      IsEpsExtension (1 / 10)
        (feasibleSet counterexampleX (1 / 10)) counterexampleS₂ ∧
      (-2 / 5 : ℝ) ∈ counterexampleS₂ ∧
      paperHatF counterexampleCandSeq counterexampleS (1 / 10) 2 (-2 / 5) = 1 ∧
      1 < paperHatF counterexampleCandSeq counterexampleS (1 / 10) 2 (-2 / 5) +
        counterexampleS₂.indicator (fun _ => (1 : ℝ)) (-2 / 5) := by
  have hzIcc : (-2 / 5 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hzS2 : (-2 / 5 : ℝ) ∈ counterexampleS₂ := by
    simp only [counterexampleS₂, mem_Ioc]; norm_num
  refine ⟨hzIcc, counterexampleS₀_isEpsExtension, counterexampleS₁_isEpsExtension,
    counterexampleS₂_isEpsExtension, hzS2, paperHatF_ex_two_neg_two_fifths, ?_⟩
  rw [paperHatF_ex_two_neg_two_fifths, Set.indicator_of_mem hzS2]
  norm_num

/-- Counterexample showing that the unperturbed-extension recurrence violates
$\hat{f}_k(z) \le f_{k,\eta}(z)$: at $k = 3$ and $z = -1/5$ with $x_3 = 1/5$,
$\hat{f}_3(-1/5) = 2 > 1 \ge f_{3,\eta}(-1/5)$. -/
theorem erratum_unperturbed_extension_gt_one :
    (-1 / 5 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      IsEpsExtension (1 / 10)
        (feasibleSet (Fin.init (Fin.init counterexampleX)) (1 / 10)) counterexampleS₀ ∧
      IsEpsExtension (1 / 10)
        (feasibleSet (Fin.init counterexampleX) (1 / 10)) counterexampleS₁ ∧
      IsEpsExtension (1 / 10)
        (feasibleSet counterexampleX (1 / 10)) counterexampleS₂ ∧
      paperHatF counterexampleCandSeq counterexampleS (1 / 10) 3 (-1 / 5) = 2 ∧
      approxInd (Fin.snoc counterexampleX (1 / 5)) (1 / 10) (1 / 10) (-1 / 5) ≤ 1 ∧
      approxInd (Fin.snoc counterexampleX (1 / 5)) (1 / 10) (1 / 10) (-1 / 5) <
        paperHatF counterexampleCandSeq counterexampleS (1 / 10) 3 (-1 / 5) := by
  have hzIcc : (-1 / 5 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hhat3 : paperHatF counterexampleCandSeq counterexampleS (1 / 10) 3 (-1 / 5) = 2 := by
    rw [paperHatF_succ, paperHatF_ex_two_neg_one_fifth]
    have hx2 : counterexampleCandSeq 2 = 1 / 5 := rfl
    have hs2 : counterexampleS 2 = counterexampleS₂ := rfl
    have hsub : (-1 / 5 : ℝ) - 1 / 5 = -2 / 5 := by norm_num
    have hzS2 : (-2 / 5 : ℝ) ∈ counterexampleS₂ := by
      simp only [counterexampleS₂, mem_Ioc]; norm_num
    rw [hx2, hs2, hsub, paperHatF_ex_two_neg_two_fifths, Set.indicator_of_mem hzS2]
    norm_num
  have hind : approxInd (Fin.snoc counterexampleX (1 / 5)) (1 / 10) (1 / 10) (-1 / 5) ≤ 1 :=
    approxInd_le_one _ _ _ _
  refine ⟨hzIcc, counterexampleS₀_isEpsExtension, counterexampleS₁_isEpsExtension,
    counterexampleS₂_isEpsExtension, hhat3, hind, ?_⟩
  linarith

end UnperturbedExtensionCounterexample

end

end Papers.arxiv_2210_16589

end
