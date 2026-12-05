module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.ConvexTransform
public import Papers.arxiv_2209_11139.InflectionCriteria
public import Papers.arxiv_2209_11139.LevyChiSquared

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Non-Vacuity Verification and Regularity / Domain Errata Counterexamples

Verifies joint non-vacuity of Theorem 2.17 (`isTrulyPositivelySkewed_of_two_inflectionPoints`) on
`levyMeasure 0 1` and formalizes counterexamples to the compiled source discrepancies in
`arXiv:2209.11139v1` (`SkewnessJournalARXIV.tex` lines 282–284, 417–421, 522–526, 608–610,
905):

* `levyMeasure_zero_one_satisfies_two_inflection_criteria`: Theorem 2.17 on `levyMeasure 0 1`.
* `pareto_domain_ne_exp_domain`, `expExp_counterexample_uX`: Erratum 1 (`u(X)`, Theorem 2.16).
* `invSqrtPDF`, `invSqrtMeasure`, `invSqrtMeasure_three_halves_counterexample`: Erratum 3 proof
  failure (`nup C1`, line 526).
* `endpointLogPDF`, `endpointLogMeasure`, `pMeanDomain_endpointLogMeasure`,
  `endpointLogMeasure_pMeanBalance_lipschitz`, `tendsto_pMeanBalance_endpointLogMeasure_div`,
  `tendsto_pMean_endpointLogMeasure_slope`,
  `not_differentiableWithinAt_pMean_endpointLogMeasure_two`,
  `not_contDiffOn_pMean_endpointLogMeasure`: Erratum 3 boundary failure at $p = 2$ (lines 282–284).
* `levyProof_LHS_eq`, `levyProof_paper_quadratic_pos`: Erratum 4 (`Levy TPS`, lines 608–610).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2209_11139

/-! ### 1. Joint non-vacuity of Theorem 2.17 on Lévy(0, 1) -/

private lemma levyPDFReal_zero_one_eq_exp {x : ℝ} (hx : 0 < x) :
    levyPDFReal 0 1 x =
      Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(3 / 2 : ℝ) * Real.log x - (2 * x)⁻¹) := by
  rw [levyPDFReal_of_lt (m := 0) (c := 1) hx, sub_zero, sub_eq_add_neg, Real.exp_add,
    mul_comm (-(3 / 2 : ℝ)) (Real.log x), ← Real.rpow_def_of_pos hx, mul_assoc]
  congr 3; field_simp [hx.ne']

private lemma continuous_levyPDFReal_zero_one : Continuous (levyPDFReal 0 1) := by
  have h_pos : ContinuousOn (levyPDFReal 0 1) (Ioi 0) := by
    refine ContinuousOn.congr ?_ fun x hx ↦ levyPDFReal_zero_one_eq_exp (mem_Ioi.mp hx)
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (Real.continuousOn_log.mono fun _ hx ↦
        (mem_Ioi.mp hx).ne')).sub ((continuousOn_const.mul continuousOn_id).inv₀
        fun _ hx ↦ mul_ne_zero two_ne_zero (mem_Ioi.mp hx).ne')))
  have htend : Tendsto (levyPDFReal 0 1) (𝓝[>] 0) (𝓝 0) := by
    have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (1 / 2) (by norm_num)
    have hcomp : Tendsto (fun x : ℝ ↦
        Real.sqrt (1 / (2 * Real.pi)) * ((x⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2) * x⁻¹)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (hpow.comp tendsto_inv_nhdsGT_zero).const_mul (Real.sqrt (1 / (2 * Real.pi)))
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [levyPDFReal_of_lt hx, sub_zero, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      show -(1 / 2 : ℝ) * x⁻¹ = -1 / (2 * x) by ring, mul_assoc]
  have h_Iic : ContinuousOn (levyPDFReal 0 1) (Iic 0) :=
    continuousOn_const.congr fun x hx ↦ levyPDFReal_of_le hx 1
  have h_Ici : ContinuousOn (levyPDFReal 0 1) (Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
    · rw [← Set.insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt,
        levyPDFReal_of_le le_rfl 1]
      exact htend
    · exact (h_pos.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt
  simpa only [Iic_union_Ici, continuousOn_univ] using h_Iic.union_of_isClosed h_Ici
    isClosed_Iic isClosed_Ici

private lemma contDiffOn_levyPDFReal_zero_one : ContDiffOn ℝ 2 (levyPDFReal 0 1) (Ioi 0) := by
  refine ContDiffOn.congr ?_ fun x hx ↦ levyPDFReal_zero_one_eq_exp (mem_Ioi.mp hx)
  refine contDiffOn_const.mul (ContDiffOn.exp
    ((contDiffOn_const.mul (Real.contDiffOn_log.mono fun _ hx ↦
      (mem_Ioi.mp hx).ne')).sub ((contDiffOn_const.mul contDiffOn_id).inv
      fun _ hx ↦ mul_ne_zero two_ne_zero (mem_Ioi.mp hx).ne')))

private lemma hasDerivAt_levyPDFReal_zero_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (levyPDFReal 0 1) (levyPDFReal 0 1 x * ((1 - 3 * x) / (2 * x ^ 2))) x := by
  have hev : levyPDFReal 0 1 =ᶠ[𝓝 x] fun t : ℝ ↦
      Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(3 / 2 : ℝ) * Real.log t - (2 * t)⁻¹) :=
    Eventually.mono (Ioi_mem_nhds hx) fun _ ht ↦ levyPDFReal_zero_one_eq_exp ht
  have hd_arg : HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * Real.log t - (2 * t)⁻¹)
      ((1 - 3 * x) / (2 * x ^ 2)) x := by
    refine (((Real.hasDerivAt_log hx.ne').const_mul (-(3 / 2 : ℝ))).fun_sub
      (((hasDerivAt_id x).const_mul 2).inv (mul_ne_zero two_ne_zero hx.ne'))).congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hx.ne']; ring
  refine ((hd_arg.exp.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [levyPDFReal_zero_one_eq_exp hx]; ring

private lemma deriv2_levyPDFReal_zero_one {x : ℝ} (hx : 0 < x) :
    deriv (deriv (levyPDFReal 0 1)) x =
      levyPDFReal 0 1 x * ((15 * x ^ 2 - 10 * x + 1) / (4 * x ^ 4)) := by
  have hev : deriv (levyPDFReal 0 1) =ᶠ[𝓝 x]
      fun t : ℝ ↦ levyPDFReal 0 1 t * ((1 - 3 * t) / (2 * t ^ 2)) :=
    Eventually.mono (Ioi_mem_nhds hx) fun _ ht ↦ (hasDerivAt_levyPDFReal_zero_one ht).deriv
  have hd_rat : HasDerivAt (fun t : ℝ ↦ (1 - 3 * t) / (2 * t ^ 2))
      ((3 * x - 2) / (2 * x ^ 3)) x := by
    have hnum := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 3)
    have hden := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
    refine (hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx.ne'))).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, mul_one]; field_simp [hx.ne']; ring
  refine (((hasDerivAt_levyPDFReal_zero_one hx).mul hd_rat).congr_of_eventuallyEq
    hev).congr_deriv ?_ |>.deriv
  field_simp [hx.ne']; ring

/-- Joint non-vacuity verification for the two-inflection-point skewness criterion
(`isTrulyPositivelySkewed_of_two_inflectionPoints`) on `levyMeasure 0 1` with mode $\nu_0 = 1/3$
and exact positive inflection points $\theta_{1,2} = (5 \pm \sqrt{10})/15$. -/
theorem levyMeasure_zero_one_satisfies_two_inflection_criteria :
    let μ := TauCeti.Probability.levyMeasure 0 1
    let f := TauCeti.Probability.levyPDFReal 0 1
    let ν₀ : ℝ := 1 / 3
    let θ₁ : ℝ := (5 - Real.sqrt 10) / 15
    let θ₂ : ℝ := (5 + Real.sqrt 10) / 15
    (μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      Continuous f ∧ (∀ x ≤ 0, f x = 0) ∧ (∀ x > 0, 0 < f x) ∧
      ContDiffOn ℝ 2 f (Ioi 0) ∧ (MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) ∧
      (0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂) ∧ HasExactInflectionPoints f {θ₁, θ₂} ∧
      (interior (pMeanDomain μ)).Nonempty ∧
      (∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x) ∧
      (∀ x > θ₂, -1 / ν₀ < deriv f x / f x) ∧
      (ν₀ + θ₂) / 2 < pMean μ 1 ∧
      IsTrulyPositivelySkewed μ ν₀ := by
  intro μ f ν₀ θ₁ θ₂
  have h_prob : IsProbabilityMeasure μ := isProbabilityMeasure_levyMeasure zero_lt_one 0
  have hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    rw [show μ = levyMeasure 0 1 from rfl, levyMeasure_eq_withDensity,
      funext (levyPDF_eq_ofReal 0 1)]
  have hfc : Continuous f := continuous_levyPDFReal_zero_one
  have ho : ∀ x ≤ 0, f x = 0 := fun x hx ↦ levyPDFReal_of_le hx 1
  have hp : ∀ x > 0, 0 < f x := fun x hx ↦ by
    dsimp [f]; rw [levyPDFReal_zero_one_eq_exp hx]; positivity
  have hc2 : ContDiffOn ℝ 2 f (Ioi 0) := contDiffOn_levyPDFReal_zero_one
  have huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀) := by
    refine ⟨monotoneOn_of_deriv_nonneg (convex_Ioc 0 ν₀) hfc.continuousOn
      (fun x hx ↦ (hasDerivAt_levyPDFReal_zero_one (by
        rw [interior_Ioc, mem_Ioo] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_),
      antitoneOn_of_deriv_nonpos (convex_Ici ν₀) hfc.continuousOn (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)⟩
    · rw [interior_Ioc, mem_Ioo] at hx; rw [(hasDerivAt_levyPDFReal_zero_one hx.1).deriv]
      exact mul_nonneg (hp x hx.1).le
        (div_nonneg (by dsimp [ν₀] at hx; linarith [hx.2]) (by positivity))
    · rw [interior_Ici, mem_Ioi] at hx
      exact (hasDerivAt_levyPDFReal_zero_one (by dsimp [ν₀] at hx; linarith))
        |>.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at hx
      have hx0 : 0 < x := by dsimp [ν₀] at hx; linarith
      rw [(hasDerivAt_levyPDFReal_zero_one hx0).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hp x hx0).le
        (div_nonpos_of_nonpos_of_nonneg (by dsimp [ν₀] at hx; linarith) (by positivity))
  have hs_gt3 : 3 < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_lt4 : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂ := by
    dsimp [ν₀, θ₁, θ₂]; exact ⟨by linarith, by linarith, by linarith⟩
  have hpoly_fac : ∀ x : ℝ, 15 * x ^ 2 - 10 * x + 1 = 15 * (x - θ₁) * (x - θ₂) := fun x ↦ by
    dsimp [θ₁, θ₂]; linear_combination (1 : ℝ) / 15 * hs_sq
  have hθ₁₂ : θ₁ < θ₂ := hθ.2.1.trans hθ.2.2
  have hsign2 : ∀ x > 0, (deriv (deriv f) x = 0 ↔ x = θ₁ ∨ x = θ₂) ∧
      (0 < deriv (deriv f) x ↔ x < θ₁ ∨ θ₂ < x) ∧
      (deriv (deriv f) x < 0 ↔ x ∈ Ioo θ₁ θ₂) := fun x hx ↦ by
    rw [deriv2_levyPDFReal_zero_one hx, hpoly_fac x]
    have hfx : 0 < levyPDFReal 0 1 x := hp x hx
    have hden : 0 < 4 * x ^ 4 := mul_pos (by norm_num) (pow_pos hx 4)
    have h15 : 0 < (15 : ℝ) := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_eq_zero, div_eq_zero_iff, hfx.ne', hden.ne', h15.ne', sub_eq_zero,
        false_or, or_false]
    · rw [mul_pos_iff_of_pos_left hfx, div_pos_iff_of_pos_right hden, mul_assoc,
        mul_pos_iff_of_pos_left h15, mul_pos_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ Or.inr (sub_pos.mp h2))
          (fun ⟨h1, _⟩ ↦ Or.inl (sub_neg.mp h1)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨sub_neg.mpr h1, sub_neg.mpr (h1.trans hθ₁₂)⟩)
          (fun h2 ↦ Or.inl ⟨sub_pos.mpr (hθ₁₂.trans h2), sub_pos.mpr h2⟩)⟩
    · rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hfx, ← neg_div,
        div_pos_iff_of_pos_right hden, mul_assoc, ← mul_neg, mul_pos_iff_of_pos_left h15,
        neg_pos, mul_neg_iff, mem_Ioo]
      refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
          (fun ⟨h1, h2⟩ ↦ by exfalso; linarith),
        fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_pos.mpr h1, sub_neg.mpr h2⟩⟩
  have hinf : HasExactInflectionPoints f {θ₁, θ₂} := by
    rw [hasExactInflectionPoints_iff]
    refine ⟨fun x hx ↦ ?_, fun θ hθm ↦ ?_⟩
    · simp only [Set.mem_sdiff, mem_Ioi, mem_insert_iff, mem_singleton_iff, not_or] at hx
      exact mt (hsign2 x hx.1).1.mp fun h ↦ h.elim hx.2.1 hx.2.2
    · simp only [mem_insert_iff, mem_singleton_iff] at hθm
      rcases hθm with rfl | rfl
      · refine ⟨hθ.1, (hsign2 θ₁ hθ.1).1.mpr (Or.inl rfl), fun δ hδ ↦ ⟨?_, ?_⟩⟩
        · set d := min (θ₁ / 2) (δ / 2); have hm := lt_min (half_pos hθ.1) (half_pos hδ)
          have hx0 : 0 < θ₁ - d := by linarith [min_le_left (θ₁ / 2) (δ / 2)]
          exact ⟨θ₁ - d, ⟨⟨by linarith [min_le_right (θ₁ / 2) (δ / 2)], by linarith⟩, hx0⟩,
            (hsign2 _ hx0).2.1.mpr (Or.inl (by linarith))⟩
        · set d := min ((θ₂ - θ₁) / 2) (δ / 2)
          have hm := lt_min (half_pos (sub_pos.mpr hθ₁₂)) (half_pos hδ)
          have hx0 : 0 < θ₁ + d := by linarith [hθ.1]
          exact ⟨θ₁ + d, ⟨⟨by linarith, by linarith [min_le_right ((θ₂ - θ₁) / 2) (δ / 2)]⟩,
            hx0⟩, (hsign2 _ hx0).2.2.mpr ⟨by linarith,
              by linarith [min_le_left ((θ₂ - θ₁) / 2) (δ / 2)]⟩⟩
      · have hθ₂0 : 0 < θ₂ := hθ.1.trans hθ₁₂
        refine ⟨hθ₂0, (hsign2 θ₂ hθ₂0).1.mpr (Or.inr rfl), fun δ hδ ↦ ⟨?_, ?_⟩⟩
        · exact ⟨θ₂ + δ / 2, ⟨⟨by linarith, by linarith⟩, by rw [mem_Ioi]; linarith⟩,
            (hsign2 _ (by linarith)).2.1.mpr (Or.inr (by linarith))⟩
        · set d := min ((θ₂ - θ₁) / 2) (δ / 2)
          have hm := lt_min (half_pos (sub_pos.mpr hθ₁₂)) (half_pos hδ)
          have hx1 : θ₁ < θ₂ - d := by linarith [min_le_left ((θ₂ - θ₁) / 2) (δ / 2)]
          have hx0 : 0 < θ₂ - d := hθ.1.trans hx1
          exact ⟨θ₂ - d, ⟨⟨by linarith [min_le_right ((θ₂ - θ₁) / 2) (δ / 2)], by linarith⟩,
            hx0⟩, (hsign2 _ hx0).2.2.mpr ⟨hx1, by linarith⟩⟩
  have hdom_int : (interior (pMeanDomain μ)).Nonempty := by
    rw [pMeanDomain_levyMeasure zero_lt_one, interior_Ico]; exact ⟨5 / 4, by norm_num⟩
  have hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x := fun x hx ↦ by
    have hx_lt : x < 1 / 6 := hx.2.trans (by dsimp [θ₁]; linarith)
    rw [(hasDerivAt_levyPDFReal_zero_one hx.1).deriv, mul_div_cancel_left₀ _ (hp x hx.1).ne',
      show (1 : ℝ) / ν₀ = 3 by dsimp [ν₀]; norm_num,
      lt_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hx.1))]
    nlinarith [hx.1]
  have hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x := fun x hx ↦ by
    have hx0 : 0 < x := (hθ.1.trans hθ₁₂).trans hx
    rw [(hasDerivAt_levyPDFReal_zero_one hx0).deriv, mul_div_cancel_left₀ _ (hp x hx0).ne',
      show -(1 : ℝ) / ν₀ = -3 by dsimp [ν₀]; norm_num,
      lt_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hx0))]
    nlinarith [sq_nonneg (x - 1 / 4)]
  have hmed : (ν₀ + θ₂) / 2 < pMean μ 1 :=
    (show (ν₀ + θ₂) / 2 < 2 / 3 by dsimp [ν₀, θ₂]; linarith).trans
      two_thirds_lt_pMean_one_levyMeasure_zero_one
  exact ⟨hμ, hfc, ho, hp, hc2, huni, hθ, hinf, hdom_int, hcond1, hcond2, hmed,
    isTrulyPositivelySkewed_of_two_inflectionPoints hμ hfc ho hp hc2 huni hθ hinf hdom_int
      hcond1 hcond2 hmed⟩

/-! ### 2. Erratum 1: Moment domain mismatch in Theorem 2.16 (`u(X)`) -/

/-- Counterexample showing $\mathcal{D}_X$ and $\mathcal{D}_{u(X)}$ can differ under an
increasing convex transformation: for $X \sim \mathrm{Exp}(1)$ and $u(x) = e^x$,
$2 \in \mathcal{D}_X$ whereas $2 \notin \mathcal{D}_{e^X}$. -/
theorem pareto_domain_ne_exp_domain :
    (2 : ℝ) ∈ pMeanDomain (ProbabilityTheory.expMeasure 1) ∧
      (2 : ℝ) ∉ pMeanDomain ((ProbabilityTheory.expMeasure 1).map Real.exp) := by
  refine ⟨?_, ?_⟩
  · rw [mem_pMeanDomain_iff]
    refine ⟨by norm_num, ?_⟩
    have hae : (fun x : ℝ ↦ |x| ^ ((2 : ℝ) - 1)) =ᵐ[ProbabilityTheory.expMeasure 1]
        fun x : ℝ ↦ x ^ (1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      rw [abs_of_pos hx]; norm_num
    rw [integrable_congr hae, TauCeti.Probability.integrable_rpow_expMeasure_iff zero_lt_one]
    norm_num
  · have heq : (Real.exp : ℝ → ℝ) = fun x ↦ (1 : ℝ) * Real.exp x := by ext x; simp
    rw [heq, expMeasure_map_mul_exp_eq_paretoMeasure zero_lt_one zero_lt_one,
      pMeanDomain_paretoMeasure zero_lt_one zero_lt_one, mem_Ico]
    norm_num

/-- Counterexample to the unbounded convex-transform skewness criterion without an
interior-domain condition: for $X \sim \mathrm{Exp}(1)$ and $u(x) = e^{e^x}$ (globally convex and
strictly increasing), $\mathcal{D}_{u(X)} = \{1\}$ has empty interior, so $u(X)$ fails
`IsTrulyPositivelySkewed`. -/
theorem expExp_counterexample_uX :
    let μ := ProbabilityTheory.expMeasure (1 : ℝ)
    let u : ℝ → ℝ := fun x ↦ Real.exp (Real.exp x)
    ConvexOn ℝ univ u ∧ StrictMonoOn u univ ∧ IsProbabilityMeasure (μ.map u) ∧
      pMeanDomain (μ.map u) = {1} ∧ interior (pMeanDomain (μ.map u)) = ∅ ∧
      ¬ IsTrulyPositivelySkewed (μ.map u) (Real.exp 1) := by
  intro μ u
  have : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hu_conv : ConvexOn ℝ univ u := by
    have himg : Real.exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ, Real.range_exp]
    exact (convexOn_exp.subset (subset_univ _) (himg ▸ convex_Ioi 0)).comp convexOn_exp
      (Real.exp_monotone.monotoneOn _)
  have hu_mono : StrictMonoOn u univ :=
    (Real.exp_strictMono.comp Real.exp_strictMono).strictMonoOn univ
  have hu_meas : Measurable u := by fun_prop
  have hprob : IsProbabilityMeasure (μ.map u) :=
    Measure.isProbabilityMeasure_map_iff hu_meas.aemeasurable |>.mpr inferInstance
  have hdom : pMeanDomain (μ.map u) = {1} := by
    ext p; rw [mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ one_mem_pMeanDomain (μ.map u)⟩
    rcases eq_or_lt_of_le (mem_pMeanDomain_iff.mp hp).1 with rfl | hp1
    · rfl
    · exfalso
      have hint_Ioi : IntegrableOn
          (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) • |u x| ^ (p - 1)) (Ioi 0) volume :=
        (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one
          (fun x ↦ |u x| ^ (p - 1))).mp
          ((integrable_map_measure (by fun_prop) hu_meas.aemeasurable).mp
            (mem_pMeanDomain_iff.mp hp).2)
      set X₀ : ℝ := max 1 (4 / (p - 1))
      have hX₀ : 1 ≤ X₀ := le_max_left _ _
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici X₀) volume := by
        refine (hint_Ioi.mono_set fun x hx ↦ zero_lt_one.trans_le (hX₀.trans hx)).mono'
          measurable_const.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        have hx1 : 1 ≤ x := hX₀.trans hx
        have hexp_half : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
        have hexp_sq : x ^ 2 / 4 ≤ Real.exp x := by
          calc x ^ 2 / 4 = (x / 2) * (x / 2) := by ring
            _ ≤ Real.exp (x / 2) * Real.exp (x / 2) := mul_self_le_mul_self (by linarith) hexp_half
            _ = Real.exp x := by rw [← Real.exp_add]; ring_nf
        have h4x : 4 ≤ x * (p - 1) :=
          (div_le_iff₀ (sub_pos.mpr hp1)).mp ((le_max_right 1 _).trans hx)
        have h1_le : 1 ≤ Real.exp ((p - 1) * Real.exp x - x) :=
          Real.one_le_exp_iff.mpr (by nlinarith)
        have heq : (1 * Real.exp (-(1 * x))) • |u x| ^ (p - 1) =
            Real.exp ((p - 1) * Real.exp x - x) := by
          have hux : 0 < u x := Real.exp_pos _
          rw [smul_eq_mul, one_mul, one_mul, abs_of_pos hux, Real.rpow_def_of_pos hux,
            show u x = Real.exp (Real.exp x) by rfl, Real.log_exp, ← Real.exp_add]
          congr 1; ring
        rw [norm_one, heq]; exact h1_le
      have hfin := hconst.hasFiniteIntegral
      rw [HasFiniteIntegral, setLIntegral_const, Real.volume_Ici] at hfin
      simp at hfin
  have hint_empty : interior (pMeanDomain (μ.map u)) = ∅ := by rw [hdom, interior_singleton]
  have hnot : ¬ IsTrulyPositivelySkewed (μ.map u) (Real.exp 1) := by
    rw [isTrulyPositivelySkewed_iff, isTrulyPositivelySkewedOnDomain_iff, hint_empty]; simp
  exact ⟨hu_conv, hu_mono, hprob, hdom, hint_empty, hnot⟩

/-! ### 3. Erratum 3: Proposition 2.2 (`nup C1`) proof and boundary failures -/

/-- Density $f(x) = \frac{1}{2} x^{-1/2} \mathbf{1}_{(0,1)}(x)$ witnessing infinite
$(p - 2)$-moments at $a = 0$ despite finite $(p - 1)$-st moments. -/
def invSqrtPDF (x : ℝ) : ℝ :=
  if x ∈ Ioo 0 1 then (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) else 0

/-- Defining formula for `invSqrtPDF`. -/
theorem invSqrtPDF_def :
    invSqrtPDF = fun x : ℝ ↦ if x ∈ Ioo 0 1 then (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) else 0 := by
  rfl

/-- Pointwise evaluation formula for `invSqrtPDF`. -/
@[grind =]
theorem invSqrtPDF_apply (x : ℝ) :
    invSqrtPDF x = if x ∈ Ioo 0 1 then (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) else 0 := by rfl

/-- Probability measure with density `invSqrtPDF` on $(0, 1)$. -/
def invSqrtMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (invSqrtPDF x)

/-- Defining formula for `invSqrtMeasure`. -/
theorem invSqrtMeasure_def :
    invSqrtMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (invSqrtPDF x) := by rfl

private lemma invSqrtPDF_nonneg (x : ℝ) : 0 ≤ invSqrtPDF x := by
  rw [invSqrtPDF_apply]; split_ifs with hx
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)
  · exact le_rfl

private lemma measurable_invSqrtPDF : Measurable invSqrtPDF := by
  rw [invSqrtPDF_def]; exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma integrable_and_integral_invSqrtPDF :
    Integrable invSqrtPDF volume ∧ ∫ x, invSqrtPDF x = 1 := by
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_iv).mono_set
      Ioo_subset_Ioc_self
  have hind : invSqrtPDF = (Ioo (0 : ℝ) 1).indicator
      fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    ext x; simp [invSqrtPDF_apply, Set.indicator]
  rw [hind, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  exact ⟨hint_Ioo, by norm_num⟩

/-- `invSqrtMeasure` is a probability measure. -/
theorem isProbabilityMeasure_invSqrtMeasure : IsProbabilityMeasure invSqrtMeasure := by
  obtain ⟨hint, hint1⟩ := integrable_and_integral_invSqrtPDF
  have htot : ∫⁻ x, ENNReal.ofReal (invSqrtPDF x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ invSqrtPDF_nonneg), hint1,
      ENNReal.ofReal_one]
  exact ⟨by rw [invSqrtMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    htot]⟩

/-- The moment domain of `invSqrtMeasure` is $[1, \infty)$. -/
theorem pMeanDomain_invSqrtMeasure : pMeanDomain invSqrtMeasure = Ici 1 := by
  have hint_pdf := integrable_and_integral_invSqrtPDF.1
  ext p; rw [mem_pMeanDomain_iff, mem_Ici, and_iff_left_iff_imp]; intro hp1
  rw [invSqrtMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_invSqrtPDF.aemeasurable (ae_of_all _ invSqrtPDF_nonneg)]
  refine hint_pdf.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (invSqrtPDF_nonneg x)
    (Real.rpow_nonneg (abs_nonneg x) _))]
  by_cases hx : x ∈ Ioo 0 1
  · exact mul_le_of_le_one_right (invSqrtPDF_nonneg x) (by
      rw [abs_of_pos hx.1]; exact Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hp1))
  · rw [invSqrtPDF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul]

/-- Counterexample showing $p \in \mathcal{D}_\mu \cap (1, \infty)$ does not imply
$\mathbb{E}[|X - a|^{p - 2}] < \infty$: $3/2 \in \mathcal{D}_\mu \cap (1, \infty)$, yet
$\int |x - 0|^{(3/2) - 2}\,d\mu(x) = \infty$ for `invSqrtMeasure`. -/
theorem invSqrtMeasure_three_halves_counterexample :
    (3 / 2 : ℝ) ∈ pMeanDomain invSqrtMeasure ∩ Ioi 1 ∧
      ¬ Integrable (fun x : ℝ ↦ |x - 0| ^ ((3 / 2 : ℝ) - 2)) invSqrtMeasure := by
  refine ⟨⟨by rw [pMeanDomain_invSqrtMeasure]; norm_num, by norm_num⟩, fun hint ↦ ?_⟩
  rw [invSqrtMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_invSqrtPDF.aemeasurable (ae_of_all _ invSqrtPDF_nonneg)] at hint
  have h_Ioo : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) volume := by
    refine ((hint.const_mul 2).integrableOn).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul, sub_zero, abs_of_pos hx.1, invSqrtPDF_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    calc 2 * ((1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x ^ ((3 / 2 : ℝ) - 2))
        = x ^ (-(1 / 2 : ℝ)) * x ^ ((3 / 2 : ℝ) - 2) := by ring
      _ = x⁻¹ := by
          rw [← Real.rpow_add hx.1, show -(1 / 2 : ℝ) + ((3 / 2 : ℝ) - 2) = -1 by norm_num,
            Real.rpow_neg_one]
  have h_iv := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo (by norm_num)).mpr h_Ioo)
  rw [intervalIntegrable_inv_iff] at h_iv
  rcases h_iv with h01 | hnot
  · norm_num at h01
  · exact hnot (by simp)

/-- Normalized boundary counterexample density supported on $(2, \infty)$, proportional to
$x^{-2} (\log x)^{-2}$. -/
def endpointLogPDF (x : ℝ) : ℝ :=
  if 2 < x then
    (x ^ (-2 : ℝ) * (Real.log x) ^ (-2 : ℝ)) /
      ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
  else 0

/-- Defining formula for `endpointLogPDF`. -/
theorem endpointLogPDF_def :
    endpointLogPDF = fun x : ℝ ↦
      if 2 < x then
        (x ^ (-2 : ℝ) * (Real.log x) ^ (-2 : ℝ)) /
          ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
      else 0 := by rfl

/-- Pointwise evaluation formula for `endpointLogPDF`. -/
@[grind =]
theorem endpointLogPDF_apply (x : ℝ) :
    endpointLogPDF x =
      if 2 < x then
        (x ^ (-2 : ℝ) * (Real.log x) ^ (-2 : ℝ)) /
          ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
      else 0 := by rfl

/-- Boundary counterexample measure $\mu = \mathrm{volume}.\mathrm{withDensity}
(\mathrm{ofReal} \circ \mathrm{endpointLogPDF})$ whose $p$-mean fails differentiability at the
upper moment-domain endpoint $p = 2$. -/
def endpointLogMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (endpointLogPDF x)

/-- Defining formula for `endpointLogMeasure`. -/
theorem endpointLogMeasure_def :
    endpointLogMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (endpointLogPDF x) := by rfl

private lemma endpointLogRaw_integrableOn_and_pos :
    IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)) (Ioi 2) volume ∧
      0 < ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ) := by
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 2) volume :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ))
      (Ioi 2) volume := by
    refine (hpow.const_mul ((Real.log 2) ^ (-2 : ℝ))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have hlt : Real.log 2 < Real.log t := Real.log_lt_log (by norm_num) ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg (hlog2.trans hlt).le _)), mul_comm ((Real.log 2) ^ (-2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog2 hlt.le (by norm_num))
      (Real.rpow_nonneg ht0.le _)
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num) :
      0 < volume (Ioo (2 : ℝ) 3)) (measure_mono fun t ht ↦ ?_)
    exact ⟨(mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith [ht.1])) _)).ne', ht.1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
      (Real.rpow_nonneg (Real.log_pos (by linarith [mem_Ioi.mp ht])).le _)

private lemma endpointLogPDF_nonneg (x : ℝ) : 0 ≤ endpointLogPDF x := by
  rw [endpointLogPDF_apply]; split_ifs with hx
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))
      endpointLogRaw_integrableOn_and_pos.2.le
  · exact le_rfl

private lemma endpointLogPDF_le_bound : ∃ M > 0, ∀ x : ℝ, endpointLogPDF x ≤ M := by
  set I₀ := ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
  have hI₀ : 0 < I₀ := endpointLogRaw_integrableOn_and_pos.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 ^ (-2 : ℝ) * (Real.log 2) ^ (-2 : ℝ)) / I₀, by positivity, fun x ↦ ?_⟩
  rw [endpointLogPDF_apply]; split_ifs with hx
  · exact div_le_div_of_nonneg_right (mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.le (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hlog2 (Real.log_lt_log (by norm_num) hx).le (by norm_num))
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (Real.rpow_nonneg (by norm_num) _))
      hI₀.le
  · positivity

private lemma measurable_endpointLogPDF : Measurable endpointLogPDF := by
  rw [endpointLogPDF_def]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma integrable_and_integral_endpointLogPDF :
    Integrable endpointLogPDF volume ∧ ∫ x, endpointLogPDF x = 1 := by
  set I₀ := ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
  obtain ⟨hint_raw, hI₀⟩ := endpointLogRaw_integrableOn_and_pos
  have hind : endpointLogPDF = (Ioi (2 : ℝ)).indicator
      fun x : ℝ ↦ (x ^ (-2 : ℝ) * (Real.log x) ^ (-2 : ℝ)) / I₀ := by
    ext x; simp [endpointLogPDF_apply, Set.indicator, I₀]
  rw [hind, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    integral_div, div_self hI₀.ne']
  exact ⟨hint_raw.div_const I₀, rfl⟩

/-- `endpointLogMeasure` is a probability measure. -/
theorem isProbabilityMeasure_endpointLogMeasure : IsProbabilityMeasure endpointLogMeasure := by
  obtain ⟨hint, hint1⟩ := integrable_and_integral_endpointLogPDF
  have htot : ∫⁻ x, ENNReal.ofReal (endpointLogPDF x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ endpointLogPDF_nonneg), hint1,
      ENNReal.ofReal_one]
  exact ⟨by rw [endpointLogMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, htot]⟩

private lemma integrableOn_inv_mul_log_sq_Ioi :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ * (Real.log x) ^ (-2 : ℝ)) (Ioi 2) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg' (fun x hx ↦ ?_) (fun x hx ↦ ?_) (by
    simpa only [Function.comp_def, neg_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg)
  · have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
    have hlog : 0 < Real.log x := Real.log_pos (by linarith [mem_Ici.mp hx])
    refine ((Real.hasDerivAt_log hx0.ne').inv hlog.ne').neg.congr_deriv ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog.le, Real.rpow_natCast]
    ring
  · exact mul_nonneg (inv_nonneg.mpr (by linarith [mem_Ioi.mp hx]))
      (Real.rpow_nonneg (Real.log_pos (by linarith [mem_Ioi.mp hx])).le _)

/-- The moment domain of `endpointLogMeasure` is the closed interval $[1, 2]$. -/
theorem pMeanDomain_endpointLogMeasure : pMeanDomain endpointLogMeasure = Icc 1 2 := by
  set I₀ := ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
  have hI₀ : 0 < I₀ := endpointLogRaw_integrableOn_and_pos.2
  ext p
  rw [mem_pMeanDomain_iff, mem_Icc, endpointLogMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      measurable_endpointLogPDF.aemeasurable (ae_of_all _ endpointLogPDF_nonneg)]
  refine and_congr_right fun hp1 ↦ ?_
  have h_eq_ind : (fun x : ℝ ↦ endpointLogPDF x • |x| ^ (p - 1)) =
      (Ioi (2 : ℝ)).indicator
        fun x : ℝ ↦ (x ^ (p - 3) * (Real.log x) ^ (-2 : ℝ)) / I₀ := by
    ext x; simp only [smul_eq_mul, endpointLogPDF_apply, Set.indicator, mem_Ioi]; split_ifs with h1
    · have hx0 : 0 < x := by linarith
      rw [abs_of_pos hx0, div_mul_eq_mul_div]; congr 1
      rw [mul_right_comm, ← Real.rpow_add hx0]; congr 2; ring
    · ring
  rw [h_eq_ind, integrable_indicator_iff measurableSet_Ioi]
  constructor
  · intro hint; by_contra hp2; push Not at hp2
    set r : ℝ := p - 2; have hr : 0 < r := sub_pos.mpr hp2
    have hlow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi 2) volume := by
      refine ((hint.const_mul I₀).const_mul (4 / r ^ 2)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
      have hlog : 0 < Real.log x := Real.log_pos (by linarith [mem_Ioi.mp hx])
      have hlog_le : (r / 2) * Real.log x ≤ x ^ (r / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (r / 2))
        rw [Real.log_rpow hx0] at h1; linarith
      have hsq : (r ^ 2 / 4) * (Real.log x) ^ 2 ≤ x ^ r := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (half_pos hr).le hlog.le) hlog_le 2
        have h2 : (x ^ (r / 2)) ^ 2 = x ^ r := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; norm_num
        linarith [show ((r / 2) * Real.log x) ^ 2 = (r ^ 2 / 4) * (Real.log x) ^ 2 by ring]
      have hrp2 : (Real.log x) ^ (-2 : ℝ) = ((Real.log x) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog.le, Real.rpow_natCast]
      have h1 : (r ^ 2 / 4) * x ^ (-1 : ℝ) ≤ x ^ (p - 3) * (Real.log x) ^ (-2 : ℝ) := by
        rw [hrp2, show x ^ (p - 3) = x ^ (-1 : ℝ) * x ^ r from by
          rw [← Real.rpow_add hx0]; congr 1; dsimp [r]; ring,
          ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hlog)]
        nlinarith [mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx0.le (-1 : ℝ))]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc x ^ (-1 : ℝ) = (4 / r ^ 2) * ((r ^ 2 / 4) * x ^ (-1 : ℝ)) := by field_simp [hr.ne']
        _ ≤ (4 / r ^ 2) * (I₀ * (x ^ (p - 3) * (Real.log x) ^ (-2 : ℝ) / I₀)) := by
            rw [mul_div_cancel₀ _ hI₀.ne']; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hiff := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hlow
    norm_num at hiff
  · intro hp2
    refine (integrableOn_inv_mul_log_sq_Ioi.div_const I₀).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hlog : 0 < Real.log x := Real.log_pos (by linarith [mem_Ioi.mp hx])
    have hrp_le : x ^ (p - 3) ≤ x⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [mem_Ioi.mp hx]) (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hlog.le _)) hI₀.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrp_le (Real.rpow_nonneg hlog.le _)) hI₀.le

private lemma rpow_sub_rpow_le_sub_of_one_le {r a b : ℝ} (hr1 : r ≤ 1)
    (ha : 1 ≤ a) (hab : a ≤ b) : b ^ r - a ^ r ≤ b - a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h1 : (b / a) ^ r ≤ b / a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ((one_le_div ha0).mpr hab) hr1
  have hmul : b ^ r - a ^ r ≤ a ^ (r - 1) * (b - a) := by
    have ha_pow : a ^ r * (b / a - 1) = a ^ (r - 1) * (b - a) := by
      have : a ^ r * a⁻¹ = a ^ (r - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ha0, sub_eq_add_neg]
      calc a ^ r * (b / a - 1) = (a ^ r * a⁻¹) * (b - a) := by field_simp [ha0.ne']
        _ = a ^ (r - 1) * (b - a) := by rw [this]
    have hba : b ^ r = a ^ r * (b / a) ^ r := by
      rw [← Real.mul_rpow ha0.le (div_nonneg (ha0.trans_le hab).le ha0.le),
        mul_div_cancel₀ _ ha0.ne']
    rw [hba, ← ha_pow, ← mul_sub_one]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) (Real.rpow_nonneg ha0.le _)
  exact hmul.trans (mul_le_of_le_one_left (sub_nonneg.mpr hab)
    (Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)))

private lemma intervalIntegral_max_sub_left {a b c r : ℝ} (hr : 0 < r) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∫ x in a..b, (max (c - x) 0) ^ r = (c - a) ^ (r + 1) / (r + 1) := by
  have hcont : Continuous fun x : ℝ ↦ (max (c - x) 0) ^ r :=
    ((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦ Or.inr hr.le
  have hL : ∫ x in a..c, (max (c - x) 0) ^ r = (c - a) ^ (r + 1) / (r + 1) := by
    have hcg : EqOn (fun x : ℝ ↦ (max (c - x) 0) ^ r) (fun x : ℝ ↦ (c - x) ^ r) (uIcc a c) :=
      fun x hx ↦ by
        rw [uIcc_of_le hac, mem_Icc] at hx; dsimp only; rw [max_eq_left (sub_nonneg.mpr hx.2)]
    rw [intervalIntegral.integral_congr hcg,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ r) c, sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hR : ∫ x in c..b, (max (c - x) 0) ^ r = 0 := by
    calc ∫ x in c..b, (max (c - x) 0) ^ r
        = ∫ _ in c..b, (0 : ℝ) := intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le hcb, mem_Icc] at hx
            rw [max_eq_right (sub_nonpos.mpr hx.1), Real.zero_rpow hr.ne']
      _ = 0 := intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b), hL, hR, add_zero]

private lemma intervalIntegral_max_sub_right {a b c r : ℝ} (hr : 0 < r) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∫ x in a..b, (max (x - c) 0) ^ r = (b - c) ^ (r + 1) / (r + 1) := by
  have heq : (fun x : ℝ ↦ (max (x - c) 0) ^ r) = fun x ↦ (max (-c - (-x)) 0) ^ r := by
    ext x; ring_nf
  rw [heq, intervalIntegral.integral_comp_neg (fun y : ℝ ↦ (max (-c - y) 0) ^ r),
    intervalIntegral_max_sub_left hr (neg_le_neg hcb) (neg_le_neg hac)]
  ring_nf

/-- Uniform Lipschitz bound on `pMeanBalance endpointLogMeasure p` for $p \in (3/2, 2)$:
there exists $K > 0$ such that $|\Phi_\mu(p, \nu_2) - \Phi_\mu(p, a)| \le K |\nu_2 - a|$
for all $p \in (3/2, 2)$ and $a \in \mathbb{R}$. -/
theorem endpointLogMeasure_pMeanBalance_lipschitz :
    ∃ K > 0, ∀ p ∈ Ioo (3 / 2 : ℝ) 2, ∀ a : ℝ,
      |pMeanBalance endpointLogMeasure p (pMean endpointLogMeasure 2) -
          pMeanBalance endpointLogMeasure p a| ≤
        K * |pMean endpointLogMeasure 2 - a| := by
  have : IsProbabilityMeasure endpointLogMeasure := isProbabilityMeasure_endpointLogMeasure
  obtain ⟨M, hM_pos, hM_le⟩ := endpointLogPDF_le_bound
  refine ⟨6 * M + 2, by linarith, fun p hp a ↦ ?_⟩
  have hp_dom : p ∈ pMeanDomain endpointLogMeasure := by
    rw [pMeanDomain_endpointLogMeasure]; exact ⟨by linarith [hp.1], hp.2.le⟩
  have hp1 : 1 < p := by linarith [hp.1]
  have hr0 : 0 ≤ p - 1 := (sub_pos.mpr hp1).le
  have hr1 : p - 1 ≤ 1 := by linarith [hp.2]
  have hstep : ∀ u v : ℝ, u ≤ v →
      pMeanBalance endpointLogMeasure p v - pMeanBalance endpointLogMeasure p u ≤
        (6 * M + 2) * (v - u) := by
    intro u v huv
    have hL1 := integrable_posPart_sub_left_rpow hp_dom v
    have hL2 := integrable_posPart_sub_left_rpow hp_dom u
    have hR1 := integrable_posPart_sub_rpow hp_dom u
    have hR2 := integrable_posPart_sub_rpow hp_dom v
    set D : ℝ → ℝ := fun x ↦
      ((max (v - x) 0) ^ (p - 1) - (max (u - x) 0) ^ (p - 1)) +
        ((max (x - u) 0) ^ (p - 1) - (max (x - v) 0) ^ (p - 1))
    have hD_int : Integrable D endpointLogMeasure := (hL1.sub hL2).add (hR1.sub hR2)
    have hdiff : pMeanBalance endpointLogMeasure p v - pMeanBalance endpointLogMeasure p u =
        ∫ x, D x ∂endpointLogMeasure := by
      rw [pMeanBalance_def, pMeanBalance_def]
      have h1 := integral_sub hL1 hL2; have h2 := integral_sub hR1 hR2
      have h3 := integral_add (hL1.sub hL2) (hR1.sub hR2)
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3; dsimp only [D]; linarith
    have hD_nn : ∀ x : ℝ, 0 ≤ D x := fun x ↦ by
      dsimp only [D]
      have h1 := Real.rpow_le_rpow (le_max_right (u - x) 0)
        (max_le_max_right 0 (by linarith : u - x ≤ v - x)) hr0
      have h2 := Real.rpow_le_rpow (le_max_right (x - v) 0)
        (max_le_max_right 0 (by linarith : x - v ≤ x - u)) hr0
      linarith
    rw [hdiff]
    rcases le_or_gt 1 (v - u) with hd | hd
    · have hpt : ∀ x : ℝ, D x ≤ 2 * (v - u) := fun x ↦ by
        dsimp only [D]
        have h1 : (max (v - x) 0) ^ (p - 1) ≤ (max (u - x) 0) ^ (p - 1) + (v - u) ^ (p - 1) :=
          (Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith [le_max_left (u - x) 0])
            (add_nonneg (le_max_right _ _) (sub_nonneg.mpr huv))) hr0).trans
            (Real.rpow_add_le_add_rpow (le_max_right _ _) (sub_nonneg.mpr huv) hr0 hr1)
        have h2 : (max (x - u) 0) ^ (p - 1) ≤ (max (x - v) 0) ^ (p - 1) + (v - u) ^ (p - 1) :=
          (Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith [le_max_left (x - v) 0])
            (add_nonneg (le_max_right _ _) (sub_nonneg.mpr huv))) hr0).trans
            (Real.rpow_add_le_add_rpow (le_max_right _ _) (sub_nonneg.mpr huv) hr0 hr1)
        have hpow_le : (v - u) ^ (p - 1) ≤ v - u := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd hr1
        linarith
      calc ∫ x, D x ∂endpointLogMeasure
          ≤ ∫ _ : ℝ, 2 * (v - u) ∂endpointLogMeasure :=
            integral_mono hD_int (integrable_const _) hpt
        _ = 2 * (v - u) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ (6 * M + 2) * (v - u) := by nlinarith [sub_nonneg.mpr huv]
    · set B : Set ℝ := Icc (u - 1) (v + 1)
      have hsplit : ∫ x, D x ∂endpointLogMeasure =
          (∫ x in B, D x ∂endpointLogMeasure) + ∫ x in Bᶜ, D x ∂endpointLogMeasure :=
        (integral_add_compl measurableSet_Icc hD_int).symm
      have h_out : ∫ x in Bᶜ, D x ∂endpointLogMeasure ≤ v - u := by
        have hle : ∀ x ∈ Bᶜ, D x ≤ v - u := fun x hx ↦ by
          rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
          dsimp only [D]; rcases hx with hlt | hgt
          · rw [max_eq_right (by linarith : x - u ≤ 0), max_eq_right (by linarith : x - v ≤ 0),
              Real.zero_rpow (sub_pos.mpr hp1).ne', sub_zero, add_zero,
              max_eq_left (by linarith : 0 ≤ v - x), max_eq_left (by linarith : 0 ≤ u - x)]
            exact (rpow_sub_rpow_le_sub_of_one_le (a := u - x) (b := v - x) hr1
              (by linarith) (by linarith)).trans_eq (by ring)
          · rw [max_eq_right (by linarith : v - x ≤ 0), max_eq_right (by linarith : u - x ≤ 0),
              Real.zero_rpow (sub_pos.mpr hp1).ne', sub_zero, zero_add,
              max_eq_left (by linarith : 0 ≤ x - u), max_eq_left (by linarith : 0 ≤ x - v)]
            exact (rpow_sub_rpow_le_sub_of_one_le (a := x - v) (b := x - u) hr1
              (by linarith) (by linarith)).trans_eq (by ring)
        calc ∫ x in Bᶜ, D x ∂endpointLogMeasure
            ≤ ∫ _ in Bᶜ, (v - u) ∂endpointLogMeasure :=
              setIntegral_mono_on hD_int.integrableOn
                (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc.compl hle
          _ = endpointLogMeasure.real Bᶜ * (v - u) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * (v - u) := mul_le_mul_of_nonneg_right measureReal_le_one (sub_nonneg.mpr huv)
          _ = v - u := one_mul _
      have h_in : ∫ x in B, D x ∂endpointLogMeasure ≤ 6 * M * (v - u) := by
        have hcL (c : ℝ) : Continuous (fun x : ℝ ↦ (max (c - x) 0) ^ (p - 1)) :=
          ((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦ Or.inr hr0
        have hcR (c : ℝ) : Continuous (fun x : ℝ ↦ (max (x - c) 0) ^ (p - 1)) :=
          ((continuous_id.sub continuous_const).max continuous_const).rpow_const fun _ ↦ Or.inr hr0
        have hint_vol : IntegrableOn D B volume :=
          (((hcL v).sub (hcL u)).add ((hcR u).sub (hcR v))).continuousOn.integrableOn_Icc
        have hle_meas : endpointLogMeasure.restrict B ≤ ENNReal.ofReal M • volume.restrict B := by
          refine Measure.le_intro fun s hs _ ↦ ?_
          rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul,
            endpointLogMeasure_def, withDensity_apply _ (hs.inter measurableSet_Icc)]
          calc ∫⁻ x in s ∩ B, ENNReal.ofReal (endpointLogPDF x)
              ≤ ∫⁻ _ in s ∩ B, ENNReal.ofReal M :=
                setLIntegral_mono' (hs.inter measurableSet_Icc) fun x _ ↦
                  ENNReal.ofReal_le_ofReal (hM_le x)
            _ = ENNReal.ofReal M * volume (s ∩ B) := by rw [setLIntegral_const, mul_comm]
        have hmu_le : ∫ x in B, D x ∂endpointLogMeasure ≤ M * ∫ x in B, D x ∂volume := by
          have h1 := integral_mono_measure hle_meas (ae_of_all _ hD_nn)
            (hint_vol.integrable.smul_measure ENNReal.ofReal_ne_top)
          rwa [integral_smul_measure, ENNReal.toReal_ofReal hM_pos.le, smul_eq_mul] at h1
        have h_pow_bound : ((1 + (v - u)) ^ p - 1) / p ≤ 3 * (v - u) := by
          have h1 : (1 + (v - u)) ^ p ≤ (1 + (v - u)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [sub_nonneg.mpr huv])
              (by norm_num; linarith)
          exact div_le_of_le_mul₀ (by linarith) (by positivity) (by nlinarith [sub_nonneg.mpr huv])
        have hp_pos : 0 < p - 1 := sub_pos.mpr hp1
        have h1 := intervalIntegral_max_sub_left hp_pos (by linarith : u - 1 ≤ v)
          (by linarith : v ≤ v + 1)
        have h2 := intervalIntegral_max_sub_left hp_pos (by linarith : u - 1 ≤ u)
          (by linarith : u ≤ v + 1)
        have h3 := intervalIntegral_max_sub_right hp_pos (by linarith : u - 1 ≤ u)
          (by linarith : u ≤ v + 1)
        have h4 := intervalIntegral_max_sub_right hp_pos (by linarith : u - 1 ≤ v)
          (by linarith : v ≤ v + 1)
        rw [show v - (u - 1) = 1 + (v - u) by ring, show p - 1 + 1 = p by ring] at h1
        rw [show u - (u - 1) = 1 by ring, Real.one_rpow, show p - 1 + 1 = p by ring] at h2
        rw [show v + 1 - u = 1 + (v - u) by ring, show p - 1 + 1 = p by ring] at h3
        rw [show v + 1 - v = 1 by ring, Real.one_rpow, show p - 1 + 1 = p by ring] at h4
        have hadd : ∫ x in (u - 1)..(v + 1), D x =
            ((1 + (v - u)) ^ p - 1) / p + ((1 + (v - u)) ^ p - 1) / p := by
          have hiLv := (hcL v).intervalIntegrable (μ := volume) (u - 1) (v + 1)
          have hiLu := (hcL u).intervalIntegrable (μ := volume) (u - 1) (v + 1)
          have hiRu := (hcR u).intervalIntegrable (μ := volume) (u - 1) (v + 1)
          have hiRv := (hcR v).intervalIntegrable (μ := volume) (u - 1) (v + 1)
          dsimp only [D]
          rw [intervalIntegral.integral_add (hiLv.sub hiLu) (hiRu.sub hiRv),
            intervalIntegral.integral_sub hiLv hiLu,
            intervalIntegral.integral_sub hiRu hiRv, h1, h2, h3, h4, ← sub_div]
        have hI_eq : ∫ x in B, D x ∂volume = ∫ x in (u - 1)..(v + 1), D x := by
          rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
        have h_iv_D : ∫ x in B, D x ∂volume ≤ 6 * (v - u) := by
          rw [hI_eq, hadd]; linarith
        exact hmu_le.trans ((mul_le_mul_of_nonneg_left h_iv_D hM_pos.le).trans_eq (by ring))
      rw [hsplit]; linarith
  rcases le_total a (pMean endpointLogMeasure 2) with ha | ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_pMeanBalance hp1 hp_dom).monotone ha)),
      abs_of_nonneg (sub_nonneg.mpr ha)]
    exact hstep a _ ha
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((strictMono_pMeanBalance hp1 hp_dom).monotone
      ha)), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)]
    exact hstep _ a ha

private lemma endpointLog_tail_lower (ν₂ C : ℝ) (hν₂ : 2 < ν₂) :
    ∃ R > ν₂ + 1, C ≤ ∫ x in Icc (ν₂ + 1) R, (x - ν₂) * Real.log (x - ν₂) ∂endpointLogMeasure := by
  have : IsProbabilityMeasure endpointLogMeasure := isProbabilityMeasure_endpointLogMeasure
  set I₀ := ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) * (Real.log t) ^ (-2 : ℝ)
  have hI₀ : 0 < I₀ := endpointLogRaw_integrableOn_and_pos.2
  set M₀ : ℝ := max (2 * ν₂ + 2) 4
  have hM₀_ge4 : 4 ≤ M₀ := le_max_right _ _
  have hM₀_ge2ν : 2 * ν₂ + 2 ≤ M₀ := le_max_left _ _
  have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlogM₀ : 1 < Real.log M₀ := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (he1.trans_le hM₀_ge4)
  set K₀ : ℝ := 4 * I₀ * (|C| + 1)
  have hK₀ : 0 < K₀ := by positivity
  set R : ℝ := Real.exp (Real.exp (Real.log (Real.log M₀) + K₀))
  have hM₀_lt_R : M₀ < R := by
    have h1 : Real.log M₀ < Real.exp (Real.log (Real.log M₀) + K₀) := by
      calc Real.log M₀ = Real.exp (Real.log (Real.log M₀)) :=
            (Real.exp_log (zero_lt_one.trans hlogM₀)).symm
        _ < Real.exp (Real.log (Real.log M₀) + K₀) := Real.exp_lt_exp.mpr (by linarith)
    calc M₀ = Real.exp (Real.log M₀) := (Real.exp_log (by linarith)).symm
      _ < R := Real.exp_lt_exp.mpr h1
  have hν₁_lt_M₀ : ν₂ + 1 < M₀ := by linarith
  refine ⟨R, hν₁_lt_M₀.trans hM₀_lt_R, ?_⟩
  have hcont_w : ContinuousOn (fun x : ℝ ↦ (x - ν₂) * Real.log (x - ν₂)) (Icc (ν₂ + 1) R) :=
    (continuousOn_id.sub continuousOn_const).mul
      (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) fun x hx ↦
        (by dsimp; linarith [(mem_Icc.mp hx).1] : x - ν₂ ≠ 0))
  have hmono_set : ∫ x in Icc M₀ R, (x - ν₂) * Real.log (x - ν₂) ∂endpointLogMeasure ≤
      ∫ x in Icc (ν₂ + 1) R, (x - ν₂) * Real.log (x - ν₂) ∂endpointLogMeasure := by
    refine setIntegral_mono_set (hcont_w.integrableOn_compact isCompact_Icc) ?_
      (ae_of_all _ (Icc_subset_Icc hν₁_lt_M₀.le le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (by linarith [(mem_Icc.mp hx).1])
      (Real.log_nonneg (by linarith [(mem_Icc.mp hx).1]))
  have h_ftc : ∫ x in M₀..R, (x * Real.log x)⁻¹ = K₀ := by
    have hd : ∀ x ∈ uIcc M₀ R,
        HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t)) (x * Real.log x)⁻¹ x := fun x hx ↦ by
      rw [uIcc_of_le hM₀_lt_R.le, mem_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      refine ((Real.hasDerivAt_log hlogx.ne').comp x (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
      field_simp [hx0.ne', hlogx.ne']
    have hcont : ContinuousOn (fun x : ℝ ↦ (x * Real.log x)⁻¹) (uIcc M₀ R) := by
      rw [uIcc_of_le hM₀_lt_R.le]
      refine (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦
        mem_compl_singleton_iff.mpr (by linarith [(mem_Icc.mp hx).1]))).inv₀ fun x hx ↦ by
        have hx4 : 4 ≤ x := hM₀_ge4.trans (mem_Icc.mp hx).1
        exact mul_ne_zero (by rw [id_eq]; linarith) (Real.log_pos (by linarith)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    dsimp only [R]; rw [Real.log_exp, Real.log_exp]; ring
  have hmu_eq : ∫ x in Icc M₀ R, (x - ν₂) * Real.log (x - ν₂) ∂endpointLogMeasure =
      ∫ x in Icc M₀ R, endpointLogPDF x * ((x - ν₂) * Real.log (x - ν₂)) := by
    rw [endpointLogMeasure_def, restrict_withDensity measurableSet_Icc,
      TauCeti.Probability.integral_withDensity_ofReal
        measurable_endpointLogPDF.aemeasurable.restrict (ae_of_all _ endpointLogPDF_nonneg)]
    simp only [smul_eq_mul]
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (1 / (4 * I₀)) * (x * Real.log x)⁻¹)
      (Icc M₀ R) volume := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul ((continuousOn_id.mul
      (Real.continuousOn_log.mono fun x hx ↦
        mem_compl_singleton_iff.mpr (by linarith [(mem_Icc.mp hx).1]))).inv₀ fun x hx ↦ by
        have hx4 : 4 ≤ x := hM₀_ge4.trans (mem_Icc.mp hx).1
        exact mul_ne_zero (by rw [id_eq]; linarith) (Real.log_pos (by linarith)).ne'))
  have hint_prod : IntegrableOn (fun x : ℝ ↦ endpointLogPDF x * ((x - ν₂) * Real.log (x - ν₂)))
      (Icc M₀ R) volume := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul ?_
      (hcont_w.mono (Icc_subset_Icc hν₁_lt_M₀.le le_rfl)))
    refine ContinuousOn.congr ?_ fun x hx ↦ by
      have hx2 : 2 < x := by linarith [(mem_Icc.mp hx).1]
      rw [endpointLogPDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
    refine ((continuousOn_id.rpow_const fun x hx ↦
      Or.inl (by rw [id_eq]; linarith [(mem_Icc.mp hx).1])).mul
      ((Real.continuousOn_log.mono fun x hx ↦
        mem_compl_singleton_iff.mpr (by linarith [(mem_Icc.mp hx).1])).rpow_const fun x hx ↦
        Or.inl (Real.log_pos (by linarith [(mem_Icc.mp hx).1])).ne')).div_const _
  have hlow_M₀R : (1 / (4 * I₀)) * ∫ x in Icc M₀ R, (x * Real.log x)⁻¹ ≤
      ∫ x in Icc M₀ R, (x - ν₂) * Real.log (x - ν₂) ∂endpointLogMeasure := by
    rw [← integral_const_mul, hmu_eq]
    refine setIntegral_mono_on hint_inv hint_prod measurableSet_Icc fun x hx ↦ ?_
    have hx4 : 4 ≤ x := hM₀_ge4.trans hx.1
    have hx2ν : 2 * ν₂ + 2 ≤ x := hM₀_ge2ν.trans hx.1
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x - ν₂) := by
      have h1 := Real.log_le_log hx0 (by nlinarith : x ≤ (x - ν₂) ^ 2)
      rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have hrp_x : x * x ^ (-2 : ℝ) = x⁻¹ := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]
    have hrp_l : Real.log x * (Real.log x) ^ (-2 : ℝ) = (Real.log x)⁻¹ := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hlogx, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]
    have h1 : (x / 2) * ((1 / 2 : ℝ) * Real.log x) ≤ (x - ν₂) * Real.log (x - ν₂) :=
      mul_le_mul (by linarith) hlog_ge (by positivity) (by linarith)
    have h2 : endpointLogPDF x * ((x / 2) * ((1 / 2 : ℝ) * Real.log x)) =
        (1 / (4 * I₀)) * (x * Real.log x)⁻¹ := by
      have hx2 : 2 < x := by linarith
      rw [endpointLogPDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
      calc (x ^ (-2 : ℝ) * (Real.log x) ^ (-2 : ℝ)) / I₀ * ((x / 2) * ((1 / 2 : ℝ) * Real.log x))
          = ((x * x ^ (-2 : ℝ)) * (Real.log x * (Real.log x) ^ (-2 : ℝ))) / (4 * I₀) := by ring
        _ = (x⁻¹ * (Real.log x)⁻¹) / (4 * I₀) := by rw [hrp_x, hrp_l]
        _ = (1 / (4 * I₀)) * (x * Real.log x)⁻¹ := by rw [mul_inv]; ring
    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (endpointLogPDF_nonneg x)
  rw [show ∫ x in Icc M₀ R, (x * Real.log x)⁻¹ = ∫ x in M₀..R, (x * Real.log x)⁻¹ from by
    rw [intervalIntegral.integral_of_le hM₀_lt_R.le, integral_Icc_eq_integral_Ioc], h_ftc]
      at hlow_M₀R
  have hcalc : (1 / (4 * I₀)) * K₀ = |C| + 1 := by dsimp [K₀]; field_simp [hI₀.ne']
  linarith [le_abs_self C, hlow_M₀R.trans hmono_set]

/-- Left-hand blow-up of the normalized balance at $\nu_2$:
$\Phi_\mu(p, \nu_2) / (2 - p) \to +\infty$ as $p \to 2^-$ for
$\mu = \mathrm{endpointLogMeasure}$. -/
theorem tendsto_pMeanBalance_endpointLogMeasure_div :
    Tendsto (fun p : ℝ ↦
        pMeanBalance endpointLogMeasure p (pMean endpointLogMeasure 2) / (2 - p))
      (𝓝[<] 2) atTop := by
  have : IsProbabilityMeasure endpointLogMeasure := isProbabilityMeasure_endpointLogMeasure
  set μ := endpointLogMeasure; set ν₂ := pMean μ 2
  have h2_dom : (2 : ℝ) ∈ pMeanDomain μ := by rw [pMeanDomain_endpointLogMeasure]; norm_num
  have hsupp : μ (Ioi 2)ᶜ = 0 := by
    change endpointLogMeasure (Ioi 2)ᶜ = 0
    rw [endpointLogMeasure_def, withDensity_apply _ measurableSet_Ioi.compl]
    have hzero : ∀ x ∈ (Ioi (2 : ℝ))ᶜ, ENNReal.ofReal (endpointLogPDF x) = 0 := fun x hx ↦ by
      rw [mem_compl_iff, mem_Ioi, not_lt] at hx
      rw [endpointLogPDF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx.not_gt),
        ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi.compl hzero, lintegral_zero]
  have hae2 : ∀ᵐ x ∂μ, 2 < x := by
    rwa [ae_iff, show {x : ℝ | ¬(2 < x)} = (Ioi 2)ᶜ by ext x; simp]
  have hν₂_gt : 2 < ν₂ := lt_pMean_of_Ioi hsupp h2_dom
  have hbal2 : pMeanBalance μ 2 ν₂ = 0 := pMeanBalance_pMean (by norm_num) h2_dom
  rw [tendsto_atTop]; intro B
  obtain ⟨R, hR_gt, hI_tail⟩ := endpointLog_tail_lower ν₂ (2 * (|B| + ν₂ ^ 2 + 3)) hν₂_gt
  have h1_lt_R : 1 < R := by linarith
  have hlim_R : Tendsto (fun p : ℝ ↦ R ^ (-(2 - p))) (𝓝[<] 2) (𝓝 1) := by
    have hc : ContinuousAt (fun p : ℝ ↦ R ^ (-(2 - p))) 2 := by fun_prop
    simpa only [sub_self, neg_zero, Real.rpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [(hlim_R.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (Ioo_mem_nhdsLT (by norm_num : (3 / 2 : ℝ) < 2))] with p ⟨hRp, hp32, hp2⟩
  have hp_dom : p ∈ pMeanDomain μ := by
    rw [pMeanDomain_endpointLogMeasure]; exact ⟨by linarith, hp2.le⟩
  have hp1 : 1 < p := by linarith
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  set Δ : ℝ → ℝ := fun x ↦
    ((max (ν₂ - x) 0) ^ (p - 1) - max (ν₂ - x) 0) +
      (max (x - ν₂) 0 - (max (x - ν₂) 0) ^ (p - 1))
  have hL2 : (fun x : ℝ ↦ (max (ν₂ - x) 0) ^ ((2 : ℝ) - 1)) = fun x ↦ max (ν₂ - x) 0 :=
    funext fun x ↦ by norm_num
  have hR2 : (fun x : ℝ ↦ (max (x - ν₂) 0) ^ ((2 : ℝ) - 1)) = fun x ↦ max (x - ν₂) 0 :=
    funext fun x ↦ by norm_num
  have h1i := integrable_posPart_sub_left_rpow hp_dom ν₂
  have h2i : Integrable (fun x : ℝ ↦ max (ν₂ - x) 0) μ :=
    hL2 ▸ integrable_posPart_sub_left_rpow h2_dom ν₂
  have h3i : Integrable (fun x : ℝ ↦ max (x - ν₂) 0) μ :=
    hR2 ▸ integrable_posPart_sub_rpow h2_dom ν₂
  have h4i := integrable_posPart_sub_rpow hp_dom ν₂
  have hΔ_int : Integrable Δ μ := (h1i.sub h2i).add (h3i.sub h4i)
  have hbal_eq : pMeanBalance μ p ν₂ = ∫ x, Δ x ∂μ := by
    have hs1 := integral_sub h1i h2i; have hs2 := integral_sub h3i h4i
    have ha := integral_add (h1i.sub h2i) (h3i.sub h4i)
    have hb2 := hbal2; rw [pMeanBalance_def, hL2, hR2] at hb2; rw [pMeanBalance_def]
    dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 ha; dsimp only [Δ]; linarith
  set w : ℝ → ℝ := (Icc (ν₂ + 1) R).indicator fun x ↦ (x - ν₂) * Real.log (x - ν₂)
  have hi_w : Integrable w μ := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr
      (ContinuousOn.integrableOn_compact isCompact_Icc ?_)
    exact (continuousOn_id.sub continuousOn_const).mul
      (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) fun x hx ↦
        (by dsimp; linarith [(mem_Icc.mp hx).1] : x - ν₂ ≠ 0))
  have h_ae : ∀ᵐ x ∂μ, ((2 - p) / 2) * w x - (2 - p) * (ν₂ ^ 2 + 2) ≤ Δ x := by
    filter_upwards [hae2] with x hx2
    by_cases h_le : x ≤ ν₂
    · have hw0 : w x = 0 := Set.indicator_of_notMem (fun hx ↦ by linarith [hx.1]) _
      set u : ℝ := ν₂ - x; have hu_nn : 0 ≤ u := sub_nonneg.mpr h_le
      have hu_lt : u < ν₂ := by dsimp [u]; linarith
      have hΔ_eq : Δ x = u ^ (p - 1) - u := by
        dsimp [Δ, u]; rw [max_eq_left hu_nn, max_eq_right (sub_nonpos.mpr h_le),
          Real.zero_rpow (sub_pos.mpr hp1).ne', sub_zero, add_zero]
      have hlow_u : -(2 - p) * ν₂ ^ 2 ≤ Δ x := by
        rw [hΔ_eq]; rcases le_or_gt u 1 with hu1 | hu1
        · have hge : u ≤ u ^ (p - 1) := (eq_or_lt_of_le hu_nn).elim
            (fun h0 ↦ by rw [← h0, Real.zero_rpow (sub_pos.mpr hp1).ne'])
            (fun hp ↦ Real.self_le_rpow_of_le_one hp.le hu1 (by linarith))
          nlinarith [mul_nonneg h2p_pos.le (sq_nonneg ν₂)]
        · have hu_pos : 0 < u := zero_lt_one.trans hu1
          have h1 : 1 - (2 - p) * Real.log u ≤ Real.exp (-(2 - p) * Real.log u) := by
            linarith [Real.add_one_le_exp (-(2 - p) * Real.log u)]
          have hrp : u ^ (p - 1) = u * Real.exp (-(2 - p) * Real.log u) := by
            rw [Real.rpow_def_of_pos hu_pos, show Real.log u * (p - 1) =
              Real.log u + -(2 - p) * Real.log u by ring, Real.exp_add, Real.exp_log hu_pos]
          have hlog_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
          rw [hrp]; nlinarith [mul_le_mul_of_nonneg_left h1 hu_pos.le,
            mul_le_mul_of_nonneg_left (show u * Real.log u ≤ ν₂ ^ 2 by nlinarith) h2p_pos.le]
      rw [hw0]; linarith
    · push Not at h_le
      by_cases h_lt1 : x < ν₂ + 1
      · have hw0 : w x = 0 := Set.indicator_of_notMem (fun hx ↦ by linarith [hx.1]) _
        set v : ℝ := x - ν₂; have hv0 : 0 < v := sub_pos.mpr h_le
        have hv1 : v < 1 := by dsimp [v]; linarith
        have hΔ_eq : Δ x = v - v ^ (p - 1) := by
          dsimp [Δ, v]; rw [max_eq_right (sub_nonpos.mpr h_le.le),
            Real.zero_rpow (sub_pos.mpr hp1).ne', sub_zero, zero_add, max_eq_left hv0.le]
        have h1 : 1 - v ^ (2 - p) ≤ (2 - p) * (-Real.log v) := by
          have hexp := Real.add_one_le_exp ((2 - p) * Real.log v)
          rw [← mul_comm (Real.log v) (2 - p), ← Real.rpow_def_of_pos hv0] at hexp; linarith
        have hlog_le : -Real.log v ≤ 2 * v ^ (-(1 / 2 : ℝ)) := by
          have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv0 (-(1 / 2 : ℝ)))
          rw [Real.log_rpow hv0] at hle; linarith
        have hmul : v ^ (p - 1) * v ^ (2 - p) = v := by
          rw [← Real.rpow_add hv0, show p - 1 + (2 - p) = 1 by ring, Real.rpow_one]
        have hbd : v ^ (p - 1) * (1 - v ^ (2 - p)) ≤
            v ^ (1 / 2 : ℝ) * (2 * (2 - p) * v ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hv0 hv1.le (by linarith))
            (h1.trans ((mul_le_mul_of_nonneg_left hlog_le h2p_pos.le).trans_eq (by ring)))
            (sub_nonneg.mpr (Real.rpow_le_one hv0.le hv1.le h2p_pos.le))
            (Real.rpow_nonneg hv0.le _)
        have hprod : v ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hv0, add_neg_cancel, Real.rpow_zero]
        have hlow_v : -2 * (2 - p) ≤ Δ x := by
          rw [hΔ_eq]; nlinarith [show v ^ (1 / 2 : ℝ) * (2 * (2 - p) * v ^ (-(1 / 2 : ℝ))) =
            2 * (2 - p) by linear_combination 2 * (2 - p) * hprod]
        rw [hw0]; nlinarith [mul_nonneg h2p_pos.le (sq_nonneg ν₂)]
      · push Not at h_lt1
        by_cases h_leR : x ≤ R
        · have hw_eq : w x = (x - ν₂) * Real.log (x - ν₂) :=
            Set.indicator_of_mem (mem_Icc.mpr ⟨h_lt1, h_leR⟩) _
          set v : ℝ := x - ν₂; have hv1 : 1 ≤ v := by dsimp [v]; linarith
          have hvR : v ≤ R := by dsimp [v]; linarith
          have hv0 : 0 < v := zero_lt_one.trans_le hv1
          set t : ℝ := (2 - p) * Real.log v
          have ht_nn : 0 ≤ t := mul_nonneg h2p_pos.le (Real.log_nonneg hv1)
          have hexp : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t] :
              t ≤ Real.exp t - 1) (Real.exp_pos (-t)).le
            rwa [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
          have h_v_eq : v - v ^ (p - 1) = v * (1 - Real.exp (-t)) := by
            have hrp : v ^ (p - 1) = v * Real.exp (-t) := by
              rw [Real.rpow_def_of_pos hv0, show Real.log v * (p - 1) = Real.log v + -t by
                dsimp [t]; ring, Real.exp_add, Real.exp_log hv0]
            rw [hrp]; ring
          have h_expt : R ^ (-(2 - p)) ≤ Real.exp (-t) := by
            rw [Real.rpow_def_of_pos (zero_lt_one.trans h1_lt_R), Real.exp_le_exp]
            have hlog_le := mul_le_mul_of_nonneg_left (Real.log_le_log hv0 hvR) h2p_pos.le
            dsimp [t]; linarith
          have hΔ_eq : Δ x = v - v ^ (p - 1) := by
            dsimp [Δ, v]; rw [max_eq_right (by linarith : ν₂ - x ≤ 0),
              Real.zero_rpow (sub_pos.mpr hp1).ne', sub_zero, zero_add, max_eq_left hv0.le]
          have hlow_R : ((2 - p) / 2) * (v * Real.log v) ≤ Δ x := by
            rw [hΔ_eq, h_v_eq]
            calc ((2 - p) / 2) * (v * Real.log v) = (v * t) * (1 / 2) := by dsimp [t]; ring
              _ ≤ (v * t) * Real.exp (-t) := mul_le_mul_of_nonneg_left (hRp.trans h_expt)
                  (mul_nonneg hv0.le ht_nn)
              _ ≤ v * (1 - Real.exp (-t)) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp hv0.le
          rw [hw_eq]; dsimp [v] at hlow_R
          nlinarith [mul_nonneg h2p_pos.le (by positivity : 0 ≤ ν₂ ^ 2 + 2)]
        · push Not at h_leR
          have hw0 : w x = 0 := Set.indicator_of_notMem (fun hx ↦ by linarith [hx.2]) _
          have hv1 : 1 ≤ x - ν₂ := by linarith
          have hΔ_nn : 0 ≤ Δ x := by
            dsimp [Δ]; rw [max_eq_right (by linarith : ν₂ - x ≤ 0),
              Real.zero_rpow (sub_pos.mpr hp1).ne', sub_zero, zero_add,
              max_eq_left (by linarith : 0 ≤ x - ν₂)]
            exact sub_nonneg.mpr (Real.rpow_le_self_of_one_le hv1 (by linarith))
          rw [hw0]; nlinarith [mul_nonneg h2p_pos.le (by positivity : 0 ≤ ν₂ ^ 2 + 2)]
  have h_int := integral_mono_ae ((hi_w.const_mul ((2 - p) / 2)).sub (integrable_const _))
    hΔ_int h_ae
  dsimp only [Pi.sub_apply] at h_int
  rw [integral_sub (hi_w.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul,
    show ∫ x, w x ∂μ = ∫ x in Icc (ν₂ + 1) R, (x - ν₂) * Real.log (x - ν₂) ∂μ from
      integral_indicator measurableSet_Icc] at h_int
  have h_total : (2 - p) * (|B| + 1) ≤ pMeanBalance μ p ν₂ := by
    have h1 := mul_le_mul_of_nonneg_left hI_tail (by linarith : 0 ≤ (2 - p) / 2)
    rw [hbal_eq]; linarith
  have hlt_B : B * (2 - p) < pMeanBalance μ p ν₂ := by
    have h1 : B < |B| + 1 := lt_of_le_of_lt (le_abs_self B) (lt_add_one _)
    nlinarith
  exact ((lt_div_iff₀ h2p_pos).mpr hlt_B).le

/-- Left-hand difference quotient blow-up of $p \mapsto \nu_p$ at $p = 2$:
$(\nu_2 - \nu_p) / (2 - p) \to +\infty$ as $p \to 2^-$ for $\mu = \mathrm{endpointLogMeasure}$. -/
theorem tendsto_pMean_endpointLogMeasure_slope :
    Tendsto (fun p : ℝ ↦
        (pMean endpointLogMeasure 2 - pMean endpointLogMeasure p) / (2 - p))
      (𝓝[<] 2) atTop := by
  have : IsProbabilityMeasure endpointLogMeasure := isProbabilityMeasure_endpointLogMeasure
  obtain ⟨K, hK_pos, hK⟩ := endpointLogMeasure_pMeanBalance_lipschitz
  have hlim_div : Tendsto (fun p : ℝ ↦
      pMeanBalance endpointLogMeasure p (pMean endpointLogMeasure 2) / (2 - p) / K)
      (𝓝[<] 2) atTop :=
    tendsto_pMeanBalance_endpointLogMeasure_div.atTop_div_const hK_pos
  refine tendsto_atTop_mono' _ ?_ hlim_div
  have hev_pos :=
    tendsto_pMeanBalance_endpointLogMeasure_div.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hev_pos, Ioo_mem_nhdsLT (by norm_num : (3 / 2 : ℝ) < 2)] with p hpos ⟨hp32, hp2⟩
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  have hbal_pos : 0 < pMeanBalance endpointLogMeasure p (pMean endpointLogMeasure 2) := by
    by_contra hle; push Not at hle
    exact absurd ((div_nonpos_of_nonpos_of_nonneg hle h2p_pos.le).trans_lt hpos) (lt_irrefl _)
  have hp_dom : p ∈ pMeanDomain endpointLogMeasure := by
    rw [pMeanDomain_endpointLogMeasure]; exact ⟨by linarith, hp2.le⟩
  have hp1 : 1 < p := by linarith
  have hlt_ν : pMean endpointLogMeasure p < pMean endpointLogMeasure 2 :=
    (pMean_lt_iff hp1 hp_dom).mpr hbal_pos
  have hlip := hK p ⟨hp32, hp2⟩ (pMean endpointLogMeasure p)
  rw [pMeanBalance_pMean hp1 hp_dom, sub_zero, abs_of_pos hbal_pos,
    abs_of_pos (sub_pos.mpr hlt_ν)] at hlip
  calc pMeanBalance endpointLogMeasure p (pMean endpointLogMeasure 2) / (2 - p) / K
      = (pMeanBalance endpointLogMeasure p (pMean endpointLogMeasure 2) / K) / (2 - p) := by ring
    _ ≤ (pMean endpointLogMeasure 2 - pMean endpointLogMeasure p) / (2 - p) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ hK_pos).mpr (by linarith)) h2p_pos.le

/-- Failure of differentiability at the upper endpoint $2 \in \mathcal{D}_\mu \cap (1, \infty)$ for
`endpointLogMeasure`: $p \mapsto \nu_p(\mu)$ is not differentiable within
$\mathcal{D}_\mu \cap (1, \infty)$ at $p = 2$. -/
theorem not_differentiableWithinAt_pMean_endpointLogMeasure_two :
    ¬ DifferentiableWithinAt ℝ (pMean endpointLogMeasure)
      (pMeanDomain endpointLogMeasure ∩ Ioi 1) 2 := by
  intro hdiff
  have hhas := hdiff.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hhas
  have hle : 𝓝[<] (2 : ℝ) ≤ 𝓝[(pMeanDomain endpointLogMeasure ∩ Ioi 1) \ {2}] 2 := by
    rw [nhdsWithin_le_iff]
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)) fun p hp ↦ ?_
    simp only [Set.mem_sdiff, mem_inter_iff, pMeanDomain_endpointLogMeasure, mem_Icc, mem_Ioi,
      mem_singleton_iff]
    exact ⟨⟨⟨hp.1.le, hp.2.le⟩, hp.1⟩, hp.2.ne⟩
  have hlim : Tendsto (fun p : ℝ ↦
      (pMean endpointLogMeasure 2 - pMean endpointLogMeasure p) / (2 - p)) (𝓝[<] 2)
      (𝓝 (derivWithin (pMean endpointLogMeasure) (pMeanDomain endpointLogMeasure ∩ Ioi 1) 2)) := by
    refine (hhas.mono_left hle).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp2 : p < 2)
    rw [slope_def_field]
    have hne : 2 - p ≠ 0 := (sub_pos.mpr hp2).ne'
    have hne' : p - 2 ≠ 0 := (sub_neg.mpr hp2).ne
    field_simp [hne, hne']; ring
  exact not_tendsto_atTop_of_tendsto_nhds hlim tendsto_pMean_endpointLogMeasure_slope

/-- Failure of $C^1$ regularity on $\mathcal{D}_\mu \cap (1, \infty)$ for `endpointLogMeasure`:
$p \mapsto \nu_p(\mathrm{endpointLogMeasure})$ is not `ContDiffOn ℝ 1` on
$\mathcal{D}_\mu \cap (1, \infty)$. -/
theorem not_contDiffOn_pMean_endpointLogMeasure :
    ¬ ContDiffOn ℝ 1 (pMean endpointLogMeasure) (pMeanDomain endpointLogMeasure ∩ Ioi 1) := by
  intro hc1
  have h2_mem : (2 : ℝ) ∈ pMeanDomain endpointLogMeasure ∩ Ioi 1 := by
    rw [pMeanDomain_endpointLogMeasure]; exact ⟨by norm_num, by norm_num⟩
  exact not_differentiableWithinAt_pMean_endpointLogMeasure_two
    (hc1.differentiableOn one_ne_zero 2 h2_mem)

/-! ### 4. Erratum 4: Cleared-denominator quadratic in Theorem 2.11 proof -/

/-- Exact cleared-denominator polynomial identity for the Lévy log-ratio derivative: clearing
denominators in $R'_p(x) = 0$ yields $2\bigl(-(3\nu + 1)x^2 + \nu^2(3\nu - 1)\bigr)$. -/
theorem levyProof_LHS_eq (ν x : ℝ) :
    3 * (ν - x) * (ν + x) ^ 2 + 3 * (ν + x) * (ν - x) ^ 2 - (ν + x) ^ 2 - (ν - x) ^ 2 =
      2 * (-(3 * ν + 1) * x ^ 2 + ν ^ 2 * (3 * ν - 1)) := by
  ring

/-- Counterexample witness at $\nu = 1, x = 1/2$ showing $(3\nu + 2)x^2 + \nu^2(3\nu - 2)$ is
strictly positive for all $\nu > 2/3$ and $x \in \mathbb{R}$ and disagrees with the exact
cleared-denominator numerator. -/
theorem levyProof_paper_quadratic_pos :
    (∀ ν > (2 / 3 : ℝ), ∀ x : ℝ, 0 < (3 * ν + 2) * x ^ 2 + ν ^ 2 * (3 * ν - 2)) ∧
      (3 * ((1 : ℝ) - 1 / 2) * (1 + 1 / 2) ^ 2 +
          3 * (1 + 1 / 2) * (1 - 1 / 2) ^ 2 - (1 + 1 / 2) ^ 2 - (1 - 1 / 2) ^ 2 = 2 ∧
        (2 : ℝ) ≠ 0 ∧
        (3 * (1 : ℝ) + 2) * (1 / 2) ^ 2 + 1 ^ 2 * (3 * 1 - 2) = 9 / 4 ∧
        (0 : ℝ) < 9 / 4) := by
  refine ⟨fun ν hν x ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h1 : 0 < 3 * ν + 2 := by linarith
  have h2 : 0 < 3 * ν - 2 := by linarith
  have h3 : 0 < ν := by linarith
  nlinarith [sq_nonneg x, sq_pos_of_pos h3]

end Papers.arxiv_2209_11139

end
