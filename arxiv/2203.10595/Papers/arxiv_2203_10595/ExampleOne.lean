/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v1),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Section 2 Counterexample: Linear Utility and Square-Root Production

Formalization of Section 2 (`Proposition 1`, parts 1–3) of Hosoya (`arXiv:2203.10595v1`),
analyzing the Ramsey--Cass--Koopmans model with discount rate $\rho > 0$, linear instantaneous
utility $u(c) = c$, and square-root production $f(k) = \sqrt{k}$.

## Main declarations

* `Papers.arxiv_2203_10595.uEx1`, `Papers.arxiv_2203_10595.fEx1`:
  linear utility $u(c) = c$ and square-root production $f(k) = \sqrt{k}$, together with
  `assumptionU_uEx1` and `assumptionF_fEx1`.
* `Papers.arxiv_2203_10595.gEx1`, `Papers.arxiv_2203_10595.fEx1_le_gEx1`:
  supporting tangent line $g(k) = \rho k + \frac{1}{4\rho} \ge \sqrt{k}$ used in the upper bound
  for the value function.
* `Papers.arxiv_2203_10595.solEx1`, `Papers.arxiv_2203_10595.isClassicalHJBSolution_solEx1`:
  family of classical HJB solutions $V(k) = A e^{2\rho\sqrt{k} - 2\rho}$ for sufficiently large
  $A > 0$.
* `Papers.arxiv_2203_10595.proposition1_part1`,
  `Papers.arxiv_2203_10595.proposition1_part2`,
  `Papers.arxiv_2203_10595.proposition1_part3`,
  `Papers.arxiv_2203_10595.proposition1`:
  finiteness and concavity of $\bar{V}$, existence of infinitely many classical HJB solutions,
  and nonexistence of any concave viscosity HJB solution.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v1`, Section 2):
  `Proposition 1` (items 1–3), equations , , ,
  and .

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section Primitives

/-- Linear instantaneous utility $u(c) = c$ in Section 2. -/
@[expose] def uEx1 (c : ℝ) : EReal := (c : EReal)

/-- Definitional unfolding of `uEx1`. -/
theorem uEx1_def (c : ℝ) : uEx1 c = (c : EReal) := rfl

@[simp]
theorem uEx1_apply (c : ℝ) : uEx1 c = (c : EReal) := rfl

/-- Square-root production function $f(k) = \sqrt{k}$ in Section 2. -/
@[expose] noncomputable def fEx1 (k : ℝ) : ℝ := √k

/-- Definitional unfolding of `fEx1`. -/
theorem fEx1_def (k : ℝ) : fEx1 k = √k := rfl

@[simp]
theorem fEx1_apply (k : ℝ) : fEx1 k = √k := rfl

/-- Linear utility $u(c) = c$ satisfies Assumption U. -/
theorem assumptionU_uEx1 : AssumptionU uEx1 := by
  refine ⟨fun c _ ↦ by simp, fun c _ ↦ by simp, ?_, ?_, ?_, ?_, ?_⟩
  · exact (EReal.continuous_coe_iff.mpr continuous_id).continuousOn
  · exact (concaveOn_id (convex_Ioi (0 : ℝ)) : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun c ↦ c))
  · intro c₁ c₂ a b _ _ _ _ _
    simp only [uEx1, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_rfl
  · intro c₁ _ c₂ _ hle
    simpa [uEx1] using EReal.coe_le_coe_iff.mpr hle
  · exact (contDiff_id.contDiffOn (s := Ioi (0 : ℝ)) :
      ContDiffOn ℝ 1 (fun c : ℝ ↦ c) (Ioi (0 : ℝ)))

/-- Square-root production $f(k) = \sqrt{k}$ satisfies Assumption F. -/
theorem assumptionF_fEx1 : AssumptionF fEx1 :=
  ⟨Real.continuous_sqrt.continuousOn, Real.strictConcaveOn_sqrt.concaveOn, Real.sqrt_zero⟩

/-- Tangent upper bound $g(k) = \rho k + \frac{1}{4\rho}$ to $f(k) = \sqrt{k}$ at
$k = \frac{1}{4\rho^2}$. -/
@[expose] noncomputable def gEx1 (ρ k : ℝ) : ℝ := ρ * k + 1 / (4 * ρ)

/-- Definitional unfolding of `gEx1`. -/
theorem gEx1_def (ρ k : ℝ) : gEx1 ρ k = ρ * k + 1 / (4 * ρ) := rfl

@[simp]
theorem gEx1_apply (ρ k : ℝ) : gEx1 ρ k = ρ * k + 1 / (4 * ρ) := rfl

/-- Tangent line inequality $\sqrt{k} \le \rho k + \frac{1}{4\rho}$ for $\rho > 0$ and
$k \ge 0$. -/
theorem fEx1_le_gEx1 {ρ : ℝ} (hρ : 0 < ρ) {k : ℝ} (hk : 0 ≤ k) : fEx1 k ≤ gEx1 ρ k := by
  have hsq : 0 ≤ (√k - 1 / (2 * ρ)) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ ρ * (√k - 1 / (2 * ρ)) ^ 2 := mul_nonneg hρ.le hsq
  have hcalc : ρ * (√k - 1 / (2 * ρ)) ^ 2 = ρ * k + 1 / (4 * ρ) - √k := by
    have hρne : ρ ≠ 0 := hρ.ne'
    have hsqk : √k ^ 2 = k := Real.sq_sqrt hk
    calc ρ * (√k - 1 / (2 * ρ)) ^ 2
        = ρ * √k ^ 2 + 1 / (4 * ρ) - √k := by field_simp [hρne]; ring
      _ = ρ * k + 1 / (4 * ρ) - √k := by rw [hsqk]
  simp only [fEx1, gEx1]
  linarith

end Primitives

section PartOneHelpers

private lemma coe_eq_coe_ennreal_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (x : EReal) = (ENNReal.ofReal x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

private lemma integrableOn_exp_mul {ρ T : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ Real.exp (-ρ * t) * g t) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine (hg.norm.mul_const (max M 0)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

private lemma locallyIntegrableOn_const_mul {f : ℝ → ℝ} {s : Set ℝ}
    (hf : LocallyIntegrableOn f s) (c : ℝ) :
    LocallyIntegrableOn (fun t ↦ c * f t) s := by
  intro x hx
  obtain ⟨U, hU, hInt⟩ := hf x hx
  exact ⟨U, hU, hInt.const_mul c⟩

private lemma locallyIntegrableOn_congr_fun {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : LocallyIntegrableOn f s) (hfg : EqOn f g s) :
    LocallyIntegrableOn g s := by
  intro x hx
  obtain ⟨U, hU, hInt⟩ := hf x hx
  obtain ⟨V, hV_open, hxV, hVs⟩ := mem_nhdsWithin.mp hU
  refine ⟨V ∩ s, inter_mem (nhdsWithin_le_nhds (hV_open.mem_nhds hxV)) self_mem_nhdsWithin, ?_⟩
  exact (hInt.mono_set hVs).congr_fun (fun _ hy ↦ hfg hy.2) (hV_open.measurableSet.inter hs)

private lemma measurable_real_of_measurable_coe {c : ℝ → ℝ}
    (hc : Measurable (fun t : ℝ ↦ (c t : EReal))) : Measurable c := by
  refine measurable_of_Ioi fun r ↦ ?_
  have hpre : c ⁻¹' Ioi r = (fun t ↦ (c t : EReal)) ⁻¹' Ioi (r : EReal) := by
    ext t; simp [EReal.coe_lt_coe_iff]
  rw [hpre]
  exact hc measurableSet_Ioi

private lemma measurable_ite_Ici_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Measurable (fun t : ℝ ↦ if 0 ≤ t then f t else 0) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsub : (fun t : ℝ ↦ if 0 ≤ t then f t else 0) ⁻¹' U =
      (Subtype.val '' (((Ici (0 : ℝ)).domRestrict f) ⁻¹' U)) ∪
        (if (0 : ℝ) ∈ U then (Ici (0 : ℝ))ᶜ else ∅) := by
    ext t
    by_cases ht : (0 : ℝ) ≤ t
    · simp only [mem_preimage, ht, ↓reduceIte, mem_union, mem_image, Subtype.exists, mem_Ici,
        exists_and_right, exists_eq_right, Set.domRestrict_apply]
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [ht, h0]
    · simp only [mem_preimage, ht, ↓reduceIte, mem_union, mem_image, Subtype.exists, mem_Ici,
        exists_and_right, exists_eq_right]
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0, not_le.mp ht]
  rw [hsub]
  refine MeasurableSet.union ?_ ?_
  · exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).isOpen_preimage U hU).measurableSet
  · by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0]

private lemma isAdmissible_zero_cons {ρ k : ℝ} (hk : 0 < k) :
    ∃ k₀ c₀ : ℝ → ℝ, IsAdmissible ρ uEx1 fEx1 k k₀ c₀ ∧ discountedUtility ρ uEx1 c₀ = 0 := by
  let k₀ : ℝ → ℝ := fun t ↦ (√k + t / 2) ^ 2
  let c₀ : ℝ → ℝ := fun _ ↦ 0
  have hk₀_cd : ContDiff ℝ 1 k₀ := (contDiff_const.add (contDiff_id.div_const 2)).pow 2
  have hk₀_ac : ∀ T > 0, AbsolutelyContinuousOnInterval k₀ 0 T := by
    intro T hT
    obtain ⟨K, hK⟩ := hk₀_cd.contDiffOn.exists_lipschitzOnWith
      (by decide) (convex_Icc 0 T) isCompact_Icc
    exact (uIcc_of_le hT.le ▸ hK).absolutelyContinuousOnInterval
  have hint_def : IntegralDefined ρ uEx1 c₀ :=
    integralDefined_of_nonneg (measurable_const (a := (0 : EReal))) fun _ _ ↦ by simp [c₀]
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt k₀ (fEx1 (k₀ t) - c₀ t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < √k + t / 2 := by
      have hsqrt : 0 < √k := Real.sqrt_pos.mpr hk
      have ht0 : 0 < t := mem_Ioi.mp ht
      linarith
    have hd_inner : HasDerivAt (fun s : ℝ ↦ √k + s / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_add (√k)
    have hval : 2 * (√k + t / 2) ^ 1 * (1 / 2) = fEx1 (k₀ t) - c₀ t := by
      simp only [k₀, fEx1, c₀, pow_one, Real.sqrt_sq hpos.le]; ring
    exact (hd_inner.pow 2).congr_deriv hval
  have hutil : discountedUtility ρ uEx1 c₀ = 0 := by
    rw [discountedUtility_eq_pos_of_nonneg fun _ _ ↦ by simp [c₀], posDiscountedIntegral_def]
    simp [c₀]
  refine ⟨k₀, c₀, ⟨fun _ _ ↦ sq_nonneg _, fun _ _ ↦ le_rfl, hk₀_ac,
    locallyIntegrableOn_const 0, hint_def, hderiv, by simp [k₀, Real.sq_sqrt hk.le]⟩, hutil⟩

private lemma intervalIntegral_exp_discounted_le {ρ k T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    {k₁ c : ℝ → ℝ} (hadm : IsAdmissible ρ uEx1 fEx1 k k₁ c) :
    (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * c t) ≤ k + 1 / (4 * ρ ^ 2) := by
  have hk_nn : 0 ≤ k := hadm.2.2.2.2.2.2 ▸ hadm.1 0 le_rfl
  let cTilde : ℝ → ℝ := fun t ↦ c t + (gEx1 ρ (k₁ t) - fEx1 (k₁ t))
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * (k₁ t - k)
  have hk₁_ac : AbsolutelyContinuousOnInterval k₁ 0 T := hadm.2.2.1 T hT
  have hk₁_cont : ContinuousOn k₁ (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hk₁_ac.continuousOn
  have hc_int : IntegrableOn c (Icc 0 T) :=
    (hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hct_int : IntegrableOn cTilde (Icc 0 T) :=
    hc_int.add ((((continuous_const.mul continuous_id).add continuous_const).continuousOn.comp
      hk₁_cont (fun _ _ ↦ mem_univ _)).integrableOn_Icc.sub
      (assumptionF_fEx1.1.comp hk₁_cont (fun t ht ↦ hadm.1 t ht.1)).integrableOn_Icc)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T := by
    have hexp_cd : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-ρ * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    obtain ⟨K, hK⟩ := hexp_cd.contDiffOn.exists_lipschitzOnWith
      (n := 1) (by decide) (convex_Icc 0 T) isCompact_Icc
    exact (uIcc_of_le hT.le ▸ hK).absolutelyContinuousOnInterval.mul
      (hk₁_ac.sub (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
  let rhs : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * (ρ * k + 1 / (4 * ρ) - cTilde t)
  have hrhs_int : IntegrableOn rhs (Icc 0 T) :=
    integrableOn_exp_mul ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hct_int)
  have hinv : ρ * (1 / (4 * ρ ^ 2)) = 1 / (4 * ρ) := by
    have hρne : ρ ≠ 0 := hρ.ne'
    field_simp [hρne]
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Φ (rhs t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hadm.2.2.2.2.2.1, hne0] with
      t hdk ht0 ht
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (-ρ * Real.exp (-ρ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ρ)).exp
    refine (hd_exp.mul ((hdk (lt_of_le_of_ne ht.1 ht0.symm)).sub_const _)).congr_deriv ?_
    simp only [rhs, cTilde, gEx1, fEx1]; ring
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT.le hrhs_int).mp ⟨hΦ_ac, hae_deriv⟩ T (right_mem_Icc.mpr hT.le)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hadm.2.2.2.2.2.2]
  have hΦT_ge : -Real.exp (-ρ * T) * k ≤ Φ T := by
    dsimp [Φ]; have hkT : 0 ≤ k₁ T := hadm.1 T hT.le; nlinarith [Real.exp_nonneg (-ρ * T)]
  have hconst_i : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-ρ * t) * (ρ * k + 1 / (4 * ρ)))
      volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  have hint_const : (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (ρ * k + 1 / (4 * ρ))) =
      (1 - Real.exp (-ρ * T)) * (k + 1 / (4 * ρ ^ 2)) := by
    let Ψ : ℝ → ℝ := fun t ↦ -Real.exp (-ρ * t) * (k + 1 / (4 * ρ ^ 2))
    have hΨ_deriv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt Ψ (Real.exp (-ρ * t) * (ρ * k + 1 / (4 * ρ))) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (-ρ * Real.exp (-ρ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ρ)).exp
      exact (hd.neg.mul_const _).congr_deriv (by linear_combination Real.exp (-ρ * t) * hinv)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hconst_i]
    dsimp [Ψ]; simp only [mul_zero, Real.exp_zero]; ring
  have hct_i : IntervalIntegrable (fun t ↦ Real.exp (-ρ * t) * cTilde t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_exp_mul hct_int)
  have hc_i : IntervalIntegrable (fun t ↦ Real.exp (-ρ * t) * c t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_exp_mul hc_int)
  have hsub_eq : (∫ t in (0 : ℝ)..T, rhs t) =
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (ρ * k + 1 / (4 * ρ))) -
        ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * cTilde t := by
    have hfun : rhs = fun t ↦ Real.exp (-ρ * t) * (ρ * k + 1 / (4 * ρ)) -
        Real.exp (-ρ * t) * cTilde t := by ext t; dsimp [rhs]; ring
    rw [hfun]
    exact intervalIntegral.integral_sub hconst_i hct_i
  rw [hsub_eq, hΦ0, hint_const] at hftc
  have hct_le : (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * cTilde t) ≤ k + 1 / (4 * ρ ^ 2) := by
    have hpos_ub : 0 ≤ Real.exp (-ρ * T) * (1 / (4 * ρ ^ 2)) := by positivity
    linarith [hftc, hΦT_ge]
  have hc_le_ct : (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * c t) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * cTilde t := by
    refine intervalIntegral.integral_mono_on hT.le hc_i hct_i fun t ht ↦ ?_
    have hfg := fEx1_le_gEx1 hρ (hadm.1 t ht.1)
    simp only [fEx1, gEx1] at hfg
    exact mul_le_mul_of_nonneg_left (by dsimp [cTilde]; linarith) (Real.exp_nonneg _)
  exact hc_le_ct.trans hct_le

private lemma discountedUtility_le_bound {ρ k : ℝ} (hρ : 0 < ρ)
    {k₁ c : ℝ → ℝ} (hadm : IsAdmissible ρ uEx1 fEx1 k k₁ c) :
    discountedUtility ρ uEx1 c ≤ ((k + 1 / (4 * ρ ^ 2) : ℝ) : EReal) := by
  have hk_nn : 0 ≤ k := hadm.2.2.2.2.2.2 ▸ hadm.1 0 le_rfl
  rw [discountedUtility_eq_pos_of_nonneg fun t ht ↦ by simp [hadm.2.1 t (le_of_lt ht)]]
  suffices hpos : posDiscountedIntegral ρ uEx1 c ≤ ENNReal.ofReal (k + 1 / (4 * ρ ^ 2)) by
    calc (posDiscountedIntegral ρ uEx1 c : EReal)
        ≤ (ENNReal.ofReal (k + 1 / (4 * ρ ^ 2)) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos
      _ = ((k + 1 / (4 * ρ ^ 2) : ℝ) : EReal) :=
          (coe_eq_coe_ennreal_ofReal (by positivity)).symm
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t) * c t)
  have hpos_eq : posDiscountedIntegral ρ uEx1 c = ∫⁻ t in Ioi (0 : ℝ), g t := by
    rw [posDiscountedIntegral_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    change ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (c t) = g t
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hpos_eq, ← lintegral_indicator measurableSet_Ioi]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (0 : ℝ) (n + 1 : ℝ)).indicator g
  have hc_meas : Measurable c := measurable_real_of_measurable_coe hadm.2.2.2.2.1.1
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul hc_meas)
  have hF_mono : Monotone F := fun m n hmn t ↦
    Set.indicator_le_indicator_of_subset
      (Ioc_subset_Ioc_right
        (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1))
      (fun _ ↦ zero_le) t
  have hF_sup : ∀ t : ℝ, (⨆ n : ℕ, F n t) = (Ioi (0 : ℝ)).indicator g t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      rw [Set.indicator_of_mem ht]
      refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ t) ?_
      have hmem : t ∈ Ioc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
      exact le_iSup_of_le n (by simp [F, hmem])
    · have hnot : ∀ n : ℕ, t ∉ Ioc (0 : ℝ) ((n : ℝ) + 1) := fun n h ↦ ht h.1
      simp [F, ht, hnot]
  simp_rw [← hF_sup]
  rw [lintegral_iSup (fun n ↦ hg_meas.indicator measurableSet_Ioc) hF_mono]
  refine iSup_le fun n ↦ ?_
  rw [lintegral_indicator measurableSet_Ioc]
  have hT : (0 : ℝ) < n + 1 := by positivity
  have hc_int : IntegrableOn c (Icc 0 (n + 1 : ℝ)) :=
    (hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hprod_int : IntegrableOn (fun t ↦ Real.exp (-ρ * t) * c t) (Ioc 0 (n + 1 : ℝ)) :=
    (integrableOn_exp_mul hc_int).mono_set Ioc_subset_Icc_self
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) (n + 1 : ℝ)))]
      fun t ↦ Real.exp (-ρ * t) * c t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.exp_nonneg _) (hadm.2.1 t ht.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hnonneg,
    ← intervalIntegral.integral_of_le hT.le]
  exact ENNReal.ofReal_le_ofReal (intervalIntegral_exp_discounted_le hρ hT hadm)

private lemma valueFunction_exists_real {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k) :
    0 ≤ valueFunction ρ uEx1 fEx1 k ∧
      valueFunction ρ uEx1 fEx1 k ≤ ((k + 1 / (4 * ρ ^ 2) : ℝ) : EReal) ∧
      ∃ v : ℝ, valueFunction ρ uEx1 fEx1 k = (v : EReal) ∧
        valueFunctionReal ρ uEx1 fEx1 k = v ∧ 0 ≤ v ∧ v ≤ k + 1 / (4 * ρ ^ 2) := by
  obtain ⟨k₀, c₀, hadm₀, hutil₀⟩ := isAdmissible_zero_cons (ρ := ρ) hk
  have hlo : 0 ≤ valueFunction ρ uEx1 fEx1 k := hutil₀ ▸ le_sSup ⟨k₀, c₀, hadm₀, rfl⟩
  have hhi : valueFunction ρ uEx1 fEx1 k ≤ ((k + 1 / (4 * ρ ^ 2) : ℝ) : EReal) := by
    refine sSup_le ?_; rintro _ ⟨k₁, c₁, hadm₁, rfl⟩; exact discountedUtility_le_bound hρ hadm₁
  cases hv : valueFunction ρ uEx1 fEx1 k with
  | bot => rw [hv] at hlo; simp at hlo
  | top =>
    rw [hv] at hhi
    exact absurd hhi (not_le_of_gt (EReal.coe_lt_top _))
  | coe v =>
    rw [hv] at hlo hhi
    exact ⟨by simp [hlo], hhi, v, rfl, by rw [valueFunctionReal_def, hv]; rfl,
      EReal.coe_nonneg.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩

private lemma continuousOn_Ici_of_ac {x : ℝ → ℝ}
    (hx : ∀ T > 0, AbsolutelyContinuousOnInterval x 0 T) :
    ContinuousOn x (Ici 0) := by
  intro t ht
  have hT : (0 : ℝ) < t + 1 := by linarith [mem_Ici.mp ht]
  have hacc : ContinuousOn x (Icc 0 (t + 1)) := by
    simpa only [uIcc_of_le hT.le] using (hx (t + 1) hT).continuousOn
  refine (hacc t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < t + 1))] with s hs0 hs1
  exact ⟨hs0, hs1.le⟩

private lemma convex_comb_admissible {ρ k₀ k₁ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {x₀ c₀ x₁ c₁ : ℝ → ℝ}
    (hadm₀ : IsAdmissible ρ uEx1 fEx1 k₀ x₀ c₀)
    (hadm₁ : IsAdmissible ρ uEx1 fEx1 k₁ x₁ c₁) :
    let xs : ℝ → ℝ := fun t ↦ a * x₀ t + b * x₁ t
    let cs : ℝ → ℝ := fun t ↦
      if 0 ≤ t then a * c₀ t + b * c₁ t + (√(xs t) - a * √(x₀ t) - b * √(x₁ t)) else 0
    IsAdmissible ρ uEx1 fEx1 (a * k₀ + b * k₁) xs cs ∧
      ((a : EReal) * discountedUtility ρ uEx1 c₀ + (b : EReal) * discountedUtility ρ uEx1 c₁ ≤
        discountedUtility ρ uEx1 cs) := by
  intro xs cs
  have hconc_pt : ∀ t ≥ 0, 0 ≤ √(xs t) - a * √(x₀ t) - b * √(x₁ t) := fun t ht ↦ by
    have h := Real.strictConcaveOn_sqrt.concaveOn.2 (hadm₀.1 t ht) (hadm₁.1 t ht) ha hb hab
    simp only [smul_eq_mul] at h
    dsimp [xs]; linarith
  have hcs_nn : ∀ t ≥ 0, 0 ≤ cs t := fun t ht ↦ by
    simp only [cs, ht, ↓reduceIte]
    exact add_nonneg (add_nonneg (mul_nonneg ha (hadm₀.2.1 t ht)) (mul_nonneg hb (hadm₁.2.1 t ht)))
      (hconc_pt t ht)
  have hxs_ac : ∀ T > 0, AbsolutelyContinuousOnInterval xs 0 T := fun T hT ↦
    ((hadm₀.2.2.1 T hT).const_mul a).add ((hadm₁.2.2.1 T hT).const_mul b)
  have hrem_cont : ContinuousOn (fun t ↦ √(xs t) - a * √(x₀ t) - b * √(x₁ t)) (Ici 0) :=
    ((Real.continuous_sqrt.comp_continuousOn (continuousOn_Ici_of_ac hxs_ac)).sub
      (continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_Ici_of_ac hadm₀.2.2.1)))).sub
      (continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_Ici_of_ac hadm₁.2.2.1)))
  have hcs_loc : LocallyIntegrableOn cs (Ici 0) :=
    locallyIntegrableOn_congr_fun measurableSet_Ici
      ((LocallyIntegrableOn.add (locallyIntegrableOn_const_mul hadm₀.2.2.2.1 a)
        (locallyIntegrableOn_const_mul hadm₁.2.2.2.1 b)).add
        (hrem_cont.locallyIntegrableOn measurableSet_Ici))
      (fun _ (ht : _ ∈ Ici (0 : ℝ)) ↦ by simp only [cs, mem_Ici.mp ht, ↓reduceIte]; rfl)
  have hc₀_meas : Measurable c₀ := measurable_real_of_measurable_coe hadm₀.2.2.2.2.1.1
  have hc₁_meas : Measurable c₁ := measurable_real_of_measurable_coe hadm₁.2.2.2.2.1.1
  have hrem_meas : Measurable (fun t ↦ if 0 ≤ t then √(xs t) - a * √(x₀ t) - b * √(x₁ t) else 0) :=
    measurable_ite_Ici_zero hrem_cont
  have hcs_meas : Measurable cs := by
    have heq : cs = fun t ↦ (if 0 ≤ t then a * c₀ t + b * c₁ t else 0) +
        (if 0 ≤ t then √(xs t) - a * √(x₀ t) - b * √(x₁ t) else 0) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [cs, ht]
    rw [heq]
    exact (((measurable_const.mul hc₀_meas).add (measurable_const.mul hc₁_meas)).ite
      measurableSet_Ici measurable_const).add hrem_meas
  have hint_def : IntegralDefined ρ uEx1 cs :=
    integralDefined_of_nonneg
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp hcs_meas)
      fun t ht ↦ by simp [hcs_nn t (le_of_lt ht)]
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt xs (fEx1 (xs t) - cs t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hadm₀.2.2.2.2.2.1,
      hadm₁.2.2.2.2.2.1] with t ht hd₀ hd₁
    refine ((hd₀.const_mul a).add (hd₁.const_mul b)).congr_deriv ?_
    simp only [cs, fEx1, le_of_lt ht, ↓reduceIte]; ring
  have hutil_ge : (a : EReal) * discountedUtility ρ uEx1 c₀ +
      (b : EReal) * discountedUtility ρ uEx1 c₁ ≤ discountedUtility ρ uEx1 cs := by
    rw [discountedUtility_eq_pos_of_nonneg fun t ht ↦ by simp [hadm₀.2.1 t (le_of_lt ht)],
      discountedUtility_eq_pos_of_nonneg fun t ht ↦ by simp [hadm₁.2.1 t (le_of_lt ht)],
      discountedUtility_eq_pos_of_nonneg fun t ht ↦ by simp [hcs_nn t (le_of_lt ht)]]
    have hexp_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * t))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    have hm₀ : Measurable (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)) * (uEx1 (c₀ t)).toENNReal) :=
      hexp_meas.mul (ENNReal.measurable_ofReal.comp hc₀_meas)
    have hm₁ : Measurable (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)) * (uEx1 (c₁ t)).toENNReal) :=
      hexp_meas.mul (ENNReal.measurable_ofReal.comp hc₁_meas)
    have hpos_le : ENNReal.ofReal a * posDiscountedIntegral ρ uEx1 c₀ +
        ENNReal.ofReal b * posDiscountedIntegral ρ uEx1 c₁ ≤ posDiscountedIntegral ρ uEx1 cs := by
      simp only [posDiscountedIntegral_def]
      rw [← lintegral_const_mul _ hm₀, ← lintegral_const_mul _ hm₁,
        ← lintegral_add_left (hm₀.const_mul _)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 := hadm₀.2.1 t (le_of_lt ht)
      have h1 := hadm₁.2.1 t (le_of_lt ht)
      have hrem := hconc_pt t (le_of_lt ht)
      simp only [cs, le_of_lt ht, ↓reduceIte]
      change ENNReal.ofReal a * (ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (c₀ t)) +
          ENNReal.ofReal b * (ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (c₁ t)) ≤
        ENNReal.ofReal (Real.exp (-ρ * t)) *
          ENNReal.ofReal (a * c₀ t + b * c₁ t + (√(xs t) - a * √(x₀ t) - b * √(x₁ t)))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_nonneg (-ρ * t)])
    rw [coe_eq_coe_ennreal_ofReal ha, coe_eq_coe_ennreal_ofReal hb,
      ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos_le
  exact ⟨⟨fun t ht ↦ add_nonneg (mul_nonneg ha (hadm₀.1 t ht)) (mul_nonneg hb (hadm₁.1 t ht)),
    hcs_nn, hxs_ac, hcs_loc, hint_def, hderiv,
    by simp [xs, hadm₀.2.2.2.2.2.2, hadm₁.2.2.2.2.2.2]⟩, hutil_ge⟩

end PartOneHelpers

section PartOne

/-- **Proposition 1, Part 1 (Section 2).**
For $\rho > 0$, $u(c) = c$, and $f(k) = \sqrt{k}$, the value function $\bar{V}$ satisfies
$0 \le \bar{V}(k) \le k + \frac{1}{4\rho^2}$ for all $k > 0$ (hence is finite) and is concave
on $\mathbb{R}_{++}$. -/
theorem proposition1_part1 {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ k > 0, 0 ≤ valueFunction ρ uEx1 fEx1 k ∧
      valueFunction ρ uEx1 fEx1 k ≤ ((k + 1 / (4 * ρ ^ 2) : ℝ) : EReal) ∧
      ∃ v : ℝ, valueFunction ρ uEx1 fEx1 k = (v : EReal) ∧
        0 ≤ valueFunctionReal ρ uEx1 fEx1 k ∧
        valueFunctionReal ρ uEx1 fEx1 k ≤ k + 1 / (4 * ρ ^ 2)) ∧
    ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ uEx1 fEx1) := by
  refine ⟨fun k hk ↦ ?_, ⟨convex_Ioi 0, fun k₀ hk₀ k₁ hk₁ a b ha hb hab ↦ ?_⟩⟩
  · obtain ⟨hlo, hhi, v, hv_eq, hv_real, hv0, hv_ub⟩ := valueFunction_exists_real hρ hk
    exact ⟨hlo, hhi, v, hv_eq, hv_real ▸ hv0, hv_real ▸ hv_ub⟩
  · simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hks : 0 < a * k₀ + b * k₁ := add_pos (mul_pos ha_pos hk₀) (mul_pos hb_pos hk₁)
    obtain ⟨_, _, v₀, hv₀_eq, hv₀_real, _, _⟩ := valueFunction_exists_real hρ hk₀
    obtain ⟨_, _, v₁, hv₁_eq, hv₁_real, _, _⟩ := valueFunction_exists_real hρ hk₁
    obtain ⟨_, _, vs, hvs_eq, hvs_real, _, _⟩ := valueFunction_exists_real hρ hks
    rw [hv₀_real, hv₁_real, hvs_real]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt₀ : ((v₀ - ε / (2 * a) : ℝ) : EReal) < valueFunction ρ uEx1 fEx1 k₀ := by
      rw [hv₀_eq, EReal.coe_lt_coe_iff]
      have : 0 < ε / (2 * a) := div_pos hε (by positivity); linarith
    have hlt₁ : ((v₁ - ε / (2 * b) : ℝ) : EReal) < valueFunction ρ uEx1 fEx1 k₁ := by
      rw [hv₁_eq, EReal.coe_lt_coe_iff]
      have : 0 < ε / (2 * b) := div_pos hε (by positivity); linarith
    obtain ⟨_, ⟨x₀, c₀, hadm₀, rfl⟩, hc₀_gt⟩ := lt_sSup_iff.mp hlt₀
    obtain ⟨_, ⟨x₁, c₁, hadm₁, rfl⟩, hc₁_gt⟩ := lt_sSup_iff.mp hlt₁
    obtain ⟨hadm_s, hutil_s⟩ := convex_comb_admissible ha hb hab hadm₀ hadm₁
    have hle_vs : discountedUtility ρ uEx1
        (fun t ↦ if 0 ≤ t then a * c₀ t + b * c₁ t +
          (√(a * x₀ t + b * x₁ t) - a * √(x₀ t) - b * √(x₁ t)) else 0) ≤ (vs : EReal) :=
      hvs_eq ▸ le_sSup ⟨_, _, hadm_s, rfl⟩
    have hc₀_pos := discountedUtility_eq_pos_of_nonneg (ρ := ρ) (u := uEx1) (c := c₀)
      fun t ht ↦ by simp [hadm₀.2.1 t (le_of_lt ht)]
    have hc₁_pos := discountedUtility_eq_pos_of_nonneg (ρ := ρ) (u := uEx1) (c := c₁)
      fun t ht ↦ by simp [hadm₁.2.1 t (le_of_lt ht)]
    have hle_pos₀ : ENNReal.ofReal (v₀ - ε / (2 * a)) ≤ posDiscountedIntegral ρ uEx1 c₀ := by
      rcases le_or_gt (v₀ - ε / (2 * a)) 0 with hle0 | hgt0
      · simp [ENNReal.ofReal_of_nonpos hle0]
      · rw [hc₀_pos, coe_eq_coe_ennreal_ofReal hgt0.le,
          EReal.coe_ennreal_lt_coe_ennreal_iff] at hc₀_gt
        exact hc₀_gt.le
    have hle_pos₁ : ENNReal.ofReal (v₁ - ε / (2 * b)) ≤ posDiscountedIntegral ρ uEx1 c₁ := by
      rcases le_or_gt (v₁ - ε / (2 * b)) 0 with hle0 | hgt0
      · simp [ENNReal.ofReal_of_nonpos hle0]
      · rw [hc₁_pos, coe_eq_coe_ennreal_ofReal hgt0.le,
          EReal.coe_ennreal_lt_coe_ennreal_iff] at hc₁_gt
        exact hc₁_gt.le
    have hmul₀ : ENNReal.ofReal (a * (v₀ - ε / (2 * a))) ≤
        ENNReal.ofReal a * posDiscountedIntegral ρ uEx1 c₀ := by
      rw [ENNReal.ofReal_mul ha]; gcongr
    have hmul₁ : ENNReal.ofReal (b * (v₁ - ε / (2 * b))) ≤
        ENNReal.ofReal b * posDiscountedIntegral ρ uEx1 c₁ := by
      rw [ENNReal.ofReal_mul hb]; gcongr
    have hsum_enn : ENNReal.ofReal (a * (v₀ - ε / (2 * a)) + b * (v₁ - ε / (2 * b))) ≤
        ENNReal.ofReal a * posDiscountedIntegral ρ uEx1 c₀ +
          ENNReal.ofReal b * posDiscountedIntegral ρ uEx1 c₁ :=
      (ENNReal.ofReal_add_le).trans (add_le_add hmul₀ hmul₁)
    have hcomb_lt : ((a * (v₀ - ε / (2 * a)) + b * (v₁ - ε / (2 * b)) : ℝ) : EReal) ≤
        (a : EReal) * discountedUtility ρ uEx1 c₀ +
          (b : EReal) * discountedUtility ρ uEx1 c₁ := by
      calc ((a * (v₀ - ε / (2 * a)) + b * (v₁ - ε / (2 * b)) : ℝ) : EReal)
          ≤ (ENNReal.ofReal (a * (v₀ - ε / (2 * a)) + b * (v₁ - ε / (2 * b))) : EReal) := by
            rw [EReal.coe_ennreal_ofReal]
            exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
        _ ≤ ((ENNReal.ofReal a * posDiscountedIntegral ρ uEx1 c₀ +
              ENNReal.ofReal b * posDiscountedIntegral ρ uEx1 c₁ : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_enn
        _ = (a : EReal) * discountedUtility ρ uEx1 c₀ +
              (b : EReal) * discountedUtility ρ uEx1 c₁ := by
            rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
              ← coe_eq_coe_ennreal_ofReal ha, ← coe_eq_coe_ennreal_ofReal hb,
              ← hc₀_pos, ← hc₁_pos]
    have hreal_ineq : a * (v₀ - ε / (2 * a)) + b * (v₁ - ε / (2 * b)) ≤ vs :=
      EReal.coe_le_coe_iff.mp ((hcomb_lt.trans hutil_s).trans hle_vs)
    have hcancel_a : a * (ε / (2 * a)) = ε / 2 := by field_simp [ha_pos.ne']
    have hcancel_b : b * (ε / (2 * b)) = ε / 2 := by field_simp [hb_pos.ne']
    linarith

end PartOne

section PartTwo

/-- Candidate family of classical HJB solutions $V(k) = A e^{2\rho\sqrt{k} - 2\rho}$ in
equation . -/
@[expose] noncomputable def solEx1 (ρ A k : ℝ) : ℝ :=
  A * Real.exp (2 * ρ * √k - 2 * ρ)

/-- Definitional unfolding of `solEx1`. -/
theorem solEx1_def (ρ A k : ℝ) : solEx1 ρ A k = A * Real.exp (2 * ρ * √k - 2 * ρ) := rfl

@[simp]
theorem solEx1_apply (ρ A k : ℝ) : solEx1 ρ A k = A * Real.exp (2 * ρ * √k - 2 * ρ) := rfl

/-- `solEx1 ρ A` is continuously differentiable on $(0, \infty)$. -/
theorem contDiffOn_solEx1 (ρ A : ℝ) : ContDiffOn ℝ 1 (solEx1 ρ A) (Ioi 0) :=
  contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
    ((contDiffOn_const.mul (ContDiffOn.sqrt contDiffOn_id fun _ hx ↦ ne_of_gt hx)).sub
      contDiffOn_const))

/-- Derivative formula $V'(k) = \rho V(k) / \sqrt{k}$ for $V(k) = A e^{2\rho\sqrt{k} - 2\rho}$
and $k > 0$. -/
theorem hasDerivAt_solEx1 {ρ A k : ℝ} (hk : 0 < k) :
    HasDerivAt (solEx1 ρ A) (ρ * solEx1 ρ A k / √k) k := by
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * √k)) k :=
    (Real.hasDerivAt_sqrt hk.ne').congr_deriv (by ring)
  have hd_arg : HasDerivAt (fun x : ℝ ↦ 2 * ρ * √x - 2 * ρ) (ρ / √k) k := by
    have hsqrt_ne : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    exact ((hd_sqrt.const_mul (2 * ρ)).sub_const (2 * ρ)).congr_deriv (by field_simp [hsqrt_ne])
  exact (hd_arg.exp.const_mul A).congr_deriv (by dsimp [solEx1]; ring)

/-- Derivative value of `solEx1 ρ A` at $k > 0$. -/
theorem deriv_solEx1 {ρ A k : ℝ} (hk : 0 < k) :
    deriv (solEx1 ρ A) k = ρ * solEx1 ρ A k / √k :=
  (hasDerivAt_solEx1 hk).deriv

private lemma hjbHamiltonian_eq_of_slope_ge_one {k p : ℝ} (hp : 1 ≤ p) :
    hjbHamiltonian uEx1 fEx1 k p = ((√k * p : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun c hc ↦ ?_
    simp only [uEx1, fEx1, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith
  · simpa [uEx1, fEx1] using (le_hjbHamiltonian_of_nonneg (u := uEx1) (f := fEx1)
      (k := k) (p := p) (c := 0) le_rfl)

/-- For every $A \ge \frac{e^{2\rho}}{2\rho^2}$, $V(k) = A e^{2\rho\sqrt{k} - 2\rho}$ satisfies
$V'(k) > 1$ for all $k > 0$ and is a classical solution to the HJB equation. -/
theorem isClassicalHJBSolution_solEx1 {ρ A : ℝ} (hρ : 0 < ρ)
    (hA : Real.exp (2 * ρ) / (2 * ρ ^ 2) ≤ A) :
    IsClassicalHJBSolution ρ uEx1 fEx1 (solEx1 ρ A) := by
  refine ⟨contDiffOn_solEx1 ρ A, fun k hk ↦ ?_⟩
  have hsqrt_pos : 0 < √k := Real.sqrt_pos.mpr hk
  have hexp_gt : 2 * ρ * √k < Real.exp (2 * ρ * √k) := by
    linarith [Real.add_one_le_exp (2 * ρ * √k)]
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hderiv_gt : 1 < deriv (solEx1 ρ A) k := by
    rw [deriv_solEx1 hk, solEx1_apply,
      show 2 * ρ * √k - 2 * ρ = 2 * ρ * √k + -2 * ρ by ring, Real.exp_add]
    have hmul : Real.exp (2 * ρ) ≤ A * (2 * ρ ^ 2) := (div_le_iff₀ (by positivity)).mp hA
    have h1 : 1 ≤ 2 * ρ ^ 2 * A * Real.exp (-2 * ρ) := by
      calc 1 = Real.exp (2 * ρ) * Real.exp (-2 * ρ) := by
            rw [← Real.exp_add, show 2 * ρ + -2 * ρ = 0 by ring, Real.exp_zero]
        _ ≤ (A * (2 * ρ ^ 2)) * Real.exp (-2 * ρ) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = 2 * ρ ^ 2 * A * Real.exp (-2 * ρ) := by ring
    have h2 : 2 * ρ ^ 2 * A * Real.exp (-2 * ρ) <
        ρ * (A * (Real.exp (2 * ρ * √k) * Real.exp (-2 * ρ))) / √k := by
      rw [lt_div_iff₀ hsqrt_pos]
      have hfac : 0 < ρ * A * Real.exp (-2 * ρ) := by positivity
      calc 2 * ρ ^ 2 * A * Real.exp (-2 * ρ) * √k
          = (ρ * A * Real.exp (-2 * ρ)) * (2 * ρ * √k) := by ring
        _ < (ρ * A * Real.exp (-2 * ρ)) * Real.exp (2 * ρ * √k) :=
            mul_lt_mul_of_pos_left hexp_gt hfac
        _ = ρ * (A * (Real.exp (2 * ρ * √k) * Real.exp (-2 * ρ))) := by ring
    linarith
  rw [hjbHamiltonian_eq_of_slope_ge_one hderiv_gt.le, deriv_solEx1 hk]
  have hcancel : √k * (ρ * solEx1 ρ A k / √k) = ρ * solEx1 ρ A k := by
    field_simp [hsqrt_pos.ne']
  rw [hcancel]

/-- **Proposition 1, Part 2 (Section 2).**
For $\rho > 0$, $u(c) = c$, and $f(k) = \sqrt{k}$, there are infinitely many classical solutions
to the HJB equation on $(0, \infty)$. -/
theorem proposition1_part2 {ρ : ℝ} (hρ : 0 < ρ) :
    ((Ioi (0 : ℝ)).domRestrict '' {V : ℝ → ℝ | IsClassicalHJBSolution ρ uEx1 fEx1 V}).Infinite := by
  let A₀ : ℝ := Real.exp (2 * ρ) / (2 * ρ ^ 2)
  have hsub : (fun A ↦ (Ioi (0 : ℝ)).domRestrict (solEx1 ρ A)) '' Ici A₀ ⊆
      (Ioi (0 : ℝ)).domRestrict '' {V : ℝ → ℝ | IsClassicalHJBSolution ρ uEx1 fEx1 V} := by
    rintro _ ⟨A, hA, rfl⟩; exact ⟨solEx1 ρ A, isClassicalHJBSolution_solEx1 hρ hA, rfl⟩
  have hinj : InjOn (fun A ↦ (Ioi (0 : ℝ)).domRestrict (solEx1 ρ A)) (Ici A₀) :=
    fun A₁ _ A₂ _ heq ↦ by
      simpa [solEx1, Set.domRestrict_apply] using congrFun heq ⟨1, zero_lt_one⟩
  exact ((Set.Ici_infinite A₀).image hinj).mono hsub

end PartTwo

section PartThree

private lemma concaveOn_Ioi_ae_differentiableAt {V : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioi 0) V) :
    ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)), DifferentiableAt ℝ V k := by
  have hloc : LocallyLipschitzOn (Ioi 0) V := hconc.locallyLipschitzOn isOpen_Ioi
  have hcover : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hlo, _⟩ ↦ lt_of_lt_of_le (by positivity) hlo⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt x⁻¹
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt x
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · have h1 : x⁻¹ < (max n₁ n₂ : ℕ) + 2 := by
        have : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
        linarith
      rw [div_le_iff₀ (by positivity)]
      calc 1 = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
        _ ≤ x * ((max n₁ n₂ : ℕ) + 2) := mul_le_mul_of_nonneg_left h1.le hx.le
    · have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
      linarith
  rw [hcover, ae_restrict_iUnion_iff]
  intro n
  have ha_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hab : 1 / ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  obtain ⟨K, hK⟩ := (hloc.mono fun x (hx : x ∈ Icc _ _) ↦ lt_of_lt_of_le ha_pos hx.1)
    |>.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(uIcc_of_le hab ▸ hK).absolutelyContinuousOnInterval.ae_differentiableAt]
    with x hx hmem
  exact hx (uIcc_of_le hab ▸ hmem)

private lemma deriv_ge_one_of_viscosity {ρ k : ℝ} {V : ℝ → ℝ}
    (hvisc : IsViscosityHJBSolution ρ uEx1 fEx1 V) (hk : 0 < k)
    (hdiff : DifferentiableAt ℝ V k) : 1 ≤ deriv V k := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 1 - deriv V k := sub_pos.mpr hlt
  let M : ℝ := ρ * V k + 1
  let c : ℝ := max 0 ((M - √k * deriv V k) / (1 - deriv V k))
  have hval_ge : M ≤ (√k - c) * deriv V k + c := by
    have hmul : M - √k * deriv V k ≤ c * (1 - deriv V k) :=
      (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  have hham_ge : ((M : ℝ) : EReal) ≤ hjbHamiltonian uEx1 fEx1 k (deriv V k) := by
    have hcoe : ((M : ℝ) : EReal) ≤ (((fEx1 k - c) * deriv V k : ℝ) : EReal) + uEx1 c := by
      simp only [uEx1, fEx1, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hval_ge
    exact hcoe.trans (le_hjbHamiltonian_of_nonneg (le_max_left _ _))
  rw [hvisc.hjbHamiltonian_deriv_eq_of_differentiableAt hk hdiff, EReal.coe_le_coe_iff] at hham_ge
  dsimp [M] at hham_ge
  linarith

private lemma viscosity_concave_eq_solEx1 {ρ : ℝ} {V : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) V) (hvisc : IsViscosityHJBSolution ρ uEx1 fEx1 V)
    {k : ℝ} (hk : 0 < k) : V k = solEx1 ρ (V 1) k := by
  let a : ℝ := min 1 k
  let b : ℝ := max 1 k
  have ha : 0 < a := lt_min zero_lt_one hk
  have hab : a ≤ b := min_le_max
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  obtain ⟨KV, hKV⟩ := ((hconc.locallyLipschitzOn isOpen_Ioi).mono hsub)
    |>.exists_lipschitzOnWith_of_compact isCompact_Icc
  let E : ℝ → ℝ := fun x ↦ Real.exp (-2 * ρ * √x)
  have hE_cd : ContDiffOn ℝ 1 E (Ioi 0) := Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.mul (ContDiffOn.sqrt contDiffOn_id fun _ hx ↦ ne_of_gt hx))
  obtain ⟨KE, hKE⟩ := (hE_cd.mono hsub).exists_lipschitzOnWith
    (n := 1) (by decide) (convex_Icc a b) isCompact_Icc
  let W : ℝ → ℝ := fun x ↦ E x * V x
  have hae_W : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt W 0 x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      (concaveOn_Ioi_ae_differentiableAt hconc)] with x hdiff hx
    have hx_pos : 0 < x := hsub hx
    have hdV : DifferentiableAt ℝ V x := hdiff hx_pos
    have hham := hvisc.hjbHamiltonian_deriv_eq_of_differentiableAt hx_pos hdV
    rw [hjbHamiltonian_eq_of_slope_ge_one (deriv_ge_one_of_viscosity hvisc hx_pos hdV),
      EReal.coe_eq_coe_iff] at hham
    have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * √x)) x :=
      (Real.hasDerivAt_sqrt hx_pos.ne').congr_deriv (by ring)
    have hsqrt_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hd_E : HasDerivAt E ((-ρ / √x) * E x) x :=
      ((hd_sqrt.const_mul (-2 * ρ)).exp).congr_deriv (by dsimp [E]; field_simp [hsqrt_ne])
    refine (hd_E.mul hdV.hasDerivAt).congr_deriv ?_
    calc (-ρ / √x) * E x * V x + E x * deriv V x
        = E x * (√x * deriv V x - ρ * V x) / √x := by field_simp [hsqrt_ne]; ring
      _ = 0 := by rw [hham]; ring
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab integrableOn_zero).mp ⟨(uIcc_of_le hab ▸ hKE).absolutelyContinuousOnInterval.mul
      (uIcc_of_le hab ▸ hKV).absolutelyContinuousOnInterval, hae_W⟩
  have hW1 := hftc 1 ⟨min_le_left _ _, le_max_left _ _⟩
  have hWk := hftc k ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [intervalIntegral.integral_zero, add_zero] at hW1 hWk
  have hEq : E k * V k = E 1 * V 1 := hWk.trans hW1.symm
  dsimp [E] at hEq
  calc V k = Real.exp (2 * ρ * √k) * (Real.exp (-2 * ρ * √k) * V k) := by
        rw [← mul_assoc, ← Real.exp_add, show 2 * ρ * √k + -2 * ρ * √k = 0 by ring,
          Real.exp_zero, one_mul]
    _ = Real.exp (2 * ρ * √k) * (Real.exp (-2 * ρ * √1) * V 1) := by rw [hEq]
    _ = V 1 * (Real.exp (2 * ρ * √k) * Real.exp (-2 * ρ)) := by
        simp only [Real.sqrt_one, mul_one]; ring
    _ = V 1 * Real.exp (2 * ρ * √k - 2 * ρ) := by
        rw [← Real.exp_add]; ring_nf

/-- **Proposition 1, Part 3 (Section 2).**
For $\rho > 0$, $u(c) = c$, and $f(k) = \sqrt{k}$, there is no concave viscosity solution to the
HJB equation. -/
theorem proposition1_part3 {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ V : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) V ∧ IsViscosityHJBSolution ρ uEx1 fEx1 V := by
  rintro ⟨V, hconc, hvisc⟩
  have hV_eq : ∀ k > 0, V k = solEx1 ρ (V 1) k := fun k hk ↦
    viscosity_concave_eq_solEx1 hconc hvisc hk
  have hV_diff : ∀ {k : ℝ}, 0 < k → HasDerivAt V (ρ * V k / √k) k := by
    intro k hk
    have hev : V =ᶠ[𝓝 k] solEx1 ρ (V 1) := by
      filter_upwards [Ioi_mem_nhds hk] with x hx; exact hV_eq x hx
    have hd := (hasDerivAt_solEx1 (ρ := ρ) (A := V 1) hk).congr_of_eventuallyEq hev
    rwa [← hV_eq k hk] at hd
  by_cases hA : V 1 ≤ 0
  · have hd1 := hV_diff zero_lt_one
    have hge1 := deriv_ge_one_of_viscosity hvisc zero_lt_one hd1.differentiableAt
    rw [hd1.deriv, Real.sqrt_one, div_one] at hge1
    nlinarith
  · push Not at hA
    have hsecant : ∀ k > 1, V k ≤ V 1 + deriv V 1 * (k - 1) := by
      intro k hk
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (V (1 + t * (k - 1)) - V 1))
          (𝓝[>] 0) (𝓝 (deriv V 1 * (k - 1))) := by
        have hlin : Tendsto (fun t : ℝ ↦ t * (k - 1)) (𝓝[>] 0) (𝓝[≠] 0) := by
          have ht0 : Tendsto (fun t : ℝ ↦ t * (k - 1)) (𝓝[>] 0) (𝓝 0) := by
            have h0 : Tendsto (fun t : ℝ ↦ t * (k - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
              simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (k - 1)
            exact h0.mono_left nhdsWithin_le_nhds
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_ne_zero (ne_of_gt ht) (sub_ne_zero.mpr hk.ne')
        rw [(hV_diff zero_lt_one).deriv]
        refine (((hasDerivAt_iff_tendsto_slope_zero.mp (hV_diff zero_lt_one)).comp hlin).mul_const
          (k - 1)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hkne : k - 1 ≠ 0 := sub_ne_zero.mpr hk.ne'
        simp only [Function.comp_apply, smul_eq_mul]
        field_simp [ht.ne', hkne]
      have hev_ge : ∀ᶠ t : ℝ in 𝓝[>] 0, V k - V 1 ≤ t⁻¹ * (V (1 + t * (k - 1)) - V 1) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have ht0 : 0 ≤ t := ht.1.le
        have ht1 : t < 1 := ht.2
        have hconc2 := hconc.2
        have hconc_t := hconc2 (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (zero_lt_one.trans hk))
          (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
        simp only [smul_eq_mul] at hconc_t
        rw [show (1 - t) * 1 + t * k = 1 + t * (k - 1) by ring] at hconc_t
        have hsub_le : t * (V k - V 1) ≤ V (1 + t * (k - 1)) - V 1 := by linarith
        calc V k - V 1 = t⁻¹ * (t * (V k - V 1)) := by field_simp [ht.1.ne']
          _ ≤ t⁻¹ * (V (1 + t * (k - 1)) - V 1) :=
              mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr ht0)
      linarith [ge_of_tendsto htend hev_ge]
    let R : ℝ := 3 * Real.exp (2 * ρ) * (1 + ρ) / (4 * ρ ^ 3) + 2
    let k : ℝ := R ^ 2
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hk_gt_one : 1 < k := by
      dsimp [k, R]
      nlinarith [show (0 : ℝ) < 3 * Real.exp (2 * ρ) * (1 + ρ) / (4 * ρ ^ 3) by positivity]
    have hsqrt_k : √k = R := Real.sqrt_sq hR_pos.le
    have hexp_lb : (2 * ρ * R) ^ 3 / 6 ≤ Real.exp (2 * ρ * R) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * ρ * R by positivity) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      have hnn : 0 ≤ 0 + (2 * ρ * R) ^ 0 / 1 + (2 * ρ * R) ^ 1 / 1 + (2 * ρ * R) ^ 2 / 2 := by
        positivity
      linarith
    have hVk_gt : V 1 + deriv V 1 * (k - 1) < V k := by
      rw [(hV_diff zero_lt_one).deriv, hV_eq k (zero_lt_one.trans hk_gt_one)]
      simp only [solEx1, Real.sqrt_one, div_one, hsqrt_k]
      have h1 : V 1 + ρ * V 1 * (R ^ 2 - 1) < V 1 * (1 + ρ) * R ^ 2 := by nlinarith
      have hpos_exp : 0 < Real.exp (-2 * ρ) := Real.exp_pos _
      have hR_gt : 3 * Real.exp (2 * ρ) * (1 + ρ) / (4 * ρ ^ 3) < R := by dsimp [R]; linarith
      have hmul : 3 * Real.exp (2 * ρ) * (1 + ρ) < R * (4 * ρ ^ 3) :=
        (div_lt_iff₀ (by positivity)).mp hR_gt
      have hcancel : Real.exp (-2 * ρ) * Real.exp (2 * ρ) = 1 := by
        rw [← Real.exp_add, show -2 * ρ + 2 * ρ = 0 by ring, Real.exp_zero]
      have hprod : 3 * (1 + ρ) < Real.exp (-2 * ρ) * (4 * ρ ^ 3 * R) := by
        calc 3 * (1 + ρ) = Real.exp (-2 * ρ) * (3 * Real.exp (2 * ρ) * (1 + ρ)) := by
              calc 3 * (1 + ρ) = (Real.exp (-2 * ρ) * Real.exp (2 * ρ)) * (3 * (1 + ρ)) := by
                    rw [hcancel, one_mul]
                _ = Real.exp (-2 * ρ) * (3 * Real.exp (2 * ρ) * (1 + ρ)) := by ring
          _ < Real.exp (-2 * ρ) * (4 * ρ ^ 3 * R) :=
              mul_lt_mul_of_pos_left (by linarith) hpos_exp
      have h2 : (1 + ρ) * R ^ 2 < Real.exp (-2 * ρ) * ((2 * ρ * R) ^ 3 / 6) := by
        calc (1 + ρ) * R ^ 2 = (3 * (1 + ρ)) * (R ^ 2 / 3) := by ring
          _ < (Real.exp (-2 * ρ) * (4 * ρ ^ 3 * R)) * (R ^ 2 / 3) :=
              mul_lt_mul_of_pos_right hprod (by positivity)
          _ = Real.exp (-2 * ρ) * ((2 * ρ * R) ^ 3 / 6) := by ring
      have h3 : V 1 * (1 + ρ) * R ^ 2 < V 1 * Real.exp (2 * ρ * R - 2 * ρ) := by
        rw [show 2 * ρ * R - 2 * ρ = 2 * ρ * R + -2 * ρ by ring, Real.exp_add]
        calc V 1 * (1 + ρ) * R ^ 2 = V 1 * ((1 + ρ) * R ^ 2) := by ring
          _ < V 1 * (Real.exp (-2 * ρ) * ((2 * ρ * R) ^ 3 / 6)) :=
              mul_lt_mul_of_pos_left h2 hA
          _ ≤ V 1 * (Real.exp (-2 * ρ) * Real.exp (2 * ρ * R)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_lb (Real.exp_nonneg _)) hA.le
          _ = V 1 * (Real.exp (2 * ρ * R) * Real.exp (-2 * ρ)) := by ring
      dsimp [k]
      linarith
    linarith [hsecant k hk_gt_one]

/-- **Proposition 1 (Section 2).**
Suppose $\rho > 0$, $u(c) = c$, and $f(k) = \sqrt{k}$. Then:
1. The value function $\bar{V}$ is finite on $\mathbb{R}_{++}$
   ($0 \le \bar{V}(k) \le k + \frac{1}{4\rho^2}$) and concave on $\mathbb{R}_{++}$.
2. There exist infinitely many classical solutions to the HJB equation.
3. There exists no concave viscosity solution to the HJB equation. -/
theorem proposition1 {ρ : ℝ} (hρ : 0 < ρ) :
    ((∀ k > 0, 0 ≤ valueFunction ρ uEx1 fEx1 k ∧
      valueFunction ρ uEx1 fEx1 k ≤ ((k + 1 / (4 * ρ ^ 2) : ℝ) : EReal) ∧
      ∃ v : ℝ, valueFunction ρ uEx1 fEx1 k = (v : EReal) ∧
        0 ≤ valueFunctionReal ρ uEx1 fEx1 k ∧
        valueFunctionReal ρ uEx1 fEx1 k ≤ k + 1 / (4 * ρ ^ 2)) ∧
      ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ uEx1 fEx1)) ∧
    ((Ioi (0 : ℝ)).domRestrict '' {V : ℝ → ℝ | IsClassicalHJBSolution ρ uEx1 fEx1 V}).Infinite ∧
    ¬ ∃ V : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) V ∧ IsViscosityHJBSolution ρ uEx1 fEx1 V :=
  ⟨proposition1_part1 hρ, proposition1_part2 hρ, proposition1_part3 hρ⟩

end PartThree

end Papers.arxiv_2203_10595
