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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.Resolvent.Complex

/-!
# Characterizations of Uniform Kreiss and Strong Cesàro Boundedness (Section 2.1)

This module formalizes Propositions 2.2, 2.3, and 2.4 and Remark 2.5 from Section 2 of
`arXiv:2207.08443` (L. Arnold and C. Coine, *Growth rate of eventually positive Kreiss bounded
$C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ. 2022), proved under standard Lean
axioms:

1. **Proposition 2.3**: Characterization of uniform Kreiss boundedness via
   uniformly bounded phase-modulated Cesàro averages
   (`isUniformlyKreissBounded_iff_phase_cesaro`).
2. **Proposition 2.4**: Characterization of strong Cesàro boundedness via
   measurable unimodular weight averages (`isStronglyCesaroBounded_iff_circle_average`).
3. **Remark 2.5**: Strong Cesàro boundedness implies both uniform Kreiss
   boundedness and Cesàro boundedness (`IsStronglyCesaroBounded.isUniformlyKreissBounded`,
   `IsStronglyCesaroBounded.isCesaroBounded`).
4. **Proposition 2.2**: Every uniformly Kreiss bounded complex-linear
   $C_0$-semigroup on a complex Banach space is Kreiss bounded
   (`IsUniformlyKreissBounded.isKreissBounded`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08443

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Characterizations of Uniform Kreiss and Strong Cesàro Boundedness -/

section Characterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma continuous_phase_exp_smul_realOperator (S : StronglyContinuousSemigroup X)
    (r : ℝ) (x : X) :
    Continuous fun s : ℝ ↦
      Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • S.realOperator s x := by
  have h1 : Continuous fun s : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact h1.smul (S.continuous_realOperator_apply x)

private lemma intervalIntegral_exp_real_mul (a t : ℝ) :
    ∫ s in (0 : ℝ)..t, a * Real.exp (a * s) = Real.exp (a * t) - 1 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * s)) s := fun s _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ a * u) a s := by simpa using (hasDerivAt_id s).const_mul a
    simpa [mul_comm] using hd.exp
  have hint : IntervalIntegrable (fun s : ℝ ↦ a * Real.exp (a * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma intervalIntegral_mul_exp_neg_mul (α t : ℝ) (hα : 0 < α) :
    ∫ s in (0 : ℝ)..t, α * Real.exp (-α * s) * s =
      α⁻¹ - (t + α⁻¹) * Real.exp (-α * t) := by
  let F : ℝ → ℝ := fun u ↦ (-u - α⁻¹) * Real.exp (-α * u)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (α * Real.exp (-α * s) * s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u - α⁻¹) (-1) s := by
      simpa using (hasDerivAt_id s).neg.sub_const α⁻¹
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * s)) s := by
      have hd : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      simpa [mul_comm] using hd.exp
    convert h1.mul h2 using 1
    have hαne : α ≠ 0 := hα.ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ α * Real.exp (-α * s) * s) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  simp only [neg_zero, zero_sub, mul_zero, Real.exp_zero, mul_one]
  ring

/-- **Proposition 2.3 (, `main.tex:265-312`)**: A $C_0$-semigroup on a complex
Banach space is uniformly Kreiss bounded if and only if the Cesàro means of
$s \mapsto \mathrm{e}^{\mathrm{i} r s} T_s$ are uniformly bounded over $r \in \mathbb{R}$ and
$t > 0$. -/
theorem isUniformlyKreissBounded_iff_phase_cesaro (S : StronglyContinuousSemigroup X) :
    IsUniformlyKreissBounded S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (t : ℝ), 0 < t → ∀ x : X,
        t⁻¹ * ‖∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • S.realOperator s x‖ ≤ C * ‖x‖ := by
  rw [isUniformlyKreissBounded_iff]
  constructor
  · rintro ⟨C, hC, hUKB⟩
    refine ⟨C * (2 * Real.exp 1 - 1),
      mul_pos hC (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith),
      fun r t ht x ↦ ?_⟩
    let α : ℝ := t⁻¹
    have hα : 0 < α := inv_pos.mpr ht
    let g : ℝ → X := fun s ↦
      Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • Real.exp (-α * s) • S.realOperator s x
    have hg_cont : Continuous g :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          (S.continuous_realOperator_apply x))
    let G : ℝ → X := fun s ↦ ∫ u in (0 : ℝ)..s, g u
    have hG_deriv : ∀ s : ℝ, HasDerivAt G (g s) s := fun s ↦
      (intervalIntegral.integral_hasStrictDerivAt_right
        (hg_cont.intervalIntegrable 0 s) (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt).hasDerivAt
    have hG_bound : ∀ s : ℝ, 0 ≤ s → ‖G s‖ ≤ C * ‖x‖ / α := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp only [G, intervalIntegral.integral_same, norm_zero]
        positivity
      · exact hUKB α hα r s hs_pos x
    have hprod_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.exp (α * u) • G u)
          ((α * Real.exp (α * s)) • G s + Real.exp (α * s) • g s) s := fun s _ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (α * u)) (α * Real.exp (α * s)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
          simpa using (hasDerivAt_id s).const_mul α
        simpa [mul_comm] using h1.exp
      convert hd.smul (hG_deriv s) using 1
      exact add_comm _ _
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (α * Real.exp (α * s)) • G s) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul α).smul
        hG_cont).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (α * s) • g s) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        hg_cont).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, smul_zero, sub_zero] at hftc
    have hsplit : ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • S.realOperator s x =
        Real.exp (α * t) • G t - ∫ s in (0 : ℝ)..t, (α * Real.exp (α * s)) • G s := by
      have hcongr : ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • S.realOperator s x =
          ∫ s in (0 : ℝ)..t, Real.exp (α * s) • g s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp [g]
          rw [smul_comm (Real.exp (α * s)), smul_smul, ← Real.exp_add]
          simp
      rw [hcongr, ← hftc]
      abel
    have hnorm2 : ‖∫ s in (0 : ℝ)..t, (α * Real.exp (α * s)) • G s‖ ≤
        (Real.exp (α * t) - 1) * (C * ‖x‖ / α) := by
      rw [intervalIntegral.integral_of_le ht.le]
      have hint_norm : IntegrableOn (fun s : ℝ ↦ (α * Real.exp (α * s)) * (C * ‖x‖ / α))
          (Set.Ioc 0 t) :=
        Continuous.integrableOn_Ioc (by fun_prop)
      calc ‖∫ s in Set.Ioc 0 t, (α * Real.exp (α * s)) • G s‖
          ≤ ∫ s in Set.Ioc 0 t, ‖(α * Real.exp (α * s)) • G s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t, (α * Real.exp (α * s)) * (C * ‖x‖ / α) := by
            refine setIntegral_mono_on
              ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul α).smul
                hG_cont).norm.integrableOn_Ioc) hint_norm measurableSet_Ioc fun s hs ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hG_bound s hs.1.le) (by positivity)
        _ = (∫ s in (0 : ℝ)..t, α * Real.exp (α * s)) * (C * ‖x‖ / α) := by
            rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_mul_const]
        _ = (Real.exp (α * t) - 1) * (C * ‖x‖ / α) := by
            rw [intervalIntegral_exp_real_mul α t]
    have htot : ‖∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • S.realOperator s x‖ ≤
        (2 * Real.exp (α * t) - 1) * (C * ‖x‖ / α) := by
      rw [hsplit]
      calc ‖Real.exp (α * t) • G t - ∫ s in (0 : ℝ)..t, (α * Real.exp (α * s)) • G s‖
          ≤ ‖Real.exp (α * t) • G t‖ +
              ‖∫ s in (0 : ℝ)..t, (α * Real.exp (α * s)) • G s‖ := norm_sub_le _ _
        _ ≤ Real.exp (α * t) * (C * ‖x‖ / α) +
              (Real.exp (α * t) - 1) * (C * ‖x‖ / α) := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact add_le_add (mul_le_mul_of_nonneg_left (hG_bound t ht.le) (Real.exp_pos _).le)
              hnorm2
        _ = (2 * Real.exp (α * t) - 1) * (C * ‖x‖ / α) := by ring
    have hαt : α * t = 1 := inv_mul_cancel₀ ht.ne'
    have htα : t⁻¹ * (C * ‖x‖ / α) = C * ‖x‖ := by
      dsimp [α]; field_simp
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t,
            Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) • S.realOperator s x‖
        ≤ t⁻¹ * ((2 * Real.exp (α * t) - 1) * (C * ‖x‖ / α)) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr ht.le)
      _ = (2 * Real.exp (α * t) - 1) * (t⁻¹ * (C * ‖x‖ / α)) := by ring
      _ = C * (2 * Real.exp 1 - 1) * ‖x‖ := by rw [hαt, htα]; ring
  · rintro ⟨C, hC, hPC⟩
    refine ⟨C, hC, fun α hα β t ht x ↦ ?_⟩
    let f : ℝ → X := fun s ↦ Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) • S.realOperator s x
    have hf_cont : Continuous f := continuous_phase_exp_smul_realOperator S β x
    let F : ℝ → X := fun s ↦ ∫ u in (0 : ℝ)..s, f u
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (f s) s := fun s ↦
      (intervalIntegral.integral_hasStrictDerivAt_right
        (hf_cont.intervalIntegrable 0 s) (hf_cont.stronglyMeasurableAtFilter _ _)
        hf_cont.continuousAt).hasDerivAt
    have hF_bound : ∀ s : ℝ, 0 ≤ s → ‖F s‖ ≤ C * s * ‖x‖ := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [F]
      · have h1 := (inv_mul_le_iff₀ hs_pos).mp (hPC β s hs_pos x)
        calc ‖F s‖ ≤ s * (C * ‖x‖) := h1
          _ = C * s * ‖x‖ := by ring
    have hprod_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u) • F u)
          ((-α * Real.exp (-α * s)) • F s + Real.exp (-α * s) • f s) s := fun s _ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * s)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
          simpa using (hasDerivAt_id s).const_mul (-α)
        simpa [mul_comm] using h1.exp
      convert hd.smul (hF_deriv s) using 1
      exact add_comm _ _
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s).continuousAt
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (-α * Real.exp (-α * s)) • F s) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul (-α)).smul
        hF_cont).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) • f s) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        hf_cont).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, smul_zero, sub_zero] at hftc
    have hneg_eq : (∫ s in (0 : ℝ)..t, (-α * Real.exp (-α * s)) • F s) =
        -(∫ s in (0 : ℝ)..t, (α * Real.exp (-α * s)) • F s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [neg_mul, neg_smul]
    rw [hneg_eq] at hftc
    have hsplit : ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) • Real.exp (-α * s) • S.realOperator s x =
        Real.exp (-α * t) • F t + ∫ s in (0 : ℝ)..t, (α * Real.exp (-α * s)) • F s := by
      have hcongr : ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) • Real.exp (-α * s) • S.realOperator s x =
          ∫ s in (0 : ℝ)..t, Real.exp (-α * s) • f s :=
        intervalIntegral.integral_congr fun s _ ↦ by dsimp [f]; rw [smul_comm]
      rw [hcongr, ← hftc]
      abel
    have hnorm2 : ‖∫ s in (0 : ℝ)..t, (α * Real.exp (-α * s)) • F s‖ ≤
        C * ‖x‖ * (α⁻¹ - (t + α⁻¹) * Real.exp (-α * t)) := by
      rw [intervalIntegral.integral_of_le ht.le]
      have hint_rhs : IntegrableOn (fun s : ℝ ↦ (α * Real.exp (-α * s)) * (C * s * ‖x‖))
          (Set.Ioc 0 t) :=
        Continuous.integrableOn_Ioc (by fun_prop)
      calc ‖∫ s in Set.Ioc 0 t, (α * Real.exp (-α * s)) • F s‖
          ≤ ∫ s in Set.Ioc 0 t, ‖(α * Real.exp (-α * s)) • F s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t, (α * Real.exp (-α * s)) * (C * s * ‖x‖) := by
            refine setIntegral_mono_on
              ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul α).smul
                hF_cont).norm.integrableOn_Ioc) hint_rhs measurableSet_Ioc fun s hs ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hF_bound s hs.1.le) (by positivity)
        _ = C * ‖x‖ * ∫ s in (0 : ℝ)..t, α * Real.exp (-α * s) * s := by
            rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ ↦ by ring
        _ = C * ‖x‖ * (α⁻¹ - (t + α⁻¹) * Real.exp (-α * t)) := by
            rw [intervalIntegral_mul_exp_neg_mul α t hα]
    rw [hsplit]
    calc ‖Real.exp (-α * t) • F t + ∫ s in (0 : ℝ)..t, (α * Real.exp (-α * s)) • F s‖
        ≤ ‖Real.exp (-α * t) • F t‖ +
            ‖∫ s in (0 : ℝ)..t, (α * Real.exp (-α * s)) • F s‖ := norm_add_le _ _
      _ ≤ Real.exp (-α * t) * (C * t * ‖x‖) +
            C * ‖x‖ * (α⁻¹ - (t + α⁻¹) * Real.exp (-α * t)) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact add_le_add (mul_le_mul_of_nonneg_left (hF_bound t ht.le) (Real.exp_pos _).le) hnorm2
      _ = C * ‖x‖ * α⁻¹ - C * ‖x‖ * α⁻¹ * Real.exp (-α * t) := by ring
      _ ≤ C * ‖x‖ * α⁻¹ := sub_le_self _ (by positivity)
      _ = C * ‖x‖ / α := div_eq_mul_inv (C * ‖x‖) α

private lemma intervalIntegrable_circle_smul_realOperator (S : StronglyContinuousSemigroup X)
    {ε : ℝ → Circle} (hε : Measurable fun s : ℝ ↦ (ε s : ℂ)) (t : ℝ) (x : X) :
    IntervalIntegrable (fun s : ℝ ↦ (ε s : ℂ) • S.realOperator s x) volume 0 t := by
  have hint := (S.continuous_realOperator_apply x).intervalIntegrable (μ := volume) 0 t
  exact ⟨hint.1.bdd_smul 1 (hε.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun s ↦ by simp),
    hint.2.bdd_smul 1 (hε.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun s ↦ by simp)⟩

/-- **Proposition 2.4 (, `main.tex:314-338`)**: A $C_0$-semigroup on a complex
Banach space is strongly Cesàro bounded if and only if the Cesàro averages of
$\varepsilon(s) T_s x$ are uniformly bounded over all measurable unimodular functions
$\varepsilon \colon \mathbb{R} \to \mathbb{T}$ and $t > 0$. -/
theorem isStronglyCesaroBounded_iff_circle_average (S : StronglyContinuousSemigroup X) :
    IsStronglyCesaroBounded S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ → Circle), Measurable (fun s : ℝ ↦ (ε s : ℂ)) →
        ∀ (t : ℝ), 0 < t → ∀ x : X,
          ‖t⁻¹ • ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s x‖ ≤ C * ‖x‖ := by
  rw [isStronglyCesaroBounded_iff]
  constructor
  · rintro ⟨C, hC, hSCB⟩
    refine ⟨C, hC, fun ε hε t ht x ↦ ?_⟩
    let y : X := t⁻¹ • ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s x
    obtain ⟨φ, hφ1, hφy⟩ := exists_dual_vector'' (𝕜 := ℂ) y
    have hint := intervalIntegrable_circle_smul_realOperator S hε t x
    let φR : X →L[ℝ] ℂ := φ.restrictScalars ℝ
    have hφ_int : φ y =
        ((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, (ε s : ℂ) * φ (S.realOperator s x) := by
      dsimp [y]
      change φR (t⁻¹ • ∫ s in (0 : ℝ)..t, (ε s : ℂ) • S.realOperator s x) = _
      rw [φR.map_smul, ← φR.intervalIntegral_comp_comm hint]
      simp [φR, Complex.real_smul]
    have hnorm_y : ‖y‖ = ‖φ y‖ := by
      rw [hφy, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)]
    rw [hnorm_y, hφ_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (ε s : ℂ) * φ (S.realOperator s x)‖
        ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, ‖(ε s : ℂ) * φ (S.realOperator s x)‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.le)
            (inv_nonneg.mpr ht.le)
      _ = t⁻¹ * ∫ s in (0 : ℝ)..t, ‖φ (S.realOperator s x)‖ := by
          congr 1
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [norm_mul, Circle.norm_coe, one_mul]
      _ ≤ C * ‖x‖ * ‖φ‖ := hSCB t ht x φ
      _ ≤ C * ‖x‖ * 1 := mul_le_mul_of_nonneg_left hφ1 (by positivity)
      _ = C * ‖x‖ := mul_one _
  · rintro ⟨C, hC, hCirc⟩
    refine ⟨C, hC, fun t ht x φ ↦ ?_⟩
    let g : ℝ → ℂ := fun s ↦ φ (S.realOperator s x)
    have hg_cont : Continuous g := φ.continuous.comp (S.continuous_realOperator_apply x)
    have hu_mem : ∀ {z : ℂ}, z ≠ 0 → star z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun {z} hz ↦
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)])
    let ε' : ℝ → Circle := fun s ↦
      if h : g s = 0 then 1 else ⟨star (g s) / (‖g s‖ : ℂ), hu_mem h⟩
    have hε'_coe : ∀ s : ℝ, (ε' s : ℂ) =
        if g s = 0 then (1 : ℂ) else star (g s) / (‖g s‖ : ℂ) := fun s ↦ by
      by_cases h : g s = 0
      · simp [ε', h]
      · have hdef : ε' s = ⟨star (g s) / (‖g s‖ : ℂ), hu_mem h⟩ :=
          dite_eq_right_of_eq_false (eq_false h)
        have hite : (if g s = 0 then (1 : ℂ) else star (g s) / (‖g s‖ : ℂ)) =
            star (g s) / (‖g s‖ : ℂ) := by simp [h]
        rw [hdef, hite]
    have hε'_meas : Measurable (fun s : ℝ ↦ (ε' s : ℂ)) := by
      have hset : MeasurableSet {s : ℝ | g s = 0} :=
        (isClosed_singleton.preimage hg_cont).measurableSet
      simp_rw [hε'_coe]
      exact Measurable.ite hset measurable_const
        ((continuous_star.comp hg_cont).measurable.div
          (Complex.continuous_ofReal.comp hg_cont.norm).measurable)
    have hε'_mul : ∀ s : ℝ, (ε' s : ℂ) * g s = ((‖g s‖ : ℝ) : ℂ) := fun s ↦ by
      rw [hε'_coe]
      split_ifs with h
      · simp [h]
      · have hnorm_ne : ((‖g s‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
        rw [div_mul_eq_mul_div, div_eq_iff hnorm_ne, RCLike.star_def, Complex.conj_mul']
        ring
    have hint := intervalIntegrable_circle_smul_realOperator S hε'_meas t x
    let φR : X →L[ℝ] ℂ := φ.restrictScalars ℝ
    have hcast : ((t⁻¹ * ∫ s in (0 : ℝ)..t, ‖g s‖ : ℝ) : ℂ) =
        φ (t⁻¹ • ∫ s in (0 : ℝ)..t, (ε' s : ℂ) • S.realOperator s x) := by
      change ((t⁻¹ * ∫ s in (0 : ℝ)..t, ‖g s‖ : ℝ) : ℂ) =
        φR (t⁻¹ • ∫ s in (0 : ℝ)..t, (ε' s : ℂ) • S.realOperator s x)
      rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, φR.map_smul,
        ← φR.intervalIntegral_comp_comm hint, Complex.real_smul]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change ((‖g s‖ : ℝ) : ℂ) = φ ((ε' s : ℂ) • S.realOperator s x)
      rw [φ.map_smul, smul_eq_mul]
      exact (hε'_mul s).symm
    have hnn : 0 ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, ‖g s‖ :=
      mul_nonneg (inv_nonneg.mpr ht.le)
        (intervalIntegral.integral_nonneg ht.le fun s _ ↦ norm_nonneg _)
    calc t⁻¹ * ∫ s in (0 : ℝ)..t, ‖g s‖
        = ‖((t⁻¹ * ∫ s in (0 : ℝ)..t, ‖g s‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖φ (t⁻¹ • ∫ s in (0 : ℝ)..t, (ε' s : ℂ) • S.realOperator s x)‖ := by rw [hcast]
      _ ≤ ‖φ‖ * ‖t⁻¹ • ∫ s in (0 : ℝ)..t, (ε' s : ℂ) • S.realOperator s x‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hCirc ε' hε'_meas t ht x) (norm_nonneg _)
      _ = C * ‖x‖ * ‖φ‖ := by ring

/-- **Remark 2.5 (1) (, `main.tex:342`)**: Every strongly Cesàro bounded
$C_0$-semigroup on a complex Banach space is uniformly Kreiss bounded. -/
theorem IsStronglyCesaroBounded.isUniformlyKreissBounded {S : StronglyContinuousSemigroup X}
    (h : IsStronglyCesaroBounded S) : IsUniformlyKreissBounded S := by
  obtain ⟨C, hC, hCirc⟩ := (isStronglyCesaroBounded_iff_circle_average S).mp h
  refine (isUniformlyKreissBounded_iff_phase_cesaro S).mpr ⟨C, hC, fun r t ht x ↦ ?_⟩
  let ε : ℝ → Circle := fun s ↦ Circle.exp (r * s)
  have hε_eq : ∀ s : ℝ, (ε s : ℂ) = Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) := fun s ↦ by
    change Complex.exp (((r * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (r : ℂ) * (s : ℂ))
    congr 1
    push_cast
    ring
  have hε_meas : Measurable (fun s : ℝ ↦ (ε s : ℂ)) := by
    simp_rw [hε_eq]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
  have h1 := hCirc ε hε_meas t ht x
  simp_rw [hε_eq] at h1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg ht.le] at h1
  exact h1

/-- **Remark 2.5 (2) (, `main.tex:343`)**: Every strongly Cesàro bounded
$C_0$-semigroup on a complex Banach space is Cesàro bounded. -/
theorem IsStronglyCesaroBounded.isCesaroBounded {S : StronglyContinuousSemigroup X}
    (h : IsStronglyCesaroBounded S) : IsCesaroBounded S := by
  obtain ⟨C, hC, hCirc⟩ := (isStronglyCesaroBounded_iff_circle_average S).mp h
  rw [isCesaroBounded_iff]
  refine ⟨C, hC, fun t ht x ↦ ?_⟩
  have h1 := hCirc (fun _ ↦ 1) measurable_const t ht x
  simpa [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg ht.le] using h1

end Characterizations

/-! ### 2. Uniform Kreiss Boundedness Implies Kreiss Boundedness (Proposition 2.2) -/

section UniformKreissToKreiss

private lemma integrableOn_exp_neg_mul_Ioi_of_pos {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * t)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0

private lemma integral_exp_neg_mul_Ioi_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-δ * t) = δ⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0]
  simp

private lemma integrableOn_mul_exp_neg_mul_Ioi_of_pos {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-δ * t)) (Set.Ioi 0) := by
  let c₁ : ℝ := -δ⁻¹
  let c₀ : ℝ := -δ⁻¹ ^ 2
  let F : ℝ → ℝ := fun t ↦ (c₁ * t + c₀) * Real.exp (-δ * t)
  refine integrableOn_Ioi_deriv_of_nonneg' (g := F) (l := 0)
    (fun t _ ↦ ?_) (fun t ht ↦ mul_nonneg ht.out.le (Real.exp_pos _).le) ?_
  · have h1 : HasDerivAt (fun u : ℝ ↦ c₁ * u + c₀) c₁ t := by
      simpa using ((hasDerivAt_id' t).const_mul c₁).add_const c₀
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-δ * u)) (-δ * Real.exp (-δ * t)) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ -δ * u) (-δ) t := by
        simpa using (hasDerivAt_id' t).const_mul (-δ)
      simpa [mul_comm] using hd.exp
    convert h1.mul h2 using 1
    dsimp [c₁, c₀]
    have hδne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  · have h1 : Tendsto (fun t : ℝ ↦ (δ * t) ^ 1 * Real.exp (-(δ * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hδ)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    have hlim := (h1.const_mul c₀).add (h2.const_mul c₀)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp [F, c₁, c₀]
    have hδne : δ ≠ 0 := hδ.ne'
    simp only [pow_one, neg_mul]
    field_simp

private lemma integrableOn_sq_mul_exp_neg_mul_Ioi_of_pos {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-δ * t)) (Set.Ioi 0) := by
  let c₂ : ℝ := -δ⁻¹
  let c₁ : ℝ := -2 * δ⁻¹ ^ 2
  let c₀ : ℝ := -2 * δ⁻¹ ^ 3
  let F : ℝ → ℝ := fun t ↦ (c₂ * t ^ 2 + c₁ * t + c₀) * Real.exp (-δ * t)
  refine integrableOn_Ioi_deriv_of_nonneg' (g := F) (l := 0)
    (fun t _ ↦ ?_) (fun t _ ↦ mul_nonneg (sq_nonneg t) (Real.exp_pos _).le) ?_
  · have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hl : HasDerivAt (fun u : ℝ ↦ c₁ * u) c₁ t := by
      simpa using (hasDerivAt_id' t).const_mul c₁
    have h1 : HasDerivAt (fun u : ℝ ↦ c₂ * u ^ 2 + c₁ * u + c₀) (c₂ * (2 * t) + c₁) t :=
      ((hp.const_mul c₂).add hl).add_const c₀
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-δ * u)) (-δ * Real.exp (-δ * t)) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ -δ * u) (-δ) t := by
        simpa using (hasDerivAt_id' t).const_mul (-δ)
      simpa [mul_comm] using hd.exp
    convert h1.mul h2 using 1
    dsimp [c₂, c₁, c₀]
    have hδne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  · have h2 : Tendsto (fun t : ℝ ↦ (δ * t) ^ 2 * Real.exp (-(δ * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop hδ)
    have h1 : Tendsto (fun t : ℝ ↦ (δ * t) ^ 1 * Real.exp (-(δ * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hδ)
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    have hlim := ((h2.const_mul (-δ⁻¹ ^ 3)).add (h1.const_mul c₀)).add (h0.const_mul c₀)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp [F, c₂, c₁, c₀]
    have hδne : δ ≠ 0 := hδ.ne'
    simp only [pow_one, neg_mul]
    field_simp

private lemma norm_integral_exp_neg_complex_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {S : StronglyContinuousSemigroup X} {C : ℝ}
    (hC : 0 < C)
    (hUKB : ∀ (α : ℝ), 0 < α → ∀ (β : ℝ) (t : ℝ), 0 < t → ∀ x : X,
      ‖∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) •
          Real.exp (-α * s) • S.realOperator s x‖ ≤ C * ‖x‖ / α)
    {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖∫ s in (0 : ℝ)..t, Complex.exp (-w * (s : ℂ)) • S.realOperator s x‖ ≤
      (C / w.re) * ‖x‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [intervalIntegral.integral_same, norm_zero]
    positivity
  · have hcongr : ∫ s in (0 : ℝ)..t, Complex.exp (-w * (s : ℂ)) • S.realOperator s x =
        ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((-w.im : ℝ) : ℂ) * (s : ℂ)) •
          Real.exp (-w.re * s) • S.realOperator s x :=
      intervalIntegral.integral_congr fun s _ ↦ by
        have hscal : Complex.exp (-w * (s : ℂ)) =
            Complex.exp (Complex.I * ((-w.im : ℝ) : ℂ) * (s : ℂ)) *
              ((Real.exp (-w.re * s) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          conv_lhs => rw [← Complex.re_add_im w]
          push_cast
          ring
        rw [hscal, mul_smul]
        congr 1
    rw [hcongr]
    calc ‖∫ s in (0 : ℝ)..t,
            Complex.exp (Complex.I * ((-w.im : ℝ) : ℂ) * (s : ℂ)) •
              Real.exp (-w.re * s) • S.realOperator s x‖
        ≤ C * ‖x‖ / w.re := hUKB w.re hw (-w.im) t ht_pos x
      _ = (C / w.re) * ‖x‖ := by ring

private lemma norm_exp_weighted_taylor_rem_le (w₀ : ℂ) {t : ℝ} (ht : 0 ≤ t) {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hw_re : w₀.re + 2 * δ ≤ w.re) {h : ℂ} (hh : ‖h‖ ≤ δ) :
    ‖((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) -
        ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) -
        h * ((1 - (w - w₀) * (t : ℂ)) * Complex.exp (-(w - w₀) * (t : ℂ)))‖ ≤
      (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t) * ‖h‖ ^ 2 := by
  let g : ℂ → ℂ := fun u ↦ (u - w₀) * Complex.exp (-(u - w₀) * (t : ℂ))
  let g' : ℂ → ℂ := fun u ↦ (1 - (u - w₀) * (t : ℂ)) * Complex.exp (-(u - w₀) * (t : ℂ))
  let g'' : ℂ → ℂ := fun u ↦
    (-2 * (t : ℂ) + (u - w₀) * (t : ℂ) ^ 2) * Complex.exp (-(u - w₀) * (t : ℂ))
  have hg_deriv : ∀ u : ℂ, HasDerivAt g (g' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℂ ↦ v - w₀) 1 u := (hasDerivAt_id u).sub_const w₀
    have h2 : HasDerivAt (fun v : ℂ ↦ Complex.exp (-(v - w₀) * (t : ℂ)))
        (-(t : ℂ) * Complex.exp (-(u - w₀) * (t : ℂ))) u := by
      have hd : HasDerivAt (fun v : ℂ ↦ -(v - w₀) * (t : ℂ)) (-(t : ℂ)) u := by
        simpa using ((hasDerivAt_id u).sub_const w₀).neg.mul_const (t : ℂ)
      simpa [mul_comm] using hd.cexp
    convert h1.mul h2 using 1
    dsimp [g']
    ring
  have hg'_deriv : ∀ u : ℂ, HasDerivAt g' (g'' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℂ ↦ 1 - (v - w₀) * (t : ℂ)) (-(t : ℂ)) u := by
      simpa using (((hasDerivAt_id u).sub_const w₀).mul_const (t : ℂ)).const_sub 1
    have h2 : HasDerivAt (fun v : ℂ ↦ Complex.exp (-(v - w₀) * (t : ℂ)))
        (-(t : ℂ) * Complex.exp (-(u - w₀) * (t : ℂ))) u := by
      have hd : HasDerivAt (fun v : ℂ ↦ -(v - w₀) * (t : ℂ)) (-(t : ℂ)) u := by
        simpa using ((hasDerivAt_id u).sub_const w₀).neg.mul_const (t : ℂ)
      simpa [mul_comm] using hd.cexp
    convert h1.mul h2 using 1
    dsimp [g'']
    ring
  let M : ℝ := (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t)
  have hg''_bound : ∀ u ∈ Metric.closedBall w δ, ‖g'' u‖ ≤ M := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hu_re : δ ≤ (u - w₀).re := by
      have h1 := Complex.abs_re_le_norm (w - u)
      have h2 : w.re - u.re ≤ δ := (le_abs_self _).trans (h1.trans (by rwa [norm_sub_rev]))
      simp only [Complex.sub_re] at h2 ⊢
      linarith
    have hu_norm : ‖u - w₀‖ ≤ ‖w - w₀‖ + δ := by
      calc ‖u - w₀‖ = ‖(u - w) + (w - w₀)‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w - w₀‖ := norm_add_le _ _
        _ ≤ δ + ‖w - w₀‖ := by linarith
        _ = ‖w - w₀‖ + δ := add_comm _ _
    have hexp_norm : ‖Complex.exp (-(u - w₀) * (t : ℂ))‖ ≤ Real.exp (-δ * t) := by
      rw [Complex.norm_exp]
      have hre : (-(u - w₀) * (t : ℂ)).re = -(u - w₀).re * t := by simp
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpoly : ‖-2 * (t : ℂ) + (u - w₀) * (t : ℂ) ^ 2‖ ≤ 2 * t + (‖w - w₀‖ + δ) * t ^ 2 := by
      calc ‖-2 * (t : ℂ) + (u - w₀) * (t : ℂ) ^ 2‖
          ≤ ‖-2 * (t : ℂ)‖ + ‖(u - w₀) * (t : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 2 * t + ‖u - w₀‖ * t ^ 2 := by
            rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht]
        _ ≤ 2 * t + (‖w - w₀‖ + δ) * t ^ 2 := by gcongr
    dsimp [g'', M]
    rw [norm_mul]
    exact mul_le_mul hpoly hexp_norm (norm_nonneg _) (by positivity)
  have hg'_lip : ∀ u ∈ Metric.closedBall w δ, ‖g' u - g' w‖ ≤ M * ‖u - w‖ := fun u hu ↦ by
    have hw_mem : w ∈ Metric.closedBall w δ := Metric.mem_closedBall_self hδ.le
    simpa [dist_eq_norm] using (convex_closedBall w δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ ↦ (hg'_deriv v).hasDerivWithinAt) hg''_bound hw_mem hu
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let R : ℂ → ℂ := fun u ↦ g u - (u - w) * g' w
  have hseg_sub : segment ℝ w (w + h) ⊆ Metric.closedBall w δ := by
    have hwh_mem : w + h ∈ Metric.closedBall w δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hh
    exact (convex_closedBall w δ).segment_subset (Metric.mem_closedBall_self hδ.le) hwh_mem
  have hR_deriv : ∀ u ∈ segment ℝ w (w + h), HasDerivWithinAt R (g' u - g' w)
      (segment ℝ w (w + h)) u := fun u _ ↦ by
    have hd1 : HasDerivAt g (g' u) u := hg_deriv u
    have hd2 : HasDerivAt (fun v : ℂ ↦ (v - w) * g' w) (g' w) u := by
      simpa using ((hasDerivAt_id u).sub_const w).mul_const (g' w)
    exact (hd1.sub hd2).hasDerivWithinAt
  have hR_bound : ∀ u ∈ segment ℝ w (w + h), ‖g' u - g' w‖ ≤ M * ‖h‖ := fun u hu ↦ by
    rcases segment_eq_image ℝ w (w + h) ▸ hu with ⟨s, hs, rfl⟩
    have hu_sub : ‖((1 - s) • w + s • (w + h)) - w‖ ≤ ‖h‖ := by
      have heq : ((1 - s) • w + s • (w + h)) - w = s • h := by
        rw [smul_add, sub_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg h) hs.2
    exact (hg'_lip _ (hseg_sub (segment_eq_image ℝ w (w + h) ▸ ⟨s, hs, rfl⟩))).trans
      (mul_le_mul_of_nonneg_left hu_sub hM_nn)
  have hmain := (convex_segment w (w + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hR_deriv hR_bound (left_mem_segment ℝ w (w + h)) (right_mem_segment ℝ w (w + h))
  have hR_eval : R (w + h) - R w = g (w + h) - g w - h * g' w := by
    dsimp [R]; simp; ring
  rw [hR_eval, add_sub_cancel_left] at hmain
  calc ‖g (w + h) - g w - h * g' w‖ ≤ (M * ‖h‖) * ‖h‖ := hmain
    _ = M * ‖h‖ ^ 2 := by ring

private lemma integrableOn_complex_exp_neg_mul_Ioi_of_hasGrowthBound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {ω₀ M₀ : ℝ}
    (hb : S.HasGrowthBound ω₀ M₀) {w : ℂ} (hw : ω₀ < w.re) (x : X) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)) • S.realOperator s x) (Set.Ioi 0) := by
  let δ : ℝ := w.re - ω₀
  have hδ : 0 < δ := sub_pos.mpr hw
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)) • S.realOperator s x)
      (volume.restrict (Set.Ioi 0)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (S.continuous_realOperator_apply x)).aestronglyMeasurable
  refine ((integrableOn_exp_neg_mul_Ioi_of_pos hδ).const_mul (M₀ * ‖x‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul, Complex.norm_exp]
  have hre : (-w * (s : ℂ)).re = -w.re * s := by simp
  rw [hre]
  have hS_bound : ‖S.realOperator s x‖ ≤ M₀ * Real.exp (ω₀ * s) * ‖x‖ := by
    have hop := hb.bound s hs.le
    calc ‖S.realOperator s x‖ ≤ ‖S.realOperator s‖ * ‖x‖ := (S.realOperator s).le_opNorm x
      _ ≤ (M₀ * Real.exp (ω₀ * s)) * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg x)
  calc Real.exp (-w.re * s) * ‖S.realOperator s x‖
      ≤ Real.exp (-w.re * s) * (M₀ * Real.exp (ω₀ * s) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hS_bound (Real.exp_pos _).le
    _ = M₀ * ‖x‖ * (Real.exp (-w.re * s) * Real.exp (ω₀ * s)) := by ring
    _ = M₀ * ‖x‖ * Real.exp (-δ * s) := by
        rw [← Real.exp_add]; congr 2; dsimp [δ]; ring

/-- **Proposition 2.2 (, `main.tex:229-263`)**: Every uniformly Kreiss
bounded complex-linear $C_0$-semigroup on a complex Banach space is Kreiss bounded. -/
theorem IsUniformlyKreissBounded.isKreissBounded {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h : IsUniformlyKreissBounded S) :
    IsKreissBounded S hS := by
  obtain ⟨C, hC, hUKB⟩ := isUniformlyKreissBounded_iff.mp h
  obtain ⟨ω₀, M₀, hb⟩ := S.existsGrowthBound
  let B := S.complexGenerator hS
  have hstep : ∀ (z₀ : ℂ), 0 < z₀.re → ∀ (α : ℝ), 0 < α → α < z₀.re →
      z₀ ∈ LinearPMap.resolventSet B ∧
        ‖LinearPMap.resolvent B z₀‖ ≤ C / α := by
    intro z₀ hz₀ α hα hαz₀
    let w₀ : ℂ := (α : ℂ) + Complex.I * (z₀.im : ℂ)
    have hw₀_re : w₀.re = α := by simp [w₀]
    let K : ℝ → X → X := fun t x ↦
      ∫ u in (0 : ℝ)..t, Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u x
    have hK_cont : ∀ x : X, Continuous (fun t : ℝ ↦ K t x) := fun x ↦ by
      have hc : Continuous fun u : ℝ ↦ Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u x :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          (S.continuous_realOperator_apply x)
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      exact ((intervalIntegral.integral_hasStrictDerivAt_right
        (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _)
        hc.continuousAt).hasDerivAt).continuousAt
    have hK_bound : ∀ {t : ℝ}, 0 ≤ t → ∀ x : X, ‖K t x‖ ≤ (C / α) * ‖x‖ := fun ht x ↦ by
      have h1 := norm_integral_exp_neg_complex_le hC hUKB (w := w₀) (by rw [hw₀_re]; exact hα) ht x
      rwa [hw₀_re] at h1
    have hK_add : ∀ t x y, K t (x + y) = K t x + K t y := fun t x y ↦ by
      dsimp [K]
      have hcongr : ∫ u in (0 : ℝ)..t, Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u (x + y) =
          ∫ u in (0 : ℝ)..t, (Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u x +
            Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u y) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [(S.realOperator u).map_add, smul_add]
      have hintx : IntervalIntegrable
          (fun u : ℝ ↦ Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u x) volume 0 t :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          (S.continuous_realOperator_apply x)).intervalIntegrable 0 t
      have hinty : IntervalIntegrable
          (fun u : ℝ ↦ Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u y) volume 0 t :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          (S.continuous_realOperator_apply y)).intervalIntegrable 0 t
      rw [hcongr, intervalIntegral.integral_add hintx hinty]
    have hK_smul : ∀ (t : ℝ) (c : ℂ) (x : X), K t (c • x) = c • K t x := fun t c x ↦ by
      dsimp [K]
      have hcongr : ∫ u in (0 : ℝ)..t, Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u (c • x) =
          ∫ u in (0 : ℝ)..t, c • (Complex.exp (-w₀ * (u : ℂ)) • S.realOperator u x) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [hS.realOperator_map_smul, smul_comm]
      rw [hcongr, intervalIntegral.integral_smul]
    let Φ_fun : ℂ → X → X := fun w x ↦
      ∫ t in Set.Ioi (0 : ℝ), ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x
    have hΦ_int : ∀ {w : ℂ}, α < w.re → ∀ x : X,
        IntegrableOn (fun t : ℝ ↦ ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x)
          (Set.Ioi 0) := fun {w} hw x ↦ by
      let δ : ℝ := w.re - α
      have hδ : 0 < δ := sub_pos.mpr hw
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x)
          (volume.restrict (Set.Ioi 0)) :=
        (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).const_mul (w - w₀)).smul
          (hK_cont x)).aestronglyMeasurable
      refine ((integrableOn_exp_neg_mul_Ioi_of_pos hδ).const_mul
        (‖w - w₀‖ * ((C / α) * ‖x‖))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, norm_mul, Complex.norm_exp]
      have hre : (-(w - w₀) * (t : ℂ)).re = -δ * t := by simp [δ, hw₀_re]
      rw [hre]
      calc ‖w - w₀‖ * Real.exp (-δ * t) * ‖K t x‖
          ≤ ‖w - w₀‖ * Real.exp (-δ * t) * ((C / α) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hK_bound ht.le x) (by positivity)
        _ = ‖w - w₀‖ * ((C / α) * ‖x‖) * Real.exp (-δ * t) := by ring
    have hΦ_norm_apply : ∀ {w : ℂ}, α < w.re → ∀ x : X,
        ‖Φ_fun w x‖ ≤ (‖w - w₀‖ / (w.re - α)) * (C / α) * ‖x‖ := fun {w} hw x ↦ by
      let δ : ℝ := w.re - α
      have hδ : 0 < δ := sub_pos.mpr hw
      calc ‖Φ_fun w x‖
          ≤ ∫ t in Set.Ioi (0 : ℝ),
              ‖((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖w - w₀‖ * ((C / α) * ‖x‖) * Real.exp (-δ * t) := by
            refine setIntegral_mono_on (hΦ_int hw x).norm
              ((integrableOn_exp_neg_mul_Ioi_of_pos hδ).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
            rw [norm_smul, norm_mul, Complex.norm_exp]
            have hre : (-(w - w₀) * (t : ℂ)).re = -δ * t := by simp [δ, hw₀_re]
            rw [hre]
            calc ‖w - w₀‖ * Real.exp (-δ * t) * ‖K t x‖
                ≤ ‖w - w₀‖ * Real.exp (-δ * t) * ((C / α) * ‖x‖) :=
                  mul_le_mul_of_nonneg_left (hK_bound ht.le x) (by positivity)
              _ = ‖w - w₀‖ * ((C / α) * ‖x‖) * Real.exp (-δ * t) := by ring
        _ = ‖w - w₀‖ * ((C / α) * ‖x‖) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-δ * t) :=
            integral_const_mul _ _
        _ = (‖w - w₀‖ / (w.re - α)) * (C / α) * ‖x‖ := by
            rw [integral_exp_neg_mul_Ioi_of_pos hδ, div_eq_mul_inv]
            dsimp [δ]; ring
    let Φ : ℂ → X →L[ℂ] X := fun w ↦
      if hw : α < w.re then
        LinearMap.mkContinuous
          { toFun := Φ_fun w
            map_add' := fun x y ↦ by
              dsimp [Φ_fun]
              have hcongr : (fun t : ℝ ↦
                  ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t (x + y)) =
                  fun t : ℝ ↦
                    ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x +
                      ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t y := funext fun t ↦ by
                rw [hK_add, smul_add]
              rw [hcongr, integral_add (hΦ_int hw x) (hΦ_int hw y)]
            map_smul' := fun c x ↦ by
              change Φ_fun w (c • x) = c • Φ_fun w x
              dsimp [Φ_fun]
              have hcongr : (fun t : ℝ ↦
                  ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t (c • x)) =
                  fun t : ℝ ↦
                    c • (((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) :=
                funext fun t ↦ by rw [hK_smul, smul_comm]
              rw [hcongr, integral_smul] }
          ((‖w - w₀‖ / (w.re - α)) * (C / α)) (hΦ_norm_apply hw)
      else 0
    have hΦ_apply : ∀ {w : ℂ}, α < w.re → ∀ x : X, Φ w x = Φ_fun w x := fun {w} hw x ↦ by
      simp [Φ, hw]
    let U₀ : Set ℂ := {w : ℂ | α < w.re}
    have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const Complex.continuous_re
    have hΦ_anal : AnalyticOnNhd ℂ Φ U₀ := by
      refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU₀_open
      let δ : ℝ := (w.re - α) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hw)
      let g' : ℝ → ℂ := fun t ↦
        (1 - (w - w₀) * (t : ℂ)) * Complex.exp (-(w - w₀) * (t : ℂ))
      have hg'_int : ∀ x : X, IntegrableOn (fun t : ℝ ↦ g' t • K t x) (Set.Ioi 0) := fun x ↦ by
        have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g' t • K t x)
            (volume.restrict (Set.Ioi 0)) := by
          dsimp [g']
          exact (((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).smul
            (hK_cont x)).aestronglyMeasurable
        refine (((integrableOn_exp_neg_mul_Ioi_of_pos (sub_pos.mpr hw)).add
          ((integrableOn_mul_exp_neg_mul_Ioi_of_pos (sub_pos.mpr hw)).const_mul ‖w - w₀‖)).const_mul
          ((C / α) * ‖x‖)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_smul, norm_mul, Complex.norm_exp]
        have hre : (-(w - w₀) * (t : ℂ)).re = -(w.re - α) * t := by simp [hw₀_re]
        rw [hre]
        have h1 : ‖1 - (w - w₀) * (t : ℂ)‖ ≤ 1 + ‖w - w₀‖ * t := by
          calc ‖1 - (w - w₀) * (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(w - w₀) * (t : ℂ)‖ := norm_sub_le _ _
            _ = 1 + ‖w - w₀‖ * t := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le]
        calc ‖1 - (w - w₀) * (t : ℂ)‖ * Real.exp (-(w.re - α) * t) * ‖K t x‖
            ≤ (1 + ‖w - w₀‖ * t) * Real.exp (-(w.re - α) * t) * ((C / α) * ‖x‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                (hK_bound ht.le x) (norm_nonneg _)
                (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) ht.le))
                  (Real.exp_pos _).le)
          _ = (C / α) * ‖x‖ * (Real.exp (-(w.re - α) * t) +
                ‖w - w₀‖ * (t * Real.exp (-(w.re - α) * t))) := by ring
      let M_int : ℝ := ∫ t in Set.Ioi (0 : ℝ),
        (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t)
      have hM_int_pos : 0 ≤ M_int :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (add_nonneg (mul_nonneg (by norm_num) ht.le)
            (mul_nonneg (add_nonneg (norm_nonneg _) hδ.le) (sq_nonneg _))) (Real.exp_pos _).le
      let D : X →L[ℂ] X := LinearMap.mkContinuous
        { toFun := fun x ↦ ∫ t in Set.Ioi (0 : ℝ), g' t • K t x
          map_add' := fun x y ↦ by
            have hcongr : (fun t : ℝ ↦ g' t • K t (x + y)) =
                fun t : ℝ ↦ g' t • K t x + g' t • K t y := funext fun t ↦ by
              rw [hK_add, smul_add]
            rw [hcongr, integral_add (hg'_int x) (hg'_int y)]
          map_smul' := fun c x ↦ by
            change (∫ t in Set.Ioi (0 : ℝ), g' t • K t (c • x)) =
              c • ∫ t in Set.Ioi (0 : ℝ), g' t • K t x
            have hcongr : (fun t : ℝ ↦ g' t • K t (c • x)) =
                fun t : ℝ ↦ c • (g' t • K t x) := funext fun t ↦ by
              rw [hK_smul, smul_comm]
            rw [hcongr, integral_smul] }
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(w.re - α) * t) +
          ‖w - w₀‖ * (t * Real.exp (-(w.re - α) * t))) * (C / α)) fun x ↦ by
          calc ‖∫ t in Set.Ioi (0 : ℝ), g' t • K t x‖
              ≤ ∫ t in Set.Ioi (0 : ℝ), ‖g' t • K t x‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t in Set.Ioi (0 : ℝ), (C / α) * ‖x‖ * (Real.exp (-(w.re - α) * t) +
                  ‖w - w₀‖ * (t * Real.exp (-(w.re - α) * t))) := by
                refine setIntegral_mono_on (hg'_int x).norm
                  (((integrableOn_exp_neg_mul_Ioi_of_pos (sub_pos.mpr hw)).add
                    ((integrableOn_mul_exp_neg_mul_Ioi_of_pos (sub_pos.mpr hw)).const_mul
                      ‖w - w₀‖)).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
                rw [norm_smul, norm_mul, Complex.norm_exp]
                have hre : (-(w - w₀) * (t : ℂ)).re = -(w.re - α) * t := by simp [hw₀_re]
                rw [hre]
                have h1 : ‖1 - (w - w₀) * (t : ℂ)‖ ≤ 1 + ‖w - w₀‖ * t := by
                  calc ‖1 - (w - w₀) * (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(w - w₀) * (t : ℂ)‖ :=
                        norm_sub_le _ _
                    _ = 1 + ‖w - w₀‖ * t := by
                        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                          abs_of_nonneg ht.le]
                calc ‖1 - (w - w₀) * (t : ℂ)‖ * Real.exp (-(w.re - α) * t) * ‖K t x‖
                    ≤ (1 + ‖w - w₀‖ * t) * Real.exp (-(w.re - α) * t) * ((C / α) * ‖x‖) :=
                      mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                        (hK_bound ht.le x) (norm_nonneg _)
                        (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) ht.le))
                          (Real.exp_pos _).le)
                  _ = (C / α) * ‖x‖ * (Real.exp (-(w.re - α) * t) +
                        ‖w - w₀‖ * (t * Real.exp (-(w.re - α) * t))) := by ring
            _ = _ := by
                rw [integral_const_mul]
                ring
      have hrem : ∀ h : ℂ, ‖h‖ ≤ δ → ‖Φ (w + h) - Φ w - h • D‖ ≤ M_int * (C / α) * ‖h‖ ^ 2 := by
        intro h hh
        have hwh_re : α < (w + h).re := by
          have hw' : α < w.re := hw
          have h1 := Complex.abs_re_le_norm h
          have h2 : -h.re ≤ δ := (neg_le_abs h.re).trans (h1.trans hh)
          simp only [Complex.add_re]
          dsimp [δ] at h2 ⊢
          linarith
        have hnonneg : 0 ≤ M_int * (C / α) * ‖h‖ ^ 2 :=
          mul_nonneg (mul_nonneg hM_int_pos (div_nonneg hC.le hα.le)) (sq_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
        simp only [sub_apply, smul_apply]
        rw [hΦ_apply hwh_re x, hΦ_apply hw x]
        have hDx : D x = ∫ t in Set.Ioi (0 : ℝ), g' t • K t x :=
          LinearMap.mkContinuous_apply _ _ _ x
        rw [hDx]
        dsimp [Φ_fun]
        have hint_diff : IntegrableOn (fun t : ℝ ↦
            (((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x -
              ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) -
              h • (g' t • K t x)) (Set.Ioi 0) :=
          ((hΦ_int hwh_re x).sub (hΦ_int hw x)).sub ((hg'_int x).smul h)
        have heq_int :
            ((∫ t in Set.Ioi (0 : ℝ),
                ((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x) -
              (∫ t in Set.Ioi (0 : ℝ),
                ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x)) -
              h • (∫ t in Set.Ioi (0 : ℝ), g' t • K t x) =
            ∫ t in Set.Ioi (0 : ℝ),
              (((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x -
                ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) -
                h • (g' t • K t x) := by
          have hsub1 : (∫ t in Set.Ioi (0 : ℝ),
              ((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x) -
            (∫ t in Set.Ioi (0 : ℝ),
              ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) =
            ∫ t in Set.Ioi (0 : ℝ),
              (((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x -
                ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) :=
            (integral_sub (hΦ_int hwh_re x) (hΦ_int hw x)).symm
          have hsmul1 : h • (∫ t in Set.Ioi (0 : ℝ), g' t • K t x) =
              ∫ t in Set.Ioi (0 : ℝ), h • (g' t • K t x) :=
            (integral_smul h _).symm
          rw [hsub1, hsmul1]
          exact (integral_sub ((hΦ_int hwh_re x).sub (hΦ_int hw x)) ((hg'_int x).smul h)).symm
        rw [heq_int]
        have hint_maj : IntegrableOn (fun t : ℝ ↦
            (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t) * ((C / α) * ‖x‖ * ‖h‖ ^ 2))
            (Set.Ioi 0) :=
          Integrable.congr
            ((((integrableOn_mul_exp_neg_mul_Ioi_of_pos hδ).const_mul 2).add
              ((integrableOn_sq_mul_exp_neg_mul_Ioi_of_pos hδ).const_mul
                (‖w - w₀‖ + δ))).const_mul ((C / α) * ‖x‖ * ‖h‖ ^ 2))
            (Eventually.of_forall fun t ↦ by dsimp; ring)
        calc ‖∫ t in Set.Ioi (0 : ℝ),
                (((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x -
                  ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) -
                  h • (g' t • K t x)‖
            ≤ ∫ t in Set.Ioi (0 : ℝ),
                ‖(((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x -
                  ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) -
                  h • (g' t • K t x)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Set.Ioi (0 : ℝ),
                (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t) *
                  ((C / α) * ‖x‖ * ‖h‖ ^ 2) := by
              refine setIntegral_mono_on hint_diff.norm hint_maj measurableSet_Ioi fun t ht ↦ ?_
              have ht_nn : 0 ≤ t := ht.le
              have hvec : (((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) • K t x -
                  ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) • K t x) -
                  h • (g' t • K t x) =
                  (((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) -
                    ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) - h * g' t) • K t x := by
                rw [sub_smul, sub_smul, smul_smul]
              rw [hvec, norm_smul]
              have hw_eq : w₀.re + 2 * δ ≤ w.re := by
                rw [hw₀_re]; dsimp [δ]; linarith
              have hmv := norm_exp_weighted_taylor_rem_le w₀ ht_nn (w := w) (δ := δ)
                hδ hw_eq (h := h) hh
              have hfactor_nn :
                  0 ≤ (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t) * ‖h‖ ^ 2 :=
                mul_nonneg
                  (mul_nonneg
                    (add_nonneg (mul_nonneg (by norm_num) ht_nn)
                      (mul_nonneg (add_nonneg (norm_nonneg _) hδ.le) (sq_nonneg _)))
                    (Real.exp_pos _).le)
                  (sq_nonneg _)
              calc ‖((w + h - w₀) * Complex.exp (-(w + h - w₀) * (t : ℂ))) -
                      ((w - w₀) * Complex.exp (-(w - w₀) * (t : ℂ))) - h * g' t‖ * ‖K t x‖
                  ≤ ((2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t) * ‖h‖ ^ 2) *
                      ((C / α) * ‖x‖) :=
                    mul_le_mul hmv (hK_bound ht_nn x) (norm_nonneg _) hfactor_nn
                _ = (2 * t + (‖w - w₀‖ + δ) * t ^ 2) * Real.exp (-δ * t) *
                      ((C / α) * ‖x‖ * ‖h‖ ^ 2) := by ring
          _ = M_int * ((C / α) * ‖x‖ * ‖h‖ ^ 2) := by
              rw [integral_mul_const]
          _ = M_int * (C / α) * ‖h‖ ^ 2 * ‖x‖ := by ring
      have hdiff : HasDerivAt Φ D w := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.IsBigO.trans_isLittleO
          (g := fun h : ℂ ↦ ‖h‖ ^ 2) ?_ ?_
        · rw [Asymptotics.isBigO_iff]
          refine ⟨M_int * (C / α), Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩⟩
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hrem h (by simpa [dist_zero_right] using hh.le)
        · rw [Asymptotics.isLittleO_iff]
          intro c hc
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with h hh
          simp only [Metric.mem_ball, dist_zero_right] at hh
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
      exact hdiff.differentiableAt.differentiableWithinAt
    have hΦ_eq_res : ∀ {w : ℂ}, max ω₀ α < w.re → Φ w = LinearPMap.resolvent B w := by
      intro w hw
      have hw_ω : ω₀ < w.re := (le_max_left ω₀ α).trans_lt hw
      have hw_α : α < w.re := (le_max_right ω₀ α).trans_lt hw
      ext x
      rw [hΦ_apply hw_α x, S.resolvent_complexGenerator_apply hS hb hw_ω x]
      let f₁ : ℝ → X := fun s ↦ Complex.exp (-w * (s : ℂ)) • S.realOperator s x
      let f₂ : ℝ → X := fun s ↦ ((w - w₀) * Complex.exp (-(w - w₀) * (s : ℂ))) • K s x
      have hf₁_cont : Continuous f₁ :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          (S.continuous_realOperator_apply x)
      have hf₂_cont : Continuous f₂ :=
        (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).const_mul (w - w₀)).smul
          (hK_cont x))
      have hf₁_int : IntegrableOn f₁ (Set.Ioi 0) :=
        integrableOn_complex_exp_neg_mul_Ioi_of_hasGrowthBound S hb hw_ω x
      have hf₂_int : IntegrableOn f₂ (Set.Ioi 0) := hΦ_int hw_α x
      have htend₁ : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..((n : ℝ) + 1), f₁ s) atTop
          (𝓝 (∫ s in Set.Ioi (0 : ℝ), f₁ s)) :=
        intervalIntegral_tendsto_integral_Ioi 0 hf₁_int
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend₂ : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..((n : ℝ) + 1), f₂ s) atTop
          (𝓝 (∫ s in Set.Ioi (0 : ℝ), f₂ s)) :=
        intervalIntegral_tendsto_integral_Ioi 0 hf₂_int
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hibp : ∀ n : ℕ,
          (∫ s in (0 : ℝ)..((n : ℝ) + 1), f₁ s) - (∫ s in (0 : ℝ)..((n : ℝ) + 1), f₂ s) =
            Complex.exp (-(w - w₀) * (((n : ℝ) + 1 : ℝ) : ℂ)) • K ((n : ℝ) + 1) x := by
        intro n
        let R : ℝ := (n : ℝ) + 1
        have hK_d : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ K u x)
            (Complex.exp (-w₀ * (s : ℂ)) • S.realOperator s x) s := fun s ↦
          (intervalIntegral.integral_hasStrictDerivAt_right
            (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
              (S.continuous_realOperator_apply x)).intervalIntegrable 0 s)
            (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
              (S.continuous_realOperator_apply x)).stronglyMeasurableAtFilter _ _)
            ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
              (S.continuous_realOperator_apply x)).continuousAt).hasDerivAt
        have hprod : ∀ s ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun u : ℝ ↦ Complex.exp (-(w - w₀) * (u : ℂ)) • K u x)
              (f₁ s - f₂ s) s := fun s _ ↦ by
          have hd : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(w - w₀) * (u : ℂ)))
              (-(w - w₀) * Complex.exp (-(w - w₀) * (s : ℂ))) s := by
            have h1 : HasDerivAt (fun u : ℝ ↦ -(w - w₀) * (u : ℂ)) (-(w - w₀)) s := by
              simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (-(w - w₀))
            simpa [mul_comm] using h1.cexp
          convert hd.smul (hK_d s) using 1
          dsimp [f₁, f₂]
          rw [smul_smul, ← Complex.exp_add, sub_eq_add_neg, ← neg_smul]
          congr 2
          · congr 1; ring
          · exact (neg_mul _ _).symm
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
          ((hf₁_cont.sub hf₂_cont).intervalIntegrable 0 R)
        rw [intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable 0 R)
          (hf₂_cont.intervalIntegrable 0 R)] at hftc
        have hK0 : K 0 x = 0 := by simp [K]
        rw [hK0, smul_zero, sub_zero] at hftc
        exact hftc
      have htend_bd : Tendsto
          (fun n : ℕ ↦ Complex.exp (-(w - w₀) * (((n : ℝ) + 1 : ℝ) : ℂ)) • K ((n : ℝ) + 1) x)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun n : ℕ ↦ Real.exp (-(w.re - α) * ((n : ℝ) + 1)) *
            ((C / α) * ‖x‖)) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
        · rw [norm_smul, Complex.norm_exp]
          have hre : (-(w - w₀) * (((n : ℝ) + 1 : ℝ) : ℂ)).re = -(w.re - α) * ((n : ℝ) + 1) := by
            simp [hw₀_re]
          rw [hre]
          exact mul_le_mul_of_nonneg_left (hK_bound (by positivity) x) (Real.exp_pos _).le
        · have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(w.re - α) * ((n : ℝ) + 1))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
                (neg_lt_zero.mpr (sub_pos.mpr hw_α)))
          simpa using h0.mul_const ((C / α) * ‖x‖)
      have hdiff_tend := htend₁.sub htend₂
      have heq_seq : (fun n : ℕ ↦ (∫ s in (0 : ℝ)..((n : ℝ) + 1), f₁ s) -
          (∫ s in (0 : ℝ)..((n : ℝ) + 1), f₂ s)) =
          fun n : ℕ ↦ Complex.exp (-(w - w₀) * (((n : ℝ) + 1 : ℝ) : ℂ)) • K ((n : ℝ) + 1) x :=
        funext hibp
      rw [heq_seq] at hdiff_tend
      have hzero : (∫ s in Set.Ioi (0 : ℝ), f₁ s) - (∫ s in Set.Ioi (0 : ℝ), f₂ s) = 0 :=
        tendsto_nhds_unique hdiff_tend htend_bd
      have hval : Φ_fun w x =
          ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-w * (s : ℂ)) • S.realOperator s x :=
        (sub_eq_zero.mp hzero).symm
      simpa only [neg_mul] using hval
    let w₁ : ℂ := ((max ω₀ α + 1 : ℝ) : ℂ)
    have hw₁_re : max ω₀ α < w₁.re := by simp [w₁]
    have hw₁_mem : w₁ ∈ LinearPMap.resolventSet B :=
      S.mem_resolventSet_complexGenerator hS hb ((le_max_left ω₀ α).trans_lt hw₁_re)
    let R₁ : X →L[ℂ] X := LinearPMap.resolvent B w₁
    have hcompL : AnalyticOnNhd ℂ (fun w : ℂ ↦ (w₁ - w) • (R₁.comp (Φ w))) U₀ := fun w hw ↦
      (analyticAt_const.sub analyticAt_id).smul
        (AnalyticAt.comp ((ContinuousLinearMap.compL ℂ X X X R₁).analyticAt (Φ w)) (hΦ_anal w hw))
    have hcompR : AnalyticOnNhd ℂ (fun w : ℂ ↦ (w₁ - w) • ((Φ w).comp R₁)) U₀ := fun w hw ↦
      (analyticAt_const.sub analyticAt_id).smul
        (AnalyticAt.comp (((ContinuousLinearMap.compL ℂ X X X).flip R₁).analyticAt (Φ w))
          (hΦ_anal w hw))
    have hsub_anal : AnalyticOnNhd ℂ (fun w : ℂ ↦ Φ w - R₁) U₀ := fun w hw ↦
      (hΦ_anal w hw).sub analyticAt_const
    have hev_nhds : ∀ᶠ w in 𝓝 w₁, Φ w = LinearPMap.resolvent B w := by
      have hopen : IsOpen {w : ℂ | max ω₀ α < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds hw₁_re] with w hw using hΦ_eq_res hw
    have hid1 : Φ z₀ - R₁ = (w₁ - z₀) • (R₁.comp (Φ z₀)) := by
      refine hsub_anal.eqOn_of_preconnected_of_eventuallyEq hcompL
        (convex_halfSpace_re_gt α).isPreconnected
        ((le_max_right ω₀ α).trans_lt hw₁_re) ?_ hαz₀
      filter_upwards [hev_nhds, (LinearPMap.isOpen_resolventSet B).mem_nhds hw₁_mem] with w hw hwm
      dsimp [R₁]
      rw [hw, LinearPMap.resolvent_sub_resolvent hwm hw₁_mem,
        LinearPMap.resolvent_comm hwm hw₁_mem]
    have hid2 : Φ z₀ - R₁ = (w₁ - z₀) • ((Φ z₀).comp R₁) := by
      refine hsub_anal.eqOn_of_preconnected_of_eventuallyEq hcompR
        (convex_halfSpace_re_gt α).isPreconnected
        ((le_max_right ω₀ α).trans_lt hw₁_re) ?_ hαz₀
      filter_upwards [hev_nhds, (LinearPMap.isOpen_resolventSet B).mem_nhds hw₁_mem] with w hw hwm
      rw [hw]
      exact LinearPMap.resolvent_sub_resolvent hwm hw₁_mem
    have hR₁ := LinearPMap.isResolventAt_resolvent hw₁_mem
    have hΦ_eq1 : ∀ y : X, Φ z₀ y = R₁ (y + (w₁ - z₀) • Φ z₀ y) := fun y ↦ by
      have h1 := congrArg (fun T : X →L[ℂ] X ↦ T y) hid1
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at h1
      rw [map_add, map_smul, add_comm]
      exact sub_eq_iff_eq_add.mp h1
    have hΦ_eq2 : ∀ y : X, Φ z₀ y = R₁ y + (w₁ - z₀) • Φ z₀ (R₁ y) := fun y ↦ by
      have h2 := congrArg (fun T : X →L[ℂ] X ↦ T y) hid2
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at h2
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp h2
    have hres_at : LinearPMap.IsResolventAt B z₀ (Φ z₀) := by
      refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
      · rw [hΦ_eq1 y]
        exact hR₁.mem_domain _
      · let u : X := y + (w₁ - z₀) • Φ z₀ y
        have hsub : (⟨Φ z₀ y, by rw [hΦ_eq1 y]; exact hR₁.mem_domain u⟩ : B.domain) =
            ⟨R₁ u, hR₁.mem_domain u⟩ := Subtype.ext (hΦ_eq1 y)
        rw [hsub, hΦ_eq1 y]
        have hr := hR₁.smul_sub_apply u
        have hscal : z₀ • R₁ u = w₁ • R₁ u - (w₁ - z₀) • R₁ u := by
          rw [sub_smul]; abel
        rw [hscal]
        calc (w₁ • R₁ u - (w₁ - z₀) • R₁ u) - B ⟨R₁ u, hR₁.mem_domain u⟩
            = (w₁ • R₁ u - B ⟨R₁ u, hR₁.mem_domain u⟩) - (w₁ - z₀) • R₁ u := by abel
          _ = u - (w₁ - z₀) • R₁ u := by rw [hr]
          _ = y := by dsimp [u]; rw [← hΦ_eq1 y]; abel
      · have hsplit : z₀ • (x : X) - B x = (w₁ • (x : X) - B x) - (w₁ - z₀) • (x : X) := by
          rw [sub_smul]; abel
        rw [hsplit, map_sub, map_smul, hΦ_eq2 (w₁ • (x : X) - B x), hR₁.apply_smul_sub x]
        abel
    refine ⟨hres_at.mem_resolventSet, ?_⟩
    rw [LinearPMap.resolvent_eq_of_isResolventAt hres_at]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [hΦ_apply hαz₀ x]
    have h1 := hΦ_norm_apply hαz₀ x
    have hnorm_diff : ‖z₀ - w₀‖ = z₀.re - α := by
      have heq : z₀ - w₀ = ((z₀.re - α : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [w₀]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hαz₀)]
    rw [hnorm_diff, div_self (sub_ne_zero.mpr hαz₀.ne'), one_mul] at h1
    exact h1
  rw [isKreissBounded_iff]
  refine ⟨C, hC, fun z₀ hz₀ ↦ (hstep z₀ hz₀ (z₀.re / 2) (half_pos hz₀) (half_lt_self hz₀)).1,
    fun z₀ hz₀ ↦ ?_⟩
  have hlim_rhs : Tendsto (fun n : ℕ ↦ C / (z₀.re * (1 - 1 / ((n : ℝ) + 2))))
      atTop (𝓝 (C / z₀.re)) := by
    have hlim : Tendsto (fun n : ℕ ↦ z₀.re * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 z₀.re) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul z₀.re
    exact tendsto_const_nhds.div hlim hz₀.ne'
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs fun n ↦ ?_
  have hpos1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
    have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
  exact (hstep z₀ hz₀ _ (mul_pos hz₀ hpos1) (mul_lt_of_lt_one_right hz₀ hlt1)).2

end UniformKreissToKreiss

end Papers.arxiv_2207_08443

end
