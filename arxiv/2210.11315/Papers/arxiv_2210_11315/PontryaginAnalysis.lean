module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.ControlModel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pontryagin First Variation, Optimality Rule, and Non-Mixing Theorems

This module formalizes the Pontryagin Maximum Principle (PMP) necessity analysis of Section 3.4,
the Qualitative Corollary, Theorem 1, and Appendix A Theorem 1S under standard Lean axioms.

## Main declarations

- `hasDerivAt_objective2_convexVariation`, `integral_hamiltonian_diff_nonpos_of_optimal`,
  `integral_hamiltonian_diff_nonpos_of_optimal_objective1`
- `disclosureHamiltonian_sub`, `disclosureHamiltonian_argmax_iff`, `proposition1_necessary`,
  `proposition1_necessary_objective1`, `qualitative_corollary_threshold`
- `theorem1S_coalescence_eq_one`, `theorem1S_nonmixing`, `theorem1S_nonmixing_objective1`,
  `theorem1_nonmixing`, `theorem1_nonmixing_objective1`

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 3.4 (`lines 825–868`): first variation, variational inequality, switching sign rule.
- Section 3.4 Proposition 1 (`lines 869–885`): `proposition1_necessary` (`objective2`/`objective1`).
- Section 3.4 Qualitative Corollary (`lines 893–895`): `qualitative_corollary_threshold`.
- Appendix A Theorem 1S (`lines 1800–1906`): `theorem1S_coalescence_eq_one`, `theorem1S_nonmixing`.
- Section 1 Theorem 1 (`lines 313–316`): `theorem1_nonmixing` (`objective2`/`objective1`).

## Formalization Notes

Proposition 1 (`lines 869–885`) is proved in its necessity direction from optimality of $\pi$;
global sufficiency of the pointwise Hamiltonian rule is omitted here because it does not hold
globally when the non-concave objective admits multiple stationary switching controls.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### First variation of `objective2` and the Pontryagin variational inequality -/

private lemma uIcc_zero_one : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

private lemma continuousOn_sparingState (σ lam : ℝ) : ContinuousOn (sparingState σ lam) (Icc 0 1) :=
  (continuousOn_controlState intervalIntegrable_const).congr fun t _ ↦
    sparingState_eq_controlState_one σ lam t

private lemma integrable_Ioc_mul {f g h : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : ContinuousOn g (Icc 0 1)) (heq : ∀ t, g t * f t = h t) :
    Integrable h (volume.restrict (Ioc (0 : ℝ) 1)) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 <|
    (hf.continuousOn_mul (uIcc_zero_one.symm ▸ hg)).congr fun t _ ↦ heq t

private lemma abs_integral_mul_discountH_le {σ t M : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ M) :
    |∫ u in (0 : ℝ)..t, f u * discountH σ u| ≤ M := by
  have hle : ∀ u ∈ uIoc (0 : ℝ) t, ‖f u * discountH σ u‖ ≤ M := fun u hu ↦ by
    rw [uIoc_of_le ht.1] at hu; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hf u ⟨hu.1.le, hu.2.trans ht.2⟩)
      (abs_le.2 ⟨(neg_one_lt_discountH σ u).le, (discountH_lt_one σ u).le⟩)
      (abs_nonneg _) hM).trans_eq (mul_one M)
  exact (by simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hle : _ ≤ M * |t - 0|).trans
    (mul_le_of_le_one_right hM (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2))

private lemma hasDerivAt_controlState_convexVariation {σ lam : ℝ} {pi v : ℝ → ℝ}
    (hpi : IntervalIntegrable pi volume 0 1) (hv : IntervalIntegrable v volume 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (eps : ℝ) :
    HasDerivAt (fun e ↦ controlState σ lam (fun u ↦ pi u + e * (v u - pi u)) t)
      (-lam * controlState σ lam (fun u ↦ pi u + eps * (v u - pi u)) t *
        ∫ u in (0 : ℝ)..t, (v u - pi u) * discountH σ u) eps := by
  let A := ∫ u in (0 : ℝ)..t, pi u * discountH σ u
  let B := ∫ u in (0 : ℝ)..t, (v u - pi u) * discountH σ u
  have hmul : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 1 →
      IntervalIntegrable (fun u ↦ f u * discountH σ u) volume 0 t := fun hf ↦
    (hf.mul_continuousOn (uIcc_zero_one.symm ▸ (continuous_discountH σ).continuousOn)).mono_set
      (by rw [uIcc_of_le ht.1, uIcc_zero_one]; exact Icc_subset_Icc_right ht.2)
  have hlin : ∀ e, controlState σ lam (fun u ↦ pi u + e * (v u - pi u)) t =
      Real.exp (-lam * (A + e * B)) := fun e ↦ by
    rw [controlState_def]; congr 2
    rw [show (fun u ↦ (pi u + e * (v u - pi u)) * discountH σ u) =
        fun u ↦ pi u * discountH σ u + e * ((v u - pi u) * discountH σ u) by ext u; ring,
      intervalIntegral.integral_add (hmul hpi) ((hmul (hv.sub hpi)).const_mul e),
      intervalIntegral.integral_const_mul]
  have hd : HasDerivAt (fun e : ℝ ↦ -lam * (A + e * B)) (-lam * B) eps := by
    simpa using
      ((hasDerivAt_const eps A).fun_add ((hasDerivAt_id eps).mul_const B)).const_mul (-lam)
  simpa only [← hlin] using hd.exp.congr_deriv (by rw [← hlin eps]; ring)

private lemma integral_fubini_costate_swap {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi v : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hβ_ne : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0) (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t)
    (hpi : IntervalIntegrable pi volume 0 1) (hv : IntervalIntegrable v volume 0 1) :
    ∫ t in Ioc (0 : ℝ) 1, (1 - pi t) * β t * (κ t * lam * controlState σ lam pi t *
        ∫ u in (0 : ℝ)..t, (v u - pi u) * discountH σ u) =
      ∫ t in Ioc (0 : ℝ) 1, -(costate α β σ lam pi t * controlState σ lam pi t * lam *
        (v t - pi t) * discountH σ t) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let g t := (1 - pi t) * β t * κ t * controlState σ lam pi t
  let k u := lam * (v u - pi u) * discountH σ u
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let K t u := S.indicator (fun p : ℝ × ℝ ↦ g p.1 * k p.2) (t, u)
  have hg_int : Integrable g μ := integrable_Ioc_mul (intervalIntegrable_const (c := 1).sub hpi)
    ((hβ.mul ((continuousOn_const.sub (hα.div hβ hβ_ne)).congr hκ)).mul
      (continuousOn_controlState hpi)) fun t ↦ by dsimp [g]; ring
  have hk_int : Integrable k μ := integrable_Ioc_mul (hv.sub hpi)
    (continuousOn_const.mul (continuous_discountH σ).continuousOn) fun u ↦ by dsimp [k]; ring
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) :=
    (hg_int.mul_prod hk_int).indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hLHS : ∫ t in Ioc (0 : ℝ) 1, (1 - pi t) * β t * (κ t * lam * controlState σ lam pi t *
        ∫ u in (0 : ℝ)..t, (v u - pi u) * discountH σ u) = ∫ t, (∫ u, K t u ∂μ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hinter : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t :=
      Set.ext fun u ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, ⟨h1, h2.trans ht.2⟩⟩⟩
    rw [show (fun u ↦ K t u) = (Iic t).indicator (fun u ↦ g t * k u) by
        ext u; by_cases hu : u ≤ t <;> simp [K, S, hu],
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hinter,
      integral_const_mul, ← intervalIntegral.integral_of_le ht.1.le,
      show ∫ u in (0 : ℝ)..t, k u = lam * ∫ u in (0 : ℝ)..t, (v u - pi u) * discountH σ u by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [k]; ring]
    dsimp [g]; ring
  have hRHS : ∫ u, (∫ t, K t u ∂μ) ∂μ = ∫ u in Ioc (0 : ℝ) 1,
      -(costate α β σ lam pi u * controlState σ lam pi u * lam * (v u - pi u) * discountH σ u) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinter : Ici u ∩ Ioc (0 : ℝ) 1 = Icc u 1 :=
      Set.ext fun t ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨hu.1.trans_le h1, h2⟩⟩⟩
    rw [show (fun t ↦ K t u) = (Ici u).indicator (fun t ↦ g t * k u) by
        ext t; by_cases ht : u ≤ t <;> simp [K, S, ht],
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hinter,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, integral_mul_const,
      ← intervalIntegral.integral_of_le hu.2]
    have hcos := costate_eq_of_kappa (α := α) (β := β) (κ := κ) σ lam pi (Ioc_subset_Icc_self hu)
      fun s hs ↦ by rw [hκ s hs]; field_simp [hβ_ne s hs]
    rw [show ∫ t in u..1, g t = -(costate α β σ lam pi u * controlState σ lam pi u) by
      rw [intervalIntegral.integral_congr (g := fun t ↦
        controlState σ lam pi t * (β t * κ t) * (1 - pi t)) fun t _ ↦ by dsimp [g]; ring, hcos]
      field_simp [(controlState_pos σ lam pi u).ne']]
    dsimp [k]; ring
  exact hLHS.trans ((integral_integral_swap hK_int).trans hRHS)

/-- First variation (Gateaux derivative) of `objective2` along convex variations
$\pi_\varepsilon = \pi + \varepsilon (v - \pi)$ at $\varepsilon = 0$, expressed via the
Pontryagin Hamiltonian difference. -/
theorem hasDerivAt_objective2_convexVariation {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi v : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hβ_ne : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0) (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t)
    (hpi_int : IntervalIntegrable pi volume 0 1) (hv_int : IntervalIntegrable v volume 0 1)
    (hpi_rng : ∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1)
    (hv_rng : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun eps ↦ objective2 β κ σ lam (fun t ↦ pi t + eps * (v t - pi t)))
      (∫ t in (0 : ℝ)..1,
        (disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (v t)
          (costate α β σ lam pi t) -
         disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (pi t)
          (costate α β σ lam pi t))) 0 := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let pi_eps e t := pi t + e * (v t - pi t)
  let B t := ∫ u in (0 : ℝ)..t, (v u - pi u) * discountH σ u
  let F e t := objIntegrand2 β κ σ lam (pi_eps e) t
  let F' e t := -(v t - pi t) * β t * (sparingState σ lam t - κ t * controlState σ lam (pi_eps e) t)
    + (1 - pi_eps e t) * β t * (κ t * lam * controlState σ lam (pi_eps e) t * B t)
  have hκ_cont : ContinuousOn κ (Icc 0 1) :=
    (continuousOn_const.sub (hα_cont.div hβ_cont hβ_ne)).congr hκ
  have hB_cont : ContinuousOn B (Icc 0 1) := uIcc_zero_one ▸
    intervalIntegral.continuousOn_primitive_interval' ((hv_int.sub hpi_int).mul_continuousOn
      (uIcc_zero_one.symm ▸ (continuous_discountH σ).continuousOn)) left_mem_uIcc
  let T₁ t := -(v t - pi t) * β t * (sparingState σ lam t - κ t * controlState σ lam pi t)
  let T₂ t := (1 - pi t) * β t * (κ t * lam * controlState σ lam pi t * B t)
  have hT₁_int : Integrable T₁ μ := integrable_Ioc_mul (hpi_int.sub hv_int)
    (hβ_cont.mul ((continuousOn_sparingState σ lam).sub
      (hκ_cont.mul (continuousOn_controlState hpi_int)))) fun t ↦ by dsimp [T₁]; ring
  have hT₂_int : Integrable T₂ μ := integrable_Ioc_mul (intervalIntegrable_const (c := 1).sub
    hpi_int) (hβ_cont.mul (((hκ_cont.mul (continuousOn_const (c := lam))).mul
      (continuousOn_controlState hpi_int)).mul hB_cont)) fun t ↦ by dsimp [T₂]; ring
  have hF'0 : F' 0 = fun t ↦ T₁ t + T₂ t := by
    ext t; dsimp [F', T₁, T₂]; rw [show pi_eps 0 = pi by ext s; simp [pi_eps]]
  have hF_int : ∀ e, Integrable (F e) μ := fun e ↦ integrable_Ioc_mul
    (intervalIntegrable_const (c := 1).sub (hpi_int.add ((hv_int.sub hpi_int).const_mul e)))
    (hβ_cont.mul ((continuousOn_sparingState σ lam).sub (hκ_cont.mul (continuousOn_controlState
      (σ := σ) (lam := lam) (hpi_int.add ((hv_int.sub hpi_int).const_mul e))))))
    fun t ↦ by dsimp [F, pi_eps]; rw [objIntegrand2_def]; ring
  obtain ⟨Mβ, hMβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ_cont
  obtain ⟨Mκ, hMκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ_cont
  let C := Mβ * (1 + Mκ * Real.exp (2 * lam)) + 3 * Mβ * (Mκ * lam * Real.exp (2 * lam))
  have hdiff_le : ∀ u ∈ Icc (0 : ℝ) 1, |v u - pi u| ≤ 1 := fun u hu ↦ abs_le.2
    ⟨by linarith [(hv_rng u hu).1, (hpi_rng u hu).2],
      by linarith [(hv_rng u hu).2, (hpi_rng u hu).1]⟩
  have hpe_le : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e ∈ Ioo (-1 : ℝ) 1, |pi_eps e u| ≤ 2 := fun u hu e he ↦
    abs_le.2 ⟨by nlinarith [(hpi_rng u hu).1, (hv_rng u hu).1, (hv_rng u hu).2, he.1, he.2],
      by nlinarith [(hpi_rng u hu).2, (hv_rng u hu).1, (hv_rng u hu).2, he.1, he.2]⟩
  have h_bound : ∀ᵐ t ∂μ, ∀ e ∈ Ioo (-1 : ℝ) 1, ‖F' e t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht e he ↦ by
      have ht01 := Ioc_subset_Icc_self ht
      have h1pe_le : |1 - pi_eps e t| ≤ 3 := abs_le.2
        ⟨by linarith [abs_le.1 (hpe_le t ht01 e he)], by linarith [abs_le.1 (hpe_le t ht01 e he)]⟩
      have hγ1_le : |sparingState σ lam t| ≤ 1 := by
        rw [abs_of_pos (sparingState_pos σ lam t), sparingState_def, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam) (discountG_nonneg hσ ht01.1 ht01.2)
      have hγ_le : |controlState σ lam (pi_eps e) t| ≤ Real.exp (2 * lam) := by
        rw [abs_of_pos (controlState_pos σ lam (pi_eps e) t), controlState_def, Real.exp_le_exp]
        have := abs_integral_mul_discountH_le (σ := σ) ht01 (by norm_num) (hpe_le · · e he)
        nlinarith [neg_le_abs (∫ u in (0 : ℝ)..t, pi_eps e u * discountH σ u)]
      have hB_le : |B t| ≤ 1 := abs_integral_mul_discountH_le (σ := σ) ht01 zero_le_one hdiff_le
      have hMβ_t := hMβ t ht01; have hMκ_t := hMκ t ht01
      have hMβ_nn : 0 ≤ Mβ := (abs_nonneg _).trans hMβ_t
      have hMκ_nn : 0 ≤ Mκ := (abs_nonneg _).trans hMκ_t
      have h1 : |-(v t - pi t) * β t * (sparingState σ lam t -
          κ t * controlState σ lam (pi_eps e) t)| ≤ Mβ * (1 + Mκ * Real.exp (2 * lam)) := by
        rw [abs_mul, abs_mul, abs_neg]
        refine mul_le_mul ((mul_le_mul (hdiff_le t ht01) hMβ_t (abs_nonneg _) zero_le_one).trans_eq
          (one_mul Mβ)) ((abs_sub _ _).trans ?_) (abs_nonneg _) hMβ_nn
        rw [abs_mul]; exact add_le_add hγ1_le (mul_le_mul hMκ_t hγ_le (abs_nonneg _) hMκ_nn)
      have h2 : |(1 - pi_eps e t) * β t * (κ t * lam * controlState σ lam (pi_eps e) t * B t)| ≤
          3 * Mβ * (Mκ * lam * Real.exp (2 * lam)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlam]
        have h123 := mul_le_mul (mul_le_mul_of_nonneg_right hMκ_t hlam) hγ_le
          (abs_nonneg _) (mul_nonneg hMκ_nn hlam)
        exact mul_le_mul (mul_le_mul h1pe_le hMβ_t (abs_nonneg _) (by norm_num))
          (by simpa using mul_le_mul h123 hB_le (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h_diff : ∀ᵐ t ∂μ, ∀ e ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x ↦ F x t) (F' e t) e :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht e _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ pi t + x * (v t - pi t)) (v t - pi t) e := by
        simpa using (hasDerivAt_const e (pi t)).fun_add ((hasDerivAt_id e).mul_const (v t - pi t))
      have hd1 := (((hasDerivAt_const e (1 : ℝ)).fun_sub hlin).mul_const (β t)).congr_deriv
        (g' := -(v t - pi t) * β t) (by ring)
      have hd2 := (((hasDerivAt_controlState_convexVariation (σ := σ) (lam := lam) hpi_int hv_int
        (Ioc_subset_Icc_self ht) e).const_mul (κ t)).const_sub (sparingState σ lam t)).congr_deriv
          (g' := κ t * lam * controlState σ lam (pi_eps e) t * B t) (by dsimp [B]; ring)
      exact ((hd1.fun_mul hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp [F]; rw [objIntegrand2_def])).congr_deriv
        (by dsimp [F'])
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun e ↦ (hF_int e).aestronglyMeasurable) (hF_int 0)
    (hF'0.symm ▸ (hT₁_int.add hT₂_int).aestronglyMeasurable) h_bound (integrable_const C) h_diff).2
  rw [show (fun eps ↦ objective2 β κ σ lam (pi_eps eps)) = fun eps ↦ ∫ t, F eps t ∂μ by
    ext e; rw [objective2_def, intervalIntegral.integral_of_le zero_le_one]]
  refine hmain.congr_deriv ?_
  let T₂' t := -(costate α β σ lam pi t * controlState σ lam pi t * lam * (v t - pi t) *
    discountH σ t)
  have hT₂'_int : Integrable T₂' μ := integrable_Ioc_mul (hv_int.sub hpi_int)
    ((((continuousOn_costate (σ := σ) (lam := lam) hα_cont hβ_cont hpi_int).mul
      (continuousOn_controlState hpi_int)).mul continuousOn_const).mul
        (continuous_discountH σ).continuousOn).neg fun t ↦ by dsimp [T₂']; ring
  rw [hF'0, integral_add hT₁_int hT₂_int]
  change (∫ t in Ioc (0 : ℝ) 1, T₁ t) + (∫ t in Ioc (0 : ℝ) 1, T₂ t) = _
  dsimp only [T₂, B]
  rw [integral_fubini_costate_swap (σ := σ) (lam := lam) hα_cont hβ_cont hβ_ne hκ hpi_int hv_int,
    ← integral_add hT₁_int hT₂'_int, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp [T₁, T₂']; rw [disclosureHamiltonian_def, disclosureHamiltonian_def]; ring

private lemma isAdmissibleControl_convexComb {pi v : ℝ → ℝ}
    (hpi : IsAdmissibleControl pi) (hv : IsAdmissibleControl v) {eps : ℝ}
    (heps : eps ∈ Icc (0 : ℝ) 1) : IsAdmissibleControl (fun t ↦ pi t + eps * (v t - pi t)) := by
  classical
  obtain ⟨hpi_rng, hpi_int, F₁, hpi_cont⟩ := (isAdmissibleControl_iff).1 hpi
  obtain ⟨hv_rng, hv_int, F₂, hv_cont⟩ := (isAdmissibleControl_iff).1 hv
  refine (isAdmissibleControl_iff).2 ⟨fun t ht ↦ ?_,
    hpi_int.add ((hv_int.sub hpi_int).const_mul eps), F₁ ∪ F₂, fun t ht ↦ ?_⟩
  · rw [show pi t + eps * (v t - pi t) = (1 - eps) * pi t + eps * v t by ring]
    exact ⟨by nlinarith [heps.1, heps.2, (hpi_rng t ht).1, (hv_rng t ht).1],
      by nlinarith [heps.1, heps.2, (hpi_rng t ht).2, (hv_rng t ht).2]⟩
  · have h1 := hpi_cont t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.2 (Finset.mem_union_left F₂ h))⟩
    have h2 := hv_cont t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.2 (Finset.mem_union_right F₁ h))⟩
    exact h1.add (continuousAt_const.mul (h2.sub h1))

/-- **First-order necessary variational inequality for `objective2`**: if `pi` maximizes
`objective2 β κ σ lam` over `IsAdmissibleControl`, then the Hamiltonian directional derivative
against every admissible `v` is non-positive. -/
theorem integral_hamiltonian_diff_nonpos_of_optimal {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi v : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hβ_ne : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0) (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t)
    (hpi : IsAdmissibleControl pi) (hv : IsAdmissibleControl v)
    (hopt : ∀ w, IsAdmissibleControl w → objective2 β κ σ lam w ≤ objective2 β κ σ lam pi) :
    ∫ t in (0 : ℝ)..1,
      (disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (v t) (costate α β σ lam pi t) -
       disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (pi t)
        (costate α β σ lam pi t)) ≤ 0 := by
  obtain ⟨hpi_rng, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hpi
  obtain ⟨hv_rng, hv_int, -⟩ := (isAdmissibleControl_iff).1 hv
  have hf := hasDerivAt_objective2_convexVariation hσ hlam hα_cont hβ_cont
    hβ_ne hκ hpi_int hv_int hpi_rng hv_rng
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with eps heps
  simpa only [slope_def_field, sub_zero, zero_mul, add_zero] using div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hopt _ (isAdmissibleControl_convexComb hpi hv (Ioo_subset_Icc_self heps))))
    heps.1.le

/-- **First-order necessary variational inequality for `objective1`**: companion corollary via
`objective1_eq_objective2`. -/
theorem integral_hamiltonian_diff_nonpos_of_optimal_objective1
    {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi v : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hβ_ne : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0) (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t)
    (hpi : IsAdmissibleControl pi) (hv : IsAdmissibleControl v)
    (hopt : ∀ w, IsAdmissibleControl w → objective1 α β σ lam w ≤ objective1 α β σ lam pi) :
    ∫ t in (0 : ℝ)..1,
      (disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (v t) (costate α β σ lam pi t) -
       disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (pi t)
        (costate α β σ lam pi t)) ≤ 0 :=
  integral_hamiltonian_diff_nonpos_of_optimal hσ hlam hα_cont hβ_cont hβ_ne hκ hpi hv fun w hw ↦ by
    rw [← objective1_eq_objective2 σ lam w hβ_ne hκ, ← objective1_eq_objective2 σ lam pi hβ_ne hκ]
    exact hopt w hw

/-! ### Proposition 1 (Optimality Rule — necessity) and Qualitative Corollary -/

/-- Pointwise Hamiltonian difference in the control variable `u` vs `p`. -/
theorem disclosureHamiltonian_sub (β κ : ℝ → ℝ) (σ lam t γ u p μ : ℝ) (hβ : β t ≠ 0) :
    disclosureHamiltonian β κ σ lam t γ u μ - disclosureHamiltonian β κ σ lam t γ p μ =
      (p - u) * (β t * (sparingState σ lam t - κ t * γ + μ * lam * γ * discountH σ t / β t)) := by
  rw [disclosureHamiltonian_eq β κ σ lam t γ u μ hβ,
    disclosureHamiltonian_eq β κ σ lam t γ p μ hβ]; ring

/-- Algebraic sign characterization of the switching coefficient in `disclosureHamiltonian_eq`
relative to the threshold $\gamma^*_t = \gamma^1_t / (\kappa_t - \lambda h(t) \mu_t / \beta_t)$. -/
theorem disclosureHamiltonian_argmax_iff (β κ : ℝ → ℝ) (σ lam t γ μ : ℝ)
    (hβ : 0 < β t) (hden : 0 < κ t - lam * discountH σ t * μ / β t) :
    (β t * (sparingState σ lam t - κ t * γ + μ * lam * γ * discountH σ t / β t) < 0 ↔
      sparingState σ lam t / (κ t - lam * discountH σ t * μ / β t) < γ) ∧
    (0 < β t * (sparingState σ lam t - κ t * γ + μ * lam * γ * discountH σ t / β t) ↔
      γ < sparingState σ lam t / (κ t - lam * discountH σ t * μ / β t)) ∧
    (β t * (sparingState σ lam t - κ t * γ + μ * lam * γ * discountH σ t / β t) = 0 ↔
      γ = sparingState σ lam t / (κ t - lam * discountH σ t * μ / β t)) := by
  rw [show sparingState σ lam t - κ t * γ + μ * lam * γ * discountH σ t / β t =
      sparingState σ lam t - γ * (κ t - lam * discountH σ t * μ / β t) by ring]
  refine ⟨⟨fun h ↦ (div_lt_iff₀ hden).2 (by nlinarith),
      fun h ↦ mul_neg_of_pos_of_neg hβ (by linarith [(div_lt_iff₀ hden).1 h])⟩,
    ⟨fun h ↦ (lt_div_iff₀ hden).2 (by nlinarith),
      fun h ↦ mul_pos hβ (by linarith [(lt_div_iff₀ hden).1 h])⟩,
    ⟨fun h ↦ (eq_div_iff hden.ne').2 (by nlinarith [(mul_eq_zero.1 h).resolve_left hβ.ne']),
      fun h ↦ by rw [(eq_div_iff hden.ne').1 h, sub_self, mul_zero]⟩⟩

private lemma isAdmissibleControl_spike {pi : ℝ → ℝ} (hpi : IsAdmissibleControl pi)
    (a b c₀ : ℝ) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleControl (fun t ↦ if t ∈ Icc a b then c₀ else pi t) := by
  classical
  obtain ⟨hpi_rng, hpi_int, F, hpi_cont⟩ := (isAdmissibleControl_iff).1 hpi
  have hv_int : IntervalIntegrable (fun t ↦ if t ∈ Icc a b then c₀ else pi t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      show (fun t ↦ if t ∈ Icc a b then c₀ else pi t) = (Icc a b).piecewise (fun _ ↦ c₀) pi by
        ext t; simp [Set.piecewise]]
    exact Integrable.piecewise measurableSet_Icc.nullMeasurableSet
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_const (c := c₀))).integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hpi_int).integrableOn
  refine (isAdmissibleControl_iff).2 ⟨fun t ht ↦ by split_ifs <;> [exact hc₀; exact hpi_rng t ht],
    hv_int, insert a (insert b F), fun t ht ↦ ?_⟩
  have hne : t ≠ a ∧ t ≠ b ∧ t ∉ F := by
    simpa only [Finset.mem_coe, Finset.mem_insert, not_or] using ht.2
  by_cases hmem : t ∈ Icc a b
  · exact (continuousAt_const (y := c₀)).congr (eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hmem.1 hne.1.symm, lt_of_le_of_ne hmem.2 hne.2.1⟩)
      fun s hs ↦ by exact (ite_eq_left_iff.2 fun h ↦ absurd ⟨hs.1.le, hs.2.le⟩ h).symm)
  · exact (hpi_cont t ⟨ht.1, hne.2.2⟩).congr (eventually_of_mem
      (isClosed_Icc.isOpen_compl.mem_nhds hmem) fun s hs ↦ (ite_eq_right_iff.2 (absurd · hs)).symm)

private lemma spike_contradiction {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi c : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hα_cont : ContinuousOn α (Icc 0 1))
    (hβ_cont : ContinuousOn β (Icc 0 1)) (hβ_ne : ∀ s ∈ Icc (0 : ℝ) 1, β s ≠ 0)
    (hκ : ∀ s ∈ Icc (0 : ℝ) 1, κ s = 1 - α s / β s) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective2 β κ σ lam w ≤ objective2 β κ σ lam pi)
    (hc_cont : ContinuousOn c (Icc 0 1))
    (hc_eq : ∀ s, c s = β s * (sparingState σ lam s - κ s * controlState σ lam pi s +
      costate α β σ lam pi s * lam * controlState σ lam pi s * discountH σ s / β s))
    {t c₀ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1)
    (hpi_cont : ContinuousAt pi t) (hpos : 0 < (pi t - c₀) * c t) : False := by
  obtain ⟨-, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hpi
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 <| inter_mem (isOpen_Ioo.mem_nhds ht)
    (((hpi_cont.sub continuousAt_const).mul (hc_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      ).eventually (lt_mem_nhds (by linarith : ((pi t - c₀) * c t) / 2 < (pi t - c₀) * c t)))
  have hIcc_ball : Icc (t - r / 2) (t + r / 2) ⊆ Metric.ball t r := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIcc_sub : Icc (t - r / 2) (t + r / 2) ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ (hr (hIcc_ball hs)).1
  have hle_ab : t - r / 2 ≤ t + r / 2 := by linarith
  have hnonpos := integral_hamiltonian_diff_nonpos_of_optimal hσ hlam hα_cont hβ_cont hβ_ne hκ
    hpi (isAdmissibleControl_spike hpi (t - r / 2) (t + r / 2) c₀ hc₀) hopt
  have h1 : ∫ s in (0 : ℝ)..1,
      (disclosureHamiltonian β κ σ lam s (controlState σ lam pi s)
        (if s ∈ Icc (t - r / 2) (t + r / 2) then c₀ else pi s) (costate α β σ lam pi s) -
       disclosureHamiltonian β κ σ lam s (controlState σ lam pi s) (pi s)
        (costate α β σ lam pi s)) =
      ∫ s in (0 : ℝ)..1,
        (Icc (t - r / 2) (t + r / 2)).indicator (fun s ↦ (pi s - c₀) * c s) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [disclosureHamiltonian_sub β κ σ lam s (controlState σ lam pi s) _ (pi s)
      (costate α β σ lam pi s) (hβ_ne s hs), ← hc_eq s]
    split_ifs with hmem
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, sub_self, zero_mul]
  have hsub : Ioc (0 : ℝ) 1 ∩ Icc (t - r / 2) (t + r / 2) = Icc (t - r / 2) (t + r / 2) :=
    inter_eq_right.2 fun s hs ↦ ⟨(hIcc_sub hs).1, (hIcc_sub hs).2.le⟩
  rw [h1, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Icc,
    hsub, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hle_ab] at hnonpos
  have hconst_le := intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
    (((hpi_int.sub intervalIntegrable_const).mono_set (by
      rw [uIcc_of_le hle_ab, uIcc_zero_one]; exact hIcc_sub.trans Ioo_subset_Icc_self)
      ).mul_continuousOn (by
        rw [uIcc_of_le hle_ab]; exact hc_cont.mono (hIcc_sub.trans Ioo_subset_Icc_self)))
    fun s hs ↦ ((hr (hIcc_ball hs)).2).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_le
  nlinarith [mul_pos hr_pos (half_pos hpos)]

/-- **Proposition 1 (Optimality Rule — necessity)**: at every interior continuity point
$t \in (0, 1)$ of an optimal admissible control $\pi$ for `objective2`, $\pi_t = 1$ whenever
$\gamma^\pi_t > \gamma^*_t$, $\pi_t = 0$ whenever $\gamma^\pi_t < \gamma^*_t$, and $\pi_t$
maximizes the Pontryagin Hamiltonian over $u \in [0, 1]$. -/
theorem proposition1_necessary {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ t ∈ Icc (0 : ℝ) 1, α t < β t) (hβ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < β t)
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective2 β κ σ lam w ≤ objective2 β κ σ lam pi)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpi_cont : ContinuousAt pi t) :
    (switchingCurve α β σ lam pi t < controlState σ lam pi t → pi t = 1) ∧
    (controlState σ lam pi t < switchingCurve α β σ lam pi t → pi t = 0) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) u (costate α β σ lam pi t) ≤
      disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (pi t)
        (costate α β σ lam pi t)) := by
  obtain ⟨hpi_rng, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hpi
  have ht01 := Ioo_subset_Icc_self ht
  have hβ_ne : ∀ s ∈ Icc (0 : ℝ) 1, β s ≠ 0 := fun s hs ↦ (hβ_pos s hs).ne'
  have hκ_cont : ContinuousOn κ (Icc 0 1) :=
    (continuousOn_const.sub (hα_cont.div hβ_cont hβ_ne)).congr hκ
  let c s := β s * (sparingState σ lam s - κ s * controlState σ lam pi s +
    costate α β σ lam pi s * lam * controlState σ lam pi s * discountH σ s / β s)
  have hc_cont : ContinuousOn c (Icc 0 1) := hβ_cont.mul (((continuousOn_sparingState σ lam).sub
    (hκ_cont.mul (continuousOn_controlState hpi_int))).add
    (((((continuousOn_costate (σ := σ) (lam := lam) hα_cont hβ_cont hpi_int).mul
      continuousOn_const).mul (continuousOn_controlState hpi_int)).mul
        (continuous_discountH σ).continuousOn).div hβ_cont hβ_ne))
  have hden : 0 < κ t - lam * discountH σ t * costate α β σ lam pi t / β t := by
    rw [hκ t ht01]
    exact (switchingCurve_pos hσ hlam (fun s hs ↦ (hpi_rng s hs).2) hαβ hβ_pos ht01).1
  have harg := disclosureHamiltonian_argmax_iff β κ σ lam t (controlState σ lam pi t)
    (costate α β σ lam pi t) (hβ_pos t ht01) hden
  rw [show sparingState σ lam t / (κ t - lam * discountH σ t * costate α β σ lam pi t / β t) =
      switchingCurve α β σ lam pi t by rw [switchingCurve_def, hκ t ht01]] at harg
  have h1 : switchingCurve α β σ lam pi t < controlState σ lam pi t → pi t = 1 := fun hlt ↦ by
    by_contra hne
    exact spike_contradiction hσ hlam hα_cont hβ_cont hβ_ne hκ hpi hopt hc_cont (fun _ ↦ rfl)
      ht (right_mem_Icc.2 zero_le_one) hpi_cont
      (mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne (hpi_rng t ht01).2 hne)) (harg.1.2 hlt))
  have h2 : controlState σ lam pi t < switchingCurve α β σ lam pi t → pi t = 0 := fun hlt ↦ by
    by_contra hne
    exact spike_contradiction hσ hlam hα_cont hβ_cont hβ_ne hκ hpi hopt hc_cont (fun _ ↦ rfl)
      ht (left_mem_Icc.2 zero_le_one) hpi_cont
      (mul_pos (sub_pos.2 (lt_of_le_of_ne (hpi_rng t ht01).1 (Ne.symm hne))) (harg.2.1.2 hlt))
  refine ⟨h1, h2, fun u hu ↦ ?_⟩
  rw [← sub_nonpos, disclosureHamiltonian_sub β κ σ lam t (controlState σ lam pi t) u (pi t)
    (costate α β σ lam pi t) (hβ_ne t ht01)]
  rcases lt_trichotomy (controlState σ lam pi t) (switchingCurve α β σ lam pi t) with
    hlt | heq | hgt
  · rw [h2 hlt]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (harg.2.1.2 hlt).le
  · change (pi t - u) * c t ≤ 0; dsimp only [c]; rw [harg.2.2.2 heq, mul_zero]
  · rw [h1 hgt]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) (harg.1.2 hgt).le

/-- **Proposition 1 (Optimality Rule — necessity)** for `objective1`: companion corollary via
`objective1_eq_objective2`. -/
theorem proposition1_necessary_objective1 {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ t ∈ Icc (0 : ℝ) 1, α t < β t) (hβ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < β t)
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective1 α β σ lam w ≤ objective1 α β σ lam pi)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpi_cont : ContinuousAt pi t) :
    (switchingCurve α β σ lam pi t < controlState σ lam pi t → pi t = 1) ∧
    (controlState σ lam pi t < switchingCurve α β σ lam pi t → pi t = 0) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) u (costate α β σ lam pi t) ≤
      disclosureHamiltonian β κ σ lam t (controlState σ lam pi t) (pi t)
        (costate α β σ lam pi t)) :=
  proposition1_necessary hσ hlam hα_cont hβ_cont hαβ hβ_pos hκ hpi (fun w hw ↦ by
    have hβ_ne : ∀ s ∈ Icc (0 : ℝ) 1, β s ≠ 0 := fun s hs ↦ (hβ_pos s hs).ne'
    rw [← objective1_eq_objective2 σ lam w hβ_ne hκ, ← objective1_eq_objective2 σ lam pi hβ_ne hκ]
    exact hopt w hw) ht hpi_cont

/-- **Qualitative Corollary**: at any interior continuity point of an optimal admissible control,
the switching curve provides a positive threshold above which sparing reporting ($\pi_t = 1$)
is forced and below which candid revelation ($\pi_t = 0$) is forced. -/
theorem qualitative_corollary_threshold {α β κ : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hα_cont : ContinuousOn α (Icc 0 1)) (hβ_cont : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ t ∈ Icc (0 : ℝ) 1, α t < β t) (hβ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < β t)
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective2 β κ σ lam w ≤ objective2 β κ σ lam pi)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpi_cont : ContinuousAt pi t) :
    0 < switchingCurve α β σ lam pi t ∧
      (switchingCurve α β σ lam pi t < controlState σ lam pi t → pi t = 1) ∧
      (controlState σ lam pi t < switchingCurve α β σ lam pi t → pi t = 0) :=
  let hp := proposition1_necessary hσ hlam hα_cont hβ_cont hαβ hβ_pos hκ hpi hopt ht hpi_cont
  ⟨(switchingCurve_pos hσ hlam (fun s hs ↦ (((isAdmissibleControl_iff).1 hpi).1 s hs).2) hαβ hβ_pos
    (Ioo_subset_Icc_self ht)).2, hp.1, hp.2.1⟩

/-! ### Theorem 1S (Non-mixing Theorem — Strong Form) and Theorem 1 -/

private lemma Ioo_inter_ball_subset {a b t r : ℝ} (ht : t ∈ Ioo a b) (hr : 0 < r) :
    max a (t - r / 2) < min b (t + r / 2) ∧
      Ioo (max a (t - r / 2)) (min b (t + r / 2)) ⊆ Ioo a b ∩ Metric.ball t r := by
  refine ⟨by simp only [lt_min_iff, max_lt_iff]; exact ⟨⟨ht.1.trans ht.2, by linarith [ht.2]⟩,
    ⟨by linarith [ht.1], by linarith⟩⟩, fun x hx ↦ ⟨⟨(le_max_left _ _).trans_lt hx.1,
      hx.2.trans_le (min_le_left _ _)⟩, ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right a (t - r / 2), hx.1],
    by linarith [min_le_right b (t + r / 2), hx.2]⟩

/-- **Theorem 1S (Strong Non-mixing Theorem — coalescence part)**: when $\alpha < \beta$,
$0 < \beta$, $0 < \sigma$, and $0 < \lambda$ are constant, if $\gamma^\pi_t = \gamma^*_t$ on an
open subinterval $(a, b) \subseteq (0, 1)$, then the co-state vanishes identically on $[a, b]$ and
$\pi = 1$ at every continuity point of $(a, b)$ and almost everywhere on $(a, b)$. -/
theorem theorem1S_coalescence_eq_one {α β σ lam a b : ℝ} {pi : ℝ → ℝ}
    (hαβ : α < β) (hβ : 0 < β) (hσ : 0 < σ) (hlam : 0 < lam)
    (hab : a < b) (hab_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1) (hpi : IsAdmissibleControl pi)
    (hcoal : ∀ t ∈ Ioo a b,
      controlState σ lam pi t = switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t) :
    (∀ t ∈ Icc a b, costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t = 0) ∧
    (∀ t ∈ Ioo a b, ContinuousAt pi t → pi t = 1) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo a b)), pi t = 1) ∧
    (∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), pi t = 1) := by
  obtain ⟨hpi_rng, hpi_int, F, hpi_cont⟩ := (isAdmissibleControl_iff).1 hpi
  let γ := controlState σ lam pi; let μ := costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi
  let M t := -γ t * μ t
  have hab01 : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    closure_Ioo hab.ne ▸ closure_minimal (hab_sub.trans Ioo_subset_Icc_self) isClosed_Icc
  have hM_cont : ContinuousOn M (Icc 0 1) := (continuousOn_controlState hpi_int).neg.mul
    (continuousOn_costate continuousOn_const continuousOn_const hpi_int)
  have hcoal_eq : ∀ t ∈ Ioo a b,
      (β - α) * γ t + lam * discountH σ t * M t = β * sparingState σ lam t := fun t ht ↦ by
    have hden := (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
      (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) (Ioo_subset_Icc_self (hab_sub ht))).1
    have hct := hcoal t ht; rw [switchingCurve_def] at hct
    have hβm := congrArg (β * ·) ((eq_div_iff hden.ne').1 hct)
    dsimp [γ, μ, M] at hβm ⊢; field_simp [hβ.ne'] at hβm ⊢; linarith
  have hM_ode : ∀ t ∈ Ioo a b \ (F : Set ℝ), M t = 0 ∨ etaRatio σ t = lam := fun t ht ↦ by
    have ht01 := hab_sub ht.1; have hpi_at := hpi_cont t ⟨ht01, ht.2⟩
    have hd_γ := hasDerivAt_controlState_of_continuousAt (σ := σ) (lam := lam) hpi_int ht01 hpi_at
    have hd_μ := hasDerivAt_costate_of_continuousAt (α := fun _ ↦ α) (β := fun _ ↦ β)
      (σ := σ) (lam := lam) continuousOn_const continuousOn_const hpi_int ht01 hpi_at
    have hd_M : HasDerivAt M (-(γ t * (β - α) * (1 - pi t))) t :=
      (hd_γ.neg.fun_mul hd_μ).congr_deriv (by dsimp [γ, μ]; ring)
    have hd_LHS := ((hd_γ.const_mul (β - α)).fun_add
      (((hasDerivAt_discountH σ t).const_mul lam).fun_mul hd_M)).congr_deriv
        (g' := -lam * (β - α) * γ t * discountH σ t + lam * discountHDeriv σ t * M t) (by ring)
    have hd_RHS := ((hasDerivAt_sparingState σ lam t).const_mul β).congr_deriv
      (g' := -lam * (β - α) * γ t * discountH σ t - lam ^ 2 * (discountH σ t) ^ 2 * M t) (by
        calc β * (-lam * sparingState σ lam t * discountH σ t)
            = -lam * discountH σ t * (β * sparingState σ lam t) := by ring
          _ = -lam * (β - α) * γ t * discountH σ t - lam ^ 2 * (discountH σ t) ^ 2 * M t := by
              rw [← hcoal_eq t ht.1]; ring)
    have heq_d := (hd_LHS.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ht.1)
      fun s hs ↦ (hcoal_eq s hs).symm)).unique hd_RHS
    have hfac : lam * M t * (lam * (discountH σ t) ^ 2 + discountHDeriv σ t) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with hlamM | hη
    · exact .inl ((mul_eq_zero.1 hlamM).resolve_left hlam.ne')
    · right; rw [etaRatio_def]; field_simp [(discountH_pos hσ ht01.2).ne']; linarith
  have hM_Ioo : ∀ t ∈ Ioo a b, M t = 0 := fun t ht ↦ by
    by_contra hMt
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 <| inter_mem (isOpen_Ioo.mem_nhds ht)
      ((hM_cont.continuousAt (Icc_mem_nhds (hab_sub ht).1 (hab_sub ht).2)).eventually
        (isOpen_ne.mem_nhds hMt))
    obtain ⟨huv, hsub⟩ := Ioo_inter_ball_subset ht hr_pos
    have hinf := (Ioo_infinite huv).sdiff F.finite_toSet
    obtain ⟨x, hx⟩ := hinf.nonempty
    obtain ⟨y, hy⟩ := (hinf.sdiff (Set.finite_singleton x)).nonempty
    have hx' := hsub hx.1; have hy' := hsub hy.1.1
    exact hy.2 ((strictMonoOn_etaRatio_Iio hσ).injOn (hab_sub hy'.1).2 (hab_sub hx'.1).2
      (((hM_ode y ⟨hy'.1, hy.1.2⟩).resolve_left (hr hy'.2).2).trans
        ((hM_ode x ⟨hx'.1, hx.2⟩).resolve_left (hr hx'.2).2).symm))
  have hM_Icc : ∀ t ∈ Icc a b, M t = 0 := Set.EqOn.of_subset_closure hM_Ioo
    (hM_cont.mono hab01) continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  have hμ_Icc : ∀ t ∈ Icc a b, μ t = 0 := fun t ht ↦
    (mul_eq_zero.1 (hM_Icc t ht)).resolve_left (neg_ne_zero.2 (controlState_pos σ lam pi t).ne')
  have hint_full : IntervalIntegrable (fun s ↦ γ s * (β - α) * (1 - pi s)) volume 0 1 := by
    have hc : ContinuousOn (fun s ↦ γ s * (β - α)) (Icc 0 1) :=
      (continuousOn_controlState hpi_int).mul continuousOn_const
    exact ((intervalIntegrable_const (c := (1 : ℝ)).sub hpi_int).continuousOn_mul
      (uIcc_zero_one.symm ▸ hc)).congr fun s _ ↦ by ring
  have hM_int : ∀ t ∈ Icc a b, M t = ∫ s in t..1, γ s * (β - α) * (1 - pi s) := fun t _ ↦ by
    dsimp [M, μ]; rw [costate_def]
    have hγpos : controlState σ lam pi t ≠ 0 := (controlState_pos σ lam pi t).ne'
    calc -controlState σ lam pi t * (-(controlState σ lam pi t)⁻¹ *
            ∫ s in t..1, controlState σ lam pi s * (β - α) * (1 - pi s))
        = (controlState σ lam pi t * (controlState σ lam pi t)⁻¹) *
            ∫ s in t..1, controlState σ lam pi s * (β - α) * (1 - pi s) := by ring
      _ = ∫ s in t..1, γ s * (β - α) * (1 - pi s) := by rw [mul_inv_cancel₀ hγpos, one_mul]
  have hi_ab : IntervalIntegrable (fun s ↦ γ s * (β - α) * (1 - pi s)) volume a b :=
    hint_full.mono_set (by rw [uIcc_of_le hab.le, uIcc_zero_one]; exact hab01)
  have hint_ab : ∫ s in a..b, γ s * (β - α) * (1 - pi s) = 0 := by
    have hb01 := hab01 (right_mem_Icc.2 hab.le)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi_ab (hint_full.mono_set
      (by rw [uIcc_of_le hb01.2, uIcc_zero_one]; exact Icc_subset_Icc_left hb01.1))
    rw [← hM_int a (left_mem_Icc.2 hab.le), ← hM_int b (right_mem_Icc.2 hab.le),
      hM_Icc a (left_mem_Icc.2 hab.le), hM_Icc b (right_mem_Icc.2 hab.le)] at hadd
    linarith
  have h_ae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), pi t = 1 := by
    have hsub : Ioc a b ∪ Ioc b a = Ioc a b := by rw [Ioc_eq_empty (not_lt.2 hab.le), union_empty]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b ∪ Ioc b a)] fun s ↦ γ s * (β - α) * (1 - pi s) := by
      rw [hsub]; refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ mul_nonneg
        (mul_nonneg (controlState_pos σ lam pi s).le (sub_nonneg.2 hαβ.le))
        (sub_nonneg.2 (hpi_rng s (hab01 (Ioc_subset_Icc_self hs))).2)
    have hzero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn hi_ab).1 hint_ab
    rw [hsub] at hzero
    refine (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hzero).mono fun s hs ↦ ?_
    linarith [(mul_eq_zero.1 hs).resolve_left
      (mul_ne_zero (controlState_pos σ lam pi s).ne' (sub_pos.2 hαβ).ne')]
  have h_cont_one : ∀ t ∈ Ioo a b, ContinuousAt pi t → pi t = 1 := fun t ht hpi_at ↦ by
    by_contra hne
    have hlt : pi t < 1 := lt_of_le_of_ne (hpi_rng t (Ioo_subset_Icc_self (hab_sub ht))).2 hne
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 <|
      inter_mem (isOpen_Ioo.mem_nhds ht) (hpi_at.eventually (gt_mem_nhds hlt))
    have hball : Ioo (t - r / 2) (t + r / 2) ⊆ Metric.ball t r := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnb : (ae (volume.restrict (Ioo (t - r / 2) (t + r / 2)))).NeBot := by
      rw [ae_neBot, ne_eq, Measure.restrict_eq_zero]
      exact ((Measure.measure_Ioo_pos volume).2 (by linarith)).ne'
    obtain ⟨s, hs_eq, hs_mem⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset (fun s hs ↦ (hr (hball hs)).1) h_ae).and
        (ae_restrict_mem measurableSet_Ioo)).exists
    exact ((hr (hball hs_mem)).2 : pi s < 1).ne hs_eq
  exact ⟨hμ_Icc, h_cont_one, h_ae, F,
    fun t ht ↦ h_cont_one t ht.1 (hpi_cont t ⟨hab_sub ht.1, ht.2⟩)⟩

/-- **Theorem 1S (Strong Non-mixing Theorem)**: when $\alpha < \beta$, $0 < \beta$, $0 < \sigma$,
and $0 < \lambda$ are constant, no optimal admissible control for `objective2` mixes in $(0, 1)$
on any nondegenerate open subinterval $(a, b) \subseteq (0, 1)$. -/
theorem theorem1S_nonmixing {α β σ lam a b : ℝ} {pi : ℝ → ℝ}
    (hαβ : α < β) (hβ : 0 < β) (hσ : 0 < σ) (hlam : 0 < lam) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam w ≤
      objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam pi)
    (hab : a < b) (hab_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1) :
    (¬ ∀ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) ∧
    ¬ (ContinuousOn pi (Ioo a b) ∧ ∃ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) := by
  have hnot_all : ∀ {u v : ℝ}, u < v → Ioo u v ⊆ Ioo (0 : ℝ) 1 →
      ¬ ∀ t ∈ Ioo u v, pi t ∈ Ioo (0 : ℝ) 1 := fun {u v} huv huv_sub hmix ↦ by
    obtain ⟨hpi_rng, hpi_int, F, hpi_cont⟩ := (isAdmissibleControl_iff).1 hpi
    have hcoal_off : ∀ t ∈ Ioo u v \ (F : Set ℝ), controlState σ lam pi t =
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t := fun t ht ↦ by
      have hp := proposition1_necessary hσ.le hlam.le continuousOn_const continuousOn_const
        (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) (fun _ _ ↦ rfl) hpi hopt
        (huv_sub ht.1) (hpi_cont t ⟨huv_sub ht.1, ht.2⟩)
      rcases lt_trichotomy (controlState σ lam pi t)
          (switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t) with hlt | heq | hgt
      · exact absurd (hp.2.1 hlt) (hmix t ht.1).1.ne'
      · exact heq
      · exact absurd (hp.1 hgt) (hmix t ht.1).2.ne
    have hdiff_cont : ContinuousOn (fun t ↦ controlState σ lam pi t -
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t) (Icc 0 1) := by
      have hμ := continuousOn_costate (α := fun _ ↦ α) (β := fun _ ↦ β)
        (σ := σ) (lam := lam) continuousOn_const continuousOn_const hpi_int
      have hsw_cont : ContinuousOn (switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi) (Icc 0 1) := by
        rw [show switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi = _ from
          funext (switchingCurve_def (fun _ ↦ α) (fun _ ↦ β) σ lam pi)]
        exact (continuousOn_sparingState σ lam).div (continuousOn_const.sub
          (((continuousOn_const.mul (continuous_discountH σ).continuousOn).mul hμ).div_const β))
          fun t ht ↦ (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
            (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) ht).1.ne'
      exact (continuousOn_controlState hpi_int).sub hsw_cont
    have hcoal : ∀ t ∈ Ioo u v, controlState σ lam pi t =
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t := fun t ht ↦ by
      by_contra hne
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 <| inter_mem (isOpen_Ioo.mem_nhds ht)
        ((hdiff_cont.continuousAt (Icc_mem_nhds (huv_sub ht).1 (huv_sub ht).2)).eventually
          (isOpen_ne.mem_nhds (sub_ne_zero.2 hne)))
      obtain ⟨huv', hsub⟩ := Ioo_inter_ball_subset ht hr_pos
      obtain ⟨x, hx⟩ := ((Ioo_infinite huv').sdiff F.finite_toSet).nonempty
      exact (hr (hsub hx.1).2).2 (sub_eq_zero.2 (hcoal_off x ⟨(hsub hx.1).1, hx.2⟩))
    obtain ⟨-, -, -, F', hone⟩ :=
      theorem1S_coalescence_eq_one hαβ hβ hσ hlam huv huv_sub hpi hcoal
    obtain ⟨t, ht⟩ := ((Ioo_infinite huv).sdiff F'.finite_toSet).nonempty
    exact (hmix t ht.1).2.ne (hone t ht)
  refine ⟨hnot_all hab hab_sub, ?_⟩
  rintro ⟨hcont, t, ht, hmem⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 <| inter_mem (isOpen_Ioo.mem_nhds ht)
    ((hcont.continuousAt (isOpen_Ioo.mem_nhds ht)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem))
  have hsub_ball : Ioo (t - r / 2) (t + r / 2) ⊆ Metric.ball t r := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hnot_all (by linarith) (fun s hs ↦ hab_sub (hr (hsub_ball hs)).1)
    fun s hs ↦ (hr (hsub_ball hs)).2

/-- **Theorem 1S (Strong Non-mixing Theorem)** for `objective1`: companion corollary via
`objective1_eq_objective2`. -/
theorem theorem1S_nonmixing_objective1 {α β σ lam a b : ℝ} {pi : ℝ → ℝ}
    (hαβ : α < β) (hβ : 0 < β) (hσ : 0 < σ) (hlam : 0 < lam) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam w ≤
      objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi)
    (hab : a < b) (hab_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1) :
    (¬ ∀ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) ∧
    ¬ (ContinuousOn pi (Ioo a b) ∧ ∃ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) :=
  theorem1S_nonmixing hαβ hβ hσ hlam hpi (fun w hw ↦ by
    rw [← objective1_eq_objective2 σ lam w (fun _ _ ↦ hβ.ne') (fun _ _ ↦ rfl),
      ← objective1_eq_objective2 σ lam pi (fun _ _ ↦ hβ.ne') (fun _ _ ↦ rfl)]
    exact hopt w hw) hab hab_sub

/-- **Theorem 1 (Non-mixing Theorem)** for `objective2`: when constant parameters satisfy
$0 < \alpha < \beta$, $\sigma > 0$, and $\lambda > 0$, no optimal admissible control mixes in
$(0, 1)$ over any nondegenerate open subinterval $(a, b) \subseteq (0, 1)$. -/
theorem theorem1_nonmixing {α β σ lam a b : ℝ} {pi : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α < β) (hσ : 0 < σ) (hlam : 0 < lam) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam w ≤
      objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam pi)
    (hab : a < b) (hab_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1) :
    (¬ ∀ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) ∧
    ¬ (ContinuousOn pi (Ioo a b) ∧ ∃ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) :=
  theorem1S_nonmixing hαβ (hα.trans hαβ) hσ hlam hpi hopt hab hab_sub

/-- **Theorem 1 (Non-mixing Theorem)** for `objective1`: companion corollary via
`objective1_eq_objective2`. -/
theorem theorem1_nonmixing_objective1 {α β σ lam a b : ℝ} {pi : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α < β) (hσ : 0 < σ) (hlam : 0 < lam) (hpi : IsAdmissibleControl pi)
    (hopt : ∀ w, IsAdmissibleControl w → objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam w ≤
      objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi)
    (hab : a < b) (hab_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1) :
    (¬ ∀ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) ∧
    ¬ (ContinuousOn pi (Ioo a b) ∧ ∃ t ∈ Ioo a b, pi t ∈ Ioo (0 : ℝ) 1) :=
  theorem1S_nonmixing_objective1 hαβ (hα.trans hαβ) hσ hlam hpi hopt hab hab_sub

end Papers.arxiv_2210_11315
