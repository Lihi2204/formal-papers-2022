module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Papers.arxiv_2211_03839.ParabolicDefs
public import Papers.arxiv_2211_03839.ZerothOrderDissipative

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4.3: Cauchy Problem Zero-Noise Limit (Theorem 4.4), Transport Limit, and Witnesses

This module completes the formalization of Section 4.3 of Luca Di Persio, Yuri Kondratiev, and
Viktorya Vardanyan, *Diffusion Approximation for Transport Equations with Dissipative Drifts for
Time Dependent Coefficients* (`arXiv:2211.03839v1`):

1. **Feynman–Kac zero-noise limit (`tendsto_feynmanKac_zero`)**: convergence of the expected
   Feynman–Kac functional along local strong solutions of the time-reversed perturbed dissipative
   SDE to the deterministic Feynman–Kac functional along the time-reversed ODE solution, proved
   via Heine–Cantor uniform continuity on the bounded ODE envelope and Theorem 4.3 Part 2.
2. **Theorem 4.4 (`theorem_parabolic_cauchy_uniqueness`, `theorem_transport_cauchy_uniqueness`,
   `theorem_cauchy_dissipativity`, `theorem_cauchy_dissipativity_pde`,
   `theorem_cauchy_dissipativity_autonomous`)**: uniqueness of classical solutions to the parabolic
   and transport Cauchy problems `(3.2.2)` and `(3.3.2)`, and convergence of bounded classical
   solutions $v^\varepsilon$ of $\partial_t v^\varepsilon = L^\varepsilon v^\varepsilon +
   c v^\varepsilon + g$ to the classical solution $v^0$ of the first-order transport Cauchy
   problem $\partial_t v^0 = L^0 v^0 + c v^0 + g$, in ambient probability-space, pure PDE, and
   autonomous forward-SDE forms.
3. **Pure transport equation specialization (`tendsto_transport_expectation_zero`,
   `theorem_transport_equation_limit`)**: the $c \equiv 0$, $g \equiv 0$ case.
4. **Intended-domain non-vacuity witnesses (`witness_nonlinear_dissipative_sde`,
   `witness_cauchy_parabolic_transport`)**: a genuinely non-globally-Lipschitz 2D cubic
   dissipative SDE on `MultiWienerSpace (Fin 2)` and an explicit closed-form 2D time-dependent
   parabolic/transport Cauchy pair satisfying all hypotheses of `theorem_cauchy_dissipativity_pde`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.tendsto_feynmanKac_zero`
* `Papers.arxiv_2211_03839.theorem_parabolic_cauchy_uniqueness`
* `Papers.arxiv_2211_03839.theorem_transport_cauchy_uniqueness`
* `Papers.arxiv_2211_03839.theorem_cauchy_dissipativity`
* `Papers.arxiv_2211_03839.theorem_cauchy_dissipativity_pde`
* `Papers.arxiv_2211_03839.theorem_cauchy_dissipativity_autonomous`
* `Papers.arxiv_2211_03839.tendsto_transport_expectation_zero`
* `Papers.arxiv_2211_03839.theorem_transport_equation_limit`
* `Papers.arxiv_2211_03839.witness_nonlinear_dissipative_sde`
* `Papers.arxiv_2211_03839.witness_cauchy_parabolic_transport`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Private Analytical and Pathwise Helpers -/

section PrivateHelpers

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma denseRange_rat_toNNRealC : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
  (Function.Surjective.denseRange fun x : ℝ≥0 ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
    Rat.denseRange_cast continuous_real_toNNReal

private lemma abs_exp_sub_exp_le {M u v : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have hbound : ∀ w ∈ Set.Iic M, ‖deriv Real.exp w‖ ≤ Real.exp M := fun w hw ↦ by
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos w).le]
    exact Real.exp_le_exp.mpr hw
  have hmv := (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ Real.differentiableAt_exp) hbound hv hu
  simpa only [Real.norm_eq_abs] using hmv

private lemma abs_integral_Ioc_le {φ : ℝ≥0 → ℝ} {C : ℝ} {s : ℝ≥0}
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ r ≤ s, |φ r| ≤ C) :
    |∫ r in Set.Ioc 0 s, φ r ∂nnvolume| ≤ C * (s : ℝ) := by
  have hint : IntegrableOn φ (Set.Ioc 0 s) nnvolume :=
    (hφ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ C) (Set.Ioc 0 s) nnvolume := by
    rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
    exact integrable_const _
  calc |∫ r in Set.Ioc 0 s, φ r ∂nnvolume|
      = ‖∫ r in Set.Ioc 0 s, φ r ∂nnvolume‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in Set.Ioc 0 s, ‖φ r‖ ∂nnvolume := norm_integral_le_integral_norm _
    _ ≤ ∫ _r in Set.Ioc 0 s, C ∂nnvolume :=
        setIntegral_mono_on hint.norm hconst measurableSet_Ioc fun r hr ↦ by
          rw [Real.norm_eq_abs]
          exact hφ_bdd r hr.2
    _ = C * (s : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, mul_comm]

omit [Fintype n] in
private lemma abs_feynmanKacFunctional_le_of_continuous
    {c g f : EuclideanSpace ℝ n → ℝ} {C_c C_g C_f : ℝ}
    (hCc : 0 ≤ C_c) (hCg : 0 ≤ C_g) (hCf : 0 ≤ C_f)
    (hc_cont : Continuous c) (hc_bdd : ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, |g y| ≤ C_g)
    (hf_bdd : ∀ y, |f y| ≤ C_f)
    {t : ℝ≥0} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ω : Ω}
    (hY_cont : Continuous (fun s ↦ Y s ω)) :
    |feynmanKacFunctional c g f t Y ω| ≤
      C_f * Real.exp (C_c * (t : ℝ)) + (t : ℝ) * C_g * Real.exp (C_c * (t : ℝ)) := by
  have hA_le (s : ℝ≥0) (hs : s ≤ t) :
      ∫ r in Set.Ioc 0 s, c (Y r ω) ∂nnvolume ≤ C_c * (t : ℝ) := by
    have h1 := abs_integral_Ioc_le (s := s) (hc_cont.comp hY_cont) fun r _ ↦ hc_bdd (Y r ω)
    exact (le_abs_self _).trans
      (h1.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hCc))
  have hterm1 :
      |f (Y t ω) * Real.exp (∫ r in Set.Ioc 0 t, c (Y r ω) ∂nnvolume)| ≤
        C_f * Real.exp (C_c * (t : ℝ)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hf_bdd _) (Real.exp_le_exp.mpr (hA_le t le_rfl))
      (Real.exp_pos _).le hCf
  have hA_cont : Continuous (fun s : ℝ≥0 ↦ ∫ r in Set.Ioc 0 s, c (Y r ω) ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable fun S ↦
      ((hc_cont.comp hY_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hG_cont : Continuous (fun s : ℝ≥0 ↦
      g (Y s ω) * Real.exp (∫ r in Set.Ioc 0 s, c (Y r ω) ∂nnvolume)) :=
    (hg_cont.comp hY_cont).mul (Real.continuous_exp.comp hA_cont)
  have hterm2 :
      |∫ s in Set.Ioc 0 t,
          g (Y s ω) * Real.exp (∫ r in Set.Ioc 0 s, c (Y r ω) ∂nnvolume) ∂nnvolume| ≤
        (t : ℝ) * C_g * Real.exp (C_c * (t : ℝ)) := by
    have hbd := abs_integral_Ioc_le (s := t) hG_cont
      fun s hs ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hg_bdd _) (Real.exp_le_exp.mpr (hA_le s hs)) (Real.exp_pos _).le hCg
    linarith
  rw [feynmanKacFunctional_apply]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

omit [Fintype n] in
private lemma integrable_feynmanKacFunctional
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c g f : EuclideanSpace ℝ n → ℝ}
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    (t : ℝ≥0) {Y : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω)) :
    Integrable (feynmanKacFunctional c g f t Y) P := by
  obtain ⟨C_c', hCc'⟩ := hc_bdd
  obtain ⟨C_g', hCg'⟩ := hg_bdd
  obtain ⟨C_f', hCf'⟩ := hf_bdd
  let C_c : ℝ := max C_c' 0
  let C_g : ℝ := max C_g' 0
  let C_f : ℝ := max C_f' 0
  let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ r in Set.Ioc 0 s, c (Y r ω) ∂nnvolume
  have hA_pred : IsStronglyPredictable ℱ A :=
    isStronglyPredictable_integral_Ioc (hc_cont.comp_stronglyMeasurable hY_pred)
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ g (Y s ω) * Real.exp (A s ω)
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hg_cont.comp_stronglyMeasurable hY_pred).mul
      (Real.continuous_exp.comp_stronglyMeasurable hA_pred)
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ r in Set.Ioc 0 s, H r ω ∂nnvolume
  have hG_pred : IsStronglyPredictable ℱ G := isStronglyPredictable_integral_Ioc hH_pred
  have hsm : StronglyMeasurable (feynmanKacFunctional c g f t Y) := by
    rw [feynmanKacFunctional_def]
    have h1 : StronglyMeasurable (fun ω ↦ f (Y t ω)) :=
      hf_cont.comp_stronglyMeasurable ((hY_pred.stronglyAdapted t).mono (ℱ.le t))
    have h2 : StronglyMeasurable (fun ω ↦ Real.exp (A t ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable ((hA_pred.stronglyAdapted t).mono (ℱ.le t))
    have h3 : StronglyMeasurable (fun ω ↦ G t ω) := (hG_pred.stronglyAdapted t).mono (ℱ.le t)
    exact (h1.mul h2).add h3
  let B : ℝ := C_f * Real.exp (C_c * (t : ℝ)) + (t : ℝ) * C_g * Real.exp (C_c * (t : ℝ))
  refine Integrable.of_bound hsm.aestronglyMeasurable B ?_
  filter_upwards [hY_cont] with ω hcY
  rw [Real.norm_eq_abs]
  exact abs_feynmanKacFunctional_le_of_continuous (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) hc_cont (fun y ↦ (hCc' y).trans (le_max_left _ _))
    hg_cont (fun y ↦ (hCg' y).trans (le_max_left _ _))
    (fun y ↦ (hCf' y).trans (le_max_left _ _)) hcY

omit [Fintype n] in
private lemma abs_feynmanKacFunctional_sub_le
    {c g f : EuclideanSpace ℝ n → ℝ} {C_c C_g C_f γ : ℝ}
    (hCc : 0 ≤ C_c) (hCg : 0 ≤ C_g) (hCf : 0 ≤ C_f) (hγ : 0 ≤ γ)
    (hc_cont : Continuous c) (hc_bdd : ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, |g y| ≤ C_g)
    (hf_bdd : ∀ y, |f y| ≤ C_f)
    {t : ℝ≥0} {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ω : Ω}
    (hY_cont : Continuous (fun s ↦ Y s ω)) (hZ_cont : Continuous (fun s ↦ Z s ω))
    (hf_close : |f (Y t ω) - f (Z t ω)| ≤ γ)
    (hg_close : ∀ s ≤ t, |g (Y s ω) - g (Z s ω)| ≤ γ)
    (hc_close : ∀ s ≤ t, |c (Y s ω) - c (Z s ω)| ≤ γ) :
    |feynmanKacFunctional c g f t Y ω - feynmanKacFunctional c g f t Z ω| ≤
      γ * (Real.exp (C_c * (t : ℝ)) * (1 + (t : ℝ) + (C_f + (t : ℝ) * C_g) * (t : ℝ))) := by
  let E_c : ℝ := Real.exp (C_c * (t : ℝ))
  let AY : ℝ≥0 → ℝ := fun s ↦ ∫ r in Set.Ioc 0 s, c (Y r ω) ∂nnvolume
  let AZ : ℝ≥0 → ℝ := fun s ↦ ∫ r in Set.Ioc 0 s, c (Z r ω) ∂nnvolume
  have hAY_cont : Continuous AY := continuous_integral_Ioc_of_forall_integrable fun S ↦
    ((hc_cont.comp hY_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hAZ_cont : Continuous AZ := continuous_integral_Ioc_of_forall_integrable fun S ↦
    ((hc_cont.comp hZ_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hAY_le (s : ℝ≥0) (hs : s ≤ t) : AY s ≤ C_c * (t : ℝ) :=
    (le_abs_self _).trans ((abs_integral_Ioc_le (hc_cont.comp hY_cont) fun r _ ↦
      hc_bdd _).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hCc))
  have hAZ_le (s : ℝ≥0) (hs : s ≤ t) : AZ s ≤ C_c * (t : ℝ) :=
    (le_abs_self _).trans ((abs_integral_Ioc_le (hc_cont.comp hZ_cont) fun r _ ↦
      hc_bdd _).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hCc))
  have hA_sub (s : ℝ≥0) (hs : s ≤ t) : |AY s - AZ s| ≤ γ * (t : ℝ) := by
    have hY_int : IntegrableOn (fun r ↦ c (Y r ω)) (Set.Ioc 0 s) nnvolume :=
      ((hc_cont.comp hY_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hZ_int : IntegrableOn (fun r ↦ c (Z r ω)) (Set.Ioc 0 s) nnvolume :=
      ((hc_cont.comp hZ_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have heq : AY s - AZ s = ∫ r in Set.Ioc 0 s, (c (Y r ω) - c (Z r ω)) ∂nnvolume :=
      (integral_sub hY_int hZ_int).symm
    rw [heq]
    have h1 := abs_integral_Ioc_le ((hc_cont.comp hY_cont).sub (hc_cont.comp hZ_cont))
      fun r hr ↦ hc_close r (hr.trans hs)
    exact h1.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hγ)
  have hexp_sub (s : ℝ≥0) (hs : s ≤ t) :
      |Real.exp (AY s) - Real.exp (AZ s)| ≤ E_c * (γ * (t : ℝ)) :=
    (abs_exp_sub_exp_le (hAY_le s hs) (hAZ_le s hs)).trans
      (mul_le_mul_of_nonneg_left (hA_sub s hs) (Real.exp_pos _).le)
  have hterm1 :
      |f (Y t ω) * Real.exp (AY t) - f (Z t ω) * Real.exp (AZ t)| ≤
        γ * E_c + C_f * (E_c * (γ * (t : ℝ))) := by
    have hsplit : f (Y t ω) * Real.exp (AY t) - f (Z t ω) * Real.exp (AZ t) =
        (f (Y t ω) - f (Z t ω)) * Real.exp (AY t) +
          f (Z t ω) * (Real.exp (AY t) - Real.exp (AZ t)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hf_close (Real.exp_le_exp.mpr (hAY_le t le_rfl)) (Real.exp_pos _).le hγ
    · rw [abs_mul]
      exact mul_le_mul (hf_bdd _) (hexp_sub t le_rfl) (abs_nonneg _) hCf
  have hGY_cont : Continuous (fun s ↦ g (Y s ω) * Real.exp (AY s)) :=
    (hg_cont.comp hY_cont).mul (Real.continuous_exp.comp hAY_cont)
  have hGZ_cont : Continuous (fun s ↦ g (Z s ω) * Real.exp (AZ s)) :=
    (hg_cont.comp hZ_cont).mul (Real.continuous_exp.comp hAZ_cont)
  have hterm2 :
      |(∫ s in Set.Ioc 0 t, g (Y s ω) * Real.exp (AY s) ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, g (Z s ω) * Real.exp (AZ s) ∂nnvolume)| ≤
        (γ * E_c + C_g * (E_c * (γ * (t : ℝ)))) * (t : ℝ) := by
    have hY_int : IntegrableOn (fun s ↦ g (Y s ω) * Real.exp (AY s)) (Set.Ioc 0 t) nnvolume :=
      (hGY_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hZ_int : IntegrableOn (fun s ↦ g (Z s ω) * Real.exp (AZ s)) (Set.Ioc 0 t) nnvolume :=
      (hGZ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← integral_sub hY_int hZ_int]
    refine abs_integral_Ioc_le (hGY_cont.sub hGZ_cont) fun s hs ↦ ?_
    have hsplit : g (Y s ω) * Real.exp (AY s) - g (Z s ω) * Real.exp (AZ s) =
        (g (Y s ω) - g (Z s ω)) * Real.exp (AY s) +
          g (Z s ω) * (Real.exp (AY s) - Real.exp (AZ s)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hg_close s hs) (Real.exp_le_exp.mpr (hAY_le s hs)) (Real.exp_pos _).le hγ
    · rw [abs_mul]
      exact mul_le_mul (hg_bdd _) (hexp_sub s hs) (abs_nonneg _) hCg
  rw [feynmanKacFunctional_apply, feynmanKacFunctional_apply]
  have hsub :
      (f (Y t ω) * Real.exp (AY t) + ∫ s in Set.Ioc 0 t, g (Y s ω) * Real.exp (AY s) ∂nnvolume) -
      (f (Z t ω) * Real.exp (AZ t) + ∫ s in Set.Ioc 0 t, g (Z s ω) * Real.exp (AZ s) ∂nnvolume) =
      (f (Y t ω) * Real.exp (AY t) - f (Z t ω) * Real.exp (AZ t)) +
      ((∫ s in Set.Ioc 0 t, g (Y s ω) * Real.exp (AY s) ∂nnvolume) -
        (∫ s in Set.Ioc 0 t, g (Z s ω) * Real.exp (AZ s) ∂nnvolume)) := by ring
  change |(f (Y t ω) * Real.exp (AY t) +
      ∫ s in Set.Ioc 0 t, g (Y s ω) * Real.exp (AY s) ∂nnvolume) -
    (f (Z t ω) * Real.exp (AZ t) +
      ∫ s in Set.Ioc 0 t, g (Z s ω) * Real.exp (AZ s) ∂nnvolume)| ≤ _
  rw [hsub]
  calc |(f (Y t ω) * Real.exp (AY t) - f (Z t ω) * Real.exp (AZ t)) +
          ((∫ s in Set.Ioc 0 t, g (Y s ω) * Real.exp (AY s) ∂nnvolume) -
            (∫ s in Set.Ioc 0 t, g (Z s ω) * Real.exp (AZ s) ∂nnvolume))|
      ≤ |f (Y t ω) * Real.exp (AY t) - f (Z t ω) * Real.exp (AZ t)| +
          |(∫ s in Set.Ioc 0 t, g (Y s ω) * Real.exp (AY s) ∂nnvolume) -
            (∫ s in Set.Ioc 0 t, g (Z s ω) * Real.exp (AZ s) ∂nnvolume)| := abs_add_le _ _
    _ ≤ (γ * E_c + C_f * (E_c * (γ * (t : ℝ)))) +
          (γ * E_c + C_g * (E_c * (γ * (t : ℝ)))) * (t : ℝ) := add_le_add hterm1 hterm2
    _ = γ * (E_c * (1 + (t : ℝ) + (C_f + (t : ℝ) * C_g) * (t : ℝ))) := by ring

private lemma exists_isLocalPerturbedSDESolution_rev_all_eps
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {T t : ℝ≥0} (ht : t ≤ T) {K_T k : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ j : ι, Measurable (Function.uncurry (σ j)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (hellip : IsUniformlyElliptic T k σ)
    (x : EuclideanSpace ℝ n) (ε : ℝ) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        (revDrift b t) (revDiffusion σ t) ε (fun _ ↦ x) X := by
  let σ_ε : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun j s y ↦ ε • revDiffusion σ t j s y
  have hσ_ε_meas (j : ι) : Measurable (Function.uncurry (σ_ε j)) := by
    have heq : Function.uncurry (σ_ε j) = fun p ↦ ε • Function.uncurry (revDiffusion σ t j) p :=
      rfl
    rw [heq]
    exact (continuous_const_smul ε).measurable.comp (measurable_uncurry_revDiffusion hσ_meas t j)
  have hdiss_ε (S : ℝ≥0) :
      ∃ K_S : ℝ, HasDissipativeCoeff S K_S (revDrift b t) σ_ε := by
    let C : ℝ := K_T ^ 2 + ε ^ 2 * ((Fintype.card n : ℝ) * k ^ 2)
    refine ⟨Real.sqrt C, hasDissipativeCoeff_iff.mpr ⟨Real.sqrt_nonneg _, fun s hs y ↦ ?_⟩⟩
    have hC_nn : 0 ≤ C := by positivity
    rw [Real.sq_sqrt hC_nn]
    have h1 := (hdiss.revCoeff ht S).inner_drift_le hs y
    have h2 : diffusionNormSq σ_ε s y = ε ^ 2 * diffusionNormSq (revDiffusion σ t) s y := by
      simp only [diffusionNormSq_apply, σ_ε, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]
    have h3 : diffusionNormSq (revDiffusion σ t) s y ≤ (Fintype.card n : ℝ) * k ^ 2 :=
      (hellip.revDiffusion ht S).diffusionNormSq_le hs y
    have h4 : 1 ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    have h5 : ε ^ 2 * diffusionNormSq (revDiffusion σ t) s y ≤
        ε ^ 2 * ((Fintype.card n : ℝ) * k ^ 2) * (1 + ‖y‖ ^ 2) := by
      calc ε ^ 2 * diffusionNormSq (revDiffusion σ t) s y
          ≤ ε ^ 2 * ((Fintype.card n : ℝ) * k ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
        _ = ε ^ 2 * ((Fintype.card n : ℝ) * k ^ 2) * 1 := (mul_one _).symm
        _ ≤ ε ^ 2 * ((Fintype.card n : ℝ) * k ^ 2) * (1 + ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
    dsimp only [C]
    linarith
  have hloc_ε (S : ℝ≥0) (M : ℝ) (hM : 0 ≤ M) :
      ∃ L_MS : ℝ, HasLocalLipschitzCoeff S M L_MS (revDrift b t) σ_ε := by
    obtain ⟨L, hL⟩ := hloc M hM
    have hLr := hL.revCoeff ht S
    rw [hasLocalLipschitzCoeff_iff] at hLr
    refine ⟨max 1 |ε| * L, hasLocalLipschitzCoeff_iff.mpr
      ⟨mul_nonneg (zero_le_one.trans (le_max_left _ _)) hLr.1, fun s hs y z hy hz ↦ ?_⟩⟩
    have hdist : diffusionDistSq σ_ε σ_ε s y z =
        ε ^ 2 * diffusionDistSq (revDiffusion σ t) (revDiffusion σ t) s y z := by
      simp only [diffusionDistSq_apply, σ_ε, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, ← Finset.mul_sum]
    rw [hdist, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq_eq_abs]
    have hbase := hLr.2 s hs y z hy hz
    have h1 : ‖revDrift b t s y - revDrift b t s z‖ ≤
        max 1 |ε| * ‖revDrift b t s y - revDrift b t s z‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    have h2 : |ε| * Real.sqrt (diffusionDistSq (revDiffusion σ t) (revDiffusion σ t) s y z) ≤
        max 1 |ε| * Real.sqrt (diffusionDistSq (revDiffusion σ t) (revDiffusion σ t) s y z) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    calc ‖revDrift b t s y - revDrift b t s z‖ +
            |ε| * Real.sqrt (diffusionDistSq (revDiffusion σ t) (revDiffusion σ t) s y z)
        ≤ max 1 |ε| * (‖revDrift b t s y - revDrift b t s z‖ +
            Real.sqrt (diffusionDistSq (revDiffusion σ t) (revDiffusion σ t) s y z)) := by linarith
      _ ≤ max 1 |ε| * (L * ‖y - z‖) :=
          mul_le_mul_of_nonneg_left hbase (zero_le_one.trans (le_max_left _ _))
      _ = max 1 |ε| * L * ‖y - z‖ := by ring
  obtain ⟨X, hX⟩ := exists_isLocalPerturbedSDESolution_dissipative hW hW_cont
    (measurable_uncurry_revDrift hb_meas t) hσ_ε_meas hdiss_ε hloc_ε (ε := 1) (by norm_num)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x))
  refine ⟨X, ?_⟩
  rw [isLocalPerturbedSDESolution_iff] at hX ⊢
  have heq (j : ι) (i : n) :
      (fun s ω ↦ (1 : ℝ) * (σ_ε j s (X s ω)).ofLp i) =
        fun s ω ↦ ε * (revDiffusion σ t j s (X s ω)).ofLp i := by
    ext s ω
    simp [σ_ε]
  simpa only [heq] using hX

private lemma exists_isLocalODESolution_rev
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (x : EuclideanSpace ℝ n) :
    ∃ x_t : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsLocalODESolution ℱ P (revDrift b t) (fun _ ↦ x) x_t :=
  exists_isLocalODESolution_dissipative (measurable_uncurry_revDrift hb_meas t)
    (fun S ↦ ⟨K_T, (hasDissipativeCoeff_iff.mp (hdiss.revCoeff ht S)).1,
      fun s hs y ↦ (hdiss.revCoeff ht S).inner_drift_le hs y⟩)
    (fun S M hM ↦ by
      obtain ⟨L, hL⟩ := hloc M hM
      exact ⟨L, (hasLocalLipschitzCoeff_iff.mp (hL.revCoeff ht S)).1,
        fun s hs y z hy hz ↦ (hL.revCoeff ht S).norm_drift_sub_le hs hy hz⟩)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x))

end PrivateHelpers

/-! ### 2. Feynman–Kac Zero-Noise Limit -/

section FeynmanKacLimit

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Feynman–Kac zero-noise limit**: under dissipativity and local Lipschitz continuity on
$[0, T]$ with bounded continuous $c, g, f$, the expectation of `feynmanKacFunctional c g f t (X ε)`
along local strong solutions of the time-reversed perturbed SDE starting at $x$ converges as
$\varepsilon \to 0$ to the expectation along the time-reversed unperturbed ODE solution. -/
theorem tendsto_feynmanKac_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {T t : ℝ≥0} (ht : t ≤ T) {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {c g f : EuclideanSpace ℝ n → ℝ}
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {x : EuclideanSpace ℝ n}
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x_t : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        (revDrift b t) (revDiffusion σ t) ε (fun _ ↦ x) (X ε))
    (hx : IsLocalODESolution ℱ P (revDrift b t) (fun _ ↦ x) x_t) :
    Tendsto (fun ε : ℝ ↦ ∫ ω, feynmanKacFunctional c g f t (X ε) ω ∂P) (𝓝 0)
      (𝓝 (∫ ω, feynmanKacFunctional c g f t x_t ω ∂P)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨C_c', hCc'⟩ := hc_bdd
  obtain ⟨C_g', hCg'⟩ := hg_bdd
  obtain ⟨C_f', hCf'⟩ := hf_bdd
  let C_c : ℝ := max C_c' 0
  let C_g : ℝ := max C_g' 0
  let C_f : ℝ := max C_f' 0
  have hCc : 0 ≤ C_c := le_max_right _ _
  have hCg : 0 ≤ C_g := le_max_right _ _
  have hCf : 0 ≤ C_f := le_max_right _ _
  have hc_le (y : EuclideanSpace ℝ n) : |c y| ≤ C_c := (hCc' y).trans (le_max_left _ _)
  have hg_le (y : EuclideanSpace ℝ n) : |g y| ≤ C_g := (hCg' y).trans (le_max_left _ _)
  have hf_le (y : EuclideanSpace ℝ n) : |f y| ≤ C_f := (hCf' y).trans (le_max_left _ _)
  let E_c : ℝ := Real.exp (C_c * (t : ℝ))
  let B : ℝ := C_f * E_c + (t : ℝ) * C_g * E_c
  have hB_nn : 0 ≤ B := by positivity
  -- Deterministic pathwise envelope for x_t on [0, t]
  have hdiss_rev : HasDissipativeCoeff t K_T (revDrift b t) (revDiffusion σ t) :=
    hdiss.revCoeff ht t
  have hode_sq := norm_ode_sq_le_of_bounded_init (T := t) (R := ‖x‖)
    (fun s hs y ↦ hdiss_rev.inner_drift_le hs y) (.of_forall fun _ ↦ le_rfl) hx
  let R_t : ℝ := Real.sqrt ((1 + ‖x‖ ^ 2) * Real.exp (2 * K_T ^ 2 * (t : ℝ)))
  have hRt_nn : 0 ≤ R_t := Real.sqrt_nonneg _
  have hode_bdd : ∀ᵐ ω ∂P, ∀ s ≤ t, ‖x_t s ω‖ ≤ R_t := by
    filter_upwards [hode_sq] with ω hω s hs
    have hexp : Real.exp (2 * K_T ^ 2 * (s : ℝ)) ≤ Real.exp (2 * K_T ^ 2 * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (by positivity))
    have hsq : ‖x_t s ω‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * Real.exp (2 * K_T ^ 2 * (t : ℝ)) := by
      have h1 := hω s hs
      have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (x_t s ω))]
    exact Real.sqrt_le_sqrt hsq
  -- Uniform continuity of c, g, f on closedBall 0 (R_t + 1)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ n) (R_t + 1)) :=
    isCompact_closedBall 0 (R_t + 1)
  have hf_uc := hcomp.uniformContinuousOn_of_continuous hf_cont.continuousOn
  have hg_uc := hcomp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hc_uc := hcomp.uniformContinuousOn_of_continuous hc_cont.continuousOn
  have hx_int : Integrable (feynmanKacFunctional c g f t x_t) P :=
    integrable_feynmanKacFunctional hc_cont ⟨C_c, hc_le⟩ hg_cont ⟨C_g, hg_le⟩
      hf_cont ⟨C_f, hf_le⟩ t (isLocalODESolution_iff.mp hx).2.1
      (isLocalODESolution_iff.mp hx).2.2.1
  rw [Metric.tendsto_nhds]
  intro η hη
  let K : ℝ := E_c * (1 + (t : ℝ) + (C_f + (t : ℝ) * C_g) * (t : ℝ))
  have hK_pos : 0 < K := mul_pos (Real.exp_pos _) (by positivity)
  let γ : ℝ := η / (2 * K)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨δ_f, hδ_f, hδ_f_spec⟩ := Metric.uniformContinuousOn_iff.mp hf_uc γ hγ_pos
  obtain ⟨δ_g, hδ_g, hδ_g_spec⟩ := Metric.uniformContinuousOn_iff.mp hg_uc γ hγ_pos
  obtain ⟨δ_c, hδ_c, hδ_c_spec⟩ := Metric.uniformContinuousOn_iff.mp hc_uc γ hγ_pos
  let δ : ℝ := min (min (min δ_f δ_g) δ_c) 1 / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have h1 : min (min (min δ_f δ_g) δ_c) 1 ≤ 1 := min_le_right _ _
    dsimp only [δ]; linarith
  have hδ_lt_f : δ < δ_f := by
    have h1 : min (min (min δ_f δ_g) δ_c) 1 ≤ δ_f :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    dsimp only [δ]; linarith
  have hδ_lt_g : δ < δ_g := by
    have h1 : min (min (min δ_f δ_g) δ_c) 1 ≤ δ_g :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    dsimp only [δ]; linarith
  have hδ_lt_c : δ < δ_c := by
    have h1 : min (min (min δ_f δ_g) δ_c) 1 ≤ δ_c :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [δ]; linarith
  -- Apply Theorem 4.3 Part 2 to the time-reversed coefficients
  have hprob_lim := theorem_zeroth_order_dissipative_part2_of_le hW hW_cont
    (measurable_uncurry_revDrift hb_meas t)
    (fun k ↦ measurable_uncurry_revDiffusion hσ_meas t k)
    hdiss_rev
    (fun M hM ↦ by
      obtain ⟨L, hL⟩ := hloc M hM
      exact ⟨L, hL.revCoeff ht t⟩)
    hX hx le_rfl hδ_pos
  have hnbhd := Metric.tendsto_nhds.mp hprob_lim (η / (2 * (2 * B + 1))) (by positivity)
  have hnbhd1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    exact Filter.mem_of_superset hmem fun ε hε ↦ abs_le.mpr hε
  filter_upwards [hnbhd, hnbhd1] with ε hε_prob hε1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hε_prob
  have hX_int : Integrable (feynmanKacFunctional c g f t (X ε)) P :=
    integrable_feynmanKacFunctional hc_cont ⟨C_c, hc_le⟩ hg_cont ⟨C_g, hg_le⟩
      hf_cont ⟨C_f, hf_le⟩ t (isLocalPerturbedSDESolution_iff.mp (hX ε hε1)).2.1
      (isLocalPerturbedSDESolution_iff.mp (hX ε hε1)).2.2.1
  -- Countable rational sup event E_ε (measurable, a.e. contained in the sup > δ event)
  let E_ε : Set Ω :=
    ⋃ q : ℚ, {ω | δ < ‖X ε (min (q : ℝ).toNNReal t) ω - x_t (min (q : ℝ).toNNReal t) ω‖}
  have hE_meas : MeasurableSet E_ε := by
    refine MeasurableSet.iUnion fun q ↦ ?_
    let s : ℝ≥0 := min (q : ℝ).toNNReal t
    have hX_m : Measurable (X ε s) :=
      (((isLocalPerturbedSDESolution_iff.mp (hX ε hε1)).2.1.stronglyAdapted s).mono
        (ℱ.le s)).measurable
    have hx_m : Measurable (x_t s) :=
      (((isLocalODESolution_iff.mp hx).2.1.stronglyAdapted s).mono (ℱ.le s)).measurable
    exact measurableSet_lt measurable_const (hX_m.sub hx_m).norm
  have hE_sub : (E_ε : Set Ω) ≤ᵐ[P]
      {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x_t s ω‖) '' Set.Icc 0 t)} := by
    filter_upwards [(isLocalPerturbedSDESolution_iff.mp (hX ε hε1)).2.2.1,
      (isLocalODESolution_iff.mp hx).2.2.1] with ω hcX hcx hmem
    simp only [E_ε, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hbdd : BddAbove ((fun s ↦ ‖X ε s ω - x_t s ω‖) '' Set.Icc 0 t) :=
      (isCompact_Icc.image (hcX.sub hcx).norm).bddAbove
    exact lt_of_lt_of_le hq
      (le_csSup hbdd ⟨min (q : ℝ).toNNReal t, ⟨zero_le, min_le_right _ _⟩, rfl⟩)
  have hE_le : P.real E_ε ≤
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x_t s ω‖) '' Set.Icc 0 t)} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hE_sub)
  -- Pointwise a.e. domination of |F_ε - F_0|
  have hdom : ∀ᵐ ω ∂P,
      |feynmanKacFunctional c g f t (X ε) ω - feynmanKacFunctional c g f t x_t ω| ≤
        η / 2 + E_ε.indicator (fun _ ↦ 2 * B) ω := by
    filter_upwards [(isLocalPerturbedSDESolution_iff.mp (hX ε hε1)).2.2.1,
      (isLocalODESolution_iff.mp hx).2.2.1, hode_bdd] with ω hcX hcx hode
    by_cases hmem : ω ∈ E_ε
    · rw [Set.indicator_of_mem hmem]
      have h1 := abs_feynmanKacFunctional_le_of_continuous (t := t) hCc hCg hCf hc_cont hc_le
        hg_cont hg_le hf_le hcX
      have h2 := abs_feynmanKacFunctional_le_of_continuous (t := t) hCc hCg hCf hc_cont hc_le
        hg_cont hg_le hf_le hcx
      have htri : |feynmanKacFunctional c g f t (X ε) ω - feynmanKacFunctional c g f t x_t ω| ≤
          |feynmanKacFunctional c g f t (X ε) ω| + |feynmanKacFunctional c g f t x_t ω| :=
        abs_sub _ _
      dsimp only [B, E_c] at *
      linarith
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have hrat_le (q : ℚ) :
          ‖X ε (min (q : ℝ).toNNReal t) ω - x_t (min (q : ℝ).toNNReal t) ω‖ ≤ δ := by
        by_contra hgt
        exact hmem (Set.mem_iUnion.mpr ⟨q, not_le.mp hgt⟩)
      have hall_le (s : ℝ≥0) (hs : s ≤ t) : ‖X ε s ω - x_t s ω‖ ≤ δ := by
        have hcont_m : Continuous (fun r : ℝ≥0 ↦ ‖X ε (min r t) ω - x_t (min r t) ω‖) :=
          ((hcX.comp (continuous_id.min continuous_const)).sub
            (hcx.comp (continuous_id.min continuous_const))).norm
        have hclosed : IsClosed {r : ℝ≥0 | ‖X ε (min r t) ω - x_t (min r t) ω‖ ≤ δ} :=
          isClosed_le hcont_m continuous_const
        have hsub : Set.range (fun q : ℚ ↦ (q : ℝ).toNNReal) ⊆
            {r : ℝ≥0 | ‖X ε (min r t) ω - x_t (min r t) ω‖ ≤ δ} := by
          rintro _ ⟨q, rfl⟩
          exact hrat_le q
        have hcl := closure_mono hsub
        rw [denseRange_rat_toNNRealC.closure_eq, hclosed.closure_eq] at hcl
        have hmem_all : s ∈ {r : ℝ≥0 | ‖X ε (min r t) ω - x_t (min r t) ω‖ ≤ δ} :=
          hcl (Set.mem_univ s)
        simpa only [Set.mem_ofPred_eq, min_eq_left hs] using hmem_all
      have hmem_ball_x (s : ℝ≥0) (hs : s ≤ t) :
          x_t s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) (R_t + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hode s hs]
      have hmem_ball_X (s : ℝ≥0) (hs : s ≤ t) :
          X ε s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) (R_t + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖X ε s ω‖ ≤ ‖X ε s ω - x_t s ω‖ + ‖x_t s ω‖ := norm_le_norm_sub_add _ _
        linarith [hall_le s hs, hode s hs]
      have hf_cl : |f (X ε t ω) - f (x_t t ω)| ≤ γ := by
        have h := hδ_f_spec (X ε t ω) (hmem_ball_X t le_rfl) (x_t t ω) (hmem_ball_x t le_rfl)
          (by rw [dist_eq_norm]; exact (hall_le t le_rfl).trans_lt hδ_lt_f)
        rw [Real.dist_eq] at h; exact h.le
      have hg_cl (s : ℝ≥0) (hs : s ≤ t) : |g (X ε s ω) - g (x_t s ω)| ≤ γ := by
        have h := hδ_g_spec (X ε s ω) (hmem_ball_X s hs) (x_t s ω) (hmem_ball_x s hs)
          (by rw [dist_eq_norm]; exact (hall_le s hs).trans_lt hδ_lt_g)
        rw [Real.dist_eq] at h; exact h.le
      have hc_cl (s : ℝ≥0) (hs : s ≤ t) : |c (X ε s ω) - c (x_t s ω)| ≤ γ := by
        have h := hδ_c_spec (X ε s ω) (hmem_ball_X s hs) (x_t s ω) (hmem_ball_x s hs)
          (by rw [dist_eq_norm]; exact (hall_le s hs).trans_lt hδ_lt_c)
        rw [Real.dist_eq] at h; exact h.le
      have hdiff := abs_feynmanKacFunctional_sub_le hCc hCg hCf hγ_pos.le hc_cont hc_le
        hg_cont hg_le hf_le hcX hcx hf_cl hg_cl hc_cl
      have hcalc :
          γ * (Real.exp (C_c * (t : ℝ)) * (1 + (t : ℝ) + (C_f + (t : ℝ) * C_g) * (t : ℝ))) =
          η / 2 := by
        dsimp only [γ, K, E_c]
        have hK_ne : Real.exp (C_c * (t : ℝ)) *
            (1 + (t : ℝ) + (C_f + (t : ℝ) * C_g) * (t : ℝ)) ≠ 0 := hK_pos.ne'
        field_simp [hK_ne]
      exact hdiff.trans_eq hcalc
  have hint_rhs : Integrable (fun ω ↦ η / 2 + E_ε.indicator (fun _ ↦ 2 * B) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hE_meas)
  have hint_le : ∫ ω, |feynmanKacFunctional c g f t (X ε) ω -
      feynmanKacFunctional c g f t x_t ω| ∂P ≤ η / 2 + (2 * B) * P.real E_ε := by
    calc ∫ ω, |feynmanKacFunctional c g f t (X ε) ω - feynmanKacFunctional c g f t x_t ω| ∂P
        ≤ ∫ ω, (η / 2 + E_ε.indicator (fun _ ↦ 2 * B) ω) ∂P :=
          integral_mono_ae (hX_int.sub hx_int).abs hint_rhs hdom
      _ = (∫ _ω, η / 2 ∂P) + ∫ ω, E_ε.indicator (fun _ ↦ 2 * B) ω ∂P :=
          integral_add (integrable_const _) ((integrable_const _).indicator hE_meas)
      _ = η / 2 + (2 * B) * P.real E_ε := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
            smul_eq_mul, mul_comm]
  rw [Real.dist_eq, ← integral_sub hX_int hx_int]
  have hnorm_le : |∫ ω, (feynmanKacFunctional c g f t (X ε) ω -
      feynmanKacFunctional c g f t x_t ω) ∂P| ≤
      ∫ ω, |feynmanKacFunctional c g f t (X ε) ω - feynmanKacFunctional c g f t x_t ω| ∂P := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm
        (fun ω ↦ feynmanKacFunctional c g f t (X ε) ω - feynmanKacFunctional c g f t x_t ω)
  have htail : (2 * B) * P.real E_ε < η / 2 := by
    have h1 : (2 * B) * P.real E_ε ≤ (2 * B + 1) * P.real E_ε :=
      mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have h2 : (2 * B + 1) * P.real E_ε ≤
        (2 * B + 1) * P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x_t s ω‖) '' Set.Icc 0 t)} :=
      mul_le_mul_of_nonneg_left hE_le (by positivity)
    have h3 : (2 * B + 1) *
        P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x_t s ω‖) '' Set.Icc 0 t)} <
        (2 * B + 1) * (η / (2 * (2 * B + 1))) :=
      mul_lt_mul_of_pos_left hε_prob (by positivity)
    have h4 : (2 * B + 1) * (η / (2 * (2 * B + 1))) = η / 2 := by
      have hne : (2 * B + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  linarith

end FeynmanKacLimit

/-! ### 3. Theorem 4.4: Parabolic-to-Transport Cauchy Problem Limit and PDE Uniqueness -/

section Theorem44

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Uniqueness for the parabolic Cauchy problem `(3.2.2)`**: under dissipativity, local Lipschitz
continuity, uniform ellipticity, and bounded continuous coefficients $c, g$, any two bounded
classical solutions of `\eqref{(3.2.2)}` on $[0, T]$ with the same initial condition $f$ agree at
$(t, x)$. -/
theorem theorem_parabolic_cauchy_uniqueness
    {T t : ℝ≥0} (ht : t ≤ T) {K_T k : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ j : ι, Measurable (Function.uncurry (σ j)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (hellip : IsUniformlyElliptic T k σ)
    {c g f : EuclideanSpace ℝ n → ℝ} {ε : ℝ}
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv₁ : IsClassicalParabolicSolution b σ c g f ε T v₁)
    (hv₂ : IsClassicalParabolicSolution b σ c g f ε T v₂)
    (hv₁_bdd : ∃ C₁ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ n, |v₁ s y| ≤ C₁)
    (hv₂_bdd : ∃ C₂ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ n, |v₂ s y| ≤ C₂)
    (x : EuclideanSpace ℝ n) :
    v₁ (t : ℝ) x = v₂ (t : ℝ) x := by
  let hW := isFilteredIndepPreBrownian_multiWiener ι
  have hW_cont : ∀ j : ι, ∀ᵐ ω ∂(multiWienerMeasure ι),
      Continuous (fun s ↦ multiWienerCoord j s ω) :=
    fun j ↦ .of_forall fun ω ↦ continuous_multiWienerCoord j ω
  obtain ⟨X, hX⟩ := exists_isLocalPerturbedSDESolution_rev_all_eps hW hW_cont ht hb_meas
    hσ_meas hdiss hloc hellip x ε
  exact hv₁.eq_of_bounded hW hW_cont ht hv₂ hc_cont hc_bdd hg_cont hg_bdd hv₁_bdd hv₂_bdd hX

/-- **Uniqueness for the first-order transport Cauchy problem `(3.3.2)`**: under continuous
dissipative and locally Lipschitz drift $b$ and continuous coefficients $c, g$, any two classical
solutions of `\eqref{(3.3.2)}` on $[0, T]$ with the same initial condition $f$ agree at $(t, x)$. -/
theorem theorem_transport_cauchy_uniqueness
    {T t : ℝ≥0} (ht : t ≤ T) {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_cont : Continuous (Function.uncurry b))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {c g f : EuclideanSpace ℝ n → ℝ}
    (hc_cont : Continuous c) (hg_cont : Continuous g)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv₁ : IsClassicalTransportSolution b c g f T v₁)
    (hv₂ : IsClassicalTransportSolution b c g f T v₂)
    (x : EuclideanSpace ℝ n) :
    v₁ (t : ℝ) x = v₂ (t : ℝ) x := by
  obtain ⟨x_t, hx⟩ := exists_isLocalODESolution_rev (ℱ := multiWienerFiltration ι)
    (P := multiWienerMeasure ι) ht hb_cont.measurable hdiss hloc x
  exact hv₁.eq_of_isLocalODESolution ht hv₂ hc_cont hg_cont hb_cont hx

/-- **Theorem 4.4 (ambient probability-space form)**: under uniform continuity and boundedness of
$c$, dissipativity and local Lipschitz continuity of $(b, \sigma)$, uniform ellipticity of
$\sigma$, and bounded continuous $f, g$, bounded classical solutions $v^\varepsilon$ of the
parabolic Cauchy problem
$\partial_t v^\varepsilon = L^\varepsilon v^\varepsilon + c v^\varepsilon + g$
converge pointwise as $\varepsilon \to 0$ to the classical solution $v^0$ of the first-order
transport Cauchy problem $\partial_t v^0 = L^0 v^0 + c v^0 + g$. -/
theorem theorem_cauchy_dissipativity
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {T t : ℝ≥0} (ht : t ≤ T) {K_T k : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_meas : ∀ j : ι, Measurable (Function.uncurry (σ j)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (hellip : IsUniformlyElliptic T k σ)
    {c g f : EuclideanSpace ℝ n → ℝ}
    (hc_ucont : UniformContinuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {v : ℝ → ℝ → EuclideanSpace ℝ n → ℝ} {v₀ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 → IsClassicalParabolicSolution b σ c g f ε T (v ε))
    (hv_bdd : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 →
      ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ∀ y : EuclideanSpace ℝ n, |v ε s y| ≤ C_v)
    (hv₀ : IsClassicalTransportSolution b c g f T v₀)
    (x : EuclideanSpace ℝ n) :
    Tendsto (fun ε : ℝ ↦ v ε (t : ℝ) x) (𝓝[≠] 0) (𝓝 (v₀ (t : ℝ) x)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hex_X (ε : ℝ) := exists_isLocalPerturbedSDESolution_rev_all_eps hW hW_cont ht
    hb_cont.measurable hσ_meas hdiss hloc hellip x ε
  choose X hX using hex_X
  obtain ⟨x_t, hx⟩ := exists_isLocalODESolution_rev (ℱ := ℱ) (P := P) ht hb_cont.measurable
    hdiss hloc x
  have hfk_lim := tendsto_feynmanKac_zero hW hW_cont ht hb_cont.measurable hσ_meas hdiss hloc
    hc_ucont.continuous hc_bdd hg_cont hg_bdd hf_cont hf_bdd (fun ε _ ↦ hX ε) hx
  have hv₀_eq :
      v₀ (t : ℝ) x = ∫ ω, feynmanKacFunctional c g f t x_t ω ∂P :=
    feynman_kac_transport_of_isLocalODESolution ht hv₀ hc_ucont.continuous hg_cont hb_cont hx
  rw [hv₀_eq]
  refine (hfk_lim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hIcc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hmem : ({0}ᶜ : Set ℝ) ∩ Set.Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    inter_mem_nhdsWithin _ hIcc
  refine Filter.mem_of_superset hmem fun ε hε ↦ ?_
  have hε0 : ε ≠ 0 := hε.1
  have hε1 : |ε| ≤ 1 := abs_le.mpr hε.2
  exact (feynman_kac_timeReversed hW hW_cont ht (hv ε hε0 hε1)
    hc_ucont.continuous hc_bdd hg_cont hg_bdd (hv_bdd ε hε0 hε1) (hX ε)).symm

/-- **Theorem 4.4 (pure PDE form)**: with no ambient probability-space binders, bounded classical
solutions $v^\varepsilon$ ($\varepsilon \neq 0$) of the parabolic Cauchy problem
$\partial_t v^\varepsilon = L^\varepsilon v^\varepsilon + c v^\varepsilon + g$ converge pointwise
as $\varepsilon \to 0$ to the classical solution $v^0$ of the first-order transport Cauchy problem
$\partial_t v^0 = L^0 v^0 + c v^0 + g$. Internally constructs the driving Brownian motion on the
canonical `MultiWienerSpace`. -/
theorem theorem_cauchy_dissipativity_pde
    {T t : ℝ≥0} (ht : t ≤ T) {K_T k : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_meas : ∀ j : ι, Measurable (Function.uncurry (σ j)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (hellip : IsUniformlyElliptic T k σ)
    {c g f : EuclideanSpace ℝ n → ℝ}
    (hc_ucont : UniformContinuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {v : ℝ → ℝ → EuclideanSpace ℝ n → ℝ} {v₀ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 → IsClassicalParabolicSolution b σ c g f ε T (v ε))
    (hv_bdd : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 →
      ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ∀ y : EuclideanSpace ℝ n, |v ε s y| ≤ C_v)
    (hv₀ : IsClassicalTransportSolution b c g f T v₀)
    (x : EuclideanSpace ℝ n) :
    Tendsto (fun ε : ℝ ↦ v ε (t : ℝ) x) (𝓝[≠] 0) (𝓝 (v₀ (t : ℝ) x)) :=
  theorem_cauchy_dissipativity (isFilteredIndepPreBrownian_multiWiener ι)
    (fun j ↦ .of_forall fun ω ↦ continuous_multiWienerCoord j ω) ht hb_cont hσ_meas hdiss hloc
    hellip hc_ucont hc_bdd hg_cont hg_bdd hf_cont hf_bdd hv hv_bdd hv₀ x

/-- **Theorem 4.4 (autonomous specialization)**: when the coefficients $b$ and $\sigma$ are
autonomous, the parabolic-to-transport limit is established directly via `feynman_kac_autonomous`
using the literal forward SDE without time reversal. -/
theorem theorem_cauchy_dissipativity_autonomous
    {T t : ℝ≥0} (ht : t ≤ T) {K_T k : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {b₀ : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₀ : ι → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_auto : ∀ s y, b s y = b₀ y) (hσ_auto : ∀ j s y, σ j s y = σ₀ j y)
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_meas : ∀ j : ι, Measurable (Function.uncurry (σ j)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (hellip : IsUniformlyElliptic T k σ)
    {c g f : EuclideanSpace ℝ n → ℝ}
    (hc_ucont : UniformContinuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {v : ℝ → ℝ → EuclideanSpace ℝ n → ℝ} {v₀ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 → IsClassicalParabolicSolution b σ c g f ε T (v ε))
    (hv_bdd : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 →
      ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ∀ y : EuclideanSpace ℝ n, |v ε s y| ≤ C_v)
    (hv₀ : IsClassicalTransportSolution b c g f T v₀)
    (x : EuclideanSpace ℝ n) :
    Tendsto (fun ε : ℝ ↦ v ε (t : ℝ) x) (𝓝[≠] 0) (𝓝 (v₀ (t : ℝ) x)) := by
  let hW := isFilteredIndepPreBrownian_multiWiener ι
  have hW_cont : ∀ j : ι, ∀ᵐ ω ∂(multiWienerMeasure ι),
      Continuous (fun s ↦ multiWienerCoord j s ω) :=
    fun j ↦ .of_forall fun ω ↦ continuous_multiWienerCoord j ω
  have hex_X (ε : ℝ) := exists_isLocalPerturbedSDESolution_rev_all_eps hW hW_cont ht
    hb_cont.measurable hσ_meas hdiss hloc hellip x ε
  choose X hX_rev using hex_X
  have hX_fwd (ε : ℝ) : IsLocalPerturbedSDESolution (multiWienerFiltration ι)
      (fun j ↦ multiWienerCoord j) (multiWienerMeasure ι) hW.coord_isFilteredPreBrownianReal
      b σ ε (fun _ ↦ x) (X ε) := by
    have h := hX_rev ε
    rwa [revDrift_autonomous hb_auto t, revDiffusion_autonomous hσ_auto t] at h
  obtain ⟨x_t, hx_rev⟩ := exists_isLocalODESolution_rev (ℱ := multiWienerFiltration ι)
    (P := multiWienerMeasure ι) ht hb_cont.measurable hdiss hloc x
  have hfk_lim := tendsto_feynmanKac_zero hW hW_cont ht hb_cont.measurable hσ_meas hdiss hloc
    hc_ucont.continuous hc_bdd hg_cont hg_bdd hf_cont hf_bdd (fun ε _ ↦ hX_rev ε) hx_rev
  have hv₀_eq : v₀ (t : ℝ) x = ∫ ω, feynmanKacFunctional c g f t x_t ω ∂(multiWienerMeasure ι) :=
    feynman_kac_transport_of_isLocalODESolution ht hv₀ hc_ucont.continuous hg_cont hb_cont hx_rev
  rw [hv₀_eq]
  refine (hfk_lim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hIcc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hmem : ({0}ᶜ : Set ℝ) ∩ Set.Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    inter_mem_nhdsWithin _ hIcc
  refine Filter.mem_of_superset hmem fun ε hε ↦ ?_
  have hε0 : ε ≠ 0 := hε.1
  have hε1 : |ε| ≤ 1 := abs_le.mpr hε.2
  exact (feynman_kac_autonomous hW hW_cont hb_auto hσ_auto ht (hv ε hε0 hε1)
    hc_ucont.continuous hc_bdd hg_cont hg_bdd (hv_bdd ε hε0 hε1) (hX_fwd ε)).symm

end Theorem44

/-! ### 4. Pure Transport Equation Limit ($c \equiv 0$, $g \equiv 0$) -/

section PureTransport

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Expectation convergence for the pure transport equation ($c \equiv 0, g \equiv 0$)**:
$\lim_{\varepsilon \to 0} \mathbb{E}[f(X^{\varepsilon, x}(t))] = \mathbb{E}[f(x_t(t))]$ for every
bounded continuous function $f$. -/
theorem tendsto_transport_expectation_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {T t : ℝ≥0} (ht : t ≤ T) {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {f : EuclideanSpace ℝ n → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {x : EuclideanSpace ℝ n}
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x_t : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        (revDrift b t) (revDiffusion σ t) ε (fun _ ↦ x) (X ε))
    (hx : IsLocalODESolution ℱ P (revDrift b t) (fun _ ↦ x) x_t) :
    Tendsto (fun ε : ℝ ↦ ∫ ω, f (X ε t ω) ∂P) (𝓝 0) (𝓝 (∫ ω, f (x_t t ω) ∂P)) := by
  have h := tendsto_feynmanKac_zero (c := fun _ ↦ 0) (g := fun _ ↦ 0) hW hW_cont ht hb_meas
    hσ_meas hdiss hloc continuous_const ⟨0, fun _ ↦ by simp⟩ continuous_const
    ⟨0, fun _ ↦ by simp⟩ hf_cont hf_bdd hX hx
  simpa only [feynmanKacFunctional_zero_cg] using h

/-- **Pure transport equation limit ($c \equiv 0, g \equiv 0$)**: bounded classical solutions
$v^\varepsilon$ ($\varepsilon \neq 0$) of $\partial_t v^\varepsilon = L^\varepsilon v^\varepsilon$,
$v^\varepsilon(0, x) = f(x)$ converge pointwise as $\varepsilon \to 0$ to the classical solution
$v^0$ of the pure transport equation $\partial_t v^0 = L^0 v^0$, $v^0(0, x) = f(x)$. -/
theorem theorem_transport_equation_limit
    {T t : ℝ≥0} (ht : t ≤ T) {K_T k : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_meas : ∀ j : ι, Measurable (Function.uncurry (σ j)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (hellip : IsUniformlyElliptic T k σ)
    {f : EuclideanSpace ℝ n → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f)
    {v : ℝ → ℝ → EuclideanSpace ℝ n → ℝ} {v₀ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 →
      IsClassicalParabolicSolution b σ (fun _ ↦ 0) (fun _ ↦ 0) f ε T (v ε))
    (hv_bdd : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 →
      ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ∀ y : EuclideanSpace ℝ n, |v ε s y| ≤ C_v)
    (hv₀ : IsClassicalTransportSolution b (fun _ ↦ 0) (fun _ ↦ 0) f T v₀)
    (x : EuclideanSpace ℝ n) :
    Tendsto (fun ε : ℝ ↦ v ε (t : ℝ) x) (𝓝[≠] 0) (𝓝 (v₀ (t : ℝ) x)) :=
  theorem_cauchy_dissipativity_pde ht hb_cont hσ_meas hdiss hloc hellip
    uniformContinuous_const ⟨0, fun _ ↦ by simp⟩ continuous_const ⟨0, fun _ ↦ by simp⟩
    hf_cont hf_bdd hv hv_bdd hv₀ x

end PureTransport

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma identity_diffusion_normSq (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    diffusionNormSq (fun (k : Fin 2) (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin 2)) ↦
      EuclideanSpace.single k (1 : ℝ)) t x = 2 := by
  rw [diffusionNormSq_apply, Fin.sum_univ_two]
  have hnorm (k : Fin 2) : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single]
  rw [hnorm 0, hnorm 1]
  norm_num

private lemma identity_diffusion_elliptic (T : ℝ≥0) :
    IsUniformlyElliptic T 1 (fun (k : Fin 2) (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin 2)) ↦
      EuclideanSpace.single k (1 : ℝ)) := by
  rw [isUniformlyElliptic_iff]
  refine ⟨zero_lt_one, fun t _ x v ↦ ?_⟩
  rw [sum_diffusionMatrix_mul_ofLp_eq]
  have hsum : ∑ k : Fin 2, (⟪EuclideanSpace.single k (1 : ℝ), v⟫_ℝ) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.inner_apply]
    simp [EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  simp

/-- **Non-vacuity witness 1 — genuinely non-globally-Lipschitz 2D cubic dissipative SDE**:
on `EuclideanSpace ℝ (Fin 2)` driven by `MultiWienerSpace (Fin 2)`, the time-dependent cubic drift
$b(t, x) = -(1 + t) \|x\|^2 x$ with identity diffusion $\sigma_k(t, x) = e_k$ jointly satisfies
measurability, dissipativity, homogeneous one-sided Lipschitz drift, difference dissipativity,
local Lipschitz continuity on every ball, uniform ellipticity, failure of any global Lipschitz
bound, and existence and pathwise uniqueness of local strong SDE and ODE solutions. -/
theorem witness_nonlinear_dissipative_sde (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x ↦ -((1 + (t : ℝ)) * ‖x‖ ^ 2) • x
    let σ : Fin 2 → ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun k _ _ ↦ EuclideanSpace.single k (1 : ℝ)
    Measurable (Function.uncurry b) ∧
    (∀ k : Fin 2, Measurable (Function.uncurry (σ k))) ∧
    (∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ ∧
      HasOneSidedLipschitzDrift T K_T b ∧ HasDifferenceDissipativeDrift T K_T b) ∧
    (∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ) ∧
    (∀ T : ℝ≥0, IsUniformlyElliptic T 1 σ) ∧
    (¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2), ‖b 0 x - b 0 y‖ ≤ L * ‖x - y‖) ∧
    (∀ ε : ℝ, ε ^ 2 ≤ 2 →
      (∃ X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsLocalPerturbedSDESolution (multiWienerFiltration (Fin 2))
          (fun k ↦ multiWienerCoord k) (multiWienerMeasure (Fin 2))
          (isFilteredIndepPreBrownian_multiWiener (Fin 2)).coord_isFilteredPreBrownianReal
          b σ ε (fun _ ↦ x₀) X) ∧
      ∀ X₁ X₂,
        IsLocalPerturbedSDESolution (multiWienerFiltration (Fin 2))
          (fun k ↦ multiWienerCoord k) (multiWienerMeasure (Fin 2))
          (isFilteredIndepPreBrownian_multiWiener (Fin 2)).coord_isFilteredPreBrownianReal
          b σ ε (fun _ ↦ x₀) X₁ →
        IsLocalPerturbedSDESolution (multiWienerFiltration (Fin 2))
          (fun k ↦ multiWienerCoord k) (multiWienerMeasure (Fin 2))
          (isFilteredIndepPreBrownian_multiWiener (Fin 2)).coord_isFilteredPreBrownianReal
          b σ ε (fun _ ↦ x₀) X₂ →
        ∀ T : ℝ≥0,
          (multiWienerMeasure (Fin 2)).real
            {ω | sSup ((fun t ↦ ‖X₁ t ω - X₂ t ω‖) '' Set.Icc 0 T) = 0} = 1) ∧
    ((∃ x : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsLocalODESolution (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2))
          b (fun _ ↦ x₀) x) ∧
      ∀ x₁ x₂,
        IsLocalODESolution (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2))
          b (fun _ ↦ x₀) x₁ →
        IsLocalODESolution (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2))
          b (fun _ ↦ x₀) x₂ →
        ∀ T : ℝ≥0,
          (multiWienerMeasure (Fin 2)).real
            {ω | sSup ((fun t ↦ ‖x₁ t ω - x₂ t ω‖) '' Set.Icc 0 T) = 0} = 1) := by
  intro b σ
  have hb_cont : Continuous (Function.uncurry b) := by
    have heq : Function.uncurry b = fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
        -((1 + (p.1 : ℝ)) * ‖p.2‖ ^ 2) • p.2 := rfl
    rw [heq]
    exact (((continuous_const.add (NNReal.continuous_coe.comp continuous_fst)).mul
      (continuous_snd.norm.pow 2)).neg).smul continuous_snd
  have hb_meas : Measurable (Function.uncurry b) := hb_cont.measurable
  have hσ_meas : ∀ k : Fin 2, Measurable (Function.uncurry (σ k)) := fun _ ↦ measurable_const
  have hdiss_all (T : ℝ≥0) :
      HasDissipativeCoeff T (Real.sqrt 2) b σ ∧
      HasOneSidedLipschitzDrift T (Real.sqrt 2) b ∧
      HasDifferenceDissipativeDrift T (Real.sqrt 2) b := by
    have hK_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiss : HasDissipativeCoeff T (Real.sqrt 2) b σ := by
      rw [hasDissipativeCoeff_iff]
      refine ⟨Real.sqrt_nonneg _, fun t _ x ↦ ?_⟩
      rw [identity_diffusion_normSq, hK_sq]
      have hin : ⟪x, b t x⟫_ℝ ≤ 0 := by
        dsimp only [b]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos : (0 : ℝ) ≤ (1 + (t : ℝ)) * ‖x‖ ^ 2 * ‖x‖ ^ 2 := by positivity
        linarith
      nlinarith [sq_nonneg ‖x‖]
    have hosl : HasOneSidedLipschitzDrift T (Real.sqrt 2) b := by
      rw [hasOneSidedLipschitzDrift_iff]
      refine ⟨Real.sqrt_nonneg _, fun t _ x y ↦ ?_⟩
      have hcubic : 0 ≤ ⟪x - y, ‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm y x]
        have hcs : ⟪y, x⟫_ℝ ≤ ‖x‖ * ‖y‖ := by
          rw [real_inner_comm]; exact real_inner_le_norm x y
        have hsum_nn : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcs hsum_nn
        have hfact : 0 ≤ (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) :=
          mul_nonneg (sq_nonneg _) (by positivity)
        nlinarith
      have hb_diff : b t x - b t y = -(1 + (t : ℝ)) • (‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y) := by
        dsimp only [b]
        module
      rw [hb_diff, real_inner_smul_right]
      have hnonpos : -(1 + (t : ℝ)) * ⟪x - y, ‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y⟫_ℝ ≤ 0 := by
        nlinarith [t.coe_nonneg]
      have hrhs : 0 ≤ (Real.sqrt 2) ^ 2 * ‖x - y‖ ^ 2 := by positivity
      linarith
    exact ⟨hdiss, hosl, hosl.hasDifferenceDissipativeDrift⟩
  have hloc (T : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) :
      ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ := by
    refine ⟨3 * (1 + (T : ℝ)) * N ^ 2, hasLocalLipschitzCoeff_iff.mpr
      ⟨by positivity, fun t ht x y hx hy ↦ ?_⟩⟩
    have hσ0 : diffusionDistSq σ σ t x y = 0 := by
      simp [diffusionDistSq_apply, σ]
    rw [hσ0, Real.sqrt_zero, add_zero]
    have hb_diff : b t x - b t y =
        -(1 + (t : ℝ)) • ((‖x‖ ^ 2 - ‖y‖ ^ 2) • x + ‖y‖ ^ 2 • (x - y)) := by
      dsimp only [b]
      module
    rw [hb_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 + (t : ℝ))]
    have hcore : ‖(‖x‖ ^ 2 - ‖y‖ ^ 2) • x + ‖y‖ ^ 2 • (x - y)‖ ≤ 3 * N ^ 2 * ‖x - y‖ := by
      have h1 : ‖(‖x‖ ^ 2 - ‖y‖ ^ 2) • x‖ ≤ 2 * N ^ 2 * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hdiff_sq : |‖x‖ ^ 2 - ‖y‖ ^ 2| = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
          have heq : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
          rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
        have hlip : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
        rw [hdiff_sq]
        have h1a : |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ ‖x - y‖ * (2 * N) :=
          mul_le_mul hlip (by linarith) (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg _)
        have h1b : |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) * ‖x‖ ≤ ‖x - y‖ * (2 * N) * N :=
          mul_le_mul h1a hx (norm_nonneg x) (by positivity)
        linarith
      have h2 : ‖‖y‖ ^ 2 • (x - y)‖ ≤ N ^ 2 * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hy 2) (norm_nonneg _)
      exact (norm_add_le _ _).trans (by linarith)
    have ht_le : 1 + (t : ℝ) ≤ 1 + (T : ℝ) := by
      linarith [NNReal.coe_le_coe.mpr ht]
    calc (1 + (t : ℝ)) * ‖(‖x‖ ^ 2 - ‖y‖ ^ 2) • x + ‖y‖ ^ 2 • (x - y)‖
        ≤ (1 + (t : ℝ)) * (3 * N ^ 2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ ≤ (1 + (T : ℝ)) * (3 * N ^ 2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ = 3 * (1 + (T : ℝ)) * N ^ 2 * ‖x - y‖ := by ring
  have hnot_glob : ¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2), ‖b 0 x - b 0 y‖ ≤ L * ‖x - y‖ := by
    rintro ⟨L, hL⟩
    let r : ℝ := max L 0 + 1
    have hr_pos : 0 < r := by positivity
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, EuclideanSpace.single]
    have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
    let x : EuclideanSpace ℝ (Fin 2) := r • e₀
    have hx_norm : ‖x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
    have hb0 : b 0 0 = 0 := by simp [b]
    have hbx : ‖b 0 x‖ = r ^ 3 := by
      dsimp only [b]
      rw [NNReal.coe_zero, add_zero, one_mul, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg _), hx_norm]
      ring
    have hineq := hL x 0
    rw [hb0, sub_zero, sub_zero, hbx, hx_norm] at hineq
    have hL_le : L ≤ r - 1 := by
      dsimp only [r]; linarith [le_max_left L 0]
    have hr1 : 1 ≤ r := by
      dsimp only [r]; linarith [le_max_right L 0]
    nlinarith [sq_nonneg (r - 1)]
  have hsde (ε : ℝ) (hε : ε ^ 2 ≤ 2) :=
    theorem_dissipative_sde_existence_uniqueness (isFilteredIndepPreBrownian_multiWiener (Fin 2))
      (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω) hb_meas hσ_meas
      (fun T ↦ ⟨Real.sqrt 2, (hdiss_all T).1⟩) hloc hε
      (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration (Fin 2) 0] (fun _ ↦ x₀))
  have hode :=
    theorem_dissipative_ode_existence_uniqueness (ℱ := multiWienerFiltration (Fin 2))
      (P := multiWienerMeasure (Fin 2)) hb_meas
      (fun T ↦ ⟨Real.sqrt 2, Real.sqrt_nonneg _, fun t ht y ↦ (hdiss_all T).1.inner_drift_le ht y⟩)
      (fun T N hN ↦ by
        obtain ⟨L, hL⟩ := hloc T N hN
        exact ⟨L, (hasLocalLipschitzCoeff_iff.mp hL).1,
          fun t ht y z hy hz ↦ hL.norm_drift_sub_le ht hy hz⟩)
      (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration (Fin 2) 0] (fun _ ↦ x₀))
  exact ⟨hb_meas, hσ_meas, fun T ↦ ⟨Real.sqrt 2, hdiss_all T⟩, hloc,
    identity_diffusion_elliptic, hnot_glob, hsde, hode⟩

private def witnessPhi (t : ℝ) : ℝ := Real.exp (-t - t ^ 2 / 2)

private def witnessPsi (t : ℝ) : ℝ := Real.exp (-2 * t - t ^ 2)

private def witnessInt (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, witnessPsi s

private lemma hasDerivAt_witnessPhi (t : ℝ) :
    HasDerivAt witnessPhi (-(1 + t) * witnessPhi t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s - s ^ 2 / 2) (-(1 + t)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have h := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      convert h using 1; ring
    convert ha.sub hb using 1; ring
  have h2 : HasDerivAt witnessPhi (witnessPhi t * -(1 + t)) t := h1.exp
  convert h2 using 1
  ring

private lemma contDiff_witnessInt : ContDiff ℝ 2 witnessInt := by
  have hpsi_smooth : ContDiff ℝ 1 witnessPsi :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2))
  have hderiv (t : ℝ) : HasDerivAt witnessInt (witnessPsi t) t :=
    intervalIntegral.integral_hasDerivAt_right (hpsi_smooth.continuous.intervalIntegrable 0 t)
      hpsi_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hpsi_smooth.continuous.continuousAt
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hdeq : deriv witnessInt = witnessPsi := funext fun t ↦ (hderiv t).deriv
  rw [hdeq]
  exact ⟨fun h ↦ by simp at h, hpsi_smooth⟩

private lemma witnessInt_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ witnessInt t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le

private lemma witnessPhi_sq (t : ℝ) : witnessPhi t ^ 2 = witnessPsi t := by
  dsimp only [witnessPhi, witnessPsi]
  rw [sq, ← Real.exp_add]
  congr 1; ring

private lemma witness_sol_fderiv (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-t - ε ^ 2 / 2 * witnessInt t) * Real.cos (witnessPhi t * y.ofLp 0))
      ((-Real.exp (-t - ε ^ 2 / 2 * witnessInt t) * Real.sin (witnessPhi t * x.ofLp 0) *
          witnessPhi t) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ witnessPhi t * y.ofLp 0)
      (witnessPhi t • e0) x := e0.hasFDerivAt.const_mul (witnessPhi t)
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (witnessPhi t * y.ofLp 0))
      ((-Real.sin (witnessPhi t * x.ofLp 0)) • (witnessPhi t • e0)) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (witnessPhi t * x.ofLp 0)).comp_hasFDerivAt x harg
  have hmul := hcos.const_mul (Real.exp (-t - ε ^ 2 / 2 * witnessInt t))
  convert hmul using 1
  ext u
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma witness_sol_fderiv2 (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-t - ε ^ 2 / 2 * witnessInt t) * Real.cos (witnessPhi t * y.ofLp 0))) x =
      (-Real.exp (-t - ε ^ 2 / 2 * witnessInt t) * witnessPhi t ^ 2 *
          Real.cos (witnessPhi t * x.ofLp 0)) •
        ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let A : ℝ := Real.exp (-t - ε ^ 2 / 2 * witnessInt t)
  have hfd_eq :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * Real.cos (witnessPhi t * y.ofLp 0)) =
      fun y ↦ (-A * Real.sin (witnessPhi t * y.ofLp 0) * witnessPhi t) • e0 :=
    funext fun y ↦ (witness_sol_fderiv ε t y).fderiv
  rw [hfd_eq]
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ witnessPhi t * y.ofLp 0)
      (witnessPhi t • e0) x := e0.hasFDerivAt.const_mul (witnessPhi t)
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (witnessPhi t * y.ofLp 0))
      (Real.cos (witnessPhi t * x.ofLp 0) • (witnessPhi t • e0)) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (witnessPhi t * x.ofLp 0)).comp_hasFDerivAt x harg
  have hscalar : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -A * Real.sin (witnessPhi t * y.ofLp 0) * witnessPhi t)
      ((-A * witnessPhi t) • (Real.cos (witnessPhi t * x.ofLp 0) • (witnessPhi t • e0))) x := by
    have h1 := (hsin.const_mul (-A)).mul_const (witnessPhi t)
    convert h1 using 1
    ext u; simp only [smul_apply, smul_eq_mul]; ring
  have hsmul := hscalar.smul_const e0
  rw [hsmul.fderiv]
  ext u w
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **Non-vacuity witness 2 — explicit 2D time-dependent parabolic/transport Cauchy pair**:
on `EuclideanSpace ℝ (Fin 2)` with $b(t, x) = -(1 + t) x$, $\sigma_k(t, x) = e_k$, $c(x) = -1$,
$g(x) = 0$, $f(x) = \cos(x_0)$, the explicit closed-form functions $v^\varepsilon$ and $v^0$
jointly satisfy all hypotheses of `theorem_cauchy_dissipativity_pde` (Conditions (1)–(3) including
difference dissipativity, bounded spatial gradient, and classical parabolic/transport PDEs) and
converge pointwise as $\varepsilon \to 0$. -/
theorem witness_cauchy_parabolic_transport (T t : ℝ≥0) (ht : t ≤ T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s y ↦ -(1 + (s : ℝ)) • y
    let σ : Fin 2 → ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun k _ _ ↦ EuclideanSpace.single k (1 : ℝ)
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.cos (y.ofLp 0)
    let v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ε s y ↦
      Real.exp (-s - ε ^ 2 / 2 * ∫ r in (0 : ℝ)..s, Real.exp (-2 * r - r ^ 2)) *
        Real.cos (Real.exp (-s - s ^ 2 / 2) * y.ofLp 0)
    let v₀ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦
      Real.exp (-s) * Real.cos (Real.exp (-s - s ^ 2 / 2) * y.ofLp 0)
    Continuous (Function.uncurry b) ∧
    (∀ k : Fin 2, Measurable (Function.uncurry (σ k))) ∧
    HasDissipativeCoeff T (Real.sqrt 2) b σ ∧
    HasDifferenceDissipativeDrift T (Real.sqrt 2) b ∧
    (∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ) ∧
    IsUniformlyElliptic T 1 σ ∧
    UniformContinuous c ∧ (∃ C_c : ℝ, ∀ y, |c y| ≤ C_c) ∧
    Continuous g ∧ (∃ C_g : ℝ, ∀ y, |g y| ≤ C_g) ∧
    Continuous f ∧ (∃ C_f : ℝ, ∀ y, |f y| ≤ C_f) ∧
    (∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 → IsClassicalParabolicSolution b σ c g f ε T (v ε)) ∧
    (∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 1 → ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ (Fin 2), |v ε s y| ≤ C_v) ∧
    IsClassicalTransportSolution b c g f T v₀ ∧
    Tendsto (fun ε : ℝ ↦ v ε (t : ℝ) x) (𝓝[≠] 0) (𝓝 (v₀ (t : ℝ) x)) := by
  intro b σ c g f v v₀
  have hb_cont : Continuous (Function.uncurry b) := by
    have heq : Function.uncurry b = fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
        -(1 + (p.1 : ℝ)) • p.2 := rfl
    rw [heq]
    exact (continuous_const.add (NNReal.continuous_coe.comp continuous_fst)).neg.smul continuous_snd
  have hσ_meas : ∀ k : Fin 2, Measurable (Function.uncurry (σ k)) := fun _ ↦ measurable_const
  have hdiss : HasDissipativeCoeff T (Real.sqrt 2) b σ := by
    rw [hasDissipativeCoeff_iff]
    refine ⟨Real.sqrt_nonneg _, fun s _ y ↦ ?_⟩
    rw [identity_diffusion_normSq, Real.sq_sqrt (by norm_num)]
    have hin : ⟪y, b s y⟫_ℝ ≤ 0 := by
      dsimp only [b]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [s.coe_nonneg, sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ‖y‖]
  have hdiff : HasDifferenceDissipativeDrift T (Real.sqrt 2) b := by
    rw [hasDifferenceDissipativeDrift_iff]
    refine ⟨Real.sqrt_nonneg _, fun s _ y z ↦ ?_⟩
    have hsub : b s y - b s z = -(1 + (s : ℝ)) • (y - z) := by
      dsimp only [b]; rw [smul_sub]
    rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, Real.sq_sqrt (by norm_num)]
    nlinarith [s.coe_nonneg, sq_nonneg ‖y - z‖]
  have hloc (M : ℝ) (_ : 0 ≤ M) : ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ := by
    refine ⟨1 + (T : ℝ), hasLocalLipschitzCoeff_iff.mpr
      ⟨by positivity, fun s hs y z _ _ ↦ ?_⟩⟩
    have hσ0 : diffusionDistSq σ σ s y z = 0 := by simp [diffusionDistSq_apply, σ]
    rw [hσ0, Real.sqrt_zero, add_zero]
    have hsub : b s y - b s z = -(1 + (s : ℝ)) • (y - z) := by
      dsimp only [b]; rw [smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 + (s : ℝ))]
    exact mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_le_coe.mpr hs]) (norm_nonneg _)
  have hellip : IsUniformlyElliptic T 1 σ := identity_diffusion_elliptic T
  have hc_ucont : UniformContinuous c := uniformContinuous_const
  have hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c := ⟨1, fun _ ↦ by norm_num [c]⟩
  have hg_cont : Continuous g := continuous_const
  have hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g := ⟨0, fun _ ↦ by simp [g]⟩
  have hf_cont : Continuous f :=
    Real.continuous_cos.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hf_bdd : ∃ C_f : ℝ, ∀ y, |f y| ≤ C_f := ⟨1, fun y ↦ Real.abs_cos_le_one (y.ofLp 0)⟩
  have hv_all (ε : ℝ) : IsClassicalParabolicSolution b σ c g f ε T (v ε) := by
    rw [isClassicalParabolicSolution_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hphi_smooth : ContDiff ℝ 2 witnessPhi :=
        Real.contDiff_exp.comp (contDiff_id.neg.sub ((contDiff_id.pow 2).div_const 2))
      have hA_smooth : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-p.1 - ε ^ 2 / 2 * witnessInt p.1)) :=
        Real.contDiff_exp.comp ((contDiff_fst.neg).sub
          (contDiff_const.mul (contDiff_witnessInt.comp contDiff_fst)))
      have hcos_smooth : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          Real.cos (witnessPhi p.1 * p.2.ofLp 0)) :=
        Real.contDiff_cos.comp ((hphi_smooth.comp contDiff_fst).mul
          ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
            contDiff_snd))
      exact hA_smooth.mul hcos_smooth
    · intro y
      simp [v, f]
    · intro s _ y
      have hInt_d : HasDerivAt witnessInt (witnessPsi (s : ℝ)) (s : ℝ) := by
        have hpsi_c : Continuous witnessPsi :=
          Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub (continuous_id.pow 2))
        exact intervalIntegral.integral_hasDerivAt_right (hpsi_c.intervalIntegrable 0 (s : ℝ))
          hpsi_c.stronglyMeasurable.stronglyMeasurableAtFilter hpsi_c.continuousAt
      have hA_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-r - ε ^ 2 / 2 * witnessInt r))
          ((-1 - ε ^ 2 / 2 * witnessPsi (s : ℝ)) *
            Real.exp (-(s : ℝ) - ε ^ 2 / 2 * witnessInt (s : ℝ))) (s : ℝ) := by
        have hinner : HasDerivAt (fun r : ℝ ↦ -r - ε ^ 2 / 2 * witnessInt r)
            (-1 - ε ^ 2 / 2 * witnessPsi (s : ℝ)) (s : ℝ) :=
          (hasDerivAt_id (s : ℝ)).neg.sub (hInt_d.const_mul (ε ^ 2 / 2))
        convert hinner.exp using 1; ring
      have hcos_d : HasDerivAt (fun r : ℝ ↦ Real.cos (witnessPhi r * y.ofLp 0))
          (-Real.sin (witnessPhi (s : ℝ) * y.ofLp 0) *
            (-(1 + (s : ℝ)) * witnessPhi (s : ℝ) * y.ofLp 0)) (s : ℝ) := by
        have harg := (hasDerivAt_witnessPhi (s : ℝ)).mul_const (y.ofLp 0)
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cos (witnessPhi (s : ℝ) * y.ofLp 0)).comp (s : ℝ) harg
      have hv_d : HasDerivAt (fun r : ℝ ↦ v ε r y)
          ((-1 - ε ^ 2 / 2 * witnessPsi (s : ℝ)) *
            Real.exp (-(s : ℝ) - ε ^ 2 / 2 * witnessInt (s : ℝ)) *
            Real.cos (witnessPhi (s : ℝ) * y.ofLp 0) +
            Real.exp (-(s : ℝ) - ε ^ 2 / 2 * witnessInt (s : ℝ)) *
              (-Real.sin (witnessPhi (s : ℝ) * y.ofLp 0) *
                (-(1 + (s : ℝ)) * witnessPhi (s : ℝ) * y.ofLp 0))) (s : ℝ) :=
        hA_d.mul hcos_d
      have hveq : v ε (s : ℝ) = fun z ↦
          Real.exp (-(s : ℝ) - ε ^ 2 / 2 * witnessInt (s : ℝ)) *
            Real.cos (witnessPhi (s : ℝ) * z.ofLp 0) := rfl
      have hp0 : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
        simp [EuclideanSpace.proj, EuclideanSpace.single]
      have hp1 : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
        simp [EuclideanSpace.proj, EuclideanSpace.single]
      have hpb : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (b s y) = -(1 + (s : ℝ)) * y.ofLp 0 := by
        simp [b, EuclideanSpace.proj]
      rw [hv_d.deriv, parabolicOp_apply, hveq, (witness_sol_fderiv ε (s : ℝ) y).fderiv,
        witness_sol_fderiv2 ε (s : ℝ) y, Fin.sum_univ_two]
      simp only [σ, c, g, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
        Fin.isValue, hp0, hp1, hpb]
      rw [← witnessPhi_sq (s : ℝ)]
      ring
  have hv_bdd (ε : ℝ) (_ : ε ≠ 0) (_ : |ε| ≤ 1) :
      ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ∀ y : EuclideanSpace ℝ (Fin 2), |v ε s y| ≤ C_v := by
    refine ⟨1, fun s hs y ↦ ?_⟩
    dsimp only [v]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hA_le : Real.exp (-s - ε ^ 2 / 2 * witnessInt s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, sq_nonneg ε, witnessInt_nonneg hs.1])
    exact (mul_le_mul hA_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hv0_eq : v₀ = v 0 := by
    ext s y; simp [v₀, v]
  have hv₀ : IsClassicalTransportSolution b c g f T v₀ := by
    rw [hv0_eq]
    exact (hv_all 0).isClassicalTransportSolution_zero
  have hlim : Tendsto (fun ε : ℝ ↦ v ε (t : ℝ) x) (𝓝[≠] 0) (𝓝 (v₀ (t : ℝ) x)) :=
    theorem_cauchy_dissipativity_pde ht hb_cont hσ_meas hdiss hloc hellip
      hc_ucont hc_bdd hg_cont hg_bdd hf_cont hf_bdd (fun ε _ _ ↦ hv_all ε) hv_bdd hv₀ x
  exact ⟨hb_cont, hσ_meas, hdiss, hdiff, hloc, hellip, hc_ucont, hc_bdd, hg_cont, hg_bdd,
    hf_cont, hf_bdd, fun ε _ _ ↦ hv_all ε, hv_bdd, hv₀, hlim⟩

/-- **Intended-domain non-vacuity witness for Section 3 (Theorem 3.1) and Section 4.1
(Theorem 4.1)**: on `MultiWienerSpace (Fin 2)` with genuinely time-dependent linear drift
$b(s, y) = -(1 + s) y$ and 2D identity diffusion $\sigma_k \equiv e_k$, all linear-growth,
sum-Lipschitz, and uniform-Lipschitz hypotheses hold jointly, global strong $L^2$ SDE and ODE
solutions exist, and both conclusions of Theorem 3.1 hold. -/
theorem witness_lipschitz_zeroth_order (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s y ↦ -(1 + (s : ℝ)) • y
    let σ : Fin 2 → ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun k _ _ ↦ EuclideanSpace.single k (1 : ℝ)
    (∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ) ∧
    (∀ T : ℝ≥0, ∃ L_T : ℝ, HasSumLipschitzCoeff T L_T b σ ∧ HasUniformLipschitzCoeff T L_T b σ) ∧
    ∃ (X : ℝ → ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ ε : ℝ, IsPerturbedSDESolution (multiWienerFiltration (Fin 2))
        (fun k ↦ multiWienerCoord k) (multiWienerMeasure (Fin 2))
        (isFilteredIndepPreBrownian_multiWiener (Fin 2)).coord_isFilteredPreBrownianReal
        b σ ε (fun _ ↦ x₀) (X ε)) ∧
      IsODESolution (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2))
        b (fun _ ↦ x₀) x ∧
      (∃ a : ℝ≥0 → ℝ, Monotone a ∧
        ∀ ε : ℝ, |ε| ≤ 1 → ∀ s ≤ t,
          ∫ ω, ‖X ε s ω - x s ω‖ ^ 2 ∂(multiWienerMeasure (Fin 2)) ≤ ε ^ 2 * a s) ∧
      Tendsto (fun ε : ℝ ↦ (multiWienerMeasure (Fin 2)).real
        {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  intro b σ
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun s ↦ multiWienerCoord k s ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω
  have hb_meas : Measurable (Function.uncurry b) := by
    have heq : Function.uncurry b = fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
        -(1 + (p.1 : ℝ)) • p.2 := rfl
    rw [heq]
    exact ((continuous_const.add (NNReal.continuous_coe.comp continuous_fst)).neg.smul
      continuous_snd).measurable
  have hσ_meas : ∀ k : Fin 2, Measurable (Function.uncurry (σ k)) := fun _ ↦ measurable_const
  have hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ := fun T ↦ by
    refine ⟨(1 + (T : ℝ)) + 2, hasLinearGrowthCoeff_iff.mpr ⟨by positivity, fun s hs y ↦ ?_⟩⟩
    rw [identity_diffusion_normSq]
    have hbn : ‖b s y‖ = (1 + (s : ℝ)) * ‖y‖ := by
      dsimp only [b]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 + (s : ℝ))]
    rw [hbn, mul_pow]
    have hsT : (1 + (s : ℝ)) ≤ 1 + (T : ℝ) := by linarith [NNReal.coe_le_coe.mpr hs]
    have hsq : (1 + (s : ℝ)) ^ 2 ≤ (1 + (T : ℝ) + 2) ^ 2 := by
      nlinarith [T.coe_nonneg, s.coe_nonneg]
    nlinarith [sq_nonneg ‖y‖, T.coe_nonneg, hsq]
  have hsumLip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasSumLipschitzCoeff T L_T b σ := fun T ↦ by
    refine ⟨1 + (T : ℝ), hasSumLipschitzCoeff_iff.mpr ⟨by positivity, fun s hs y z ↦ ?_⟩⟩
    have hσ0 : diffusionDistSq σ σ s y z = 0 := by simp [diffusionDistSq_apply, σ]
    rw [hσ0, Real.sqrt_zero, add_zero]
    have hsub : b s y - b s z = -(1 + (s : ℝ)) • (y - z) := by dsimp only [b]; rw [smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 + (s : ℝ))]
    exact mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_le_coe.mpr hs]) (norm_nonneg _)
  have hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasUniformLipschitzCoeff T L_T b σ := fun T ↦
    let ⟨L_T, hL⟩ := hsumLip T; ⟨L_T, hL.hasUniformLipschitzCoeff⟩
  have hx₀_meas : StronglyMeasurable[(multiWienerFiltration (Fin 2)) 0]
      (fun _ : MultiWienerSpace (Fin 2) ↦ x₀) := stronglyMeasurable_const
  have hx₀_lp : MemLp (fun _ : MultiWienerSpace (Fin 2) ↦ x₀) 2 (multiWienerMeasure (Fin 2)) :=
    memLp_const x₀
  have hex_X (ε : ℝ) := exists_isPerturbedSDESolution_of_uniformLipschitz_linearGrowth
    hW.coord_isFilteredPreBrownianReal hW_cont hb_meas hσ_meas hgrow hlip ε hx₀_meas hx₀_lp
  choose X hX using hex_X
  obtain ⟨x, hx⟩ := exists_isODESolution_of_sumLipschitz_linearGrowth hb_meas
    (fun T ↦ let ⟨K_T, hK⟩ := hgrow T; ⟨K_T, (hasLinearGrowthCoeff_iff.mp hK).1,
      fun s hs y ↦ hK.norm_drift_sq_le hs y⟩)
    (fun T ↦ let ⟨L_T, hL⟩ := hlip T; ⟨L_T, (hasUniformLipschitzCoeff_iff.mp hL).1,
      fun s hs y z ↦ hL.norm_drift_sub_le hs y z⟩)
    hx₀_meas hx₀_lp
  have hmain := theorem_zeroth_order_lipschitz hW_cont
    (isCrossOrthogonalBrownian_of_indep hW hW_cont) hgrow hlip (fun ε _ ↦ hX ε) hx t hδ
  exact ⟨hgrow, fun T ↦ let ⟨L_T, hL⟩ := hsumLip T; ⟨L_T, hL, hL.hasUniformLipschitzCoeff⟩,
    X, x, hX, hx, hmain.1, hmain.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_03839

end
end
