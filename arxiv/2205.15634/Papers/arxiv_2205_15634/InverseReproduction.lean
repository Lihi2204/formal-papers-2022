module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15634.RenewalAndIdentifiability
public import Papers.arxiv_2205_15634.VolterraWellPosedness

import PaperLib.Analysis.IntegralEquation.Volterra.WeightedTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nonlinear Inverse Reproduction Kernel Problem and Explicit Reconstruction Examples

Global well-posedness and exact parameter identifiability for the nonlinear single-cohort inverse
Volterra equation recovering the survival-weighted infectiousness kernel $\Gamma(a) = e^{-\nu a}
\beta(a)$ from the incidence flow $N(t)$, asymptotic tail reduction under finite infectiousness
horizon, specialization to constant $(\tau, S_0)$, and closed-form solutions for pure and delayed
exponential epidemic decay.

## Main declarations

`IsNonlinearInverseKernelSolution`, `singleCohort_forward_iff_nonlinearInverseKernel`,
`exists_continuousOn_nonlinearInverseKernelSolution`,
`reproductionKernel_unique_of_singleCohortVolterra`, `nonlinearInverse_tail_eq_of_support_le`,
`dailyReproduction_eq_mul_reproductionKernel`, `isNonlinearInverseKernelSolution_const_iff`,
`expDecayFlow`, `expDecayReproduction`, `expDecayReproduction_zero`,
`hasDerivAt_expDecayReproduction`, `isInverseReproductionSolution_expDecayReproduction`,
`eqOn_expDecayReproduction_of_isInverseReproductionSolution`, `delayedExpDecayFlow`,
`paperClaimedDelayedReproduction`, `eq_zero_on_Ico_of_isInverseReproductionSolution_delayed`,
`eq_exp_on_Ico_of_isInverseReproductionSolution_delayed`,
`paperClaimedDelayedReproduction_ne_on_Ioo`,
`not_isInverseReproductionSolution_paperClaimedDelayedReproduction`,
`counterexample_paperClaimedDelayedReproduction_unit`, `delayedExpReproduction`,
`delayedExpReproduction_of_lt`, `delayedExpReproduction_of_mem_Ico_two`,
`delayedExpReproduction_of_mem_Ico_three`, `continuousOn_delayedExpReproduction_Ici`,
`integrableOn_delayedExpReproduction_Icc`, `isInverseReproductionSolution_delayedExpReproduction`,
`eq_delayedExpReproduction_of_isInverseReproductionSolution`.

## Source correspondence

`DGMM-Juin-02-2022.tex` (`arXiv:2205.15634v2`,
lines 817–927):
* Nonlinear inverse Volterra box (`\label{5.1}`, lines 820–833) and single-cohort model
  (`\label{4.3}`, line 680): `IsNonlinearInverseKernelSolution`,
  `singleCohort_forward_iff_nonlinearInverseKernel`,
  `exists_continuousOn_nonlinearInverseKernelSolution`,
  `reproductionKernel_unique_of_singleCohortVolterra`.
* Finite infectiousness horizon remark (lines 834–843): `nonlinearInverse_tail_eq_of_support_le`.
* Constant $(\tau, S_0)$ reduction (`\label{5.5}`, lines 845–852):
  `dailyReproduction_eq_mul_reproductionKernel`, `isNonlinearInverseKernelSolution_const_iff`.
* Subsection 5.1.1 exponential decay (lines 854–870): `expDecayFlow`, `expDecayReproduction`,
  `expDecayReproduction_zero`, `hasDerivAt_expDecayReproduction`,
  `isInverseReproductionSolution_expDecayReproduction`,
  `eqOn_expDecayReproduction_of_isInverseReproductionSolution`.
* Subsection 5.1.2 exponential decay with latency (lines 873–926): `delayedExpDecayFlow`,
  `paperClaimedDelayedReproduction`,
  `not_isInverseReproductionSolution_paperClaimedDelayedReproduction`,
  `counterexample_paperClaimedDelayedReproduction_unit`, `delayedExpReproduction`,
  `isInverseReproductionSolution_delayedExpReproduction`,
  `eq_delayedExpReproduction_of_isInverseReproductionSolution`.

## Formalization Notes

* **Subsection 5.1.2 (`arXiv:2205.15634v2`, lines 889–925) — statement discrepancy in the delayed
  exponential-decay formula**: For $t_1 > t_0$, $a_1 = t_1 - t_0 > 0$, and delayed incidence flow
  $N(t) = I_0 \chi_1 e^{-\chi_2(t - t_0)} \mathbf{1}_{[t_1, \infty)}(t)$, the factor
  $N(a - \sigma + t_0)$ in `(5.5)` vanishes whenever $\sigma > a - a_1$. In the derivation on
  line 889, the upper integration limit is written as $a$ rather than $\max(a_1, a - a_1)$,
  replacing the delay Volterra equation by an ordinary Volterra equation on $[a_1, \infty)$ and
  producing the displayed formula `paperClaimedDelayedReproduction`
  ($\chi_1 e^{\chi_1 a_1} e^{-(\chi_1 + \chi_2) a}$ for $a > a_1$, $0$ for $0 \le a \le a_1$).
  Whenever $t_0 < t_1$, $I_0 \ne 0$, and $\chi_1 \ne 0$, every solution of `(5.5)` equals
  $\chi_1 e^{-\chi_2 a}$ on $[a_1, 2 a_1)$, so the displayed formula does not satisfy `(5.5)` at
  any point of $(a_1, 2 a_1)$ (`not_isInverseReproductionSolution_paperClaimedDelayedReproduction`,
  with positive-parameter specialization `counterexample_paperClaimedDelayedReproduction_unit`).
  The unique solution on $[0, \infty)$ is the method-of-steps finite series
  `delayedExpReproduction` (`isInverseReproductionSolution_delayedExpReproduction` and
  `eq_delayedExpReproduction_of_isInverseReproductionSolution`).
-/

public section
noncomputable section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Nonlinear Single-Cohort Inverse Volterra Equation and Parameter Identifiability -/

/-- Nonlinear single-cohort inverse Volterra equation recovering the survival-weighted
infectiousness kernel $\Gamma(a)$ from the incidence flow $N(t)$, transmission rate $\tau(t)$,
initial susceptible count $S_0$, and initial cohort size $I_0$:
$\Gamma(t - t_0) = I_0^{-1} (N(t) / (\tau(t) S(t)) - \int_0^{t - t_0} \Gamma(a)\,N(t - a)\,da)$
for all $t \ge t_0$, where $S(t) = \mathrm{susceptibleFromFlow}\, t_0\, S_0\, N\, t$. -/
def IsNonlinearInverseKernelSolution (t₀ S₀ I₀ : ℝ) (τ N Γ : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    Γ (t - t₀) =
      (1 / I₀) *
        (N t / (τ t * susceptibleFromFlow t₀ S₀ N t) - ∫ a in 0..(t - t₀), Γ a * N (t - a))

/-- Definitional unfolding of `IsNonlinearInverseKernelSolution`. -/
theorem isNonlinearInverseKernelSolution_def (t₀ S₀ I₀ : ℝ) (τ N Γ : ℝ → ℝ) :
    IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ =
      (∀ t ≥ t₀,
        Γ (t - t₀) =
          (1 / I₀) *
            (N t / (τ t * susceptibleFromFlow t₀ S₀ N t) -
              ∫ a in 0..(t - t₀), Γ a * N (t - a))) := by rfl

@[simp, grind =]
theorem isNonlinearInverseKernelSolution_iff {t₀ S₀ I₀ : ℝ} {τ N Γ : ℝ → ℝ} :
    IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ ↔
      ∀ t ≥ t₀,
        Γ (t - t₀) =
          (1 / I₀) *
            (N t / (τ t * susceptibleFromFlow t₀ S₀ N t) -
              ∫ a in 0..(t - t₀), Γ a * N (t - a)) := by rfl

/-- Algebraic equivalence between the forward single-cohort nonlinear Volterra equation and
`IsNonlinearInverseKernelSolution` whenever $I_0 \ne 0$ and $\tau(t), S(t) \ne 0$ on
$[t_0, \infty)$. -/
theorem singleCohort_forward_iff_nonlinearInverseKernel {t₀ S₀ I₀ : ℝ} {τ N Γ : ℝ → ℝ}
    (hI₀ : I₀ ≠ 0)
    (hτS : ∀ t ≥ t₀, τ t ≠ 0 ∧ susceptibleFromFlow t₀ S₀ N t ≠ 0) :
    (∀ t ≥ t₀,
        N t =
          τ t * susceptibleFromFlow t₀ S₀ N t *
            (I₀ * Γ (t - t₀) + ∫ a in 0..(t - t₀), Γ a * N (t - a))) ↔
      IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ := by
  rw [isNonlinearInverseKernelSolution_iff]
  refine forall₂_congr fun t ht ↦ ?_
  set P := τ t * susceptibleFromFlow t₀ S₀ N t
  set J := ∫ a in 0..(t - t₀), Γ a * N (t - a)
  have hP : P ≠ 0 := mul_ne_zero (hτS t ht).1 (hτS t ht).2
  constructor
  · intro h
    have hdiv : N t / P = I₀ * Γ (t - t₀) + J := (div_eq_iff hP).mpr (by rw [h, mul_comm P])
    rw [hdiv]
    field_simp [hI₀]
    ring
  · intro h
    have hmul := congrArg (I₀ * ·) h
    field_simp [hI₀] at hmul
    linear_combination -hmul

private lemma isNonlinearInverse_iff_scalarVolterra {t₀ S₀ I₀ : ℝ} {τ N Γ : ℝ → ℝ}
    (hI₀ : I₀ ≠ 0) (hτS : ∀ t ≥ t₀, τ t ≠ 0 ∧ susceptibleFromFlow t₀ S₀ N t ≠ 0)
    (hCont : ContinuousOn Γ (Set.Ici 0)) :
    IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ ↔
      MeasureTheory.IsScalarVolterraSolOn
        (fun a σ ↦ N (t₀ + max 0 (a - σ)) / I₀) 0 (Set.Ici 0)
        (fun a ↦ N (t₀ + a) / (I₀ * (τ (t₀ + a) * susceptibleFromFlow t₀ S₀ N (t₀ + a))))
        Γ := by
  rw [← singleCohort_forward_iff_nonlinearInverseKernel hI₀ hτS,
    MeasureTheory.isScalarVolterraSolOn_iff]
  have hconv : ∀ a ≥ 0,
      (∫ σ in (0 : ℝ)..a, (N (t₀ + max 0 (a - σ)) / I₀) * Γ σ) =
        (1 / I₀) * ∫ σ in (0 : ℝ)..a, Γ σ * N (t₀ + a - σ) := fun a ha ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [Set.uIcc_of_le ha] at hσ
    rw [max_eq_right (sub_nonneg.mpr hσ.2)]
    ring_nf
  constructor
  · intro h
    refine ⟨hCont, fun a ha ↦ ?_⟩
    have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    have ht₀a : t₀ + a ≥ t₀ := le_add_of_nonneg_right ha0
    have ht := h (t₀ + a) ht₀a
    rw [add_sub_cancel_left] at ht
    set P := τ (t₀ + a) * susceptibleFromFlow t₀ S₀ N (t₀ + a)
    have hP : P ≠ 0 := mul_ne_zero (hτS (t₀ + a) ht₀a).1 (hτS (t₀ + a) ht₀a).2
    rw [hconv a ha0]
    refine (eq_div_iff (mul_ne_zero hI₀ hP)).mpr ?_
    calc (Γ a + 1 / I₀ * ∫ σ in (0 : ℝ)..a, Γ σ * N (t₀ + a - σ)) * (I₀ * P)
        = P * (I₀ * Γ a + (I₀ * (1 / I₀)) * ∫ σ in (0 : ℝ)..a, Γ σ * N (t₀ + a - σ)) := by ring
      _ = N (t₀ + a) := by rw [mul_one_div_cancel hI₀, one_mul, ← ht]
  · rintro ⟨_, h⟩ t ht
    have ha : t - t₀ ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr ht
    have heq := h (t - t₀) ha
    rw [hconv (t - t₀) ha, add_sub_cancel] at heq
    set P := τ t * susceptibleFromFlow t₀ S₀ N t
    have hP : P ≠ 0 := mul_ne_zero (hτS t ht).1 (hτS t ht).2
    have hmul := (eq_div_iff (mul_ne_zero hI₀ hP)).mp heq
    calc N t
        = P * (I₀ * Γ (t - t₀) + (I₀ * (1 / I₀)) * ∫ σ in 0..(t - t₀), Γ σ * N (t - σ)) := by
          linear_combination -hmul
      _ = P * (I₀ * Γ (t - t₀) + ∫ σ in 0..(t - t₀), Γ σ * N (t - σ)) := by
          rw [mul_one_div_cancel hI₀, one_mul]

/-- Global existence and uniqueness of a continuous reproduction kernel $\Gamma$ on $[0, \infty)$
solving `IsNonlinearInverseKernelSolution` whenever $I_0 \ne 0$, $\tau$ and $N$ are continuous on
$[t_0, \infty)$, and $\tau(t)$ and $S(t)$ never vanish on $[t_0, \infty)$. -/
theorem exists_continuousOn_nonlinearInverseKernelSolution {t₀ S₀ I₀ : ℝ} {τ N : ℝ → ℝ}
    (hI₀ : I₀ ≠ 0) (hτ_cont : ContinuousOn τ (Set.Ici t₀)) (hτ_ne : ∀ t ≥ t₀, τ t ≠ 0)
    (hN_cont : ContinuousOn N (Set.Ici t₀))
    (hS_ne : ∀ t ≥ t₀, susceptibleFromFlow t₀ S₀ N t ≠ 0) :
    ∃ Γ : ℝ → ℝ,
      ContinuousOn Γ (Set.Ici 0) ∧
      IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ ∧
      ∀ Γ' : ℝ → ℝ,
        ContinuousOn Γ' (Set.Ici 0) →
        IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ' →
        Set.EqOn Γ' Γ (Set.Ici 0) := by
  let K : ℝ → ℝ → ℝ := fun a σ ↦ N (t₀ + max 0 (a - σ)) / I₀
  let g : ℝ → ℝ :=
    fun a ↦ N (t₀ + a) / (I₀ * (τ (t₀ + a) * susceptibleFromFlow t₀ S₀ N (t₀ + a)))
  have hτS : ∀ t ≥ t₀, τ t ≠ 0 ∧ susceptibleFromFlow t₀ S₀ N t ≠ 0 :=
    fun t ht ↦ ⟨hτ_ne t ht, hS_ne t ht⟩
  have hK_cont : Continuous K.uncurry := by
    have hN_comp : Continuous (fun p : ℝ × ℝ ↦ N (t₀ + max 0 (p.1 - p.2))) :=
      hN_cont.comp_continuous (continuous_const.add (continuous_const.max
        (continuous_fst.sub continuous_snd)))
        fun p ↦ Set.mem_Ici.mpr (le_add_of_nonneg_right (le_max_left 0 _))
    exact hN_comp.div_const I₀
  have hmap_shift : MapsTo (fun a : ℝ ↦ t₀ + a) (Set.Ici 0) (Set.Ici t₀) :=
    fun a ha ↦ Set.mem_Ici.mpr (le_add_of_nonneg_right ha)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine (hN_cont.comp (continuousOn_const.add continuousOn_id) hmap_shift).div
      (continuousOn_const.mul
        ((hτ_cont.comp (continuousOn_const.add continuousOn_id) hmap_shift).mul
          ((continuousOn_susceptibleFromFlow hN_cont).comp
            (continuousOn_const.add continuousOn_id) hmap_shift))) fun a ha ↦ ?_
    have ht : t₀ + a ≥ t₀ := le_add_of_nonneg_right ha
    exact mul_ne_zero hI₀ (mul_ne_zero (hτ_ne (t₀ + a) ht) (hS_ne (t₀ + a) ht))
  have hex : ∀ m : ℕ, ∃ u : ℝ → ℝ,
      MeasureTheory.IsScalarVolterraSolOn K 0 (Set.Icc 0 (m + 1 : ℕ)) g u := fun m ↦ by
    obtain ⟨u, hu, _⟩ := MeasureTheory.exists_isScalarVolterraSolOn_Icc
      (a := 0) (b := (m + 1 : ℕ)) (by positivity) hK_cont.continuousOn
      (hg_cont.mono Set.Icc_subset_Ici_self)
    exact ⟨u, hu⟩
  let uSeq : ℕ → ℝ → ℝ := fun m ↦ Classical.choose (hex m)
  have huSeq : ∀ m : ℕ,
      MeasureTheory.IsScalarVolterraSolOn K 0 (Set.Icc 0 (m + 1 : ℕ)) g (uSeq m) :=
    fun m ↦ Classical.choose_spec (hex m)
  have hcompat : ∀ {m n : ℕ}, m ≤ n →
      Set.EqOn (uSeq m) (uSeq n) (Set.Icc 0 (m + 1 : ℕ)) := fun {m n} hmn ↦ by
    have hsub : Set.Icc (0 : ℝ) (m + 1 : ℕ) ⊆ Set.Icc 0 (n + 1 : ℕ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact (huSeq m).eqOn_Icc hK_cont.continuousOn ((huSeq n).mono hsub)
  let Γ : ℝ → ℝ := fun a ↦ uSeq ⌊max 0 a⌋₊ a
  have hΓ_eq_on : ∀ m : ℕ, Set.EqOn Γ (uSeq m) (Set.Icc 0 (m + 1 : ℕ)) := fun m a ha ↦ by
    dsimp only [Γ]
    rw [max_eq_right ha.1]
    set k := ⌊a⌋₊
    rcases le_total k m with hkm | hmk
    · have hak : a ∈ Set.Icc (0 : ℝ) (k + 1 : ℕ) :=
        ⟨ha.1, (Nat.lt_floor_add_one a).le.trans (by norm_cast)⟩
      exact hcompat hkm hak
    · exact (hcompat hmk ha).symm
  have hΓ_cont : ContinuousOn Γ (Set.Ici 0) :=
    continuousOn_Ici_of_forall_Icc fun T hT ↦ by
      let m := ⌊T⌋₊
      have hsub : Set.Icc 0 T ⊆ Set.Icc (0 : ℝ) (m + 1 : ℕ) :=
        Set.Icc_subset_Icc_right ((Nat.lt_floor_add_one T).le.trans (by norm_cast))
      exact ((huSeq m).continuousOn.congr (hΓ_eq_on m)).mono hsub
  have hΓ_vol : MeasureTheory.IsScalarVolterraSolOn K 0 (Set.Ici 0) g Γ := by
    refine ⟨hΓ_cont, fun a ha ↦ ?_⟩
    have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    let m := ⌊a⌋₊
    have ham : a ∈ Set.Icc (0 : ℝ) (m + 1 : ℕ) :=
      ⟨ha0, (Nat.lt_floor_add_one a).le.trans (by norm_cast)⟩
    have hcongr : (∫ σ in (0 : ℝ)..a, K a σ * Γ σ) = ∫ σ in (0 : ℝ)..a, K a σ * uSeq m σ :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [Set.uIcc_of_le ha0] at hσ
        rw [hΓ_eq_on m ⟨hσ.1, hσ.2.trans ham.2⟩]
    rw [hΓ_eq_on m ham, hcongr]
    exact (huSeq m).2 a ham
  have hΓ_inv : IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ :=
    (isNonlinearInverse_iff_scalarVolterra hI₀ hτS hΓ_cont).mpr hΓ_vol
  refine ⟨Γ, hΓ_cont, hΓ_inv, fun Γ' hΓ'_cont hΓ'_inv ↦ ?_⟩
  have hΓ'_vol := (isNonlinearInverse_iff_scalarVolterra hI₀ hτS hΓ'_cont).mp hΓ'_inv
  exact hΓ'_vol.eqOn_Ici hK_cont.continuousOn hΓ_vol

/-- Exact round-trip identifiability of $\Gamma = \mathrm{reproductionKernel}\, \nu\, \beta$ and
$\beta$ from a single-cohort nonlinear Volterra epidemic trajectory $N$: the susceptible trajectory
remains strictly positive on $[t_0, \infty)$, `reproductionKernel ν β` solves the nonlinear inverse
Volterra equation, and every continuous solution $\Gamma$ on $[0, \infty)$ coincides with
`reproductionKernel ν β` and recovers $\beta(a) = e^{\nu a} \Gamma(a)$. -/
theorem reproductionKernel_unique_of_singleCohortVolterra {t₀ S₀ I₀ ν : ℝ} {τ β N : ℝ → ℝ}
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hν : 0 ≤ ν)
    (hτ : IsAdmissibleTransmission t₀ τ) (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0))
    (hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β
      (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N) :
    (∀ t ≥ t₀, 0 < susceptibleFromFlow t₀ S₀ N t) ∧
    IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N (reproductionKernel ν β) ∧
    ∀ Γ : ℝ → ℝ,
      ContinuousOn Γ (Set.Ici 0) →
      IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ →
      ∀ a ≥ 0, Γ a = reproductionKernel ν β a ∧ β a = Real.exp (ν * a) * Γ a := by
  have hΓ_cont : ContinuousOn (reproductionKernel ν β) (Set.Ici 0) := by
    rw [reproductionKernel_def]
    exact (by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-ν * a)).continuousOn.mul hβ_cont
  have hΛ_cont : ContinuousOn (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) (Set.Ici t₀) :=
    continuousOn_const.mul (hΓ_cont.comp (continuousOn_id.sub continuousOn_const)
      fun t ht ↦ sub_nonneg.mpr ht)
  have hS_pos : ∀ t ≥ t₀, 0 < susceptibleFromFlow t₀ S₀ N t :=
    fun t ht ↦ hsol.susceptible_pos hS₀ hτ.continuousOn hν hβ hΛ_cont ht
  have hτS_ne : ∀ t ≥ t₀, τ t ≠ 0 ∧ susceptibleFromFlow t₀ S₀ N t ≠ 0 :=
    fun t ht ↦ ⟨(hτ_pos t ht).ne', (hS_pos t ht).ne'⟩
  obtain ⟨hN_cont, hN_eq⟩ := isVolterraEpidemicSolution_iff.mp hsol
  have hΓ_inv : IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N (reproductionKernel ν β) :=
    (singleCohort_forward_iff_nonlinearInverseKernel hI₀.ne' hτS_ne).mp hN_eq
  obtain ⟨Γ₀, _, _, huniq⟩ := exists_continuousOn_nonlinearInverseKernelSolution
    hI₀.ne' hτ.continuousOn (fun t ht ↦ (hτ_pos t ht).ne') hN_cont (fun t ht ↦ (hS_pos t ht).ne')
  refine ⟨hS_pos, hΓ_inv, fun Γ hΓc hΓsol a ha ↦ ?_⟩
  have heq : Γ a = reproductionKernel ν β a :=
    (huniq Γ hΓc hΓsol ha).trans (huniq (reproductionKernel ν β) hΓ_cont hΓ_inv ha).symm
  refine ⟨heq, ?_⟩
  rw [heq, reproductionKernel_apply, ← mul_assoc, ← Real.exp_add,
    show ν * a + -ν * a = 0 by ring, Real.exp_zero, one_mul]

/-- When $\Gamma(a) = 0$ for all infection ages $a \ge a_+$ ($a_+ > 0$) and $I_0 \ne 0$, any
solution of `IsNonlinearInverseKernelSolution` satisfies the initial-data-free tail relation
$N(t) / (\tau(t) S(t)) = \int_0^{a_+} \Gamma(a)\,N(t - a)\,da$ (and hence
$N(t) = \tau(t) S(t) \int_0^{a_+} \Gamma(a)\,N(t - a)\,da$ when $\tau(t), S(t) \ne 0$) for all
$t \ge t_0 + a_+$. -/
theorem nonlinearInverse_tail_eq_of_support_le {t₀ S₀ I₀ a_plus : ℝ} {τ N Γ : ℝ → ℝ}
    (ha_plus : 0 < a_plus) (hsupp : ∀ a ≥ a_plus, Γ a = 0) (hI₀ : I₀ ≠ 0)
    (hsol : IsNonlinearInverseKernelSolution t₀ S₀ I₀ τ N Γ)
    {t : ℝ} (ht : t ≥ t₀ + a_plus)
    (hτ : τ t ≠ 0) (hS : susceptibleFromFlow t₀ S₀ N t ≠ 0) :
    N t / (τ t * susceptibleFromFlow t₀ S₀ N t) = ∫ a in 0..a_plus, Γ a * N (t - a) ∧
      N t = τ t * susceptibleFromFlow t₀ S₀ N t * ∫ a in 0..a_plus, Γ a * N (t - a) := by
  have ht₀ : t ≥ t₀ := by linarith
  have hge : t - t₀ ≥ a_plus := by linarith
  have heq := isNonlinearInverseKernelSolution_iff.mp hsol t ht₀
  rw [hsupp (t - t₀) hge] at heq
  have hsub0 : N t / (τ t * susceptibleFromFlow t₀ S₀ N t) -
      (∫ a in 0..(t - t₀), Γ a * N (t - a)) = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left (one_div_ne_zero hI₀)
  have htrunc : (∫ a in 0..(t - t₀), Γ a * N (t - a)) = ∫ a in 0..a_plus, Γ a * N (t - a) := by
    rw [intervalIntegral.integral_of_le (ha_plus.le.trans hge),
      intervalIntegral.integral_of_le ha_plus.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    by_cases ha0 : 0 < a
    · by_cases hap : a ≤ a_plus
      · rw [Set.indicator_of_mem (show a ∈ Set.Ioc 0 (t - t₀) from ⟨ha0, hap.trans hge⟩),
          Set.indicator_of_mem (show a ∈ Set.Ioc 0 a_plus from ⟨ha0, hap⟩)]
      · rw [Set.indicator_of_notMem (fun h : a ∈ Set.Ioc 0 a_plus ↦ hap h.2)]
        by_cases hat : a ≤ t - t₀
        · rw [Set.indicator_of_mem (show a ∈ Set.Ioc 0 (t - t₀) from ⟨ha0, hat⟩),
            hsupp a (le_of_not_ge hap), zero_mul]
        · rw [Set.indicator_of_notMem (fun h : a ∈ Set.Ioc 0 (t - t₀) ↦ hat h.2)]
    · rw [Set.indicator_of_notMem (fun h : a ∈ Set.Ioc 0 (t - t₀) ↦ ha0 h.1),
        Set.indicator_of_notMem (fun h : a ∈ Set.Ioc 0 a_plus ↦ ha0 h.1)]
  have hdiv : N t / (τ t * susceptibleFromFlow t₀ S₀ N t) = ∫ a in 0..a_plus, Γ a * N (t - a) := by
    linarith
  exact ⟨hdiv, mul_comm (∫ a in 0..a_plus, Γ a * N (t - a)) _ ▸
    (div_eq_iff (mul_ne_zero hτ hS)).mp hdiv⟩

/-- Relation between `dailyReproduction` and `reproductionKernel`:
$R_0(a) = \tau S_0 \Gamma(a)$. -/
theorem dailyReproduction_eq_mul_reproductionKernel (τ S₀ ν : ℝ) (β : ℝ → ℝ) (a : ℝ) :
    dailyReproduction τ S₀ ν β a = τ * S₀ * reproductionKernel ν β a := by
  rw [dailyReproduction_apply, reproductionKernel_apply]; ring

/-- Under constant transmission rate $\tau_0 \ne 0$ and constant susceptible count $S_0 \ne 0$,
the inverse equation for $\Gamma$ is equivalent to `IsInverseReproductionSolution` for the scaled
daily reproduction kernel $R_0(a) = \tau_0 S_0 \Gamma(a)$. -/
theorem isNonlinearInverseKernelSolution_const_iff {t₀ τ₀ S₀ I₀ : ℝ} {N Γ : ℝ → ℝ}
    (hτ : τ₀ ≠ 0) (hS₀ : S₀ ≠ 0) :
    (∀ t ≥ t₀,
        Γ (t - t₀) =
          (1 / I₀) * (N t / (τ₀ * S₀) - ∫ a in 0..(t - t₀), Γ a * N (t - a))) ↔
      IsInverseReproductionSolution t₀ I₀ N (fun a ↦ τ₀ * S₀ * Γ a) := by
  rw [isInverseReproductionSolution_iff]
  have hP : τ₀ * S₀ ≠ 0 := mul_ne_zero hτ hS₀
  constructor
  · intro h a ha
    have ht := h (a + t₀) (by linarith)
    rw [add_sub_cancel_right] at ht
    have hmul := congrArg (τ₀ * S₀ * ·) ht
    have hint : τ₀ * S₀ * (∫ σ in 0..a, Γ σ * N (a + t₀ - σ)) =
        ∫ σ in 0..a, (τ₀ * S₀ * Γ σ) * N (a - σ + t₀) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      ring_nf
    have hrhs : τ₀ * S₀ * ((1 / I₀) * (N (a + t₀) / (τ₀ * S₀) -
        ∫ σ in 0..a, Γ σ * N (a + t₀ - σ))) =
        N (a + t₀) / I₀ - (1 / I₀) * ∫ σ in 0..a, (τ₀ * S₀ * Γ σ) * N (a - σ + t₀) := by
      calc τ₀ * S₀ * ((1 / I₀) * (N (a + t₀) / (τ₀ * S₀) -
              ∫ σ in 0..a, Γ σ * N (a + t₀ - σ)))
          = (1 / I₀) * ((τ₀ * S₀) * (N (a + t₀) / (τ₀ * S₀)) -
              (τ₀ * S₀ * ∫ σ in 0..a, Γ σ * N (a + t₀ - σ))) := by ring
        _ = N (a + t₀) / I₀ -
              (1 / I₀) * ∫ σ in 0..a, (τ₀ * S₀ * Γ σ) * N (a - σ + t₀) := by
            rw [mul_div_cancel₀ _ hP, hint]; ring
    exact hmul.trans hrhs
  · intro h t ht
    have ha := h (t - t₀) (sub_nonneg.mpr ht)
    rw [sub_add_cancel] at ha
    have hint : (∫ σ in 0..(t - t₀), (τ₀ * S₀ * Γ σ) * N (t - t₀ - σ + t₀)) =
        (τ₀ * S₀) * ∫ σ in 0..(t - t₀), Γ σ * N (t - σ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      ring_nf
    rw [hint] at ha
    have hdiv := congrArg (· / (τ₀ * S₀)) ha
    rw [mul_div_cancel_left₀ _ hP] at hdiv
    exact hdiv.trans (by field_simp [hP])

/-! ### 2. Pure Exponential Decay Reconstruction -/

/-- Purely exponentially decaying incidence flow
$N(t) = \chi_1 I_0 e^{-\chi_2 (t - t_0)}$. -/
def expDecayFlow (t₀ I₀ χ₁ χ₂ t : ℝ) : ℝ :=
  χ₁ * I₀ * Real.exp (-χ₂ * (t - t₀))

/-- Definitional unfolding of `expDecayFlow`. -/
theorem expDecayFlow_def (t₀ I₀ χ₁ χ₂ : ℝ) :
    expDecayFlow t₀ I₀ χ₁ χ₂ = fun t ↦ χ₁ * I₀ * Real.exp (-χ₂ * (t - t₀)) := by rfl

@[simp, grind =]
theorem expDecayFlow_apply (t₀ I₀ χ₁ χ₂ t : ℝ) :
    expDecayFlow t₀ I₀ χ₁ χ₂ t = χ₁ * I₀ * Real.exp (-χ₂ * (t - t₀)) := by rfl

/-- Closed-form daily reproduction kernel $R_0(a) = \chi_1 e^{-(\chi_1 + \chi_2) a}$ corresponding
to `expDecayFlow`. -/
def expDecayReproduction (χ₁ χ₂ a : ℝ) : ℝ :=
  χ₁ * Real.exp (-(χ₁ + χ₂) * a)

/-- Definitional unfolding of `expDecayReproduction`. -/
theorem expDecayReproduction_def (χ₁ χ₂ : ℝ) :
    expDecayReproduction χ₁ χ₂ = fun a ↦ χ₁ * Real.exp (-(χ₁ + χ₂) * a) := by rfl

@[simp, grind =]
theorem expDecayReproduction_apply (χ₁ χ₂ a : ℝ) :
    expDecayReproduction χ₁ χ₂ a = χ₁ * Real.exp (-(χ₁ + χ₂) * a) := by rfl

/-- Initial value $R_0(0) = \chi_1$ of `expDecayReproduction`. -/
theorem expDecayReproduction_zero (χ₁ χ₂ : ℝ) :
    expDecayReproduction χ₁ χ₂ 0 = χ₁ := by simp

/-- Linear ODE $R_0'(a) = -(\chi_1 + \chi_2) R_0(a)$ satisfied everywhere by
`expDecayReproduction`. -/
theorem hasDerivAt_expDecayReproduction (χ₁ χ₂ a : ℝ) :
    HasDerivAt (expDecayReproduction χ₁ χ₂) (-(χ₁ + χ₂) * expDecayReproduction χ₁ χ₂ a) a := by
  rw [expDecayReproduction_def]
  have hd : HasDerivAt (fun x : ℝ ↦ -(χ₁ + χ₂) * x) (-(χ₁ + χ₂)) a := by
    simpa only [mul_one] using (hasDerivAt_id' a).const_mul (-(χ₁ + χ₂))
  convert hd.exp.const_mul χ₁ using 1
  ring

/-- For any $I_0 \ne 0$ and any $\chi_1, \chi_2 \in \mathbb{R}$, `expDecayReproduction χ₁ χ₂`
solves the inverse Volterra equation `IsInverseReproductionSolution` for `expDecayFlow`. -/
theorem isInverseReproductionSolution_expDecayReproduction {t₀ I₀ : ℝ} (hI₀ : I₀ ≠ 0)
    (χ₁ χ₂ : ℝ) :
    IsInverseReproductionSolution t₀ I₀ (expDecayFlow t₀ I₀ χ₁ χ₂)
      (expDecayReproduction χ₁ χ₂) := by
  rw [isInverseReproductionSolution_iff]
  intro a _ha
  by_cases hχ₁ : χ₁ = 0
  · simp [hχ₁]
  · have hrew : (∫ s in 0..a,
        expDecayReproduction χ₁ χ₂ s * expDecayFlow t₀ I₀ χ₁ χ₂ (a - s + t₀)) =
        (-I₀ * χ₁ * Real.exp (-χ₂ * a)) * ∫ s in 0..a, (-χ₁) * Real.exp (-χ₁ * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [expDecayReproduction_apply, expDecayFlow_apply, add_sub_cancel_right]
      have hexp : Real.exp (-(χ₁ + χ₂) * s) * Real.exp (-χ₂ * (a - s)) =
          Real.exp (-χ₂ * a) * Real.exp (-χ₁ * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc χ₁ * Real.exp (-(χ₁ + χ₂) * s) * (χ₁ * I₀ * Real.exp (-χ₂ * (a - s)))
          = I₀ * χ₁ ^ 2 * (Real.exp (-(χ₁ + χ₂) * s) * Real.exp (-χ₂ * (a - s))) := by ring
        _ = I₀ * χ₁ ^ 2 * (Real.exp (-χ₂ * a) * Real.exp (-χ₁ * s)) := by rw [hexp]
        _ = -I₀ * χ₁ * Real.exp (-χ₂ * a) * (-χ₁ * Real.exp (-χ₁ * s)) := by ring
    have hftc : (∫ s in 0..a, (-χ₁) * Real.exp (-χ₁ * s)) = Real.exp (-χ₁ * a) - 1 := by
      have hd : ∀ s ∈ Set.uIcc 0 a,
          HasDerivAt (fun x : ℝ ↦ Real.exp (-χ₁ * x)) ((-χ₁) * Real.exp (-χ₁ * s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -χ₁ * x) (-χ₁) s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-χ₁)
        convert h1.exp using 1; ring
      simpa only [mul_zero, Real.exp_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s : ℝ ↦ (-χ₁) * Real.exp (-χ₁ * s)).intervalIntegrable 0 a)
    rw [hrew, hftc, expDecayReproduction_apply, expDecayFlow_apply, add_sub_cancel_right]
    have hdiv : χ₁ * I₀ * Real.exp (-χ₂ * a) / I₀ = χ₁ * Real.exp (-χ₂ * a) := by
      rw [mul_right_comm, mul_div_cancel_right₀ _ hI₀]
    have hmul : 1 / I₀ * (-I₀ * χ₁ * Real.exp (-χ₂ * a) * (Real.exp (-χ₁ * a) - 1)) =
        -χ₁ * Real.exp (-χ₂ * a) * (Real.exp (-χ₁ * a) - 1) := by
      calc 1 / I₀ * (-I₀ * χ₁ * Real.exp (-χ₂ * a) * (Real.exp (-χ₁ * a) - 1))
          = -((1 / I₀) * I₀) * χ₁ * Real.exp (-χ₂ * a) * (Real.exp (-χ₁ * a) - 1) := by ring
        _ = -χ₁ * Real.exp (-χ₂ * a) * (Real.exp (-χ₁ * a) - 1) := by
          rw [one_div_mul_cancel hI₀]; ring
    have hexp_sum : Real.exp (-χ₂ * a) * Real.exp (-χ₁ * a) = Real.exp (-(χ₁ + χ₂) * a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hdiv, hmul]
    linear_combination -χ₁ * hexp_sum

/-- Uniqueness of `expDecayReproduction` among continuous solutions of
`IsInverseReproductionSolution` on $[0, \infty)$ for `expDecayFlow`. -/
theorem eqOn_expDecayReproduction_of_isInverseReproductionSolution {t₀ I₀ χ₁ χ₂ : ℝ}
    (hI₀ : I₀ ≠ 0) {R₀ : ℝ → ℝ} (hR₀_cont : ContinuousOn R₀ (Set.Ici 0))
    (hsol : IsInverseReproductionSolution t₀ I₀ (expDecayFlow t₀ I₀ χ₁ χ₂) R₀) :
    Set.EqOn R₀ (expDecayReproduction χ₁ χ₂) (Set.Ici 0) := by
  let K : ℝ → ℝ → ℝ := fun a s ↦ (1 / I₀) * expDecayFlow t₀ I₀ χ₁ χ₂ (a - s + t₀)
  let g : ℝ → ℝ := fun a ↦ expDecayFlow t₀ I₀ χ₁ χ₂ (a + t₀) / I₀
  have hK : Continuous K.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦ (1 / I₀) * expDecayFlow t₀ I₀ χ₁ χ₂ (p.1 - p.2 + t₀)
    simp only [expDecayFlow_apply]
    fun_prop
  have toVol : ∀ {u : ℝ → ℝ}, ContinuousOn u (Set.Ici 0) →
      IsInverseReproductionSolution t₀ I₀ (expDecayFlow t₀ I₀ χ₁ χ₂) u →
      MeasureTheory.IsScalarVolterraSolOn K 0 (Set.Ici 0) g u := fun {u} huc husol ↦ by
    rw [MeasureTheory.isScalarVolterraSolOn_iff]
    refine ⟨huc, fun a ha ↦ ?_⟩
    have heq := isInverseReproductionSolution_iff.mp husol a ha
    have hint : (∫ s in 0..a, K a s * u s) =
        (1 / I₀) * ∫ s in 0..a, u s * expDecayFlow t₀ I₀ χ₁ χ₂ (a - s + t₀) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [K]; ring
    rw [hint]; dsimp only [g]; linarith
  have hexp_cont : ContinuousOn (expDecayReproduction χ₁ χ₂) (Set.Ici 0) := by
    rw [expDecayReproduction_def]; exact (by fun_prop : Continuous _).continuousOn
  exact (toVol hR₀_cont hsol).eqOn_Ici hK.continuousOn
    (toVol hexp_cont (isInverseReproductionSolution_expDecayReproduction hI₀ χ₁ χ₂))

/-! ### 3. Delayed Exponential Decay: Disproof of Displayed Formula and Method-of-Steps Solution -/

/-- Delayed exponentially decaying incidence flow starting at $t_1 > t_0$:
$N(t) = I_0 \chi_1 e^{-\chi_2 (t - t_0)}$ for $t \ge t_1$, and $0$ for $t < t_1$. -/
def delayedExpDecayFlow (t₀ t₁ I₀ χ₁ χ₂ t : ℝ) : ℝ :=
  if t₁ ≤ t then I₀ * χ₁ * Real.exp (-χ₂ * (t - t₀)) else 0

/-- Definitional unfolding of `delayedExpDecayFlow`. -/
theorem delayedExpDecayFlow_def (t₀ t₁ I₀ χ₁ χ₂ : ℝ) :
    delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ =
      fun t ↦ if t₁ ≤ t then I₀ * χ₁ * Real.exp (-χ₂ * (t - t₀)) else 0 := by rfl

@[simp, grind =]
theorem delayedExpDecayFlow_apply (t₀ t₁ I₀ χ₁ χ₂ t : ℝ) :
    delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ t =
      if t₁ ≤ t then I₀ * χ₁ * Real.exp (-χ₂ * (t - t₀)) else 0 := by rfl

/-- Candidate delayed-decay daily reproduction formula equal to $0$ for $a \le a_1$ and
$\chi_1 e^{\chi_1 a_1} e^{-(\chi_1 + \chi_2) a}$ for $a > a_1$. -/
def paperClaimedDelayedReproduction (a₁ χ₁ χ₂ a : ℝ) : ℝ :=
  if a ≤ a₁ then 0 else χ₁ * Real.exp (χ₁ * a₁) * Real.exp (-(χ₁ + χ₂) * a)

/-- Definitional unfolding of `paperClaimedDelayedReproduction`. -/
theorem paperClaimedDelayedReproduction_def (a₁ χ₁ χ₂ : ℝ) :
    paperClaimedDelayedReproduction a₁ χ₁ χ₂ =
      fun a ↦ if a ≤ a₁ then 0 else χ₁ * Real.exp (χ₁ * a₁) * Real.exp (-(χ₁ + χ₂) * a) := by rfl

@[simp, grind =]
theorem paperClaimedDelayedReproduction_apply (a₁ χ₁ χ₂ a : ℝ) :
    paperClaimedDelayedReproduction a₁ χ₁ χ₂ a =
      if a ≤ a₁ then 0 else χ₁ * Real.exp (χ₁ * a₁) * Real.exp (-(χ₁ + χ₂) * a) := by rfl

/-- Every solution $R_0$ of `IsInverseReproductionSolution` for `delayedExpDecayFlow` vanishes on
$[0, t_1 - t_0)$. -/
theorem eq_zero_on_Ico_of_isInverseReproductionSolution_delayed {t₀ t₁ I₀ χ₁ χ₂ : ℝ} {R₀ : ℝ → ℝ}
    (hsol : IsInverseReproductionSolution t₀ I₀ (delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂) R₀)
    {a : ℝ} (ha : a ∈ Set.Ico 0 (t₁ - t₀)) :
    R₀ a = 0 := by
  have heq := isInverseReproductionSolution_iff.mp hsol a ha.1
  have hN0 : delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a + t₀) = 0 := by
    rw [delayedExpDecayFlow_apply, ite_eq_right (by linarith [ha.2])]
  have hint0 : (∫ σ in 0..a, R₀ σ * delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - σ + t₀)) = 0 := by
    have hcongr : (∫ σ in 0..a, R₀ σ * delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - σ + t₀)) =
        ∫ _ in 0..a, (0 : ℝ) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [Set.uIcc_of_le ha.1] at hσ
        rw [delayedExpDecayFlow_apply, ite_eq_right (by linarith [hσ.1, ha.2]), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [heq, hN0, hint0]
  ring

/-- For $t_0 < t_1$ and $I_0 \ne 0$, every solution $R_0$ of `IsInverseReproductionSolution` for
`delayedExpDecayFlow` satisfies $R_0(a) = \chi_1 e^{-\chi_2 a}$ on
$[t_1 - t_0, 2 (t_1 - t_0))$. -/
theorem eq_exp_on_Ico_of_isInverseReproductionSolution_delayed {t₀ t₁ I₀ χ₁ χ₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (hI₀ : I₀ ≠ 0) {R₀ : ℝ → ℝ}
    (hsol : IsInverseReproductionSolution t₀ I₀ (delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂) R₀)
    {a : ℝ} (ha : a ∈ Set.Ico (t₁ - t₀) (2 * (t₁ - t₀))) :
    R₀ a = χ₁ * Real.exp (-χ₂ * a) := by
  have ha0 : 0 ≤ a := by linarith [ht₀₁, ha.1]
  have heq := isInverseReproductionSolution_iff.mp hsol a ha0
  have hNa : delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a + t₀) / I₀ = χ₁ * Real.exp (-χ₂ * a) := by
    rw [delayedExpDecayFlow_apply, ite_eq_left (by linarith [ha.1]), add_sub_cancel_right]
    field_simp [hI₀]
  have hint0 : (∫ σ in 0..a, R₀ σ * delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - σ + t₀)) = 0 := by
    have hcongr : (∫ σ in 0..a, R₀ σ * delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - σ + t₀)) =
        ∫ _ in 0..a, (0 : ℝ) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [Set.uIcc_of_le ha0] at hσ
        by_cases hlt : σ < t₁ - t₀
        · rw [eq_zero_on_Ico_of_isInverseReproductionSolution_delayed hsol ⟨hσ.1, hlt⟩, zero_mul]
        · rw [delayedExpDecayFlow_apply, ite_eq_right (by linarith [ha.2, hlt]), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [heq, hNa, hint0, mul_zero, sub_zero]

/-- On the open interval $(a_1, 2 a_1)$, `paperClaimedDelayedReproduction` differs strictly from
$\chi_1 e^{-\chi_2 a}$ at every point whenever $\chi_1 \ne 0$. -/
theorem paperClaimedDelayedReproduction_ne_on_Ioo {a₁ χ₁ : ℝ} (hχ₁ : χ₁ ≠ 0) (χ₂ : ℝ)
    {a : ℝ} (ha : a ∈ Set.Ioo a₁ (2 * a₁)) :
    paperClaimedDelayedReproduction a₁ χ₁ χ₂ a ≠ χ₁ * Real.exp (-χ₂ * a) := by
  rw [paperClaimedDelayedReproduction_apply, ite_eq_right (not_le.mpr ha.1)]
  intro heq
  have hprod : χ₁ * Real.exp (χ₁ * a₁) * Real.exp (-(χ₁ + χ₂) * a) =
      (χ₁ * Real.exp (-χ₂ * a)) * Real.exp (-χ₁ * (a - a₁)) := by
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hprod] at heq
  have hne : χ₁ * Real.exp (-χ₂ * a) ≠ 0 := mul_ne_zero hχ₁ (Real.exp_pos _).ne'
  have hexp1 : Real.exp (-χ₁ * (a - a₁)) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact mul_left_cancel₀ hne (by simpa only [mul_one] using heq)
  have hzero : -χ₁ * (a - a₁) = 0 := Real.exp_injective hexp1
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hχ₁ (neg_eq_zero.mp h1)
  · linarith [ha.1]

/-- Non-solution theorem for `paperClaimedDelayedReproduction`: for every $t_0 < t_1$, $I_0 \ne 0$,
$\chi_1 \ne 0$, and $\chi_2 \in \mathbb{R}$, `paperClaimedDelayedReproduction` does not satisfy
`IsInverseReproductionSolution` for `delayedExpDecayFlow`. -/
theorem not_isInverseReproductionSolution_paperClaimedDelayedReproduction
    {t₀ t₁ I₀ χ₁ : ℝ} (ht₀₁ : t₀ < t₁) (hI₀ : I₀ ≠ 0) (hχ₁ : χ₁ ≠ 0) (χ₂ : ℝ) :
    ¬ IsInverseReproductionSolution t₀ I₀ (delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂)
        (paperClaimedDelayedReproduction (t₁ - t₀) χ₁ χ₂) := by
  intro hsol
  set a₁ := t₁ - t₀
  have ha₁ : 0 < a₁ := sub_pos.mpr ht₀₁
  let a := (3 / 2 : ℝ) * a₁
  have ha_Ioo : a ∈ Set.Ioo a₁ (2 * a₁) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have heq := eq_exp_on_Ico_of_isInverseReproductionSolution_delayed ht₀₁ hI₀ hsol
    ⟨ha_Ioo.1.le, ha_Ioo.2⟩
  exact paperClaimedDelayedReproduction_ne_on_Ioo hχ₁ χ₂ ha_Ioo heq

/-- Concrete positive-parameter counterexample (`t₀ = 0, t₁ = 1, I₀ = 1, χ₁ = 1, χ₂ = 1`) showing
that `paperClaimedDelayedReproduction` does not satisfy `IsInverseReproductionSolution` for
`delayedExpDecayFlow`. -/
theorem counterexample_paperClaimedDelayedReproduction_unit :
    ¬ IsInverseReproductionSolution 0 1 (delayedExpDecayFlow 0 1 1 1 1)
        (paperClaimedDelayedReproduction 1 1 1) := by
  simpa only [sub_zero] using
    not_isInverseReproductionSolution_paperClaimedDelayedReproduction
      zero_lt_one one_ne_zero one_ne_zero 1

/-- Exact closed-form daily reproduction kernel solving `IsInverseReproductionSolution` for
`delayedExpDecayFlow` via the method of steps: $0$ for $a < a_1$, and
$e^{-\chi_2 a} \sum_{m = 0}^{\lfloor a / a_1 \rfloor - 1} \frac{(-\chi_1)^m \chi_1}{m!}
(a - (m + 1) a_1)^m$ for $a \ge a_1$. -/
def delayedExpReproduction (a₁ χ₁ χ₂ a : ℝ) : ℝ :=
  if a < a₁ then 0
  else Real.exp (-χ₂ * a) *
    ∑ m ∈ Finset.range ⌊a / a₁⌋₊,
      (-χ₁) ^ m * χ₁ / (m.factorial : ℝ) * (a - ((m + 1 : ℕ) : ℝ) * a₁) ^ m

/-- Definitional unfolding of `delayedExpReproduction`. -/
theorem delayedExpReproduction_def (a₁ χ₁ χ₂ : ℝ) :
    delayedExpReproduction a₁ χ₁ χ₂ = fun a ↦
      if a < a₁ then 0
      else Real.exp (-χ₂ * a) *
        ∑ m ∈ Finset.range ⌊a / a₁⌋₊,
          (-χ₁) ^ m * χ₁ / (m.factorial : ℝ) * (a - ((m + 1 : ℕ) : ℝ) * a₁) ^ m := by rfl

@[simp, grind =]
theorem delayedExpReproduction_apply (a₁ χ₁ χ₂ a : ℝ) :
    delayedExpReproduction a₁ χ₁ χ₂ a =
      if a < a₁ then 0
      else Real.exp (-χ₂ * a) *
        ∑ m ∈ Finset.range ⌊a / a₁⌋₊,
          (-χ₁) ^ m * χ₁ / (m.factorial : ℝ) * (a - ((m + 1 : ℕ) : ℝ) * a₁) ^ m := by rfl

/-- On $(-\infty, a_1)$ (in particular $[0, a_1)$), `delayedExpReproduction` vanishes. -/
theorem delayedExpReproduction_of_lt {a₁ χ₁ χ₂ a : ℝ} (ha : a < a₁) :
    delayedExpReproduction a₁ χ₁ χ₂ a = 0 := by
  rw [delayedExpReproduction_apply, ite_eq_left ha]

/-- On the first active latency window $[a_1, 2 a_1)$ ($a_1 > 0$), `delayedExpReproduction` equals
$\chi_1 e^{-\chi_2 a}$. -/
theorem delayedExpReproduction_of_mem_Ico_two {a₁ χ₁ χ₂ a : ℝ} (ha₁ : 0 < a₁)
    (ha : a ∈ Set.Ico a₁ (2 * a₁)) :
    delayedExpReproduction a₁ χ₁ χ₂ a = χ₁ * Real.exp (-χ₂ * a) := by
  have hfloor : ⌊a / a₁⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg (ha₁.le.trans ha.1) ha₁.le)]
    exact ⟨(le_div_iff₀ ha₁).mpr (by push_cast; linarith [ha.1]),
      (div_lt_iff₀ ha₁).mpr (by push_cast; linarith [ha.2])⟩
  rw [delayedExpReproduction_apply, ite_eq_right (not_lt.mpr ha.1), hfloor, Finset.sum_range_one]
  simp [Nat.factorial_zero, mul_comm]

/-- On the second latency window $[2 a_1, 3 a_1)$ ($a_1 > 0$), `delayedExpReproduction` equals
$e^{-\chi_2 a} (\chi_1 - \chi_1^2 (a - 2 a_1))$. -/
theorem delayedExpReproduction_of_mem_Ico_three {a₁ χ₁ χ₂ a : ℝ} (ha₁ : 0 < a₁)
    (ha : a ∈ Set.Ico (2 * a₁) (3 * a₁)) :
    delayedExpReproduction a₁ χ₁ χ₂ a =
      Real.exp (-χ₂ * a) * (χ₁ - χ₁ ^ 2 * (a - 2 * a₁)) := by
  have ha_ge : a₁ ≤ a := by linarith [ha.1]
  have hfloor : ⌊a / a₁⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (div_nonneg (ha₁.le.trans ha_ge) ha₁.le)]
    exact ⟨(le_div_iff₀ ha₁).mpr (by push_cast; linarith [ha.1]),
      (div_lt_iff₀ ha₁).mpr (by push_cast; linarith [ha.2])⟩
  rw [delayedExpReproduction_apply, ite_eq_right (not_lt.mpr ha_ge), hfloor,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.reduceAdd, Nat.cast_ofNat]
  ring

private def delayedStepTerm (a₁ χ₁ : ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  if a < ((m + 1 : ℕ) : ℝ) * a₁ then 0
  else (-χ₁) ^ m * χ₁ / (m.factorial : ℝ) * (a - ((m + 1 : ℕ) : ℝ) * a₁) ^ m

private lemma continuous_delayedStepTerm_of_pos (a₁ χ₁ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (delayedStepTerm a₁ χ₁ m) := by
  let c := ((m + 1 : ℕ) : ℝ) * a₁
  have hm0 : m ≠ 0 := Nat.ne_zero_of_lt hm
  have hunion : (Set.univ : Set ℝ) = Set.Iic c ∪ Set.Ici c :=
    (Set.Iic_union_Ici).symm
  rw [← continuousOn_univ, hunion]
  have h1 : ContinuousOn (delayedStepTerm a₁ χ₁ m) (Set.Iic c) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun a ha ↦ ?_
    dsimp only [delayedStepTerm]
    rcases lt_or_eq_of_le ha with hlt | rfl
    · exact ite_eq_left hlt
    · rw [ite_eq_right (lt_irrefl c), sub_self, zero_pow hm0, mul_zero]
  have h2 : ContinuousOn (delayedStepTerm a₁ χ₁ m) (Set.Ici c) := by
    refine (by fun_prop : Continuous fun a : ℝ ↦
      (-χ₁) ^ m * χ₁ / (m.factorial : ℝ) * (a - c) ^ m).continuousOn.congr fun a ha ↦ ?_
    dsimp only [delayedStepTerm]
    exact ite_eq_right (not_lt.mpr ha)
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

private lemma delayedExpReproduction_eq_sum_delayedStepTerm {a₁ : ℝ} (ha₁ : 0 < a₁)
    (χ₁ χ₂ : ℝ) {N : ℕ} {a : ℝ} (haN : a < ((N + 1 : ℕ) : ℝ) * a₁) :
    delayedExpReproduction a₁ χ₁ χ₂ a =
      Real.exp (-χ₂ * a) * ∑ m ∈ Finset.range (N + 1), delayedStepTerm a₁ χ₁ m a := by
  by_cases ha : a < a₁
  · rw [delayedExpReproduction_of_lt ha]
    have hsum0 : (∑ m ∈ Finset.range (N + 1), delayedStepTerm a₁ χ₁ m a) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        dsimp only [delayedStepTerm]
        have hle : a₁ ≤ ((m + 1 : ℕ) : ℝ) * a₁ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ (m + 1 : ℕ)) ha₁.le
        exact ite_eq_left (ha.trans_le hle)
    rw [hsum0, mul_zero]
  · have ha_ge : a₁ ≤ a := not_lt.mp ha
    have hdiv_nn : 0 ≤ a / a₁ := div_nonneg (ha₁.le.trans ha_ge) ha₁.le
    have hfloor_lt : ⌊a / a₁⌋₊ < N + 1 :=
      (Nat.floor_lt hdiv_nn).mpr ((div_lt_iff₀ ha₁).mpr haN)
    rw [delayedExpReproduction_apply, ite_eq_right ha]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono hfloor_lt.le)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < ⌊a / a₁⌋₊ := Finset.mem_range.mp hm
      have hm_le : ((m + 1 : ℕ) : ℝ) * a₁ ≤ a :=
        (le_div_iff₀ ha₁).mp ((by exact_mod_cast hm_lt : ((m + 1 : ℕ) : ℝ) ≤ ⌊a / a₁⌋₊).trans
          (Nat.floor_le hdiv_nn))
      dsimp only [delayedStepTerm]
      rw [ite_eq_right (not_lt.mpr hm_le)]
    · intro m _ hm_not
      have hm_ge : ⌊a / a₁⌋₊ ≤ m := not_lt.mp (hm_not ∘ Finset.mem_range.mpr)
      have ha_lt : a < ((m + 1 : ℕ) : ℝ) * a₁ :=
        (div_lt_iff₀ ha₁).mp ((Nat.lt_floor_add_one (a / a₁)).trans_le
          (by exact_mod_cast Nat.add_le_add_right hm_ge 1))
      dsimp only [delayedStepTerm]
      exact ite_eq_left ha_lt

private lemma integral_delayedStepTerm_eq_neg_succ {a₁ : ℝ} (ha₁ : 0 < a₁) (χ₁ : ℝ) (m : ℕ)
    {a : ℝ} (ha : a₁ ≤ a) :
    χ₁ * (∫ σ in 0..(a - a₁), delayedStepTerm a₁ χ₁ m σ) =
      -delayedStepTerm a₁ χ₁ (m + 1) a := by
  let c : ℝ := ((m + 1 : ℕ) : ℝ) * a₁
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_succ : ((m + 1 + 1 : ℕ) : ℝ) * a₁ = c + a₁ := by dsimp only [c]; push_cast; ring
  by_cases hcmp : a - a₁ ≤ c
  · have hint0 : (∫ σ in 0..(a - a₁), delayedStepTerm a₁ χ₁ m σ) = 0 := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr ha),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ by
        dsimp only [delayedStepTerm]
        exact ite_eq_left (hσ.2.trans_le hcmp)
    rw [hint0, mul_zero]; symm
    dsimp only [delayedStepTerm]
    rw [hc_succ]
    rcases lt_or_eq_of_le hcmp with hlt | heq
    · rw [ite_eq_left (by linarith), neg_zero]
    · rw [ite_eq_right (by linarith), show a - (c + a₁) = 0 by linarith,
        zero_pow (Nat.succ_ne_zero m), mul_zero, neg_zero]
  · push Not at hcmp
    have hint_left_eq : (∫ σ in 0..c, delayedStepTerm a₁ χ₁ m σ) = 0 := by
      rw [intervalIntegral.integral_of_le hc_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ by
        dsimp only [delayedStepTerm]; exact ite_eq_left hσ.2
    have hint_left : IntervalIntegrable (delayedStepTerm a₁ χ₁ m) volume 0 c := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc_pos.le]
      exact (integrableOn_zero (s := Set.Ioo 0 c)).congr_fun
        (fun σ hσ ↦ by dsimp only [delayedStepTerm]; exact (ite_eq_left hσ.2).symm)
        measurableSet_Ioo
    let poly : ℝ → ℝ := fun σ ↦ (-χ₁) ^ m * χ₁ / (m.factorial : ℝ) * (σ - c) ^ m
    have hpoly_eq : ∀ σ ∈ Set.uIcc c (a - a₁), delayedStepTerm a₁ χ₁ m σ = poly σ := fun σ hσ ↦ by
      rw [Set.uIcc_of_le hcmp.le] at hσ
      dsimp only [delayedStepTerm, poly, c]
      exact ite_eq_right (not_lt.mpr hσ.1)
    have hint_right : IntervalIntegrable (delayedStepTerm a₁ χ₁ m) volume c (a - a₁) :=
      ((by fun_prop : Continuous poly).intervalIntegrable c (a - a₁)).congr
        fun σ hσ ↦ (hpoly_eq σ (Set.uIoc_subset_uIcc hσ)).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      hint_left_eq, zero_add, intervalIntegral.integral_congr hpoly_eq]
    dsimp only [poly]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) c,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    dsimp only [delayedStepTerm]
    rw [hc_succ, ite_eq_right (by linarith), show a - (c + a₁) = a - a₁ - c by ring,
      Nat.factorial_succ]
    push_cast
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hm1]
    ring

/-- Continuity of `delayedExpReproduction a₁ χ₁ χ₂` on $[a_1, \infty)$ ($a_1 > 0$), including
across every delay knot $k a_1$ for $k \ge 2$. -/
theorem continuousOn_delayedExpReproduction_Ici {a₁ : ℝ} (ha₁ : 0 < a₁) (χ₁ χ₂ : ℝ) :
    ContinuousOn (delayedExpReproduction a₁ χ₁ χ₂) (Set.Ici a₁) := by
  intro a₀ ha₀
  have ha₀_ge : a₁ ≤ a₀ := Set.mem_Ici.mp ha₀
  let N : ℕ := ⌊a₀ / a₁⌋₊ + 1
  let B : ℝ := ((N + 1 : ℕ) : ℝ) * a₁
  have ha₀_lt : a₀ < B := by
    dsimp only [B, N]
    exact (div_lt_iff₀ ha₁).mp ((Nat.lt_floor_add_one (a₀ / a₁)).trans
      (by exact_mod_cast Nat.lt_succ_self (⌊a₀ / a₁⌋₊ + 1)))
  let S : ℝ → ℝ := fun a ↦
    Real.exp (-χ₂ * a) * ∑ m ∈ Finset.range (N + 1), delayedStepTerm a₁ χ₁ m a
  have hS_cont : ContinuousOn S (Set.Ici a₁) := by
    refine (by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-χ₂ * a)).continuousOn.mul
      (continuousOn_finsetSum _ fun m _ ↦ ?_)
    rcases m with _ | m
    · refine (continuousOn_const (c := χ₁)).congr fun a ha ↦ ?_
      dsimp only [delayedStepTerm]
      rw [Nat.zero_add, Nat.cast_one, one_mul, ite_eq_right (not_lt.mpr ha)]
      simp [Nat.factorial_zero]
    · exact (continuous_delayedStepTerm_of_pos a₁ χ₁ (Nat.succ_pos m)).continuousOn
  have heq : Set.EqOn (delayedExpReproduction a₁ χ₁ χ₂) S (Set.Ico a₁ B) := fun a ha ↦
    delayedExpReproduction_eq_sum_delayedStepTerm ha₁ χ₁ χ₂ ha.2
  have hnhds : Set.Ico a₁ B ∈ 𝓝[Set.Ici a₁] a₀ :=
    mem_nhdsWithin.mpr ⟨Set.Iio B, isOpen_Iio, ha₀_lt, fun a ha ↦ ⟨ha.2, ha.1⟩⟩
  have hS_on : ContinuousOn (delayedExpReproduction a₁ χ₁ χ₂) (Set.Ico a₁ B) :=
    (hS_cont.mono Set.Ico_subset_Ici_self).congr heq
  exact (hS_on a₀ ⟨ha₀_ge, ha₀_lt⟩).mono_of_mem_nhdsWithin hnhds

/-- Local integrability of `delayedExpReproduction a₁ χ₁ χ₂` on $[0, T]$ ($a_1 > 0$). -/
theorem integrableOn_delayedExpReproduction_Icc {a₁ : ℝ} (ha₁ : 0 < a₁) (χ₁ χ₂ T : ℝ) :
    IntegrableOn (delayedExpReproduction a₁ χ₁ χ₂) (Set.Icc 0 T) := by
  let N : ℕ := ⌊max 0 T / a₁⌋₊ + 1
  have hTN : T < ((N + 1 : ℕ) : ℝ) * a₁ := by
    dsimp only [N]
    refine (le_max_right 0 T).trans_lt <| (div_lt_iff₀ ha₁).mp <|
      (Nat.lt_floor_add_one (max 0 T / a₁)).trans (by norm_cast; omega)
  have hstep_int : ∀ m : ℕ,
      IntegrableOn (fun a ↦ Real.exp (-χ₂ * a) * delayedStepTerm a₁ χ₁ m a) (Set.Icc 0 T) := by
    rintro (_ | m)
    · have hexp_i : IntegrableOn (fun a : ℝ ↦ Real.exp (-χ₂ * a) * χ₁) (Set.Icc 0 T) :=
        (by fun_prop : Continuous _).integrableOn_Icc
      have heq : Set.EqOn (fun a ↦ Real.exp (-χ₂ * a) * delayedStepTerm a₁ χ₁ 0 a)
          ((Set.Ici a₁).indicator fun a ↦ Real.exp (-χ₂ * a) * χ₁) (Set.Icc 0 T) := fun a _ ↦ by
        dsimp only [delayedStepTerm]
        rw [Nat.zero_add, Nat.cast_one, one_mul]
        by_cases hlt : a < a₁
        · rw [ite_eq_left hlt, mul_zero, Set.indicator_of_notMem (not_le.mpr hlt)]
        · rw [ite_eq_right hlt, Set.indicator_of_mem (not_lt.mp hlt)]
          simp [Nat.factorial_zero]
      exact (hexp_i.indicator measurableSet_Ici).congr_fun heq.symm measurableSet_Icc
    · exact ((by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-χ₂ * a)).mul
        (continuous_delayedStepTerm_of_pos a₁ χ₁ (Nat.succ_pos m))).integrableOn_Icc
  refine IntegrableOn.congr_fun
    (integrable_finsetSum (Finset.range (N + 1)) fun m _ ↦ hstep_int m)
    (fun a ha ↦ ?_) measurableSet_Icc
  simp only [← Finset.mul_sum]
  exact (delayedExpReproduction_eq_sum_delayedStepTerm ha₁ χ₁ χ₂ (ha.2.trans_lt hTN)).symm

/-- For every $t_0 < t_1$, $I_0 \ne 0$, and $\chi_1, \chi_2 \in \mathbb{R}$,
`delayedExpReproduction (t₁ - t₀) χ₁ χ₂` solves `IsInverseReproductionSolution` on $[0, \infty)$
for `delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂`. -/
theorem isInverseReproductionSolution_delayedExpReproduction {t₀ t₁ I₀ : ℝ}
    (ht₀₁ : t₀ < t₁) (hI₀ : I₀ ≠ 0) (χ₁ χ₂ : ℝ) :
    IsInverseReproductionSolution t₀ I₀ (delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂)
      (delayedExpReproduction (t₁ - t₀) χ₁ χ₂) := by
  set a₁ := t₁ - t₀
  have ha₁ : 0 < a₁ := sub_pos.mpr ht₀₁
  rw [isInverseReproductionSolution_iff]
  intro a ha0
  by_cases ha : a < a₁
  · have hN0 : delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a + t₀) = 0 := by
      rw [delayedExpDecayFlow_apply, ite_eq_right (by linarith)]
    have hint0 : (∫ s in 0..a, delayedExpReproduction a₁ χ₁ χ₂ s *
        delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - s + t₀)) = 0 := by
      have hcongr : (∫ s in 0..a, delayedExpReproduction a₁ χ₁ χ₂ s *
          delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - s + t₀)) = ∫ _ in 0..a, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ha0] at hs
          rw [delayedExpDecayFlow_apply, ite_eq_right (by linarith [hs.1]), mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [delayedExpReproduction_of_lt ha, hN0, hint0]
    ring
  · have ha_ge : a₁ ≤ a := not_lt.mp ha
    have hNa : delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a + t₀) / I₀ =
        Real.exp (-χ₂ * a) * delayedStepTerm a₁ χ₁ 0 a := by
      rw [delayedExpDecayFlow_apply, ite_eq_left (by linarith), add_sub_cancel_right]
      dsimp only [delayedStepTerm]
      rw [Nat.zero_add, Nat.cast_one, one_mul, ite_eq_right ha]
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
      field_simp [hI₀]
    let N : ℕ := ⌊a / a₁⌋₊
    have ha_lt_N1 : a < ((N + 1 : ℕ) : ℝ) * a₁ :=
      (div_lt_iff₀ ha₁).mp (by push_cast; exact Nat.lt_floor_add_one (a / a₁))
    have htrunc : (1 / I₀) *
        (∫ σ in 0..a, delayedExpReproduction a₁ χ₁ χ₂ σ *
          delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - σ + t₀)) =
        Real.exp (-χ₂ * a) * χ₁ *
          ∫ σ in 0..(a - a₁), ∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ m σ := by
      have hsplit_ind :
          (∫ σ in 0..a, delayedExpReproduction a₁ χ₁ χ₂ σ *
              delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂ (a - σ + t₀)) =
            ∫ σ in 0..(a - a₁), delayedExpReproduction a₁ χ₁ χ₂ σ *
              (I₀ * χ₁ * Real.exp (-χ₂ * (a - σ))) := by
        rw [intervalIntegral.integral_of_le ha0,
          intervalIntegral.integral_of_le (sub_nonneg.mpr ha_ge),
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
        by_cases hσ0 : 0 < σ
        · by_cases hσ_le : σ ≤ a - a₁
          · rw [Set.indicator_of_mem (show σ ∈ Set.Ioc 0 a from ⟨hσ0, by linarith⟩),
              Set.indicator_of_mem (show σ ∈ Set.Ioc 0 (a - a₁) from ⟨hσ0, hσ_le⟩),
              delayedExpDecayFlow_apply, ite_eq_left (by linarith),
              show a - σ + t₀ - t₀ = a - σ by ring]
          · rw [Set.indicator_of_notMem (fun h : σ ∈ Set.Ioc 0 (a - a₁) ↦ hσ_le h.2)]
            by_cases hσa : σ ≤ a
            · rw [Set.indicator_of_mem (show σ ∈ Set.Ioc 0 a from ⟨hσ0, hσa⟩),
                delayedExpDecayFlow_apply, ite_eq_right (by linarith), mul_zero]
            · rw [Set.indicator_of_notMem (fun h : σ ∈ Set.Ioc 0 a ↦ hσa h.2)]
        · rw [Set.indicator_of_notMem (fun h : σ ∈ Set.Ioc 0 a ↦ hσ0 h.1),
            Set.indicator_of_notMem (fun h : σ ∈ Set.Ioc 0 (a - a₁) ↦ hσ0 h.1)]
      rw [hsplit_ind, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [Set.uIcc_of_le (sub_nonneg.mpr ha_ge)] at hσ
      have hσN : σ < (N : ℝ) * a₁ := by
        have hlt : a - a₁ < (N : ℝ) * a₁ := by push_cast at ha_lt_N1; linarith
        exact hσ.2.trans_lt hlt
      have hRσ : delayedExpReproduction a₁ χ₁ χ₂ σ =
          Real.exp (-χ₂ * σ) * ∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ m σ := by
        rcases N with _ | M
        · exfalso; rw [Nat.cast_zero, zero_mul] at hσN; linarith [hσ.1]
        · exact delayedExpReproduction_eq_sum_delayedStepTerm ha₁ χ₁ χ₂ hσN
      rw [hRσ]
      have hexp : Real.exp (-χ₂ * σ) * Real.exp (-χ₂ * (a - σ)) = Real.exp (-χ₂ * a) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 / I₀) * ((Real.exp (-χ₂ * σ) * ∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ m σ) *
              (I₀ * χ₁ * Real.exp (-χ₂ * (a - σ))))
          = ((1 / I₀) * I₀) * χ₁ * (Real.exp (-χ₂ * σ) * Real.exp (-χ₂ * (a - σ))) *
              ∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ m σ := by ring
        _ = Real.exp (-χ₂ * a) * χ₁ * ∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ m σ := by
            rw [one_div_mul_cancel hI₀, hexp]; ring
    have hstep_ivl : ∀ m : ℕ,
        IntervalIntegrable (delayedStepTerm a₁ χ₁ m) volume 0 (a - a₁) := by
      rintro (_ | m)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr ha_ge)]
        have hc : IntegrableOn (fun _ : ℝ ↦ χ₁) (Set.Ioc 0 (a - a₁)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have heq : Set.EqOn (delayedStepTerm a₁ χ₁ 0) ((Set.Ici a₁).indicator fun _ ↦ χ₁)
            (Set.Ioc 0 (a - a₁)) := fun σ _ ↦ by
          dsimp only [delayedStepTerm]
          rw [Nat.zero_add, Nat.cast_one, one_mul]
          by_cases hlt : σ < a₁
          · rw [ite_eq_left hlt, Set.indicator_of_notMem (not_le.mpr hlt)]
          · rw [ite_eq_right hlt, Set.indicator_of_mem (not_lt.mp hlt)]
            simp [Nat.factorial_zero]
        exact (hc.indicator measurableSet_Ici).congr_fun heq.symm measurableSet_Ioc
      · exact (continuous_delayedStepTerm_of_pos a₁ χ₁ (Nat.succ_pos m)).intervalIntegrable
          0 (a - a₁)
    rw [hNa, htrunc, intervalIntegral.integral_finsetSum fun m _ ↦ hstep_ivl m,
      mul_assoc (Real.exp (-χ₂ * a)), Finset.mul_sum]
    have hsum_step : (∑ m ∈ Finset.range N,
        χ₁ * ∫ σ in 0..(a - a₁), delayedStepTerm a₁ χ₁ m σ) =
        -∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ (m + 1) a := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ integral_delayedStepTerm_eq_neg_succ ha₁ χ₁ m ha_ge
    rw [hsum_step]
    have htel : Real.exp (-χ₂ * a) * delayedStepTerm a₁ χ₁ 0 a -
        Real.exp (-χ₂ * a) * (-∑ m ∈ Finset.range N, delayedStepTerm a₁ χ₁ (m + 1) a) =
        Real.exp (-χ₂ * a) * ∑ m ∈ Finset.range (N + 1), delayedStepTerm a₁ χ₁ m a := by
      rw [Finset.sum_range_succ']
      ring
    rw [htel]
    exact delayedExpReproduction_eq_sum_delayedStepTerm ha₁ χ₁ χ₂ ha_lt_N1

/-- Pointwise uniqueness of `delayedExpReproduction`: for any $t_0 < t_1$, $I_0 \ne 0$, and
$\chi_1, \chi_2 \in \mathbb{R}$, every function $R_0 \colon \mathbb{R} \to \mathbb{R}$ satisfying
`IsInverseReproductionSolution` for `delayedExpDecayFlow` equals
`delayedExpReproduction (t₁ - t₀) χ₁ χ₂` at every $a \ge 0$. -/
theorem eq_delayedExpReproduction_of_isInverseReproductionSolution {t₀ t₁ I₀ χ₁ χ₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (hI₀ : I₀ ≠ 0) {R₀ : ℝ → ℝ}
    (hsol : IsInverseReproductionSolution t₀ I₀ (delayedExpDecayFlow t₀ t₁ I₀ χ₁ χ₂) R₀) :
    ∀ a ≥ 0, R₀ a = delayedExpReproduction (t₁ - t₀) χ₁ χ₂ a := by
  set a₁ := t₁ - t₀
  have ha₁ : 0 < a₁ := sub_pos.mpr ht₀₁
  have hsol_true := isInverseReproductionSolution_delayedExpReproduction ht₀₁ hI₀ χ₁ χ₂
  have hstep : ∀ k : ℕ, ∀ a : ℝ, 0 ≤ a → a < ((k + 1 : ℕ) : ℝ) * a₁ →
      R₀ a = delayedExpReproduction a₁ χ₁ χ₂ a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha0 ha_lt
      rw [isInverseReproductionSolution_iff.mp hsol a ha0,
        isInverseReproductionSolution_iff.mp hsol_true a ha0]
      congr 2
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [Set.uIcc_of_le ha0] at hσ
      by_cases hflow : t₁ ≤ a - σ + t₀
      · rcases k with _ | m
        · exfalso; rw [Nat.zero_add, Nat.cast_one, one_mul] at ha_lt; linarith [hσ.1]
        · have hσ_lt : σ < ((m + 1 : ℕ) : ℝ) * a₁ := by
            push_cast at ha_lt ⊢; linarith
          rw [ih m (Nat.lt_succ_self m) σ hσ.1 hσ_lt]
      · rw [delayedExpDecayFlow_apply, ite_eq_right hflow, mul_zero, mul_zero]
  intro a ha0
  exact hstep ⌊a / a₁⌋₊ a ha0
    ((div_lt_iff₀ ha₁).mp (by push_cast; exact Nat.lt_floor_add_one (a / a₁)))

end Papers.arxiv_2205_15634
