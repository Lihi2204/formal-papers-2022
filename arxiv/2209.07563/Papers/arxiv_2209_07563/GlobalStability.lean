module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v2), https://arxiv.org/abs/2209.07563v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07563.EquilibriaLocalStability
public import Papers.arxiv_2209_07563.WellPosedness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2209_07563.VolterraAsymptotics

/-!
# Global Asymptotic Stability of the Boundary Equilibria

Global asymptotic stability of the disease-free equilibrium $E_0$, the strain-1 dominance
equilibrium $E_1$, and the strain-2 dominance equilibrium $E_2$ for Section 2 of Pell, Brozak,
Phan, Wu, and Kuang (`arXiv:2209.07563v2`) across all cross-immunity delays $\tau \ge 0$ and for
the zero-delay ODE on invariant orthant faces, proved under standard Lean axioms.

## Main declarations

* Theorem 5:
  `Papers.arxiv_2209_07563.tendsto_diseaseFreeEq_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.isGloballyAsymptoticallyStableIn_diseaseFreeEq`.
* Theorem 7:
  `Papers.arxiv_2209_07563.tendsto_strainOneEq_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.isGloballyAsymptoticallyStableIn_strainOneEq`.
* Theorem 10 and boundary dichotomy:
  `Papers.arxiv_2209_07563.tendsto_strainTwoEq_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.tendsto_diseaseFreeEq_of_strainTwo_zero`,
  `Papers.arxiv_2209_07563.isGloballyAsymptoticallyStableIn_strainTwoEq`,
  `Papers.arxiv_2209_07563.not_tendsto_strainTwoEq_when_strainTwo_zero_witness`.
* Intended-domain parameter witnesses:
  `Papers.arxiv_2209_07563.fullModel_regime_witnesses`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v2`), Section 2:
  - Theorem 5 (`\label{GAS E0}`, L406–440): global stability of $E_0$ for $\max(R_1, R_2) < 1$.
  - Theorem 7 (`\label{GS E1}`, L489–543): global stability of $E_1$ for $R_1 > 1$,
    $d \le \gamma_1 + d_1$, $R_2 < 1$, $R_2 < \frac{a \beta_1}{d(\gamma_1 R_1 + d_1)}$, and
    $\beta_2 (a / d + D) < \gamma_2 + d_2$.
  - Theorem 10 (`\label{thm: GS E2}`, L596–640): global stability of $E_2$ for $R_1 < 1 < R_2$
    and $I_2(0) > 0$, together with the invariant boundary $I_2(0) = 0$ converging to $E_0$.
  - Figure 4 (`Draft6.tex:706–710`): parameter regimes for $E_0$, $E_1$, and $E_2$.

## Formalization Notes

Theorem 10 (`Draft6.tex:596–598`) omits the strict initial condition $I_2(0) > 0$ (assuming only
$I_2(0) \ge 0$ in `Draft6.tex:285`). Because the hyperplane $\{I_2 = 0\}$ is invariant,
trajectories with $I_2(0) = 0$ and $R_1 < 1 < R_2$ converge to $E_0$ rather than $E_2$, as
demonstrated by `not_tendsto_strainTwoEq_when_strainTwo_zero_witness` and documented in
`README.md#formalization-notes`. In addition, the Figure 4(c) parameter values
`β₁ = β₂ = 0.003` yield $R_1 = 3/2 > 1$ and $R_2 = 12/7 > 1$, lying in the Proposition 8(1)
region ($R_1 / R_2 = 7/8 < 1$) rather than $R_1 < 1$, where global convergence to $E_2$ still
holds via $\beta_1 \le \beta_2$ and $\gamma_2 + d_2 < \gamma_1 + d_1$.
-/

public section

namespace Papers.arxiv_2209_07563

open Filter MeasureTheory Metric ODE Set Topology

/-! ### 1. Trajectory Calculus and Asymptotic Sub-Block Helpers -/

section Helpers

variable {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}

private lemma coord_continuousOn_Ici (hτ : 0 ≤ τ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (i : Fin 4) : ContinuousOn (fun t ↦ x t i) (Ici t₀) :=
  ((continuous_apply i).comp_continuousOn hx.continuousOn).mono
    (Ici_subset_Ici.mpr ((neg_nonpos.mpr hτ).trans ht₀))

private lemma coord_hasDerivAt
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 < t) (i : Fin 4) :
    HasDerivAt (fun u ↦ x u i)
      (competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ (x t) (x (t - τ)) i) t := by
  have hd :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt (x := x t)
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
    competitionRetardedField_apply, historySegment_apply, add_zero, ← sub_eq_add_neg] using
    hd.comp_hasDerivAt t (hx.hasDerivAt ht)

private lemma coord_nonneg (ha : 0 < a) (hγ₁ : 0 < γ₁) (hτ : 0 ≤ τ)
    (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) : 0 ≤ x t i :=
  mem_nonnegStateSet_iff.mp
    (mem_nonnegStateSet_of_isGlobalRetardedSol ha hγ₁ hτ hφ hx ((neg_nonpos.mpr hτ).trans ht)) i

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))

private lemma eventually_susceptible_lt_add (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₁ ≥ (0 : ℝ), ∀ t ≥ t₁, x t 0 < a / d + ε := by
  have hlim : Tendsto (fun t : ℝ ↦ a / d + (x 0 0 - a / d) * Real.exp (-d * t))
      atTop (𝓝 (a / d)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_exp_neg_mul_atTop hd).const_mul (x 0 0 - a / d))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_order.mp hlim).2 (a / d + ε) (by linarith)))
  exact ⟨max t₁ 0, le_max_right _ _, fun t ht ↦
    (susceptible_le_of_isGlobalRetardedSol ha hd hβ₁ hβ₂ hτ hφ hx
      ((le_max_right t₁ 0).trans ht)).trans_lt
      (ht₁ t ((le_max_left t₁ 0).trans ht)).2⟩

private lemma integrableOn_of_exp_decay {u : ℝ → ℝ} {T μ C : ℝ}
    (hT : 0 ≤ T) (hμ : 0 < μ) (hu_cont : ContinuousOn u (Ici 0))
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u t) (hu_le : ∀ t ≥ T, u t ≤ C * Real.exp (-μ * t)) :
    IntegrableOn u (Ici 0) volume := by
  have hint_left : IntegrableOn u (Icc 0 T) volume :=
    (hu_cont.mono (fun _ h ↦ h.1 : Icc 0 T ⊆ Ici 0)).integrableOn_Icc
  have hint_right : IntegrableOn u (Ici T) volume := by
    have hexp : IntegrableOn (fun t : ℝ ↦ |C| * Real.exp (-μ * t)) (Ici T) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) T).const_mul |C|
    refine hexp.mono' ((hu_cont.mono (Ici_subset_Ici.mpr hT)).aestronglyMeasurable
      measurableSet_Ici) ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg t (hT.trans ht))]
    exact (hu_le t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  exact Icc_union_Ici_eq_Ici hT ▸ hint_left.union hint_right

private lemma strainOne_tendsto_zero_and_exp_decay_of_reprod_lt_one
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hr₁ : basicReprodNum a d β₁ γ₁ d₁ < 1)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    Tendsto (fun t ↦ x t 1) atTop (𝓝 0) ∧
      IntegrableOn (fun t ↦ x t 1) (Ici 0) volume ∧
      ∃ μ > 0, ∃ C ≥ 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁, x t 1 ≤ C * Real.exp (-μ * t) := by
  have hden : 0 < d * (d₁ + γ₁) := mul_pos hd (add_pos hd₁ hγ₁)
  have hlt : β₁ * (a / d) < γ₁ + d₁ := by
    rw [basicReprodNum_apply, div_lt_one hden] at hr₁
    have heq : β₁ * (a / d) = a * β₁ / d := by ring
    rw [heq, div_lt_iff₀ hd]; linarith
  let μ₁ : ℝ := (γ₁ + d₁ - β₁ * (a / d)) / 2
  have hμ₁ : 0 < μ₁ := half_pos (sub_pos.mpr hlt)
  obtain ⟨t₁, ht₁, hS_lt⟩ :=
    eventually_susceptible_lt_add ha hd hβ₁ hβ₂ hτ hφ hx (div_pos hμ₁ hβ₁)
  have hderiv : ∀ t > t₁, HasDerivAt (fun u ↦ x u 1)
      (β₁ * x t 0 * x t 1 - γ₁ * x t 1 - d₁ * x t 1) t := fun t ht ↦ by
    simpa only [competitionStepField_one] using coord_hasDerivAt hx (ht₁.trans_lt ht) 1
  have hle : ∀ t > t₁, β₁ * x t 0 * x t 1 - γ₁ * x t 1 - d₁ * x t 1 ≤ -μ₁ * x t 1 :=
    fun t ht ↦ by
      have hS := hS_lt t ht.le
      have hI₁ : 0 ≤ x t 1 := coord_nonneg ha hγ₁ hτ hφ hx (ht₁.trans ht.le) 1
      have hrate : β₁ * x t 0 - (γ₁ + d₁) ≤ -μ₁ := by
        have hmul : β₁ * (a / d + μ₁ / β₁) = β₁ * (a / d) + μ₁ := by
          field_simp [hβ₁.ne']
        have h1 : β₁ * x t 0 < β₁ * (a / d) + μ₁ := by
          nlinarith [mul_lt_mul_of_pos_left hS hβ₁]
        dsimp [μ₁] at h1 ⊢; linarith
      nlinarith
  have hcont : ContinuousOn (fun t ↦ x t 1) (Ici 0) := coord_continuousOn_Ici hτ le_rfl hx 1
  have hres := tendsto_zero_and_integrableOn_of_hasDerivAt_le_neg_mul ht₁ hμ₁ hcont
    (fun t ht ↦ coord_nonneg ha hγ₁ hτ hφ hx (ht₁.trans ht) 1) hderiv hle
  have hdec := le_mul_exp_of_hasDerivAt_le_neg_mul
    (hcont.mono (Ici_subset_Ici.mpr ht₁)) hderiv hle
  refine ⟨hres.1, hres.2, μ₁, hμ₁, x t₁ 1 * Real.exp (μ₁ * t₁),
    mul_nonneg (coord_nonneg ha hγ₁ hτ hφ hx ht₁ 1) (Real.exp_pos _).le, t₁, ht₁, fun t ht ↦ ?_⟩
  refine (hdec t ht).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma recovered_tendsto_zero_of_strainOne_tendsto_zero
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hτ : 0 ≤ τ)
    (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (hI₁ : Tendsto (fun t ↦ x t 1) atTop (𝓝 0)) :
    Tendsto (fun t ↦ x t 3) atTop (𝓝 0) := by
  have hη : Tendsto (fun t ↦ γ₁ * x (t - τ) 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, ← sub_eq_add_neg, mul_zero] using
      (hI₁.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -τ)))).const_mul γ₁
  refine tendsto_zero_of_nonneg_of_hasDerivAt_le_perturbed_linear hd
    (coord_continuousOn_Ici hτ le_rfl hx 3)
    (fun t ht ↦ coord_nonneg ha hγ₁ hτ hφ hx ht 3)
    (fun t ht ↦ by
      simpa only [competitionStepField_three] using coord_hasDerivAt hx ht 3)
    (fun t ht ↦ by
      have hI₂ := coord_nonneg ha hγ₁ hτ hφ hx ht.le 2
      have hR := coord_nonneg ha hγ₁ hτ hφ hx ht.le 3
      linarith [mul_nonneg (mul_nonneg hβ₂.le hR) hI₂]) hη

private lemma susceptible_tendsto_div_of_strains_tendsto_zero
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (hI₁ : Tendsto (fun t ↦ x t 1) atTop (𝓝 0))
    (hI₂ : Tendsto (fun t ↦ x t 2) atTop (𝓝 0)) :
    Tendsto (fun t ↦ x t 0) atTop (𝓝 (a / d)) := by
  let M : ℝ := populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ
  have hM := (totalPopulation_and_coord_le_of_isGlobalRetardedSol
    ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ hx).2.1
  let η : ℝ → ℝ := fun t ↦ -(β₁ * x t 0 * x t 1 + β₂ * x t 0 * x t 2)
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hhi : Tendsto (fun t ↦ β₁ * M * x t 1 + β₂ * M * x t 2) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hI₁.const_mul (β₁ * M)).add (hI₂.const_mul (β₂ * M))
    have hneg_lim : Tendsto (fun t ↦ -η t) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hhi
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hS := coord_nonneg ha hγ₁ hτ hφ hx ht 0
        have hI1 := coord_nonneg ha hγ₁ hτ hφ hx ht 1
        have hI2 := coord_nonneg ha hγ₁ hτ hφ hx ht 2
        dsimp [η]
        linarith [mul_nonneg (mul_nonneg hβ₁.le hS) hI1,
          mul_nonneg (mul_nonneg hβ₂.le hS) hI2]
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hS := coord_nonneg ha hγ₁ hτ hφ hx ht 0
        have hI1 := coord_nonneg ha hγ₁ hτ hφ hx ht 1
        have hI2 := coord_nonneg ha hγ₁ hτ hφ hx ht 2
        have hSM := hM t (by linarith) 0
        dsimp [η, M] at hSM ⊢
        nlinarith [mul_nonneg hβ₁.le hI1, mul_nonneg hβ₂.le hI2]
    simpa only [neg_neg, neg_zero] using hneg_lim.neg
  have hlim := tendsto_div_of_hasDerivAt_perturbed_linear (u := fun t ↦ x t 0) (η := η) (t₀ := 0)
    (c := a) hd (coord_continuousOn_Ici hτ le_rfl hx 0)
    (fun t ht ↦ ((coord_hasDerivAt hx ht 0).congr_deriv (by
      simp only [competitionStepField_zero, η]; ring))) hη_lim
  simpa using hlim

private lemma tendsto_strainTwoEq_of_strainOne_exp_decay
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) (hφ₂ : 0 < φ 0 2)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (hI₁_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0))
    (hI₁_int : IntegrableOn (fun t ↦ x t 1) (Ici 0) volume)
    (hI₁_exp : ∃ μ > 0, ∃ C ≥ 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁, x t 1 ≤ C * Real.exp (-μ * t)) :
    Tendsto x atTop (𝓝 (strainTwoEq a d β₂ γ₂ d₂)) := by
  obtain ⟨μ, hμ, C, _, t₁, ht₁, hv_le⟩ := hI₁_exp
  obtain ⟨_, hRl_lim, hRl_int⟩ := exp_decay_and_integrableOn_of_delayed_forcing
    hd hμ ht₁ hτ hγ₁.le hv_le
    (coord_continuousOn_Ici hτ le_rfl hx 3)
    (fun t ht ↦ coord_nonneg ha hγ₁ hτ hφ hx ht 3)
    (fun t ht ↦ by
      simpa only [competitionStepField_three] using
        coord_hasDerivAt hx ((add_nonneg ht₁ hτ).trans_lt ht) 3)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (add_nonneg ht₁ hτ).trans ht.le
      linarith [mul_nonneg (mul_nonneg hβ₂.le (coord_nonneg ha hγ₁ hτ hφ hx ht0 3))
        (coord_nonneg ha hγ₁ hτ hφ hx ht0 2)])
  have hR_lt : (γ₂ + d₂) / β₂ < a / d := by
    rw [basicReprodNum_apply, one_lt_div (mul_pos hd (add_pos hd₂ hγ₂))] at hr₂
    rw [div_lt_div_iff₀ hβ₂ hd]; linarith
  let M : ℝ := populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ
  have hM := (totalPopulation_and_coord_le_of_isGlobalRetardedSol
    ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ hx).2.1
  have hx00 : 0 ≤ x 0 0 := coord_nonneg ha hγ₁ hτ hφ hx le_rfl 0
  have hx02 : 0 < x 0 2 := by rwa [hx.apply_zero hτ]
  have hplanar := tendsto_of_perturbed_limitingPlanar (a := a) (d := d) (β := β₂) (c := γ₂ + d₂)
    (t₀ := 1) (M := M) (s := fun t ↦ x t 0) (i := fun t ↦ x t 2)
    (p := fun t ↦ -(β₁ * x t 1)) (q := fun t ↦ β₂ * x t 3)
    ha hd hβ₂ (add_pos hγ₂ hd₂) hR_lt
    (coord_continuousOn_Ici hτ zero_le_one hx 0)
    (coord_continuousOn_Ici hτ zero_le_one hx 2)
    (fun t ht ↦ (susceptible_pos_of_isGlobalRetardedSol ha hτ hx).2.2 hx00 t
      (zero_lt_one.trans_le ht))
    (fun t ht ↦ (strainTwo_sign_of_isGlobalRetardedSol hτ hx (zero_le_one.trans ht)).2.1.mpr hx02)
    (fun t ht ↦ ⟨hM t (by linarith) 0, hM t (by linarith) 2⟩)
    (fun t ht ↦ (coord_hasDerivAt hx (zero_lt_one.trans ht) 0).congr_deriv (by
      simp only [competitionStepField_zero]; ring))
    (fun t ht ↦ (coord_hasDerivAt hx (zero_lt_one.trans ht) 2).congr_deriv (by
      simp only [competitionStepField_two]; ring))
    ((coord_continuousOn_Ici hτ zero_le_one hx 1).const_mul β₁).neg
    ((coord_continuousOn_Ici hτ zero_le_one hx 3).const_mul β₂)
    ((hI₁_int.mono_set (Ici_subset_Ici.mpr zero_le_one)).const_mul β₁).neg
    ((hRl_int.mono_set (Ici_subset_Ici.mpr zero_le_one)).const_mul β₂)
    (by simpa only [mul_zero, neg_zero] using (hI₁_lim.const_mul β₁).neg)
  have hI₂_eq : (a - d * ((γ₂ + d₂) / β₂)) / (γ₂ + d₂) =
      (d / β₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1) := by
    rw [basicReprodNum_apply]; field_simp [hd.ne', hβ₂.ne', (add_pos hd₂ hγ₂).ne']; ring
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simpa only [Fin.zero_eta, strainTwoEq_zero] using hplanar.1
  · simpa only [Fin.mk_one, strainTwoEq_one] using hI₁_lim
  · simpa only [Fin.reduceFinMk, strainTwoEq_two, hI₂_eq] using hplanar.2
  · simpa only [Fin.reduceFinMk, strainTwoEq_three] using hRl_lim

end Helpers

/-! ### 2. Global Asymptotic Stability of the Disease-Free Equilibrium $E_0$ (Theorem 5) -/

/-- For positive parameters, delay `0 ≤ τ`, nonnegative initial history `φ`, and
$\max(R_1, R_2) < 1$, every global retarded solution converges to $E_0 = (a / d, 0, 0, 0)$ as
`t → +∞`. -/
theorem tendsto_diseaseFreeEq_of_isGlobalRetardedSol
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hmax : max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    Tendsto x atTop (𝓝 (diseaseFreeEq a d)) := by
  obtain ⟨hr₁, hr₂⟩ := max_lt_iff.mp hmax
  obtain ⟨hI₁_lim, _, _⟩ :=
    strainOne_tendsto_zero_and_exp_decay_of_reprod_lt_one ha hd hβ₁ hβ₂ hγ₁ hd₁ hτ hφ hr₁ hx
  have hRl_lim : Tendsto (fun t ↦ x t 3) atTop (𝓝 0) :=
    recovered_tendsto_zero_of_strainOne_tendsto_zero ha hd hβ₂ hγ₁ hτ hφ hx hI₁_lim
  have hden₂ : 0 < d * (d₂ + γ₂) := mul_pos hd (add_pos hd₂ hγ₂)
  have hlt₂ : β₂ * (a / d) < γ₂ + d₂ := by
    rw [basicReprodNum_apply, div_lt_one hden₂] at hr₂
    have heq : β₂ * (a / d) = a * β₂ / d := by ring
    rw [heq, div_lt_iff₀ hd]; linarith
  let μ₂ : ℝ := (γ₂ + d₂ - β₂ * (a / d)) / 2
  have hμ₂ : 0 < μ₂ := half_pos (sub_pos.mpr hlt₂)
  let δ : ℝ := μ₂ / (2 * β₂)
  have hδ : 0 < δ := by positivity
  obtain ⟨tS, htS, hS_lt⟩ := eventually_susceptible_lt_add ha hd hβ₁ hβ₂ hτ hφ hx hδ
  obtain ⟨tR, htR⟩ := eventually_atTop.mp ((tendsto_order.mp hRl_lim).2 δ hδ)
  let t₂ : ℝ := max tS (max tR 0)
  have ht₂ : 0 ≤ t₂ := (le_max_right tR 0).trans (le_max_right _ _)
  have hI₂_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivAt_le_neg_mul hμ₂ (coord_continuousOn_Ici hτ ht₂ hx 2)
      (fun t ht ↦ coord_nonneg ha hγ₁ hτ hφ hx (ht₂.trans ht) 2)
      (fun t ht ↦ by
        simpa only [competitionStepField_two] using coord_hasDerivAt hx (ht₂.trans_lt ht) 2)
      (fun t ht ↦ by
        have hS := hS_lt t ((le_max_left tS _).trans ht.le)
        have hR := htR t ((le_max_left tR 0).trans ((le_max_right tS _).trans ht.le))
        have hI2 := coord_nonneg ha hγ₁ hτ hφ hx (ht₂.trans ht.le) 2
        have hmul : β₂ * (2 * δ) = μ₂ := by dsimp [δ]; field_simp [hβ₂.ne']
        have hrate : β₂ * (x t 0 + x t 3) - (γ₂ + d₂) ≤ -μ₂ := by
          have h1 : β₂ * (x t 0 + x t 3) < β₂ * (a / d) + μ₂ := by
            nlinarith [mul_lt_mul_of_pos_left (add_lt_add hS hR) hβ₂]
          dsimp [μ₂] at h1 ⊢; linarith
        nlinarith)
  have hS_lim := susceptible_tendsto_div_of_strains_tendsto_zero
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ hx hI₁_lim hI₂_lim
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simpa only [Fin.zero_eta, diseaseFreeEq_zero] using hS_lim
  · simpa only [Fin.mk_one, diseaseFreeEq_one] using hI₁_lim
  · simpa only [Fin.reduceFinMk, diseaseFreeEq_two] using hI₂_lim
  · simpa only [Fin.reduceFinMk, diseaseFreeEq_three] using hRl_lim

/-- When $\max(R_1, R_2) < 1$ and all parameters are positive, $E_0 = (a / d, 0, 0, 0)$ is
globally asymptotically stable in `nonnegStateSet` for `competitionODEField`. -/
theorem isGloballyAsymptoticallyStableIn_diseaseFreeEq
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hmax : max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1) :
    ODE.IsGloballyAsymptoticallyStableIn
      (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) nonnegStateSet (diseaseFreeEq a d) := by
  refine ⟨(diseaseFreeEq_mem_nonnegStateSet ha hd).1,
    (isLocallyAsymptoticallyStable_diseaseFreeEq hd hγ₁ hγ₂ hd₁ hd₂ hmax).isLyapunovStable,
    fun x hx hx0 ↦ ?_⟩
  have hφ : IsNonnegHistory 0 (fun _ ↦ x 0) :=
    isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ mem_nonnegStateSet_iff.mp hx0 i⟩
  have hx_ret := (isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ
    a d β₁ β₂ γ₁ γ₂ d₁ d₂ (fun _ ↦ x 0) x).mpr hx
  exact tendsto_diseaseFreeEq_of_isGlobalRetardedSol
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl hφ hmax hx_ret

/-! ### 3. Global Asymptotic Stability of the Strain-1 Equilibrium $E_1$ (Theorem 7) -/

/-- For positive parameters, delay `0 ≤ τ`, nonnegative initial history `φ` with $I_1(0) > 0$,
$d \le \gamma_1 + d_1$, $R_1 > 1$, $R_2 < 1$, and $\beta_2 (a / d + D) < \gamma_2 + d_2$, every
global retarded solution converges to $E_1$ as `t → +∞`. -/
theorem tendsto_strainOneEq_of_isGlobalRetardedSol
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) (hφ₁ : 0 < φ 0 1)
    (hd_le : d ≤ γ₁ + d₁)
    (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hr₂ : basicReprodNum a d β₂ γ₂ d₂ < 1)
    (hD : β₂ * (a / d + recoveredLimsupBoundD a d β₁ γ₁ d₁) < γ₂ + d₂)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    Tendsto x atTop (𝓝 (strainOneEq a d β₁ γ₁ d₁)) := by
  let D : ℝ := recoveredLimsupBoundD a d β₁ γ₁ d₁
  let C : ℝ := strainOneLimsupBoundC a d β₁ γ₁ d₁
  let Δ : ℝ := (γ₂ + d₂) - β₂ * (a / d + D)
  have hΔ : 0 < Δ := sub_pos.mpr hD
  let μ₂ : ℝ := Δ / 2
  have hμ₂ : 0 < μ₂ := half_pos hΔ
  have hR₂_gap : 0 < (γ₂ + d₂) - β₂ * (a / d) := by
    rw [basicReprodNum_apply, div_lt_one (mul_pos hd (add_pos hd₂ hγ₂))] at hr₂
    have heq : β₂ * (a / d) = a * β₂ / d := by ring
    rw [heq, sub_pos, div_lt_iff₀ hd]; linarith
  let ε₁ : ℝ := min (Δ / (4 * β₂)) (((γ₂ + d₂) - β₂ * (a / d)) / (2 * β₂))
  let ε₃ : ℝ := Δ / (4 * β₂)
  let ε₂ : ℝ := (d / γ₁) * (ε₃ / 2)
  let δ₁ : ℝ := min 1 ((ε₂ / 2) * (γ₁ + d₁) / (β₁ * (a / d + 1)))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₃ : 0 < ε₃ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₁_le_one : δ₁ ≤ 1 := min_le_left _ _
  have hsum_lim : Tendsto
      (fun t : ℝ ↦ a / d + (x 0 0 + x 0 1 - a / d) * Real.exp (-d * t)) atTop (𝓝 (a / d)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_exp_neg_mul_atTop hd).const_mul (x 0 0 + x 0 1 - a / d))
  obtain ⟨t₁₀, ht₁₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_order.mp hsum_lim).2 (a / d + δ₁) (by linarith)))
  let t₁ : ℝ := max t₁₀ 0
  have ht₁ : 0 ≤ t₁ := le_max_right _ _
  have hSI₁_lt : ∀ t ≥ t₁, x t 0 + x t 1 < a / d + δ₁ := fun t ht ↦ by
    have hbd := susceptible_add_strainOne_le_gamma_of_isGlobalRetardedSol
      ha hd hβ₂ hγ₁ hd₁ hτ hφ hx (ht₁.trans ht)
    rw [min_eq_left hd_le] at hbd
    exact hbd.trans_lt (ht₁₀ t ((le_max_left t₁₀ 0).trans ht)).2
  let K₁ : ℝ := β₁ * ((a / d + δ₁) / 2) ^ 2
  have hI₁_lt : ∀ᶠ t in atTop, x t 1 < C + ε₂ := by
    have hK₁_le : K₁ / (γ₁ + d₁) ≤ C + ε₂ / 2 := by
      have hid : ((a / d + δ₁) / 2) ^ 2 =
          amgmBoundB a d + δ₁ * (a / (2 * d) + δ₁ / 4) := by
        rw [amgmBoundB_apply]; ring
      have hquad : δ₁ * (a / (2 * d) + δ₁ / 4) ≤ δ₁ * (a / d + 1) := by
        have had : a / (2 * d) ≤ a / d :=
          div_le_div_of_nonneg_left ha.le hd (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : a / (2 * d) + δ₁ / 4 ≤ a / d + 1)
          hδ₁.le]
      have hlin : δ₁ * (a / d + 1) ≤ (ε₂ / 2) * (γ₁ + d₁) / β₁ := by
        have hmin : δ₁ ≤ (ε₂ / 2) * (γ₁ + d₁) / (β₁ * (a / d + 1)) := min_le_right _ _
        rw [le_div_iff₀ (mul_pos hβ₁ (by positivity))] at hmin
        rw [le_div_iff₀ hβ₁]; linarith
      have hK₁_eq : K₁ = β₁ * amgmBoundB a d + β₁ * (δ₁ * (a / (2 * d) + δ₁ / 4)) := by
        dsimp [K₁]; rw [hid]; ring
      have hmul_le : β₁ * (δ₁ * (a / (2 * d) + δ₁ / 4)) ≤ (ε₂ / 2) * (γ₁ + d₁) := by
        calc β₁ * (δ₁ * (a / (2 * d) + δ₁ / 4))
            ≤ β₁ * (δ₁ * (a / d + 1)) := mul_le_mul_of_nonneg_left hquad hβ₁.le
          _ ≤ β₁ * ((ε₂ / 2) * (γ₁ + d₁) / β₁) := mul_le_mul_of_nonneg_left hlin hβ₁.le
          _ = (ε₂ / 2) * (γ₁ + d₁) := mul_div_cancel₀ _ hβ₁.ne'
      have hdiv_le : β₁ * (δ₁ * (a / (2 * d) + δ₁ / 4)) / (γ₁ + d₁) ≤ ε₂ / 2 :=
        (div_le_iff₀ (add_pos hγ₁ hd₁)).mpr hmul_le
      dsimp [C]; rw [strainOneLimsupBoundC_apply, hK₁_eq, add_div]; linarith
    have hev := eventually_lt_of_hasDerivAt_le_linear (u := fun t ↦ x t 1)
      (u' := fun t ↦ β₁ * x t 0 * x t 1 - γ₁ * x t 1 - d₁ * x t 1) (t₀ := t₁) (c := K₁)
      (α := γ₁ + d₁) (ε := ε₂ / 2) (add_pos hγ₁ hd₁) (half_pos hε₂)
      (coord_continuousOn_Ici hτ ht₁ hx 1)
      (fun t ht ↦ by
        simpa only [competitionStepField_one] using coord_hasDerivAt hx (ht₁.trans_lt ht) 1)
      (fun t ht ↦ by
        have hsum_nonneg : 0 ≤ x t 0 + x t 1 := add_nonneg
          (coord_nonneg ha hγ₁ hτ hφ hx (ht₁.trans ht.le) 0)
          (coord_nonneg ha hγ₁ hτ hφ hx (ht₁.trans ht.le) 1)
        have hamgm : 4 * x t 0 * x t 1 ≤ (x t 0 + x t 1) ^ 2 := by
          nlinarith [sq_nonneg (x t 0 - x t 1)]
        have hsq : (x t 0 + x t 1) ^ 2 ≤ (a / d + δ₁) ^ 2 :=
          pow_le_pow_left₀ hsum_nonneg (hSI₁_lt t ht.le).le 2
        have hprod : x t 0 * x t 1 ≤ ((a / d + δ₁) / 2) ^ 2 := by linarith
        have hβprod := mul_le_mul_of_nonneg_left hprod hβ₁.le
        dsimp [K₁]; linarith)
    filter_upwards [hev] with t ht; linarith
  obtain ⟨t₂₀, ht₂₀⟩ := eventually_atTop.mp hI₁_lt
  let t₂ : ℝ := max t₂₀ 0
  have ht₂ : 0 ≤ t₂ := le_max_right _ _
  have hRl_lt : ∀ᶠ t in atTop, x t 3 < D + ε₃ := by
    have hev := eventually_lt_of_hasDerivAt_le_linear (u := fun t ↦ x t 3)
      (u' := fun t ↦ γ₁ * x (t - τ) 1 - β₂ * x t 3 * x t 2 - d * x t 3)
      (t₀ := t₂ + τ) (c := γ₁ * (C + ε₂)) (α := d) (ε := ε₃ / 2) hd (half_pos hε₃)
      (coord_continuousOn_Ici hτ (add_nonneg ht₂ hτ) hx 3)
      (fun t ht ↦ by
        simpa only [competitionStepField_three] using
          coord_hasDerivAt hx ((add_nonneg ht₂ hτ).trans_lt ht) 3)
      (fun t ht ↦ by
        have hI1_del : x (t - τ) 1 < C + ε₂ := ht₂₀ (t - τ) (by
          have : t₂ ≤ t - τ := by linarith
          exact (le_max_left t₂₀ 0).trans this)
        have hnn2 := coord_nonneg ha hγ₁ hτ hφ hx ((add_nonneg ht₂ hτ).trans ht.le) 2
        have hnn3 := coord_nonneg ha hγ₁ hτ hφ hx ((add_nonneg ht₂ hτ).trans ht.le) 3
        nlinarith [mul_nonneg (mul_nonneg hβ₂.le hnn3) hnn2, mul_lt_mul_of_pos_left hI1_del hγ₁])
    have heq_D : γ₁ * (C + ε₂) / d + ε₃ / 2 = D + ε₃ := by
      dsimp [D, ε₂]; rw [recoveredLimsupBoundD_apply]; field_simp [hd.ne', hγ₁.ne']; ring
    filter_upwards [hev] with t ht; linarith
  obtain ⟨t₃, ht₃⟩ := eventually_atTop.mp hRl_lt
  obtain ⟨t₄, ht₄, hS_lt⟩ := eventually_susceptible_lt_add ha hd hβ₁ hβ₂ hτ hφ hx hε₁
  let T₂ : ℝ := max t₃ t₄
  have hT₂ : 0 ≤ T₂ := ht₄.trans (le_max_right _ _)
  have hI₂_res := tendsto_zero_and_integrableOn_of_hasDerivAt_le_neg_mul hT₂ hμ₂
    (coord_continuousOn_Ici hτ le_rfl hx 2)
    (fun t ht ↦ coord_nonneg ha hγ₁ hτ hφ hx (hT₂.trans ht) 2)
    (fun t ht ↦ by
      simpa only [competitionStepField_two] using coord_hasDerivAt hx (hT₂.trans_lt ht) 2)
    (fun t ht ↦ by
      have hS := hS_lt t ((le_max_right t₃ t₄).trans ht.le)
      have hR := ht₃ t ((le_max_left t₃ t₄).trans ht.le)
      have hI2 := coord_nonneg ha hγ₁ hτ hφ hx (hT₂.trans ht.le) 2
      have hε_sum : β₂ * (ε₁ + ε₃) ≤ Δ / 2 := by
        have h1 : ε₁ ≤ Δ / (4 * β₂) := min_le_left _ _
        have hadd : Δ / (4 * β₂) + Δ / (4 * β₂) = Δ / (2 * β₂) := by ring
        dsimp [ε₃]
        have h2 : ε₁ + Δ / (4 * β₂) ≤ Δ / (2 * β₂) := by linarith
        calc β₂ * (ε₁ + Δ / (4 * β₂)) ≤ β₂ * (Δ / (2 * β₂)) := mul_le_mul_of_nonneg_left h2 hβ₂.le
          _ = Δ / 2 := by field_simp [hβ₂.ne']
      have hrate : β₂ * (x t 0 + x t 3) - (γ₂ + d₂) ≤ -μ₂ := by
        have h1 : β₂ * (x t 0 + x t 3) < β₂ * (a / d + D) + β₂ * (ε₁ + ε₃) := by
          nlinarith [mul_lt_mul_of_pos_left (add_lt_add hS hR) hβ₂]
        dsimp [μ₂, Δ] at hε_sum ⊢; linarith
      nlinarith)
  have hR_lt : (γ₁ + d₁) / β₁ < a / d := by
    rw [basicReprodNum_apply, one_lt_div (mul_pos hd (add_pos hd₁ hγ₁))] at hr₁
    rw [div_lt_div_iff₀ hβ₁ hd]; linarith
  let M : ℝ := populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ
  have hM := (totalPopulation_and_coord_le_of_isGlobalRetardedSol
    ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ hx).2.1
  have hx00 : 0 ≤ x 0 0 := coord_nonneg ha hγ₁ hτ hφ hx le_rfl 0
  have hx01 : 0 < x 0 1 := by rwa [hx.apply_zero hτ]
  have hplanar := tendsto_of_perturbed_limitingPlanar (a := a) (d := d) (β := β₁) (c := γ₁ + d₁)
    (t₀ := 1) (M := M) (s := fun t ↦ x t 0) (i := fun t ↦ x t 1)
    (p := fun t ↦ -(β₂ * x t 2)) (q := fun _ ↦ 0)
    ha hd hβ₁ (add_pos hγ₁ hd₁) hR_lt
    (coord_continuousOn_Ici hτ zero_le_one hx 0)
    (coord_continuousOn_Ici hτ zero_le_one hx 1)
    (fun t ht ↦ (susceptible_pos_of_isGlobalRetardedSol ha hτ hx).2.2 hx00 t
      (zero_lt_one.trans_le ht))
    (fun t ht ↦ (strainOne_sign_of_isGlobalRetardedSol hτ hx (zero_le_one.trans ht)).2.1.mpr hx01)
    (fun t ht ↦ ⟨hM t (by linarith) 0, hM t (by linarith) 1⟩)
    (fun t ht ↦ (coord_hasDerivAt hx (zero_lt_one.trans ht) 0).congr_deriv (by
      simp only [competitionStepField_zero]; ring))
    (fun t ht ↦ (coord_hasDerivAt hx (zero_lt_one.trans ht) 1).congr_deriv (by
      simp only [competitionStepField_one]; ring))
    ((coord_continuousOn_Ici hτ zero_le_one hx 2).const_mul β₂).neg continuousOn_const
    ((hI₂_res.2.mono_set (Ici_subset_Ici.mpr zero_le_one)).const_mul β₂).neg integrableOn_zero
    (by simpa only [mul_zero, neg_zero] using (hI₂_res.1.const_mul β₂).neg)
  let I₁Star : ℝ := (d / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1)
  have hI₁_eq : (a - d * ((γ₁ + d₁) / β₁)) / (γ₁ + d₁) = I₁Star := by
    dsimp [I₁Star]; rw [basicReprodNum_apply]
    field_simp [hd.ne', hβ₁.ne', (add_pos hd₁ hγ₁).ne']; ring
  have hI₁_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 I₁Star) := hI₁_eq ▸ hplanar.2
  have hRl_lim :
      Tendsto (fun t ↦ x t 3) atTop (𝓝 ((γ₁ / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1))) := by
    let η : ℝ → ℝ := fun t ↦ γ₁ * (x (t - τ) 1 - I₁Star) - β₂ * x t 3 * x t 2
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      have hdel : Tendsto (fun t ↦ γ₁ * (x (t - τ) 1 - I₁Star)) atTop (𝓝 0) := by
        have hshift := hI₁_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -τ)))
        simpa only [Function.comp_def, id_eq, ← sub_eq_add_neg, sub_self, mul_zero] using
          (hshift.sub_const I₁Star).const_mul γ₁
      have hprod : Tendsto (fun t ↦ β₂ * x t 3 * x t 2) atTop (𝓝 0) := by
        have hhi : Tendsto (fun t ↦ β₂ * M * x t 2) atTop (𝓝 0) := by
          simpa only [mul_zero] using hI₂_res.1.const_mul (β₂ * M)
        refine squeeze_zero' ?_ ?_ hhi
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (mul_nonneg hβ₂.le (coord_nonneg ha hγ₁ hτ hφ hx ht 3))
            (coord_nonneg ha hγ₁ hτ hφ hx ht 2)
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have h1 := mul_le_mul_of_nonneg_left (hM t (by linarith) 3) hβ₂.le
          exact mul_le_mul_of_nonneg_right h1 (coord_nonneg ha hγ₁ hτ hφ hx ht 2)
      simpa only [sub_zero] using hdel.sub hprod
    have hlim := tendsto_div_of_hasDerivAt_perturbed_linear (u := fun t ↦ x t 3) (η := η)
      (t₀ := 0) (c := γ₁ * I₁Star) hd (coord_continuousOn_Ici hτ le_rfl hx 3)
      (fun t ht ↦ (coord_hasDerivAt hx ht 3).congr_deriv (by
        simp only [competitionStepField_three, η]; ring)) hη_lim
    have heq3 : γ₁ * I₁Star / d = (γ₁ / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1) := by
      dsimp [I₁Star]; field_simp [hd.ne', hβ₁.ne']
    rw [heq3] at hlim; exact hlim
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simpa only [Fin.zero_eta, strainOneEq_zero] using hplanar.1
  · simpa only [Fin.mk_one, strainOneEq_one] using hI₁_lim
  · simpa only [Fin.reduceFinMk, strainOneEq_two] using hI₂_res.1
  · simpa only [Fin.reduceFinMk, strainOneEq_three] using hRl_lim

/-- For positive parameters with $d \le \gamma_1 + d_1$, $1 < R_1$, $R_2 < 1$,
$R_2 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, and $\beta_2 (a / d + D) < \gamma_2 + d_2$,
the equilibrium $E_1$ is globally asymptotically stable in
`{x ∈ nonnegStateSet | 0 < x 1}` for `competitionODEField`. -/
theorem isGloballyAsymptoticallyStableIn_strainOneEq
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd_le : d ≤ γ₁ + d₁)
    (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hr₂ : basicReprodNum a d β₂ γ₂ d₂ < 1)
    (hbound : basicReprodNum a d β₂ γ₂ d₂ < strainOneExclusionBound a d β₁ γ₁ d₁)
    (hD : β₂ * (a / d + recoveredLimsupBoundD a d β₁ γ₁ d₁) < γ₂ + d₂) :
    ODE.IsGloballyAsymptoticallyStableIn
      (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      {x ∈ nonnegStateSet | 0 < x 1} (strainOneEq a d β₁ γ₁ d₁) := by
  have hp := (strainOneEq_pos_iff hd hβ₁ hγ₁ hd₁).mpr hr₁
  have hmem : strainOneEq a d β₁ γ₁ d₁ ∈ {x ∈ nonnegStateSet | 0 < x 1} := by
    refine ⟨mem_nonnegStateSet_iff.mpr fun i ↦ ?_, hp.2.1⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hp.1.le
    · exact hp.2.1.le
    · exact hp.2.2.1.symm.le
    · exact hp.2.2.2.le
  refine ⟨hmem,
    (isLocallyAsymptoticallyStable_strainOneEq
      ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hr₁ hbound).isLyapunovStable,
    fun x hx hx0 ↦ ?_⟩
  have hφ : IsNonnegHistory 0 (fun _ ↦ x 0) :=
    isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ mem_nonnegStateSet_iff.mp hx0.1 i⟩
  have hx_ret := (isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ
    a d β₁ β₂ γ₁ γ₂ d₁ d₂ (fun _ ↦ x 0) x).mpr hx
  exact tendsto_strainOneEq_of_isGlobalRetardedSol ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂
    le_rfl hφ hx0.2 hd_le hr₁ hr₂ hD hx_ret

/-! ### 4. Global Asymptotic Stability of $E_2$ (Theorem 10) and Boundary Dichotomy -/

/-- For positive parameters, delay `0 ≤ τ`, nonnegative initial history `φ` with $I_2(0) > 0$,
$R_1 < 1$, and $1 < R_2$, every global retarded solution converges to
$E_2 = \left(\frac{\gamma_2 + d_2}{\beta_2}, 0, \frac{d}{\beta_2}(R_2 - 1), 0\right)$ as
`t → +∞`. -/
theorem tendsto_strainTwoEq_of_isGlobalRetardedSol
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) (hφ₂ : 0 < φ 0 2)
    (hr₁ : basicReprodNum a d β₁ γ₁ d₁ < 1)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    Tendsto x atTop (𝓝 (strainTwoEq a d β₂ γ₂ d₂)) := by
  obtain ⟨hI₁_lim, hI₁_int, hI₁_exp⟩ :=
    strainOne_tendsto_zero_and_exp_decay_of_reprod_lt_one ha hd hβ₁ hβ₂ hγ₁ hd₁ hτ hφ hr₁ hx
  exact tendsto_strainTwoEq_of_strainOne_exp_decay ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂
    hτ hφ hφ₂ hr₂ hx hI₁_lim hI₁_int hI₁_exp

/-- **Boundary dichotomy on $\{I_2 = 0\}$**: for positive parameters, delay `0 ≤ τ`, nonnegative
initial history `φ` with $I_2(0) = 0$, and $R_1 < 1$, strain 2 stays identically zero for all
`t ≥ 0` and the global retarded solution converges to $E_0 = (a / d, 0, 0, 0)$ regardless of
$R_2$. -/
theorem tendsto_diseaseFreeEq_of_strainTwo_zero
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) (hφ₂ : φ 0 2 = 0)
    (hr₁ : basicReprodNum a d β₁ γ₁ d₁ < 1)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    (∀ t ≥ 0, x t 2 = 0) ∧ Tendsto x atTop (𝓝 (diseaseFreeEq a d)) := by
  have hx02 : x 0 2 = 0 := by rwa [hx.apply_zero hτ]
  have hI₂_zero : ∀ t ≥ 0, x t 2 = 0 := fun t ht ↦
    (strainTwo_sign_of_isGlobalRetardedSol hτ hx ht).1.mpr hx02
  have hI₂_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                                  exact (hI₂_zero t ht).symm)
  obtain ⟨hI₁_lim, _, _⟩ :=
    strainOne_tendsto_zero_and_exp_decay_of_reprod_lt_one ha hd hβ₁ hβ₂ hγ₁ hd₁ hτ hφ hr₁ hx
  have hRl_lim := recovered_tendsto_zero_of_strainOne_tendsto_zero ha hd hβ₂ hγ₁ hτ hφ hx hI₁_lim
  have hS_lim := susceptible_tendsto_div_of_strains_tendsto_zero
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ hx hI₁_lim hI₂_lim
  refine ⟨hI₂_zero, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  fin_cases i
  · simpa only [Fin.zero_eta, diseaseFreeEq_zero] using hS_lim
  · simpa only [Fin.mk_one, diseaseFreeEq_one] using hI₁_lim
  · simpa only [Fin.reduceFinMk, diseaseFreeEq_two] using hI₂_lim
  · simpa only [Fin.reduceFinMk, diseaseFreeEq_three] using hRl_lim

/-- For positive parameters with $R_1 < 1$ and $1 < R_2$, the equilibrium $E_2$ is globally
asymptotically stable in $\{x \in \text{nonnegStateSet} : x_2 > 0\}$ for `competitionODEField`. -/
theorem isGloballyAsymptoticallyStableIn_strainTwoEq
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₁ : basicReprodNum a d β₁ γ₁ d₁ < 1)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂) :
    ODE.IsGloballyAsymptoticallyStableIn
      (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      {x ∈ nonnegStateSet | 0 < x 2} (strainTwoEq a d β₂ γ₂ d₂) := by
  have hp := (strainTwoEq_pos_iff hd hβ₂ hγ₂ hd₂).mpr hr₂
  have hmem : strainTwoEq a d β₂ γ₂ d₂ ∈ {x ∈ nonnegStateSet | 0 < x 2} := by
    refine ⟨mem_nonnegStateSet_iff.mpr fun i ↦ ?_, hp.2.2.1⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hp.1.le
    · exact hp.2.1.symm.le
    · exact hp.2.2.1.le
    · exact hp.2.2.2.symm.le
  have hratio : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ < 1 :=
    (div_lt_one (zero_lt_one.trans hr₂)).mpr (hr₁.trans hr₂)
  refine ⟨hmem,
    (isLocallyAsymptoticallyStable_strainTwoEq
      ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hr₂ hratio).isLyapunovStable,
    fun x hx hx0 ↦ ?_⟩
  have hφ : IsNonnegHistory 0 (fun _ ↦ x 0) :=
    isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ mem_nonnegStateSet_iff.mp hx0.1 i⟩
  have hx_ret := (isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ
    a d β₁ β₂ γ₁ γ₂ d₁ d₂ (fun _ ↦ x 0) x).mpr hx
  exact tendsto_strainTwoEq_of_isGlobalRetardedSol
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl hφ hx0.2 hr₁ hr₂ hx_ret

/-- Concrete boundary counterexample (`a = 10`, `d = 1/20`, `β₁ = 3/10000`, `β₂ = 3/1000`,
`γ₁ = 1/4`, `γ₂ = 1/5`, `d₁ = d₂ = 3/20`, satisfying $d \le d_1$, $d \le d_2$, and $R_1 < 1 < R_2$)
with constant nonnegative history `φ _ = ![199, 1, 0, 0]` (`S(0) > 0`, `I₁(0) > 0`, `I₂(0) = 0`,
`R_l(0) = 0`, `N(0) = a / d`): for every delay $\tau \ge 0$, the unique global retarded solution
converges to $E_0$ and does not converge to $E_2$. -/
theorem not_tendsto_strainTwoEq_when_strainTwo_zero_witness :
    let a : ℝ := 10
    let d : ℝ := 1 / 20
    let β₁ : ℝ := 3 / 10000
    let β₂ : ℝ := 3 / 1000
    let γ₁ : ℝ := 1 / 4
    let γ₂ : ℝ := 1 / 5
    let d₁ : ℝ := 3 / 20
    let d₂ : ℝ := 3 / 20
    let φ : ℝ → (Fin 4 → ℝ) := fun _ ↦ ![199, 1, 0, 0]
    d ≤ d₁ ∧ d ≤ d₂ ∧
      basicReprodNum a d β₁ γ₁ d₁ < 1 ∧ 1 < basicReprodNum a d β₂ γ₂ d₂ ∧
      0 < φ 0 0 ∧ 0 < φ 0 1 ∧ φ 0 2 = 0 ∧ φ 0 3 = 0 ∧ totalPopulation (φ 0) = a / d ∧
      ∀ τ : ℝ, 0 ≤ τ →
        IsNonnegHistory τ φ ∧
          ∃ x : ℝ → (Fin 4 → ℝ),
            IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x ∧
              (∀ y, IsGlobalRetardedSol τ
                (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ y →
                  EqOn y x (Ici (-τ))) ∧
              Tendsto x atTop (𝓝 (diseaseFreeEq a d)) ∧
              ¬ Tendsto x atTop (𝓝 (strainTwoEq a d β₂ γ₂ d₂)) := by
  dsimp only
  have hr₁ : basicReprodNum 10 (1 / 20) (3 / 10000) (1 / 4) (3 / 20) < 1 := by
    norm_num [basicReprodNum_apply]
  have hr₂ : 1 < basicReprodNum 10 (1 / 20) (3 / 1000) (1 / 5) (3 / 20) := by
    norm_num [basicReprodNum_apply]
  have htot : totalPopulation (![199, 1, 0, 0] : Fin 4 → ℝ) = 10 / (1 / 20) := by
    rw [totalPopulation_apply]; norm_num
  refine ⟨by norm_num, by norm_num, hr₁, hr₂, by norm_num, by norm_num, rfl, rfl, htot,
    fun τ hτ ↦ ?_⟩
  have hφ : IsNonnegHistory τ (fun _ ↦ (![199, 1, 0, 0] : Fin 4 → ℝ)) :=
    isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ by fin_cases i <;> norm_num⟩
  obtain ⟨x, hx, _, huniq⟩ := existsUnique_nonneg_isGlobalRetardedSol
    (a := 10) (d := 1 / 20) (β₁ := 3 / 10000) (β₂ := 3 / 1000) (γ₁ := 1 / 4) (γ₂ := 1 / 5)
    (d₁ := 3 / 20) (d₂ := 3 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ hφ
  have hx_E0 := (tendsto_diseaseFreeEq_of_strainTwo_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ hφ rfl hr₁ hx).2
  refine ⟨hφ, x, hx, huniq, hx_E0, fun hE2 ↦ ?_⟩
  have h2 := congrArg (fun v : Fin 4 → ℝ ↦ v 2) (tendsto_nhds_unique hx_E0 hE2)
  simp only [diseaseFreeEq_two, strainTwoEq_two, basicReprodNum_apply] at h2
  norm_num at h2

/-! ### 5. Intended-Domain Biological Regime Witnesses (`Draft6.tex:706–710`) -/

private lemma tendsto_strainTwoEq_of_le_of_removal_lt
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) (hφ₂ : 0 < φ 0 2)
    (hβ_le : β₁ ≤ β₂) (hrem_lt : γ₂ + d₂ < γ₁ + d₁)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    Tendsto x atTop (𝓝 (strainTwoEq a d β₂ γ₂ d₂)) := by
  let δ : ℝ := (γ₁ + d₁) - (γ₂ + d₂)
  have hδ : 0 < δ := sub_pos.mpr hrem_lt
  let M : ℝ := populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ
  have hM := (totalPopulation_and_coord_le_of_isGlobalRetardedSol
    ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ hx).2.1
  have hx02 : 0 < x 0 2 := by rwa [hx.apply_zero hτ]
  have hx01 : 0 ≤ x 0 1 := coord_nonneg ha hγ₁ hτ hφ hx le_rfl 1
  let C : ℝ := x 0 1 * M / x 0 2
  have hM_nn : 0 ≤ M := (coord_nonneg ha hγ₁ hτ hφ hx le_rfl 2).trans (hM 0 (by linarith) 2)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hx01 hM_nn) hx02.le
  have hdec : ∀ t ≥ 0, x t 1 ≤ C * Real.exp (-δ * t) := fun t ht ↦ by
    have h0 := (coord_continuousOn_Ici hτ le_rfl hx 0).mono (Icc_subset_Ici_self : Icc 0 t ⊆ _)
    have h3 := (coord_continuousOn_Ici hτ le_rfl hx 3).mono (Icc_subset_Ici_self : Icc 0 t ⊆ _)
    have hint : ∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁) ≤
        (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)) - δ * t := by
      have hsub : ∫ s in (0 : ℝ)..t, ((β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂) - δ) =
          (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)) - δ * t := by
        rw [intervalIntegral.integral_sub
          (((by fun_prop : ContinuousOn (fun s ↦ β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)
            (Icc 0 t)).mono (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable)
          intervalIntegrable_const]
        simp [sub_zero, smul_eq_mul, mul_comm]
      rw [← hsub]
      refine intervalIntegral.integral_mono_on ht
        (((by fun_prop : ContinuousOn (fun s ↦ β₁ * x s 0 - γ₁ - d₁)
          (Icc 0 t)).mono (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable)
        (((by fun_prop : ContinuousOn (fun s ↦ β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂ - δ)
          (Icc 0 t)).mono (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable) fun s hs ↦ ?_
      have hS := coord_nonneg ha hγ₁ hτ hφ hx hs.1 0
      have hR := coord_nonneg ha hγ₁ hτ hφ hx hs.1 3
      dsimp [δ]
      nlinarith [mul_le_mul_of_nonneg_right hβ_le hS, mul_nonneg hβ₂.le hR]
    have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁)) ≤
        Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)) *
          Real.exp (-δ * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h1 := strainOne_eq_mul_exp_of_isGlobalRetardedSol hτ hx ht
    have h2 := strainTwo_eq_mul_exp_of_isGlobalRetardedSol hτ hx ht
    have hI₂_le : x t 2 ≤ M := hM t (by linarith) 2
    have hmul : x t 1 * x 0 2 ≤ x 0 1 * x t 2 * Real.exp (-δ * t) := by
      rw [h1, h2]
      calc x 0 1 * Real.exp (∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁)) * x 0 2
          ≤ x 0 1 * (Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)) *
              Real.exp (-δ * t)) * x 0 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hx01) hx02.le
        _ = x 0 1 * (x 0 2 * Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂))) *
              Real.exp (-δ * t) := by ring
    have hdiv := (le_div_iff₀ hx02).mpr
      (hmul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI₂_le hx01)
        (Real.exp_pos _).le))
    refine hdiv.trans_eq ?_; dsimp [C]; ring
  have hI₁_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop hδ).const_mul C)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact coord_nonneg ha hγ₁ hτ hφ hx ht 1)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdec t ht)
  have hI₁_int := integrableOn_of_exp_decay le_rfl hδ
    (coord_continuousOn_Ici hτ le_rfl hx 1)
    (fun t ht ↦ coord_nonneg ha hγ₁ hτ hφ hx ht 1) hdec
  exact tendsto_strainTwoEq_of_strainOne_exp_decay ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂
    hτ hφ hφ₂ hr₂ hx hI₁_lim hI₁_int ⟨δ, hδ, C, hC, 0, le_rfl, hdec⟩

/-- Concrete biological parameter witnesses on `a = 10`, `d = 1/20`, `d₁ = d₂ = 3/20`, `γ₁ = 1/4`,
`γ₂ = 1/5` (satisfying `d ≤ d₁` and `d ≤ d₂`) with constant nonnegative initial history
`φ _ = ![198, 1, 1, 0]` (`S(0) > 0`, `I₁(0) > 0`, `I₂(0) > 0`, `N(0) = a / d`):
1. `β₁ = β₂ = 3/10000`: $\max(R_1, R_2) < 1$ with global convergence to $E_0$;
2. `β₁ = 25/10000`, `β₂ = 3/10000`: $1 < R_1$, $R_2 < 1$,
   $R_2 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, and $\beta_2 (a / d + D) < \gamma_2 + d_2$
   with global convergence to $E_1$;
3. `β₁ = 3/10000`, `β₂ = 3/1000`: $R_1 < 1 < R_2$ with global convergence to $E_2$;
4. `β₁ = β₂ = 3/1000`: $1 < R_1 = 3/2 < R_2 = 12/7$ ($R_1 / R_2 < 1$) with global convergence
   to $E_2$ across all $\tau \ge 0$ via $\beta_1 \le \beta_2$ and
   $\gamma_2 + d_2 < \gamma_1 + d_1$. -/
theorem fullModel_regime_witnesses :
    let a : ℝ := 10
    let d : ℝ := 1 / 20
    let γ₁ : ℝ := 1 / 4
    let γ₂ : ℝ := 1 / 5
    let d₁ : ℝ := 3 / 20
    let d₂ : ℝ := 3 / 20
    let φ : ℝ → (Fin 4 → ℝ) := fun _ ↦ ![198, 1, 1, 0]
    d ≤ d₁ ∧ d ≤ d₂ ∧
      0 < φ 0 0 ∧ 0 < φ 0 1 ∧ 0 < φ 0 2 ∧ 0 ≤ φ 0 3 ∧ totalPopulation (φ 0) = a / d ∧
      -- (1) Figure 4(a): E₀ regime
      (let β₁ : ℝ := 3 / 10000; let β₂ : ℝ := 3 / 10000
       max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1 ∧
         ODE.IsGloballyAsymptoticallyStableIn
           (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) nonnegStateSet (diseaseFreeEq a d) ∧
         ∀ τ ≥ 0, ∀ x, IsGlobalRetardedSol τ
           (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x →
             Tendsto x atTop (𝓝 (diseaseFreeEq a d))) ∧
      -- (2) Figure 4(b): E₁ regime (Theorem 7)
      (let β₁ : ℝ := 25 / 10000; let β₂ : ℝ := 3 / 10000
       1 < basicReprodNum a d β₁ γ₁ d₁ ∧
         basicReprodNum a d β₂ γ₂ d₂ < 1 ∧
         basicReprodNum a d β₂ γ₂ d₂ < strainOneExclusionBound a d β₁ γ₁ d₁ ∧
         β₂ * (a / d + recoveredLimsupBoundD a d β₁ γ₁ d₁) < γ₂ + d₂ ∧
         ODE.IsGloballyAsymptoticallyStableIn
           (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
           {x ∈ nonnegStateSet | 0 < x 1} (strainOneEq a d β₁ γ₁ d₁) ∧
         ∀ τ ≥ 0, ∀ x, IsGlobalRetardedSol τ
           (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x →
             Tendsto x atTop (𝓝 (strainOneEq a d β₁ γ₁ d₁))) ∧
      -- (3) Theorem 10 E₂ regime (R₁ < 1 < R₂)
      (let β₁ : ℝ := 3 / 10000; let β₂ : ℝ := 3 / 1000
       basicReprodNum a d β₁ γ₁ d₁ < 1 ∧ 1 < basicReprodNum a d β₂ γ₂ d₂ ∧
         ODE.IsGloballyAsymptoticallyStableIn
           (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
           {x ∈ nonnegStateSet | 0 < x 2} (strainTwoEq a d β₂ γ₂ d₂) ∧
         ∀ τ ≥ 0, ∀ x, IsGlobalRetardedSol τ
           (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x →
             Tendsto x atTop (𝓝 (strainTwoEq a d β₂ γ₂ d₂))) ∧
      -- (4) Figure 4(c): E₂ stability region (1 < R₁ < R₂, R₁/R₂ < 1)
      (let β₁ : ℝ := 3 / 1000; let β₂ : ℝ := 3 / 1000
       1 < basicReprodNum a d β₂ γ₂ d₂ ∧
         basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ < 1 ∧
         ODE.IsGloballyAsymptoticallyStableIn
           (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
           {x ∈ nonnegStateSet | 0 < x 2} (strainTwoEq a d β₂ γ₂ d₂) ∧
         ∀ τ ≥ 0, ∀ x, IsGlobalRetardedSol τ
           (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x →
             Tendsto x atTop (𝓝 (strainTwoEq a d β₂ γ₂ d₂))) := by
  dsimp only
  have hφ : ∀ τ : ℝ, IsNonnegHistory τ (fun _ ↦ (![198, 1, 1, 0] : Fin 4 → ℝ)) := fun τ ↦
    isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ by fin_cases i <;> norm_num⟩
  have htot : totalPopulation (![198, 1, 1, 0] : Fin 4 → ℝ) = 10 / (1 / 20) := by
    rw [totalPopulation_apply]; norm_num
  have h1a : max (basicReprodNum 10 (1 / 20) (3 / 10000) (1 / 4) (3 / 20))
      (basicReprodNum 10 (1 / 20) (3 / 10000) (1 / 5) (3 / 20)) < 1 := by
    simp only [basicReprodNum_apply]; norm_num
  have h2a : 1 < basicReprodNum 10 (1 / 20) (25 / 10000) (1 / 4) (3 / 20) := by
    norm_num [basicReprodNum_apply]
  have h2b : basicReprodNum 10 (1 / 20) (3 / 10000) (1 / 5) (3 / 20) < 1 := by
    norm_num [basicReprodNum_apply]
  have h2c : basicReprodNum 10 (1 / 20) (3 / 10000) (1 / 5) (3 / 20) <
      strainOneExclusionBound 10 (1 / 20) (25 / 10000) (1 / 4) (3 / 20) := by
    norm_num [strainOneExclusionBound_apply, basicReprodNum_apply]
  have h2d : (3 / 10000 : ℝ) * (10 / (1 / 20) +
      recoveredLimsupBoundD 10 (1 / 20) (25 / 10000) (1 / 4) (3 / 20)) < 1 / 5 + 3 / 20 := by
    norm_num [recoveredLimsupBoundD_apply, strainOneLimsupBoundC_apply, amgmBoundB_apply]
  have h3a : basicReprodNum 10 (1 / 20) (3 / 10000) (1 / 4) (3 / 20) < 1 := by
    norm_num [basicReprodNum_apply]
  have h3b : 1 < basicReprodNum 10 (1 / 20) (3 / 1000) (1 / 5) (3 / 20) := by
    norm_num [basicReprodNum_apply]
  have h4b : basicReprodNum 10 (1 / 20) (3 / 1000) (1 / 4) (3 / 20) /
      basicReprodNum 10 (1 / 20) (3 / 1000) (1 / 5) (3 / 20) < 1 := by
    norm_num [basicReprodNum_apply]
  have h4_gas : ODE.IsGloballyAsymptoticallyStableIn
      (competitionODEField 10 (1 / 20) (3 / 1000) (3 / 1000) (1 / 4) (1 / 5) (3 / 20) (3 / 20))
      {x ∈ nonnegStateSet | 0 < x 2}
      (strainTwoEq 10 (1 / 20) (3 / 1000) (1 / 5) (3 / 20)) := by
    have hp := (strainTwoEq_pos_iff (a := 10) (d := 1 / 20) (β₂ := 3 / 1000) (γ₂ := 1 / 5)
      (d₂ := 3 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr h3b
    refine ⟨⟨mem_nonnegStateSet_iff.mpr fun i ↦ ?_, hp.2.2.1⟩,
      (isLocallyAsymptoticallyStable_strainTwoEq (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3b h4b).isLyapunovStable,
      fun x hx hx0 ↦ ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hp.1.le
      · exact hp.2.1.symm.le
      · exact hp.2.2.1.le
      · exact hp.2.2.2.symm.le
    · have hφ0 : IsNonnegHistory 0 (fun _ ↦ x 0) :=
        isNonnegHistory_iff.mpr
          ⟨continuousOn_const, fun _ _ i ↦ mem_nonnegStateSet_iff.mp hx0.1 i⟩
      have hx_ret := (isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ
        10 (1 / 20) (3 / 1000) (3 / 1000) (1 / 4) (1 / 5) (3 / 20) (3 / 20)
        (fun _ ↦ x 0) x).mpr hx
      exact tendsto_strainTwoEq_of_le_of_removal_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hφ0 hx0.2 le_rfl (by norm_num) h3b hx_ret
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, htot,
    ⟨h1a, isGloballyAsymptoticallyStableIn_diseaseFreeEq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1a,
      fun τ hτ x hx ↦ tendsto_diseaseFreeEq_of_isGlobalRetardedSol (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hτ (hφ τ) h1a hx⟩,
    ⟨h2a, h2b, h2c, h2d, isGloballyAsymptoticallyStableIn_strainOneEq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h2a h2b h2c h2d,
      fun τ hτ x hx ↦ tendsto_strainOneEq_of_isGlobalRetardedSol (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hτ (hφ τ) (by norm_num) (by norm_num) h2a h2b h2d hx⟩,
    ⟨h3a, h3b, isGloballyAsymptoticallyStableIn_strainTwoEq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h3a h3b,
      fun τ hτ x hx ↦ tendsto_strainTwoEq_of_isGlobalRetardedSol (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hτ (hφ τ) (by norm_num) h3a h3b hx⟩,
    ⟨h3b, h4b, h4_gas,
      fun τ hτ x hx ↦ tendsto_strainTwoEq_of_le_of_removal_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hτ (hφ τ) (by norm_num) le_rfl (by norm_num) h3b hx⟩⟩

end Papers.arxiv_2209_07563
