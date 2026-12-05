module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hillel Sanhedrai, Shlomo Havlin, "External
   field and critical exponents in controlling dynamics on complex networks", arXiv:2208.03187
   (v1), https://arxiv.org/abs/2208.03187, DOI: https://doi.org/10.1088/1367-2630/acb45a.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03187.HahnFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transient Critical Exponents and Relaxation Dynamics

This module formalizes the transient critical exponents ($\varphi$, $\phi$, $\theta$), the
critical relaxation trichotomy ($m > 1$, $m = 1$, $0 < m < 1$), the linearized relaxation rate
and relaxation time $\tau(\mathcal{S}, \rho)$, the vertical ($\mathcal{S} \to \mathcal{S}_c^+$,
$\rho = 0$) and horizontal ($\mathcal{S} = \mathcal{S}_c$, $\rho \to 0^+$) divergence
asymptotics, and the scaling relations among the critical exponents.

## Main declarations

* `Papers.arxiv_2208_03187.varphiExp`, `phiExp`, `thetaExp`: transient critical exponents
  $\varphi = 1 / (m - 1)$, $\phi = (m - 1) / (m - \Gamma_0)$, and
  $\theta = (m - 1) / (m - \Lambda_0)$.
* `Papers.arxiv_2208_03187.critical_rhs_asymptotic`, `critical_ode_powerLaw_asymptotic`,
  `critical_ode_exponential_rate`, `critical_ode_finiteTime_extinction`: critical mean-field ODE
  asymptotic and relaxation trichotomy at $(\mathcal{S}_c, 0)$.
* `Papers.arxiv_2208_03187.powerLawCriticalSol`, `finiteTimeCriticalSol`: explicit exact
  solutions of the critical asymptotic equation $\dot{x} = -c x^m$.
* `Papers.arxiv_2208_03187.relaxationRate`, `relaxationTime`: linear relaxation rate and
  relaxation time $\tau(\mathcal{S}, \rho) = 1 / (-f'(x_\infty))$.
* `Papers.arxiv_2208_03187.relaxationTime_vertical_asymptotic`,
  `relaxationTime_horizontal_asymptotic`: divergence laws $\tau \sim (\mathcal{S} -
  \mathcal{S}_c)^{-\phi}$ and $\tau \sim \rho^{-\theta}$.

## Source correspondence

* `ArticleExternal.tex` (`arXiv:2208.03187v1`), Section 1 and Section 5 ("Transient critical
  exponents"), Eqs. , , , ,
  , , .

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_03187

open Asymptotics Filter Topology

public section

section ExponentDefinitions

/-- Critical temporal relaxation exponent $\varphi = \frac{1}{m - 1}$ (`ArticleExternal.tex` §5,
Eq. ), where $m = \min\{\Gamma_1, \Pi_1\}$. -/
noncomputable def varphiExp (Γ₁ pi₁ : ℝ) : ℝ :=
  1 / (secondOrderExponent Γ₁ pi₁ - 1)

/-- Vertical relaxation-time divergence exponent $\phi = \frac{m - 1}{m - \Gamma_0}$
(`ArticleExternal.tex` §5, Eq. ). -/
noncomputable def phiExp (Γ₀ Γ₁ pi₁ : ℝ) : ℝ :=
  (secondOrderExponent Γ₁ pi₁ - 1) / (secondOrderExponent Γ₁ pi₁ - Γ₀)

/-- Horizontal relaxation-time divergence exponent $\theta = \frac{m - 1}{m - \Lambda_0}$
(`ArticleExternal.tex` §5, Eq. ). -/
noncomputable def thetaExp (Γ₁ pi₁ Λ₀ : ℝ) : ℝ :=
  (secondOrderExponent Γ₁ pi₁ - 1) / (secondOrderExponent Γ₁ pi₁ - Λ₀)

lemma varphiExp_def (Γ₁ pi₁ : ℝ) :
    varphiExp Γ₁ pi₁ = 1 / (secondOrderExponent Γ₁ pi₁ - 1) := by
  unfold varphiExp; rfl

lemma phiExp_def (Γ₀ Γ₁ pi₁ : ℝ) :
    phiExp Γ₀ Γ₁ pi₁ =
      (secondOrderExponent Γ₁ pi₁ - 1) / (secondOrderExponent Γ₁ pi₁ - Γ₀) := by
  unfold phiExp; rfl

lemma thetaExp_def (Γ₁ pi₁ Λ₀ : ℝ) :
    thetaExp Γ₁ pi₁ Λ₀ =
      (secondOrderExponent Γ₁ pi₁ - 1) / (secondOrderExponent Γ₁ pi₁ - Λ₀) := by
  unfold thetaExp; rfl

theorem varphiExp_pos {Γ₁ pi₁ : ℝ} (hm : 1 < secondOrderExponent Γ₁ pi₁) :
    0 < varphiExp Γ₁ pi₁ := by
  rw [varphiExp_def]
  exact div_pos one_pos (sub_pos.mpr hm)

theorem phiExp_pos {Γ₀ Γ₁ pi₁ : ℝ} (hΓ : Γ₀ < secondOrderExponent Γ₁ pi₁)
    (hm : 1 < secondOrderExponent Γ₁ pi₁) :
    0 < phiExp Γ₀ Γ₁ pi₁ := by
  rw [phiExp_def]
  exact div_pos (sub_pos.mpr hm) (sub_pos.mpr hΓ)

theorem thetaExp_pos {Γ₁ pi₁ Λ₀ : ℝ} (hΛ : Λ₀ < secondOrderExponent Γ₁ pi₁)
    (hm : 1 < secondOrderExponent Γ₁ pi₁) :
    0 < thetaExp Γ₁ pi₁ Λ₀ := by
  rw [thetaExp_def]
  exact div_pos (sub_pos.mpr hm) (sub_pos.mpr hΛ)

/-- Scaling identity $\phi (m - \Gamma_0) = m - 1 = 1 / \varphi$ relating the vertical transient
exponent $\phi$ to $\beta = 1 / (m - \Gamma_0)$ and $\varphi$. -/
theorem phiExp_mul_sub_eq {Γ₀ Γ₁ pi₁ : ℝ} (hΓ : secondOrderExponent Γ₁ pi₁ ≠ Γ₀) :
    phiExp Γ₀ Γ₁ pi₁ * (secondOrderExponent Γ₁ pi₁ - Γ₀) = secondOrderExponent Γ₁ pi₁ - 1 := by
  rw [phiExp_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hΓ)]

/-- Scaling identity $\phi (m - \Gamma_0) = 1 / \varphi$. -/
theorem phiExp_mul_sub_eq_inv_varphiExp {Γ₀ Γ₁ pi₁ : ℝ} (hΓ : secondOrderExponent Γ₁ pi₁ ≠ Γ₀) :
    phiExp Γ₀ Γ₁ pi₁ * (secondOrderExponent Γ₁ pi₁ - Γ₀) = 1 / varphiExp Γ₁ pi₁ := by
  rw [phiExp_mul_sub_eq hΓ, varphiExp_def, one_div_one_div]

/-- Scaling identity $\theta (m - \Lambda_0) = m - 1$ relating $\theta$, $\delta = m - \Lambda_0$,
and $\varphi$. -/
theorem thetaExp_mul_sub_eq {Γ₁ pi₁ Λ₀ : ℝ} (hΛ : secondOrderExponent Γ₁ pi₁ ≠ Λ₀) :
    thetaExp Γ₁ pi₁ Λ₀ * (secondOrderExponent Γ₁ pi₁ - Λ₀) = secondOrderExponent Γ₁ pi₁ - 1 := by
  rw [thetaExp_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hΛ)]

/-- Scaling identity $\theta (m - \Lambda_0) = 1 / \varphi$. -/
theorem thetaExp_mul_sub_eq_inv_varphiExp {Γ₁ pi₁ Λ₀ : ℝ} (hΛ : secondOrderExponent Γ₁ pi₁ ≠ Λ₀) :
    thetaExp Γ₁ pi₁ Λ₀ * (secondOrderExponent Γ₁ pi₁ - Λ₀) = 1 / varphiExp Γ₁ pi₁ := by
  rw [thetaExp_mul_sub_eq hΛ, varphiExp_def, one_div_one_div]

/-- Product identity $\phi \varphi = \frac{1}{m - \Gamma_0} = \beta$. -/
theorem phiExp_mul_varphiExp {Γ₀ Γ₁ pi₁ : ℝ} (hΓ : secondOrderExponent Γ₁ pi₁ ≠ Γ₀)
    (hm : secondOrderExponent Γ₁ pi₁ ≠ 1) :
    phiExp Γ₀ Γ₁ pi₁ * varphiExp Γ₁ pi₁ = 1 / (secondOrderExponent Γ₁ pi₁ - Γ₀) := by
  rw [phiExp_def, varphiExp_def]
  have hm1 : secondOrderExponent Γ₁ pi₁ - 1 ≠ 0 := sub_ne_zero.mpr hm
  have hmΓ : secondOrderExponent Γ₁ pi₁ - Γ₀ ≠ 0 := sub_ne_zero.mpr hΓ
  field_simp [hm1, hmΓ]

/-- Product identity $\theta (m - \Lambda_0) \varphi = 1$ (equivalently $\theta \delta \varphi =
1$). -/
theorem thetaExp_mul_sub_mul_varphiExp {Γ₁ pi₁ Λ₀ : ℝ} (hΛ : secondOrderExponent Γ₁ pi₁ ≠ Λ₀)
    (hm : secondOrderExponent Γ₁ pi₁ ≠ 1) :
    thetaExp Γ₁ pi₁ Λ₀ * (secondOrderExponent Γ₁ pi₁ - Λ₀) * varphiExp Γ₁ pi₁ = 1 := by
  rw [thetaExp_mul_sub_eq hΛ, varphiExp_def, mul_one_div_cancel (sub_ne_zero.mpr hm)]

/-- Recovering the three independent leading exponents $(m, \Gamma_0, \Lambda_0)$ from
$(\varphi, \phi, \theta)$ (`ArticleExternal.tex` §1, §5). -/
theorem transient_exponents_determine_params {Γ₀ Γ₁ pi₁ Λ₀ : ℝ}
    (hΓ : secondOrderExponent Γ₁ pi₁ ≠ Γ₀) (hΛ : secondOrderExponent Γ₁ pi₁ ≠ Λ₀)
    (hm : secondOrderExponent Γ₁ pi₁ ≠ 1) :
    secondOrderExponent Γ₁ pi₁ = 1 + 1 / varphiExp Γ₁ pi₁ ∧
      Γ₀ = 1 + 1 / varphiExp Γ₁ pi₁ - 1 / (phiExp Γ₀ Γ₁ pi₁ * varphiExp Γ₁ pi₁) ∧
      Λ₀ = 1 + 1 / varphiExp Γ₁ pi₁ - 1 / (thetaExp Γ₁ pi₁ Λ₀ * varphiExp Γ₁ pi₁) := by
  have hm1 : secondOrderExponent Γ₁ pi₁ - 1 ≠ 0 := sub_ne_zero.mpr hm
  have hmΓ : secondOrderExponent Γ₁ pi₁ - Γ₀ ≠ 0 := sub_ne_zero.mpr hΓ
  have hmΛ : secondOrderExponent Γ₁ pi₁ - Λ₀ ≠ 0 := sub_ne_zero.mpr hΛ
  rw [varphiExp_def, phiExp_def, thetaExp_def]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hm1, hmΓ, hmΛ] <;> ring

/-- Combined transient exponent positivity and scaling identities for any
`IsContinuousControlSystem` with $m > 1$. -/
theorem IsContinuousControlSystem.transient_scaling_relations {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hm : 1 < secondOrderExponent Γ₁ pi₁) :
    0 < varphiExp Γ₁ pi₁ ∧
      0 < phiExp Γ₀ Γ₁ pi₁ ∧
      0 < thetaExp Γ₁ pi₁ Λ₀ ∧
      phiExp Γ₀ Γ₁ pi₁ * (secondOrderExponent Γ₁ pi₁ - Γ₀) = 1 / varphiExp Γ₁ pi₁ ∧
      thetaExp Γ₁ pi₁ Λ₀ * (secondOrderExponent Γ₁ pi₁ - Λ₀) = 1 / varphiExp Γ₁ pi₁ ∧
      phiExp Γ₀ Γ₁ pi₁ * varphiExp Γ₁ pi₁ = 1 / (secondOrderExponent Γ₁ pi₁ - Γ₀) ∧
      thetaExp Γ₁ pi₁ Λ₀ * (secondOrderExponent Γ₁ pi₁ - Λ₀) * varphiExp Γ₁ pi₁ = 1 := by
  have hb := hsys.basic_bounds
  have hΓ : secondOrderExponent Γ₁ pi₁ ≠ Γ₀ := ne_of_gt hb.2.2.1
  have hΛ : secondOrderExponent Γ₁ pi₁ ≠ Λ₀ := ne_of_gt hb.2.2.2.1
  have hm1 : secondOrderExponent Γ₁ pi₁ ≠ 1 := ne_of_gt hm
  exact ⟨varphiExp_pos hm, phiExp_pos hb.2.2.1 hm, thetaExp_pos hb.2.2.2.1 hm,
    phiExp_mul_sub_eq_inv_varphiExp hΓ, thetaExp_mul_sub_eq_inv_varphiExp hΛ,
    phiExp_mul_varphiExp hΓ hm1, thetaExp_mul_sub_mul_varphiExp hΛ hm1⟩

end ExponentDefinitions

section CriticalRelaxation

private theorem isEquivalent_rpow_of_pos {α : Type*} {l : Filter α} {u v : α → ℝ} {p : ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ x in l, 0 < v x) :
    (fun x ↦ u x ^ p) ~[l] (fun x ↦ v x ^ p) := by
  rcases huv.exists_eq_mul with ⟨φ, hφ, hmul⟩
  have hφ_pos : ∀ᶠ x in l, 0 < φ x := hφ.eventually (Ioi_mem_nhds one_pos)
  have hc : ContinuousAt (fun y : ℝ ↦ y ^ p) 1 :=
    Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
  have hpow : Tendsto (fun x ↦ φ x ^ p) l (𝓝 1) := by
    have hcomp := hc.tendsto.comp hφ
    simpa [Function.comp_def] using hcomp
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun x ↦ φ x ^ p, hpow, ?_⟩
  filter_upwards [hmul, hφ_pos, hv] with x hx hφx hvx
  simp only [Pi.mul_apply] at hx ⊢
  rw [hx, Real.mul_rpow hφx.le hvx.le]

private theorem tendsto_div_atTop_of_hasDerivAt_tendsto {f f' : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun t ↦ f t / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  rcases eventually_atTop.mp hderiv with ⟨T₀, hT₀⟩
  rcases Metric.tendsto_atTop.mp hlim δ hδ with ⟨T₁, hT₁⟩
  set T : ℝ := max T₀ (max T₁ 1)
  have hT_T₀ : T₀ ≤ T := le_max_left _ _
  have hT_T₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_one : 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  set T₂ : ℝ := max (T + 1) (|f T - L * T| / δ + 1)
  refine ⟨T₂, fun t ht ↦ ?_⟩
  have ht_T : T < t := by linarith [le_max_left (T + 1) (|f T - L * T| / δ + 1)]
  have ht_pos : 0 < t := by linarith
  have hcont : ContinuousOn f (Set.Icc T t) := by
    intro s hs
    exact (hT₀ s (hT_T₀.trans hs.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Set.Ioo T t, HasDerivAt f (f' s) s :=
    fun s hs ↦ hT₀ s (hT_T₀.trans hs.1.le)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' ht_T hcont hdiff
  have hc_dist : dist (f' c) L < δ := hT₁ c (hT_T₁.trans hc_mem.1.le)
  rw [Real.dist_eq, hc_eq] at hc_dist
  have htT_pos : 0 < t - T := sub_pos.mpr ht_T
  have hnum_lt : |(f t - f T) - L * (t - T)| < δ * (t - T) := by
    have hmul : |((f t - f T) / (t - T) - L) * (t - T)| < δ * (t - T) := by
      rw [abs_mul, abs_of_pos htT_pos]
      exact mul_lt_mul_of_pos_right hc_dist htT_pos
    rwa [sub_mul, div_mul_cancel₀ _ htT_pos.ne'] at hmul
  have hpart1 : |((f t - f T) - L * (t - T)) / t| < δ := by
    rw [abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    have htT_le : δ * (t - T) ≤ δ * t := by nlinarith
    exact hnum_lt.trans_le htT_le
  have hpart2 : |(f T - L * T) / t| < δ := by
    have ht_tail : |f T - L * T| / δ < t := by
      linarith [le_max_right (T + 1) (|f T - L * T| / δ + 1)]
    rw [abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    exact (div_lt_iff₀' hδ).mp ht_tail
  have hsplit : f t / t - L = ((f t - f T) - L * (t - T)) / t + (f T - L * T) / t := by
    field_simp [ht_pos.ne']
    ring
  rw [Real.dist_eq, hsplit]
  have hsum : |((f t - f T) - L * (t - T)) / t + (f T - L * T) / t| < δ + δ :=
    (abs_add_le _ _).trans_lt (add_lt_add hpart1 hpart2)
  have hdd : δ + δ = ε := add_halves ε
  rwa [hdd] at hsum

private theorem normalized_secondOrder_isEquivalent {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ M₀ x / a₀ - (M₁ x * M₂ x) / b₀) ~[𝓝[>] 0]
      fun x ↦ combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ * x ^ secondOrderExponent Γ₁ pi₁ := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨hM₀, hQ, _, _, _, _, _, ha₀, hb₀, _, hcomb⟩
  rcases (hasHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hM₀ with ⟨_, _, _, hr₀⟩
  rcases (hasHahnLeadingTerms_def (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁).mp hQ with
    ⟨_, _, _, hr₁⟩
  have hcore :=
    isEquivalent_combined_rpow (hr₀.const_mul_left (1 / a₀)) (hr₁.const_mul_left (-1 / b₀))
      hcomb.ne'
  rw [secondOrderExponent_def]
  refine hcore.congr_left ?_
  filter_upwards with x
  field_simp [ha₀.ne, hb₀.ne']
  ring

/-- Leading-order asymptotic of the critical mean-field RHS
$M_0(x) + \mathcal{S}_c M_1(x) M_2(x)$ at $\mathcal{S} = \mathcal{S}_c$, $\rho = 0$ as
$x \to 0^+$. -/
theorem critical_rhs_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ x) ~[𝓝[>] 0]
      fun x ↦
        a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ * x ^ secondOrderExponent Γ₁ pi₁ := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, hb₀, _, _⟩
  have hscaled :=
    (IsEquivalent.refl (u := fun _ ↦ a₀)).mul (normalized_secondOrder_isEquivalent hsys)
  refine (hscaled.congr_left ?_).congr_right ?_
  · filter_upwards with x
    simp only [Pi.mul_apply]
    rw [meanFieldForcedRhs_def, criticalConnectivity_def]
    field_simp [ha₀.ne, hb₀.ne']
    ring
  · filter_upwards with x
    simp only [Pi.mul_apply]
    ring

/-- The leading coefficient of `critical_rhs_asymptotic` is strictly negative. -/
theorem critical_rhs_lead_neg {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ < 0 := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, _, _, hcomb⟩
  exact mul_neg_of_neg_of_pos ha₀ hcomb

private theorem rhs_div_rpow_tendsto {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    Tendsto
      (fun y ↦
        meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ y /
          y ^ secondOrderExponent Γ₁ pi₁)
      (𝓝[>] 0)
      (𝓝 (a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) := by
  set K : ℝ := a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  have hK_ne : K ≠ 0 := (critical_rhs_lead_neg hsys).ne
  have heq : (fun y ↦ meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ y) ~[𝓝[>] 0]
      (fun y ↦ K * y ^ m) := critical_rhs_asymptotic hsys
  have hdiv1 :
      Tendsto
        (fun y ↦ meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ y / (K * y ^ m))
        (𝓝[>] 0) (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp heq
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact mul_ne_zero hK_ne (Real.rpow_pos_of_pos hy m).ne'
  have hmul :
      Tendsto
        (fun y ↦
          K * (meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ y / (K * y ^ m)))
        (𝓝[>] 0) (𝓝 (K * 1)) :=
    tendsto_const_nhds.mul hdiv1
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y _
  field_simp [hK_ne]

/-- Power-law critical relaxation (`ArticleExternal.tex` §5, Eqs.  and
): when $m > 1$, any positive trajectory $x(t) \to 0^+$ of the critical
mean-field ODE $\dot{x} = M_0(x) + \mathcal{S}_c M_1(x) M_2(x)$ decays as
$x(t) \sim ((m - 1) c)^{-\varphi} t^{-\varphi}$ with $\varphi = 1 / (m - 1)$. -/
theorem critical_ode_powerLaw_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hm : 1 < secondOrderExponent Γ₁ pi₁) {x : ℝ → ℝ}
    (hx_tend : Tendsto x atTop (𝓝[>] 0))
    (hx_ode :
      ∀ᶠ t in atTop,
        HasDerivAt x (meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t)) t) :
    x ~[atTop] fun t ↦
      ((secondOrderExponent Γ₁ pi₁ - 1) *
        ((-a₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) ^ (-varphiExp Γ₁ pi₁) *
        t ^ (-varphiExp Γ₁ pi₁) := by
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  set C : ℝ := (-a₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  set L : ℝ := (m - 1) * C
  have hC_pos : 0 < C := by
    have hK := critical_rhs_lead_neg hsys
    linarith
  have hL_pos : 0 < L := mul_pos (sub_pos.mpr hm) hC_pos
  have hx_pos : ∀ᶠ t in atTop, 0 < x t := hx_tend.eventually self_mem_nhdsWithin
  set f : ℝ → ℝ := fun t ↦ x t ^ (1 - m)
  set f' : ℝ → ℝ :=
    fun t ↦
      (1 - m) * x t ^ (-m) *
        meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t)
  have hf_deriv : ∀ᶠ t in atTop, HasDerivAt f (f' t) t := by
    filter_upwards [hx_pos, hx_ode] with t hxt hxd
    have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 - m)) ((1 - m) * x t ^ ((1 - m) - 1)) (x t) :=
      Real.hasDerivAt_rpow_const (Or.inl hxt.ne')
    have hcomp := hrpow.comp t hxd
    have hexp : (1 - m) - 1 = -m := by ring
    rwa [hexp] at hcomp
  have hf'_lim : Tendsto f' atTop (𝓝 L) := by
    have hrhs_lim := (rhs_div_rpow_tendsto hsys).comp hx_tend
    have hlim' :
        Tendsto
          (fun t ↦
            (1 - m) *
              (meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t) /
                x t ^ m))
          atTop
          (𝓝 ((1 - m) * (a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁))) :=
      tendsto_const_nhds.mul hrhs_lim
    have hL_eq : (1 - m) * (a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) = L := by
      simp only [L, C]
      ring
    rw [hL_eq] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [hx_pos] with t hxt
    simp only [f']
    rw [Real.rpow_neg hxt.le]
    ring
  have hdiv_lim : Tendsto (fun t ↦ f t / t) atTop (𝓝 L) :=
    tendsto_div_atTop_of_hasDerivAt_tendsto hf_deriv hf'_lim
  have heq_div : (fun t ↦ f t / t) ~[atTop] (fun _ ↦ L) :=
    (isEquivalent_const_iff_tendsto hL_pos.ne').mpr hdiv_lim
  have heq_rpow :
      (fun t ↦ (f t / t) ^ (-varphiExp Γ₁ pi₁)) ~[atTop]
        (fun _ ↦ L ^ (-varphiExp Γ₁ pi₁)) :=
    isEquivalent_rpow_of_pos heq_div (Eventually.of_forall fun _ ↦ hL_pos)
  have heq_mul := heq_rpow.mul (IsEquivalent.refl (u := fun t ↦ t ^ (-varphiExp Γ₁ pi₁)))
  refine heq_mul.congr_left ?_
  filter_upwards [hx_pos, eventually_gt_atTop 0] with t hxt ht
  simp only [Pi.mul_apply, f]
  have hft_nonneg : 0 ≤ x t ^ (1 - m) := (Real.rpow_pos_of_pos hxt (1 - m)).le
  rw [Real.div_rpow hft_nonneg ht.le, ← Real.rpow_mul hxt.le]
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hexp : (1 - m) * (-varphiExp Γ₁ pi₁) = 1 := by
    rw [varphiExp_def]
    change (1 - m) * (-(1 / (m - 1))) = 1
    field_simp [hm1]
    ring
  rw [hexp, Real.rpow_one]
  have htpow : t ^ (-varphiExp Γ₁ pi₁) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  exact div_mul_cancel₀ _ htpow

/-- Exponential critical relaxation (`ArticleExternal.tex` §5): when $m = 1$, any positive
trajectory $x(t) \to 0^+$ of the critical mean-field ODE has exponential decay rate
$\frac{1}{t} \log x(t) \to a_0 C_{\mathrm{comb}} < 0$. -/
theorem critical_ode_exponential_rate {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hm : secondOrderExponent Γ₁ pi₁ = 1) {x : ℝ → ℝ}
    (hx_tend : Tendsto x atTop (𝓝[>] 0))
    (hx_ode :
      ∀ᶠ t in atTop,
        HasDerivAt x (meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t)) t) :
    Tendsto (fun t ↦ Real.log (x t) / t) atTop
      (𝓝 (a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) := by
  have hx_pos : ∀ᶠ t in atTop, 0 < x t := hx_tend.eventually self_mem_nhdsWithin
  set f : ℝ → ℝ := fun t ↦ Real.log (x t)
  set f' : ℝ → ℝ :=
    fun t ↦
      meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t) / x t
  have hf_deriv : ∀ᶠ t in atTop, HasDerivAt f (f' t) t := by
    filter_upwards [hx_pos, hx_ode] with t hxt hxd
    simpa [f, f', div_eq_mul_inv] using hxd.log hxt.ne'
  have hf'_lim :
      Tendsto f' atTop (𝓝 (a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) := by
    have hrhs := (rhs_div_rpow_tendsto hsys).comp hx_tend
    refine hrhs.congr' ?_
    filter_upwards [hx_pos] with t hxt
    simp only [f', Function.comp_apply, hm, Real.rpow_one]
  exact tendsto_div_atTop_of_hasDerivAt_tendsto hf_deriv hf'_lim

/-- Finite-time extinction (`ArticleExternal.tex` §5): when $m < 1$, no solution of the critical
mean-field ODE can approach $0^+$ asymptotically over all $t \to +\infty$ while remaining positive.
-/
theorem critical_ode_finiteTime_extinction {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hm : secondOrderExponent Γ₁ pi₁ < 1) {x : ℝ → ℝ} :
    ¬ (Tendsto x atTop (𝓝[>] 0) ∧
        ∀ᶠ t in atTop,
          HasDerivAt x
            (meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t)) t) := by
  rintro ⟨hx_tend, hx_ode⟩
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  set K : ℝ := a₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  have hK_neg : K < 0 := critical_rhs_lead_neg hsys
  have hx_pos : ∀ᶠ t in atTop, 0 < x t := hx_tend.eventually self_mem_nhdsWithin
  set f : ℝ → ℝ := fun t ↦ x t ^ (1 - m)
  set f' : ℝ → ℝ :=
    fun t ↦
      (1 - m) * x t ^ (-m) *
        meanFieldForcedRhs M₀ M₁ M₂ (criticalConnectivity a₀ b₀) 0 Δ (x t)
  have hf_deriv : ∀ᶠ t in atTop, HasDerivAt f (f' t) t := by
    filter_upwards [hx_pos, hx_ode] with t hxt hxd
    have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 - m)) ((1 - m) * x t ^ ((1 - m) - 1)) (x t) :=
      Real.hasDerivAt_rpow_const (Or.inl hxt.ne')
    have hcomp := hrpow.comp t hxd
    have hexp : (1 - m) - 1 = -m := by ring
    rwa [hexp] at hcomp
  have hf'_lim : Tendsto f' atTop (𝓝 ((1 - m) * K)) := by
    have hlim' := (tendsto_const_nhds (x := 1 - m)).mul ((rhs_div_rpow_tendsto hsys).comp hx_tend)
    refine hlim'.congr' ?_
    filter_upwards [hx_pos] with t hxt
    simp only [f', Function.comp_apply]
    rw [Real.rpow_neg hxt.le]
    ring
  have hdiv_lim : Tendsto (fun t ↦ f t / t) atTop (𝓝 ((1 - m) * K)) :=
    tendsto_div_atTop_of_hasDerivAt_tendsto hf_deriv hf'_lim
  have hlim_neg : (1 - m) * K < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hm) hK_neg
  have hevent_neg : ∀ᶠ t in atTop, f t / t < 0 := hdiv_lim.eventually (Iio_mem_nhds hlim_neg)
  have hevent_pos : ∀ᶠ t in atTop, 0 < f t / t := by
    filter_upwards [hx_pos, eventually_gt_atTop 0] with t hxt ht
    exact div_pos (Real.rpow_pos_of_pos hxt (1 - m)) ht
  rcases (hevent_neg.and hevent_pos).exists with ⟨t, ht1, ht2⟩
  linarith

/-- Explicit exact solution for the critical power-law regime $\dot{x} = -c x^m$ ($m > 1$). -/
noncomputable def powerLawCriticalSol (c m x₀ t : ℝ) : ℝ :=
  (x₀ ^ (1 - m) + (m - 1) * c * t) ^ (-(1 / (m - 1)))

lemma powerLawCriticalSol_def (c m x₀ t : ℝ) :
    powerLawCriticalSol c m x₀ t = (x₀ ^ (1 - m) + (m - 1) * c * t) ^ (-(1 / (m - 1))) := by
  unfold powerLawCriticalSol; rfl

/-- Exact ODE, initial value, and asymptotic verification for `powerLawCriticalSol`. -/
theorem powerLawCriticalSol_spec {c m x₀ : ℝ} (hc : 0 < c) (hm : 1 < m) (hx₀ : 0 < x₀) :
    powerLawCriticalSol c m x₀ 0 = x₀ ∧
      (∀ t ≥ 0,
        HasDerivAt (powerLawCriticalSol c m x₀) (-c * powerLawCriticalSol c m x₀ t ^ m) t) ∧
      Tendsto (powerLawCriticalSol c m x₀) atTop (𝓝[>] 0) ∧
      powerLawCriticalSol c m x₀ ~[atTop]
        fun t ↦ ((m - 1) * c) ^ (-(1 / (m - 1))) * t ^ (-(1 / (m - 1))) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hA_pos : 0 < x₀ ^ (1 - m) := Real.rpow_pos_of_pos hx₀ (1 - m)
  have hbase_pos : ∀ t ≥ 0, 0 < x₀ ^ (1 - m) + (m - 1) * c * t := by
    intro t ht
    have hmul : 0 ≤ (m - 1) * c * t := mul_nonneg (mul_nonneg (sub_pos.mpr hm).le hc.le) ht
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [powerLawCriticalSol_def, mul_zero, add_zero, ← Real.rpow_mul hx₀.le]
    have hexp : (1 - m) * (-(1 / (m - 1))) = 1 := by field_simp [hm1]; ring
    rw [hexp, Real.rpow_one]
  · intro t ht
    have hid : HasDerivAt (fun s : ℝ ↦ (m - 1) * c * s) ((m - 1) * c) t := by
      simpa using (hasDerivAt_id t).const_mul ((m - 1) * c)
    have hinner : HasDerivAt (fun s : ℝ ↦ x₀ ^ (1 - m) + (m - 1) * c * s) ((m - 1) * c) t := by
      convert (hasDerivAt_const t (x₀ ^ (1 - m))).add hid using 1
      ring
    have houter :=
      (Real.hasDerivAt_rpow_const (p := -(1 / (m - 1))) (Or.inl (hbase_pos t ht).ne')).comp
        t hinner
    refine houter.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ powerLawCriticalSol_def c m x₀ s) |>.congr_deriv ?_
    rw [powerLawCriticalSol_def]
    have h1 : -(1 / (m - 1)) - 1 = -(1 / (m - 1)) * m := by field_simp [hm1]; ring
    have h2 : -(1 / (m - 1)) * ((m - 1) * c) = -c := by field_simp [hm1]
    rw [← Real.rpow_mul (hbase_pos t ht).le, h1, mul_assoc, mul_comm _ ((m - 1) * c),
      ← mul_assoc, h2]
  · have hlim0 : Tendsto (powerLawCriticalSol c m x₀) atTop (𝓝 0) := by
      have hinner : Tendsto (fun t : ℝ ↦ x₀ ^ (1 - m) + (m - 1) * c * t) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (mul_pos (sub_pos.mpr hm) hc))
      have hpow0 : Tendsto (fun y : ℝ ↦ y ^ (-(1 / (m - 1)))) atTop (𝓝 0) := by
        simpa using tendsto_rpow_neg_atTop (div_pos one_pos (sub_pos.mpr hm))
      exact (hpow0.comp hinner).congr fun t ↦ (powerLawCriticalSol_def c m x₀ t).symm
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hlim0, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [powerLawCriticalSol_def]
    exact Real.rpow_pos_of_pos (hbase_pos t ht) _
  · have hlin :
        (fun t : ℝ ↦ x₀ ^ (1 - m) + (m - 1) * c * t) ~[atTop] (fun t ↦ (m - 1) * c * t) := by
      have hconst : (fun _ : ℝ ↦ x₀ ^ (1 - m)) =o[atTop] (fun t ↦ (m - 1) * c * t) :=
        isLittleO_const_left.mpr <|
          Or.inr (tendsto_abs_atTop_atTop.comp
            (tendsto_id.const_mul_atTop (mul_pos (sub_pos.mpr hm) hc)))
      refine ((IsEquivalent.refl (u := fun t : ℝ ↦ (m - 1) * c * t)).add_isLittleO
        hconst).congr_left (Eventually.of_forall fun t ↦ ?_)
      simp only [Pi.add_apply]
      ring
    have hpow :=
      isEquivalent_rpow_of_pos (p := -(1 / (m - 1))) hlin <| by
        filter_upwards [eventually_gt_atTop 0] with t ht
        exact mul_pos (mul_pos (sub_pos.mpr hm) hc) ht
    refine (hpow.congr_left
      (Eventually.of_forall fun t ↦ powerLawCriticalSol_def c m x₀ t)).congr_right ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [Real.mul_rpow (mul_pos (sub_pos.mpr hm) hc).le ht.le]

/-- Explicit exact solution $x(t) = x_0 e^{-ct}$ for the marginal regime $m = 1$. -/
theorem exponentialCriticalSol_spec {c x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀) :
    (fun t ↦ x₀ * Real.exp (-c * t)) 0 = x₀ ∧
      (∀ t, HasDerivAt (fun s ↦ x₀ * Real.exp (-c * s)) (-c * (x₀ * Real.exp (-c * t))) t) ∧
      Tendsto (fun t ↦ x₀ * Real.exp (-c * t)) atTop (𝓝[>] 0) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    convert (hlin.exp).const_mul x₀ using 1
    ring
  · have hlim0 : Tendsto (fun t ↦ x₀ * Real.exp (-c * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
      simpa using tendsto_const_nhds.mul hexp
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hlim0, Eventually.of_forall fun t ↦ mul_pos hx₀ (Real.exp_pos _)⟩

/-- Finite extinction time $T = x_0^{1-m} / ((1 - m) c)$ for $\dot{x} = -c x^m$ with $m < 1$. -/
noncomputable def extinctionTime (c m x₀ : ℝ) : ℝ :=
  x₀ ^ (1 - m) / ((1 - m) * c)

/-- Explicit exact solution reaching $0$ at `extinctionTime c m x₀` for $m < 1$. -/
noncomputable def finiteTimeCriticalSol (c m x₀ t : ℝ) : ℝ :=
  (x₀ ^ (1 - m) - (1 - m) * c * t) ^ (1 / (1 - m))

lemma extinctionTime_def (c m x₀ : ℝ) :
    extinctionTime c m x₀ = x₀ ^ (1 - m) / ((1 - m) * c) := by
  unfold extinctionTime; rfl

lemma finiteTimeCriticalSol_def (c m x₀ t : ℝ) :
    finiteTimeCriticalSol c m x₀ t = (x₀ ^ (1 - m) - (1 - m) * c * t) ^ (1 / (1 - m)) := by
  unfold finiteTimeCriticalSol; rfl

/-- Exact ODE, initial value, and finite-time extinction verification for $m < 1$. -/
theorem finiteTimeCriticalSol_spec {c m x₀ : ℝ} (hc : 0 < c) (hm : m < 1) (hx₀ : 0 < x₀) :
    0 < extinctionTime c m x₀ ∧
      finiteTimeCriticalSol c m x₀ 0 = x₀ ∧
      finiteTimeCriticalSol c m x₀ (extinctionTime c m x₀) = 0 ∧
      ∀ t ∈ Set.Ico 0 (extinctionTime c m x₀),
        HasDerivAt (finiteTimeCriticalSol c m x₀) (-c * finiteTimeCriticalSol c m x₀ t ^ m) t := by
  have hm1 : 0 < 1 - m := sub_pos.mpr hm
  have hT_pos : 0 < extinctionTime c m x₀ := by
    rw [extinctionTime_def]
    exact div_pos (Real.rpow_pos_of_pos hx₀ _) (mul_pos hm1 hc)
  refine ⟨hT_pos, ?_, ?_, ?_⟩
  · rw [finiteTimeCriticalSol_def, mul_zero, sub_zero, ← Real.rpow_mul hx₀.le]
    have hexp : (1 - m) * (1 / (1 - m)) = 1 := mul_one_div_cancel hm1.ne'
    rw [hexp, Real.rpow_one]
  · rw [finiteTimeCriticalSol_def, extinctionTime_def]
    have hden : (1 - m) * c ≠ 0 := (mul_pos hm1 hc).ne'
    rw [mul_div_cancel₀ _ hden, sub_self, Real.zero_rpow (div_pos one_pos hm1).ne']
  · intro t ht
    have hbase_pos : 0 < x₀ ^ (1 - m) - (1 - m) * c * t := by
      have hlt : (1 - m) * c * t < (1 - m) * c * extinctionTime c m x₀ :=
        mul_lt_mul_of_pos_left ht.2 (mul_pos hm1 hc)
      rw [extinctionTime_def, mul_div_cancel₀ _ (mul_pos hm1 hc).ne'] at hlt
      exact sub_pos.mpr hlt
    have hid : HasDerivAt (fun s : ℝ ↦ (1 - m) * c * s) ((1 - m) * c) t := by
      simpa using (hasDerivAt_id t).const_mul ((1 - m) * c)
    have hinner :
        HasDerivAt (fun s : ℝ ↦ x₀ ^ (1 - m) - (1 - m) * c * s) (-((1 - m) * c)) t := by
      convert (hasDerivAt_const t (x₀ ^ (1 - m))).sub hid using 1
      ring
    have houter :=
      (Real.hasDerivAt_rpow_const (p := 1 / (1 - m)) (Or.inl hbase_pos.ne')).comp t hinner
    refine houter.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ finiteTimeCriticalSol_def c m x₀ s) |>.congr_deriv ?_
    rw [finiteTimeCriticalSol_def]
    have h1 : 1 / (1 - m) - 1 = 1 / (1 - m) * m := by field_simp [hm1.ne']; ring
    have h2 : 1 / (1 - m) * -((1 - m) * c) = -c := by field_simp [hm1.ne']
    rw [← Real.rpow_mul hbase_pos.le, h1, mul_assoc, mul_comm _ (-((1 - m) * c)),
      ← mul_assoc, h2]

end CriticalRelaxation

section RelaxationTimeAndLinearization

/-- Linear relaxation rate $1 / \tau(\mathcal{S}, \rho) = -\frac{d}{dx}\mathrm{rhs}(x)$
obtained by linearizing Eq.  around $x$. -/
noncomputable def relaxationRate (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ) : ℝ :=
  -(deriv M₀ x + S * ((1 - ρ) * deriv (fun y ↦ M₁ y * M₂ y) x + ρ * deriv M₁ x * M₂ Δ))

/-- Relaxation time $\tau(\mathcal{S}, \rho) = 1 / \mathrm{relaxationRate}$ near $x$. -/
noncomputable def relaxationTime (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ) : ℝ :=
  1 / relaxationRate M₀ M₁ M₂ S ρ Δ x

lemma relaxationRate_def (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ) :
    relaxationRate M₀ M₁ M₂ S ρ Δ x =
      -(deriv M₀ x + S * ((1 - ρ) * deriv (fun y ↦ M₁ y * M₂ y) x + ρ * deriv M₁ x * M₂ Δ)) := by
  unfold relaxationRate; rfl

lemma relaxationTime_def (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ) :
    relaxationTime M₀ M₁ M₂ S ρ Δ x = 1 / relaxationRate M₀ M₁ M₂ S ρ Δ x := by
  unfold relaxationTime; rfl

/-- Exact derivative of the mean-field ODE RHS `meanFieldForcedRhs` equals
`-relaxationRate`. -/
theorem meanFieldForcedRhs_hasDerivAt_eq_neg_relaxationRate {M₀ M₁ M₂ : ℝ → ℝ} {S ρ Δ x : ℝ}
    (hM₀ : DifferentiableAt ℝ M₀ x)
    (hQ : DifferentiableAt ℝ (fun y ↦ M₁ y * M₂ y) x)
    (hM₁ : DifferentiableAt ℝ M₁ x) :
    HasDerivAt (meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ) (-relaxationRate M₀ M₁ M₂ S ρ Δ x) x := by
  have hQ' : HasDerivAt (fun y ↦ (1 - ρ) * (M₁ y * M₂ y))
      ((1 - ρ) * deriv (fun y ↦ M₁ y * M₂ y) x) x :=
    hQ.hasDerivAt.const_mul (1 - ρ)
  have hM₁' : HasDerivAt (fun y ↦ ρ * M₂ Δ * M₁ y) (ρ * M₂ Δ * deriv M₁ x) x :=
    hM₁.hasDerivAt.const_mul (ρ * M₂ Δ)
  have hsum := hM₀.hasDerivAt.add ((hQ'.add hM₁').const_mul S)
  rw [relaxationRate_def, neg_neg]
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · simp only [Pi.add_apply]
    rw [meanFieldForcedRhs_def]
    ring
  · ring

/-- Any solution $\delta x(t)$ of the linearized ODE $\delta x'(t) = -\delta x(t) / \tau$ decays
exponentially as $\delta x(t) = \delta x(0) \exp(-t / \tau)$ (`ArticleExternal.tex` §5). -/
theorem linearized_relaxation_eq_exp {M₀ M₁ M₂ : ℝ → ℝ} {S ρ Δ xStar : ℝ} {δx : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt δx (-relaxationRate M₀ M₁ M₂ S ρ Δ xStar * δx t) t) (t : ℝ) :
    δx t = δx 0 * Real.exp (-t / relaxationTime M₀ M₁ M₂ S ρ Δ xStar) := by
  set r : ℝ := relaxationRate M₀ M₁ M₂ S ρ Δ xStar
  set g : ℝ → ℝ := fun s ↦ δx s * Real.exp (r * s)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun u ↦ Real.exp (r * u)) (r * Real.exp (r * s)) s := by
      have hid := (hasDerivAt_id s).const_mul r
      simpa [mul_comm] using hid.exp
    convert (hode s).mul hexp using 1
    ring
  have hg_mono : Monotone g :=
    monotone_of_hasDerivAt_nonneg hg_deriv (fun _ ↦ le_rfl)
  have hg_anti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg_deriv (fun _ ↦ le_rfl)
  have hg_const : g t = g 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (hg_anti ht) (hg_mono ht)
    · exact le_antisymm (hg_mono ht) (hg_anti ht)
  have hg0 : g 0 = δx 0 := by simp [g]
  rw [hg0] at hg_const
  have hmul : δx t = δx 0 * Real.exp (-(r * t)) := by
    have heq := congrArg (· * Real.exp (-(r * t))) hg_const
    dsimp only [g] at heq
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at heq
  rw [hmul, relaxationTime_def, one_div]
  congr 1
  rw [neg_div, div_inv_eq_mul, mul_comm]

/-- Logarithmic exponential-relaxation rate for solutions $x(t) \to x_*^+$ of the nonlinear
mean-field ODE near a steady state $x_*$. -/
theorem nonlinear_relaxation_log_rate {M₀ M₁ M₂ : ℝ → ℝ} {S ρ Δ xStar : ℝ} {x : ℝ → ℝ}
    (hfixed : meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ xStar = 0)
    (hM₀ : DifferentiableAt ℝ M₀ xStar)
    (hQ : DifferentiableAt ℝ (fun y ↦ M₁ y * M₂ y) xStar)
    (hM₁ : DifferentiableAt ℝ M₁ xStar)
    (hx_tend : Tendsto x atTop (𝓝[>] xStar))
    (hx_ode : ∀ᶠ t in atTop, HasDerivAt x (meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ (x t)) t) :
    Tendsto (fun t ↦ Real.log (x t - xStar) / t) atTop
      (𝓝 (-relaxationRate M₀ M₁ M₂ S ρ Δ xStar)) := by
  set r : ℝ := relaxationRate M₀ M₁ M₂ S ρ Δ xStar
  set rhs : ℝ → ℝ := meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ
  have hrhs_deriv : HasDerivAt rhs (-r) xStar :=
    meanFieldForcedRhs_hasDerivAt_eq_neg_relaxationRate hM₀ hQ hM₁
  have hslope : Tendsto (fun y ↦ (y - xStar)⁻¹ * (rhs y - rhs xStar)) (𝓝[≠] xStar) (𝓝 (-r)) :=
    hasDerivAt_iff_tendsto_slope.mp hrhs_deriv |>.congr fun y ↦ by
      simp only [slope_def_field, inv_mul_eq_div]
  have hslope_gt : Tendsto (fun y ↦ rhs y / (y - xStar)) (𝓝[>] xStar) (𝓝 (-r)) := by
    have hsub : 𝓝[>] xStar ≤ 𝓝[≠] xStar := nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy
    refine (hslope.mono_left hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    rw [hfixed, sub_zero, inv_mul_eq_div]
  have hx_gt : ∀ᶠ t in atTop, xStar < x t := hx_tend.eventually self_mem_nhdsWithin
  set f : ℝ → ℝ := fun t ↦ Real.log (x t - xStar)
  set f' : ℝ → ℝ := fun t ↦ rhs (x t) / (x t - xStar)
  have hf_deriv : ∀ᶠ t in atTop, HasDerivAt f (f' t) t := by
    filter_upwards [hx_gt, hx_ode] with t hxt hxd
    have hsub : HasDerivAt (fun s ↦ x s - xStar) (rhs (x t)) t := hxd.sub_const xStar
    simpa [f, f', div_eq_mul_inv] using hsub.log (sub_pos.mpr hxt).ne'
  exact tendsto_div_atTop_of_hasDerivAt_tendsto hf_deriv (hslope_gt.comp hx_tend)

end RelaxationTimeAndLinearization

section VerticalAndHorizontalDivergence

private theorem combinedLeadCoeff_mul_fn (κ₁ α₁ κ₂ α₂ : ℝ) (f : ℝ → ℝ) :
    combinedLeadCoeff (κ₁ * f α₁) α₁ (κ₂ * f α₂) α₂ =
      f (min α₁ α₂) * combinedLeadCoeff κ₁ α₁ κ₂ α₂ := by
  rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
  · rw [combinedLeadCoeff_of_lt hlt, combinedLeadCoeff_of_lt hlt, min_eq_left hlt.le, mul_comm]
  · rw [combinedLeadCoeff_of_eq rfl, combinedLeadCoeff_of_eq rfl, min_self]
    ring
  · rw [combinedLeadCoeff_of_gt hgt, combinedLeadCoeff_of_gt hgt, min_eq_right hgt.le, mul_comm]

private theorem isBigO_rpow_mul_nhdsGT_zero {f g : ℝ → ℝ} {α β γ : ℝ}
    (hf : f =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ α)) (hg : g =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ β))
    (hγ : γ < α + β) :
    (fun x ↦ f x * g x) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ γ) := by
  have hm := hf.mul hg
  have he : (fun x : ℝ ↦ x ^ α * x ^ β) =ᶠ[𝓝[>] 0] (fun x : ℝ ↦ x ^ (α + β)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [← Real.rpow_add hx]
  exact (hm.trans_eventuallyEq he).trans_isLittleO (isLittleO_rpow_nhdsGT_zero hγ)

private theorem isLittleO_rpow_mul_le_nhdsGT_zero {g : ℝ → ℝ} {α β γ : ℝ}
    (hg : g =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ α)) (hγ : γ ≤ α + β) :
    (fun x ↦ x ^ β * g x) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ γ) := by
  have h1 :=
    (isLittleO_mul_rpow_nhdsGT_zero hg (γ := β)).trans_isBigO (isBigO_rpow_nhdsGT_zero hγ)
  exact h1.congr_left fun x ↦ mul_comm _ _

private theorem freeConnectivityShift_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ freeSteadyStateConnectivity M₀ M₁ M₂ x - criticalConnectivity a₀ b₀) ~[𝓝[>] 0]
      fun x ↦
        (-a₀ / b₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
          x ^ (secondOrderExponent Γ₁ pi₁ - Γ₀) := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, hQ, _, _, _, _, _, ha₀, hb₀, _, _⟩
  have hnum := (IsEquivalent.refl (u := fun _ ↦ -a₀ * b₀)).mul
    (normalized_secondOrder_isEquivalent hsys)
  have hden : (fun x ↦ b₀ * (M₁ x * M₂ x)) ~[𝓝[>] 0] (fun x ↦ b₀ ^ 2 * x ^ Γ₀) := by
    refine ((IsEquivalent.refl (u := fun _ ↦ b₀)).mul hQ.isEquivalent_lead).congr_right ?_
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring
  have hdiv := hnum.div hden
  refine (hdiv.congr_left ?_).congr_right ?_
  · filter_upwards [hQ.isEquivalent_lead.eventually_pos (by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact mul_pos hb₀ (Real.rpow_pos_of_pos hx Γ₀))] with x hQx
    obtain ⟨hM₁x, hM₂x⟩ := mul_ne_zero_iff.mp hQx.ne'
    simp only [Pi.div_apply, Pi.mul_apply]
    rw [freeSteadyStateConnectivity_def, criticalConnectivity_def]
    field_simp [ha₀.ne, hb₀.ne', hM₁x, hM₂x]
    ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply, Pi.mul_apply]
    rw [Real.rpow_sub hx]
    field_simp [hb₀.ne']

/-- Asymptotic behavior of the free-branch relaxation rate $1 / \tau(\mathcal{S}_0(x), 0)$ as
$x \to 0^+$ (`ArticleExternal.tex` §5). -/
theorem relaxationRate_free_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ relaxationRate M₀ M₁ M₂ (freeSteadyStateConnectivity M₀ M₁ M₂ x) 0 Δ x) ~[𝓝[>] 0]
      fun x ↦
        (-a₀) * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
          x ^ (secondOrderExponent Γ₁ pi₁ - 1) := by
  have hb := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨hM₀, hQ, _, hdM₀, hdQ, _, _, ha₀, hb₀, _, hcomb⟩
  rcases (hasHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hM₀ with ⟨_, hΓ₁, _, hr₀⟩
  rcases (hasHahnLeadingTerms_def (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁).mp hQ with
    ⟨_, hpi₁, _, hr₁⟩
  rcases (hasDerivHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hdM₀ with ⟨_, hdr₀⟩
  rcases (hasDerivHahnLeadingTerms_def (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁).mp hdQ with
    ⟨_, hdr₁⟩
  set Q : ℝ → ℝ := fun x ↦ M₁ x * M₂ x
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  set C_comb : ℝ := combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  set κ₁ : ℝ := (a₁ / a₀) * (Γ₁ - Γ₀)
  set κ₂ : ℝ := (-b₁ / b₀) * (pi₁ - Γ₀)
  have hm_le1 : m ≤ Γ₁ := by
    rw [show m = min Γ₁ pi₁ from secondOrderExponent_def Γ₁ pi₁]
    exact min_le_left _ _
  have hm_le2 : m ≤ pi₁ := by
    rw [show m = min Γ₁ pi₁ from secondOrderExponent_def Γ₁ pi₁]
    exact min_le_right _ _
  have hmΓ_pos : 0 < m - Γ₀ := sub_pos.mpr hb.2.2.1
  have hlead_eq : combinedLeadCoeff κ₁ (Γ₀ + Γ₁ - 1) κ₂ (Γ₀ + pi₁ - 1) = (m - Γ₀) * C_comb := by
    have h1 : combinedLeadCoeff κ₁ (Γ₀ + Γ₁ - 1) κ₂ (Γ₀ + pi₁ - 1) =
        combinedLeadCoeff κ₁ Γ₁ κ₂ pi₁ := by
      rcases lt_trichotomy Γ₁ pi₁ with hlt | rfl | hgt
      · rw [combinedLeadCoeff_of_lt (by linarith), combinedLeadCoeff_of_lt hlt]
      · rw [combinedLeadCoeff_of_eq rfl, combinedLeadCoeff_of_eq rfl]
      · rw [combinedLeadCoeff_of_gt (by linarith), combinedLeadCoeff_of_gt hgt]
    rw [h1]
    simpa [m, C_comb, secondOrderExponent_def] using
      combinedLeadCoeff_mul_fn (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ (· - Γ₀)
  have hlead_pos : 0 < (m - Γ₀) * C_comb := mul_pos hmΓ_pos hcomb
  have hmin_eq : min (Γ₀ + Γ₁ - 1) (Γ₀ + pi₁ - 1) = Γ₀ + m - 1 := by
    simp only [m, secondOrderExponent_def]
    rcases le_total Γ₁ pi₁ with h | h <;> simp [h, add_sub_assoc]
  set u₀ : ℝ → ℝ := fun x ↦ M₀ x - a₀ * x ^ Γ₀
  set v₀ : ℝ → ℝ := fun x ↦ Q x - b₀ * x ^ Γ₀
  set du₀ : ℝ → ℝ := fun x ↦ deriv M₀ x - a₀ * Γ₀ * x ^ (Γ₀ - 1)
  set dv₀ : ℝ → ℝ := fun x ↦ deriv Q x - b₀ * Γ₀ * x ^ (Γ₀ - 1)
  have hu₀_bigO : u₀ =O[𝓝[>] 0] (fun x ↦ x ^ Γ₁) :=
    (hr₀.isBigO.add (isBigO_const_mul_self a₁ _ _)).congr_left fun x ↦ by simp only [u₀]; ring
  have hv₀_bigO : v₀ =O[𝓝[>] 0] (fun x ↦ x ^ pi₁) :=
    (hr₁.isBigO.add (isBigO_const_mul_self b₁ _ _)).congr_left fun x ↦ by simp only [v₀, Q]; ring
  have hdu₀_bigO : du₀ =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₁ - 1)) :=
    (hdr₀.isBigO.add (isBigO_const_mul_self (a₁ * Γ₁) _ _)).congr_left fun x ↦ by
      simp only [du₀]; ring
  have hdv₀_bigO : dv₀ =O[𝓝[>] 0] (fun x ↦ x ^ (pi₁ - 1)) :=
    (hdr₁.isBigO.add (isBigO_const_mul_self (b₁ * pi₁) _ _)).congr_left fun x ↦ by
      simp only [dv₀, Q]; ring
  have huv_o : (fun x ↦ u₀ x * dv₀ x - v₀ x * du₀ x) =o[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ + m - 1)) :=
    (isBigO_rpow_mul_nhdsGT_zero hu₀_bigO hdv₀_bigO (by linarith)).sub
      (isBigO_rpow_mul_nhdsGT_zero hv₀_bigO hdu₀_bigO (by linarith))
  have hrem_o :
      (fun x ↦
        (M₀ x * deriv Q x - Q x * deriv M₀ x) -
          ((-a₀ * b₀) * (m - Γ₀) * C_comb * x ^ (Γ₀ + m - 1))) =o[𝓝[>] 0]
        (fun x ↦ x ^ (Γ₀ + m - 1)) := by
    have hlin_comb :
        (fun x ↦
          κ₁ * x ^ (Γ₀ + Γ₁ - 1) + κ₂ * x ^ (Γ₀ + pi₁ - 1) -
            (m - Γ₀) * C_comb * x ^ (Γ₀ + m - 1)) =o[𝓝[>] 0]
          (fun x ↦ x ^ (Γ₀ + m - 1)) := by
      have hcomb_eq :=
        isEquivalent_combined_rpow (r₁ := fun _ ↦ 0) (r₂ := fun _ ↦ 0) (κ₁ := κ₁)
          (α₁ := Γ₀ + Γ₁ - 1) (κ₂ := κ₂) (α₂ := Γ₀ + pi₁ - 1)
          (isLittleO_zero _ _) (isLittleO_zero _ _) (by rw [hlead_eq]; exact hlead_pos.ne')
      rw [hlead_eq, hmin_eq] at hcomb_eq
      exact (hcomb_eq.isLittleO.trans_isBigO
        (isBigO_const_mul_self ((m - Γ₀) * C_comb) _ _)).congr_left fun x ↦ by
          simp only [Pi.sub_apply]; ring
    have hr1 :
        (fun x ↦
          (-1 / b₀) *
              (x ^ Γ₀ * (deriv Q x - (b₀ * Γ₀ * x ^ (Γ₀ - 1) + b₁ * pi₁ * x ^ (pi₁ - 1)))) -
            (Γ₀ / a₀) * (x ^ (Γ₀ - 1) * (M₀ x - (a₀ * x ^ Γ₀ + a₁ * x ^ Γ₁))) +
            (1 / a₀) *
              (x ^ Γ₀ * (deriv M₀ x - (a₀ * Γ₀ * x ^ (Γ₀ - 1) + a₁ * Γ₁ * x ^ (Γ₁ - 1)))) +
            (Γ₀ / b₀) * (x ^ (Γ₀ - 1) * (Q x - (b₀ * x ^ Γ₀ + b₁ * x ^ pi₁)))) =o[𝓝[>] 0]
          (fun x ↦ x ^ (Γ₀ + m - 1)) := by
      have ho1 :=
        (isLittleO_rpow_mul_le_nhdsGT_zero (β := Γ₀) (γ := Γ₀ + m - 1) hdr₁
          (by linarith)).const_mul_left (-1 / b₀)
      have ho2 :=
        (isLittleO_rpow_mul_le_nhdsGT_zero (β := Γ₀ - 1) (γ := Γ₀ + m - 1) hr₀
          (by linarith)).const_mul_left (Γ₀ / a₀)
      have ho3 :=
        (isLittleO_rpow_mul_le_nhdsGT_zero (β := Γ₀) (γ := Γ₀ + m - 1) hdr₀
          (by linarith)).const_mul_left (1 / a₀)
      have ho4 :=
        (isLittleO_rpow_mul_le_nhdsGT_zero (β := Γ₀ - 1) (γ := Γ₀ + m - 1) hr₁
          (by linarith)).const_mul_left (Γ₀ / b₀)
      exact ((ho1.sub ho2).add ho3).add ho4
    have hsum := ((hlin_comb.add hr1).const_mul_left (-a₀ * b₀)).add huv_o
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hp1 : x ^ Γ₀ * x ^ (Γ₁ - 1) = x ^ (Γ₀ + Γ₁ - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hp2 : x ^ Γ₀ * x ^ (pi₁ - 1) = x ^ (Γ₀ + pi₁ - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hp3 : x ^ (Γ₀ - 1) * x ^ Γ₁ = x ^ (Γ₀ + Γ₁ - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hp4 : x ^ (Γ₀ - 1) * x ^ pi₁ = x ^ (Γ₀ + pi₁ - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    simp only [u₀, v₀, du₀, dv₀, κ₁, κ₂]
    have hmul_sub :
        (M₀ x - a₀ * x ^ Γ₀) * (deriv Q x - b₀ * Γ₀ * x ^ (Γ₀ - 1)) -
          (Q x - b₀ * x ^ Γ₀) * (deriv M₀ x - a₀ * Γ₀ * x ^ (Γ₀ - 1)) =
        (M₀ x * deriv Q x - Q x * deriv M₀ x) -
          b₀ * Γ₀ * (x ^ (Γ₀ - 1) * M₀ x) + a₀ * Γ₀ * (x ^ (Γ₀ - 1) * Q x) -
          a₀ * (x ^ Γ₀ * deriv Q x) + b₀ * (x ^ Γ₀ * deriv M₀ x) := by ring
    have hlin_rw :
        ((a₁ / a₀) * (Γ₁ - Γ₀)) * x ^ (Γ₀ + Γ₁ - 1) +
          ((-b₁ / b₀) * (pi₁ - Γ₀)) * x ^ (Γ₀ + pi₁ - 1) =
        ((a₁ / a₀) * Γ₁) * (x ^ Γ₀ * x ^ (Γ₁ - 1)) -
          ((a₁ / a₀) * Γ₀) * (x ^ (Γ₀ - 1) * x ^ Γ₁) -
          ((b₁ / b₀) * pi₁) * (x ^ Γ₀ * x ^ (pi₁ - 1)) +
          ((b₁ / b₀) * Γ₀) * (x ^ (Γ₀ - 1) * x ^ pi₁) := by
      rw [hp1, hp2, hp3, hp4]; ring
    rw [hmul_sub, hlin_rw]
    field_simp [ha₀.ne, hb₀.ne']
    ring
  have hnum_equiv :
      (fun x ↦ M₀ x * deriv Q x - Q x * deriv M₀ x) ~[𝓝[>] 0]
        fun x ↦ (-a₀ * b₀) * (m - Γ₀) * C_comb * x ^ (Γ₀ + m - 1) := by
    have hne : (-a₀ * b₀) * (m - Γ₀) * C_comb ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₀.ne) hb₀.ne') hmΓ_pos.ne')
        hcomb.ne'
    have ho := hrem_o.const_mul_right hne
    refine IsLittleO.isEquivalent (ho.congr_left fun x ↦ ?_)
    simp only [Pi.sub_apply]
  have hdiv := hnum_equiv.div hQ.isEquivalent_lead
  refine (hdiv.congr_left ?_).congr_right ?_
  · filter_upwards [hQ.isEquivalent_lead.eventually_pos (by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact mul_pos hb₀ (Real.rpow_pos_of_pos hx Γ₀))] with x hQx
    simp only [Pi.div_apply]
    rw [relaxationRate_def, freeSteadyStateConnectivity_def]
    change _ = -(deriv M₀ x + (-M₀ x / Q x) * ((1 - 0) * deriv Q x + 0 * deriv M₁ x * M₂ Δ))
    field_simp [hQx.ne']
    ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply]
    have hpowΓ : x ^ Γ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Γ₀).ne'
    have hadd : x ^ (Γ₀ + m - 1) = x ^ Γ₀ * x ^ (m - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [hadd]
    field_simp [hb₀.ne', hpowΓ]

/-- Asymptotic behavior of the free-branch relaxation time $\tau(\mathcal{S}_0(x), 0)$ as
$x \to 0^+$. -/
theorem relaxationTime_free_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ relaxationTime M₀ M₁ M₂ (freeSteadyStateConnectivity M₀ M₁ M₂ x) 0 Δ x) ~[𝓝[>] 0]
      fun x ↦
        ((-a₀) * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)⁻¹ *
          x ^ (-(secondOrderExponent Γ₁ pi₁ - 1)) := by
  have hinv := (relaxationRate_free_asymptotic hsys).inv
  refine (hinv.congr_left ?_).congr_right ?_
  · filter_upwards with x
    simp only [Pi.inv_apply, relaxationTime_def, one_div]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.inv_apply, mul_inv, Real.rpow_neg hx.le]

/-- Vertical divergence law (`ArticleExternal.tex` §5, Eqs.  and ):
along any free steady-state branch $x(\mathcal{S}) \to 0^+$ as $\mathcal{S} \to \mathcal{S}_c^+$,
$\tau(\mathcal{S}, 0, x(\mathcal{S})) \sim C_\phi (\mathcal{S} - \mathcal{S}_c)^{-\phi}$
with $\phi = \frac{m - 1}{m - \Gamma_0}$. -/
theorem relaxationTime_vertical_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    {xOfS : ℝ → ℝ}
    (hxS : Tendsto xOfS (𝓝[>] (criticalConnectivity a₀ b₀)) (𝓝[>] 0))
    (hbranch :
      ∀ᶠ S in 𝓝[>] (criticalConnectivity a₀ b₀),
        freeSteadyStateConnectivity M₀ M₁ M₂ (xOfS S) = S) :
    (fun S ↦ relaxationTime M₀ M₁ M₂ S 0 Δ (xOfS S)) ~[𝓝[>] (criticalConnectivity a₀ b₀)]
      fun S ↦
        ((((-a₀ / b₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^ phiExp Γ₀ Γ₁ pi₁) /
          ((-a₀) * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
            combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) *
          (S - criticalConnectivity a₀ b₀) ^ (-phiExp Γ₀ Γ₁ pi₁) := by
  set Sc : ℝ := criticalConnectivity a₀ b₀
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  set C_comb : ℝ := combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  have hb := hsys.basic_bounds
  rcases (isContinuousControlSystem_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, hb₀, _, hcomb⟩
  set A : ℝ := (-a₀ / b₀) * C_comb
  have hA_pos : 0 < A := mul_pos (div_pos (neg_pos.mpr ha₀) hb₀) hcomb
  have hshift := (freeConnectivityShift_asymptotic hsys).comp_tendsto hxS
  have hS_equiv :
      (fun S ↦ S - Sc) ~[𝓝[>] Sc] (fun S ↦ A * xOfS S ^ (m - Γ₀)) := by
    refine hshift.congr_left ?_
    filter_upwards [hbranch] with S hS
    simp only [Function.comp_apply, hS]
    rfl
  have hx_pos : ∀ᶠ S in 𝓝[>] Sc, 0 < xOfS S := hxS.eventually self_mem_nhdsWithin
  have hS_rpow :=
    isEquivalent_rpow_of_pos (p := -phiExp Γ₀ Γ₁ pi₁) hS_equiv <| by
      filter_upwards [hx_pos] with S hSx
      exact mul_pos hA_pos (Real.rpow_pos_of_pos hSx (m - Γ₀))
  have hmΓ_ne : m - Γ₀ ≠ 0 := (sub_pos.mpr hb.2.2.1).ne'
  have hx_pow_equiv :
      (fun S ↦ xOfS S ^ (-(m - 1))) ~[𝓝[>] Sc]
        (fun S ↦ A ^ phiExp Γ₀ Γ₁ pi₁ * (S - Sc) ^ (-phiExp Γ₀ Γ₁ pi₁)) := by
    have hinv := hS_rpow.symm
    have hmul := (IsEquivalent.refl (u := fun _ ↦ A ^ phiExp Γ₀ Γ₁ pi₁)).mul hinv
    refine hmul.congr_left ?_
    filter_upwards [hx_pos] with S hSx
    simp only [Pi.mul_apply]
    rw [Real.mul_rpow hA_pos.le (Real.rpow_pos_of_pos hSx _).le, ← Real.rpow_mul hSx.le]
    have hexp : (m - Γ₀) * (-phiExp Γ₀ Γ₁ pi₁) = -(m - 1) := by
      rw [phiExp_def]
      change (m - Γ₀) * (-((m - 1) / (m - Γ₀))) = -(m - 1)
      field_simp [hmΓ_ne]
    rw [hexp, ← mul_assoc, ← Real.rpow_add hA_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hτ_x := (relaxationTime_free_asymptotic hsys).comp_tendsto hxS
  have hτ_S :
      (fun S ↦ relaxationTime M₀ M₁ M₂ S 0 Δ (xOfS S)) ~[𝓝[>] Sc]
        (fun S ↦ ((-a₀) * (m - Γ₀) * C_comb)⁻¹ * xOfS S ^ (-(m - 1))) := by
    refine hτ_x.congr_left ?_
    filter_upwards [hbranch] with S hS
    simp only [Function.comp_apply, hS]
  have hfinal :=
    hτ_S.trans ((IsEquivalent.refl (u := fun _ ↦ ((-a₀) * (m - Γ₀) * C_comb)⁻¹)).mul hx_pow_equiv)
  refine hfinal.congr_right ?_
  filter_upwards with S
  simp only [Pi.mul_apply]
  ring

private noncomputable def criticalFieldRatio (M₀ M₁ M₂ : ℝ → ℝ) (a₀ b₀ Δ x : ℝ) : ℝ :=
  ((b₀ / a₀) * M₀ x - M₁ x * M₂ x) / (M₁ x * M₂ Δ - M₁ x * M₂ x)

private theorem criticalFieldRatio_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ criticalFieldRatio M₀ M₁ M₂ a₀ b₀ Δ x) ~[𝓝[>] 0]
      fun x ↦
        (b₀ / (c₀ * M₂ Δ)) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
          x ^ (secondOrderExponent Γ₁ pi₁ - Λ₀) := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, hQ, hM₁, _, _, _, hΛΓ, ha₀, hb₀, hcM, _⟩
  have hnum := (IsEquivalent.refl (u := fun _ ↦ b₀)).mul (normalized_secondOrder_isEquivalent hsys)
  have hden :
      (fun x ↦ M₁ x * M₂ Δ - M₁ x * M₂ x) ~[𝓝[>] 0] (fun x ↦ c₀ * M₂ Δ * x ^ Λ₀) := by
    have hmain : (fun x ↦ M₁ x * M₂ Δ) ~[𝓝[>] 0] (fun x ↦ c₀ * M₂ Δ * x ^ Λ₀) := by
      refine (hM₁.isEquivalent_lead.mul (IsEquivalent.refl (u := fun _ ↦ M₂ Δ))).congr_right ?_
      filter_upwards with x
      simp only [Pi.mul_apply]
      ring
    have hsub : (fun x ↦ M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ c₀ * M₂ Δ * x ^ Λ₀) := by
      have ho : (fun x ↦ M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ x ^ Λ₀) :=
        hQ.isEquivalent_lead.trans_isLittleO ((isLittleO_rpow_nhdsGT_zero hΛΓ).const_mul_left b₀)
      exact ho.const_mul_right hcM.ne'
    exact hmain.sub_isLittleO hsub
  have hdiv := hnum.div hden
  refine (hdiv.congr_left ?_).congr_right ?_
  · filter_upwards with x
    simp only [Pi.div_apply, Pi.mul_apply, criticalFieldRatio]
    congr 1
    field_simp [ha₀.ne, hb₀.ne']
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply, Pi.mul_apply]
    rw [Real.rpow_sub hx]
    have hc_ne : c₀ * M₂ Δ ≠ 0 := hcM.ne'
    have hpowΛ : x ^ Λ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Λ₀).ne'
    field_simp [hc_ne, hpowΛ]

private theorem steadyStateConnectivity_eq_critical_solve {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    ∀ᶠ x in 𝓝[>] 0, ∀ ρ,
      steadyStateConnectivity M₀ M₁ M₂ ρ Δ x = criticalConnectivity a₀ b₀ →
      ρ = criticalFieldRatio M₀ M₁ M₂ a₀ b₀ Δ x := by
  have hb := hsys.basic_bounds
  have hSc_ne : criticalConnectivity a₀ b₀ ≠ 0 := hb.2.2.2.2.ne'
  rcases (isContinuousControlSystem_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsys with
    ⟨_, hQ, hM₁, _, _, _, hΛΓ, ha₀, hb₀, hcM, _⟩
  have hden_pos : ∀ᶠ x in 𝓝[>] 0, 0 < M₁ x * M₂ Δ - M₁ x * M₂ x := by
    have hmain : (fun x ↦ M₁ x * M₂ Δ) ~[𝓝[>] 0] (fun x ↦ c₀ * M₂ Δ * x ^ Λ₀) := by
      refine (hM₁.isEquivalent_lead.mul (IsEquivalent.refl (u := fun _ ↦ M₂ Δ))).congr_right ?_
      filter_upwards with x
      simp only [Pi.mul_apply]
      ring
    have hsub : (fun x ↦ M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ c₀ * M₂ Δ * x ^ Λ₀) := by
      have ho : (fun x ↦ M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ x ^ Λ₀) :=
        hQ.isEquivalent_lead.trans_isLittleO ((isLittleO_rpow_nhdsGT_zero hΛΓ).const_mul_left b₀)
      exact ho.const_mul_right hcM.ne'
    refine (hmain.sub_isLittleO hsub).eventually_pos ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_pos hcM (Real.rpow_pos_of_pos hx Λ₀)
  filter_upwards [hden_pos] with x hdx ρ hρ
  rw [steadyStateConnectivity_def, criticalConnectivity_def] at hρ
  have hcomb_ne : (1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at hρ
    rw [criticalConnectivity_def] at hSc_ne
    exact hSc_ne hρ.symm
  rw [div_eq_div_iff hcomb_ne hb₀.ne'] at hρ
  have heq : ρ * (M₁ x * M₂ Δ - M₁ x * M₂ x) = (b₀ / a₀) * M₀ x - M₁ x * M₂ x := by
    have hmul : a₀ * (ρ * (M₁ x * M₂ Δ - M₁ x * M₂ x)) =
        a₀ * ((b₀ / a₀) * M₀ x - M₁ x * M₂ x) := by
      field_simp [ha₀.ne]
      linarith
    exact mul_left_cancel₀ ha₀.ne hmul
  rw [criticalFieldRatio]
  exact eq_div_of_mul_eq hdx.ne' heq

/-- Asymptotic behavior of the critical-connectivity relaxation rate
$1 / \tau(\mathcal{S}_c, \rho(x))$ as $x \to 0^+$. -/
private theorem relaxationRate_criticalField_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦
        relaxationRate M₀ M₁ M₂ (criticalConnectivity a₀ b₀)
          (criticalFieldRatio M₀ M₁ M₂ a₀ b₀ Δ x) Δ x) ~[𝓝[>] 0]
      fun x ↦
        (-a₀) * (secondOrderExponent Γ₁ pi₁ - Λ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
          x ^ (secondOrderExponent Γ₁ pi₁ - 1) := by
  have hb := hsys.basic_bounds
  have hρ_eq := criticalFieldRatio_asymptotic hsys
  rcases (isContinuousControlSystem_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsys with
    ⟨_, hQ, hM₁, hdM₀, hdQ, hdM₁, hΛΓ, ha₀, hb₀, hcM, hcomb⟩
  rcases (hasHahnLeadingTerms_def (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁).mp hQ with ⟨_, hpi₁, _, _⟩
  rcases (hasHahnLeadingTerms_def M₁ c₀ Λ₀ c₁ Λ₁).mp hM₁ with ⟨_, hΛ₁, _, _⟩
  rcases (hasDerivHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hdM₀ with ⟨_, hdr₀⟩
  rcases (hasDerivHahnLeadingTerms_def (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁).mp hdQ with
    ⟨_, hdr₁⟩
  rcases (hasDerivHahnLeadingTerms_def M₁ c₀ Λ₀ c₁ Λ₁).mp hdM₁ with ⟨_, hdrM₁⟩
  set Q : ℝ → ℝ := fun x ↦ M₁ x * M₂ x
  set Sc : ℝ := criticalConnectivity a₀ b₀
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  set C_comb : ℝ := combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  set ρ : ℝ → ℝ := criticalFieldRatio M₀ M₁ M₂ a₀ b₀ Δ
  set C_ρ : ℝ := (b₀ / (c₀ * M₂ Δ)) * C_comb
  have hm_pos : 0 < m := lt_trans hb.2.1 hb.2.2.1
  have hmΛ_pos : 0 < m - Λ₀ := sub_pos.mpr hb.2.2.2.1
  have hmin_sub : min (Γ₁ - 1) (pi₁ - 1) = m - 1 := by
    simp only [m, secondOrderExponent_def]
    rcases le_total Γ₁ pi₁ with h | h <;> simp [h]
  have hcoeff_m : combinedLeadCoeff ((a₁ / a₀) * Γ₁) (Γ₁ - 1) ((-b₁ / b₀) * pi₁) (pi₁ - 1) =
      m * C_comb := by
    have h1 : combinedLeadCoeff ((a₁ / a₀) * Γ₁) (Γ₁ - 1) ((-b₁ / b₀) * pi₁) (pi₁ - 1) =
        combinedLeadCoeff ((a₁ / a₀) * Γ₁) Γ₁ ((-b₁ / b₀) * pi₁) pi₁ := by
      rcases lt_trichotomy Γ₁ pi₁ with hlt | rfl | hgt
      · rw [combinedLeadCoeff_of_lt (sub_lt_sub_right hlt 1), combinedLeadCoeff_of_lt hlt]
      · rw [combinedLeadCoeff_of_eq rfl, combinedLeadCoeff_of_eq rfl]
      · rw [combinedLeadCoeff_of_gt (sub_lt_sub_right hgt 1), combinedLeadCoeff_of_gt hgt]
    have h2 := combinedLeadCoeff_mul_fn (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ id
    simp only [id] at h2
    rw [h1, h2]
    exact congrArg (· * C_comb) (secondOrderExponent_def Γ₁ pi₁).symm
  have hp1_o :
      (fun x ↦ -(deriv M₀ x + Sc * deriv Q x) - (-a₀) * m * C_comb * x ^ (m - 1)) =o[𝓝[>] 0]
        (fun x ↦ x ^ (m - 1)) := by
    have hcomb1 :=
      isEquivalent_combined_rpow (hdr₀.const_mul_left (1 / a₀)) (hdr₁.const_mul_left (-1 / b₀))
        (by rw [hcoeff_m]; exact (mul_pos hm_pos hcomb).ne')
    rw [hcoeff_m, hmin_sub] at hcomb1
    have ho :=
      (hcomb1.isLittleO.trans_isBigO (isBigO_const_mul_self (m * C_comb) _ _)).const_mul_left (-a₀)
    refine ho.congr_left fun x ↦ ?_
    simp only [Pi.sub_apply]
    rw [show Sc = criticalConnectivity a₀ b₀ from rfl, criticalConnectivity_def]
    field_simp [ha₀.ne, hb₀.ne']
    ring
  have hρ_bigO : ρ =O[𝓝[>] 0] (fun x ↦ x ^ (m - Λ₀)) :=
    hρ_eq.isBigO.trans (isBigO_const_mul_self C_ρ _ _)
  have hdQ_bigO : deriv Q =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ - 1)) := by
    have hrem : (fun x ↦ deriv Q x - (b₀ * Γ₀ * x ^ (Γ₀ - 1) + b₁ * pi₁ * x ^ (pi₁ - 1))) =O[𝓝[>] 0]
        (fun x ↦ x ^ (Γ₀ - 1)) :=
      hdr₁.isBigO.trans (isBigO_rpow_nhdsGT_zero (by linarith))
    have ht1 : (fun x ↦ b₀ * Γ₀ * x ^ (Γ₀ - 1)) =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ - 1)) :=
      isBigO_const_mul_self _ _ _
    have ht2 : (fun x ↦ b₁ * pi₁ * x ^ (pi₁ - 1)) =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ - 1)) :=
      (isBigO_const_mul_self _ _ _).trans (isBigO_rpow_nhdsGT_zero (by linarith))
    refine (hrem.add (ht1.add ht2)).congr_left fun x ↦ ?_
    ring
  have hp2_o : (fun x ↦ Sc * ρ x * deriv Q x) =o[𝓝[>] 0] (fun x ↦ x ^ (m - 1)) := by
    have hexp : m - 1 < (m - Λ₀) + (Γ₀ - 1) := by linarith
    have ho := (isBigO_rpow_mul_nhdsGT_zero hρ_bigO hdQ_bigO hexp).const_mul_left Sc
    refine ho.congr_left fun x ↦ ?_
    ring
  have hp3a_o :
      (fun x ↦ (-Sc * M₂ Δ) * ρ x * (deriv M₁ x - c₀ * Λ₀ * x ^ (Λ₀ - 1))) =o[𝓝[>] 0]
        (fun x ↦ x ^ (m - 1)) := by
    have hdM₁_rem : (fun x ↦ deriv M₁ x - c₀ * Λ₀ * x ^ (Λ₀ - 1)) =O[𝓝[>] 0]
        (fun x ↦ x ^ (Λ₁ - 1)) := by
      have ht2 : (fun x ↦ c₁ * Λ₁ * x ^ (Λ₁ - 1)) =O[𝓝[>] 0] (fun x ↦ x ^ (Λ₁ - 1)) :=
        isBigO_const_mul_self _ _ _
      refine (hdrM₁.isBigO.add ht2).congr_left fun x ↦ ?_
      ring
    have hexp : m - 1 < (m - Λ₀) + (Λ₁ - 1) := by linarith
    have ho := (isBigO_rpow_mul_nhdsGT_zero hρ_bigO hdM₁_rem hexp).const_mul_left (-Sc * M₂ Δ)
    refine ho.congr_left fun x ↦ ?_
    ring
  have hp3b_o :
      (fun x ↦ (-Sc * M₂ Δ) * ρ x * (c₀ * Λ₀ * x ^ (Λ₀ - 1)) - a₀ * Λ₀ * C_comb * x ^ (m - 1))
        =o[𝓝[>] 0] (fun x ↦ x ^ (m - 1)) := by
    have hρ_o : (fun x ↦ ρ x - C_ρ * x ^ (m - Λ₀)) =o[𝓝[>] 0] (fun x ↦ x ^ (m - Λ₀)) :=
      hρ_eq.isLittleO.trans_isBigO (isBigO_const_mul_self C_ρ _ _)
    have hshift := (isLittleO_mul_rpow_nhdsGT_zero hρ_o (γ := Λ₀ - 1)).const_mul_left
      ((-Sc * M₂ Δ) * (c₀ * Λ₀))
    have hexp : (m - Λ₀) + (Λ₀ - 1) = m - 1 := by ring
    rw [hexp] at hshift
    refine hshift.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hadd : x ^ (m - Λ₀) * x ^ (Λ₀ - 1) = x ^ (m - 1) := by
      rw [← Real.rpow_add hx]; congr 1
    have hcoeff : (-Sc * M₂ Δ) * (c₀ * Λ₀) * C_ρ = a₀ * Λ₀ * C_comb := by
      rw [show Sc = criticalConnectivity a₀ b₀ from rfl, criticalConnectivity_def]
      obtain ⟨hc₀, hM₂⟩ := mul_ne_zero_iff.mp hcM.ne'
      simp only [C_ρ]
      field_simp [hb₀.ne', hc₀, hM₂]
    calc
      (-Sc * M₂ Δ) * (c₀ * Λ₀) * ((ρ x - C_ρ * x ^ (m - Λ₀)) * x ^ (Λ₀ - 1))
          = (-Sc * M₂ Δ) * ρ x * (c₀ * Λ₀ * x ^ (Λ₀ - 1)) -
              ((-Sc * M₂ Δ) * (c₀ * Λ₀) * C_ρ) * (x ^ (m - Λ₀) * x ^ (Λ₀ - 1)) := by ring
      _ = (-Sc * M₂ Δ) * ρ x * (c₀ * Λ₀ * x ^ (Λ₀ - 1)) - a₀ * Λ₀ * C_comb * x ^ (m - 1) := by
            rw [hcoeff, hadd]
  have htot := ((hp1_o.add hp2_o).add hp3a_o).add hp3b_o
  have hlead_pos : 0 < (-a₀) * (m - Λ₀) * C_comb :=
    mul_pos (mul_pos (neg_pos.mpr ha₀) hmΛ_pos) hcomb
  have ho := htot.const_mul_right hlead_pos.ne'
  refine IsLittleO.isEquivalent (ho.congr_left fun x ↦ ?_)
  simp only [Pi.sub_apply]
  rw [relaxationRate_def]
  change _ = -(deriv M₀ x + Sc * ((1 - ρ x) * deriv Q x + ρ x * deriv M₁ x * M₂ Δ)) -
    (-a₀) * (m - Λ₀) * C_comb * x ^ (m - 1)
  ring

/-- Horizontal divergence law (`ArticleExternal.tex` §5, Eqs.  and
): along any critical-connectivity branch $x(\rho) \to 0^+$ as $\rho \to 0^+$
with $\mathcal{S}(x(\rho), \rho) = \mathcal{S}_c$,
$\tau(\mathcal{S}_c, \rho, x(\rho)) \sim C_\theta \rho^{-\theta}$ with
$\theta = \frac{m - 1}{m - \Lambda_0}$. -/
theorem relaxationTime_horizontal_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    {xOfRho : ℝ → ℝ}
    (hxRho : Tendsto xOfRho (𝓝[>] 0) (𝓝[>] 0))
    (hbranch :
      ∀ᶠ ρ in 𝓝[>] 0,
        steadyStateConnectivity M₀ M₁ M₂ ρ Δ (xOfRho ρ) = criticalConnectivity a₀ b₀) :
    (fun ρ ↦ relaxationTime M₀ M₁ M₂ (criticalConnectivity a₀ b₀) ρ Δ (xOfRho ρ)) ~[𝓝[>] 0]
      fun ρ ↦
        ((((b₀ / (c₀ * M₂ Δ)) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^
          thetaExp Γ₁ pi₁ Λ₀) /
          ((-a₀) * (secondOrderExponent Γ₁ pi₁ - Λ₀) *
            combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) *
          ρ ^ (-thetaExp Γ₁ pi₁ Λ₀) := by
  set Sc : ℝ := criticalConnectivity a₀ b₀
  set m : ℝ := secondOrderExponent Γ₁ pi₁
  set C_comb : ℝ := combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  set C_ρ : ℝ := (b₀ / (c₀ * M₂ Δ)) * C_comb
  have hb := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, hb₀, hcM, hcomb⟩
  have hCρ_pos : 0 < C_ρ := mul_pos (div_pos hb₀ hcM) hcomb
  have hsolve := hxRho.eventually (steadyStateConnectivity_eq_critical_solve hsys)
  have hρ_eq_ratio : ∀ᶠ ρ in 𝓝[>] 0, ρ = criticalFieldRatio M₀ M₁ M₂ a₀ b₀ Δ (xOfRho ρ) := by
    filter_upwards [hsolve, hbranch] with ρ hs hbr
    exact hs ρ hbr
  have hρ_equiv_x :
      (fun ρ ↦ ρ) ~[𝓝[>] 0] (fun ρ ↦ C_ρ * xOfRho ρ ^ (m - Λ₀)) := by
    have heq := (criticalFieldRatio_asymptotic hsys).comp_tendsto hxRho
    refine heq.congr_left ?_
    filter_upwards [hρ_eq_ratio] with ρ hρ
    simp only [Function.comp_apply, ← hρ]
  have hx_pos : ∀ᶠ ρ in 𝓝[>] 0, 0 < xOfRho ρ := hxRho.eventually self_mem_nhdsWithin
  have hρ_rpow :=
    isEquivalent_rpow_of_pos (p := -thetaExp Γ₁ pi₁ Λ₀) hρ_equiv_x <| by
      filter_upwards [hx_pos] with ρ hxρ
      exact mul_pos hCρ_pos (Real.rpow_pos_of_pos hxρ (m - Λ₀))
  have hmΛ_ne : m - Λ₀ ≠ 0 := (sub_pos.mpr hb.2.2.2.1).ne'
  have hx_pow_equiv :
      (fun ρ ↦ xOfRho ρ ^ (-(m - 1))) ~[𝓝[>] 0]
        (fun ρ ↦ C_ρ ^ thetaExp Γ₁ pi₁ Λ₀ * ρ ^ (-thetaExp Γ₁ pi₁ Λ₀)) := by
    have hmul := (IsEquivalent.refl (u := fun _ ↦ C_ρ ^ thetaExp Γ₁ pi₁ Λ₀)).mul hρ_rpow.symm
    refine hmul.congr_left ?_
    filter_upwards [hx_pos] with ρ hxρ
    simp only [Pi.mul_apply]
    rw [Real.mul_rpow hCρ_pos.le (Real.rpow_pos_of_pos hxρ _).le, ← Real.rpow_mul hxρ.le]
    have hexp : (m - Λ₀) * (-thetaExp Γ₁ pi₁ Λ₀) = -(m - 1) := by
      rw [thetaExp_def]
      change (m - Λ₀) * (-((m - 1) / (m - Λ₀))) = -(m - 1)
      field_simp [hmΛ_ne]
    rw [hexp, ← mul_assoc, ← Real.rpow_add hCρ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hrate_x := (relaxationRate_criticalField_asymptotic hsys).comp_tendsto hxRho
  have hτ_x :
      (fun ρ ↦ relaxationTime M₀ M₁ M₂ Sc ρ Δ (xOfRho ρ)) ~[𝓝[>] 0]
        (fun ρ ↦ ((-a₀) * (m - Λ₀) * C_comb)⁻¹ * xOfRho ρ ^ (-(m - 1))) := by
    have hinv := hrate_x.inv
    refine (hinv.congr_left ?_).congr_right ?_
    · filter_upwards [hρ_eq_ratio] with ρ hρ
      simp only [Function.comp_apply, Pi.inv_apply, relaxationTime_def, one_div]
      rw [← hρ]
    · filter_upwards [hx_pos] with ρ hxρ
      simp only [Pi.inv_apply, Function.comp_apply, mul_inv, Real.rpow_neg hxρ.le]
      rfl
  have hfinal :=
    hτ_x.trans ((IsEquivalent.refl (u := fun _ ↦ ((-a₀) * (m - Λ₀) * C_comb)⁻¹)).mul hx_pow_equiv)
  refine hfinal.congr_right ?_
  filter_upwards with ρ
  simp only [Pi.mul_apply]
  rw [inv_mul_eq_div, div_mul_eq_mul_div]

/-- When $m > 1$, the vertical relaxation time diverges to $+\infty$ as
$\mathcal{S} \to \mathcal{S}_c^+$. -/
theorem relaxationTime_vertical_tendsto_atTop {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hm : 1 < secondOrderExponent Γ₁ pi₁) {xOfS : ℝ → ℝ}
    (hxS : Tendsto xOfS (𝓝[>] (criticalConnectivity a₀ b₀)) (𝓝[>] 0))
    (hbranch :
      ∀ᶠ S in 𝓝[>] (criticalConnectivity a₀ b₀),
        freeSteadyStateConnectivity M₀ M₁ M₂ (xOfS S) = S) :
    Tendsto (fun S ↦ relaxationTime M₀ M₁ M₂ S 0 Δ (xOfS S))
      (𝓝[>] (criticalConnectivity a₀ b₀)) atTop := by
  have hb := hsys.basic_bounds
  have hequiv := relaxationTime_vertical_asymptotic hsys hxS hbranch
  rcases (isContinuousControlSystem_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, hb₀, _, hcomb⟩
  have hmΓ_pos : 0 < secondOrderExponent Γ₁ pi₁ - Γ₀ := sub_pos.mpr hb.2.2.1
  have hC_pos :
      0 < (((-a₀ / b₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^ phiExp Γ₀ Γ₁ pi₁) /
        ((-a₀) * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) :=
    div_pos (Real.rpow_pos_of_pos (mul_pos (div_pos (neg_pos.mpr ha₀) hb₀) hcomb) _)
      (mul_pos (mul_pos (neg_pos.mpr ha₀) hmΓ_pos) hcomb)
  have hsub_tend :
      Tendsto (fun S ↦ S - criticalConnectivity a₀ b₀)
        (𝓝[>] (criticalConnectivity a₀ b₀)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun S : ℝ ↦ S) (𝓝 (criticalConnectivity a₀ b₀))
          (𝓝 (criticalConnectivity a₀ b₀)) := tendsto_id
      simpa using (hid.sub (tendsto_const_nhds (x := criticalConnectivity a₀ b₀))).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with S hS
      exact sub_pos.mpr hS
  have hpow :
      Tendsto (fun S ↦ (S - criticalConnectivity a₀ b₀) ^ (-phiExp Γ₀ Γ₁ pi₁))
        (𝓝[>] (criticalConnectivity a₀ b₀)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (phiExp_pos hb.2.2.1 hm))).comp hsub_tend
  exact hequiv.symm.tendsto_atTop (Tendsto.const_mul_atTop hC_pos hpow)

/-- When $m > 1$, the horizontal relaxation time diverges to $+\infty$ as $\rho \to 0^+$. -/
theorem relaxationTime_horizontal_tendsto_atTop {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hm : 1 < secondOrderExponent Γ₁ pi₁) {xOfRho : ℝ → ℝ}
    (hxRho : Tendsto xOfRho (𝓝[>] 0) (𝓝[>] 0))
    (hbranch :
      ∀ᶠ ρ in 𝓝[>] 0,
        steadyStateConnectivity M₀ M₁ M₂ ρ Δ (xOfRho ρ) = criticalConnectivity a₀ b₀) :
    Tendsto (fun ρ ↦ relaxationTime M₀ M₁ M₂ (criticalConnectivity a₀ b₀) ρ Δ (xOfRho ρ))
      (𝓝[>] 0) atTop := by
  have hb := hsys.basic_bounds
  have hequiv := relaxationTime_horizontal_asymptotic hsys hxRho hbranch
  rcases (isContinuousControlSystem_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, hb₀, hcM, hcomb⟩
  have hmΛ_pos : 0 < secondOrderExponent Γ₁ pi₁ - Λ₀ := sub_pos.mpr hb.2.2.2.1
  have hC_pos :
      0 < (((b₀ / (c₀ * M₂ Δ)) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^
          thetaExp Γ₁ pi₁ Λ₀) /
        ((-a₀) * (secondOrderExponent Γ₁ pi₁ - Λ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) :=
    div_pos (Real.rpow_pos_of_pos (mul_pos (div_pos hb₀ hcM) hcomb) _)
      (mul_pos (mul_pos (neg_pos.mpr ha₀) hmΛ_pos) hcomb)
  have hpow : Tendsto (fun ρ : ℝ ↦ ρ ^ (-thetaExp Γ₁ pi₁ Λ₀)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (thetaExp_pos hb.2.2.2.1 hm))
  exact hequiv.symm.tendsto_atTop (Tendsto.const_mul_atTop hC_pos hpow)

end VerticalAndHorizontalDivergence

end

end Papers.arxiv_2208_03187
