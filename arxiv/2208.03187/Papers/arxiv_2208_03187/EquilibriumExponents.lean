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

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibrium Critical Exponents and Widom Scaling Identity

This module defines the equilibrium critical exponents $\beta$, $\delta$, and $\gamma$ together
with the susceptibility $\chi = \left.\partial \bar{\mathbf{x}} / \partial \rho\right|_{\rho=0}$
and derives their asymptotic scaling laws and Widom's scaling identity $\beta(\delta - 1) = \gamma$
for any `IsContinuousControlSystem`.

## Main declarations

* `Papers.arxiv_2208_03187.betaExp`, `deltaExp`, `gammaExp`: equilibrium exponents
  $\beta = 1 / (m - \Gamma_0)$, $\delta = m - \Lambda_0$, and
  $\gamma = (m - \Lambda_0 - 1) / (m - \Gamma_0)$ with $m = \min(\Gamma_1, \Pi_1)$.
* `Papers.arxiv_2208_03187.widom_identity`: algebraic identity $\beta(\delta - 1) = \gamma$.
* `Papers.arxiv_2208_03187.free_connectivity_shift_asymptotic`,
  `free_order_param_asymptotic`, `free_order_param_curve_asymptotic`: scaling
  $\bar{\mathbf{x}}(\mathcal{S} \to \mathcal{S}_c^+, \rho = 0) \sim
  (\mathcal{S} - \mathcal{S}_c)^\beta$.
* `Papers.arxiv_2208_03187.criticalFieldOfOrderParam`, `steadyStateConnectivity_eq_critical_iff`,
  `critical_field_asymptotic`, `critical_field_curve_asymptotic`: critical-threshold field scaling
  $\bar{\mathbf{x}}(\mathcal{S} = \mathcal{S}_c, \rho \to 0^+) \sim \rho^{1/\delta}$.
* `Papers.arxiv_2208_03187.susceptibilityFormula`, `susceptibility_implicit_deriv`,
  `susceptibility_asymptotic`, `susceptibility_curve_asymptotic`: implicit derivative formula for
  $\chi$ and divergence scaling $\chi(\mathcal{S} \to \mathcal{S}_c^+, \rho = 0) \sim
  (\mathcal{S} - \mathcal{S}_c)^{-\gamma}$.

## Source correspondence

* `ArticleExternal.tex` (`arXiv:2208.03187v1`), Section 3 ("External field analogy"), Eqs.
  , , , , and Section 4
  ("General derivation of the critical exponents"), Eqs. , ,
  , and Widom's identity $\beta(\delta - 1) = \gamma$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_03187

open Asymptotics Filter Topology

public section

section ExponentDefinitions

/-- Equilibrium order-parameter exponent $\beta = \frac{1}{m - \Gamma_0}$ where
$m = \min\{\Gamma_1, \Pi_1\}$ (`ArticleExternal.tex` §4, Eq. ). -/
noncomputable def betaExp (Γ₀ Γ₁ pi₁ : ℝ) : ℝ :=
  1 / (secondOrderExponent Γ₁ pi₁ - Γ₀)

/-- Equilibrium external-field exponent $\delta = m - \Lambda_0$ where
$m = \min\{\Gamma_1, \Pi_1\}$ (`ArticleExternal.tex` §4, Eq. ). -/
noncomputable def deltaExp (Γ₁ pi₁ Λ₀ : ℝ) : ℝ :=
  secondOrderExponent Γ₁ pi₁ - Λ₀

/-- Equilibrium susceptibility exponent $\gamma = \frac{m - \Lambda_0 - 1}{m - \Gamma_0}$ where
$m = \min\{\Gamma_1, \Pi_1\}$ (`ArticleExternal.tex` §4, Eq. ). -/
noncomputable def gammaExp (Γ₀ Γ₁ pi₁ Λ₀ : ℝ) : ℝ :=
  (secondOrderExponent Γ₁ pi₁ - Λ₀ - 1) / (secondOrderExponent Γ₁ pi₁ - Γ₀)

/-- Forced fraction $\rho(\bar{\mathbf{x}})$ solving
`steadyStateConnectivity M₀ M₁ M₂ ρ Δ x = -a₀ / b₀` at criticality $\mathcal{S}_c = -a_0 / b_0$. -/
noncomputable def criticalFieldOfOrderParam (M₀ M₁ M₂ : ℝ → ℝ) (a₀ b₀ Δ x : ℝ) : ℝ :=
  (M₀ x * (b₀ / a₀) - M₁ x * M₂ x) / (-(M₁ x * M₂ x) + M₁ x * M₂ Δ)

/-- Implicit susceptibility $\chi = \left.\partial \bar{\mathbf{x}} / \partial \rho\right|_{\rho=0}$
obtained by differentiating `meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ (x(ρ)) = 0` at $\rho = 0$
(`ArticleExternal.tex` §3, Eq. ). -/
noncomputable def susceptibilityFormula (M₀ M₁ M₂ : ℝ → ℝ) (S Δ x : ℝ) : ℝ :=
  (-(M₁ x * M₂ x) + M₁ x * M₂ Δ) / (-deriv (fun y ↦ M₁ y * M₂ y) x - (1 / S) * deriv M₀ x)

lemma betaExp_def (Γ₀ Γ₁ pi₁ : ℝ) :
    betaExp Γ₀ Γ₁ pi₁ = 1 / (secondOrderExponent Γ₁ pi₁ - Γ₀) := by
  unfold betaExp; rfl

lemma deltaExp_def (Γ₁ pi₁ Λ₀ : ℝ) :
    deltaExp Γ₁ pi₁ Λ₀ = secondOrderExponent Γ₁ pi₁ - Λ₀ := by
  unfold deltaExp; rfl

lemma gammaExp_def (Γ₀ Γ₁ pi₁ Λ₀ : ℝ) :
    gammaExp Γ₀ Γ₁ pi₁ Λ₀ =
      (secondOrderExponent Γ₁ pi₁ - Λ₀ - 1) / (secondOrderExponent Γ₁ pi₁ - Γ₀) := by
  unfold gammaExp; rfl

lemma criticalFieldOfOrderParam_def (M₀ M₁ M₂ : ℝ → ℝ) (a₀ b₀ Δ x : ℝ) :
    criticalFieldOfOrderParam M₀ M₁ M₂ a₀ b₀ Δ x =
      (M₀ x * (b₀ / a₀) - M₁ x * M₂ x) / (-(M₁ x * M₂ x) + M₁ x * M₂ Δ) := by
  unfold criticalFieldOfOrderParam; rfl

lemma susceptibilityFormula_def (M₀ M₁ M₂ : ℝ → ℝ) (S Δ x : ℝ) :
    susceptibilityFormula M₀ M₁ M₂ S Δ x =
      (-(M₁ x * M₂ x) + M₁ x * M₂ Δ) /
        (-deriv (fun y ↦ M₁ y * M₂ y) x - (1 / S) * deriv M₀ x) := by
  unfold susceptibilityFormula; rfl

/-- Positivity of $\beta = 1 / (m - \Gamma_0)$ in any `IsContinuousControlSystem`. -/
theorem beta_pos {M₀ M₁ M₂ : ℝ → ℝ} {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    0 < betaExp Γ₀ Γ₁ pi₁ := by
  rw [betaExp_def]; exact one_div_pos.mpr (sub_pos.mpr hsys.basic_bounds.2.2.1)

/-- Positivity of $\delta = m - \Lambda_0$ in any `IsContinuousControlSystem`. -/
theorem delta_pos {M₀ M₁ M₂ : ℝ → ℝ} {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    0 < deltaExp Γ₁ pi₁ Λ₀ := by
  rw [deltaExp_def]; exact sub_pos.mpr hsys.basic_bounds.2.2.2.1

/-- Widom's scaling identity $\beta (\delta - 1) = \gamma$ (`ArticleExternal.tex` §4). -/
theorem widom_identity (Γ₀ Γ₁ pi₁ Λ₀ : ℝ) :
    betaExp Γ₀ Γ₁ pi₁ * (deltaExp Γ₁ pi₁ Λ₀ - 1) = gammaExp Γ₀ Γ₁ pi₁ Λ₀ := by
  rw [betaExp_def, deltaExp_def, gammaExp_def, one_div, inv_mul_eq_div]

end ExponentDefinitions

section ScalingHelpers

private lemma isEquivalent_rpow_of_pos_coeff {u y : ℝ → ℝ} {l : Filter ℝ} {c α p : ℝ}
    (hc : 0 < c) (hy : ∀ᶠ t in l, 0 < y t)
    (hu : u ~[l] (fun t ↦ c * (y t) ^ α)) :
    (fun t ↦ (u t) ^ p) ~[l] (fun t ↦ c ^ p * (y t) ^ (α * p)) := by
  let v : ℝ → ℝ := fun t ↦ c * (max (y t) 0) ^ α
  have hu_v : u ~[l] v := by
    refine hu.congr_right ?_
    filter_upwards [hy] with t ht
    simp [v, max_eq_left ht.le]
  refine (hu_v.rpow (fun t ↦ by positivity) (r := p)).congr_right ?_
  filter_upwards [hy] with t ht
  have hv_eq : v t = c * (y t) ^ α := by simp [v, max_eq_left ht.le]
  change (v t) ^ p = c ^ p * (y t) ^ (α * p)
  rw [hv_eq, Real.mul_rpow hc.le (Real.rpow_nonneg ht.le α), Real.rpow_mul ht.le α p]

private lemma isEquivalent_id_rpow_inv {u : ℝ → ℝ} {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hu : u ~[𝓝[>] 0] (fun x ↦ c * x ^ α)) :
    (fun x : ℝ ↦ x) ~[𝓝[>] 0] (fun x ↦ c ^ (-(1 / α)) * (u x) ^ (1 / α)) := by
  have hrpow := isEquivalent_rpow_of_pos_coeff (p := 1 / α) hc self_mem_nhdsWithin hu
  have hmul := (IsEquivalent.refl (u := fun _ ↦ c ^ (-(1 / α)))).mul hrpow
  refine (hmul.symm.congr_left ?_).congr_right ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.mul_apply]
    rw [mul_one_div_cancel hα.ne', Real.rpow_one, ← mul_assoc, ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]
  · filter_upwards with x; simp only [Pi.mul_apply]

private lemma mul_rpow_isLittleO {f g : ℝ → ℝ} {α β γ : ℝ}
    (hf : f =O[𝓝[>] 0] (fun x ↦ x ^ α)) (hg : g =o[𝓝[>] 0] (fun x ↦ x ^ β))
    (hle : γ ≤ α + β) :
    (fun x ↦ f x * g x) =o[𝓝[>] 0] (fun x ↦ x ^ γ) := by
  refine ((hf.mul_isLittleO hg).trans_eventuallyEq ?_).trans_isBigO
    (isBigO_rpow_nhdsGT_zero hle)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← Real.rpow_add hx]

private lemma secondOrder_cancel_isEquivalent {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ M₀ x * (b₀ / a₀) - M₁ x * M₂ x) ~[𝓝[>] 0]
      (fun x ↦ b₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
        x ^ secondOrderExponent Γ₁ pi₁) := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨hM₀, hQ, _, _, _, _, _, ha₀, hb₀, _, hlead⟩
  rcases (hasHahnLeadingTerms_def ..).mp hM₀ with ⟨_, _, _, hr₀⟩
  rcases (hasHahnLeadingTerms_def ..).mp hQ with ⟨_, _, _, hrQ⟩
  have h1 : (fun x ↦ (M₀ x - (a₀ * x ^ Γ₀ + a₁ * x ^ Γ₁)) / a₀) =o[𝓝[>] 0]
      (fun x ↦ x ^ Γ₁) := by
    simpa [div_eq_inv_mul] using hr₀.const_mul_left a₀⁻¹
  have h2 : (fun x ↦ -(M₁ x * M₂ x - (b₀ * x ^ Γ₀ + b₁ * x ^ pi₁)) / b₀) =o[𝓝[>] 0]
      (fun x ↦ x ^ pi₁) := by
    refine (hrQ.const_mul_left (-b₀⁻¹)).congr' ?_ EventuallyEq.rfl
    filter_upwards with x; ring
  have hscaled := (IsEquivalent.refl (u := fun _ ↦ b₀)).mul
    (isEquivalent_combined_rpow h1 h2 hlead.ne')
  rw [secondOrderExponent_def]
  refine (hscaled.congr_left ?_).congr_right ?_
  · filter_upwards with x; simp only [Pi.mul_apply]; field_simp [ha₀.ne, hb₀.ne']; ring
  · filter_upwards with x; simp only [Pi.mul_apply]; ring

private lemma forced_denom_isEquivalent {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ -(M₁ x * M₂ x) + M₁ x * M₂ Δ) ~[𝓝[>] 0]
      (fun x ↦ (c₀ * M₂ Δ) * x ^ Λ₀) := by
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, hQ, hM₁, _, _, _, hΛΓ, _, _, hcM, _⟩
  have hmain : (fun x ↦ M₁ x * M₂ Δ) ~[𝓝[>] 0] (fun x ↦ (c₀ * M₂ Δ) * x ^ Λ₀) := by
    have hm := hM₁.isEquivalent_lead.mul (IsEquivalent.refl (u := fun _ ↦ M₂ Δ))
    refine (hm.congr_left ?_).congr_right ?_
    · filter_upwards with x; simp only [Pi.mul_apply]
    · filter_upwards with x; simp only [Pi.mul_apply]; ring
  have hnegQ : (fun x ↦ -(M₁ x * M₂ x)) =o[𝓝[>] 0] (fun x ↦ (c₀ * M₂ Δ) * x ^ Λ₀) := by
    have hQo : (fun x ↦ M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ x ^ Λ₀) :=
      hQ.isEquivalent_lead.trans_isLittleO ((isLittleO_rpow_nhdsGT_zero hΛΓ).const_mul_left b₀)
    exact hQo.neg_left.const_mul_right hcM.ne'
  exact hnegQ.add_isEquivalent hmain

private lemma combinedLeadCoeff_deriv_identity (κ₁ α₁ κ₂ α₂ α₀ : ℝ) :
    combinedLeadCoeff (κ₁ * (α₁ - α₀)) (α₀ + α₁ - 1)
        (κ₂ * (α₂ - α₀)) (α₀ + α₂ - 1) =
      (min α₁ α₂ - α₀) * combinedLeadCoeff κ₁ α₁ κ₂ α₂ := by
  rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
  · have hlt' : α₀ + α₁ - 1 < α₀ + α₂ - 1 := by linarith
    rw [combinedLeadCoeff_of_lt hlt', combinedLeadCoeff_of_lt hlt, min_eq_left hlt.le]; ring
  · rw [combinedLeadCoeff_of_eq rfl, combinedLeadCoeff_of_eq rfl, min_self]; ring
  · have hgt' : α₀ + α₂ - 1 < α₀ + α₁ - 1 := by linarith
    rw [combinedLeadCoeff_of_gt hgt', combinedLeadCoeff_of_gt hgt, min_eq_right hgt.le]; ring

end ScalingHelpers

section BetaAndDeltaScaling

/-- Free steady-state connectivity shift near criticality (`ArticleExternal.tex` §4):
$\mathcal{S}_0(x) - \mathcal{S}_c \sim \mathcal{S}_c C_2 x^{m - \Gamma_0}$ as $x \to 0^+$. -/
theorem free_connectivity_shift_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ freeSteadyStateConnectivity M₀ M₁ M₂ x - criticalConnectivity a₀ b₀) ~[𝓝[>] 0]
      (fun x ↦ criticalConnectivity a₀ b₀ *
        combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
        x ^ (secondOrderExponent Γ₁ pi₁ - Γ₀)) := by
  rcases (isContinuousControlSystem_def ..).mp hsys with ⟨_, hQ, _, _, _, _, _, ha₀, hb₀, _, _⟩
  have hnum :
      (fun x ↦ -M₀ x * b₀ + a₀ * (M₁ x * M₂ x)) ~[𝓝[>] 0]
        (fun x ↦ (-a₀ * b₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
          x ^ secondOrderExponent Γ₁ pi₁) := by
    have hmul := (IsEquivalent.refl (u := fun _ ↦ -a₀)).mul (secondOrder_cancel_isEquivalent hsys)
    refine (hmul.congr_left ?_).congr_right ?_
    · filter_upwards with x; simp only [Pi.mul_apply]; field_simp [ha₀.ne]; ring
    · filter_upwards with x; simp only [Pi.mul_apply]; ring
  have hden : (fun x ↦ (M₁ x * M₂ x) * b₀) ~[𝓝[>] 0] (fun x ↦ (b₀ * b₀) * x ^ Γ₀) := by
    have hmul := hQ.isEquivalent_lead.mul (IsEquivalent.refl (u := fun _ ↦ b₀))
    refine (hmul.congr_left ?_).congr_right ?_
    · filter_upwards with x; simp only [Pi.mul_apply]
    · filter_upwards with x; simp only [Pi.mul_apply]; ring
  have hQ_ne : ∀ᶠ x in 𝓝[>] 0, M₁ x * M₂ x ≠ 0 := by
    filter_upwards [hQ.isEquivalent_lead.eventually_pos (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hb₀ (Real.rpow_pos_of_pos hx Γ₀))] with x hx
    exact hx.ne'
  refine ((hnum.div hden).congr_left ?_).congr_right ?_
  · filter_upwards [hQ_ne] with x hx
    have hx1 : M₁ x ≠ 0 := left_ne_zero_of_mul hx
    have hx2 : M₂ x ≠ 0 := right_ne_zero_of_mul hx
    simp only [Pi.div_apply]
    rw [freeSteadyStateConnectivity_def, criticalConnectivity_def]
    field_simp [hx1, hx2, hb₀.ne']; ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply]
    rw [Real.rpow_sub hx, criticalConnectivity_def]
    have hxΓ : x ^ Γ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Γ₀).ne'
    field_simp [hb₀.ne', hxΓ]

/-- Inverse power scaling of the order parameter $\bar{\mathbf{x}}$ in terms of
$(\mathcal{S}_0(\bar{\mathbf{x}}) - \mathcal{S}_c)^\beta$ as $\bar{\mathbf{x}} \to 0^+$. -/
theorem free_order_param_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x : ℝ ↦ x) ~[𝓝[>] 0]
      (fun x ↦ (criticalConnectivity a₀ b₀ *
        combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^ (-betaExp Γ₀ Γ₁ pi₁) *
        (freeSteadyStateConnectivity M₀ M₁ M₂ x - criticalConnectivity a₀ b₀) ^
          betaExp Γ₀ Γ₁ pi₁) := by
  have hbounds := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with ⟨_, _, _, _, _, _, _, _, _, _, hlead⟩
  have hcoeff : 0 < criticalConnectivity a₀ b₀ *
      combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ := mul_pos hbounds.2.2.2.2 hlead
  have hm_pos : 0 < secondOrderExponent Γ₁ pi₁ - Γ₀ := sub_pos.mpr hbounds.2.2.1
  simpa [betaExp_def] using
    isEquivalent_id_rpow_inv hcoeff hm_pos (free_connectivity_shift_asymptotic hsys)

/-- Order-parameter scaling law along any unforced branch $\bar{\mathbf{x}}(\mathcal{S}) \to 0^+$
as $\mathcal{S} \to \mathcal{S}_c^+$ (`ArticleExternal.tex` §3, Eq. ):
$\bar{\mathbf{x}}(\mathcal{S}) \sim C_\beta (\mathcal{S} - \mathcal{S}_c)^\beta$. -/
theorem free_order_param_curve_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ} {xOfS : ℝ → ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hx_lim : Tendsto xOfS (𝓝[>] (criticalConnectivity a₀ b₀)) (𝓝[>] 0))
    (hx_eq : ∀ᶠ S in 𝓝[>] (criticalConnectivity a₀ b₀),
      freeSteadyStateConnectivity M₀ M₁ M₂ (xOfS S) = S) :
    xOfS ~[𝓝[>] (criticalConnectivity a₀ b₀)]
      (fun S ↦ (criticalConnectivity a₀ b₀ *
        combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^ (-betaExp Γ₀ Γ₁ pi₁) *
        (S - criticalConnectivity a₀ b₀) ^ betaExp Γ₀ Γ₁ pi₁) := by
  refine ((free_order_param_asymptotic hsys).comp_tendsto hx_lim).congr_right ?_
  filter_upwards [hx_eq] with S hS
  simp only [Function.comp_apply, hS]

/-- Exact equivalence between `steadyStateConnectivity M₀ M₁ M₂ ρ Δ x = criticalConnectivity a₀ b₀`
and `ρ = criticalFieldOfOrderParam M₀ M₁ M₂ a₀ b₀ Δ x` away from zero denominators. -/
theorem steadyStateConnectivity_eq_critical_iff (M₀ M₁ M₂ : ℝ → ℝ) (a₀ b₀ ρ Δ x : ℝ)
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hdenS : (1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ ≠ 0)
    (hdenF : -(M₁ x * M₂ x) + M₁ x * M₂ Δ ≠ 0) :
    steadyStateConnectivity M₀ M₁ M₂ ρ Δ x = criticalConnectivity a₀ b₀ ↔
      ρ = criticalFieldOfOrderParam M₀ M₁ M₂ a₀ b₀ Δ x := by
  rw [steadyStateConnectivity_def, criticalConnectivity_def, criticalFieldOfOrderParam_def,
    div_eq_div_iff hdenS hb₀, eq_div_iff hdenF]
  constructor <;> intro h
  · have hscaled : -a₀ * (ρ * (-(M₁ x * M₂ x) + M₁ x * M₂ Δ) -
        (M₀ x * (b₀ / a₀) - M₁ x * M₂ x)) = 0 := by
      field_simp [ha₀]; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left (neg_ne_zero.mpr ha₀))
  · have hzero : ρ * (-(M₁ x * M₂ x) + M₁ x * M₂ Δ) -
        (M₀ x * (b₀ / a₀) - M₁ x * M₂ x) = 0 := sub_eq_zero.mpr h
    have hscaled : -a₀ * (ρ * (-(M₁ x * M₂ x) + M₁ x * M₂ Δ) -
        (M₀ x * (b₀ / a₀) - M₁ x * M₂ x)) = 0 := by rw [hzero, mul_zero]
    field_simp [ha₀] at hscaled; linarith

/-- Critical-connectivity forcing field asymptotic (`ArticleExternal.tex` §4):
$\rho(\bar{\mathbf{x}}, \mathcal{S}_c) \sim \frac{b_0 C_2}{c_0 M_2(\Delta)} \bar{\mathbf{x}}^\delta$
as $\bar{\mathbf{x}} \to 0^+$. -/
theorem critical_field_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    criticalFieldOfOrderParam M₀ M₁ M₂ a₀ b₀ Δ ~[𝓝[>] 0]
      (fun x ↦ ((b₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) / (c₀ * M₂ Δ)) *
        x ^ deltaExp Γ₁ pi₁ Λ₀) := by
  rcases (isContinuousControlSystem_def ..).mp hsys with ⟨_, _, _, _, _, _, _, _, _, hcM, _⟩
  refine (((secondOrder_cancel_isEquivalent hsys).div
    (forced_denom_isEquivalent hsys)).congr_left ?_).congr_right ?_
  · filter_upwards with x; simp only [Pi.div_apply]; rw [criticalFieldOfOrderParam_def]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply]
    rw [deltaExp_def, Real.rpow_sub hx]
    have hxΛ : x ^ Λ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Λ₀).ne'
    field_simp [hcM.ne', hxΛ]

/-- Critical external-field scaling law along any branch $\bar{\mathbf{x}}(\rho) \to 0^+$ at
$\mathcal{S} = \mathcal{S}_c$ (`ArticleExternal.tex` §3, Eq. ):
$\bar{\mathbf{x}}(\mathcal{S}_c, \rho) \sim C_\delta \rho^{1/\delta}$ as $\rho \to 0^+$. -/
theorem critical_field_curve_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ} {xOfRho : ℝ → ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hx_lim : Tendsto xOfRho (𝓝[>] 0) (𝓝[>] 0))
    (hx_eq : ∀ᶠ ρ in 𝓝[>] 0,
      steadyStateConnectivity M₀ M₁ M₂ ρ Δ (xOfRho ρ) = criticalConnectivity a₀ b₀) :
    xOfRho ~[𝓝[>] 0]
      (fun ρ ↦ ((b₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) / (c₀ * M₂ Δ)) ^
        (-(1 / deltaExp Γ₁ pi₁ Λ₀)) * ρ ^ (1 / deltaExp Γ₁ pi₁ Λ₀)) := by
  have hbounds := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨_, _, _, _, _, _, _, ha₀, hb₀, hcM, hlead⟩
  have hcoeff :
      0 < (b₀ * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) / (c₀ * M₂ Δ) :=
    div_pos (mul_pos hb₀ hlead) hcM
  have hinv := isEquivalent_id_rpow_inv hcoeff (delta_pos hsys) (critical_field_asymptotic hsys)
  have hdenF_ne : ∀ᶠ x in 𝓝[>] 0, -(M₁ x * M₂ x) + M₁ x * M₂ Δ ≠ 0 := by
    filter_upwards [(forced_denom_isEquivalent hsys).eventually_pos (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hcM (Real.rpow_pos_of_pos hx Λ₀))] with x hx
    exact hx.ne'
  have hrho_eq :
      ∀ᶠ ρ in 𝓝[>] 0, ρ = criticalFieldOfOrderParam M₀ M₁ M₂ a₀ b₀ Δ (xOfRho ρ) := by
    filter_upwards [hx_eq, hx_lim.eventually hdenF_ne] with ρ hS hF
    have hdenS : (1 - ρ) * M₁ (xOfRho ρ) * M₂ (xOfRho ρ) + ρ * M₁ (xOfRho ρ) * M₂ Δ ≠ 0 := by
      intro h0
      rw [steadyStateConnectivity_def, h0, div_zero] at hS
      exact hbounds.2.2.2.2.ne hS
    exact (steadyStateConnectivity_eq_critical_iff M₀ M₁ M₂ a₀ b₀ ρ Δ (xOfRho ρ)
      ha₀.ne hb₀.ne' hdenS hF).mp hS
  refine (hinv.comp_tendsto hx_lim).congr_right ?_
  filter_upwards [hrho_eq] with ρ hρ
  simp only [Function.comp_apply, ← hρ]

end BetaAndDeltaScaling

section SusceptibilityAndGammaScaling

private lemma hasDerivAt_id_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun ρ : ℝ ↦ ρ * g ρ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ ≠ 0)
  simp [slope, vsub_eq_sub, smul_eq_mul, hρ]

/-- Implicit differentiation formula for the susceptibility
$\chi = \left.\frac{\partial \bar{\mathbf{x}}}{\partial \rho}\right|_{\rho=0}$
(`ArticleExternal.tex` §3, Eq. ). -/
theorem susceptibility_implicit_deriv {M₀ M₁ M₂ xOfRho : ℝ → ℝ} {S Δ χ : ℝ}
    (hS : S ≠ 0)
    (hx_eq : ∀ᶠ ρ in 𝓝 0, meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ (xOfRho ρ) = 0)
    (hx_deriv : HasDerivAt xOfRho χ 0)
    (hM₀_diff : DifferentiableAt ℝ M₀ (xOfRho 0))
    (hQ_diff : DifferentiableAt ℝ (fun y ↦ M₁ y * M₂ y) (xOfRho 0))
    (hM₁_cont : ContinuousAt M₁ (xOfRho 0))
    (hden : -deriv (fun y ↦ M₁ y * M₂ y) (xOfRho 0) - (1 / S) * deriv M₀ (xOfRho 0) ≠ 0) :
    χ = susceptibilityFormula M₀ M₁ M₂ S Δ (xOfRho 0) := by
  let Q : ℝ → ℝ := fun y ↦ M₁ y * M₂ y
  have hcomp0 := hM₀_diff.hasDerivAt.comp 0 hx_deriv
  have hcompQ := hQ_diff.hasDerivAt.comp 0 hx_deriv
  have hρQ : HasDerivAt (fun ρ ↦ ρ * Q (xOfRho ρ)) (Q (xOfRho 0)) 0 := by
    have h := (hasDerivAt_id 0).mul hcompQ
    refine (h.congr_deriv (by dsimp [Q]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hρM₁ : HasDerivAt (fun ρ ↦ ρ * (M₁ (xOfRho ρ) * M₂ Δ)) (M₁ (xOfRho 0) * M₂ Δ) 0 :=
    hasDerivAt_id_mul_zero ((hM₁_cont.comp hx_deriv.continuousAt).mul_const (M₂ Δ))
  have hrhs :
      HasDerivAt (fun ρ ↦ meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ (xOfRho ρ))
        (deriv M₀ (xOfRho 0) * χ + S * (deriv Q (xOfRho 0) * χ) - S * Q (xOfRho 0) +
          S * (M₁ (xOfRho 0) * M₂ Δ)) 0 := by
    refine (((hcomp0.add (hcompQ.const_mul S)).sub (hρQ.const_mul S)).add
      (hρM₁.const_mul S)).congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ ?_)
    dsimp only [Q, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
    rw [meanFieldForcedRhs_def]
    ring
  have hzero :
      deriv M₀ (xOfRho 0) * χ + S * (deriv Q (xOfRho 0) * χ) - S * Q (xOfRho 0) +
        S * (M₁ (xOfRho 0) * M₂ Δ) = 0 :=
    hrhs.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hx_eq)
  rw [susceptibilityFormula_def, eq_div_iff hden]
  have hdivS : (1 / S) * deriv M₀ (xOfRho 0) * χ + deriv Q (xOfRho 0) * χ - Q (xOfRho 0) +
      M₁ (xOfRho 0) * M₂ Δ = 0 := by
    have hs : S⁻¹ * (deriv M₀ (xOfRho 0) * χ + S * (deriv Q (xOfRho 0) * χ) - S * Q (xOfRho 0) +
        S * (M₁ (xOfRho 0) * M₂ Δ)) = 0 := by rw [hzero, mul_zero]
    field_simp [hS] at hs ⊢; linarith
  simp only [Q] at hdivS; linarith

/-- Leading-order asymptotic of the susceptibility denominator along the unforced branch
$\mathcal{S} = \mathcal{S}_0(x)$ as $x \to 0^+$. -/
theorem susceptibility_denom_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ -deriv (fun y ↦ M₁ y * M₂ y) x -
        (1 / freeSteadyStateConnectivity M₀ M₁ M₂ x) * deriv M₀ x) ~[𝓝[>] 0]
      (fun x ↦ b₀ * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
        combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ *
        x ^ (secondOrderExponent Γ₁ pi₁ - 1)) := by
  have hbounds := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with
    ⟨hM₀, hQ, _, hdM₀, hdQ, _, _, ha₀, hb₀, _, hlead⟩
  rcases (hasHahnLeadingTerms_def ..).mp hM₀ with ⟨_, hΓ₁, _, hr₀⟩
  rcases (hasHahnLeadingTerms_def ..).mp hQ with ⟨_, hpi₁, _, hrQ⟩
  rcases (hasDerivHahnLeadingTerms_def ..).mp hdM₀ with ⟨_, hdr₀⟩
  rcases (hasDerivHahnLeadingTerms_def ..).mp hdQ with ⟨_, hdrQ⟩
  rw [secondOrderExponent_def]
  let Q : ℝ → ℝ := fun x ↦ M₁ x * M₂ x
  let P₀ : ℝ → ℝ := fun x ↦ a₀ * x ^ Γ₀ + a₁ * x ^ Γ₁
  let PQ : ℝ → ℝ := fun x ↦ b₀ * x ^ Γ₀ + b₁ * x ^ pi₁
  let dP₀ : ℝ → ℝ := fun x ↦ a₀ * Γ₀ * x ^ (Γ₀ - 1) + a₁ * Γ₁ * x ^ (Γ₁ - 1)
  let dPQ : ℝ → ℝ := fun x ↦ b₀ * Γ₀ * x ^ (Γ₀ - 1) + b₁ * pi₁ * x ^ (pi₁ - 1)
  let r₀ : ℝ → ℝ := fun x ↦ M₀ x - P₀ x
  let rQ : ℝ → ℝ := fun x ↦ Q x - PQ x
  let dr₀ : ℝ → ℝ := fun x ↦ deriv M₀ x - dP₀ x
  let drQ : ℝ → ℝ := fun x ↦ deriv Q x - dPQ x
  let m : ℝ := min Γ₁ pi₁
  have hm_lt_cross : Γ₀ + m - 1 < Γ₁ + pi₁ - 1 := by
    rcases le_total Γ₁ pi₁ with hle | hle
    · rw [show m = Γ₁ from min_eq_left hle]; linarith
    · rw [show m = pi₁ from min_eq_right hle]; linarith
  have hPQ_O : PQ =O[𝓝[>] 0] (fun x ↦ x ^ Γ₀) :=
    ((isBigO_refl (fun x : ℝ ↦ x ^ Γ₀) _).const_mul_left b₀).add
      ((isBigO_rpow_nhdsGT_zero hpi₁.le).const_mul_left b₁)
  have hdPQ_O : dPQ =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ - 1)) :=
    ((isBigO_refl (fun x : ℝ ↦ x ^ (Γ₀ - 1)) _).const_mul_left (b₀ * Γ₀)).add
      ((isBigO_rpow_nhdsGT_zero (by linarith : Γ₀ - 1 ≤ pi₁ - 1)).const_mul_left (b₁ * pi₁))
  have hdM₀_O : deriv M₀ =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ - 1)) := by
    have hdP₀_O : dP₀ =O[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ - 1)) :=
      ((isBigO_refl (fun x : ℝ ↦ x ^ (Γ₀ - 1)) _).const_mul_left (a₀ * Γ₀)).add
        ((isBigO_rpow_nhdsGT_zero (by linarith : Γ₀ - 1 ≤ Γ₁ - 1)).const_mul_left (a₁ * Γ₁))
    rw [show deriv M₀ = fun x ↦ dP₀ x + dr₀ x by ext x; simp [dr₀]]
    exact hdP₀_O.add (hdr₀.isBigO.trans (isBigO_rpow_nhdsGT_zero (by linarith : Γ₀ - 1 ≤ Γ₁ - 1)))
  have hM₀_O : M₀ =O[𝓝[>] 0] (fun x ↦ x ^ Γ₀) :=
    hM₀.isEquivalent_lead.isBigO.trans ((isBigO_refl _ _).const_mul_left a₀)
  have hrem1 := mul_rpow_isLittleO hPQ_O hdr₀
    (by linarith [min_le_left Γ₁ pi₁] : Γ₀ + m - 1 ≤ Γ₀ + (Γ₁ - 1))
  have hrem2 : (fun x ↦ rQ x * deriv M₀ x) =o[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ + m - 1)) := by
    rw [show (fun x ↦ rQ x * deriv M₀ x) = (fun x ↦ deriv M₀ x * rQ x) by ext x; ring]
    exact mul_rpow_isLittleO hdM₀_O hrQ (by linarith [min_le_right Γ₁ pi₁] :
      Γ₀ + m - 1 ≤ (Γ₀ - 1) + pi₁)
  have hrem3 := mul_rpow_isLittleO hdPQ_O hr₀
    (by linarith [min_le_left Γ₁ pi₁] : Γ₀ + m - 1 ≤ (Γ₀ - 1) + Γ₁)
  have hrem4 : (fun x ↦ drQ x * M₀ x) =o[𝓝[>] 0] (fun x ↦ x ^ (Γ₀ + m - 1)) := by
    rw [show (fun x ↦ drQ x * M₀ x) = (fun x ↦ M₀ x * drQ x) by ext x; ring]
    exact mul_rpow_isLittleO hM₀_O hdrQ (by linarith [min_le_right Γ₁ pi₁] :
      Γ₀ + m - 1 ≤ Γ₀ + (pi₁ - 1))
  have hcross : (fun x ↦ a₁ * b₁ * (Γ₁ - pi₁) * x ^ (Γ₁ + pi₁ - 1)) =o[𝓝[>] 0]
      (fun x ↦ x ^ (Γ₀ + m - 1)) :=
    (isLittleO_rpow_nhdsGT_zero hm_lt_cross).const_mul_left (a₁ * b₁ * (Γ₁ - pi₁))
  let C' : ℝ := combinedLeadCoeff ((a₁ / a₀) * (Γ₁ - Γ₀)) (Γ₀ + Γ₁ - 1)
    ((-b₁ / b₀) * (pi₁ - Γ₀)) (Γ₀ + pi₁ - 1)
  have hC'_eq : C' = (m - Γ₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ :=
    combinedLeadCoeff_deriv_identity (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ Γ₀
  have hC'_ne : C' ≠ 0 := by
    rw [hC'_eq]
    have hm_gt : Γ₀ < m := by simpa [m, secondOrderExponent_def] using hbounds.2.2.1
    exact mul_ne_zero (sub_pos.mpr hm_gt).ne' hlead.ne'
  have hlead2 := isEquivalent_combined_rpow (κ₁ := (a₁ / a₀) * (Γ₁ - Γ₀)) (α₁ := Γ₀ + Γ₁ - 1)
    (κ₂ := (-b₁ / b₀) * (pi₁ - Γ₀)) (α₂ := Γ₀ + pi₁ - 1)
    (isLittleO_zero _ _) (isLittleO_zero _ _) hC'_ne
  have hmin_eq : min (Γ₀ + Γ₁ - 1) (Γ₀ + pi₁ - 1) = Γ₀ + m - 1 := by
    rcases le_total Γ₁ pi₁ with hle | hle
    · rw [show m = Γ₁ from min_eq_left hle, min_eq_left (by linarith)]
    · rw [show m = pi₁ from min_eq_right hle, min_eq_right (by linarith)]
  have hlead_scaled :
      (fun x ↦ (a₀ * b₀) * (((a₁ / a₀) * (Γ₁ - Γ₀)) * x ^ (Γ₀ + Γ₁ - 1) +
        ((-b₁ / b₀) * (pi₁ - Γ₀)) * x ^ (Γ₀ + pi₁ - 1))) ~[𝓝[>] 0]
      (fun x ↦ (a₀ * b₀ * C') * x ^ (Γ₀ + m - 1)) := by
    have hm := (IsEquivalent.refl (u := fun _ ↦ a₀ * b₀)).mul hlead2
    refine (hm.congr_left ?_).congr_right ?_
    · filter_upwards with x; simp only [Pi.mul_apply]; ring
    · filter_upwards with x; simp only [Pi.mul_apply, hmin_eq]; ring
  have htot_rem := ((((hcross.add hrem1).add hrem2).sub hrem3).sub hrem4).const_mul_right
    (mul_ne_zero (mul_ne_zero ha₀.ne hb₀.ne') hC'_ne)
  have hwronskian :
      (fun x ↦ Q x * deriv M₀ x - deriv Q x * M₀ x) ~[𝓝[>] 0]
        (fun x ↦ (a₀ * b₀ * C') * x ^ (Γ₀ + m - 1)) := by
    refine (hlead_scaled.add_isLittleO htot_rem).congr_left ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hrpow : ∀ u v w : ℝ, u + v = w → x ^ u * x ^ v = x ^ w := fun u v w h ↦ by
      rw [← Real.rpow_add hx, h]
    have hpoly : PQ x * dP₀ x - dPQ x * P₀ x =
        (a₀ * b₀) * (((a₁ / a₀) * (Γ₁ - Γ₀)) * x ^ (Γ₀ + Γ₁ - 1) +
          ((-b₁ / b₀) * (pi₁ - Γ₀)) * x ^ (Γ₀ + pi₁ - 1)) +
        a₁ * b₁ * (Γ₁ - pi₁) * x ^ (Γ₁ + pi₁ - 1) := by
      dsimp only [P₀, PQ, dP₀, dPQ]
      calc (b₀ * x ^ Γ₀ + b₁ * x ^ pi₁) * (a₀ * Γ₀ * x ^ (Γ₀ - 1) + a₁ * Γ₁ * x ^ (Γ₁ - 1)) -
            (b₀ * Γ₀ * x ^ (Γ₀ - 1) + b₁ * pi₁ * x ^ (pi₁ - 1)) * (a₀ * x ^ Γ₀ + a₁ * x ^ Γ₁)
          = b₀ * a₁ * Γ₁ * (x ^ Γ₀ * x ^ (Γ₁ - 1)) - a₁ * b₀ * Γ₀ * (x ^ (Γ₀ - 1) * x ^ Γ₁) +
              b₁ * a₀ * Γ₀ * (x ^ pi₁ * x ^ (Γ₀ - 1)) - a₀ * b₁ * pi₁ * (x ^ (pi₁ - 1) * x ^ Γ₀) +
              a₁ * b₁ * Γ₁ * (x ^ pi₁ * x ^ (Γ₁ - 1)) -
              a₁ * b₁ * pi₁ * (x ^ (pi₁ - 1) * x ^ Γ₁) := by ring
        _ = _ := by
            rw [hrpow Γ₀ (Γ₁ - 1) (Γ₀ + Γ₁ - 1) (by ring),
              hrpow (Γ₀ - 1) Γ₁ (Γ₀ + Γ₁ - 1) (by ring),
              hrpow pi₁ (Γ₀ - 1) (Γ₀ + pi₁ - 1) (by ring),
              hrpow (pi₁ - 1) Γ₀ (Γ₀ + pi₁ - 1) (by ring),
              hrpow pi₁ (Γ₁ - 1) (Γ₁ + pi₁ - 1) (by ring),
              hrpow (pi₁ - 1) Γ₁ (Γ₁ + pi₁ - 1) (by ring)]
            field_simp [ha₀.ne, hb₀.ne']; ring
    have hdecomp : Q x * deriv M₀ x - deriv Q x * M₀ x =
        (PQ x * dP₀ x - dPQ x * P₀ x) + PQ x * dr₀ x + rQ x * deriv M₀ x -
          dPQ x * r₀ x - drQ x * M₀ x := by
      dsimp only [r₀, rQ, dr₀, drQ]; ring
    simp only [Pi.add_apply]
    rw [hdecomp, hpoly]; ring
  have hQ_ne : ∀ᶠ x in 𝓝[>] 0, Q x ≠ 0 := by
    filter_upwards [hQ.isEquivalent_lead.eventually_pos (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hb₀ (Real.rpow_pos_of_pos hx Γ₀))] with x hx
    exact hx.ne'
  have hM₀_ne : ∀ᶠ x in 𝓝[>] 0, M₀ x ≠ 0 := by
    filter_upwards [hsys.inactive_limit_and_drift.2.2] with x hx
    exact hx.ne
  refine ((hwronskian.div hM₀.isEquivalent_lead).congr_left ?_).congr_right ?_
  · filter_upwards [hQ_ne, hM₀_ne] with x hxQ hxM₀
    simp only [Pi.div_apply, Q]
    rw [freeSteadyStateConnectivity_def]
    field_simp [hxQ, hxM₀]; ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply]
    have hdiv_pow : x ^ (Γ₀ + m - 1) / x ^ Γ₀ = x ^ (m - 1) := by
      rw [← Real.rpow_sub hx, show Γ₀ + m - 1 - Γ₀ = m - 1 by ring]
    rw [hC'_eq, show (a₀ * b₀ * ((m - Γ₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) *
        x ^ (Γ₀ + m - 1)) / (a₀ * x ^ Γ₀) =
        ((a₀ * b₀ * ((m - Γ₀) * combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) / a₀) *
          (x ^ (Γ₀ + m - 1) / x ^ Γ₀) by ring, hdiv_pow]
    field_simp [ha₀.ne]; ring

/-- Susceptibility scaling along the unforced branch as $\bar{\mathbf{x}} \to 0^+$:
$\chi(\mathcal{S}_0(\bar{\mathbf{x}}), \bar{\mathbf{x}}) \sim
C \bar{\mathbf{x}}^{\Lambda_0 - m + 1}$. -/
theorem susceptibility_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    (fun x ↦ susceptibilityFormula M₀ M₁ M₂ (freeSteadyStateConnectivity M₀ M₁ M₂ x) Δ x)
      ~[𝓝[>] 0]
      (fun x ↦ ((c₀ * M₂ Δ) /
        (b₀ * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) *
        x ^ (Λ₀ - secondOrderExponent Γ₁ pi₁ + 1)) := by
  have hbounds := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with ⟨_, _, _, _, _, _, _, _, hb₀, _, hlead⟩
  have hden_ne : b₀ * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
      combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb₀.ne' (sub_pos.mpr hbounds.2.2.1).ne') hlead.ne'
  refine (((forced_denom_isEquivalent hsys).div
    (susceptibility_denom_asymptotic hsys)).congr_left ?_).congr_right ?_
  · filter_upwards with x; simp only [Pi.div_apply]; rw [susceptibilityFormula_def]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply]
    have hdiv_pow : x ^ Λ₀ / x ^ (secondOrderExponent Γ₁ pi₁ - 1) =
        x ^ (Λ₀ - secondOrderExponent Γ₁ pi₁ + 1) := by
      rw [← Real.rpow_sub hx]; ring_nf
    rw [← div_mul_div_comm, hdiv_pow]

/-- Susceptibility scaling law along any unforced branch $\bar{\mathbf{x}}(\mathcal{S}) \to 0^+$
as $\mathcal{S} \to \mathcal{S}_c^+$ (`ArticleExternal.tex` §3, Eq. ):
$\chi(\mathcal{S}) \sim C_\chi (\mathcal{S} - \mathcal{S}_c)^{-\gamma}$. -/
theorem susceptibility_curve_asymptotic {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ} {xOfS : ℝ → ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁)
    (hx_lim : Tendsto xOfS (𝓝[>] (criticalConnectivity a₀ b₀)) (𝓝[>] 0))
    (hx_eq : ∀ᶠ S in 𝓝[>] (criticalConnectivity a₀ b₀),
      freeSteadyStateConnectivity M₀ M₁ M₂ (xOfS S) = S) :
    (fun S ↦ susceptibilityFormula M₀ M₁ M₂ S Δ (xOfS S))
      ~[𝓝[>] (criticalConnectivity a₀ b₀)]
      (fun S ↦ ((c₀ * M₂ Δ) /
        (b₀ * (secondOrderExponent Γ₁ pi₁ - Γ₀) *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁)) *
        (criticalConnectivity a₀ b₀ *
          combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁) ^ gammaExp Γ₀ Γ₁ pi₁ Λ₀ *
        (S - criticalConnectivity a₀ b₀) ^ (-gammaExp Γ₀ Γ₁ pi₁ Λ₀)) := by
  have hbounds := hsys.basic_bounds
  rcases (isContinuousControlSystem_def ..).mp hsys with ⟨_, _, _, _, _, _, _, _, hb₀, _, hlead⟩
  let Sc := criticalConnectivity a₀ b₀
  let C₂ := combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁
  let cS := Sc * C₂
  let dχ := b₀ * (secondOrderExponent Γ₁ pi₁ - Γ₀) * C₂
  have hcS : 0 < cS := mul_pos hbounds.2.2.2.2 hlead
  have hx_pow := isEquivalent_rpow_of_pos_coeff (y := fun S ↦ S - Sc)
    (c := cS ^ (-betaExp Γ₀ Γ₁ pi₁)) (α := betaExp Γ₀ Γ₁ pi₁)
    (p := Λ₀ - secondOrderExponent Γ₁ pi₁ + 1)
    (Real.rpow_pos_of_pos hcS _) (by
      filter_upwards [self_mem_nhdsWithin] with S (hS : Sc < S)
      exact sub_pos.mpr hS)
    (free_order_param_curve_asymptotic hsys hx_lim hx_eq)
  have hcomp' :
      (fun S ↦ susceptibilityFormula M₀ M₁ M₂ S Δ (xOfS S)) ~[𝓝[>] Sc]
        (fun S ↦ ((c₀ * M₂ Δ) / dχ) * (xOfS S) ^ (Λ₀ - secondOrderExponent Γ₁ pi₁ + 1)) := by
    refine ((susceptibility_asymptotic hsys).comp_tendsto hx_lim).congr_left ?_
    filter_upwards [hx_eq] with S hS
    simp only [Function.comp_apply, hS]
  have hpow_scaled := (IsEquivalent.refl (u := fun _ ↦ (c₀ * M₂ Δ) / dχ)).mul hx_pow
  refine (hcomp'.trans hpow_scaled).congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with S (_hS : Sc < S)
  simp only [Pi.mul_apply]
  have hwid : betaExp Γ₀ Γ₁ pi₁ * (Λ₀ - secondOrderExponent Γ₁ pi₁ + 1) =
      -gammaExp Γ₀ Γ₁ pi₁ Λ₀ := by
    have hw := widom_identity Γ₀ Γ₁ pi₁ Λ₀
    rw [deltaExp_def] at hw; linarith
  rw [hwid, ← Real.rpow_mul hcS.le, show (-betaExp Γ₀ Γ₁ pi₁) *
    (Λ₀ - secondOrderExponent Γ₁ pi₁ + 1) = gammaExp Γ₀ Γ₁ pi₁ Λ₀ by linarith]
  dsimp only [dχ, cS, C₂, Sc]
  ring

end SusceptibilityAndGammaScaling

end

end Papers.arxiv_2208_03187
