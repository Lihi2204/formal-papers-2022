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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2208_03187.NetworkMeanField

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hahn Leading-Order Framework and Phase-Transition Trichotomies

This module formalizes the generalized power-series (Hahn / Puiseux) leading-order expansions
near $\bar{\mathbf{x}} \to 0^+$, derivative leading-order expansions, the continuous
phase-transition control system conditions, and the free and forced critical-threshold
trichotomies.

## Main declarations

* `Papers.arxiv_2208_03187.HasHahnLeadingTerms`: two-term generalized power-series expansion
  $f(x) = c_0 x^{\alpha_0} + c_1 x^{\alpha_1} + o(x^{\alpha_1})$ as $x \to 0^+$ with
  $0 \le \alpha_0 < \alpha_1$ and $c_0 \neq 0$ (including single-term power laws via $c_1 = 0$).
* `Papers.arxiv_2208_03187.HasDerivHahnLeadingTerms`: matching leading-order asymptotic
  expansion for the derivative $f'(x)$ as $x \to 0^+$.
* `Papers.arxiv_2208_03187.IsContinuousControlSystem`: conditions on $(M_0, M_1, M_2, \Delta)$
  ensuring a continuous phase transition at $\mathcal{S}_c = -a_0/b_0 > 0$ that is smoothed out
  by external forcing $\rho > 0$.
* `Papers.arxiv_2208_03187.free_limit_zero_of_gt`, `free_limit_atTop_of_lt`,
  `free_critical_threshold`: trichotomy for the unforced steady-state curve $\mathcal{S}_0(x)$.
* `Papers.arxiv_2208_03187.forced_limit_shifted_of_gt`, `forced_limit_shifted_of_eq`,
  `forced_eliminates_threshold_of_lt`: trichotomy for the controlled steady-state curve
  $\mathcal{S}(x, \rho)$ as $x \to 0^+$.

## Source correspondence

* `ArticleExternal.tex` (`arXiv:2208.03187v1`), Section 4 ("General derivation of the critical
  exponents"), Eq.  (with derivations in `supplementary.tex`, Section 4).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_03187

open Asymptotics Filter Topology

public section

section PowerAsymptotics

/-- On `𝓝[>] 0`, higher real powers are $o(\cdot)$ of lower real powers: $x^\beta = o(x^\alpha)$
whenever $\alpha < \beta$. -/
theorem isLittleO_rpow_nhdsGT_zero {α β : ℝ} (hαβ : α < β) :
    (fun x : ℝ ↦ x ^ β) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ α) := by
  have hsub : 0 < β - α := sub_pos.mpr hαβ
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (β - α)) 0 :=
      Real.continuousAt_rpow_const 0 (β - α) (Or.inr hsub.le)
    simpa [Real.zero_rpow hsub.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [← Real.rpow_sub hx]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) hzero
    exact absurd hzero (Real.rpow_pos_of_pos hx α).ne'

/-- On `𝓝[>] 0`, $x^\beta = O(x^\alpha)$ whenever $\alpha \le \beta$. -/
theorem isBigO_rpow_nhdsGT_zero {α β : ℝ} (hαβ : α ≤ β) :
    (fun x : ℝ ↦ x ^ β) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ α) := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_rpow_nhdsGT_zero hlt).isBigO

/-- Multiplying a `=o[𝓝[>] 0]` bound against $x^\beta$ by $x^\gamma$ shifts the exponent to
$x^{\beta + \gamma}$. -/
theorem isLittleO_mul_rpow_nhdsGT_zero {g : ℝ → ℝ} {β γ : ℝ}
    (hg : g =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ β)) :
    (fun x : ℝ ↦ g x * x ^ γ) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ (β + γ)) := by
  have hmul : (fun x : ℝ ↦ g x * x ^ γ) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ β * x ^ γ) :=
    hg.mul_isBigO (isBigO_refl _ _)
  refine hmul.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← Real.rpow_add hx]

/-- Combining two non-leading power terms $\kappa_1 x^{\alpha_1} + \kappa_2 x^{\alpha_2}$ near
$x \to 0^+$ extracts the minimum exponent $m = \min(\alpha_1, \alpha_2)$ with the exact combined
leading coefficient. -/
noncomputable def combinedLeadCoeff (κ₁ α₁ κ₂ α₂ : ℝ) : ℝ :=
  if α₁ < α₂ then κ₁ else if α₂ < α₁ then κ₂ else κ₁ + κ₂

lemma combinedLeadCoeff_def (κ₁ α₁ κ₂ α₂ : ℝ) :
    combinedLeadCoeff κ₁ α₁ κ₂ α₂ =
      if α₁ < α₂ then κ₁ else if α₂ < α₁ then κ₂ else κ₁ + κ₂ := by
  unfold combinedLeadCoeff; rfl

lemma combinedLeadCoeff_of_lt {κ₁ α₁ κ₂ α₂ : ℝ} (h : α₁ < α₂) :
    combinedLeadCoeff κ₁ α₁ κ₂ α₂ = κ₁ := by
  unfold combinedLeadCoeff
  simp [h]

lemma combinedLeadCoeff_of_gt {κ₁ α₁ κ₂ α₂ : ℝ} (h : α₂ < α₁) :
    combinedLeadCoeff κ₁ α₁ κ₂ α₂ = κ₂ := by
  unfold combinedLeadCoeff
  have hnot : ¬ α₁ < α₂ := not_lt.mpr h.le
  simp [hnot, h]

lemma combinedLeadCoeff_of_eq {κ₁ α₁ κ₂ α₂ : ℝ} (h : α₁ = α₂) :
    combinedLeadCoeff κ₁ α₁ κ₂ α₂ = κ₁ + κ₂ := by
  subst h
  unfold combinedLeadCoeff
  simp

/-- Asymptotic equivalence of $\kappa_1 x^{\alpha_1} + \kappa_2 x^{\alpha_2} + r_1(x) + r_2(x)$
with `combinedLeadCoeff κ₁ α₁ κ₂ α₂ * x ^ min α₁ α₂` as $x \to 0^+$. -/
theorem isEquivalent_combined_rpow {r₁ r₂ : ℝ → ℝ} {κ₁ α₁ κ₂ α₂ : ℝ}
    (hr₁ : r₁ =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ α₁))
    (hr₂ : r₂ =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ α₂))
    (hlead : combinedLeadCoeff κ₁ α₁ κ₂ α₂ ≠ 0) :
    (fun x : ℝ ↦ κ₁ * x ^ α₁ + κ₂ * x ^ α₂ + r₁ x + r₂ x) ~[𝓝[>] 0]
      (fun x : ℝ ↦ combinedLeadCoeff κ₁ α₁ κ₂ α₂ * x ^ min α₁ α₂) := by
  have hm1 : r₁ =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ min α₁ α₂) :=
    hr₁.trans_isBigO (isBigO_rpow_nhdsGT_zero (min_le_left α₁ α₂))
  have hm2 : r₂ =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ min α₁ α₂) :=
    hr₂.trans_isBigO (isBigO_rpow_nhdsGT_zero (min_le_right α₁ α₂))
  have hmain :
      (fun x : ℝ ↦ κ₁ * x ^ α₁ + κ₂ * x ^ α₂ -
        combinedLeadCoeff κ₁ α₁ κ₂ α₂ * x ^ min α₁ α₂) =o[𝓝[>] 0]
        (fun x : ℝ ↦ x ^ min α₁ α₂) := by
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · rw [combinedLeadCoeff_of_lt hlt, min_eq_left hlt.le]
      have hsub :
          (fun x : ℝ ↦ κ₁ * x ^ α₁ + κ₂ * x ^ α₂ - κ₁ * x ^ α₁) =
            (fun x : ℝ ↦ κ₂ * x ^ α₂) := by
        ext x; ring
      rw [hsub]
      exact (isLittleO_rpow_nhdsGT_zero hlt).const_mul_left κ₂
    · rw [combinedLeadCoeff_of_eq rfl, min_self]
      have hsub :
          (fun x : ℝ ↦ κ₁ * x ^ α₁ + κ₂ * x ^ α₁ - (κ₁ + κ₂) * x ^ α₁) = (fun _ ↦ 0) := by
        ext x; ring
      rw [hsub]
      exact isLittleO_zero _ _
    · rw [combinedLeadCoeff_of_gt hgt, min_eq_right hgt.le]
      have hsub :
          (fun x : ℝ ↦ κ₁ * x ^ α₁ + κ₂ * x ^ α₂ - κ₂ * x ^ α₂) =
            (fun x : ℝ ↦ κ₁ * x ^ α₁) := by
        ext x; ring
      rw [hsub]
      exact (isLittleO_rpow_nhdsGT_zero hgt).const_mul_left κ₁
  have htot :
      (fun x : ℝ ↦ (κ₁ * x ^ α₁ + κ₂ * x ^ α₂ + r₁ x + r₂ x) -
        combinedLeadCoeff κ₁ α₁ κ₂ α₂ * x ^ min α₁ α₂) =o[𝓝[>] 0]
        (fun x : ℝ ↦ x ^ min α₁ α₂) := by
    have heq :
        (fun x : ℝ ↦ (κ₁ * x ^ α₁ + κ₂ * x ^ α₂ + r₁ x + r₂ x) -
          combinedLeadCoeff κ₁ α₁ κ₂ α₂ * x ^ min α₁ α₂) =
          (fun x : ℝ ↦ (κ₁ * x ^ α₁ + κ₂ * x ^ α₂ -
            combinedLeadCoeff κ₁ α₁ κ₂ α₂ * x ^ min α₁ α₂) + r₁ x + r₂ x) := by
      ext x; ring
    rw [heq]
    exact (hmain.add hm1).add hm2
  exact (htot.const_mul_right hlead).isEquivalent

end PowerAsymptotics

section HahnExpansions

/-- Two-term generalized power-series (Hahn) expansion near $x \to 0^+$:
$f(x) = c_0 x^{\alpha_0} + c_1 x^{\alpha_1} + o(x^{\alpha_1})$ with $0 \le \alpha_0 < \alpha_1$
and $c_0 \neq 0$. Finite single-term expansions are represented with $c_1 = 0$ and arbitrary
$\alpha_1 > \alpha_0$. -/
def HasHahnLeadingTerms (f : ℝ → ℝ) (c₀ α₀ c₁ α₁ : ℝ) : Prop :=
  0 ≤ α₀ ∧ α₀ < α₁ ∧ c₀ ≠ 0 ∧
    (fun x ↦ f x - (c₀ * x ^ α₀ + c₁ * x ^ α₁)) =o[𝓝[>] 0] (fun x ↦ x ^ α₁)

/-- Matching derivative expansion near $x \to 0^+$:
$f'(x) = c_0 \alpha_0 x^{\alpha_0 - 1} + c_1 \alpha_1 x^{\alpha_1 - 1} + o(x^{\alpha_1 - 1})$
with $f$ differentiable on a right neighborhood of $0$. -/
def HasDerivHahnLeadingTerms (f : ℝ → ℝ) (c₀ α₀ c₁ α₁ : ℝ) : Prop :=
  (∀ᶠ x in 𝓝[>] 0, HasDerivAt f (deriv f x) x) ∧
    (fun x ↦ deriv f x - (c₀ * α₀ * x ^ (α₀ - 1) + c₁ * α₁ * x ^ (α₁ - 1))) =o[𝓝[>] 0]
      (fun x ↦ x ^ (α₁ - 1))

lemma hasHahnLeadingTerms_def (f : ℝ → ℝ) (c₀ α₀ c₁ α₁ : ℝ) :
    HasHahnLeadingTerms f c₀ α₀ c₁ α₁ ↔
      0 ≤ α₀ ∧ α₀ < α₁ ∧ c₀ ≠ 0 ∧
        (fun x ↦ f x - (c₀ * x ^ α₀ + c₁ * x ^ α₁)) =o[𝓝[>] 0] (fun x ↦ x ^ α₁) := by
  unfold HasHahnLeadingTerms; rfl

lemma hasDerivHahnLeadingTerms_def (f : ℝ → ℝ) (c₀ α₀ c₁ α₁ : ℝ) :
    HasDerivHahnLeadingTerms f c₀ α₀ c₁ α₁ ↔
      (∀ᶠ x in 𝓝[>] 0, HasDerivAt f (deriv f x) x) ∧
        (fun x ↦ deriv f x - (c₀ * α₀ * x ^ (α₀ - 1) + c₁ * α₁ * x ^ (α₁ - 1))) =o[𝓝[>] 0]
          (fun x ↦ x ^ (α₁ - 1)) := by
  unfold HasDerivHahnLeadingTerms; rfl

/-- Leading-order asymptotic equivalence $f(x) \sim c_0 x^{\alpha_0}$ as $x \to 0^+$ extracted
from a two-term Hahn expansion. -/
theorem HasHahnLeadingTerms.isEquivalent_lead {f : ℝ → ℝ} {c₀ α₀ c₁ α₁ : ℝ}
    (hf : HasHahnLeadingTerms f c₀ α₀ c₁ α₁) :
    f ~[𝓝[>] 0] (fun x ↦ c₀ * x ^ α₀) := by
  rcases (hasHahnLeadingTerms_def f c₀ α₀ c₁ α₁).mp hf with ⟨_, hα₁, hc₀, hrem⟩
  have hrem0 :
      (fun x ↦ f x - (c₀ * x ^ α₀ + c₁ * x ^ α₁)) =o[𝓝[>] 0] (fun x ↦ x ^ α₀) :=
    hrem.trans (isLittleO_rpow_nhdsGT_zero hα₁)
  have hterm1 : (fun x ↦ c₁ * x ^ α₁) =o[𝓝[>] 0] (fun x ↦ x ^ α₀) :=
    (isLittleO_rpow_nhdsGT_zero hα₁).const_mul_left c₁
  have hdiff : (fun x ↦ f x - c₀ * x ^ α₀) =o[𝓝[>] 0] (fun x ↦ x ^ α₀) := by
    have heq :
        (fun x ↦ f x - c₀ * x ^ α₀) =
          (fun x ↦ (f x - (c₀ * x ^ α₀ + c₁ * x ^ α₁)) + c₁ * x ^ α₁) := by
      ext x; ring
    rw [heq]
    exact hrem0.add hterm1
  exact (hdiff.const_mul_right hc₀).isEquivalent

/-- If $\alpha_0 > 0$, any function with `HasHahnLeadingTerms f c₀ α₀ c₁ α₁` tends to $0$ as
$x \to 0^+$. -/
theorem HasHahnLeadingTerms.tendsto_zero_of_pos {f : ℝ → ℝ} {c₀ α₀ c₁ α₁ : ℝ}
    (hf : HasHahnLeadingTerms f c₀ α₀ c₁ α₁) (hα₀ : 0 < α₀) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ c₀ * x ^ α₀) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ c₀ * x ^ α₀) 0 :=
      (Real.continuousAt_rpow_const 0 α₀ (Or.inr hα₀.le)).const_mul c₀
    simpa [Real.zero_rpow hα₀.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hf.isEquivalent_lead.symm.tendsto_nhds hpow

/-- If $\alpha_0 = 0$, any function with `HasHahnLeadingTerms f c₀ 0 c₁ α₁` tends to $c_0$ as
$x \to 0^+$. -/
theorem HasHahnLeadingTerms.tendsto_const_of_zero {f : ℝ → ℝ} {c₀ c₁ α₁ : ℝ}
    (hf : HasHahnLeadingTerms f c₀ 0 c₁ α₁) :
    Tendsto f (𝓝[>] 0) (𝓝 c₀) := by
  have hpow : Tendsto (fun x : ℝ ↦ c₀ * x ^ (0 : ℝ)) (𝓝[>] 0) (𝓝 c₀) := by
    simp
  exact hf.isEquivalent_lead.symm.tendsto_nhds hpow

/-- A single-term power law $f(x) = c_0 x^{\alpha_0}$ near $0^+$ admits a two-term Hahn expansion
with $c_1 = 0$ for every $\alpha_1 > \alpha_0$. -/
theorem HasHahnLeadingTerms.of_single_term {f : ℝ → ℝ} {c₀ α₀ α₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : α₀ < α₁) (hc₀ : c₀ ≠ 0)
    (hf : ∀ᶠ x in 𝓝[>] 0, f x = c₀ * x ^ α₀) :
    HasHahnLeadingTerms f c₀ α₀ 0 α₁ := by
  rw [hasHahnLeadingTerms_def]
  refine ⟨hα₀, hα₁, hc₀, ?_⟩
  have hzero : (fun x ↦ f x - (c₀ * x ^ α₀ + 0 * x ^ α₁)) =ᶠ[𝓝[>] 0] (fun _ ↦ 0) := by
    filter_upwards [hf] with x hx
    simp [hx]
  exact hzero.trans_isLittleO (isLittleO_zero _ _)

/-- A single-term power law $f(x) = c_0 x^{\alpha_0}$ on $(0, \varepsilon)$ has derivative
expansion with $c_1 = 0$ for every $\alpha_1 > \alpha_0$. -/
theorem HasDerivHahnLeadingTerms.of_single_term {f : ℝ → ℝ} {c₀ α₀ α₁ ε : ℝ}
    (hε : 0 < ε) (hf : ∀ x ∈ Set.Ioo 0 ε, f x = c₀ * x ^ α₀) :
    HasDerivHahnLeadingTerms f c₀ α₀ 0 α₁ := by
  rw [hasDerivHahnLeadingTerms_def]
  have hmem : Set.Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
  have hderiv : ∀ x ∈ Set.Ioo 0 ε, HasDerivAt f (c₀ * (α₀ * x ^ (α₀ - 1))) x := by
    intro x hx
    have hpow : HasDerivAt (fun y : ℝ ↦ c₀ * y ^ α₀) (c₀ * (α₀ * x ^ (α₀ - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx.1))).const_mul c₀
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hf y hy
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem] with x hx
    rw [(hderiv x hx).deriv]
    exact hderiv x hx
  · have hzero :
        (fun x ↦ deriv f x - (c₀ * α₀ * x ^ (α₀ - 1) + 0 * α₁ * x ^ (α₁ - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards [hmem] with x hx
      rw [(hderiv x hx).deriv]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)

end HahnExpansions

section TransitionClassification

/-- Free-system trichotomy, Case 1 (`ArticleExternal.tex` §4): when $\Gamma_0 > \Pi_0$,
$\mathcal{S}_0(\bar{\mathbf{x}}) \to 0$ as $\bar{\mathbf{x}} \to 0^+$, so no positive critical
threshold exists. -/
theorem free_limit_zero_of_gt {M₀ M₁ M₂ : ℝ → ℝ} {a₀ Γ₀ a₁ Γ₁ b₀ pi₀ b₁ pi₁ : ℝ}
    (hM₀ : HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁)
    (hQ : HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ pi₀ b₁ pi₁)
    (hgt : pi₀ < Γ₀) :
    Tendsto (freeSteadyStateConnectivity M₀ M₁ M₂) (𝓝[>] 0) (𝓝 0) := by
  have heq :
      freeSteadyStateConnectivity M₀ M₁ M₂ ~[𝓝[>] 0]
        (fun x ↦ (-a₀ / b₀) * x ^ (Γ₀ - pi₀)) := by
    rw [funext (freeSteadyStateConnectivity_def M₀ M₁ M₂)]
    have hdiv :
        (fun x ↦ -M₀ x / (M₁ x * M₂ x)) ~[𝓝[>] 0]
          (fun x ↦ -(a₀ * x ^ Γ₀) / (b₀ * x ^ pi₀)) :=
      hM₀.isEquivalent_lead.neg.div hQ.isEquivalent_lead
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hsub := Real.rpow_sub hx Γ₀ pi₀
    rcases (hasHahnLeadingTerms_def _ b₀ pi₀ b₁ pi₁).mp hQ with ⟨_, _, hb₀, _⟩
    have hxpi : x ^ pi₀ ≠ 0 := (Real.rpow_pos_of_pos hx pi₀).ne'
    rw [hsub]
    field_simp [hb₀, hxpi]
  have hsub_pos : 0 < Γ₀ - pi₀ := sub_pos.mpr hgt
  have hlim : Tendsto (fun x : ℝ ↦ (-a₀ / b₀) * x ^ (Γ₀ - pi₀)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (-a₀ / b₀) * x ^ (Γ₀ - pi₀)) 0 :=
      (Real.continuousAt_rpow_const 0 (Γ₀ - pi₀) (Or.inr hsub_pos.le)).const_mul (-a₀ / b₀)
    simpa [Real.zero_rpow hsub_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact heq.symm.tendsto_nhds hlim

/-- Free-system trichotomy, Case 2 (`ArticleExternal.tex` §4): when $\Gamma_0 < \Pi_0$ with
$a_0 < 0 < b_0$, $\mathcal{S}_0(\bar{\mathbf{x}}) \to +\infty$ as $\bar{\mathbf{x}} \to 0^+$, so no
continuous phase transition occurs at a finite threshold. -/
theorem free_limit_atTop_of_lt {M₀ M₁ M₂ : ℝ → ℝ} {a₀ Γ₀ a₁ Γ₁ b₀ pi₀ b₁ pi₁ : ℝ}
    (hM₀ : HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁)
    (hQ : HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ pi₀ b₁ pi₁)
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀) (hlt : Γ₀ < pi₀) :
    Tendsto (freeSteadyStateConnectivity M₀ M₁ M₂) (𝓝[>] 0) atTop := by
  have heq :
      freeSteadyStateConnectivity M₀ M₁ M₂ ~[𝓝[>] 0]
        (fun x ↦ (-a₀ / b₀) * x ^ (Γ₀ - pi₀)) := by
    rw [funext (freeSteadyStateConnectivity_def M₀ M₁ M₂)]
    have hdiv :
        (fun x ↦ -M₀ x / (M₁ x * M₂ x)) ~[𝓝[>] 0]
          (fun x ↦ -(a₀ * x ^ Γ₀) / (b₀ * x ^ pi₀)) :=
      hM₀.isEquivalent_lead.neg.div hQ.isEquivalent_lead
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hsub := Real.rpow_sub hx Γ₀ pi₀
    have hxpi : x ^ pi₀ ≠ 0 := (Real.rpow_pos_of_pos hx pi₀).ne'
    rw [hsub]
    field_simp [hb₀.ne', hxpi]
  have hc : 0 < -a₀ / b₀ := div_pos (neg_pos.mpr ha₀) hb₀
  have hneg : Γ₀ - pi₀ < 0 := sub_neg.mpr hlt
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (Γ₀ - pi₀)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hneg
  exact heq.symm.tendsto_atTop (Tendsto.const_mul_atTop hc hpow)

/-- Free-system trichotomy, Case 3 (`ArticleExternal.tex` §4): when $\Gamma_0 = \Pi_0$,
$\mathcal{S}_0(\bar{\mathbf{x}}) \to \mathcal{S}_c = -a_0 / b_0$ as $\bar{\mathbf{x}} \to 0^+$. -/
theorem free_critical_threshold {M₀ M₁ M₂ : ℝ → ℝ} {a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ : ℝ}
    (hM₀ : HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁)
    (hQ : HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁) :
    Tendsto (freeSteadyStateConnectivity M₀ M₁ M₂) (𝓝[>] 0) (𝓝 (-a₀ / b₀)) := by
  rcases (hasHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hM₀ with ⟨_, _, ha₀, _⟩
  rcases (hasHahnLeadingTerms_def _ b₀ Γ₀ b₁ pi₁).mp hQ with ⟨_, _, hb₀, _⟩
  have heq :
      freeSteadyStateConnectivity M₀ M₁ M₂ ~[𝓝[>] 0] (fun _ ↦ -a₀ / b₀) := by
    rw [funext (freeSteadyStateConnectivity_def M₀ M₁ M₂)]
    have hdiv :
        (fun x ↦ -M₀ x / (M₁ x * M₂ x)) ~[𝓝[>] 0]
          (fun x ↦ -(a₀ * x ^ Γ₀) / (b₀ * x ^ Γ₀)) :=
      hM₀.isEquivalent_lead.neg.div hQ.isEquivalent_lead
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hxΓ : x ^ Γ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Γ₀).ne'
    field_simp [hb₀, hxΓ]
  have hne : -a₀ / b₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha₀) hb₀
  exact (Asymptotics.isEquivalent_const_iff_tendsto hne).mp heq

/-- Forced-system trichotomy, Case 1 (`ArticleExternal.tex` §4): if $\Lambda_0 > \Gamma_0$ and
$0 < \rho < 1$, forcing does not eliminate the phase transition; the critical threshold merely
shifts to $-a_0 / ((1 - \rho) b_0)$. -/
theorem forced_limit_shifted_of_gt {M₀ M₁ M₂ : ℝ → ℝ} {a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ ρ Δ : ℝ}
    (hM₀ : HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁)
    (hQ : HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁)
    (hM₁ : HasHahnLeadingTerms M₁ c₀ Λ₀ c₁ Λ₁)
    (hgt : Γ₀ < Λ₀) (hρ₁ : ρ < 1) :
    Tendsto (steadyStateConnectivity M₀ M₁ M₂ ρ Δ) (𝓝[>] 0)
      (𝓝 (-a₀ / ((1 - ρ) * b₀))) := by
  rcases (hasHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hM₀ with ⟨_, _, ha₀, _⟩
  rcases (hasHahnLeadingTerms_def _ b₀ Γ₀ b₁ pi₁).mp hQ with ⟨_, _, hb₀, _⟩
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ₁.ne'
  have hden_lead : (1 - ρ) * b₀ ≠ 0 := mul_ne_zero h1ρ hb₀
  have hden :
      (fun x ↦ (1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) ~[𝓝[>] 0]
        (fun x ↦ (1 - ρ) * b₀ * x ^ Γ₀) := by
    have hmain :
        (fun x ↦ (1 - ρ) * (M₁ x * M₂ x)) ~[𝓝[>] 0] (fun x ↦ (1 - ρ) * (b₀ * x ^ Γ₀)) :=
      (IsEquivalent.refl (u := fun _ ↦ 1 - ρ)).mul hQ.isEquivalent_lead
    have hsub :
        (fun x ↦ ρ * M₁ x * M₂ Δ) =o[𝓝[>] 0] (fun x ↦ (1 - ρ) * b₀ * x ^ Γ₀) := by
      have hM₁_o : M₁ =o[𝓝[>] 0] (fun x ↦ x ^ Γ₀) :=
        hM₁.isEquivalent_lead.trans_isLittleO
          ((isLittleO_rpow_nhdsGT_zero hgt).const_mul_left c₀)
      have hmul : (fun x ↦ (ρ * M₂ Δ) * M₁ x) =o[𝓝[>] 0] (fun x ↦ x ^ Γ₀) :=
        hM₁_o.const_mul_left (ρ * M₂ Δ)
      refine (hmul.const_mul_right hden_lead).congr' ?_ EventuallyEq.rfl
      filter_upwards with x
      ring
    have hmain' :
        (fun x ↦ (1 - ρ) * M₁ x * M₂ x) ~[𝓝[>] 0] (fun x ↦ (1 - ρ) * b₀ * x ^ Γ₀) := by
      refine hmain.congr' ?_ ?_
      · filter_upwards with x; simp only [Pi.sub_apply]; ring
      · filter_upwards with x; ring
    exact hmain'.add_isLittleO hsub
  have hquot :
      steadyStateConnectivity M₀ M₁ M₂ ρ Δ ~[𝓝[>] 0]
        (fun _ ↦ -a₀ / ((1 - ρ) * b₀)) := by
    rw [funext (steadyStateConnectivity_def M₀ M₁ M₂ ρ Δ)]
    have hdiv := hM₀.isEquivalent_lead.neg.div hden
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hxΓ : x ^ Γ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Γ₀).ne'
    simp only [Pi.div_apply]
    field_simp [hden_lead, hxΓ]
  have hne : -a₀ / ((1 - ρ) * b₀) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha₀) hden_lead
  exact (Asymptotics.isEquivalent_const_iff_tendsto hne).mp hquot

/-- Forced-system trichotomy, Case 2 (`ArticleExternal.tex` §4): if $\Lambda_0 = \Gamma_0$ and
$(1 - \rho) b_0 + \rho c_0 M_2(\Delta) \neq 0$, forcing shifts the critical threshold to
$-a_0 / ((1 - \rho) b_0 + \rho c_0 M_2(\Delta))$. -/
theorem forced_limit_shifted_of_eq {M₀ M₁ M₂ : ℝ → ℝ} {a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ c₁ Λ₁ ρ Δ : ℝ}
    (hM₀ : HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁)
    (hQ : HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁)
    (hM₁ : HasHahnLeadingTerms M₁ c₀ Γ₀ c₁ Λ₁)
    (hden_ne : (1 - ρ) * b₀ + ρ * c₀ * M₂ Δ ≠ 0) :
    Tendsto (steadyStateConnectivity M₀ M₁ M₂ ρ Δ) (𝓝[>] 0)
      (𝓝 (-a₀ / ((1 - ρ) * b₀ + ρ * c₀ * M₂ Δ))) := by
  rcases (hasHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hM₀ with ⟨_, _, ha₀, _⟩
  have hQ_o : (fun x ↦ M₁ x * M₂ x - b₀ * x ^ Γ₀) =o[𝓝[>] 0] (fun x ↦ x ^ Γ₀) :=
    hQ.isEquivalent_lead.isLittleO.trans_isBigO (isBigO_const_mul_self b₀ _ _)
  have hM₁_o : (fun x ↦ M₁ x - c₀ * x ^ Γ₀) =o[𝓝[>] 0] (fun x ↦ x ^ Γ₀) :=
    hM₁.isEquivalent_lead.isLittleO.trans_isBigO (isBigO_const_mul_self c₀ _ _)
  have hden :
      (fun x ↦ (1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) ~[𝓝[>] 0]
        (fun x ↦ ((1 - ρ) * b₀ + ρ * c₀ * M₂ Δ) * x ^ Γ₀) := by
    have hcomb :
        (fun x ↦ ((1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) -
          ((1 - ρ) * b₀ + ρ * c₀ * M₂ Δ) * x ^ Γ₀) =o[𝓝[>] 0] (fun x ↦ x ^ Γ₀) := by
      have heq :
          (fun x ↦ ((1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) -
            ((1 - ρ) * b₀ + ρ * c₀ * M₂ Δ) * x ^ Γ₀) =
            (fun x ↦ (1 - ρ) * (M₁ x * M₂ x - b₀ * x ^ Γ₀) +
              (ρ * M₂ Δ) * (M₁ x - c₀ * x ^ Γ₀)) := by
        ext x; ring
      rw [heq]
      exact (hQ_o.const_mul_left (1 - ρ)).add (hM₁_o.const_mul_left (ρ * M₂ Δ))
    exact (hcomb.const_mul_right hden_ne).isEquivalent
  have hquot :
      steadyStateConnectivity M₀ M₁ M₂ ρ Δ ~[𝓝[>] 0]
        (fun _ ↦ -a₀ / ((1 - ρ) * b₀ + ρ * c₀ * M₂ Δ)) := by
    rw [funext (steadyStateConnectivity_def M₀ M₁ M₂ ρ Δ)]
    have hdiv := hM₀.isEquivalent_lead.neg.div hden
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hxΓ : x ^ Γ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Γ₀).ne'
    simp only [Pi.div_apply]
    field_simp [hden_ne, hxΓ]
  have hne : -a₀ / ((1 - ρ) * b₀ + ρ * c₀ * M₂ Δ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr ha₀) hden_ne
  exact (Asymptotics.isEquivalent_const_iff_tendsto hne).mp hquot

/-- Forced-system trichotomy, Case 3 (`ArticleExternal.tex` §4): when $\Lambda_0 < \Gamma_0$ and
$\rho > 0$ with $c_0 M_2(\Delta) > 0$,
$\mathcal{S}(\bar{\mathbf{x}}, \rho) \sim \frac{-a_0}{\rho c_0 M_2(\Delta)}
\bar{\mathbf{x}}^{\Gamma_0 - \Lambda_0} \to 0^+$ as $\bar{\mathbf{x}} \to 0^+$, smoothing out
and eliminating the phase transition like an external field. -/
theorem forced_eliminates_threshold_of_lt {M₀ M₁ M₂ : ℝ → ℝ}
    {a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ ρ Δ : ℝ}
    (hM₀ : HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁)
    (hQ : HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁)
    (hM₁ : HasHahnLeadingTerms M₁ c₀ Λ₀ c₁ Λ₁)
    (hlt : Λ₀ < Γ₀) (hρ : 0 < ρ) (hcM : 0 < c₀ * M₂ Δ) :
    steadyStateConnectivity M₀ M₁ M₂ ρ Δ ~[𝓝[>] 0]
        (fun x ↦ (-a₀ / (ρ * c₀ * M₂ Δ)) * x ^ (Γ₀ - Λ₀)) ∧
      Tendsto (steadyStateConnectivity M₀ M₁ M₂ ρ Δ) (𝓝[>] 0) (𝓝 0) := by
  have hden_pos : 0 < ρ * (c₀ * M₂ Δ) := mul_pos hρ hcM
  have hden_ne : ρ * c₀ * M₂ Δ ≠ 0 := by linarith
  have hden :
      (fun x ↦ (1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) ~[𝓝[>] 0]
        (fun x ↦ ρ * c₀ * M₂ Δ * x ^ Λ₀) := by
    have hmain :
        (fun x ↦ ρ * M₁ x * M₂ Δ) ~[𝓝[>] 0] (fun x ↦ ρ * c₀ * M₂ Δ * x ^ Λ₀) := by
      have hm := (IsEquivalent.refl (u := fun _ ↦ ρ * M₂ Δ)).mul hM₁.isEquivalent_lead
      refine hm.congr' ?_ ?_ <;>
        (filter_upwards with x; simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hsub :
        (fun x ↦ (1 - ρ) * M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ ρ * c₀ * M₂ Δ * x ^ Λ₀) := by
      have hQo : (fun x ↦ M₁ x * M₂ x) =o[𝓝[>] 0] (fun x ↦ x ^ Λ₀) :=
        hQ.isEquivalent_lead.trans_isLittleO
          ((isLittleO_rpow_nhdsGT_zero hlt).const_mul_left b₀)
      have hmul : (fun x ↦ (1 - ρ) * (M₁ x * M₂ x)) =o[𝓝[>] 0] (fun x ↦ x ^ Λ₀) :=
        hQo.const_mul_left (1 - ρ)
      refine (hmul.const_mul_right hden_ne).congr' ?_ EventuallyEq.rfl
      filter_upwards with x
      ring
    exact hsub.add_isEquivalent hmain
  have hquot :
      steadyStateConnectivity M₀ M₁ M₂ ρ Δ ~[𝓝[>] 0]
        (fun x ↦ (-a₀ / (ρ * c₀ * M₂ Δ)) * x ^ (Γ₀ - Λ₀)) := by
    rw [funext (steadyStateConnectivity_def M₀ M₁ M₂ ρ Δ)]
    have hdiv := hM₀.isEquivalent_lead.neg.div hden
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hsub := Real.rpow_sub hx Γ₀ Λ₀
    have hxΛ : x ^ Λ₀ ≠ 0 := (Real.rpow_pos_of_pos hx Λ₀).ne'
    simp only [Pi.div_apply]
    rw [hsub]
    field_simp [hden_ne, hxΛ]
  refine ⟨hquot, ?_⟩
  have hsub_pos : 0 < Γ₀ - Λ₀ := sub_pos.mpr hlt
  have hlim :
      Tendsto (fun x : ℝ ↦ (-a₀ / (ρ * c₀ * M₂ Δ)) * x ^ (Γ₀ - Λ₀)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (-a₀ / (ρ * c₀ * M₂ Δ)) * x ^ (Γ₀ - Λ₀)) 0 :=
      (Real.continuousAt_rpow_const 0 (Γ₀ - Λ₀) (Or.inr hsub_pos.le)).const_mul _
    simpa [Real.zero_rpow hsub_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hquot.symm.tendsto_nhds hlim

end TransitionClassification

section ContinuousControlSystem

/-- Standing hypotheses of `ArticleExternal.tex` §4 (Eq. ) characterizing a
dynamical system $(M_0, M_1, M_2)$ with external forcing level $\Delta$ that undergoes a continuous
supercritical phase transition smoothed by external control:
* $M_0(x) = a_0 x^{\Gamma_0} + a_1 x^{\Gamma_1} + o(x^{\Gamma_1})$ with $a_0 < 0$;
* $M_1(x) M_2(x) = b_0 x^{\Gamma_0} + b_1 x^{\Pi_1} + o(x^{\Pi_1})$ with $b_0 > 0$ (so
  $\Pi_0 = \Gamma_0$ and $\mathcal{S}_c = -a_0 / b_0 > 0$);
* $M_1(x) = c_0 x^{\Lambda_0} + c_1 x^{\Lambda_1} + o(x^{\Lambda_1})$ with
  $0 \le \Lambda_0 < \Gamma_0$ and $c_0 M_2(\Delta) > 0$;
* Supercritical positivity of the next-order combined coefficient
  `combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) Π₁ > 0` (excluding singular second-order
  cancellation). -/
def IsContinuousControlSystem (M₀ M₁ M₂ : ℝ → ℝ) (Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ) :
    Prop :=
  HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁ ∧
    HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁ ∧
    HasHahnLeadingTerms M₁ c₀ Λ₀ c₁ Λ₁ ∧
    HasDerivHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁ ∧
    HasDerivHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁ ∧
    HasDerivHahnLeadingTerms M₁ c₀ Λ₀ c₁ Λ₁ ∧
    Λ₀ < Γ₀ ∧
    a₀ < 0 ∧
    0 < b₀ ∧
    0 < c₀ * M₂ Δ ∧
    0 < combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁

lemma isContinuousControlSystem_def
    (M₀ M₁ M₂ : ℝ → ℝ) (Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ) :
    IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ ↔
      HasHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁ ∧
        HasHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁ ∧
        HasHahnLeadingTerms M₁ c₀ Λ₀ c₁ Λ₁ ∧
        HasDerivHahnLeadingTerms M₀ a₀ Γ₀ a₁ Γ₁ ∧
        HasDerivHahnLeadingTerms (fun x ↦ M₁ x * M₂ x) b₀ Γ₀ b₁ pi₁ ∧
        HasDerivHahnLeadingTerms M₁ c₀ Λ₀ c₁ Λ₁ ∧
        Λ₀ < Γ₀ ∧
        a₀ < 0 ∧
        0 < b₀ ∧
        0 < c₀ * M₂ Δ ∧
        0 < combinedLeadCoeff (a₁ / a₀) Γ₁ (-b₁ / b₀) pi₁ := by
  unfold IsContinuousControlSystem; rfl

/-- Critical connectivity $\mathcal{S}_c = -a_0 / b_0$ of a continuous phase transition. -/
noncomputable def criticalConnectivity (a₀ b₀ : ℝ) : ℝ :=
  -a₀ / b₀

/-- Effective second-order exponent $m = \min\{\Gamma_1, \Pi_1\}$ (`ArticleExternal.tex` §4).
For single-term $M_0$ ($a_1 = 0$), choosing any $\Gamma_1 > \Pi_1$ yields $m = \Pi_1$, and
conversely for single-term $M_1 M_2$ ($b_1 = 0$). -/
noncomputable def secondOrderExponent (Γ₁ pi₁ : ℝ) : ℝ :=
  min Γ₁ pi₁

lemma criticalConnectivity_def (a₀ b₀ : ℝ) :
    criticalConnectivity a₀ b₀ = -a₀ / b₀ := by
  unfold criticalConnectivity; rfl

lemma secondOrderExponent_def (Γ₁ pi₁ : ℝ) :
    secondOrderExponent Γ₁ pi₁ = min Γ₁ pi₁ := by
  unfold secondOrderExponent; rfl

/-- In any `IsContinuousControlSystem`, $\Gamma_0 > 0$, $\mathcal{S}_c > 0$, and $m > \Gamma_0$. -/
theorem IsContinuousControlSystem.basic_bounds {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    0 ≤ Λ₀ ∧ 0 < Γ₀ ∧ Γ₀ < secondOrderExponent Γ₁ pi₁ ∧
      Λ₀ < secondOrderExponent Γ₁ pi₁ ∧ 0 < criticalConnectivity a₀ b₀ := by
  rcases hsys with ⟨hM₀, hQ, hM₁, _, _, _, hΛΓ, ha₀, hb₀, _, _⟩
  rcases (hasHahnLeadingTerms_def M₀ a₀ Γ₀ a₁ Γ₁).mp hM₀ with ⟨_, hΓ₁, _, _⟩
  rcases (hasHahnLeadingTerms_def _ b₀ Γ₀ b₁ pi₁).mp hQ with ⟨_, hpi₁, _, _⟩
  rcases (hasHahnLeadingTerms_def M₁ c₀ Λ₀ c₁ Λ₁).mp hM₁ with ⟨hΛ₀, _, _, _⟩
  have hΓ₀ : 0 < Γ₀ := lt_of_le_of_lt hΛ₀ hΛΓ
  have hm : Γ₀ < secondOrderExponent Γ₁ pi₁ := by
    rw [secondOrderExponent_def]
    exact lt_min hΓ₁ hpi₁
  refine ⟨hΛ₀, hΓ₀, hm, lt_trans hΛΓ hm, ?_⟩
  rw [criticalConnectivity_def]
  exact div_pos (neg_pos.mpr ha₀) hb₀

/-- In any `IsContinuousControlSystem`, the inactive state $\bar{\mathbf{x}} = 0$ satisfies
$M_0(x) \to 0$ and $M_1(x) M_2(x) \to 0$ as $x \to 0^+$, and the free system has negative drift
$M_0(x) < 0$ for small $x > 0$ at $\mathcal{S} = 0$ (`ArticleExternal.tex` §4). -/
theorem IsContinuousControlSystem.inactive_limit_and_drift {M₀ M₁ M₂ : ℝ → ℝ}
    {Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁ : ℝ}
    (hsys : IsContinuousControlSystem M₀ M₁ M₂ Δ a₀ Γ₀ a₁ Γ₁ b₀ b₁ pi₁ c₀ Λ₀ c₁ Λ₁) :
    Tendsto M₀ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x ↦ M₁ x * M₂ x) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ x in 𝓝[>] 0, M₀ x < 0) := by
  have hbounds := hsys.basic_bounds
  rcases hsys with ⟨hM₀, hQ, _, _, _, _, _, ha₀, _, _, _⟩
  refine ⟨hM₀.tendsto_zero_of_pos hbounds.2.1, hQ.tendsto_zero_of_pos hbounds.2.1, ?_⟩
  refine hM₀.isEquivalent_lead.eventually_neg ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact mul_neg_of_neg_of_pos ha₀ (Real.rpow_pos_of_pos hx Γ₀)

end ContinuousControlSystem

end

end Papers.arxiv_2208_03187
