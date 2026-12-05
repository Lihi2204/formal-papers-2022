module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2207_10583.CorrelatedAnd

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Copula Structure of `corrAnd`, Monotonicity, and Partial-Derivative Erratum

Formalizes Section 2 of Miralles-Dolz, Gray, Patelli, and Ferson (arXiv:2207.10583):
* Monotonicity of `corrAnd ρ u v` in `ρ` (`corrAnd_mono_rho`), `u` (`corrAnd_mono_left`), and `v`
  (`corrAnd_mono_right`).
* Exact partial derivative of `corrAnd` (`corrPartialDeriv`) and **Erratum 1**
  (`paperPartialDeriv_discrepancy` at `samplepaper.tex:204-210`): the paper's displayed branches
  `0` for `ρ ≤ ρ̲` and `1` for `ρ ≥ ρ̄` disagree with the true partial derivatives `1_{u+v>1}` and
  `1_{u<v}` and violate monotonicity in `v`.
* Proof that `corrAnd ρ` is 2-increasing for every `ρ ∈ [-1, 1]`, yielding the bundled
  `ProbabilityTheory.Copula` family `corrCopula ρ hρ`, its completeness (`W = C_{-1}`, `Π = C_0`,
  `M = C_1`), symmetry, survival invariance, concordance monotonicity, and a Lipschitz/integral
  Durante–Jaworski copula characterization.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2207_10583

/-! ### 1. Monotonicity in `ρ` and Finite-Exception Mean Value Lemma -/

/-- Concordance monotonicity in `ρ`: if `ρ₁ ≤ ρ₂`, then `corrAnd ρ₁ u v ≤ corrAnd ρ₂ u v` for all
`u, v : ℝ` (Section 3, Fig. 1). -/
theorem corrAnd_mono_rho {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (u v : ℝ) :
    corrAnd ρ₁ u v ≤ corrAnd ρ₂ u v := by
  simp only [corrAnd_def, lucasModel_def]
  have hluc : u * v + ρ₁ * √(u * (1 - u) * v * (1 - v)) ≤
      u * v + ρ₂ * √(u * (1 - u) * v * (1 - v)) := by
    gcongr
  exact max_le_max le_rfl (min_le_min le_rfl hluc)

private lemma le_of_continuousOn_Icc_of_deriv_nonneg_compl_finset
    {g : ℝ → ℝ} (F : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ F → ∃ d, 0 ≤ d ∧ HasDerivAt g d x) →
      g a ≤ g b := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro a b hab hg hderiv
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := by
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, _, hd⟩ := hderiv x hx (by simp)
      exact hd.differentiableAt.differentiableWithinAt
    have hnonneg : ∀ x ∈ interior (Set.Icc a b), 0 ≤ deriv g x := by
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, hd0, hd⟩ := hderiv x hx (by simp)
      rwa [hd.deriv]
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hg hdiff hnonneg
      (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
  | @insert c s _ ih =>
    intro a b hab hg hderiv
    by_cases hcab : c ∈ Set.Ioo a b
    · have hac : g a ≤ g c := by
        refine ih hcab.1.le (hg.mono (Set.Icc_subset_Icc_right hcab.2.le)) fun x hx hxs ↦ ?_
        exact hderiv x ⟨hx.1, lt_trans hx.2 hcab.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_lt hx.2, hxs⟩)
      have hcb : g c ≤ g b := by
        refine ih hcab.2.le (hg.mono (Set.Icc_subset_Icc_left hcab.1.le)) fun x hx hxs ↦ ?_
        exact hderiv x ⟨lt_trans hcab.1 hx.1, hx.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_gt hx.1, hxs⟩)
      exact le_trans hac hcb
    · refine ih hab hg fun x hx hxs ↦ ?_
      exact hderiv x hx
        (by simp only [Finset.mem_insert, not_or]; exact ⟨fun h ↦ hcab (h ▸ hx), hxs⟩)

/-! ### 2. Displayed vs. Repaired Partial Derivatives (`samplepaper.tex:204-210`) -/

/-- Paper's displayed partial derivative formula (`samplepaper.tex:204-210`). Contains errors in
the clamped branches (`0` and `1` instead of `if 1 < u + v then 1 else 0` and
`if u < v then 1 else 0`). -/
def paperPartialDeriv (ρ u v : ℝ) : ℝ :=
  if ρ ≤ corrLower u v then 0
  else if corrUpper u v ≤ ρ then 1
  else v + ρ * (v * (1 - u) * (1 - v) - u * v * (1 - v)) /
    (2 * √(u * v * (1 - u) * (1 - v)))

/-- Definitional unfolding of `paperPartialDeriv`. -/
theorem paperPartialDeriv_def (ρ u v : ℝ) :
    paperPartialDeriv ρ u v =
      if ρ ≤ corrLower u v then 0
      else if corrUpper u v ≤ ρ then 1
      else v + ρ * (v * (1 - u) * (1 - v) - u * v * (1 - v)) /
        (2 * √(u * v * (1 - u) * (1 - v))) := by rfl

/-- Repaired partial derivative `∂C_ρ(u, v) / ∂u` on `(0, 1)²` away from clamping and
diagonal boundaries. -/
def corrPartialDeriv (ρ u v : ℝ) : ℝ :=
  if ρ ≤ corrLower u v then (if 1 < u + v then 1 else 0)
  else if corrUpper u v ≤ ρ then (if u < v then 1 else 0)
  else v + ρ * (1 - 2 * u) * √(v * (1 - v)) / (2 * √(u * (1 - u)))

/-- Definitional unfolding of `corrPartialDeriv`. -/
theorem corrPartialDeriv_def (ρ u v : ℝ) :
    corrPartialDeriv ρ u v =
      if ρ ≤ corrLower u v then (if 1 < u + v then 1 else 0)
      else if corrUpper u v ≤ ρ then (if u < v then 1 else 0)
      else v + ρ * (1 - 2 * u) * √(v * (1 - v)) / (2 * √(u * (1 - u))) := by rfl

/-- Algebraic equivalence between the paper's middle branch (`samplepaper.tex:208`) and the
simplified middle expression of `corrPartialDeriv`. -/
theorem paperMiddleBranch_eq {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : ℝ) :
    v + ρ * (v * (1 - u) * (1 - v) - u * v * (1 - v)) /
      (2 * √(u * v * (1 - u) * (1 - v))) =
    v + ρ * (1 - 2 * u) * √(v * (1 - v)) / (2 * √(u * (1 - u))) := by
  have hu0 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hv0 : 0 < v * (1 - v) := mul_pos hv.1 (sub_pos.mpr hv.2)
  have hsu : 0 < √(u * (1 - u)) := Real.sqrt_pos.mpr hu0
  have hsv : 0 < √(v * (1 - v)) := Real.sqrt_pos.mpr hv0
  have hsqrt_prod : √(u * v * (1 - u) * (1 - v)) = √(u * (1 - u)) * √(v * (1 - v)) := by
    rw [show u * v * (1 - u) * (1 - v) = (u * (1 - u)) * (v * (1 - v)) by ring]
    exact Real.sqrt_mul hu0.le _
  have hnum : v * (1 - u) * (1 - v) - u * v * (1 - v) = (1 - 2 * u) * (v * (1 - v)) := by ring
  rw [hsqrt_prod, hnum, add_right_inj, div_eq_div_iff (by positivity) (by positivity)]
  calc ρ * ((1 - 2 * u) * (v * (1 - v))) * (2 * √(u * (1 - u)))
      = ρ * (1 - 2 * u) * (√(v * (1 - v)) * √(v * (1 - v))) * (2 * √(u * (1 - u))) := by
        rw [Real.mul_self_sqrt hv0.le]; ring
    _ = ρ * (1 - 2 * u) * √(v * (1 - v)) * (2 * (√(u * (1 - u)) * √(v * (1 - v)))) := by ring

/-! ### 3. Threshold Functions and Exact Differentiation for `ρ ∈ [-1, 1]` -/

/-- Lower clamping threshold in the first coordinate at level `(ρ, u)`. -/
def threshLo (ρ u : ℝ) : ℝ := ρ ^ 2 * u / (ρ ^ 2 * u + (1 - u))

/-- Definitional unfolding of `threshLo`. -/
theorem threshLo_def (ρ u : ℝ) : threshLo ρ u = ρ ^ 2 * u / (ρ ^ 2 * u + (1 - u)) := by rfl

/-- Upper clamping threshold in the first coordinate at level `(ρ, u)`. -/
def threshHi (ρ u : ℝ) : ℝ := u / (u + ρ ^ 2 * (1 - u))

/-- Definitional unfolding of `threshHi`. -/
theorem threshHi_def (ρ u : ℝ) : threshHi ρ u = u / (u + ρ ^ 2 * (1 - u)) := by rfl

private lemma thresh_pos_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < threshLo ρ u ∧ threshLo ρ u < u ∧ u < threshHi ρ u ∧ threshHi ρ u < 1 := by
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hu_pos : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hd1 : 0 < ρ ^ 2 * u + (1 - u) := by positivity
  have hd2 : 0 < u + ρ ^ 2 * (1 - u) := by positivity
  refine ⟨div_pos (mul_pos hρ2_pos hu.1) hd1, ?_, ?_, ?_⟩
  · rw [threshLo_def, div_lt_iff₀ hd1]
    nlinarith [mul_pos (mul_pos hu.1 h1u) (sub_pos.mpr hρ2_lt)]
  · rw [threshHi_def, lt_div_iff₀ hd2]
    nlinarith [mul_pos (mul_pos hu.1 h1u) (sub_pos.mpr hρ2_lt)]
  · rw [threshHi_def, div_lt_one hd2]
    linarith [mul_pos hρ2_pos h1u]

private lemma threshLo_lt_iff {ρ : ℝ} (hρ0 : 0 < ρ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    threshLo ρ u < v ↔ ρ ^ 2 * u * (1 - v) < (1 - u) * v := by
  have hd1 : 0 < ρ ^ 2 * u + (1 - u) := by
    have := mul_pos (sq_pos_of_pos hρ0) hu.1
    linarith [sub_pos.mpr hu.2]
  rw [threshLo_def, div_lt_iff₀ hd1]
  constructor <;> intro h <;> nlinarith

private lemma lt_threshLo_iff {ρ : ℝ} (hρ0 : 0 < ρ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    v < threshLo ρ u ↔ (1 - u) * v < ρ ^ 2 * u * (1 - v) := by
  have hd1 : 0 < ρ ^ 2 * u + (1 - u) := by
    have := mul_pos (sq_pos_of_pos hρ0) hu.1
    linarith [sub_pos.mpr hu.2]
  rw [threshLo_def, lt_div_iff₀ hd1]
  constructor <;> intro h <;> nlinarith

private lemma threshHi_lt_iff {ρ : ℝ} (hρ0 : 0 < ρ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    threshHi ρ u < v ↔ u * (1 - v) < ρ ^ 2 * (1 - u) * v := by
  have hd2 : 0 < u + ρ ^ 2 * (1 - u) := by
    have := mul_pos (sq_pos_of_pos hρ0) (sub_pos.mpr hu.2)
    linarith [hu.1]
  rw [threshHi_def, div_lt_iff₀ hd2]
  constructor <;> intro h <;> nlinarith

private lemma lt_threshHi_iff {ρ : ℝ} (hρ0 : 0 < ρ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    v < threshHi ρ u ↔ ρ ^ 2 * (1 - u) * v < u * (1 - v) := by
  have hd2 : 0 < u + ρ ^ 2 * (1 - u) := by
    have := mul_pos (sq_pos_of_pos hρ0) (sub_pos.mpr hu.2)
    linarith [hu.1]
  rw [threshHi_def, lt_div_iff₀ hd2]
  constructor <;> intro h <;> nlinarith

private lemma corrUpper_lt_iff_of_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (corrUpper u v < ρ ↔ v < threshLo ρ u ∨ threshHi ρ u < v) ∧
      (ρ < corrUpper u v ↔ threshLo ρ u < v ∧ v < threshHi ρ u) := by
  have hu0 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hv0 : 0 < v * (1 - v) := mul_pos hv.1 (sub_pos.mpr hv.2)
  have hprod_pos : 0 < u * (1 - u) * v * (1 - v) := by
    have h1 : 0 < u := hu.1; have h2 : 0 < 1 - u := sub_pos.mpr hu.2
    have h3 : 0 < v := hv.1; have h4 : 0 < 1 - v := sub_pos.mpr hv.2
    positivity
  have hs : 0 < √(u * (1 - u) * v * (1 - v)) := Real.sqrt_pos.mpr hprod_pos
  have hsq : √(u * (1 - u) * v * (1 - v)) ^ 2 = u * (1 - u) * v * (1 - v) :=
    Real.sq_sqrt hprod_pos.le
  have h1 : corrUpper u v < ρ ↔ frechetM u v - u * v < ρ * √(u * (1 - u) * v * (1 - v)) := by
    rw [corrUpper_def, div_lt_iff₀ hs]
  have h2 : ρ < corrUpper u v ↔ ρ * √(u * (1 - u) * v * (1 - v)) < frechetM u v - u * v := by
    rw [corrUpper_def, lt_div_iff₀ hs]
  have hM_nonneg : 0 ≤ frechetM u v - u * v := by
    rw [frechetM_def]; exact sub_nonneg.mpr (by
      rcases le_total u v with huv | huv
      · rw [min_eq_left huv]; exact mul_le_of_le_one_right hu.1.le hv.2.le
      · rw [min_eq_right huv]; exact mul_le_of_le_one_left hv.1.le hu.2.le)
  have hR_pos : 0 < ρ * √(u * (1 - u) * v * (1 - v)) := mul_pos hρ0 hs
  have hsq_lt : (frechetM u v - u * v < ρ * √(u * (1 - u) * v * (1 - v))) ↔
      (frechetM u v - u * v) ^ 2 < ρ ^ 2 * (u * (1 - u) * v * (1 - v)) := by
    rw [← sq_lt_sq₀ hM_nonneg hR_pos.le, mul_pow, hsq]
  have hlt_sq : (ρ * √(u * (1 - u) * v * (1 - v)) < frechetM u v - u * v) ↔
      ρ ^ 2 * (u * (1 - u) * v * (1 - v)) < (frechetM u v - u * v) ^ 2 := by
    rw [← sq_lt_sq₀ hR_pos.le hM_nonneg, mul_pow, hsq]
  have hb := thresh_pos_bounds hρ0 hρ1 hu
  constructor
  · rw [h1, hsq_lt]
    rcases lt_trichotomy v u with hvu | heq | huv
    · rw [frechetM_def, min_eq_right hvu.le]
      have hfactor : (v - u * v) ^ 2 < ρ ^ 2 * (u * (1 - u) * v * (1 - v)) ↔
          (1 - u) * v < ρ ^ 2 * u * (1 - v) := by
        have hpos : 0 < (1 - u) * v := mul_pos (sub_pos.mpr hu.2) hv.1
        have heq1 : (v - u * v) ^ 2 = ((1 - u) * v) * ((1 - u) * v) := by ring
        have heq2 : ρ ^ 2 * (u * (1 - u) * v * (1 - v)) =
            ((1 - u) * v) * (ρ ^ 2 * u * (1 - v)) := by ring
        rw [heq1, heq2, mul_lt_mul_iff_right₀ hpos]
      rw [hfactor, ← lt_threshLo_iff hρ0 hu]
      exact ⟨Or.inl, fun h ↦
        h.elim id fun hgt ↦ absurd (hvu.trans (hb.2.2.1.trans hgt)) (lt_irrefl _)⟩
    · rw [heq, frechetM_def, min_self]
      have hnot : ¬ (u - u * u) ^ 2 < ρ ^ 2 * (u * (1 - u) * u * (1 - u)) := by
        have hid : (u - u * u) ^ 2 = u * (1 - u) * u * (1 - u) := by ring
        have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
        have hpos : 0 < u * (1 - u) * u * (1 - u) := mul_pos (mul_pos hu0 hu.1) (sub_pos.mpr hu.2)
        rw [hid]; nlinarith
      simp only [hnot, false_iff, not_or, not_lt]
      exact ⟨hb.2.1.le, hb.2.2.1.le⟩
    · rw [frechetM_def, min_eq_left huv.le]
      have hfactor : (u - u * v) ^ 2 < ρ ^ 2 * (u * (1 - u) * v * (1 - v)) ↔
          u * (1 - v) < ρ ^ 2 * (1 - u) * v := by
        have hpos : 0 < u * (1 - v) := mul_pos hu.1 (sub_pos.mpr hv.2)
        have heq1 : (u - u * v) ^ 2 = (u * (1 - v)) * (u * (1 - v)) := by ring
        have heq2 : ρ ^ 2 * (u * (1 - u) * v * (1 - v)) =
            (u * (1 - v)) * (ρ ^ 2 * (1 - u) * v) := by ring
        rw [heq1, heq2, mul_lt_mul_iff_right₀ hpos]
      rw [hfactor, ← threshHi_lt_iff hρ0 hu]
      exact ⟨Or.inr,
        fun h ↦ h.elim (fun hlt ↦ absurd (huv.trans (hlt.trans hb.2.1)) (lt_irrefl _)) id⟩
  · rw [h2, hlt_sq]
    rcases lt_trichotomy v u with hvu | heq | huv
    · rw [frechetM_def, min_eq_right hvu.le]
      have hfactor : ρ ^ 2 * (u * (1 - u) * v * (1 - v)) < (v - u * v) ^ 2 ↔
          ρ ^ 2 * u * (1 - v) < (1 - u) * v := by
        have hpos : 0 < (1 - u) * v := mul_pos (sub_pos.mpr hu.2) hv.1
        have heq1 : (v - u * v) ^ 2 = ((1 - u) * v) * ((1 - u) * v) := by ring
        have heq2 : ρ ^ 2 * (u * (1 - u) * v * (1 - v)) =
            ((1 - u) * v) * (ρ ^ 2 * u * (1 - v)) := by ring
        rw [heq1, heq2, mul_lt_mul_iff_right₀ hpos]
      rw [hfactor, ← threshLo_lt_iff hρ0 hu]
      exact ⟨fun h ↦ ⟨h, hvu.trans hb.2.2.1⟩, And.left⟩
    · rw [heq, frechetM_def, min_self]
      have hid : (u - u * u) ^ 2 = u * (1 - u) * u * (1 - u) := by ring
      have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
      have hpos : 0 < u * (1 - u) * u * (1 - u) := mul_pos (mul_pos hu0 hu.1) (sub_pos.mpr hu.2)
      rw [hid]
      exact ⟨fun _ ↦ ⟨hb.2.1, hb.2.2.1⟩, fun _ ↦ by nlinarith⟩
    · rw [frechetM_def, min_eq_left huv.le]
      have hfactor : ρ ^ 2 * (u * (1 - u) * v * (1 - v)) < (u - u * v) ^ 2 ↔
          ρ ^ 2 * (1 - u) * v < u * (1 - v) := by
        have hpos : 0 < u * (1 - v) := mul_pos hu.1 (sub_pos.mpr hv.2)
        have heq1 : (u - u * v) ^ 2 = (u * (1 - v)) * (u * (1 - v)) := by ring
        have heq2 : ρ ^ 2 * (u * (1 - u) * v * (1 - v)) =
            (u * (1 - v)) * (ρ ^ 2 * (1 - u) * v) := by ring
        rw [heq1, heq2, mul_lt_mul_iff_right₀ hpos]
      rw [hfactor, ← lt_threshHi_iff hρ0 hu]
      exact ⟨fun h ↦ ⟨hb.2.1.trans huv, h⟩, And.right⟩

private lemma thresh_swap_bounds {ρ : ℝ} (hρ0 : 0 < ρ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (u < threshLo ρ v ↔ threshHi ρ u < v) ∧
      (threshHi ρ v < u ↔ v < threshLo ρ u) ∧
      ((threshLo ρ v < u ∧ u < threshHi ρ v) ↔ (threshLo ρ u < v ∧ v < threshHi ρ u)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_threshLo_iff hρ0 hv, threshHi_lt_iff hρ0 hu]
    constructor <;> intro h <;> linarith
  · rw [threshHi_lt_iff hρ0 hv, lt_threshLo_iff hρ0 hu]
    constructor <;> intro h <;> linarith
  · rw [threshLo_lt_iff hρ0 hv, lt_threshHi_iff hρ0 hv,
      threshLo_lt_iff hρ0 hu, lt_threshHi_iff hρ0 hu]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma hasDerivAt_lucasModel_left {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (ρ : ℝ) :
    HasDerivAt (fun t ↦ lucasModel t v ρ)
      (v + ρ * (1 - 2 * u) * √(v * (1 - v)) / (2 * √(u * (1 - u)))) u := by
  have hu0 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hv0 : 0 < v * (1 - v) := mul_pos hv.1 (sub_pos.mpr hv.2)
  have hprod : 0 < u * (1 - u) * v * (1 - v) := mul_pos (mul_pos hu0 hv.1) (sub_pos.mpr hv.2)
  have hlin : HasDerivAt (fun t : ℝ ↦ t * v) v u := by
    simpa using (hasDerivAt_id u).mul_const v
  have hpoly : HasDerivAt (fun t : ℝ ↦ t * (1 - t) * v * (1 - v))
      ((1 - 2 * u) * v * (1 - v)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - u) + u * (0 - 1)) u :=
      (hasDerivAt_id u).fun_mul ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u))
    have h2 : HasDerivAt (fun t : ℝ ↦ t * (1 - t) * v * (1 - v))
        ((1 * (1 - u) + u * (0 - 1)) * v * (1 - v)) u :=
      (h1.mul_const v).mul_const (1 - v)
    convert h2 using 1; ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(t * (1 - t) * v * (1 - v)))
      ((1 - 2 * u) * v * (1 - v) / (2 * √(u * (1 - u) * v * (1 - v)))) u :=
    HasDerivAt.sqrt hpoly hprod.ne'
  have hsum := hlin.add (hsqrt.const_mul ρ)
  convert hsum using 1
  · ext t; simp [lucasModel_def]
  · have hsu : 0 < √(u * (1 - u)) := Real.sqrt_pos.mpr hu0
    have hsv : 0 < √(v * (1 - v)) := Real.sqrt_pos.mpr hv0
    have hsp : √(u * (1 - u) * v * (1 - v)) = √(u * (1 - u)) * √(v * (1 - v)) := by
      rw [show u * (1 - u) * v * (1 - v) = (u * (1 - u)) * (v * (1 - v)) by ring]
      exact Real.sqrt_mul hu0.le _
    rw [hsp, add_right_inj, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    calc ρ * (1 - 2 * u) * √(v * (1 - v)) * (2 * (√(u * (1 - u)) * √(v * (1 - v))))
        = ρ * (1 - 2 * u) * (√(v * (1 - v)) * √(v * (1 - v))) * (2 * √(u * (1 - u))) := by ring
      _ = ρ * (1 - 2 * u) * (v * (1 - v)) * (2 * √(u * (1 - u))) := by
          rw [Real.mul_self_sqrt hv0.le]
      _ = ρ * ((1 - 2 * u) * v * (1 - v)) * (2 * √(u * (1 - u))) := by ring

/-- **Exact partial derivative of `corrAnd` in the first coordinate** for `ρ ∈ (0, 1)`, away
from the two clamping breakpoints `threshLo ρ v` and `threshHi ρ v`. -/
theorem corrAnd_hasDerivAt_left_of_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : u ≠ threshLo ρ v) (h2 : u ≠ threshHi ρ v) :
    HasDerivAt (fun t ↦ corrAnd ρ t v) (corrPartialDeriv ρ u v) u := by
  have hlow_lt : corrLower u v < ρ :=
    (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩).trans_lt hρ0
  have hcorr_eq : ∀ {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1),
      corrAnd ρ x v = min (frechetM x v) (lucasModel x v ρ) := by
    intro x hx
    rw [corrAnd_def, max_eq_right]
    refine le_min (frechetW_le_frechetM ⟨hx.1.le, hx.2.le⟩ ⟨hv.1.le, hv.2.le⟩) ?_
    exact (frechetW_le_mul ⟨hx.1.le, hx.2.le⟩ ⟨hv.1.le, hv.2.le⟩).trans (by
      rw [lucasModel_def]
      linarith [mul_nonneg hρ0.le (Real.sqrt_nonneg (x * (1 - x) * v * (1 - v)))])
  have hbounds := thresh_pos_bounds hρ0 hρ1 hv
  have hswap := thresh_swap_bounds hρ0 hu hv
  have hcup := corrUpper_lt_iff_of_pos hρ0 hρ1 hu hv
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · have hlt_v : u < v := hlt1.trans hbounds.2.1
    have hup : corrUpper u v < ρ := hcup.1.mpr (Or.inr (hswap.1.mp hlt1))
    have hpd : corrPartialDeriv ρ u v = 1 := by
      rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
        ite_eq_left hup.le, ite_eq_left hlt_v]
    rw [hpd]
    have hev : (fun t ↦ corrAnd ρ t v) =ᶠ[𝓝 u] id := by
      filter_upwards [Ioo_mem_nhds hu.1 hlt1] with t ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hbounds.2.1.trans hv.2)⟩
      have htv : t < v := ht.2.trans hbounds.2.1
      have ht_up : corrUpper t v < ρ :=
        (corrUpper_lt_iff_of_pos hρ0 hρ1 ht01 hv).1.mpr
          (Or.inr ((thresh_swap_bounds hρ0 ht01 hv).1.mp ht.2))
      rw [hcorr_eq ht01]
      have hs_t : 0 < √(t * (1 - t) * v * (1 - v)) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos ht01.1 (sub_pos.mpr ht01.2)) hv.1)
          (sub_pos.mpr hv.2))
      rw [corrUpper_def, div_lt_iff₀ hs_t] at ht_up
      rw [frechetM_def, min_eq_left htv.le] at ht_up ⊢
      rw [min_eq_left (by rw [lucasModel_def]; linarith)]; rfl
    exact (hasDerivAt_id u).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · have hmid := hswap.2.2.mp ⟨hgt1, hlt2⟩
      have hgt_up : ρ < corrUpper u v := hcup.2.mpr hmid
      have hpd : corrPartialDeriv ρ u v =
          v + ρ * (1 - 2 * u) * √(v * (1 - v)) / (2 * √(u * (1 - u))) := by
        rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
          ite_eq_right (not_le_of_gt hgt_up)]
      rw [hpd]
      have hev : (fun t ↦ corrAnd ρ t v) =ᶠ[𝓝 u] (fun t ↦ lucasModel t v ρ) := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with t ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hbounds.1.trans ht.1, ht.2.trans hbounds.2.2.2⟩
        have ht_mid := (thresh_swap_bounds hρ0 ht01 hv).2.2.mp ht
        have ht_up := (corrUpper_lt_iff_of_pos hρ0 hρ1 ht01 hv).2.mpr ht_mid
        rw [hcorr_eq ht01]
        have hs_t : 0 < √(t * (1 - t) * v * (1 - v)) :=
          Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos ht01.1 (sub_pos.mpr ht01.2)) hv.1)
            (sub_pos.mpr hv.2))
        rw [corrUpper_def, lt_div_iff₀ hs_t] at ht_up
        rw [min_eq_right]; rw [lucasModel_def]; linarith
      exact (hasDerivAt_lucasModel_left hu hv ρ).congr_of_eventuallyEq hev
    · have hvt : v < u := hbounds.2.2.1.trans hgt2
      have hup : corrUpper u v < ρ := hcup.1.mpr (Or.inl (hswap.2.1.mp hgt2))
      have hpd : corrPartialDeriv ρ u v = 0 := by
        rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
          ite_eq_left hup.le, ite_eq_right (not_lt_of_ge hvt.le)]
      rw [hpd]
      have hev : (fun t ↦ corrAnd ρ t v) =ᶠ[𝓝 u] (fun _ ↦ v) := by
        filter_upwards [Ioo_mem_nhds hgt2 hu.2] with t ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hv.1.trans hbounds.2.2.1).trans ht.1, ht.2⟩
        have hvt_t : v < t := hbounds.2.2.1.trans ht.1
        have ht_up : corrUpper t v < ρ :=
          (corrUpper_lt_iff_of_pos hρ0 hρ1 ht01 hv).1.mpr
            (Or.inl ((thresh_swap_bounds hρ0 ht01 hv).2.1.mp ht.1))
        rw [hcorr_eq ht01]
        have hs_t : 0 < √(t * (1 - t) * v * (1 - v)) :=
          Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos ht01.1 (sub_pos.mpr ht01.2)) hv.1)
            (sub_pos.mpr hv.2))
        rw [corrUpper_def, div_lt_iff₀ hs_t] at ht_up
        rw [frechetM_def, min_eq_right hvt_t.le] at ht_up ⊢
        rw [min_eq_left (by rw [lucasModel_def]; linarith)]
      exact (hasDerivAt_const u v).congr_of_eventuallyEq hev

private lemma corrPartialDeriv_neg_eq {ρ u v : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 0)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hd1 : ρ = -1 → u + v ≠ 1) :
    corrPartialDeriv ρ u v = 1 - corrPartialDeriv (-ρ) u (1 - v) := by
  have hs : 0 < √(u * (1 - u) * v * (1 - v)) := by
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hv0 : 0 < v := hv.1
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    exact Real.sqrt_pos.mpr (by positivity)
  have hup_pos : 0 < corrUpper u v := by
    rw [corrUpper_def]
    refine div_pos (sub_pos.mpr ?_) hs
    rw [frechetM_def, lt_min_iff]
    exact ⟨mul_lt_of_lt_one_right hu.1 hv.2, mul_lt_of_lt_one_left hv.1 hu.2⟩
  have hnot_up : ¬ (corrUpper u v ≤ ρ) := not_le_of_gt (hρ.2.trans_lt hup_pos)
  have hnot_neg_up : ¬ (-ρ ≤ -corrUpper u v) :=
    not_le_of_gt (lt_of_lt_of_le (neg_lt_zero.mpr hup_pos) (neg_nonneg.mpr hρ.2))
  have hd1_of_le : ρ ≤ corrLower u v → u + v ≠ 1 := by
    intro hle huv
    have hv_eq : v = 1 - u := by linarith
    have hu0 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
    have hlow_eq1 : corrLower u v = -1 := by
      rw [corrLower_def, hv_eq, frechetW_def]
      have hid : u + (1 - u) - 1 = 0 := by ring
      have hsq : √(u * (1 - u) * (1 - u) * (1 - (1 - u))) = u * (1 - u) := by
        rw [show u * (1 - u) * (1 - u) * (1 - (1 - u)) = (u * (1 - u)) ^ 2 by ring,
          Real.sqrt_sq hu0.le]
      rw [hid, max_self, hsq, zero_sub, neg_div, div_self hu0.ne']
    exact hd1 (le_antisymm (hle.trans hlow_eq1.le) hρ.1) huv
  rw [corrPartialDeriv_def, corrPartialDeriv_def,
    corrLower_symm_right u v, corrUpper_symm_right u v,
    ite_eq_right hnot_neg_up]
  have hup_eq : (-corrLower u v ≤ -ρ ↔ ρ ≤ corrLower u v) := neg_le_neg_iff
  by_cases h1 : ρ ≤ corrLower u v
  · have h2 : -corrLower u v ≤ -ρ := hup_eq.mpr h1
    rw [ite_eq_left h1, ite_eq_left h2]
    by_cases huv : 1 < u + v
    · rw [ite_eq_left huv, ite_eq_right (by linarith)]; norm_num
    · have hvu : u < 1 - v :=
        lt_of_le_of_ne (by linarith) (fun h ↦ hd1_of_le h1 (by linarith))
      rw [ite_eq_right huv, ite_eq_left hvu]; norm_num
  · have h2' : ¬ (-corrLower u v ≤ -ρ) := fun h ↦ h1 (hup_eq.mp h)
    rw [ite_eq_right h1, ite_eq_right hnot_up, ite_eq_right h2']
    have hid : (1 - v) * (1 - (1 - v)) = v * (1 - v) := by ring
    rw [hid]; ring

/-- General repaired partial derivative `HasDerivAt` theorem for every `ρ ∈ [-1, 1]` away from
the clamping and diagonal boundaries. -/
theorem corrAnd_hasDerivAt_left {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : u ≠ threshLo |ρ| v) (h2 : u ≠ threshHi |ρ| v)
    (h1' : u ≠ threshLo |ρ| (1 - v)) (h2' : u ≠ threshHi |ρ| (1 - v))
    (hd1 : ρ = -1 → u + v ≠ 1) (hd2 : ρ = 1 → u ≠ v) :
    HasDerivAt (fun t ↦ corrAnd ρ t v) (corrPartialDeriv ρ u v) u := by
  have hv1 : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · have hρ_abs : |ρ| = -ρ := abs_of_neg hneg
    have heq_neg : HasDerivAt (fun t ↦ corrAnd (-ρ) t (1 - v))
        (corrPartialDeriv (-ρ) u (1 - v)) u := by
      have hle1 : -ρ ≤ 1 := neg_le.mpr hρ.1
      rcases eq_or_lt_of_le hle1 with h1_eq | hlt1
      · have hρ1 : ρ = -1 := by linarith
        have hpos1 : (-ρ : ℝ) = 1 := by linarith
        rw [hpos1]
        have hpd : corrPartialDeriv 1 u (1 - v) = if u < 1 - v then 1 else 0 := by
          have hlow_lt : corrLower u (1 - v) < 1 :=
            (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩ ⟨hv1.1.le, hv1.2.le⟩).trans_lt zero_lt_one
          rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
            ite_eq_left (corrUpper_le_one hu hv1)]
        rw [hpd]
        have hneq : u ≠ 1 - v := fun h ↦ hd1 hρ1 (by linarith)
        have hev : (fun t ↦ corrAnd 1 t (1 - v)) =ᶠ[𝓝 u]
            (fun t ↦ if u < 1 - v then t else 1 - v) := by
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · filter_upwards [Ioo_mem_nhds hu.1 hlt] with t ht
            have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hv1.2.le⟩
            rw [ite_eq_left hlt, corrAnd_one ht_icc ⟨hv1.1.le, hv1.2.le⟩,
              frechetM_def, min_eq_left ht.2.le]
          · filter_upwards [Ioo_mem_nhds hgt hu.2] with t ht
            have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hv1.1.trans ht.1).le, ht.2.le⟩
            rw [ite_eq_right (not_lt_of_ge hgt.le), corrAnd_one ht_icc ⟨hv1.1.le, hv1.2.le⟩,
              frechetM_def, min_eq_right ht.1.le]
        by_cases huv : u < 1 - v
        · simp only [huv, ↓reduceIte] at hev ⊢
          exact (hasDerivAt_id u).congr_of_eventuallyEq hev
        · simp only [huv, ↓reduceIte] at hev ⊢
          exact (hasDerivAt_const u (1 - v)).congr_of_eventuallyEq hev
      · rw [hρ_abs] at h1' h2'
        exact corrAnd_hasDerivAt_left_of_pos (neg_pos.mpr hneg) hlt1 hu hv1 h1' h2'
    have hev_main : (fun t ↦ corrAnd ρ t v) =ᶠ[𝓝 u]
        (fun t ↦ t - corrAnd (-ρ) t (1 - v)) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
      have hsub := corrAnd_neg_right (-ρ) ⟨ht.1.le, ht.2.le⟩ ⟨hv1.1.le, hv1.2.le⟩
      simp only [neg_neg, sub_sub_cancel] at hsub
      exact hsub
    rw [corrPartialDeriv_neg_eq ⟨hρ.1, hneg.le⟩ hu hv hd1]
    exact ((hasDerivAt_id u).sub heq_neg).congr_of_eventuallyEq hev_main
  · have hpd : corrPartialDeriv 0 u v = v := by
      have hlow_lt : corrLower u v < 0 := by
        have := (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩)
        rcases eq_or_lt_of_le this with h0 | hlt
        · exfalso
          have hs := Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hv.1)
            (sub_pos.mpr hv.2))
          rw [corrLower_def, div_eq_zero_iff] at h0
          rcases h0 with hW | hs0
          · have hW' : frechetW u v < u * v := by
              rw [frechetW_def, max_lt_iff]
              exact ⟨by nlinarith [sub_pos.mpr hu.2, sub_pos.mpr hv.2], mul_pos hu.1 hv.1⟩
            linarith
          · linarith
        · exact hlt
      have hup_gt : 0 < corrUpper u v := by
        have hs := Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hv.1)
          (sub_pos.mpr hv.2))
        rw [corrUpper_def]
        refine div_pos (sub_pos.mpr ?_) hs
        rw [frechetM_def, lt_min_iff]
        exact ⟨mul_lt_of_lt_one_right hu.1 hv.2, mul_lt_of_lt_one_left hv.1 hu.2⟩
      rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
        ite_eq_right (not_le_of_gt hup_gt)]
      simp
    rw [hpd]
    have hev : (fun t ↦ corrAnd 0 t v) =ᶠ[𝓝 u] (fun t ↦ t * v) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
      exact corrAnd_zero ⟨ht.1.le, ht.2.le⟩ ⟨hv.1.le, hv.2.le⟩
    simpa using ((hasDerivAt_id u).mul_const v).congr_of_eventuallyEq hev
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt1
    · have hpd : corrPartialDeriv 1 u v = if u < v then 1 else 0 := by
        have hlow_lt : corrLower u v < 1 :=
          (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩).trans_lt zero_lt_one
        rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
          ite_eq_left (corrUpper_le_one hu hv)]
      rw [hpd]
      rcases lt_or_gt_of_ne (hd2 rfl) with huv | hvu
      · rw [ite_eq_left huv]
        have hev : (fun t ↦ corrAnd 1 t v) =ᶠ[𝓝 u] id := by
          filter_upwards [Ioo_mem_nhds hu.1 huv] with t ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hv.2.le⟩
          rw [corrAnd_one ht_icc ⟨hv.1.le, hv.2.le⟩, frechetM_def, min_eq_left ht.2.le]; rfl
        exact (hasDerivAt_id u).congr_of_eventuallyEq hev
      · rw [ite_eq_right (not_lt_of_ge hvu.le)]
        have hev : (fun t ↦ corrAnd 1 t v) =ᶠ[𝓝 u] (fun _ ↦ v) := by
          filter_upwards [Ioo_mem_nhds hvu hu.2] with t ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hv.1.trans ht.1).le, ht.2.le⟩
          rw [corrAnd_one ht_icc ⟨hv.1.le, hv.2.le⟩, frechetM_def, min_eq_right ht.1.le]
        exact (hasDerivAt_const u v).congr_of_eventuallyEq hev
    · rw [abs_of_pos hpos] at h1 h2
      exact corrAnd_hasDerivAt_left_of_pos hpos hlt1 hu hv h1 h2

/-! ### 4. Erratum 1 Counterexample (`samplepaper.tex:204-210`) -/

/-- **Erratum 1 (`samplepaper.tex:204-210`)**:
1. For `ρ = -0.9`, `u = 0.8`, `v = 0.8`, `ρ < corrLower u v = -0.25`, yet the actual partial
   derivative `∂C_ρ/∂u` equals `1` (since `u + v = 1.6 > 1`), whereas `paperPartialDeriv` outputs
   `0`.
2. For `ρ = 0.9`, `u = 0.8`, `v = 0.2`, `corrUpper u v = 0.25 < ρ`, yet the actual partial
   derivative `∂C_ρ/∂u` equals `0` (since `u > v`), whereas `paperPartialDeriv` outputs `1`.
3. Consequently, `v ↦ paperPartialDeriv (9 / 10) (4 / 5) v` fails to be monotone nondecreasing on
   `(0, 1)` (`paperPartialDeriv (9/10) (4/5) (1/5) = 1 > 53/100`). -/
theorem paperPartialDeriv_discrepancy :
    (HasDerivAt (fun t ↦ corrAnd (-9 / 10) t (4 / 5)) 1 (4 / 5) ∧
      paperPartialDeriv (-9 / 10) (4 / 5) (4 / 5) = 0) ∧
    (HasDerivAt (fun t ↦ corrAnd (9 / 10) t (1 / 5)) 0 (4 / 5) ∧
      paperPartialDeriv (9 / 10) (4 / 5) (1 / 5) = 1) ∧
    (paperPartialDeriv (9 / 10) (4 / 5) (4 / 5) <
      paperPartialDeriv (9 / 10) (4 / 5) (1 / 5)) := by
  have h8 : (4 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlow_88 : corrLower (4 / 5) (4 / 5) = -1 / 4 := by
    rw [corrLower_def, frechetW_def]
    have hs : √((4 / 5 : ℝ) * (1 - 4 / 5) * (4 / 5) * (1 - 4 / 5)) = 4 / 25 := by
      rw [show (4 / 5 : ℝ) * (1 - 4 / 5) * (4 / 5) * (1 - 4 / 5) = (4 / 25) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs]; norm_num
  have hup_82 : corrUpper (4 / 5) (1 / 5) = 1 / 4 := by
    rw [corrUpper_def, frechetM_def]
    have hs : √((4 / 5 : ℝ) * (1 - 4 / 5) * (1 / 5) * (1 - 1 / 5)) = 4 / 25 := by
      rw [show (4 / 5 : ℝ) * (1 - 4 / 5) * (1 / 5) * (1 - 1 / 5) = (4 / 25) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs]; norm_num
  have hlow_88' : corrLower (4 / 5) (4 / 5) < 9 / 10 := by linarith
  have hup_88 : (9 / 10 : ℝ) < corrUpper (4 / 5) (4 / 5) := by
    rw [corrUpper_def, frechetM_def]
    have hs : √((4 / 5 : ℝ) * (1 - 4 / 5) * (4 / 5) * (1 - 4 / 5)) = 4 / 25 := by
      rw [show (4 / 5 : ℝ) * (1 - 4 / 5) * (4 / 5) * (1 - 4 / 5) = (4 / 25) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs]; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have hd := corrAnd_hasDerivAt_left (ρ := -9 / 10) (by constructor <;> norm_num) h8 h8
      (by rw [threshLo_def, sq_abs]; norm_num) (by rw [threshHi_def, sq_abs]; norm_num)
      (by rw [threshLo_def, sq_abs]; norm_num) (by rw [threshHi_def, sq_abs]; norm_num)
      (by intro h; norm_num at h) (by intro h; norm_num at h)
    have hcpd : corrPartialDeriv (-9 / 10) (4 / 5) (4 / 5) = 1 := by
      rw [corrPartialDeriv_def, ite_eq_left (by linarith), ite_eq_left (by norm_num)]
    rwa [hcpd] at hd
  · rw [paperPartialDeriv_def, ite_eq_left (by linarith)]
  · have hd := corrAnd_hasDerivAt_left (ρ := 9 / 10) (by constructor <;> norm_num) h8 h2
      (by rw [threshLo_def, sq_abs]; norm_num) (by rw [threshHi_def, sq_abs]; norm_num)
      (by rw [threshLo_def, sq_abs]; norm_num) (by rw [threshHi_def, sq_abs]; norm_num)
      (by intro h; norm_num at h) (by intro h; norm_num at h)
    have hlow_82 : corrLower (4 / 5) (1 / 5) ≤ 9 / 10 :=
      (corrLower_nonpos ⟨h8.1.le, h8.2.le⟩ ⟨h2.1.le, h2.2.le⟩).trans (by norm_num)
    have hlow_82' : ¬ (9 / 10 : ℝ) ≤ corrLower (4 / 5) (1 / 5) := by
      linarith [corrLower_nonpos ⟨h8.1.le, h8.2.le⟩ ⟨h2.1.le, h2.2.le⟩]
    have hcpd : corrPartialDeriv (9 / 10) (4 / 5) (1 / 5) = 0 := by
      rw [corrPartialDeriv_def, ite_eq_right hlow_82', ite_eq_left (by linarith),
        ite_eq_right (by norm_num)]
    rwa [hcpd] at hd
  · have hlow_82' : ¬ (9 / 10 : ℝ) ≤ corrLower (4 / 5) (1 / 5) := by
      linarith [corrLower_nonpos ⟨h8.1.le, h8.2.le⟩ ⟨h2.1.le, h2.2.le⟩]
    rw [paperPartialDeriv_def, ite_eq_right hlow_82', ite_eq_left (by linarith)]
  · have hlow_82' : ¬ (9 / 10 : ℝ) ≤ corrLower (4 / 5) (1 / 5) := by
      linarith [corrLower_nonpos ⟨h8.1.le, h8.2.le⟩ ⟨h2.1.le, h2.2.le⟩]
    have hlow_88_neg : ¬ (9 / 10 : ℝ) ≤ corrLower (4 / 5) (4 / 5) := by linarith
    rw [paperPartialDeriv_def, ite_eq_right hlow_88_neg, ite_eq_right (not_le_of_gt hup_88),
      paperPartialDeriv_def, ite_eq_right hlow_82', ite_eq_left (by linarith)]
    rw [paperMiddleBranch_eq h8 h8 (9 / 10)]
    have hs : √((4 / 5 : ℝ) * (1 - 4 / 5)) = 2 / 5 := by
      rw [show (4 / 5 : ℝ) * (1 - 4 / 5) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; norm_num

/-! ### 5. Monotonicity of `corrPartialDeriv`, 2-Increasingness, and `corrCopula` -/

private lemma corrPartialDeriv_mem_Icc_and_mono_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ v ∈ Set.Ioo (0 : ℝ) 1, corrPartialDeriv ρ u v ∈ Set.Icc (0 : ℝ) 1) ∧
      MonotoneOn (corrPartialDeriv ρ u) (Set.Ioo (0 : ℝ) 1) := by
  have hbounds := thresh_pos_bounds hρ0 hρ1 hu
  have hu0 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hsu : 0 < √(u * (1 - u)) := Real.sqrt_pos.mpr hu0
  let mid : ℝ → ℝ := fun v ↦ v + ρ * (1 - 2 * u) * √(v * (1 - v)) / (2 * √(u * (1 - u)))
  have hmid_mono : MonotoneOn mid (Set.Icc (threshLo ρ u) (threshHi ρ u)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact continuousOn_id.add
        (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).sqrt).const_mul _
          |>.div_const _)
    · intro v hv
      rw [interior_Icc] at hv
      have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hbounds.1.trans hv.1, hv.2.trans hbounds.2.2.2⟩
      have hv0 : 0 < v * (1 - v) := mul_pos hv01.1 (sub_pos.mpr hv01.2)
      have hpoly : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * v) v := by
        have h : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - v) + v * (0 - 1)) v :=
          (hasDerivAt_id v).fun_mul ((hasDerivAt_const v 1).fun_sub (hasDerivAt_id v))
        convert h using 1; ring
      have hsqrt := HasDerivAt.sqrt hpoly hv0.ne'
      have hd := (hasDerivAt_id v).add
        ((hsqrt.const_mul (ρ * (1 - 2 * u))).div_const (2 * √(u * (1 - u))))
      exact hd.differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hbounds.1.trans hv.1, hv.2.trans hbounds.2.2.2⟩
      have hv0 : 0 < v * (1 - v) := mul_pos hv01.1 (sub_pos.mpr hv01.2)
      have hsv : 0 < √(v * (1 - v)) := Real.sqrt_pos.mpr hv0
      have hpoly : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * v) v := by
        have h : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - v) + v * (0 - 1)) v :=
          (hasDerivAt_id v).fun_mul ((hasDerivAt_const v 1).fun_sub (hasDerivAt_id v))
        convert h using 1; ring
      have hsqrt := HasDerivAt.sqrt hpoly hv0.ne'
      have hd : HasDerivAt mid
          (1 + ρ * (1 - 2 * u) * (1 - 2 * v) / (4 * √(u * (1 - u)) * √(v * (1 - v)))) v := by
        have hd0 := (hasDerivAt_id v).add
          ((hsqrt.const_mul (ρ * (1 - 2 * u))).div_const (2 * √(u * (1 - u))))
        convert hd0 using 1
        · rfl
        · field_simp [hsu.ne', hsv.ne']; ring
      rw [hd.deriv]
      have hden_pos : 0 < 4 * √(u * (1 - u)) * √(v * (1 - v)) := by positivity
      have hfrom_sq : (ρ * (1 - 2 * u) * (1 - 2 * v)) ^ 2 ≤
          16 * (u * (1 - u)) * (v * (1 - v)) →
          0 ≤ 1 + ρ * (1 - 2 * u) * (1 - 2 * v) / (4 * √(u * (1 - u)) * √(v * (1 - v))) := by
        intro hsq_bnd
        have habs : |ρ * (1 - 2 * u) * (1 - 2 * v)| ≤ 4 * √(u * (1 - u)) * √(v * (1 - v)) := by
          rw [← sq_le_sq₀ (abs_nonneg _) hden_pos.le, sq_abs]
          have hdsq : (4 * √(u * (1 - u)) * √(v * (1 - v))) ^ 2 =
              16 * (u * (1 - u)) * (v * (1 - v)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hv0.le]; ring
          linarith
        have hdiv : -1 ≤ ρ * (1 - 2 * u) * (1 - 2 * v) /
            (4 * √(u * (1 - u)) * √(v * (1 - v))) := by
          rw [le_div_iff₀ hden_pos]
          linarith [(abs_le.mp habs).1]
        linarith
      have hlt_lo : ρ ^ 2 * u * (1 - v) < (1 - u) * v := (threshLo_lt_iff hρ0 hu).mp hv.1
      have hlt_hi : ρ ^ 2 * (1 - u) * v < u * (1 - v) := (lt_threshHi_iff hρ0 hu).mp hv.2
      rcases le_total (1 - 2 * u) 0 with hu_half | hu_half <;>
        rcases le_total (1 - 2 * v) 0 with hv_half | hv_half
      · have hprod : 0 ≤ ρ * (1 - 2 * u) * (1 - 2 * v) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hρ0.le hu_half) hv_half
        exact add_nonneg zero_le_one (div_nonneg hprod hden_pos.le)
      · refine hfrom_sq ?_
        have h1 : (1 - 2 * u) ^ 2 ≤ u ^ 2 := by nlinarith [hu.1, hu.2]
        have h2 : (1 - 2 * v) ^ 2 ≤ (1 - v) ^ 2 := by nlinarith [hv01.1, hv01.2]
        have hρ2 : ρ ^ 2 * u ^ 2 * (1 - v) ^ 2 ≤ u * (1 - u) * v * (1 - v) := by
          have : ρ ^ 2 * u ^ 2 * (1 - v) ^ 2 = (ρ ^ 2 * u * (1 - v)) * (u * (1 - v)) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_right hlt_lo.le (mul_pos hu.1 (sub_pos.mpr hv01.2)).le
          linarith [show (1 - u) * v * (u * (1 - v)) = u * (1 - u) * v * (1 - v) by ring]
        have hmul : ρ ^ 2 * (1 - 2 * u) ^ 2 * (1 - 2 * v) ^ 2 ≤
            ρ ^ 2 * u ^ 2 * (1 - v) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
          have := mul_le_mul this h2 (sq_nonneg _) (by positivity)
          linarith
        nlinarith [show (ρ * (1 - 2 * u) * (1 - 2 * v)) ^ 2 =
          ρ ^ 2 * (1 - 2 * u) ^ 2 * (1 - 2 * v) ^ 2 by ring, mul_pos hu0 hv0]
      · refine hfrom_sq ?_
        have h1 : (1 - 2 * u) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith [hu.1, hu.2]
        have h2 : (1 - 2 * v) ^ 2 ≤ v ^ 2 := by nlinarith [hv01.1, hv01.2]
        have hρ2 : ρ ^ 2 * (1 - u) ^ 2 * v ^ 2 ≤ u * (1 - u) * v * (1 - v) := by
          have : ρ ^ 2 * (1 - u) ^ 2 * v ^ 2 = (ρ ^ 2 * (1 - u) * v) * ((1 - u) * v) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_right hlt_hi.le (mul_pos (sub_pos.mpr hu.2) hv01.1).le
          linarith [show u * (1 - v) * ((1 - u) * v) = u * (1 - u) * v * (1 - v) by ring]
        have hmul : ρ ^ 2 * (1 - 2 * u) ^ 2 * (1 - 2 * v) ^ 2 ≤
            ρ ^ 2 * (1 - u) ^ 2 * v ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
          have := mul_le_mul this h2 (sq_nonneg _) (by positivity)
          linarith
        nlinarith [show (ρ * (1 - 2 * u) * (1 - 2 * v)) ^ 2 =
          ρ ^ 2 * (1 - 2 * u) ^ 2 * (1 - 2 * v) ^ 2 by ring, mul_pos hu0 hv0]
      · have hprod : 0 ≤ ρ * (1 - 2 * u) * (1 - 2 * v) := by positivity
        exact add_nonneg zero_le_one (div_nonneg hprod hden_pos.le)
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hmid_lo : 0 ≤ mid (threshLo ρ u) := by
    let a := threshLo ρ u
    have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hbounds.1, hbounds.2.1.trans (hbounds.2.2.1.trans hbounds.2.2.2)⟩
    have h1a : 0 < 1 - a := sub_pos.mpr ha01.2
    have hprod_eq : ρ ^ 2 * u * (1 - a) = (1 - u) * a := by
      have hu_pos : 0 < u := hu.1
      have hd1 : 0 < ρ ^ 2 * u + (1 - u) := by positivity
      dsimp [a, threshLo]; field_simp [hd1.ne']; ring
    have ha0 : 0 < a * (1 - a) := mul_pos ha01.1 h1a
    have hsq_rt : ρ * √(a * (1 - a)) * √(u * (1 - u)) = (1 - u) * a := by
      have hr : 0 ≤ ρ * √(a * (1 - a)) * √(u * (1 - u)) := by positivity
      rw [← Real.sqrt_sq hr, mul_pow, mul_pow, Real.sq_sqrt ha0.le, Real.sq_sqrt hu0.le]
      rw [show ρ ^ 2 * (a * (1 - a)) * (u * (1 - u)) = ((1 - u) * a) ^ 2 by
        linear_combination (a * (1 - u)) * hprod_eq]
      exact Real.sqrt_sq (mul_nonneg h1u.le ha01.1.le)
    dsimp [mid]
    have hval : a + ρ * (1 - 2 * u) * √(a * (1 - a)) / (2 * √(u * (1 - u))) = a / (2 * u) := by
      have hsu2 : √(u * (1 - u)) * √(u * (1 - u)) = u * (1 - u) := Real.mul_self_sqrt hu0.le
      have hfrac : ρ * (1 - 2 * u) * √(a * (1 - a)) / (2 * √(u * (1 - u))) =
          (1 - 2 * u) * (ρ * √(a * (1 - a)) * √(u * (1 - u))) / (2 * (u * (1 - u))) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc ρ * (1 - 2 * u) * √(a * (1 - a)) * (2 * (u * (1 - u)))
            = ρ * (1 - 2 * u) * √(a * (1 - a)) *
                (2 * (√(u * (1 - u)) * √(u * (1 - u)))) := by rw [hsu2]
          _ = (1 - 2 * u) * (ρ * √(a * (1 - a)) * √(u * (1 - u))) *
                (2 * √(u * (1 - u))) := by ring
      rw [hfrac, hsq_rt]
      field_simp [hu.1.ne', h1u.ne']; ring
    rw [hval]
    exact div_nonneg ha01.1.le (by linarith [hu.1])
  have hmid_hi : mid (threshHi ρ u) ≤ 1 := by
    let b := threshHi ρ u
    have hb01 : b ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hbounds.1.trans (hbounds.2.1.trans hbounds.2.2.1), hbounds.2.2.2⟩
    have h1b : 0 < 1 - b := sub_pos.mpr hb01.2
    have hprod_eq : ρ ^ 2 * (1 - u) * b = u * (1 - b) := by
      have hu_pos : 0 < u := hu.1
      have hd2 : 0 < u + ρ ^ 2 * (1 - u) := by positivity
      dsimp [b, threshHi]; field_simp [hd2.ne']; ring
    have hb0 : 0 < b * (1 - b) := mul_pos hb01.1 h1b
    have hsq_rt : ρ * √(b * (1 - b)) * √(u * (1 - u)) = u * (1 - b) := by
      have hr : 0 ≤ ρ * √(b * (1 - b)) * √(u * (1 - u)) := by positivity
      rw [← Real.sqrt_sq hr, mul_pow, mul_pow, Real.sq_sqrt hb0.le, Real.sq_sqrt hu0.le]
      rw [show ρ ^ 2 * (b * (1 - b)) * (u * (1 - u)) = (u * (1 - b)) ^ 2 by
        linear_combination (u * (1 - b)) * hprod_eq]
      exact Real.sqrt_sq (mul_nonneg hu.1.le h1b.le)
    dsimp [mid]
    have hval : b + ρ * (1 - 2 * u) * √(b * (1 - b)) / (2 * √(u * (1 - u))) =
        1 - (1 - b) / (2 * (1 - u)) := by
      have hsu2 : √(u * (1 - u)) * √(u * (1 - u)) = u * (1 - u) := Real.mul_self_sqrt hu0.le
      have hfrac : ρ * (1 - 2 * u) * √(b * (1 - b)) / (2 * √(u * (1 - u))) =
          (1 - 2 * u) * (ρ * √(b * (1 - b)) * √(u * (1 - u))) / (2 * (u * (1 - u))) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc ρ * (1 - 2 * u) * √(b * (1 - b)) * (2 * (u * (1 - u)))
            = ρ * (1 - 2 * u) * √(b * (1 - b)) *
                (2 * (√(u * (1 - u)) * √(u * (1 - u)))) := by rw [hsu2]
          _ = (1 - 2 * u) * (ρ * √(b * (1 - b)) * √(u * (1 - u))) *
                (2 * √(u * (1 - u))) := by ring
      rw [hfrac, hsq_rt]
      field_simp [hu.1.ne', h1u.ne']; ring
    rw [hval]
    have : 0 ≤ (1 - b) / (2 * (1 - u)) := div_nonneg h1b.le (by linarith [hu.2])
    linarith
  have hformula : ∀ {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1),
      corrPartialDeriv ρ u v =
        if v ≤ threshLo ρ u then 0
        else if threshHi ρ u ≤ v then 1
        else mid v := by
    intro v hv
    have hlow_lt : corrLower u v < ρ :=
      (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩).trans_lt hρ0
    have hcup := corrUpper_lt_iff_of_pos hρ0 hρ1 hu hv
    rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt)]
    by_cases hv_lo : v ≤ threshLo ρ u
    · rw [ite_eq_left hv_lo]
      rcases eq_or_lt_of_le hv_lo with rfl | hv_lt
      · have hnot_lt : ¬ (u < threshLo ρ u) := not_lt_of_ge hbounds.2.1.le
        have hcup_eq : corrUpper u (threshLo ρ u) = ρ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rcases hcup.1.mp hlt with h1 | h2
            · exact lt_irrefl _ h1
            · exact lt_irrefl _ (hbounds.2.1.trans (hbounds.2.2.1.trans h2))
          · exact lt_irrefl _ (hcup.2.mp hgt).1
        rw [ite_eq_left hcup_eq.le, ite_eq_right hnot_lt]
      · have hcup_lt : corrUpper u v < ρ := hcup.1.mpr (Or.inl hv_lt)
        rw [ite_eq_left hcup_lt.le, ite_eq_right (not_lt_of_ge (hv_lt.le.trans hbounds.2.1.le))]
    · rw [ite_eq_right hv_lo]
      have hv_lo_gt : threshLo ρ u < v := lt_of_not_ge hv_lo
      by_cases hv_hi : threshHi ρ u ≤ v
      · rw [ite_eq_left hv_hi]
        rcases eq_or_lt_of_le hv_hi with rfl | hv_gt
        · have hlt : u < threshHi ρ u := hbounds.2.2.1
          have hcup_eq : corrUpper u (threshHi ρ u) = ρ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt
            · rcases hcup.1.mp hlt' with h1 | h2
              · exact lt_irrefl _ (hbounds.2.1.trans (hbounds.2.2.1.trans h1))
              · exact lt_irrefl _ h2
            · exact lt_irrefl _ (hcup.2.mp hgt).2
          rw [ite_eq_left hcup_eq.le, ite_eq_left hlt]
        · have hcup_lt : corrUpper u v < ρ := hcup.1.mpr (Or.inr hv_gt)
          rw [ite_eq_left hcup_lt.le, ite_eq_left (hbounds.2.2.1.trans hv_gt)]
      · rw [ite_eq_right hv_hi]
        have hv_hi_lt : v < threshHi ρ u := lt_of_not_ge hv_hi
        have hgt_up : ρ < corrUpper u v := hcup.2.mpr ⟨hv_lo_gt, hv_hi_lt⟩
        rw [ite_eq_right (not_le_of_gt hgt_up)]
  have hmid_range : ∀ {v : ℝ}, v ∈ Set.Icc (threshLo ρ u) (threshHi ρ u) → mid v ∈ Set.Icc 0 1 :=
    fun hv ↦ ⟨hmid_lo.trans (hmid_mono ⟨le_rfl, hbounds.2.1.le.trans hbounds.2.2.1.le⟩ hv hv.1),
      (hmid_mono hv ⟨hbounds.2.1.le.trans hbounds.2.2.1.le, le_rfl⟩ hv.2).trans hmid_hi⟩
  constructor
  · intro v hv
    rw [hformula hv]
    split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hmid_range ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
  · intro v₁ hv₁ v₂ hv₂ hv12
    rw [hformula hv₁, hformula hv₂]
    by_cases hv1_lo : v₁ ≤ threshLo ρ u
    · simp only [hv1_lo, ↓reduceIte]
      by_cases hv2_lo : v₂ ≤ threshLo ρ u
      · simp [hv2_lo]
      · by_cases hv2_hi : threshHi ρ u ≤ v₂
        · simp [hv2_lo, hv2_hi]
        · simp only [hv2_lo, hv2_hi, ↓reduceIte]
          exact (hmid_range ⟨(not_le.mp hv2_lo).le, (not_le.mp hv2_hi).le⟩).1
    · by_cases hv1_hi : threshHi ρ u ≤ v₁
      · have h2_not_lo : ¬ v₂ ≤ threshLo ρ u := fun h ↦ by linarith
        have h2_hi : threshHi ρ u ≤ v₂ := hv1_hi.trans hv12
        simp [hv1_lo, hv1_hi, h2_not_lo, h2_hi]
      · have h2_not_lo : ¬ v₂ ≤ threshLo ρ u := fun h ↦ hv1_lo (hv12.trans h)
        simp only [hv1_lo, hv1_hi, h2_not_lo, ↓reduceIte]
        by_cases hv2_hi : threshHi ρ u ≤ v₂
        · simp only [hv2_hi, ↓reduceIte]
          exact (hmid_range ⟨(not_le.mp hv1_lo).le, (not_le.mp hv1_hi).le⟩).2
        · simp only [hv2_hi, ↓reduceIte]
          exact hmid_mono ⟨(not_le.mp hv1_lo).le, (not_le.mp hv1_hi).le⟩
            ⟨(not_le.mp h2_not_lo).le, (not_le.mp hv2_hi).le⟩ hv12

/-- **Monotonicity and `[0, 1]`-boundedness of `corrPartialDeriv`** for every `ρ ∈ [-1, 1]` and
`u ∈ (0, 1)` on `(0, 1)` (Durante–Jaworski condition, Section 2). -/
theorem corrPartialDeriv_mono {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ v ∈ Set.Ioo (0 : ℝ) 1, v + u ≠ 1 → corrPartialDeriv ρ u v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ⦃v₁ v₂ : ℝ⦄, v₁ ∈ Set.Ioo (0 : ℝ) 1 → v₂ ∈ Set.Ioo (0 : ℝ) 1 →
        u + v₁ ≠ 1 → u + v₂ ≠ 1 → v₁ ≤ v₂ →
        corrPartialDeriv ρ u v₁ ≤ corrPartialDeriv ρ u v₂) := by
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -ρ := neg_pos.mpr hneg
    have hle1 : -ρ ≤ 1 := neg_le.mpr hρ.1
    rcases eq_or_lt_of_le hle1 with heq1 | hlt1
    · have hρ_eq : ρ = -1 := by linarith
      constructor
      · intro v hv _
        rw [hρ_eq, corrPartialDeriv_def]
        split_ifs
        all_goals first
          | exact ⟨le_rfl, zero_le_one⟩
          | exact ⟨zero_le_one, le_rfl⟩
          | (exfalso; linarith [neg_one_le_corrLower hu hv])
      · intro v₁ v₂ hv₁ hv₂ hd₁ hd₂ hv12
        have hsub : ∀ {v : ℝ}, v ∈ Set.Ioo (0 : ℝ) 1 → u + v ≠ 1 → -1 < corrLower u v := by
          intro v hv hd
          by_contra hge
          have heq : corrLower u v = -1 :=
            le_antisymm (le_of_not_gt hge) (neg_one_le_corrLower hu hv)
          have hu0 : 0 < u := hu.1
          have h1u : 0 < 1 - u := sub_pos.mpr hu.2
          have hv0 : 0 < v := hv.1
          have h1v : 0 < 1 - v := sub_pos.mpr hv.2
          have hs : 0 < √(u * (1 - u) * v * (1 - v)) := Real.sqrt_pos.mpr (by positivity)
          rw [corrLower_def, div_eq_iff hs.ne'] at heq
          have hsq : (frechetW u v - u * v) ^ 2 = u * (1 - u) * v * (1 - v) := by
            rw [heq, neg_one_mul, neg_sq, Real.sq_sqrt (by positivity)]
          rcases le_total (u + v - 1) 0 with h | h
          · rw [frechetW_def, max_eq_right h, zero_sub] at hsq
            have : u * v * (1 - (u + v)) = 0 := by linarith
            rcases mul_eq_zero.mp this with h0 | h0
            · linarith [mul_pos hu.1 hv.1]
            · exact hd (by linarith)
          · rw [frechetW_def, max_eq_left h] at hsq
            have : (1 - u) * (1 - v) * (u + v - 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h0 | h0
            · linarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
            · exact hd (by linarith)
        rw [hρ_eq]
        have heq_p : ∀ {v : ℝ}, v ∈ Set.Ioo (0 : ℝ) 1 → u + v ≠ 1 →
            corrPartialDeriv (-1) u v = if 1 < u + v then 1 else 0 := by
          intro v hv hd
          have h1 := hsub hv hd
          have hlow : -1 ≤ corrLower u v := h1.le
          rw [corrPartialDeriv_def, ite_eq_left hlow]
        rw [heq_p hv₁ hd₁, heq_p hv₂ hd₂]
        split_ifs <;> linarith
    · have hm := corrPartialDeriv_mem_Icc_and_mono_pos hpos' hlt1 hu
      constructor
      · intro v hv hvu
        have hv1 : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩
        rw [corrPartialDeriv_neg_eq ⟨hρ.1, hneg.le⟩ hu hv (fun _ ↦ by linarith)]
        have hmem := hm.1 (1 - v) hv1
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · intro v₁ v₂ hv₁ hv₂ hd₁ hd₂ hv12
        have hv1' : 1 - v₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hv₁.2, sub_lt_self 1 hv₁.1⟩
        have hv2' : 1 - v₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hv₂.2, sub_lt_self 1 hv₂.1⟩
        rw [corrPartialDeriv_neg_eq ⟨hρ.1, hneg.le⟩ hu hv₁ (fun _ ↦ hd₁),
          corrPartialDeriv_neg_eq ⟨hρ.1, hneg.le⟩ hu hv₂ (fun _ ↦ hd₂)]
        linarith [hm.2 hv2' hv1' (by linarith)]
  · have hpd0 : ∀ {v : ℝ}, v ∈ Set.Ioo (0 : ℝ) 1 → corrPartialDeriv 0 u v = v := by
      intro v hv
      have hs := Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hv.1)
        (sub_pos.mpr hv.2))
      have hlow : corrLower u v < 0 := by
        rw [corrLower_def]; refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) hs
        rw [frechetW_def, max_lt_iff]
        exact ⟨by nlinarith [sub_pos.mpr hu.2, sub_pos.mpr hv.2], mul_pos hu.1 hv.1⟩
      have hup : 0 < corrUpper u v := by
        rw [corrUpper_def]; refine div_pos (sub_pos.mpr ?_) hs
        rw [frechetM_def, lt_min_iff]
        exact ⟨mul_lt_of_lt_one_right hu.1 hv.2, mul_lt_of_lt_one_left hv.1 hu.2⟩
      rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow), ite_eq_right (not_le_of_gt hup)]
      simp
    exact ⟨fun v hv _ ↦ by rw [hpd0 hv]; exact ⟨hv.1.le, hv.2.le⟩,
      fun v₁ v₂ hv₁ hv₂ _ _ hv12 ↦ by rw [hpd0 hv₁, hpd0 hv₂]; exact hv12⟩
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt1
    · have heq1 : ∀ {v : ℝ}, v ∈ Set.Ioo (0 : ℝ) 1 →
          corrPartialDeriv 1 u v = if u < v then 1 else 0 := by
        intro v hv
        have hlow_lt : corrLower u v < 1 :=
          (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩).trans_lt zero_lt_one
        rw [corrPartialDeriv_def, ite_eq_right (not_le_of_gt hlow_lt),
          ite_eq_left (corrUpper_le_one hu hv)]
      constructor
      · intro v hv _
        rw [heq1 hv]
        split_ifs
        all_goals first | exact ⟨le_rfl, zero_le_one⟩ | exact ⟨zero_le_one, le_rfl⟩
      · intro v₁ v₂ hv₁ hv₂ _ _ hv12
        rw [heq1 hv₁, heq1 hv₂]; split_ifs <;> linarith
    · have hm := corrPartialDeriv_mem_Icc_and_mono_pos hpos hlt1 hu
      exact ⟨fun v hv _ ↦ hm.1 v hv, fun v₁ v₂ hv₁ hv₂ _ _ hv12 ↦ hm.2 hv₁ hv₂ hv12⟩

/-- **Monotonicity of `corrAnd ρ` in its first coordinate** on `[0, 1]`. -/
theorem corrAnd_mono_left {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hu : u₁ ≤ u₂)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd ρ u₁ v ≤ corrAnd ρ u₂ v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [corrAnd_zero_right ρ hu₁, corrAnd_zero_right ρ hu₂]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [corrAnd_one_right ρ hu₁, corrAnd_one_right ρ hu₂]; exact hu
  have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv0, hv1⟩
  let E : Finset ℝ :=
    {0, 1, threshLo |ρ| v, threshHi |ρ| v, threshLo |ρ| (1 - v), threshHi |ρ| (1 - v),
     1 - v, v}
  refine le_of_continuousOn_Icc_of_deriv_nonneg_compl_finset E hu
    ((continuous_corrAnd ρ).comp (continuous_id.prodMk continuous_const)).continuousOn ?_
  intro x hx hxE
  have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans_lt hx.1, lt_of_lt_of_le hx.2 hu₂.2⟩
  simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hxE
  have hd := corrAnd_hasDerivAt_left hρ hx01 hv01 hxE.2.2.1 hxE.2.2.2.1
    hxE.2.2.2.2.1 hxE.2.2.2.2.2.1 (fun _ h ↦ hxE.2.2.2.2.2.2.1 (by linarith))
    (fun _ ↦ hxE.2.2.2.2.2.2.2)
  have hmem := (corrPartialDeriv_mono hρ hx01).1 v hv01
    (fun h ↦ hxE.2.2.2.2.2.2.1 (by linarith))
  exact ⟨corrPartialDeriv ρ x v, hmem.1, hd⟩

/-- **Monotonicity of `corrAnd ρ` in its second coordinate** on `[0, 1]`. -/
theorem corrAnd_mono_right {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) (hv : v₁ ≤ v₂) : corrAnd ρ u v₁ ≤ corrAnd ρ u v₂ := by
  rw [corrAnd_comm ρ u v₁, corrAnd_comm ρ u v₂]
  exact corrAnd_mono_left hρ hv₁ hv₂ hv hu

/-- **2-Increasingness of `corrAnd ρ`** for every `ρ ∈ [-1, 1]` on `[0, 1]²`
(Section 2, Property 3). -/
theorem corrAnd_rectVol_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ corrAnd ρ u₂ v₂ - corrAnd ρ u₂ v₁ - corrAnd ρ u₁ v₂ + corrAnd ρ u₁ v₁ := by
  rcases eq_or_lt_of_le hv₁.1 with rfl | hv₁0
  · rw [corrAnd_zero_right ρ hu₂, corrAnd_zero_right ρ hu₁]
    linarith [corrAnd_mono_left hρ hu₁ hu₂ hu hv₂]
  rcases eq_or_lt_of_le hv₂.2 with rfl | hv₂1
  · rw [corrAnd_one_right ρ hu₂, corrAnd_one_right ρ hu₁]
    have h1 := corrAnd_mono_left (ρ := -ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      hu₁ hu₂ hu ⟨sub_nonneg.mpr hv₁.2, sub_le_self 1 hv₁.1⟩
    rw [corrAnd_neg_right ρ hu₁ hv₁, corrAnd_neg_right ρ hu₂ hv₁] at h1
    linarith
  have hv₁_ioo : v₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv₁0, hv.trans_lt hv₂1⟩
  have hv₂_ioo : v₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv₁0.trans_le hv, hv₂1⟩
  let g : ℝ → ℝ := fun t ↦ corrAnd ρ t v₂ - corrAnd ρ t v₁
  let E : Finset ℝ :=
    {threshLo |ρ| v₁, threshHi |ρ| v₁, threshLo |ρ| (1 - v₁), threshHi |ρ| (1 - v₁),
     threshLo |ρ| v₂, threshHi |ρ| v₂, threshLo |ρ| (1 - v₂), threshHi |ρ| (1 - v₂),
     1 - v₁, v₁, 1 - v₂, v₂}
  have hmono : g u₁ ≤ g u₂ := by
    refine le_of_continuousOn_Icc_of_deriv_nonneg_compl_finset E hu ?_ ?_
    · exact (((continuous_corrAnd ρ).comp (continuous_id.prodMk continuous_const)).sub
        ((continuous_corrAnd ρ).comp (continuous_id.prodMk continuous_const))).continuousOn
    · intro x hx hxE
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans_lt hx.1, lt_of_lt_of_le hx.2 hu₂.2⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hxE
      have hd2 := corrAnd_hasDerivAt_left hρ hx01 hv₂_ioo
        hxE.2.2.2.2.1 hxE.2.2.2.2.2.1 hxE.2.2.2.2.2.2.1 hxE.2.2.2.2.2.2.2.1
        (fun _ h ↦ hxE.2.2.2.2.2.2.2.2.2.2.1 (by linarith))
        (fun _ ↦ hxE.2.2.2.2.2.2.2.2.2.2.2)
      have hd1 := corrAnd_hasDerivAt_left hρ hx01 hv₁_ioo
        hxE.1 hxE.2.1 hxE.2.2.1 hxE.2.2.2.1
        (fun _ h ↦ hxE.2.2.2.2.2.2.2.2.1 (by linarith))
        (fun _ ↦ hxE.2.2.2.2.2.2.2.2.2.1)
      have hle := (corrPartialDeriv_mono hρ hx01).2 hv₁_ioo hv₂_ioo
        (by intro h; exact hxE.2.2.2.2.2.2.2.2.1 (by linarith))
        (by intro h; exact hxE.2.2.2.2.2.2.2.2.2.2.1 (by linarith)) hv
      exact ⟨corrPartialDeriv ρ x v₂ - corrPartialDeriv ρ x v₁, sub_nonneg.mpr hle, hd2.sub hd1⟩
  dsimp [g] at hmono
  linarith

/-- The **correlated *and* copula family** `C_ρ` bundled as a `ProbabilityTheory.Copula` for
every `ρ ∈ [-1, 1]` (Section 2). -/
def corrCopula (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  Copula.ofIsCopula (fun u v ↦ corrAnd ρ u v)
    (isCopula_iff.mpr
      ⟨fun u ↦ corrAnd_zero_right ρ ⟨unitInterval.nonneg u, unitInterval.le_one u⟩,
       fun v ↦ corrAnd_zero_left ρ ⟨unitInterval.nonneg v, unitInterval.le_one v⟩,
       fun u ↦ corrAnd_one_right ρ ⟨unitInterval.nonneg u, unitInterval.le_one u⟩,
       fun v ↦ corrAnd_one_left ρ ⟨unitInterval.nonneg v, unitInterval.le_one v⟩,
       fun u₁ u₂ v₁ v₂ hu hv ↦ corrAnd_rectVol_nonneg hρ
         ⟨unitInterval.nonneg u₁, unitInterval.le_one u₁⟩
         ⟨unitInterval.nonneg u₂, unitInterval.le_one u₂⟩
         ⟨unitInterval.nonneg v₁, unitInterval.le_one v₁⟩
         ⟨unitInterval.nonneg v₂, unitInterval.le_one v₂⟩ hu hv⟩)

/-- Pointwise evaluation of `corrCopula`. -/
@[simp] theorem corrCopula_apply (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    corrCopula ρ hρ u v = corrAnd ρ u v :=
  Copula.ofIsCopula_apply _ _ u v

/-- Completeness at `ρ = -1`: `C_{-1} = W` (`Copula.frechetLower`). -/
@[simp] theorem corrCopula_neg_one (hρ : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    corrCopula (-1) hρ = Copula.frechetLower := by
  ext u v
  rw [corrCopula_apply, corrAnd_neg_one ⟨unitInterval.nonneg u, unitInterval.le_one u⟩
    ⟨unitInterval.nonneg v, unitInterval.le_one v⟩, Copula.frechetLower_apply, frechetW_def]

/-- Completeness at `ρ = 0`: `C_0 = Π` (`Copula.indep`). -/
@[simp] theorem corrCopula_zero (hρ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    corrCopula 0 hρ = Copula.indep := by
  ext u v
  rw [corrCopula_apply, corrAnd_zero ⟨unitInterval.nonneg u, unitInterval.le_one u⟩
    ⟨unitInterval.nonneg v, unitInterval.le_one v⟩, Copula.indep_apply]

/-- Completeness at `ρ = 1`: `C_1 = M` (`Copula.frechetUpper`). -/
@[simp] theorem corrCopula_one (hρ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    corrCopula 1 hρ = Copula.frechetUpper := by
  ext u v
  rw [corrCopula_apply, corrAnd_one ⟨unitInterval.nonneg u, unitInterval.le_one u⟩
    ⟨unitInterval.nonneg v, unitInterval.le_one v⟩, Copula.frechetUpper_apply, frechetM_def]

/-- Every `corrCopula ρ hρ` is symmetric (`C.swap = C`). -/
theorem corrCopula_swap (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (corrCopula ρ hρ).swap = corrCopula ρ hρ := by
  ext u v; simp [corrAnd_comm]

/-- Every `corrCopula ρ hρ` is radially symmetric (`C.survival = C`). -/
theorem corrCopula_survival (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (corrCopula ρ hρ).survival = corrCopula ρ hρ := by
  ext u v
  simp only [Copula.survival_apply, corrCopula_apply, unitInterval.coe_symm_eq]
  rw [corrAnd_one_sub_one_sub ρ ⟨unitInterval.nonneg u, unitInterval.le_one u⟩
    ⟨unitInterval.nonneg v, unitInterval.le_one v⟩]
  ring

/-- Concordance ordering on `corrCopula`: `ρ₁ ≤ ρ₂ → corrCopula ρ₁ h₁ ≤ corrCopula ρ₂ h₂`. -/
theorem corrCopula_mono {ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (h₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1) (hρ : ρ₁ ≤ ρ₂) :
    corrCopula ρ₁ h₁ ≤ corrCopula ρ₂ h₂ := by
  rw [Copula.le_def]
  intro u v
  rw [corrCopula_apply, corrCopula_apply]
  exact corrAnd_mono_rho hρ u v

/-! ### 6. Integral / Conditional-CDF Durante–Jaworski Characterization (Section 2) -/

/-- **Durante–Jaworski copula characterization (integral conditional CDF form, Section 2)**:
1. Every `Copula` `C` admits an integrable partial-derivative kernel `K = C.condCdf` satisfying
   `IsUnitCdf (K u)` (in particular `v ↦ K u v` is monotone nondecreasing) and
   `∫ x in 0..u, K x v = C u v`.
2. Conversely, if `C : unitInterval → unitInterval → ℝ` is grounded, has uniform margins, and
   admits a kernel `K : ℝ → ℝ → ℝ` monotone in `v` (for `x ∈ [0, 1]`) and integrable in `x` on
   `0..1` such that `C u₂ v - C u₁ v = ∫ x in (u₁ : ℝ)..(u₂ : ℝ), K x v` for all
   `u₁ ≤ u₂` and `v`, then `IsCopula C`. -/
theorem durante_jaworski_integral_char (C : Copula) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, Monotone (C.condCdf u)) ∧
      (∀ u v : unitInterval,
        (∫ x in (0 : ℝ)..(u : ℝ), C.condCdf x v) = C u v) := by
  have hK := C.isCopulaKernel_condCdf
  refine ⟨fun u hu ↦ (hK.isUnitCdf hu).monotone, fun u v ↦ ?_⟩
  have h := hK.integral_eq ⟨unitInterval.nonneg u, unitInterval.le_one u⟩
    ⟨unitInterval.nonneg v, unitInterval.le_one v⟩
  rwa [C.cdf_coe] at h

/-- Converse Durante–Jaworski (2010) characterization: a grounded function with uniform margins
and a monotone-in-`v`, `x`-integrable density kernel `K` satisfying the FTC integral identity is
a copula (`IsCopula C`). -/
theorem isCopula_of_integral_monotone_kernel {C : unitInterval → unitInterval → ℝ}
    (h0r : ∀ u, C u 0 = 0) (h0l : ∀ v, C 0 v = 0)
    (h1r : ∀ u, C u 1 = u) (h1l : ∀ v, C 1 v = v)
    (K : ℝ → ℝ → ℝ)
    (hK_mono : ∀ x ∈ Set.Icc (0 : ℝ) 1, Monotone (K x))
    (hK_int : ∀ v : unitInterval, IntervalIntegrable (fun x ↦ K x v) volume 0 1)
    (hFTC : ∀ u₁ u₂ v : unitInterval, u₁ ≤ u₂ →
      C u₂ v - C u₁ v = ∫ x in (u₁ : ℝ)..(u₂ : ℝ), K x v) :
    IsCopula C := by
  rw [isCopula_iff]
  refine ⟨h0r, h0l, h1r, h1l, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  rw [show C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁ =
      (C u₂ v₂ - C u₁ v₂) - (C u₂ v₁ - C u₁ v₁) by ring,
    hFTC u₁ u₂ v₂ hu, hFTC u₁ u₂ v₁ hu]
  have hu_sub : Set.uIcc (u₁ : ℝ) (u₂ : ℝ) ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (Subtype.coe_le_coe.mpr hu), Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (unitInterval.nonneg u₁) (unitInterval.le_one u₂)
  have h1 : IntervalIntegrable (fun x ↦ K x v₁) volume (u₁ : ℝ) (u₂ : ℝ) :=
    (hK_int v₁).mono_set hu_sub
  have h2 : IntervalIntegrable (fun x ↦ K x v₂) volume (u₁ : ℝ) (u₂ : ℝ) :=
    (hK_int v₂).mono_set hu_sub
  refine sub_nonneg.mpr
    (intervalIntegral.integral_mono_on (Subtype.coe_le_coe.mpr hu) h1 h2 fun x hx ↦ ?_)
  exact hK_mono x ⟨(unitInterval.nonneg u₁).trans hx.1, hx.2.trans (unitInterval.le_one u₂)⟩ hv

end Papers.arxiv_2207_10583
