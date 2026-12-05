module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.RiccatiBlowUp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_07957.StripCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Riccati Blow-Up Criteria and Gradient Blow-Up Bridges

Provides finite-time blow-up contradiction criteria for scalar Riccati differential inequalities
along characteristic curves, including constant-coefficient, linearly perturbed (`γ = 3`), and
two-phase variable-coefficient inequalities, together with bridges relating blow-up of spatial
derivatives of the Riemann invariants `(w_x, z_x)` to blow-up of `|u_x| + |τ_x|`. All proofs use
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.pure_riccati_blowup_contradiction`,
  `Papers.arxiv_2201_07957.riccatiBlowUpTime_le_inv`,
  `Papers.arxiv_2201_07957.perturbed_riccati_blowup_contradiction`,
  `Papers.arxiv_2201_07957.riccati_linear_blowup_contradiction`: Constant-coefficient and
  linearly perturbed Riccati blow-up criteria via `PaperLib.Analysis.ODE.RiccatiBlowUp`.
- `Papers.arxiv_2201_07957.riccati_neg_barrier_antitoneOn`,
  `Papers.arxiv_2201_07957.riccati_neg_barrier`,
  `Papers.arxiv_2201_07957.riccati_var_coeff_pure_blowup`,
  `Papers.arxiv_2201_07957.riccati_two_phase_blowup`: Negative barrier invariance and two-phase
  variable-coefficient Riccati blow-up criterion.
- `Papers.arxiv_2201_07957.abs_riemannW_px_le`,
  `Papers.arxiv_2201_07957.abs_riemannZ_px_le`,
  `Papers.arxiv_2201_07957.tendsto_grad_atTop_of_abs_riemannW_atTop`,
  `Papers.arxiv_2201_07957.tendsto_grad_atTop_of_abs_riemannZ_atTop`,
  `Papers.arxiv_2201_07957.tendsto_grad_atTop_of_abs_riemann_atTop`: Bridges from Riemann
  invariant gradient blow-up to `|u_x| + |τ_x|` blow-up.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 3.1 Step 5 eqs.
  `\eqref{30}`–`\eqref{31}`; Section 3.2 eq. `\eqref{2.3}`; Section 3.3 eqs. `\eqref{610}`,
  `\eqref{9.10}`–`\eqref{9.12}`.

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter MeasureTheory
open scoped Topology

/-! ### Shared calculus helpers -/

/-- Interior points of a closed interval `[a, b]` upgrade `HasDerivWithinAt` on `Icc a b` to a
two-sided `HasDerivAt`. -/
private lemma hasDerivAt_of_hasDerivWithinAt_Icc {a b : ℝ} {y y' : ℝ → ℝ}
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt y (y' t) t :=
  (hy_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Elementary completing-the-square inequality `B |r| ≤ (c / 4) r² + B² / c` for `c > 0`. -/
private lemma linear_abs_le_quad {c B : ℝ} (hc : 0 < c) (r : ℝ) :
    B * |r| ≤ (c / 4) * r ^ 2 + B ^ 2 / c := by
  have hsq : 0 ≤ ((c / 2) * |r| - B) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have hexp : ((c / 2) * |r| - B) ^ 2 / c = (c / 4) * r ^ 2 - B * |r| + B ^ 2 / c := by
    rw [← sq_abs r]
    field_simp [hc.ne']
    ring
  linarith

/-! ### 1. Constant-coefficient and linearly perturbed Riccati blow-up criteria -/

/-- Pure quadratic Riccati blow-up contradiction on `[0, t₀]`: if `y' ≤ -c y²` on `(0, t₀)` with
`c > 0`, `t₀ > 0`, and `y(0) < -1 / (c t₀)`, no `C⁰([0, t₀])` solution differentiable on `[0, t₀]`
can exist. -/
theorem pure_riccati_blowup_contradiction {t₀ c : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hc : 0 < c)
    (hy_cont : ContinuousOn y (Icc 0 t₀))
    (hy_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t)
    (hy_ineq : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c * (y t) ^ 2)
    (hy₀ : y 0 < -1 / (c * t₀)) : False := by
  have hct : 0 < c * t₀ := mul_pos hc ht₀
  have hneg_rhs : -1 / (c * t₀) < 0 := div_neg_of_neg_of_pos (by norm_num) hct
  have hy₀_neg : y 0 < 0 := hy₀.trans hneg_rhs
  have hlife : t₀ ≤ -1 / (c * y 0) :=
    ODE.pure_riccati_subsolution_lifespan_le hc (hy_cont.mono Ico_subset_Icc_self)
      (fun t ht ↦ hasDerivAt_of_hasDerivWithinAt_Icc hy_deriv ht) hy_ineq hy₀_neg
  have hcy₀_neg : c * y 0 < 0 := mul_neg_of_pos_of_neg hc hy₀_neg
  have h1 : y 0 * (c * t₀) < -1 := (lt_div_iff₀ hct).mp hy₀
  have h2 : -1 ≤ t₀ * (c * y 0) := (le_div_iff_of_neg hcy₀_neg).mp hlife
  linarith

/-- Elementary upper bound on the exact Riccati blow-up time: for `c > 0`, `K > 0`, and
`m₀ < -√(K / c)`, `ODE.riccatiBlowUpTime c K m₀ ≤ 1 / (c * (-m₀ - √(K / c)))`. -/
theorem riccatiBlowUpTime_le_inv {c K m₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hm₀ : m₀ < -ODE.riccatiThreshold c K) :
    ODE.riccatiBlowUpTime c K m₀ ≤ 1 / (c * (-m₀ - Real.sqrt (K / c))) := by
  set α : ℝ := Real.sqrt (K / c)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hK hc)
  have hsq_pos : 0 < Real.sqrt (c * K) := Real.sqrt_pos.mpr (mul_pos hc hK)
  have hm₀_lt : m₀ < -α := by simpa only [ODE.riccatiThreshold_apply] using hm₀
  have hgap : 0 < -m₀ - α := by linarith
  have hR_pos : 0 < ODE.riccatiRatio c K m₀ :=
    zero_lt_one.trans (ODE.one_lt_riccatiRatio hc hK hm₀)
  have hlog : Real.log (ODE.riccatiRatio c K m₀) ≤ ODE.riccatiRatio c K m₀ - 1 :=
    Real.log_le_sub_one_of_pos hR_pos
  have hR_sub : ODE.riccatiRatio c K m₀ - 1 = 2 * α / (-m₀ - α) := by
    rw [ODE.riccatiRatio_apply]
    change (m₀ - α) / (m₀ + α) - 1 = 2 * α / (-m₀ - α)
    have hden1 : m₀ + α ≠ 0 := by linarith
    have hden2 : -m₀ - α ≠ 0 := hgap.ne'
    field_simp [hden1, hden2]
    ring
  have hcα : Real.sqrt (c * K) = c * α := by
    have hsq_eq : (c * α) ^ 2 = c * K := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hK.le hc.le)]
      field_simp [hc.ne']
    rw [← hsq_eq, Real.sqrt_sq (mul_nonneg hc.le hα_pos.le)]
  rw [ODE.riccatiBlowUpTime_apply]
  have hcoeff_nonneg : 0 ≤ 1 / (2 * Real.sqrt (c * K)) := by positivity
  calc
    (1 / (2 * Real.sqrt (c * K))) * Real.log (ODE.riccatiRatio c K m₀)
        ≤ (1 / (2 * Real.sqrt (c * K))) * (ODE.riccatiRatio c K m₀ - 1) :=
      mul_le_mul_of_nonneg_left hlog hcoeff_nonneg
    _ = (1 / (2 * (c * α))) * (2 * α / (-m₀ - α)) := by rw [hR_sub, hcα]
    _ = 1 / (c * (-m₀ - α)) := by
      field_simp [hc.ne', hα_pos.ne', hgap.ne']

/-- Sharp additive-threshold perturbed Riccati blow-up contradiction: if `y' ≤ -c y² + K` on
`(0, t₀)` with `t₀ > 0`, `c > 0`, `K ≥ 0`, and `y(0) < -(1 / (c t₀) + √(K / c))`, then `False`. -/
theorem perturbed_riccati_blowup_contradiction_add {t₀ c K : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hK : 0 ≤ K)
    (hy_cont : ContinuousOn y (Icc 0 t₀))
    (hy_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t)
    (hy_ineq : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c * (y t) ^ 2 + K)
    (hy₀ : y 0 < -(1 / (c * t₀) + Real.sqrt (K / c))) : False := by
  rcases hK.eq_or_lt with rfl | hK_pos
  · have hy_ineq' : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c * (y t) ^ 2 := fun t ht ↦ by
      simpa only [add_zero] using hy_ineq t ht
    have hy₀' : y 0 < -1 / (c * t₀) := by
      have h0 : Real.sqrt ((0 : ℝ) / c) = 0 := by simp
      rw [h0, add_zero] at hy₀
      linarith [neg_div (c * t₀) (1 : ℝ)]
    exact pure_riccati_blowup_contradiction ht₀ hc hy_cont hy_deriv hy_ineq' hy₀'
  · set α : ℝ := Real.sqrt (K / c)
    have hct : 0 < c * t₀ := mul_pos hc ht₀
    have hinv_pos : 0 < 1 / (c * t₀) := div_pos one_pos hct
    have hm₀ : y 0 < -ODE.riccatiThreshold c K := by
      rw [ODE.riccatiThreshold_apply]
      linarith
    have hgap : 1 / (c * t₀) < -y 0 - α := by linarith
    have hgap_pos : 0 < -y 0 - α := hinv_pos.trans hgap
    have hlife : t₀ ≤ ODE.riccatiBlowUpTime c K (y 0) :=
      ODE.riccati_subsolution_lifespan_le hc hK_pos (hy_cont.mono Ico_subset_Icc_self)
        (fun t ht ↦ hasDerivAt_of_hasDerivWithinAt_Icc hy_deriv ht) hy_ineq hm₀
    have hbound : t₀ ≤ 1 / (c * (-y 0 - α)) :=
      hlife.trans (riccatiBlowUpTime_le_inv hc hK_pos hm₀)
    have h1 : t₀ * (c * (-y 0 - α)) ≤ 1 :=
      (le_div_iff₀ (mul_pos hc hgap_pos)).mp hbound
    have h2 : 1 < (-y 0 - α) * (c * t₀) := (div_lt_iff₀ hct).mp hgap
    linarith

/-- Perturbed Riccati blow-up contradiction with `max` threshold: if `y' ≤ -c y² + K` on `(0, t₀)`
with `t₀ > 0`, `c > 0`, `K ≥ 0`, and `y(0) < -max (2 / (c t₀)) (2 √(K / c))`, then `False`. -/
theorem perturbed_riccati_blowup_contradiction {t₀ c K : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hK : 0 ≤ K)
    (hy_cont : ContinuousOn y (Icc 0 t₀))
    (hy_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t)
    (hy_ineq : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c * (y t) ^ 2 + K)
    (hy₀ : y 0 < -max (2 / (c * t₀)) (2 * Real.sqrt (K / c))) : False := by
  have hle1 : 2 / (c * t₀) ≤ max (2 / (c * t₀)) (2 * Real.sqrt (K / c)) := le_max_left _ _
  have hle2 : 2 * Real.sqrt (K / c) ≤ max (2 / (c * t₀)) (2 * Real.sqrt (K / c)) :=
    le_max_right _ _
  have htwo : 2 / (c * t₀) = 2 * (1 / (c * t₀)) := by ring
  have hy₀' : y 0 < -(1 / (c * t₀) + Real.sqrt (K / c)) := by linarith
  exact perturbed_riccati_blowup_contradiction_add ht₀ hc hK hy_cont hy_deriv hy_ineq hy₀'

/-- Linearly perturbed Riccati blow-up contradiction: if `y' ≤ -c y² + B |y| + K` on `(0, t₀)`
with `t₀ > 0`, `c > 0`, `B ≥ 0`, `K ≥ 0`, and
`y(0) < -max (2 / (c t₀)) (4 √((B² / c + K) / (3 c / 4)))`, then `False`. -/
theorem riccati_linear_blowup_contradiction {t₀ c B K : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hy_cont : ContinuousOn y (Icc 0 t₀))
    (hy_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t)
    (hy_ineq : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c * (y t) ^ 2 + B * |y t| + K)
    (hy₀ : y 0 < -max (2 / (c * t₀)) (4 * Real.sqrt ((B ^ 2 / c + K) / (3 * c / 4)))) :
    False := by
  set c' : ℝ := 3 * c / 4
  set K' : ℝ := B ^ 2 / c + K
  have hc' : 0 < c' := by positivity
  have hK' : 0 ≤ K' := add_nonneg (div_nonneg (pow_nonneg hB 2) hc.le) hK
  have hy_ineq' : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c' * (y t) ^ 2 + K' := fun t ht ↦ by
    have hlin := linear_abs_le_quad hc (B := B) (y t)
    have hineq := hy_ineq t ht
    dsimp only [c', K']
    linarith
  set M : ℝ := max (2 / (c * t₀)) (4 * Real.sqrt (K' / c'))
  have hM1 : 2 / (c * t₀) ≤ M := le_max_left _ _
  have hM2 : 4 * Real.sqrt (K' / c') ≤ M := le_max_right _ _
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) hM1
  have hinv_eq : 1 / (c' * t₀) = (2 / 3) * (2 / (c * t₀)) := by
    dsimp only [c']
    field_simp [hc.ne', ht₀.ne']
    ring
  have hsum_le : 1 / (c' * t₀) + Real.sqrt (K' / c') ≤ M := by
    rw [hinv_eq]
    linarith
  have hy₀' : y 0 < -(1 / (c' * t₀) + Real.sqrt (K' / c')) := by linarith
  exact perturbed_riccati_blowup_contradiction_add ht₀ hc' hK' hy_cont hy_deriv hy_ineq' hy₀'

/-! ### 2. Two-phase variable-coefficient Riccati blow-up criterion -/

/-- Antitonicity on `[0, t₀]` for a Riccati subsolution starting strictly below the negative
equilibrium `-√(K_max / c_min)`. -/
theorem riccati_neg_barrier_antitoneOn {t₀ c_min K_max : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hc : 0 < c_min) (hK : 0 ≤ K_max)
    (hy_cont : ContinuousOn y (Icc 0 t₀))
    (hy_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t)
    (hy_ineq : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c_min * (y t) ^ 2 + K_max)
    (hy₀ : y 0 < -Real.sqrt (K_max / c_min)) :
    AntitoneOn y (Icc 0 t₀) := by
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · intro a ha b hb _
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    rw [ha0, hb0]
  · rcases hK.eq_or_lt with rfl | hK_pos
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀) hy_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_of_hasDerivWithinAt_Icc hy_deriv ht).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have h1 := hy_ineq t ht
          nlinarith [sq_nonneg (y t)])
    · have hm₀ : y 0 < -ODE.riccatiThreshold c_min K_max := by
        simpa only [ODE.riccatiThreshold_apply] using hy₀
      have hanti_Ico : AntitoneOn y (Ico 0 t₀) :=
        (ODE.riccati_subsolution_antitoneOn hc hK_pos (hy_cont.mono Ico_subset_Icc_self)
          (fun t ht ↦ hasDerivAt_of_hasDerivWithinAt_Icc hy_deriv ht) hy_ineq hm₀).1
      intro a ha b hb hab
      rcases hb.2.eq_or_lt with hb_eq | hb_lt
      · rw [hb_eq]
        rcases ha.2.eq_or_lt with ha_eq | ha_lt
        · rw [ha_eq]
        · have hsub : Ioo a t₀ ⊆ Icc 0 t₀ := fun s hs ↦ ⟨ha.1.trans hs.1.le, hs.2.le⟩
          have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Icc 0 t₀] t₀ :=
            nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ha_lt) hsub)
          have htend : Tendsto y (𝓝[<] t₀) (𝓝 (y t₀)) :=
            (hy_cont t₀ (right_mem_Icc.mpr ht₀_pos.le)).mono_left hle_nhds
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT ha_lt] with s hs
          exact hanti_Ico ⟨ha.1, ha_lt⟩ ⟨ha.1.trans hs.1.le, hs.2⟩ hs.1.le
      · exact hanti_Ico ⟨ha.1, hab.trans_lt hb_lt⟩ ⟨hb.1, hb_lt⟩ hab

/-- Negative barrier invariance on `[0, t₀]`: if `y' ≤ -c_min y² + K_max` on `(0, t₀)` with
`t₀ ≥ 0`, `c_min > 0`, `K_max ≥ 0`, and `y(0) < -√(K_max / c_min)`, then `y(t) ≤ y(0)` for all
`t ∈ [0, t₀]`. -/
theorem riccati_neg_barrier {t₀ c_min K_max : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hc : 0 < c_min) (hK : 0 ≤ K_max)
    (hy_cont : ContinuousOn y (Icc 0 t₀))
    (hy_deriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t)
    (hy_ineq : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c_min * (y t) ^ 2 + K_max)
    (hy₀ : y 0 < -Real.sqrt (K_max / c_min)) :
    ∀ t ∈ Icc 0 t₀, y t ≤ y 0 := fun _ ht ↦
  riccati_neg_barrier_antitoneOn ht₀ hc hK hy_cont hy_deriv hy_ineq hy₀
    (left_mem_Icc.mpr ht₀) ht ht.1

/-- Variable-coefficient pure Riccati blow-up contradiction on `[t₀, t₁]`: if `y' ≤ -a₂(t) y²` on
`(t₀, t₁)` with `a₂ ≥ 0` continuous on `[t₀, t₁]`, `y(t₀) < 0`, and
`-1 / y(t₀) < ∫_{t₀}^{t₁} a₂(s) ds`, then `False`. -/
theorem riccati_var_coeff_pure_blowup {t₀ t₁ : ℝ} {y y' a₂ : ℝ → ℝ}
    (ht : t₀ < t₁)
    (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (y' t) (Icc t₀ t₁) t)
    (ha_cont : ContinuousOn a₂ (Icc t₀ t₁))
    (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a₂ t)
    (hy_ineq : ∀ t ∈ Ioo t₀ t₁, y' t ≤ -a₂ t * (y t) ^ 2)
    (hy₀ : y t₀ < 0)
    (hint : -1 / y t₀ < ∫ s in t₀..t₁, a₂ s) : False := by
  have hy_anti : AntitoneOn y (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hy_cont
      (fun t ht' ↦ by
        rw [interior_Icc] at ht'
        exact (hasDerivAt_of_hasDerivWithinAt_Icc hy_deriv ht').hasDerivWithinAt)
      (fun t ht' ↦ by
        rw [interior_Icc] at ht'
        have ha0 : 0 ≤ a₂ t := ha_nonneg t (Ioo_subset_Icc_self ht')
        have h1 := hy_ineq t ht'
        nlinarith [sq_nonneg (y t)])
  have hy_neg : ∀ t ∈ Icc t₀ t₁, y t < 0 := fun t ht' ↦
    (hy_anti (left_mem_Icc.mpr ht.le) ht' ht'.1).trans_lt hy₀
  let F : ℝ → ℝ := fun t ↦ (y t)⁻¹ - ∫ s in t₀..t, a₂ s
  have ha_uIcc : ContinuousOn a₂ (uIcc t₀ t₁) := by rwa [uIcc_of_le ht.le]
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, a₂ s) (Icc t₀ t₁) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval'
      (ha_uIcc.intervalIntegrable (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le ht.le] at hcont
  have hF_cont : ContinuousOn F (Icc t₀ t₁) :=
    (hy_cont.inv₀ fun t ht' ↦ (hy_neg t ht').ne).sub hprim_cont
  have hF_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt F (-(y' t) / (y t) ^ 2 - a₂ t) t := by
    intro t ht'
    have hd_inv : HasDerivAt (fun x ↦ (y x)⁻¹) (-(y' t) / (y t) ^ 2) t :=
      (hasDerivAt_of_hasDerivWithinAt_Icc hy_deriv ht').inv
        (hy_neg t (Ioo_subset_Icc_self ht')).ne
    have hsub_uIcc : uIcc t₀ t ⊆ Icc t₀ t₁ := by
      rw [uIcc_of_le ht'.1.le]
      exact Icc_subset_Icc_right ht'.2.le
    have ha_int_t : IntervalIntegrable a₂ volume t₀ t :=
      (ha_cont.mono hsub_uIcc).intervalIntegrable
    have ha_at : ContinuousAt a₂ t := ha_cont.continuousAt (Icc_mem_nhds ht'.1 ht'.2)
    have ha_meas : StronglyMeasurableAtFilter a₂ (𝓝 t) volume :=
      (ha_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht'
    have hd_int : HasDerivAt (fun x ↦ ∫ s in t₀..x, a₂ s) (a₂ t) t :=
      intervalIntegral.integral_hasDerivAt_right ha_int_t ha_meas ha_at
    exact hd_inv.sub hd_int
  have hF_mono : MonotoneOn F (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁) hF_cont
      (fun t ht' ↦ by
        rw [interior_Icc] at ht'
        exact (hF_deriv t ht').hasDerivWithinAt)
      (fun t ht' ↦ by
        rw [interior_Icc] at ht'
        have hsq : 0 < (y t) ^ 2 := sq_pos_of_ne_zero (hy_neg t (Ioo_subset_Icc_self ht')).ne
        have hdiv : a₂ t ≤ -(y' t) / (y t) ^ 2 :=
          (le_div_iff₀ hsq).mpr (by linarith [hy_ineq t ht'])
        linarith)
  have hle : F t₀ ≤ F t₁ := hF_mono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  have hyt₁_inv_neg : (y t₁)⁻¹ < 0 := inv_neg''.mpr (hy_neg t₁ (right_mem_Icc.mpr ht.le))
  have hinv_eq : -1 / y t₀ = -(y t₀)⁻¹ := by ring
  dsimp only [F] at hle
  rw [intervalIntegral.integral_same, sub_zero] at hle
  linarith

/-- Two-phase variable-coefficient Riccati blow-up criterion: on phase 1 `[0, t₀]` (including
`t₀ = 0`), `y' ≤ -c_min y² + K_max` preserves the negative barrier `y(t₀) ≤ y(0) < -N` whenever
`√(K_max / c_min) ≤ N`; on phase 2 `[t₀, t₁]`, `y' ≤ -a₂(t) y²` with
`1 / N < ∫_{t₀}^{t₁} a₂(s) ds` forces finite-time blow-up. -/
theorem riccati_two_phase_blowup {t₀ t₁ c_min K_max N : ℝ} {y y' a₂ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (hc : 0 < c_min) (hK : 0 ≤ K_max)
    (hy_cont : ContinuousOn y (Icc 0 t₁))
    (hy_deriv : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt y (y' t) (Icc 0 t₁) t)
    (hy_phase1 : ∀ t ∈ Ioo 0 t₀, y' t ≤ -c_min * (y t) ^ 2 + K_max)
    (ha_cont : ContinuousOn a₂ (Icc t₀ t₁))
    (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a₂ t)
    (hy_phase2 : ∀ t ∈ Ioo t₀ t₁, y' t ≤ -a₂ t * (y t) ^ 2)
    (hN : 0 < N) (hN_ge : Real.sqrt (K_max / c_min) ≤ N)
    (hint : 1 / N < ∫ s in t₀..t₁, a₂ s)
    (hy₀ : y 0 < -N) : False := by
  have hsub1 : Icc 0 t₀ ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht₀₁.le
  have hsub2 : Icc t₀ t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht₀
  have hy_deriv1 : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt y (y' t) (Icc 0 t₀) t := fun t ht ↦
    (hy_deriv t (hsub1 ht)).mono hsub1
  have hy_deriv2 : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (y' t) (Icc t₀ t₁) t := fun t ht ↦
    (hy_deriv t (hsub2 ht)).mono hsub2
  have hy₀_lt : y 0 < -Real.sqrt (K_max / c_min) := by linarith
  have hyt₀_le : y t₀ ≤ y 0 :=
    riccati_neg_barrier ht₀ hc hK (hy_cont.mono hsub1) hy_deriv1 hy_phase1 hy₀_lt
      t₀ (right_mem_Icc.mpr ht₀)
  have hyt₀_lt : y t₀ < -N := hyt₀_le.trans_lt hy₀
  have hyt₀_neg : y t₀ < 0 := by linarith
  have hinv_lt : -1 / y t₀ < 1 / N := by
    have h1 : 1 / (-y t₀) < 1 / N := one_div_lt_one_div_of_lt hN (by linarith)
    have heq : -1 / y t₀ = 1 / (-y t₀) := by rw [div_neg, neg_div]
    rwa [heq]
  exact riccati_var_coeff_pure_blowup ht₀₁ (hy_cont.mono hsub2) hy_deriv2 ha_cont ha_nonneg
    hy_phase2 hyt₀_neg (hinv_lt.trans hint)

/-! ### 3. Gradient blow-up bridge from Riemann invariants -/

/-- Pointwise triangle inequality bounding `|w_x|` in terms of `|u_x|` and `c(τ) |τ_x|`. -/
theorem abs_riemannW_px_le {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    |px (riemannW K γ τ u) x t| ≤ |px u x t| + soundSpeed K γ (τ (x, t)) * |px τ x t| := by
  have hcs : 0 ≤ soundSpeed K γ (τ (x, t)) := by
    rw [soundSpeed_apply]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (h.pos_τ x t ht).le _)
  rw [h.px_riemannW ht, h.px_phi hγ ht]
  calc
    |px u x t + -soundSpeed K γ (τ (x, t)) * px τ x t|
        ≤ |px u x t| + |-soundSpeed K γ (τ (x, t)) * px τ x t| := abs_add_le _ _
    _ = |px u x t| + soundSpeed K γ (τ (x, t)) * |px τ x t| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hcs]

/-- Pointwise triangle inequality bounding `|z_x|` in terms of `|u_x|` and `c(τ) |τ_x|`. -/
theorem abs_riemannZ_px_le {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    |px (riemannZ K γ τ u) x t| ≤ |px u x t| + soundSpeed K γ (τ (x, t)) * |px τ x t| := by
  have hcs : 0 ≤ soundSpeed K γ (τ (x, t)) := by
    rw [soundSpeed_apply]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (h.pos_τ x t ht).le _)
  rw [h.px_riemannZ ht, h.px_phi hγ ht, neg_mul, sub_neg_eq_add]
  calc
    |px u x t + soundSpeed K γ (τ (x, t)) * px τ x t|
        ≤ |px u x t| + |soundSpeed K γ (τ (x, t)) * px τ x t| := abs_add_le _ _
    _ = |px u x t| + soundSpeed K γ (τ (x, t)) * |px τ x t| := by
      rw [abs_mul, abs_of_nonneg hcs]

private lemma abs_le_max_one_mul_add {a u v c C_c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ≤ C_c) (h : a ≤ u + c * v) : a ≤ max 1 C_c * (u + v) := by
  have h1 : u ≤ max 1 C_c * u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C_c) hu
  have h2 : c * v ≤ max 1 C_c * v :=
    mul_le_mul_of_nonneg_right (hc.trans (le_max_right 1 C_c)) hv
  linarith

private lemma tendsto_grad_atTop_of_dom {T C_c : ℝ} {f g : ℝ → ℝ} (hT : 0 < T)
    (hdom : ∀ t ∈ Ico 0 T, f t ≤ max 1 C_c * g t)
    (hf : Tendsto f (nhdsWithin T (Iio T)) atTop) :
    Tendsto g (nhdsWithin T (Iio T)) atTop := by
  set M : ℝ := max 1 C_c
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine tendsto_atTop_mono' (nhdsWithin T (Iio T)) ?_
    (Tendsto.const_mul_atTop (inv_pos.mpr hM_pos) hf)
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have hmul := mul_le_mul_of_nonneg_left (hdom t (Ioo_subset_Ico_self ht))
    (inv_pos.mpr hM_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul

/-- Uniform-sound-speed pointwise domination of `|w_x|` by `max 1 C_c * (|u_x| + |τ_x|)`. -/
theorem abs_riemannW_px_le_mul_grad {K γ α lam T C_c : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T)
    (hc : soundSpeed K γ (τ (x, t)) ≤ C_c) :
    |px (riemannW K γ τ u) x t| ≤ max 1 C_c * (|px u x t| + |px τ x t|) :=
  abs_le_max_one_mul_add (abs_nonneg _) (abs_nonneg _) hc (abs_riemannW_px_le hγ h (x := x) ht)

/-- Uniform-sound-speed pointwise domination of `|z_x|` by `max 1 C_c * (|u_x| + |τ_x|)`. -/
theorem abs_riemannZ_px_le_mul_grad {K γ α lam T C_c : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T)
    (hc : soundSpeed K γ (τ (x, t)) ≤ C_c) :
    |px (riemannZ K γ τ u) x t| ≤ max 1 C_c * (|px u x t| + |px τ x t|) :=
  abs_le_max_one_mul_add (abs_nonneg _) (abs_nonneg _) hc (abs_riemannZ_px_le hγ h (x := x) ht)

/-- Gradient blow-up bridge along a curve `χ`: if `c(τ(χ(t), t)) ≤ C_c` uniformly on `[0, T)` and
`|w_x(χ(t), t)| → +∞` as `t → T⁻`, then `|u_x(χ(t), t)| + |τ_x(χ(t), t)| → +∞` as `t → T⁻`. -/
theorem tendsto_grad_atTop_of_abs_riemannW_atTop {K γ α lam T C_c : ℝ} {τ₀ u₀ χ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hc_bdd : ∀ t ∈ Ico 0 T, soundSpeed K γ (τ (χ t, t)) ≤ C_c)
    (hW : Tendsto (fun t ↦ |px (riemannW K γ τ u) (χ t) t|) (nhdsWithin T (Iio T)) atTop) :
    Tendsto (fun t ↦ |px u (χ t) t| + |px τ (χ t) t|) (nhdsWithin T (Iio T)) atTop :=
  tendsto_grad_atTop_of_dom h.pos_T
    (fun t ht ↦ abs_riemannW_px_le_mul_grad hγ h ht (hc_bdd t ht)) hW

/-- Symmetric gradient blow-up bridge for the backward Riemann invariant `z`: if
`c(τ(χ(t), t)) ≤ C_c` uniformly on `[0, T)` and `|z_x(χ(t), t)| → +∞` as `t → T⁻`, then
`|u_x(χ(t), t)| + |τ_x(χ(t), t)| → +∞` as `t → T⁻`. -/
theorem tendsto_grad_atTop_of_abs_riemannZ_atTop {K γ α lam T C_c : ℝ} {τ₀ u₀ χ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hc_bdd : ∀ t ∈ Ico 0 T, soundSpeed K γ (τ (χ t, t)) ≤ C_c)
    (hZ : Tendsto (fun t ↦ |px (riemannZ K γ τ u) (χ t) t|) (nhdsWithin T (Iio T)) atTop) :
    Tendsto (fun t ↦ |px u (χ t) t| + |px τ (χ t) t|) (nhdsWithin T (Iio T)) atTop :=
  tendsto_grad_atTop_of_dom h.pos_T
    (fun t ht ↦ abs_riemannZ_px_le_mul_grad hγ h ht (hc_bdd t ht)) hZ

/-- Combined gradient blow-up bridge: if `c(τ(χ(t), t)) ≤ C_c` uniformly on `[0, T)` and either
`|w_x(χ(t), t)| → +∞` or `|z_x(χ(t), t)| → +∞` as `t → T⁻`, then
`|u_x(χ(t), t)| + |τ_x(χ(t), t)| → +∞` as `t → T⁻`. -/
theorem tendsto_grad_atTop_of_abs_riemann_atTop {K γ α lam T C_c : ℝ} {τ₀ u₀ χ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hc_bdd : ∀ t ∈ Ico 0 T, soundSpeed K γ (τ (χ t, t)) ≤ C_c)
    (hWZ : Tendsto (fun t ↦ |px (riemannW K γ τ u) (χ t) t|) (nhdsWithin T (Iio T)) atTop ∨
      Tendsto (fun t ↦ |px (riemannZ K γ τ u) (χ t) t|) (nhdsWithin T (Iio T)) atTop) :
    Tendsto (fun t ↦ |px u (χ t) t| + |px τ (χ t) t|) (nhdsWithin T (Iio T)) atTop :=
  hWZ.elim (tendsto_grad_atTop_of_abs_riemannW_atTop hγ h hc_bdd)
    (tendsto_grad_atTop_of_abs_riemannZ_atTop hγ h hc_bdd)

/-- Gradient blow-up bridge from negative divergence `w_x(χ(t), t) → -∞` as `t → T⁻`. -/
theorem tendsto_grad_atTop_of_riemannW_atBot {K γ α lam T C_c : ℝ} {τ₀ u₀ χ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hc_bdd : ∀ t ∈ Ico 0 T, soundSpeed K γ (τ (χ t, t)) ≤ C_c)
    (hW : Tendsto (fun t ↦ px (riemannW K γ τ u) (χ t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (χ t) t| + |px τ (χ t) t|) (nhdsWithin T (Iio T)) atTop :=
  tendsto_grad_atTop_of_abs_riemannW_atTop hγ h hc_bdd (tendsto_abs_atBot_atTop.comp hW)

/-- Gradient blow-up bridge from negative divergence `z_x(χ(t), t) → -∞` as `t → T⁻`. -/
theorem tendsto_grad_atTop_of_riemannZ_atBot {K γ α lam T C_c : ℝ} {τ₀ u₀ χ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hc_bdd : ∀ t ∈ Ico 0 T, soundSpeed K γ (τ (χ t, t)) ≤ C_c)
    (hZ : Tendsto (fun t ↦ px (riemannZ K γ τ u) (χ t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (χ t) t| + |px τ (χ t) t|) (nhdsWithin T (Iio T)) atTop :=
  tendsto_grad_atTop_of_abs_riemannZ_atTop hγ h hc_bdd (tendsto_abs_atBot_atTop.comp hZ)

end Papers.arxiv_2201_07957

end
