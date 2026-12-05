module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.HopfLaxLimits
public import Papers.arxiv_2209_07142.DistributionBridge

/-!
# Case 1 Vanishing-Viscosity and Distributional Limits (`u_a < 0`, `u_b > 0`)

This module formalizes the Case 1 (`u_a < 0`, `u_b > 0`) vanishing-viscosity limits of the
two-point-source adhesion system in Abhishek Das's paper `arXiv:2209.07142v1` under standard Lean
axioms:

1. Five-region pointwise convergence of `(viscousVelocity, viscousPotentialR)` across
   `(-∞, a)`, `(a, c)`, `(c, b)`, `(b, d)`, and `(d, ∞)`.
2. Almost-everywhere convergence on `ℝ` for every `t > 0` of `viscousVelocity` to `case1Velocity`
   and of `viscousPotentialR` to `twoJumpPotential` along `case1GammaC` and `case1GammaD`.
3. Distributional convergence of the viscous density `viscousDensity` to `twoDeltaDensityPairing`
   and of `Distribution.lineDerivCLM (1, 0)` of `viscousPotentialR` to `twoDeltaDensityDist` on
   `upperHalfPlane`.

## Main declarations

* `Papers.arxiv_2209_07142.case1_limit_region1`,
  `Papers.arxiv_2209_07142.case1_limit_region2`,
  `Papers.arxiv_2209_07142.case1_limit_region3`,
  `Papers.arxiv_2209_07142.case1_limit_region4`,
  `Papers.arxiv_2209_07142.case1_limit_region5`: five-region pointwise limits as `ε → 0⁺`.
* `Papers.arxiv_2209_07142.case1_tendsto_velocity_ae`,
  `Papers.arxiv_2209_07142.case1_tendsto_potentialR_ae`: global a.e. vanishing-viscosity limits.
* `Papers.arxiv_2209_07142.case1_tendsto_twoDeltaDensityPairing`,
  `Papers.arxiv_2209_07142.case1_tendsto_twoDeltaDensityDist`: distributional density limits.

## Source correspondence

* `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v1`):
  Case 1 curves and solution structure (lines 319–350) and five-region limit evaluation
  (lines 1127–1351).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Distributions Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Five-Region Pointwise Limits -/

section RegionLimits

private lemma case1_expMid_lt_expLeft_of_Ioo {a b u_a x t : ℝ}
    (hax : a < x) (hxb : x < b) (hua : u_a < 0) (ht : 0 < t) :
    expMid a b u_a x t < expLeft a x t := by
  rw [expMid_lt_expLeft_of_Ioo hax hxb ht]
  nlinarith [sq_nonneg (x - a), mul_neg_of_neg_of_pos hua ht]

private lemma case1_expMid_lt_expRight_of_Ioo {a b u_a u_b x t : ℝ}
    (hax : a < x) (hxb : x < b) (hub : 0 < u_b) (ht : 0 < t) :
    expMid a b u_a x t < expRight b u_a u_b x t := by
  rw [expMid_lt_expRight_of_Ioo hax hxb ht]
  nlinarith [sq_nonneg (b - x), mul_pos hub ht]

private lemma case1_expMid_lt_expLeft_of_gt {a b u_a x t : ℝ}
    (hab : a < b) (hbx : b < x) (hua : u_a < 0) (ht : 0 < t) :
    expMid a b u_a x t < expLeft a x t := by
  rw [expMid_lt_expLeft_of_gt hab hbx ht]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hneg : (u_a / (b - a)) * t < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hua hba) ht
  linarith

private lemma case1_limit_gt_b {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hbx : b < x) (hxd : x ≠ d)
    (hua : u_a < 0) (hub : 0 < u_b) (ht : 0 < t)
    (hgb : x ≠ case1GammaB b u_b t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < case1GammaB b u_b t then ((x - b) / t, ρ_c)
        else ((0 : ℝ), if x < d then ρ_c else ρ_c + ρ_d))) := by
  have hab : a < b := hac.trans hcb
  have hax : a < x := hab.trans hbx
  have hcx : c < x := hcb.trans hbx
  have hML : expMid a b u_a x t < expLeft a x t :=
    case1_expMid_lt_expLeft_of_gt hab hbx hua ht
  have hxb_nn : 0 ≤ x - b := (sub_pos.mpr hbx).le
  have hsq_nn : 0 ≤ Real.sqrt (2 * u_b * t) := Real.sqrt_nonneg _
  rcases lt_or_gt_of_ne hgb with hlt | hgt
  · have hlt' : x - b < Real.sqrt (2 * u_b * t) := by
      rw [case1GammaB_def] at hlt
      linarith
    have hsq : (x - b) ^ 2 < 2 * u_b * t := by
      have h1 := sq_lt_sq' (by linarith) hlt'
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hMR : expMid a b u_a x t < expRight b u_a u_b x t :=
      (expMid_lt_expRight_of_gt hab hbx ht).mpr hsq
    have hlim := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hcx.ne' hbx.ne' hxd hML hMR
    simp only [not_lt.mpr hax.le, not_lt.mpr hbx.le, not_lt.mpr hcx.le, ↓reduceIte] at hlim
    simpa only [hlt, ↓reduceIte] using hlim.1.prodMk_nhds hlim.2
  · have hgt' : Real.sqrt (2 * u_b * t) < x - b := by
      rw [case1GammaB_def] at hgt
      linarith
    have hsq : 2 * u_b * t < (x - b) ^ 2 := by
      have h1 := sq_lt_sq' (by linarith) hgt'
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hRM : expRight b u_a u_b x t < expMid a b u_a x t :=
      (expRight_lt_expMid_of_gt hab hbx ht).mpr hsq
    have hRL : expRight b u_a u_b x t < expLeft a x t := hRM.trans hML
    have hlim := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hcx.ne' hbx.ne' hxd hRL hRM
    simp only [not_lt.mpr hbx.le, ↓reduceIte] at hlim
    simpa only [not_lt.mpr hgt.le, ↓reduceIte] using hlim.1.prodMk_nhds hlim.2

/-- Case 1 (`u_a < 0`, `u_b > 0`) vanishing-viscosity limit in Region 1 (`x < a`,
`x ≠ case1GammaA a u_a t`). -/
theorem case1_limit_region1 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hxa : x < a) (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : u_a < 0) (hub : 0 < u_b) (ht : 0 < t)
    (hga : x ≠ case1GammaA a u_a t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < case1GammaA a u_a t then ((0 : ℝ), (0 : ℝ)) else ((x - a) / t, 0))) := by
  have hab : a < b := hac.trans hcb
  have hxc : x < c := hxa.trans hac
  have hxb : x < b := hxa.trans hab
  have hxd : x < d := hxb.trans hbd
  have hMR : expMid a b u_a x t < expRight b u_a u_b x t := by
    rw [expMid_lt_expRight_of_lt hab hxa ht]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hpos : 0 < (u_b / (b - a)) * t := mul_pos (div_pos hub hba) ht
    linarith
  have hax_nn : 0 ≤ a - x := (sub_pos.mpr hxa).le
  have hsq_nn : 0 ≤ Real.sqrt (-2 * u_a * t) := Real.sqrt_nonneg _
  rcases lt_or_gt_of_ne hga with hlt | hgt
  · have hlt' : Real.sqrt (-2 * u_a * t) < a - x := by
      rw [case1GammaA_def] at hlt
      linarith
    have hsq : -2 * u_a * t < (a - x) ^ 2 := by
      have h1 := sq_lt_sq' (by linarith) hlt'
      rwa [Real.sq_sqrt (by nlinarith)] at h1
    have hLM : expLeft a x t < expMid a b u_a x t :=
      (expLeft_lt_expMid_of_lt hxa ht).mpr hsq
    have hLR : expLeft a x t < expRight b u_a u_b x t := hLM.trans hMR
    have hlim := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hxa.ne hxc.ne hxb.ne hxd.ne hLM hLR
    simp only [hxa, ↓reduceIte] at hlim
    simpa only [hlt, ↓reduceIte] using hlim.1.prodMk_nhds hlim.2
  · have hgt' : a - x < Real.sqrt (-2 * u_a * t) := by
      rw [case1GammaA_def] at hgt
      linarith
    have hsq : (a - x) ^ 2 < -2 * u_a * t := by
      have h1 := sq_lt_sq' (by linarith) hgt'
      rwa [Real.sq_sqrt (by nlinarith)] at h1
    have hML : expMid a b u_a x t < expLeft a x t :=
      (expMid_lt_expLeft_of_lt hxa ht).mpr hsq
    have hlim := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hxa.ne hxc.ne hxb.ne hxd.ne hML hMR
    simp only [hxa, hxc, ↓reduceIte] at hlim
    simpa only [not_lt.mpr hgt.le, ↓reduceIte] using hlim.1.prodMk_nhds hlim.2

/-- Case 1 (`u_a < 0`, `u_b > 0`) vanishing-viscosity limit in Region 2 (`a < x < c`). -/
theorem case1_limit_region2 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hax : a < x) (hxc : x < c) (hcb : c < b) (hbd : b < d)
    (hua : u_a < 0) (hub : 0 < u_b) (ht : 0 < t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 ((0 : ℝ), (0 : ℝ))) := by
  have hac : a < c := hax.trans hxc
  have hxb : x < b := hxc.trans hcb
  have hxd : x < d := hxb.trans hbd
  have hlim := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
    hax.ne' hxc.ne hxb.ne hxd.ne
    (case1_expMid_lt_expLeft_of_Ioo hax hxb hua ht)
    (case1_expMid_lt_expRight_of_Ioo hax hxb hub ht)
  simp only [not_lt.mpr hax.le, hxb, hxc, ↓reduceIte] at hlim
  exact hlim.1.prodMk_nhds hlim.2

/-- Case 1 (`u_a < 0`, `u_b > 0`) vanishing-viscosity limit in Region 3 (`c < x < b`). -/
theorem case1_limit_region3 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcx : c < x) (hxb : x < b) (hbd : b < d)
    (hua : u_a < 0) (hub : 0 < u_b) (ht : 0 < t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 ((0 : ℝ), ρ_c)) := by
  have hax : a < x := hac.trans hcx
  have hcb : c < b := hcx.trans hxb
  have hxd : x < d := hxb.trans hbd
  have hlim := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
    hax.ne' hcx.ne' hxb.ne hxd.ne
    (case1_expMid_lt_expLeft_of_Ioo hax hxb hua ht)
    (case1_expMid_lt_expRight_of_Ioo hax hxb hub ht)
  simp only [not_lt.mpr hax.le, hxb, not_lt.mpr hcx.le, ↓reduceIte] at hlim
  exact hlim.1.prodMk_nhds hlim.2

/-- Case 1 (`u_a < 0`, `u_b > 0`) vanishing-viscosity limit in Region 4 (`b < x < d`,
`x ≠ case1GammaB b u_b t`). -/
theorem case1_limit_region4 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbx : b < x) (hxd : x < d)
    (hua : u_a < 0) (hub : 0 < u_b) (ht : 0 < t)
    (hgb : x ≠ case1GammaB b u_b t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < case1GammaB b u_b t then ((x - b) / t, ρ_c) else ((0 : ℝ), ρ_c))) := by
  have hlim := case1_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb (hbx.trans hxd) hbx hxd.ne hua hub ht hgb
  simpa only [hxd, ↓reduceIte] using hlim

/-- Case 1 (`u_a < 0`, `u_b > 0`) vanishing-viscosity limit in Region 5 (`d < x`,
`x ≠ case1GammaB b u_b t`). -/
theorem case1_limit_region5 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hdx : d < x)
    (hua : u_a < 0) (hub : 0 < u_b) (ht : 0 < t)
    (hgb : x ≠ case1GammaB b u_b t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < case1GammaB b u_b t then ((x - b) / t, ρ_c) else ((0 : ℝ), ρ_c + ρ_d))) := by
  have hlim := case1_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd (hbd.trans hdx) hdx.ne' hua hub ht hgb
  simpa only [not_lt.mpr hdx.le, ↓reduceIte] using hlim

end RegionLimits

/-! ### 2. Global Almost-Everywhere Vanishing-Viscosity Limits -/

section GlobalAELimits

private lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hc).elim

private lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h ↦ (hc h).elim

private lemma tendsto_fst_of_prod {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) l (𝓝 (a, b))) : Tendsto f l (𝓝 a) :=
  (continuous_fst.tendsto (a, b)).comp h

private lemma tendsto_snd_of_prod {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) l (𝓝 (a, b))) : Tendsto g l (𝓝 b) :=
  (continuous_snd.tendsto (a, b)).comp h

private lemma tendsto_fst_ite {f g : ℝ → ℝ} {c : Prop} [Decidable c] {a₁ b₁ a₂ b₂ : ℝ}
    {l : Filter ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) l (𝓝 (if c then (a₁, b₁) else (a₂, b₂)))) :
    Tendsto f l (𝓝 (if c then a₁ else a₂)) := by
  by_cases hc : c
  · rw [ite_pos' hc] at h ⊢
    exact tendsto_fst_of_prod h
  · rw [ite_neg' hc] at h ⊢
    exact tendsto_fst_of_prod h

private lemma tendsto_snd_ite {f g : ℝ → ℝ} {c : Prop} [Decidable c] {a₁ b₁ a₂ b₂ : ℝ}
    {l : Filter ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) l (𝓝 (if c then (a₁, b₁) else (a₂, b₂)))) :
    Tendsto g l (𝓝 (if c then b₁ else b₂)) := by
  by_cases hc : c
  · rw [ite_pos' hc] at h ⊢
    exact tendsto_snd_of_prod h
  · rw [ite_neg' hc] at h ⊢
    exact tendsto_snd_of_prod h

/-- Global a.e. vanishing-viscosity convergence of `viscousVelocity` to `case1Velocity` in Case 1
(`u_a < 0`, `u_b > 0`). -/
theorem case1_tendsto_velocity_ae {a b u_a u_b : ℝ}
    (hab : a < b) (hua : u_a < 0) (hub : 0 < u_b) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (case1Velocity a b u_a u_b x t)) := by
  intro t ht
  set c := (a + b) / 2
  set d := b + 1
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have hbd : b < d := by dsimp only [d]; linarith
  let S : Set ℝ := {a, c, b, d, case1GammaA a u_a t, case1GammaB b u_b t}
  refine ae_of_finite_exceptions (S := S) (by simp [S]) fun x hx ↦ ?_
  have hxa : x ≠ a := fun h ↦ hx (by simp [S, h])
  have hxc : x ≠ c := fun h ↦ hx (by simp [S, h])
  have hxb : x ≠ b := fun h ↦ hx (by simp [S, h])
  have hxd : x ≠ d := fun h ↦ hx (by simp [S, h])
  have hga : x ≠ case1GammaA a u_a t := fun h ↦ hx (by simp [S, h])
  have hgb : x ≠ case1GammaB b u_b t := fun h ↦ hx (by simp [S, h])
  rcases lt_or_gt_of_ne hxa with hlt_a | hgt_a
  · have h1 := case1_limit_region1 (ρ_c := 0) (ρ_d := 0) hlt_a hac hcb hbd hua hub ht hga
    have hnot_b : ¬ (b < x ∧ x < case1GammaB b u_b t) :=
      fun h ↦ not_lt_of_gt (hlt_a.trans hab) h.1
    rw [case1Velocity_def]
    rcases lt_or_gt_of_ne hga with hlt_ga | hgt_ga
    · have hnot_a : ¬ (case1GammaA a u_a t < x ∧ x < a) := fun h ↦ not_lt_of_gt hlt_ga h.1
      rw [ite_pos' hlt_ga] at h1
      rw [ite_neg' hnot_a, ite_neg' hnot_b]
      exact tendsto_fst_of_prod h1
    · rw [ite_neg' (not_lt_of_gt hgt_ga)] at h1
      rw [ite_pos' ⟨hgt_ga, hlt_a⟩]
      exact tendsto_fst_of_prod h1
  · have hnot_a : ¬ (case1GammaA a u_a t < x ∧ x < a) := fun h ↦ not_lt_of_gt hgt_a h.2
    rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
    · have hnot_b : ¬ (b < x ∧ x < case1GammaB b u_b t) := fun h ↦ not_lt_of_gt hlt_b h.1
      rw [case1Velocity_def, ite_neg' hnot_a, ite_neg' hnot_b]
      rcases lt_or_gt_of_ne hxc with hlt_c | hgt_c
      · exact tendsto_fst_of_prod
          (case1_limit_region2 (ρ_c := 0) (ρ_d := 0) hgt_a hlt_c hcb hbd hua hub ht)
      · exact tendsto_fst_of_prod
          (case1_limit_region3 (ρ_c := 0) (ρ_d := 0) hac hgt_c hlt_b hbd hua hub ht)
    · have hv : Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
          (𝓝 (if x < case1GammaB b u_b t then (x - b) / t else 0)) := by
        rcases lt_or_gt_of_ne hxd with hlt_d | hgt_d
        · exact tendsto_fst_ite
            (case1_limit_region4 (ρ_c := 0) (ρ_d := 0) hac hcb hgt_b hlt_d hua hub ht hgb)
        · exact tendsto_fst_ite
            (case1_limit_region5 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hgt_d hua hub ht hgb)
      rw [case1Velocity_def, ite_neg' hnot_a]
      rcases lt_or_gt_of_ne hgb with hlt_gb | hgt_gb
      · rw [ite_pos' hlt_gb] at hv
        rwa [ite_pos' ⟨hgt_b, hlt_gb⟩]
      · have hnot_b : ¬ (b < x ∧ x < case1GammaB b u_b t) := fun h ↦ not_lt_of_gt hgt_gb h.2
        rw [ite_neg' (not_lt_of_gt hgt_gb)] at hv
        rwa [ite_neg' hnot_b]

/-- Global a.e. vanishing-viscosity convergence of `viscousPotentialR` to the Case 1 two-jump
potential along `case1GammaC` and `case1GammaD`. -/
theorem case1_tendsto_potentialR_ae {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : 0 < u_b) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (twoJumpPotential ρ_c ρ_d (case1GammaC c t) (case1GammaD b d u_b t) x)) := by
  intro t ht
  let S : Set ℝ := {a, c, b, d, case1GammaA a u_a t, case1GammaB b u_b t}
  refine ae_of_finite_exceptions (S := S) (by simp [S]) fun x hx ↦ ?_
  have hxa : x ≠ a := fun h ↦ hx (by simp [S, h])
  have hxc : x ≠ c := fun h ↦ hx (by simp [S, h])
  have hxb : x ≠ b := fun h ↦ hx (by simp [S, h])
  have hxd : x ≠ d := fun h ↦ hx (by simp [S, h])
  have hga : x ≠ case1GammaA a u_a t := fun h ↦ hx (by simp [S, h])
  have hgb : x ≠ case1GammaB b u_b t := fun h ↦ hx (by simp [S, h])
  have hc_eq : case1GammaC c t = c := case1GammaC_def c t
  rcases lt_or_gt_of_ne hxa with hlt_a | hgt_a
  · have hlim := tendsto_snd_ite
      (case1_limit_region1 (ρ_c := ρ_c) (ρ_d := ρ_d) hlt_a hac hcb hbd hua hub ht hga)
    rw [ite_self] at hlim
    have hxc' : x < case1GammaC c t := by rw [hc_eq]; exact hlt_a.trans hac
    rwa [twoJumpPotential_of_lt_left hxc']
  · rcases lt_or_gt_of_ne hxc with hlt_c | hgt_c
    · have hlim := tendsto_snd_of_prod
        (case1_limit_region2 (ρ_c := ρ_c) (ρ_d := ρ_d) hgt_a hlt_c hcb hbd hua hub ht)
      have hxc' : x < case1GammaC c t := by rw [hc_eq]; exact hlt_c
      rwa [twoJumpPotential_of_lt_left hxc']
    · have hcx_le : case1GammaC c t ≤ x := by rw [hc_eq]; exact hgt_c.le
      rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
      · have hlim := tendsto_snd_of_prod
          (case1_limit_region3 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hgt_c hlt_b hbd hua hub ht)
        have hxd' : x < case1GammaD b d u_b t := by
          rw [case1GammaD_def]
          split_ifs
          · exact hlt_b.trans hbd
          · linarith [Real.sqrt_nonneg (2 * u_b * t)]
        rwa [twoJumpPotential_of_mem_Ico hcx_le hxd']
      · rcases lt_or_gt_of_ne hxd with hlt_d | hgt_d
        · have hlim := tendsto_snd_ite
            (case1_limit_region4 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hgt_b hlt_d hua hub ht hgb)
          rw [ite_self] at hlim
          have hxd' : x < case1GammaD b d u_b t := by
            rw [case1GammaD_def]
            split_ifs with htd
            · exact hlt_d
            · have htd' : (d - b) ^ 2 / (2 * u_b) < t := not_le.mp htd
              have hsq : (d - b) ^ 2 < 2 * u_b * t := by
                linarith [(div_lt_iff₀ (by positivity : 0 < 2 * u_b)).mp htd']
              have hrt : d - b < Real.sqrt (2 * u_b * t) := by
                rw [← Real.sqrt_sq (sub_pos.mpr hbd).le]
                exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
              linarith
          rwa [twoJumpPotential_of_mem_Ico hcx_le hxd']
        · have h1 := case1_limit_region5 (ρ_c := ρ_c) (ρ_d := ρ_d)
            hac hcb hbd hgt_d hua hub ht hgb
          rcases lt_or_gt_of_ne hgb with hlt_gb | hgt_gb
          · have htd : (d - b) ^ 2 / (2 * u_b) < t := by
              rw [case1GammaB_def] at hlt_gb
              have hsub : d - b < Real.sqrt (2 * u_b * t) := by linarith
              have hsq : (d - b) ^ 2 < 2 * u_b * t := by
                have h1 := sq_lt_sq' (by linarith [sub_pos.mpr hbd]) hsub
                rwa [Real.sq_sqrt (by positivity)] at h1
              exact (div_lt_iff₀ (by positivity : 0 < 2 * u_b)).mpr (by linarith)
            have hxd' : x < case1GammaD b d u_b t := by
              rw [case1GammaD_of_gt htd, ← case1GammaB_def]
              exact hlt_gb
            rw [ite_pos' hlt_gb] at h1
            rw [twoJumpPotential_of_mem_Ico hcx_le hxd']
            exact tendsto_snd_of_prod h1
          · have hdx' : case1GammaD b d u_b t ≤ x := by
              rw [case1GammaD_def]
              split_ifs
              · exact hgt_d.le
              · rw [← case1GammaB_def]; exact hgt_gb.le
            have hcd : case1GammaC c t ≤ case1GammaD b d u_b t :=
              case1GammaC_le_case1GammaD hcb hbd
            rw [ite_neg' (not_lt_of_gt hgt_gb)] at h1
            rw [twoJumpPotential_of_le_right hcd hdx']
            exact tendsto_snd_of_prod h1

end GlobalAELimits

/-! ### 3. Distributional Density Limits -/

section DistributionalLimits

/-- Vanishing-viscosity distributional limit of `viscousDensity` to `twoDeltaDensityPairing` in
Case 1 (`u_a < 0`, `u_b > 0`) against any compactly supported `C¹` test function `φ`. -/
theorem case1_tendsto_twoDeltaDensityPairing {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : 0 < u_b)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ),
        ∫ x : ℝ, viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * φ x t)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityPairing ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b) φ)) := by
  simp_rw [viscousDensity_def]
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_twoDeltaDensity_of_tendsto_potential
    (measurable_case1GammaC c) (measurable_case1GammaD b d u_b)
    (fun _ _ ↦ case1GammaC_le_case1GammaD hcb hbd)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε)
    (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case1_tendsto_potentialR_ae hac hcb hbd hua hub)
    (fun _ _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ x)
    hφ_cd hφ_supp

/-- Vanishing-viscosity distributional limit in Mathlib's `𝓓'(upperHalfPlane, ℝ)` for Case 1
(`u_a < 0`, `u_b > 0`). -/
theorem case1_tendsto_twoDeltaDensityDist {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : 0 < u_b)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane
          (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε)) volume ⊤) φ)
      (𝓝[>] 0)
      (𝓝 (twoDeltaDensityDist ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b)
        (measurable_case1GammaC c) (measurable_case1GammaD b d u_b) φ)) := by
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_lineDeriv_ofFun_twoDeltaDensity
    (measurable_case1GammaC c) (measurable_case1GammaD b d u_b)
    (fun _ _ ↦ case1GammaC_le_case1GammaD hcb hbd)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε)
    (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case1_tendsto_potentialR_ae hac hcb hbd hua hub)
    (fun _ _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ x)
    φ

end DistributionalLimits

end Papers.arxiv_2209_07142

end
