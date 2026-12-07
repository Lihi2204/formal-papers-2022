module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v2),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.HopfLaxLimits
public import Papers.arxiv_2209_07142.CurvesCase56
public import Papers.arxiv_2209_07142.DistributionBridge

/-!
# Case 6 Vanishing-Viscosity Pointwise, A.E., and Distributional Limits

This module formalizes Case 6 (`u_a < 0`, `u_b < 0`) of Abhishek Das's paper `arXiv:2209.07142v2`:

1. The five-region pointwise vanishing-viscosity limits of `(viscousVelocity, viscousPotentialR)`
   (`case6_limit_region1` through `case6_limit_region5`).
2. The global almost-everywhere limits for `viscousVelocity` (`case6_tendsto_velocity_ae`) and
   `viscousPotentialR` (`case6_tendsto_potentialR_ae`) across all switching regimes separated by
   `case6Ta2` and `case6Ta1`.
3. The spacetime distributional density convergence both in `twoDeltaDensityPairing`
   (`case6_tendsto_twoDeltaDensityPairing`) and in Mathlib's `𝓓'(upperHalfPlane, ℝ)`
   (`case6_tendsto_twoDeltaDensityDist`).

## Main declarations

* `Papers.arxiv_2209_07142.case6_limit_region1`,
  `Papers.arxiv_2209_07142.case6_limit_region2`,
  `Papers.arxiv_2209_07142.case6_limit_region3`,
  `Papers.arxiv_2209_07142.case6_limit_region4`,
  `Papers.arxiv_2209_07142.case6_limit_region5`:
  five-region pointwise vanishing-viscosity limits for Case 6.
* `Papers.arxiv_2209_07142.case6_tendsto_velocity_ae`,
  `Papers.arxiv_2209_07142.case6_tendsto_potentialR_ae`:
  global a.e. convergence at every `t > 0` to `case6Velocity` and `twoJumpPotential` along
  `case6GammaC` and `case6GammaD`.
* `Papers.arxiv_2209_07142.case6_tendsto_twoDeltaDensityPairing`,
  `Papers.arxiv_2209_07142.case6_tendsto_twoDeltaDensityDist`:
  distributional convergence of `viscousDensity` and `Distribution.lineDerivCLM (1, 0)` of
  `viscousPotentialR` to `ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v2`): Case 6 curves and theorem statement (lines 736–799) and Case 6
  vanishing-viscosity limit proof across all five regions (lines 2589–2853).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Distributions Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Region Exponent Helpers for Case 6 -/

section Helpers

private lemma case6_expLeft_lt_expMid_of_lt {a b u_a x t : ℝ} (hua : u_a < 0) (ht : 0 < t)
    (hxa : x < a) (hlt : x < a - Real.sqrt (-2 * u_a * t)) :
    expLeft a x t < expMid a b u_a x t := by
  rw [expLeft_lt_expMid_of_lt hxa ht]
  have hs : Real.sqrt (-2 * u_a * t) < a - x := by linarith
  have hsq : (Real.sqrt (-2 * u_a * t)) ^ 2 < (a - x) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (-2 * u_a * t)]) hs
  rwa [Real.sq_sqrt (by nlinarith)] at hsq

private lemma case6_expMid_lt_expLeft_of_lt {a b u_a x t : ℝ} (ht : 0 < t)
    (hxa : x < a) (hgt : a - Real.sqrt (-2 * u_a * t) < x) :
    expMid a b u_a x t < expLeft a x t := by
  rw [expMid_lt_expLeft_of_lt hxa ht]
  exact (Real.lt_sqrt (sub_pos.mpr hxa).le).mp (by linarith)

private lemma case6_expLeft_lt_expRight_of_lt {a b u_a u_b x t : ℝ} (hab : a < b)
    (hua : u_a < 0) (hub : u_b < 0) (ht : 0 < t)
    (hxa : x < a) (hlt : x < b - Real.sqrt (-2 * (u_a + u_b) * t)) :
    expLeft a x t < expRight b u_a u_b x t := by
  rw [expLeft_lt_expRight_of_lt hab hxa ht]
  have hs : Real.sqrt (-2 * (u_a + u_b) * t) < b - x := by linarith
  have hsq : (Real.sqrt (-2 * (u_a + u_b) * t)) ^ 2 < (b - x) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]) hs
  rwa [Real.sq_sqrt (by nlinarith)] at hsq

private lemma case6_expRight_lt_expLeft_of_lt {a b u_a u_b x t : ℝ} (hab : a < b) (ht : 0 < t)
    (hxa : x < a) (hgt : b - Real.sqrt (-2 * (u_a + u_b) * t) < x) :
    expRight b u_a u_b x t < expLeft a x t := by
  rw [expRight_lt_expLeft_of_lt hab hxa ht]
  exact (Real.lt_sqrt (sub_pos.mpr (hxa.trans hab)).le).mp (by linarith)

private lemma case6_region1_third_branch {a b u_a u_b x t : ℝ}
    (hpa : x ≠ a - Real.sqrt (-2 * u_a * t))
    (hpb : x ≠ b - Real.sqrt (-2 * (u_a + u_b) * t))
    (hl : x ≠ (a + b) / 2 + (u_b / (b - a)) * t)
    (hnot1 : ¬ x < min (a - Real.sqrt (-2 * u_a * t)) (b - Real.sqrt (-2 * (u_a + u_b) * t)))
    (hnot2 : ¬ ((b - Real.sqrt (-2 * (u_a + u_b) * t) < x ∧
        x < a - Real.sqrt (-2 * u_a * t)) ∨
      max (a - Real.sqrt (-2 * u_a * t))
        (max (b - Real.sqrt (-2 * (u_a + u_b) * t)) ((a + b) / 2 + (u_b / (b - a)) * t)) < x)) :
    (a - Real.sqrt (-2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * (u_a + u_b) * t)) ∨
      (max (a - Real.sqrt (-2 * u_a * t)) (b - Real.sqrt (-2 * (u_a + u_b) * t)) < x ∧
        x < (a + b) / 2 + (u_b / (b - a)) * t) := by
  rcases lt_or_gt_of_ne hpa with hxa | hax
  · rcases lt_or_gt_of_ne hpb with hxb | hbx
    · exact absurd (lt_min hxa hxb) hnot1
    · exact absurd (Or.inl ⟨hbx, hxa⟩) hnot2
  · rcases lt_or_gt_of_ne hpb with hxb | hbx
    · exact Or.inl ⟨hax, hxb⟩
    · rcases lt_or_gt_of_ne hl with hxl | hlx
      · exact Or.inr ⟨max_lt hax hbx, hxl⟩
      · exact absurd (Or.inr (max_lt hax (max_lt hbx hlx))) hnot2

private lemma case6_expMid_lt_expLeft_of_Ioo {a b u_a x t : ℝ} (hua : u_a < 0) (ht : 0 < t)
    (hax : a < x) (hxb : x < b) :
    expMid a b u_a x t < expLeft a x t := by
  rw [expMid_lt_expLeft_of_Ioo hax hxb ht]
  have hsq : 0 < (x - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hax)
  linarith [mul_neg_of_neg_of_pos hua ht]

private lemma case6_expMid_lt_expRight_of_Ioo {a b u_a u_b x t : ℝ} (hub : u_b < 0) (ht : 0 < t)
    (hax : a < x) (hxb : x < b) (hlt : x < b - Real.sqrt (-2 * u_b * t)) :
    expMid a b u_a x t < expRight b u_a u_b x t := by
  rw [expMid_lt_expRight_of_Ioo hax hxb ht]
  have hs : Real.sqrt (-2 * u_b * t) < b - x := by linarith
  have hsq : (Real.sqrt (-2 * u_b * t)) ^ 2 < (b - x) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (-2 * u_b * t)]) hs
  rwa [Real.sq_sqrt (by nlinarith)] at hsq

private lemma case6_expRight_lt_expMid_of_Ioo {a b u_a u_b x t : ℝ} (ht : 0 < t)
    (hax : a < x) (hxb : x < b) (hgt : b - Real.sqrt (-2 * u_b * t) < x) :
    expRight b u_a u_b x t < expMid a b u_a x t := by
  rw [expRight_lt_expMid_of_Ioo hax hxb ht]
  exact (Real.lt_sqrt (sub_pos.mpr hxb).le).mp (by linarith)

private lemma tendsto_fst_prod {f g : ℝ → ℝ} {p : ℝ × ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) (𝓝[>] 0) (𝓝 p)) :
    Tendsto f (𝓝[>] 0) (𝓝 p.1) :=
  (continuous_fst.tendsto p).comp h

private lemma tendsto_snd_prod {f g : ℝ → ℝ} {p : ℝ × ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) (𝓝[>] 0) (𝓝 p)) :
    Tendsto g (𝓝[>] 0) (𝓝 p.2) :=
  (continuous_snd.tendsto p).comp h

end Helpers

/-! ### 2. Five-Region Pointwise Limits for Case 6 -/

section RegionLimits

/-- Region 1 (`x < a`) pointwise vanishing-viscosity limit for Case 6. -/
theorem case6_limit_region1 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hxa : x < a)
    (hpa : x ≠ a - Real.sqrt (-2 * u_a * t))
    (hpb : x ≠ b - Real.sqrt (-2 * (u_a + u_b) * t))
    (hl : x ≠ (a + b) / 2 + (u_b / (b - a)) * t) :
    let p_a := a - Real.sqrt (-2 * u_a * t)
    let p_b := b - Real.sqrt (-2 * (u_a + u_b) * t)
    let l := (a + b) / 2 + (u_b / (b - a)) * t
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < min p_a p_b then (0, 0)
        else if (p_b < x ∧ x < p_a) ∨ max p_a (max p_b l) < x then ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  dsimp only
  have hab : a < b := hac.trans hcb
  have hxc : x < c := hxa.trans hac
  have hxb : x < b := hxa.trans hab
  have hxd : x < d := hxb.trans hbd
  by_cases hc1 : x < min (a - Real.sqrt (-2 * u_a * t)) (b - Real.sqrt (-2 * (u_a + u_b) * t))
  · simp only [hc1, ↓reduceIte]
    have h01 := case6_expLeft_lt_expMid_of_lt (b := b) hua ht hxa
      (lt_of_lt_of_le hc1 (min_le_left _ _))
    have h02 := case6_expLeft_lt_expRight_of_lt hab hua hub ht hxa
      (lt_of_lt_of_le hc1 (min_le_right _ _))
    have hv := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hxa.ne hxc.ne hxb.ne hxd.ne h01 h02
    simpa only [hxa, ↓reduceIte] using hv.1.prodMk_nhds hv.2
  · by_cases hc2 : (b - Real.sqrt (-2 * (u_a + u_b) * t) < x ∧
        x < a - Real.sqrt (-2 * u_a * t)) ∨
      max (a - Real.sqrt (-2 * u_a * t))
        (max (b - Real.sqrt (-2 * (u_a + u_b) * t)) ((a + b) / 2 + (u_b / (b - a)) * t)) < x
    · simp only [hc1, hc2, ↓reduceIte]
      have h20 : expRight b u_a u_b x t < expLeft a x t := by
        rcases hc2 with h | h
        · exact case6_expRight_lt_expLeft_of_lt hab ht hxa h.1
        · exact case6_expRight_lt_expLeft_of_lt hab ht hxa
            (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h)
      have h21 : expRight b u_a u_b x t < expMid a b u_a x t := by
        rcases hc2 with h | h
        · exact h20.trans (case6_expLeft_lt_expMid_of_lt hua ht hxa h.2)
        · exact (expRight_lt_expMid_of_lt hab hxa ht).mpr
            (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) h)
      have hv := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
        hxa.ne hxc.ne hxb.ne hxd.ne h20 h21
      simpa only [hxb, hxd, ↓reduceIte] using hv.1.prodMk_nhds hv.2
    · simp only [hc1, hc2, ↓reduceIte]
      have hc3 := case6_region1_third_branch hpa hpb hl hc1 hc2
      have h10 : expMid a b u_a x t < expLeft a x t := by
        rcases hc3 with h | h
        · exact case6_expMid_lt_expLeft_of_lt ht hxa h.1
        · exact case6_expMid_lt_expLeft_of_lt ht hxa (lt_of_le_of_lt (le_max_left _ _) h.1)
      have h12 : expMid a b u_a x t < expRight b u_a u_b x t := by
        rcases hc3 with h | h
        · exact h10.trans (case6_expLeft_lt_expRight_of_lt hab hua hub ht hxa h.2)
        · exact (expMid_lt_expRight_of_lt hab hxa ht).mpr h.2
      have hv := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
        hxa.ne hxc.ne hxb.ne hxd.ne h10 h12
      simpa only [hxa, hxc, ↓reduceIte] using hv.1.prodMk_nhds hv.2

private lemma case6_limit_Ioo {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hax : a < x) (hxc : x ≠ c) (hxb : x < b)
    (hqb : x ≠ b - Real.sqrt (-2 * u_b * t)) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < b - Real.sqrt (-2 * u_b * t) then ((0 : ℝ), if x < c then 0 else ρ_c)
        else ((x - b) / t, ρ_c))) := by
  have hxd : x < d := hxb.trans hbd
  have h10 := case6_expMid_lt_expLeft_of_Ioo hua ht hax hxb
  rcases lt_or_gt_of_ne hqb with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have h12 := case6_expMid_lt_expRight_of_Ioo (u_a := u_a) hub ht hax hxb hlt
    have hv := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hxc hxb.ne hxd.ne h10 h12
    simpa only [not_lt.mpr hax.le, hxb, ↓reduceIte] using hv.1.prodMk_nhds hv.2
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have h21 := case6_expRight_lt_expMid_of_Ioo (u_a := u_a) ht hax hxb hgt
    have hv := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hxc hxb.ne hxd.ne (h21.trans h10) h21
    simpa only [hxb, hxd, ↓reduceIte] using hv.1.prodMk_nhds hv.2

/-- Region 2 (`a < x < c`) pointwise vanishing-viscosity limit for Case 6. -/
theorem case6_limit_region2 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hax : a < x) (hxc : x < c)
    (hqb : x ≠ b - Real.sqrt (-2 * u_b * t)) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < b - Real.sqrt (-2 * u_b * t) then (0, 0) else ((x - b) / t, ρ_c))) := by
  simpa only [hxc, ↓reduceIte] using case6_limit_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hua hub ht hax hxc.ne (hxc.trans hcb) hqb

/-- Region 3 (`c < x < b`) pointwise vanishing-viscosity limit for Case 6. -/
theorem case6_limit_region3 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hcx : c < x) (hxb : x < b)
    (hqb : x ≠ b - Real.sqrt (-2 * u_b * t)) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < b - Real.sqrt (-2 * u_b * t) then (0, ρ_c) else ((x - b) / t, ρ_c))) := by
  simpa only [not_lt.mpr hcx.le, ↓reduceIte] using case6_limit_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hua hub ht (hac.trans hcx) hcx.ne' hxb hqb

private lemma case6_limit_gt_b {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hbx : b < x) (hxd : x ≠ d) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 ((0 : ℝ), if x < d then ρ_c else ρ_c + ρ_d)) := by
  have hab : a < b := hac.trans hcb
  have h20 : expRight b u_a u_b x t < expLeft a x t := by
    rw [expRight_lt_expLeft_of_gt hab hbx ht]
    have hsq : 0 < (x - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hab.trans hbx))
    linarith [mul_neg_of_neg_of_pos (add_neg hua hub) ht]
  have h21 : expRight b u_a u_b x t < expMid a b u_a x t := by
    rw [expRight_lt_expMid_of_gt hab hbx ht]
    have hsq : 0 < (x - b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hbx)
    linarith [mul_neg_of_neg_of_pos hub ht]
  have hv := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
    (hab.trans hbx).ne' (hcb.trans hbx).ne' hbx.ne' hxd h20 h21
  simpa only [not_lt.mpr hbx.le, ↓reduceIte] using hv.1.prodMk_nhds hv.2

/-- Region 4 (`b < x < d`) pointwise vanishing-viscosity limit `(0, ρ_c)` for Case 6. -/
theorem case6_limit_region4 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hbx : b < x) (hxd : x < d) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0) (𝓝 (0, ρ_c)) := by
  simpa only [hxd, ↓reduceIte] using
    case6_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht hbx hxd.ne

/-- Region 5 (`d < x`) pointwise vanishing-viscosity limit `(0, ρ_c + ρ_d)` for Case 6. -/
theorem case6_limit_region5 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hdx : d < x) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0) (𝓝 (0, ρ_c + ρ_d)) := by
  simpa only [not_lt.mpr hdx.le, ↓reduceIte] using
    case6_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht (hbd.trans hdx) hdx.ne'

end RegionLimits

/-! ### 3. Curve Ordering and Global Almost-Everywhere Limits for Case 6 -/

section AeLimits

private lemma case6_le_tc1_iff_c_le_qb {c b u_b t : ℝ} (hcb : c < b) (hub : u_b < 0) :
    t ≤ (b - c) ^ 2 / (-2 * u_b) ↔ c ≤ b - Real.sqrt (-2 * u_b * t) := by
  rw [le_div_iff₀ (by linarith : 0 < -2 * u_b), mul_comm t (-2 * u_b)]
  constructor <;> intro h
  · linarith [Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hcb.le, h⟩]
  · have hle : Real.sqrt (-2 * u_b * t) ≤ b - c := by linarith
    exact (Real.sqrt_le_iff.mp hle).2

private lemma case6_le_ta2_iff_a_le_qb {a b u_b t : ℝ} (hab : a < b) (hub : u_b < 0) :
    t ≤ case6Ta2 a b u_b ↔ a ≤ b - Real.sqrt (-2 * u_b * t) := by
  rw [case6Ta2_def]; exact case6_le_tc1_iff_c_le_qb hab hub

private lemma case6_tc1_lt_ta2 {a c b u_b : ℝ} (hac : a < c) (hcb : c < b) (hub : u_b < 0) :
    (b - c) ^ 2 / (-2 * u_b) < case6Ta2 a b u_b := by
  rw [case6Ta2_def]
  exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) (by linarith)) (by linarith)

private lemma case6_le_ta2_iff_a_le_l {a b u_b t : ℝ} (hab : a < b) (hub : u_b < 0) :
    t ≤ case6Ta2 a b u_b ↔ a ≤ (a + b) / 2 + (u_b / (b - a)) * t := by
  rw [case6Ta2_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hid : (a + b) / 2 + (u_b / (b - a)) * t - a =
      (-u_b / (b - a)) * ((b - a) ^ 2 / (-2 * u_b) - t) := by
    field_simp [hba.ne', hub.ne]; ring
  have hpos : 0 < -u_b / (b - a) := div_pos (neg_pos.mpr hub) hba
  constructor <;> intro h
  · linarith [mul_nonneg hpos.le (sub_nonneg.mpr h), hid]
  · have hmul : 0 ≤ (-u_b / (b - a)) * ((b - a) ^ 2 / (-2 * u_b) - t) := by linarith [hid]
    linarith [nonneg_of_mul_nonneg_right hmul hpos]

private lemma case6_pb_lt_a_of_ta2_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : u_a < 0)
    (hub : u_b < 0) (ht : case6Ta2 a b u_b < t) :
    b - Real.sqrt (-2 * (u_a + u_b) * t) < a := by
  rw [case6Ta2_def] at ht
  have ht_pos : 0 < t := (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by linarith)).trans ht
  have h1 : (b - a) ^ 2 < -2 * u_b * t := by
    linarith [(div_lt_iff₀ (by linarith : 0 < -2 * u_b)).mp ht]
  have h2 : (b - a) ^ 2 < -2 * (u_a + u_b) * t := by nlinarith
  linarith [(Real.lt_sqrt (sub_pos.mpr hab).le).mpr h2]

private lemma case6_sqrt_diff_eq {u_a u_b t : ℝ} (ht : 0 < t) :
    Real.sqrt (-2 * (u_a + u_b) * t) - Real.sqrt (-2 * u_a * t) =
      Real.sqrt (2 * t) * (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) := by
  have hs1 : Real.sqrt (-2 * (u_a + u_b) * t) =
      Real.sqrt (2 * t) * Real.sqrt (-(u_a + u_b)) := by
    rw [show -2 * (u_a + u_b) * t = (2 * t) * (-(u_a + u_b)) by ring,
      Real.sqrt_mul (by positivity)]
  have hs2 : Real.sqrt (-2 * u_a * t) = Real.sqrt (2 * t) * Real.sqrt (-u_a) := by
    rw [show -2 * u_a * t = (2 * t) * (-u_a) by ring, Real.sqrt_mul (by positivity)]
  rw [hs1, hs2, mul_sub]

private lemma case6_pa_lt_pb_of_lt_ta1 {a b u_a u_b t : ℝ} (hab : a < b) (hua : u_a < 0)
    (hub : u_b < 0) (ht : 0 < t) (hlt : t < case6Ta1 a b u_a u_b) :
    a - Real.sqrt (-2 * u_a * t) < b - Real.sqrt (-2 * (u_a + u_b) * t) := by
  rw [case6Ta1_def] at hlt
  set D := Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)
  have hD : 0 < D := sub_pos.mpr (Real.sqrt_lt_sqrt (neg_pos.mpr hua).le (by linarith))
  have hmul : 2 * t * D ^ 2 < (b - a) ^ 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * D ^ 2)).mp hlt]
  have hsq : (Real.sqrt (2 * t) * D) ^ 2 < (b - a) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hlt_diff : Real.sqrt (2 * t) * D < b - a := by
    have h := sq_lt_sq.mp hsq
    rwa [abs_of_pos (sub_pos.mpr hab),
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hD)] at h
  linarith [case6_sqrt_diff_eq (u_a := u_a) (u_b := u_b) ht]

private lemma case6_pb_lt_pa_of_ta1_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : u_a < 0)
    (hub : u_b < 0) (hlt : case6Ta1 a b u_a u_b < t) :
    b - Real.sqrt (-2 * (u_a + u_b) * t) < a - Real.sqrt (-2 * u_a * t) := by
  rw [case6Ta1_def] at hlt
  set D := Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)
  have hD : 0 < D := sub_pos.mpr (Real.sqrt_lt_sqrt (neg_pos.mpr hua).le (by linarith))
  have ht : 0 < t := (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity)).trans hlt
  have hmul : (b - a) ^ 2 < 2 * t * D ^ 2 := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * D ^ 2)).mp hlt]
  have hsq : (b - a) ^ 2 < (Real.sqrt (2 * t) * D) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hlt_diff : b - a < Real.sqrt (2 * t) * D := by
    have h := sq_lt_sq.mp hsq
    rwa [abs_of_pos (sub_pos.mpr hab),
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hD)] at h
  linarith [case6_sqrt_diff_eq (u_a := u_a) (u_b := u_b) ht]

private lemma case6_expRight_at_pb {a b u_a u_b t : ℝ} (hab : a < b) (hua : u_a < 0)
    (hub : u_b < 0) (hta2 : case6Ta2 a b u_b < t) :
    0 < t ∧ b - Real.sqrt (-2 * (u_a + u_b) * t) < a ∧
      expRight b u_a u_b (b - Real.sqrt (-2 * (u_a + u_b) * t)) t = 0 := by
  have ht : 0 < t := by
    rw [case6Ta2_def] at hta2
    exact (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by linarith)).trans hta2
  have hpb := case6_pb_lt_a_of_ta2_lt hab hua hub hta2
  refine ⟨ht, hpb, ?_⟩
  rw [expRight_of_lt (hpb.trans hab),
    show b - (b - Real.sqrt (-2 * (u_a + u_b) * t)) =
      Real.sqrt (-2 * (u_a + u_b) * t) by ring,
    Real.sq_sqrt (by nlinarith)]
  field_simp [ht.ne']; ring

private lemma case6_pb_lt_l_of_ta2_lt_ta1 {a b u_a u_b t : ℝ} (hab : a < b) (hua : u_a < 0)
    (hub : u_b < 0) (hta2 : case6Ta2 a b u_b < t) (hta1 : t < case6Ta1 a b u_a u_b) :
    b - Real.sqrt (-2 * (u_a + u_b) * t) < (a + b) / 2 + (u_b / (b - a)) * t := by
  obtain ⟨ht, hpb_lt_a, hexpRight⟩ := case6_expRight_at_pb hab hua hub hta2
  have hpa_lt_pb := case6_pa_lt_pb_of_lt_ta1 hab hua hub ht hta1
  have hexpMid : expMid a b u_a (b - Real.sqrt (-2 * (u_a + u_b) * t)) t < 0 := by
    rw [expMid_of_lt hpb_lt_a]
    have hsq : (a - (b - Real.sqrt (-2 * (u_a + u_b) * t))) ^ 2 < -2 * u_a * t :=
      (Real.lt_sqrt (sub_pos.mpr hpb_lt_a).le).mp (by linarith)
    have hdiv : (a - (b - Real.sqrt (-2 * (u_a + u_b) * t))) ^ 2 / (2 * t) < -u_a :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  exact (expMid_lt_expRight_of_lt hab hpb_lt_a ht).mp (by linarith)

private lemma case6_l_lt_pb_of_ta1_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : u_a < 0)
    (hub : u_b < 0) (hta1 : case6Ta1 a b u_a u_b < t) :
    (a + b) / 2 + (u_b / (b - a)) * t < b - Real.sqrt (-2 * (u_a + u_b) * t) := by
  have hta2 : case6Ta2 a b u_b < t := (case6Ta2_lt_case6Ta1 hab hua hub).trans hta1
  obtain ⟨ht, hpb_lt_a, hexpRight⟩ := case6_expRight_at_pb hab hua hub hta2
  have hpb_lt_pa := case6_pb_lt_pa_of_ta1_lt hab hua hub hta1
  have hexpMid : 0 < expMid a b u_a (b - Real.sqrt (-2 * (u_a + u_b) * t)) t := by
    rw [expMid_of_lt hpb_lt_a]
    have hsq : -2 * u_a * t < (a - (b - Real.sqrt (-2 * (u_a + u_b) * t))) ^ 2 :=
      (Real.sqrt_lt' (sub_pos.mpr hpb_lt_a)).mp (by linarith)
    have hdiv : -u_a < (a - (b - Real.sqrt (-2 * (u_a + u_b) * t))) ^ 2 / (2 * t) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  exact (expRight_lt_expMid_of_lt hab hpb_lt_a ht).mp (by linarith)

private lemma case6_region1_eq_pair {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (ht : 0 < t) (hxa : x < a)
    (hpa : x ≠ a - Real.sqrt (-2 * u_a * t))
    (hpb : x ≠ b - Real.sqrt (-2 * (u_a + u_b) * t))
    (hl : x ≠ (a + b) / 2 + (u_b / (b - a)) * t) :
    (if x < min (a - Real.sqrt (-2 * u_a * t)) (b - Real.sqrt (-2 * (u_a + u_b) * t)) then
        ((0 : ℝ), (0 : ℝ))
      else if (b - Real.sqrt (-2 * (u_a + u_b) * t) < x ∧
          x < a - Real.sqrt (-2 * u_a * t)) ∨
        max (a - Real.sqrt (-2 * u_a * t))
          (max (b - Real.sqrt (-2 * (u_a + u_b) * t))
            ((a + b) / 2 + (u_b / (b - a)) * t)) < x then ((x - b) / t, ρ_c)
      else ((x - a) / t, 0)) =
      (case6Velocity a b u_a u_b x t,
        twoJumpPotential ρ_c ρ_d (case6GammaC a c b u_a u_b t) (case6GammaD d t) x) := by
  have hab : a < b := hac.trans hcb
  have hxd : x < case6GammaD d t := by rw [case6GammaD_def]; exact hxa.trans (hab.trans hbd)
  rw [twoJumpPotential_def]
  simp only [hxd, ↓reduceIte]
  rw [case6Velocity_def, case6GammaA1_def, case6GammaA2_def, case6GammaB_def, case6GammaC_def]
  set p_a := a - Real.sqrt (-2 * u_a * t)
  set p_b := b - Real.sqrt (-2 * (u_a + u_b) * t)
  set l := (a + b) / 2 + (u_b / (b - a)) * t
  have htc1_ta2 := case6_tc1_lt_ta2 hac hcb hub
  have hta2_ta1 := case6Ta2_lt_case6Ta1 hab hua hub
  by_cases hta2 : t ≤ case6Ta2 a b u_b
  · have hta1_lt : t < case6Ta1 a b u_a u_b := lt_of_le_of_lt hta2 hta2_ta1
    have hpa_pb : p_a < p_b := case6_pa_lt_pb_of_lt_ta1 hab hua hub ht hta1_lt
    have ha_l : a ≤ l := (case6_le_ta2_iff_a_le_l hab hub).mp hta2
    have hxl : x < l := hxa.trans_le ha_l
    have ha_qb : a ≤ b - Real.sqrt (-2 * u_b * t) := (case6_le_ta2_iff_a_le_qb hab hub).mp hta2
    have hnot_qb : ¬ (b - Real.sqrt (-2 * u_b * t) < x ∧ x < b) :=
      fun h ↦ absurd (ha_qb.trans_lt h.1) (not_lt.mpr hxa.le)
    simp only [hta1_lt.le, hta2, ↓reduceIte, hxa, hnot_qb, and_true]
    have hx_γc :
        x < if t ≤ (b - c) ^ 2 / (-2 * u_b) then c else b - Real.sqrt (-2 * u_b * t) := by
      split_ifs <;> [exact hxa.trans hac; exact hxa.trans_le ha_qb]
    simp only [hx_γc, ↓reduceIte]
    rcases lt_or_gt_of_ne hpa with hlt_a | hgt_a
    · simp only [lt_min hlt_a (hlt_a.trans hpa_pb), not_lt.mpr hlt_a.le, ↓reduceIte]
    · have hnot1 : ¬ x < min p_a p_b := by intro h; linarith [min_le_left p_a p_b]
      have hnot2 : ¬ ((p_b < x ∧ x < p_a) ∨ max p_a (max p_b l) < x) := by
        rintro (⟨_, h⟩ | h) <;> linarith [le_max_right p_b l, le_max_right p_a (max p_b l)]
      simp only [hnot1, hnot2, hgt_a, ↓reduceIte]
  · have hta2_gt : case6Ta2 a b u_b < t := not_le.mp hta2
    have hnot_tc1 : ¬ t ≤ (b - c) ^ 2 / (-2 * u_b) := not_le.mpr (htc1_ta2.trans hta2_gt)
    simp only [hta2, hnot_tc1, ↓reduceIte]
    have hxb : x < b := hxa.trans hab
    rcases lt_trichotomy t (case6Ta1 a b u_a u_b) with hta1 | rfl | hta1
    · have hpa_pb : p_a < p_b := case6_pa_lt_pb_of_lt_ta1 hab hua hub ht hta1
      have hpb_l : p_b < l := case6_pb_lt_l_of_ta2_lt_ta1 hab hua hub hta2_gt hta1
      have hpa_l : p_a < l := hpa_pb.trans hpb_l
      simp only [hta1.le, ↓reduceIte]
      rcases lt_or_gt_of_ne hpa with hlt_a | hgt_a
      · have hnot_b : ¬ (l < x ∧ x < b) := fun h ↦ by linarith [h.1]
        simp only [lt_min hlt_a (hlt_a.trans hpa_pb), not_lt.mpr hlt_a.le, false_and,
          hnot_b, hlt_a.trans hpa_l, ↓reduceIte]
      · have hnot1 : ¬ x < min p_a p_b := by intro h; linarith [min_le_left p_a p_b]
        rcases lt_or_gt_of_ne hl with hlt_l | hgt_l
        · have hnot2 : ¬ ((p_b < x ∧ x < p_a) ∨ max p_a (max p_b l) < x) := by
            rintro (⟨_, h⟩ | h) <;> linarith [le_max_right p_b l, le_max_right p_a (max p_b l)]
          simp only [hnot1, hnot2, hgt_a, hlt_l, and_self, ↓reduceIte]
        · have hmax : max p_a (max p_b l) < x :=
            max_lt (hpa_l.trans hgt_l) (max_lt (hpb_l.trans hgt_l) hgt_l)
          simp only [hnot1, hmax, or_true, not_lt.mpr hgt_l.le, and_false, hgt_l, hxb,
            and_self, ↓reduceIte]
    · obtain ⟨hpa_pb, hl_pb⟩ : p_a = p_b ∧ l = p_b := case6_curve_eq_at_ta1 hab hua hub
      simp only [le_rfl, ↓reduceIte, hpa_pb, hl_pb]
      rcases lt_or_gt_of_ne hpb with hlt_b | hgt_b
      · simp only [min_self, hlt_b, not_lt.mpr hlt_b.le, false_and, ↓reduceIte]
      · simp only [min_self, max_self, not_lt.mpr hgt_b.le, hgt_b, hxb, and_self, and_false,
          or_true, ↓reduceIte]
    · have hpb_pa : p_b < p_a := case6_pb_lt_pa_of_ta1_lt hab hua hub hta1
      have hl_pb : l < p_b := case6_l_lt_pb_of_ta1_lt hab hua hub hta1
      simp only [not_le.mpr hta1, ↓reduceIte]
      rcases lt_or_gt_of_ne hpb with hlt_b | hgt_b
      · simp only [lt_min (hlt_b.trans hpb_pa) hlt_b, not_lt.mpr hlt_b.le, false_and, hlt_b,
          ↓reduceIte]
      · have hnot1 : ¬ x < min p_a p_b := by intro h; linarith [min_le_right p_a p_b]
        rcases lt_or_gt_of_ne hpa with hlt_a | hgt_a
        · simp only [hnot1, hgt_b, hlt_a, hxb, not_lt.mpr hgt_b.le, and_self, and_false,
            true_or, ↓reduceIte]
        · simp only [hnot1, max_lt hgt_a (max_lt hgt_b (hl_pb.trans hgt_b)), or_true, hgt_b,
            hxb, not_lt.mpr hgt_b.le, and_self, and_false, ↓reduceIte]

private lemma case6_region23_eq_pair {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (hax : a < x) (hxb : x < b) (hqb : x ≠ b - Real.sqrt (-2 * u_b * t)) :
    (if x < b - Real.sqrt (-2 * u_b * t) then ((0 : ℝ), if x < c then 0 else ρ_c)
      else ((x - b) / t, ρ_c)) =
      (case6Velocity a b u_a u_b x t,
        twoJumpPotential ρ_c ρ_d (case6GammaC a c b u_a u_b t) (case6GammaD d t) x) := by
  have hab : a < b := hac.trans hcb
  have hxd : x < case6GammaD d t := by rw [case6GammaD_def]; exact hxb.trans hbd
  rw [twoJumpPotential_def]; simp only [hxd, ↓reduceIte]
  rw [case6Velocity_def, case6GammaA2_def, case6GammaB_def, case6GammaC_def]
  by_cases hta2 : t ≤ case6Ta2 a b u_b
  · have hnot1 : ¬ (case6GammaA1 a b u_a u_b t < x ∧ x < a) :=
      fun h ↦ absurd h.2 (not_lt.mpr hax.le)
    simp only [hta2, ↓reduceIte, hnot1]
    by_cases htc1 : t ≤ (b - c) ^ 2 / (-2 * u_b)
    · have hc_qb : c ≤ b - Real.sqrt (-2 * u_b * t) := (case6_le_tc1_iff_c_le_qb hcb hub).mp htc1
      simp only [htc1, ↓reduceIte]
      rcases lt_or_gt_of_ne hqb with hlt | hgt
      · simp only [hlt, not_lt.mpr hlt.le, false_and, ↓reduceIte]
      · simp only [not_lt.mpr hgt.le, hgt, hxb, not_lt.mpr (hc_qb.trans_lt hgt).le,
          and_self, ↓reduceIte]
    · have hqb_c : b - Real.sqrt (-2 * u_b * t) < c :=
        not_le.mp (fun h ↦ htc1 ((case6_le_tc1_iff_c_le_qb hcb hub).mpr h))
      simp only [htc1, ↓reduceIte]
      rcases lt_or_gt_of_ne hqb with hlt | hgt
      · simp only [hlt, hlt.trans hqb_c, not_lt.mpr hlt.le, false_and, ↓reduceIte]
      · simp only [not_lt.mpr hgt.le, hgt, hxb, and_self, ↓reduceIte]
  · have hta2_gt : case6Ta2 a b u_b < t := not_le.mp hta2
    have hnot_tc1 : ¬ t ≤ (b - c) ^ 2 / (-2 * u_b) :=
      not_le.mpr ((case6_tc1_lt_ta2 hac hcb hub).trans hta2_gt)
    have hl_a : (a + b) / 2 + (u_b / (b - a)) * t < a :=
      not_le.mp (fun h ↦ hta2 ((case6_le_ta2_iff_a_le_l hab hub).mpr h))
    have hpb_a : b - Real.sqrt (-2 * (u_a + u_b) * t) < a :=
      case6_pb_lt_a_of_ta2_lt hab hua hub hta2_gt
    have hqb_x : b - Real.sqrt (-2 * u_b * t) < x :=
      (not_le.mp (fun h ↦ hta2 ((case6_le_ta2_iff_a_le_qb hab hub).mpr h))).trans hax
    have hγ_lt_a : (if t ≤ case6Ta1 a b u_a u_b then
        (a + b) / 2 + (u_b / (b - a)) * t
        else b - Real.sqrt (-2 * (u_a + u_b) * t)) < a := by
      split_ifs <;> [exact hl_a; exact hpb_a]
    simp only [hta2, hnot_tc1, not_lt.mpr hqb_x.le, hγ_lt_a.trans hax, hxb,
      not_lt.mpr (hγ_lt_a.le.trans hax.le), and_false, and_self, ↓reduceIte]

/-- Global a.e. vanishing-viscosity convergence of `viscousVelocity` to `case6Velocity` for
Case 6 (`a < b`, `u_a < 0`, `u_b < 0`). -/
theorem case6_tendsto_velocity_ae {a b u_a u_b : ℝ}
    (hab : a < b) (hua : u_a < 0) (hub : u_b < 0) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (case6Velocity a b u_a u_b x t)) := by
  intro t ht
  have hac : a < (a + b) / 2 := by linarith
  have hcb : (a + b) / 2 < b := by linarith
  have hbd : b < b + 1 := by linarith
  let S : Set ℝ :=
    {a, (a + b) / 2, b, b + 1, a - Real.sqrt (-2 * u_a * t),
      b - Real.sqrt (-2 * (u_a + u_b) * t), (a + b) / 2 + (u_b / (b - a)) * t,
      b - Real.sqrt (-2 * u_b * t)}
  refine ae_of_finite_exceptions (S := S) (Set.toFinite _) fun x hx ↦ ?_
  obtain ⟨hxa_ne, hxc_ne, hxb_ne, hxd_ne, hpa_ne, hpb_ne, hl_ne, hqb_ne⟩ :
      x ≠ a ∧ x ≠ (a + b) / 2 ∧ x ≠ b ∧ x ≠ b + 1 ∧ x ≠ a - Real.sqrt (-2 * u_a * t) ∧
      x ≠ b - Real.sqrt (-2 * (u_a + u_b) * t) ∧
      x ≠ (a + b) / 2 + (u_b / (b - a)) * t ∧ x ≠ b - Real.sqrt (-2 * u_b * t) := by
    simpa [S, not_or] using hx
  rcases lt_or_gt_of_ne hxa_ne with hxa | hax
  · have hlim := tendsto_fst_prod
      (case6_limit_region1 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub ht hxa
        hpa_ne hpb_ne hl_ne)
    have hvel := congrArg Prod.fst (case6_region1_eq_pair (ρ_c := 0) (ρ_d := 0)
      hac hcb hbd hua hub ht hxa hpa_ne hpb_ne hl_ne)
    rw [apply_ite Prod.fst, apply_ite Prod.fst] at hvel hlim
    dsimp only at hvel hlim
    exact hvel ▸ hlim
  · rcases lt_or_gt_of_ne hxb_ne with hxb | hbx
    · have hvel := congrArg Prod.fst (case6_region23_eq_pair (ρ_c := 0) (ρ_d := 0)
        hac hcb hbd hua hub hax hxb hqb_ne)
      rw [apply_ite Prod.fst] at hvel; dsimp only at hvel
      rcases lt_or_gt_of_ne hxc_ne with hxc | hcx
      · have hlim := tendsto_fst_prod
          (case6_limit_region2 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub ht hax hxc hqb_ne)
        rw [apply_ite Prod.fst] at hlim; dsimp only at hlim
        exact hvel ▸ hlim
      · have hlim := tendsto_fst_prod
          (case6_limit_region3 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub ht hcx hxb hqb_ne)
        rw [apply_ite Prod.fst] at hlim; dsimp only at hlim
        exact hvel ▸ hlim
    · have hvel : case6Velocity a b u_a u_b x t = 0 := by
        rw [case6Velocity_def]
        have hγA2_le_b : case6GammaA2 a b u_a u_b t ≤ b := by
          rw [case6GammaA2_def]; split_ifs
          · exact hab.le
          · nlinarith [div_nonpos_of_nonpos_of_nonneg hub.le (sub_pos.mpr hab).le]
          · linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]
        have hnot1 : ¬ (case6GammaA1 a b u_a u_b t < x ∧ x < case6GammaA2 a b u_a u_b t) :=
          fun h ↦ absurd (h.2.trans_le hγA2_le_b) (not_lt.mpr hbx.le)
        have hnot2 : ¬ (case6GammaB a b u_a u_b t < x ∧ x < b) :=
          fun h ↦ absurd h.2 (not_lt.mpr hbx.le)
        simp [hnot1, hnot2]
      rcases lt_or_gt_of_ne hxd_ne with hxd | hdx
      · have hlim := tendsto_fst_prod
          (case6_limit_region4 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub ht hbx hxd)
        simpa [hvel] using hlim
      · have hlim := tendsto_fst_prod
          (case6_limit_region5 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub ht hdx)
        simpa [hvel] using hlim

/-- Global a.e. vanishing-viscosity convergence of `viscousPotentialR` to `twoJumpPotential`
along `case6GammaC` and `case6GammaD` for Case 6 (`a < c < b < d`, `u_a < 0`, `u_b < 0`). -/
theorem case6_tendsto_potentialR_ae {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (twoJumpPotential ρ_c ρ_d (case6GammaC a c b u_a u_b t) (case6GammaD d t) x)) := by
  intro t ht
  have hab : a < b := hac.trans hcb
  let S : Set ℝ :=
    {a, c, b, d, a - Real.sqrt (-2 * u_a * t), b - Real.sqrt (-2 * (u_a + u_b) * t),
      (a + b) / 2 + (u_b / (b - a)) * t, b - Real.sqrt (-2 * u_b * t)}
  refine ae_of_finite_exceptions (S := S) (Set.toFinite _) fun x hx ↦ ?_
  obtain ⟨hxa_ne, hxc_ne, hxb_ne, hxd_ne, hpa_ne, hpb_ne, hl_ne, hqb_ne⟩ :
      x ≠ a ∧ x ≠ c ∧ x ≠ b ∧ x ≠ d ∧ x ≠ a - Real.sqrt (-2 * u_a * t) ∧
      x ≠ b - Real.sqrt (-2 * (u_a + u_b) * t) ∧
      x ≠ (a + b) / 2 + (u_b / (b - a)) * t ∧ x ≠ b - Real.sqrt (-2 * u_b * t) := by
    simpa [S, not_or] using hx
  have hγc_le_b : case6GammaC a c b u_a u_b t ≤ b := by
    rw [case6GammaC_def]; split_ifs
    · exact hcb.le
    · linarith [Real.sqrt_nonneg (-2 * u_b * t)]
    · nlinarith [div_nonpos_of_nonpos_of_nonneg hub.le (sub_pos.mpr hab).le]
    · linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]
  have hγc_le_γd : case6GammaC a c b u_a u_b t ≤ case6GammaD d t :=
    case6GammaC_le_case6GammaD hac hcb hbd hub ht.le
  rcases lt_or_gt_of_ne hxa_ne with hxa | hax
  · have hlim := tendsto_snd_prod
      (case6_limit_region1 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht hxa
        hpa_ne hpb_ne hl_ne)
    have hpot := congrArg Prod.snd (case6_region1_eq_pair (ρ_c := ρ_c) (ρ_d := ρ_d)
      hac hcb hbd hua hub ht hxa hpa_ne hpb_ne hl_ne)
    rw [apply_ite Prod.snd, apply_ite Prod.snd] at hpot hlim
    dsimp only at hpot hlim
    exact hpot ▸ hlim
  · rcases lt_or_gt_of_ne hxb_ne with hxb | hbx
    · have hpot := congrArg Prod.snd (case6_region23_eq_pair (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd hua hub hax hxb hqb_ne)
      rw [apply_ite Prod.snd] at hpot; dsimp only at hpot
      rcases lt_or_gt_of_ne hxc_ne with hxc | hcx
      · have hlim := tendsto_snd_prod
          (case6_limit_region2 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht hax hxc hqb_ne)
        rw [apply_ite Prod.snd] at hlim; dsimp only at hlim
        simp only [hxc, ↓reduceIte] at hpot
        exact hpot ▸ hlim
      · have hlim := tendsto_snd_prod
          (case6_limit_region3 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht hcx hxb hqb_ne)
        rw [apply_ite Prod.snd] at hlim; dsimp only at hlim
        simp only [ite_self] at hlim
        simp only [not_lt.mpr hcx.le, ↓reduceIte, ite_self] at hpot
        exact hpot ▸ hlim
    · rcases lt_or_gt_of_ne hxd_ne with hxd | hdx
      · have hlim := tendsto_snd_prod
          (case6_limit_region4 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht hbx hxd)
        have hpot := twoJumpPotential_of_mem_Ico (ρc := ρ_c) (ρd := ρ_d)
          (γd := case6GammaD d t) (hγc_le_b.trans hbx.le) (by rw [case6GammaD_def]; exact hxd)
        simpa [hpot] using hlim
      · have hlim := tendsto_snd_prod
          (case6_limit_region5 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub ht hdx)
        have hpot := twoJumpPotential_of_le_right (ρc := ρ_c) (ρd := ρ_d) (x := x)
          hγc_le_γd (by rw [case6GammaD_def]; exact hdx.le)
        simpa [hpot] using hlim

end AeLimits

/-! ### 4. Distributional Density Limits for Case 6 -/

section DistributionalLimits

/-- Spacetime distributional limit of `viscousDensity` for Case 6 (`a < c < b < d`, `u_a < 0`,
`u_b < 0`) against any compactly supported `C¹` test function `φ`. -/
theorem case6_tendsto_twoDeltaDensityPairing {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * φ x t)
      (𝓝[>] 0)
      (𝓝 (twoDeltaDensityPairing ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d) φ)) := by
  simp_rw [viscousDensity_def]
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_twoDeltaDensity_of_tendsto_potential
    (measurable_case6GammaC a c b u_a u_b) (measurable_case6GammaD d)
    (fun t ht ↦ case6GammaC_le_case6GammaD hac hcb hbd hub ht.le)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε)
    (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case6_tendsto_potentialR_ae hac hcb hbd hua hub)
    (fun t _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ _)
    hφ_cd hφ_supp

/-- Distributional limit in Mathlib's `𝓓'(upperHalfPlane, ℝ)` of
`Distribution.lineDerivCLM (1, 0)` applied to `viscousPotentialR` for Case 6
(`a < c < b < d`, `u_a < 0`, `u_b < 0`). -/
theorem case6_tendsto_twoDeltaDensityDist {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a < 0) (hub : u_b < 0)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane
          (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε)) volume ⊤) φ)
      (𝓝[>] 0)
      (𝓝 (twoDeltaDensityDist ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d)
        (measurable_case6GammaC a c b u_a u_b) (measurable_case6GammaD d) φ)) := by
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_lineDeriv_ofFun_twoDeltaDensity
    (measurable_case6GammaC a c b u_a u_b) (measurable_case6GammaD d)
    (fun t ht ↦ case6GammaC_le_case6GammaD hac hcb hbd hub ht.le)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε)
    (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case6_tendsto_potentialR_ae hac hcb hbd hua hub)
    (fun t _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ _)
    φ

end DistributionalLimits

end Papers.arxiv_2209_07142

end
