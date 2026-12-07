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
# Case 5 Vanishing-Viscosity Pointwise, A.E., and Distributional Limits

This module formalizes Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`) of Abhishek Das's paper
`arXiv:2209.07142v2`:

1. The five-region pointwise vanishing-viscosity limits of `(viscousVelocity, viscousPotentialR)`
   (`case5_limit_region1` through `case5_limit_region5`).
2. The global almost-everywhere limits for `viscousVelocity` (`case5_tendsto_velocity_ae`) and
   `viscousPotentialR` across all three subcases `c < (a + b) / 2`, `c = (a + b) / 2`, and
   `c > (a + b) / 2` (`case5_tendsto_potentialR_ae`).
3. The spacetime distributional density convergence both in `twoDeltaDensityPairing`
   (`case5_tendsto_twoDeltaDensityPairing`) and in Mathlib's `𝓓'(upperHalfPlane, ℝ)`
   (`case5_tendsto_twoDeltaDensityDist`).

## Main declarations

* `Papers.arxiv_2209_07142.case5_limit_region1`,
  `Papers.arxiv_2209_07142.case5_limit_region2`,
  `Papers.arxiv_2209_07142.case5_limit_region3`,
  `Papers.arxiv_2209_07142.case5_limit_region4`,
  `Papers.arxiv_2209_07142.case5_limit_region5`:
  five-region pointwise vanishing-viscosity limits for Case 5.
* `Papers.arxiv_2209_07142.case5_tendsto_velocity_ae`,
  `Papers.arxiv_2209_07142.case5_tendsto_potentialR_ae`:
  global a.e. convergence at every `t > 0` to `case5Velocity` and `twoJumpPotential` along
  `case5GammaC` and `case5GammaD`.
* `Papers.arxiv_2209_07142.case5_tendsto_twoDeltaDensityPairing`,
  `Papers.arxiv_2209_07142.case5_tendsto_twoDeltaDensityDist`:
  distributional convergence of `viscousDensity` and `Distribution.lineDerivCLM (1, 0)` of
  `viscousPotentialR` to `ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v2`): Case 5 curves and theorem statement (lines 665–734) and Case 5
  vanishing-viscosity limit proof across all five regions and three subcases (lines 2329–2588).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Distributions Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Region Exponent Helpers for Case 5 -/

section Helpers

private lemma case5_pa_add_pb {a b u_a u_b t : ℝ} (hsum : u_a + u_b = 0) :
    (a + Real.sqrt (2 * u_a * t)) + (b - Real.sqrt (-2 * u_b * t)) = a + b := by
  have hub : -u_b = u_a := by linarith
  have hsq : Real.sqrt (-2 * u_b * t) = Real.sqrt (2 * u_a * t) := by
    rw [show -2 * u_b * t = 2 * (-u_b) * t by ring, hub]
  linarith

private lemma case5_expMid_of_Ioo {a b u_a u_b x t : ℝ} (hua : 0 < u_a) (hub : u_b < 0)
    (ht : 0 < t) (hax : a < x) (hxb : x < b)
    (hpa : a + Real.sqrt (2 * u_a * t) < x)
    (hpb : x < b - Real.sqrt (-2 * u_b * t)) :
    expMid a b u_a x t < expLeft a x t ∧ expMid a b u_a x t < expRight b u_a u_b x t := by
  have h1 : 2 * u_a * t < (x - a) ^ 2 := by
    have hs : Real.sqrt (2 * u_a * t) < x - a := by linarith
    have hsq : (Real.sqrt (2 * u_a * t)) ^ 2 < (x - a) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * u_a * t)]) hs
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h2 : -2 * u_b * t < (b - x) ^ 2 := by
    have hs : Real.sqrt (-2 * u_b * t) < b - x := by linarith
    have hsq : (Real.sqrt (-2 * u_b * t)) ^ 2 < (b - x) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (-2 * u_b * t)]) hs
    rwa [Real.sq_sqrt (by nlinarith)] at hsq
  exact ⟨(expMid_lt_expLeft_of_Ioo hax hxb ht).mpr h1,
    (expMid_lt_expRight_of_Ioo hax hxb ht).mpr h2⟩

private lemma case5_expRight_of_Ioo {a b u_a u_b x t : ℝ}
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hax : a < x) (hxb : x < b)
    (hcond : max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
      (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
        x < a + Real.sqrt (2 * u_a * t))) :
    expRight b u_a u_b x t < expLeft a x t ∧ expRight b u_a u_b x t < expMid a b u_a x t := by
  have hpb : b - Real.sqrt (-2 * u_b * t) < x := by
    rcases hcond with h | h
    · exact lt_of_le_of_lt (le_max_right _ _) h
    · exact lt_of_le_of_lt (le_max_left _ _) h.1
  have hmid : (a + b) / 2 < x := by
    rcases hcond with h | h
    · have h1 : a + Real.sqrt (2 * u_a * t) < x := lt_of_le_of_lt (le_max_left _ _) h
      linarith [case5_pa_add_pb (a := a) (b := b) (t := t) hsum]
    · exact lt_of_le_of_lt (le_max_right _ _) h.1
  have h1 : (a + b) / 2 + ((u_a + u_b) / (b - a)) * t < x := by simpa [hsum] using hmid
  have h2 : (b - x) ^ 2 < -2 * u_b * t :=
    (Real.lt_sqrt (sub_pos.mpr hxb).le).mp (by linarith)
  exact ⟨(expRight_lt_expLeft_of_Ioo hax hxb ht).mpr h1,
    (expRight_lt_expMid_of_Ioo hax hxb ht).mpr h2⟩

private lemma case5_expLeft_of_Ioo {a b u_a u_b x t : ℝ}
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hax : a < x) (hxb : x < b)
    (hcond : x < min (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) ∨
      (b - Real.sqrt (-2 * u_b * t) < x ∧
        x < min (a + Real.sqrt (2 * u_a * t)) ((a + b) / 2))) :
    expLeft a x t < expMid a b u_a x t ∧ expLeft a x t < expRight b u_a u_b x t := by
  have hpa : x < a + Real.sqrt (2 * u_a * t) := by
    rcases hcond with h | h
    · exact lt_of_lt_of_le h (min_le_left _ _)
    · exact lt_of_lt_of_le h.2 (min_le_left _ _)
  have hmid : x < (a + b) / 2 := by
    rcases hcond with h | h
    · have h2 : x < b - Real.sqrt (-2 * u_b * t) := lt_of_lt_of_le h (min_le_right _ _)
      linarith [case5_pa_add_pb (a := a) (b := b) (t := t) hsum]
    · exact lt_of_lt_of_le h.2 (min_le_right _ _)
  have h1 : (x - a) ^ 2 < 2 * u_a * t :=
    (Real.lt_sqrt (sub_pos.mpr hax).le).mp (by linarith)
  have h2 : x < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t := by simpa [hsum] using hmid
  exact ⟨(expLeft_lt_expMid_of_Ioo hax hxb ht).mpr h1,
    (expLeft_lt_expRight_of_Ioo hax hxb ht).mpr h2⟩

private lemma case5_Ioo_third_branch {a b u_a u_b x t : ℝ}
    (hpa_ne : x ≠ a + Real.sqrt (2 * u_a * t))
    (hpb_ne : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hmid_ne : x ≠ (a + b) / 2)
    (hnot1 : ¬ (a + Real.sqrt (2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * u_b * t)))
    (hnot2 : ¬ (max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
      (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
        x < a + Real.sqrt (2 * u_a * t)))) :
    x < min (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) ∨
      (b - Real.sqrt (-2 * u_b * t) < x ∧
        x < min (a + Real.sqrt (2 * u_a * t)) ((a + b) / 2)) := by
  rcases lt_or_gt_of_ne hpa_ne with hlt_a | hgt_a
  · rcases lt_or_gt_of_ne hpb_ne with hlt_b | hgt_b
    · exact Or.inl (lt_min hlt_a hlt_b)
    · rcases lt_or_gt_of_ne hmid_ne with hlt_m | hgt_m
      · exact Or.inr ⟨hgt_b, lt_min hlt_a hlt_m⟩
      · exact absurd (Or.inr ⟨max_lt hgt_b hgt_m, hlt_a⟩) hnot2
  · rcases lt_or_gt_of_ne hpb_ne with hlt_b | hgt_b
    · exact absurd ⟨hgt_a, hlt_b⟩ hnot1
    · exact absurd (Or.inl (max_lt hgt_a hgt_b)) hnot2

private lemma tendsto_fst_prod {f g : ℝ → ℝ} {p : ℝ × ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) (𝓝[>] 0) (𝓝 p)) :
    Tendsto f (𝓝[>] 0) (𝓝 p.1) :=
  (continuous_fst.tendsto p).comp h

private lemma tendsto_snd_prod {f g : ℝ → ℝ} {p : ℝ × ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) (𝓝[>] 0) (𝓝 p)) :
    Tendsto g (𝓝[>] 0) (𝓝 p.2) :=
  (continuous_snd.tendsto p).comp h

end Helpers

/-! ### 2. Five-Region Pointwise Limits for Case 5 -/

section RegionLimits

/-- Region 1 (`x < a`) pointwise vanishing-viscosity limit `(0, 0)` for Case 5. -/
theorem case5_limit_region1 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hxa : x < a) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0) (𝓝 (0, 0)) := by
  have hab : a < b := hac.trans hcb
  have h01 : expLeft a x t < expMid a b u_a x t := by
    rw [expLeft_lt_expMid_of_lt hxa ht]
    have hsq : 0 < (a - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxa)
    have hpos : 0 < u_a * t + (-u_b) * t :=
      add_pos (mul_pos hua ht) (mul_pos (neg_pos.mpr hub) ht)
    have hsplit : 2 * u_a * t = u_a * t + (-u_b) * t := by
      rw [show -u_b = u_a by linarith]; ring
    linarith [hpos, hsplit]
  have h02 : expLeft a x t < expRight b u_a u_b x t := by
    rw [expLeft_lt_expRight_of_lt hab hxa ht, hsum]
    have hsq : 0 < (b - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hxa.trans hab))
    linarith
  have hv := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
    hxa.ne (hxa.trans hac).ne (hxa.trans hab).ne (hxa.trans (hab.trans hbd)).ne h01 h02
  simpa only [hxa, ↓reduceIte] using hv.1.prodMk_nhds hv.2

private lemma case5_limit_Ioo {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hax : a < x) (hxc : x ≠ c) (hxb : x < b)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hmid : x ≠ (a + b) / 2) :
    let p_a := a + Real.sqrt (2 * u_a * t)
    let p_b := b - Real.sqrt (-2 * u_b * t)
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if p_a < x ∧ x < p_b then ((0 : ℝ), if x < c then 0 else ρ_c)
        else if max p_a p_b < x ∨ (max p_b ((a + b) / 2) < x ∧ x < p_a) then
          ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  dsimp only
  have hxd : x < d := hxb.trans hbd
  by_cases hc1 : a + Real.sqrt (2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * u_b * t)
  · simp only [hc1, and_self, ↓reduceIte]
    obtain ⟨h10, h12⟩ := case5_expMid_of_Ioo hua hub ht hax hxb hc1.1 hc1.2
    have hv := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hxc hxb.ne hxd.ne h10 h12
    simpa only [not_lt.mpr hax.le, hxb, ↓reduceIte] using hv.1.prodMk_nhds hv.2
  · by_cases hc2 : max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
        (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
          x < a + Real.sqrt (2 * u_a * t))
    · simp only [hc1, hc2, ↓reduceIte]
      obtain ⟨h20, h21⟩ := case5_expRight_of_Ioo hsum ht hax hxb hc2
      have hv := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
        hax.ne' hxc hxb.ne hxd.ne h20 h21
      simpa only [hxb, hxd, ↓reduceIte] using hv.1.prodMk_nhds hv.2
    · simp only [hc1, hc2, ↓reduceIte]
      have hc3 := case5_Ioo_third_branch hpa hpb hmid hc1 hc2
      obtain ⟨h01, h02⟩ := case5_expLeft_of_Ioo hsum ht hax hxb hc3
      have hv := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
        hax.ne' hxc hxb.ne hxd.ne h01 h02
      simpa only [not_lt.mpr hax.le, ↓reduceIte] using hv.1.prodMk_nhds hv.2

/-- Region 2 (`a < x < c`) pointwise vanishing-viscosity limit for Case 5. -/
theorem case5_limit_region2 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hax : a < x) (hxc : x < c)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hmid : x ≠ (a + b) / 2) :
    let p_a := a + Real.sqrt (2 * u_a * t)
    let p_b := b - Real.sqrt (-2 * u_b * t)
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if p_a < x ∧ x < p_b then (0, 0)
        else if max p_a p_b < x ∨ (max p_b ((a + b) / 2) < x ∧ x < p_a) then
          ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  dsimp only
  simpa only [hxc, ↓reduceIte] using case5_limit_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hua hub hsum ht hax hxc.ne (hxc.trans hcb) hpa hpb hmid

/-- Region 3 (`c < x < b`) pointwise vanishing-viscosity limit for Case 5. -/
theorem case5_limit_region3 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hcx : c < x) (hxb : x < b)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hmid : x ≠ (a + b) / 2) :
    let p_a := a + Real.sqrt (2 * u_a * t)
    let p_b := b - Real.sqrt (-2 * u_b * t)
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if p_a < x ∧ x < p_b then (0, ρ_c)
        else if max p_a p_b < x ∨ (max p_b ((a + b) / 2) < x ∧ x < p_a) then
          ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  dsimp only
  simpa only [not_lt.mpr hcx.le, ↓reduceIte] using case5_limit_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hua hub hsum ht (hac.trans hcx) hcx.ne' hxb hpa hpb hmid

private lemma case5_limit_gt_b {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hbx : b < x) (hxd : x ≠ d) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 ((0 : ℝ), if x < d then ρ_c else ρ_c + ρ_d)) := by
  have hab : a < b := hac.trans hcb
  have h20 : expRight b u_a u_b x t < expLeft a x t := by
    rw [expRight_lt_expLeft_of_gt hab hbx ht, hsum]
    have hsq : 0 < (x - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hab.trans hbx))
    linarith
  have h21 : expRight b u_a u_b x t < expMid a b u_a x t := by
    rw [expRight_lt_expMid_of_gt hab hbx ht]
    have hsq : 0 < (x - b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hbx)
    have hneg : u_b * t + (-u_a) * t < 0 :=
      add_neg (mul_neg_of_neg_of_pos hub ht) (mul_neg_of_neg_of_pos (neg_neg_of_pos hua) ht)
    have hsplit : 2 * u_b * t = u_b * t + (-u_a) * t := by
      rw [show -u_a = u_b by linarith]; ring
    linarith [hneg, hsplit]
  have hv := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
    (hab.trans hbx).ne' (hcb.trans hbx).ne' hbx.ne' hxd h20 h21
  simpa only [not_lt.mpr hbx.le, ↓reduceIte] using hv.1.prodMk_nhds hv.2

/-- Region 4 (`b < x < d`) pointwise vanishing-viscosity limit `(0, ρ_c)` for Case 5. -/
theorem case5_limit_region4 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hbx : b < x) (hxd : x < d) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0) (𝓝 (0, ρ_c)) := by
  simpa only [hxd, ↓reduceIte] using
    case5_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht hbx hxd.ne

/-- Region 5 (`d < x`) pointwise vanishing-viscosity limit `(0, ρ_c + ρ_d)` for Case 5. -/
theorem case5_limit_region5 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (ht : 0 < t) (hdx : d < x) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0) (𝓝 (0, ρ_c + ρ_d)) := by
  simpa only [not_lt.mpr hdx.le, ↓reduceIte] using
    case5_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht (hbd.trans hdx) hdx.ne'

end RegionLimits

/-! ### 3. Curve Ordering and Global Almost-Everywhere Limits for Case 5 -/

section AeLimits

private lemma case5_pa_le_mid_of_le_tStar {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hsum : u_a + u_b = 0) (hle : t ≤ case34TStar a b u_a u_b) :
    a + Real.sqrt (2 * u_a * t) ≤ (a + b) / 2 ∧
      (a + b) / 2 ≤ b - Real.sqrt (-2 * u_b * t) := by
  rw [case34TStar_eq_div_eight hua hsum] at hle
  have hmul : 2 * u_a * t ≤ ((b - a) / 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * u_a)
    have hid : 2 * u_a * ((b - a) ^ 2 / (8 * u_a)) = ((b - a) / 2) ^ 2 := by
      field_simp [hua.ne']; ring
    linarith
  have hsqrt : Real.sqrt (2 * u_a * t) ≤ (b - a) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hmul⟩
  have hsqrt' : Real.sqrt (-2 * u_b * t) ≤ (b - a) / 2 := by
    rwa [show -2 * u_b * t = 2 * (-u_b) * t by ring, show -u_b = u_a by linarith]
  exact ⟨by linarith, by linarith⟩

private lemma case5_mid_lt_pa_of_tStar_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hsum : u_a + u_b = 0) (hlt : case34TStar a b u_a u_b < t) :
    (a + b) / 2 < a + Real.sqrt (2 * u_a * t) ∧
      b - Real.sqrt (-2 * u_b * t) < (a + b) / 2 := by
  rw [case34TStar_eq_div_eight hua hsum] at hlt
  have hmul : ((b - a) / 2) ^ 2 < 2 * u_a * t := by
    have h := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * u_a)
    have hid : 2 * u_a * ((b - a) ^ 2 / (8 * u_a)) = ((b - a) / 2) ^ 2 := by
      field_simp [hua.ne']; ring
    linarith
  have hsqrt : (b - a) / 2 < Real.sqrt (2 * u_a * t) := by
    rw [Real.lt_sqrt (by linarith)]; exact hmul
  have hsqrt' : (b - a) / 2 < Real.sqrt (-2 * u_b * t) := by
    rwa [show -2 * u_b * t = 2 * (-u_b) * t by ring, show -u_b = u_a by linarith]
  exact ⟨by linarith, by linarith⟩

private lemma case5_tc1_lt_tStar_sub1 {a c b u_a u_b : ℝ} (hac : a < c) (hca : c < (a + b) / 2)
    (hua : 0 < u_a) (hsum : u_a + u_b = 0) :
    (c - a) ^ 2 / (2 * u_a) < case34TStar a b u_a u_b := by
  rw [case34TStar_eq_div_eight hua hsum]
  have hsq : (c - a) ^ 2 < ((b - a) / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have hdiv := div_lt_div_of_pos_right hsq (by positivity : 0 < 2 * u_a)
  have hid : ((b - a) / 2) ^ 2 / (2 * u_a) = (b - a) ^ 2 / (8 * u_a) := by ring
  linarith

private lemma case5_tc1_lt_tStar_sub3 {a c b u_a u_b : ℝ} (hac : (a + b) / 2 < c) (hcb : c < b)
    (hua : 0 < u_a) (hsum : u_a + u_b = 0) :
    (b - c) ^ 2 / (-2 * u_b) < case34TStar a b u_a u_b := by
  rw [case34TStar_eq_div_eight hua hsum, show -2 * u_b = 2 * u_a by linarith]
  have hsq : (b - c) ^ 2 < ((b - a) / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have hdiv := div_lt_div_of_pos_right hsq (by positivity : 0 < 2 * u_a)
  have hid : ((b - a) / 2) ^ 2 / (2 * u_a) = (b - a) ^ 2 / (8 * u_a) := by ring
  linarith

private lemma case5_pa_le_γc_le_pb {a c b u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hua : 0 < u_a) (hub : u_b < 0) (hsum : u_a + u_b = 0)
    (hstar : t ≤ case34TStar a b u_a u_b) :
    a + Real.sqrt (2 * u_a * t) ≤ case5GammaC a c b u_a u_b t ∧
      case5GammaC a c b u_a u_b t ≤ b - Real.sqrt (-2 * u_b * t) := by
  obtain ⟨hpa_m, hm_pb⟩ := case5_pa_le_mid_of_le_tStar (hac.trans hcb) hua hsum hstar
  have hpab : a + Real.sqrt (2 * u_a * t) ≤ b - Real.sqrt (-2 * u_b * t) := hpa_m.trans hm_pb
  rcases lt_trichotomy c ((a + b) / 2) with h1 | h2 | h3
  · rw [case5GammaC_of_lt h1, case5GammaCSub1_def]
    by_cases htc : t ≤ (c - a) ^ 2 / (2 * u_a)
    · have hmul : 2 * u_a * t ≤ (c - a) ^ 2 := by
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * u_a)).mp htc]
      have hpa_c : a + Real.sqrt (2 * u_a * t) ≤ c := by
        linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hac).le, hmul⟩]
      simp only [htc, ↓reduceIte]
      exact ⟨hpa_c, h1.le.trans hm_pb⟩
    · simp only [htc, hstar, ↓reduceIte]
      exact ⟨le_rfl, hpab⟩
  · rw [case5GammaC_of_eq h2, case5GammaCSub2_def]
    exact ⟨hpa_m, hm_pb⟩
  · rw [case5GammaC_of_gt h3, case5GammaCSub3_def]
    by_cases htc : t ≤ (b - c) ^ 2 / (-2 * u_b)
    · have hmul : -2 * u_b * t ≤ (b - c) ^ 2 := by
        linarith [(le_div_iff₀ (by linarith : 0 < -2 * u_b)).mp htc]
      have hc_pb : c ≤ b - Real.sqrt (-2 * u_b * t) := by
        linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hcb).le, hmul⟩]
      simp only [htc, ↓reduceIte]
      exact ⟨hpa_m.trans h3.le, hc_pb⟩
    · simp only [htc, hstar, ↓reduceIte]
      exact ⟨hpab, le_rfl⟩

private lemma case5_region23_eq_pair {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : u_a + u_b = 0) (hax : a < x) (hxb : x < b)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hmid : x ≠ (a + b) / 2) :
    (if a + Real.sqrt (2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * u_b * t) then
        ((0 : ℝ), if x < c then 0 else ρ_c)
      else if max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
          (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
            x < a + Real.sqrt (2 * u_a * t)) then
        ((x - b) / t, ρ_c)
      else ((x - a) / t, 0)) =
      (case5Velocity a b u_a u_b x t,
        twoJumpPotential ρ_c ρ_d (case5GammaC a c b u_a u_b t) (case5GammaD d t) x) := by
  have hab : a < b := hac.trans hcb
  have hxd_γ : x < case5GammaD d t := by rw [case5GammaD_def]; exact hxb.trans hbd
  rw [twoJumpPotential_def]; simp only [hxd_γ, ↓reduceIte]
  rw [case5Velocity_def, case5GammaA_def, case5GammaB_def]
  by_cases hstar : t ≤ case34TStar a b u_a u_b
  · obtain ⟨hpa_m, hm_pb⟩ := case5_pa_le_mid_of_le_tStar hab hua hsum hstar
    obtain ⟨hpa_γc, hγc_pb⟩ := case5_pa_le_γc_le_pb hac hcb hua hub hsum hstar
    have hpab : a + Real.sqrt (2 * u_a * t) ≤ b - Real.sqrt (-2 * u_b * t) := hpa_m.trans hm_pb
    simp only [hstar, ↓reduceIte, hax, hxb, true_and]
    rcases lt_or_gt_of_ne hpa with hxa | hax'
    · have hnot1 : ¬ (a + Real.sqrt (2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * u_b * t)) :=
        fun h ↦ absurd (hxa.trans h.1) (lt_irrefl _)
      have hnot2 : ¬ (max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
          (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
            x < a + Real.sqrt (2 * u_a * t))) := by
        rintro (h | ⟨h, _⟩)
        · exact absurd (hxa.trans (lt_of_le_of_lt (le_max_left _ _) h)) (lt_irrefl _)
        · exact absurd (hxa.trans (lt_of_le_of_lt (hpab.trans (le_max_left _ _)) h))
            (lt_irrefl _)
      simp only [hnot1, hnot2, ↓reduceIte]
      simp only [hxa, hxa.trans_le hpa_γc, ↓reduceIte]
    · rcases lt_or_gt_of_ne hpb with hxb' | hbx'
      · simp only [hax', hxb', and_self, ↓reduceIte]
        simp only [not_lt.mpr hax'.le, not_lt.mpr hxb'.le, false_and, ↓reduceIte]
        congr 1
        rcases lt_trichotomy c ((a + b) / 2) with h1 | h2 | h3
        · rw [case5GammaC_of_lt h1, case5GammaCSub1_def]
          by_cases htc : t ≤ (c - a) ^ 2 / (2 * u_a)
          · simp only [htc, ↓reduceIte]
          · have hmul : (c - a) ^ 2 < 2 * u_a * t := by
              linarith [(div_lt_iff₀ (by positivity : 0 < 2 * u_a)).mp (not_le.mp htc)]
            have hc_pa : c < a + Real.sqrt (2 * u_a * t) := by
              linarith [(Real.lt_sqrt (sub_pos.mpr hac).le).mpr hmul]
            simp only [htc, hstar, ↓reduceIte, not_lt.mpr (hc_pa.trans hax').le,
              not_lt.mpr hax'.le]
        · rw [case5GammaC_of_eq h2, case5GammaCSub2_def, h2]
        · rw [case5GammaC_of_gt h3, case5GammaCSub3_def]
          by_cases htc : t ≤ (b - c) ^ 2 / (-2 * u_b)
          · simp only [htc, ↓reduceIte]
          · have hmul : (b - c) ^ 2 < -2 * u_b * t := by
              linarith [(div_lt_iff₀ (by linarith : 0 < -2 * u_b)).mp (not_le.mp htc)]
            have hpb_c : b - Real.sqrt (-2 * u_b * t) < c := by
              linarith [(Real.lt_sqrt (sub_pos.mpr hcb).le).mpr hmul]
            simp only [htc, hstar, ↓reduceIte, hxb'.trans hpb_c, hxb']
      · have hmax : max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x :=
          max_lt (hpab.trans_lt hbx') hbx'
        have hnot1 : ¬ (a + Real.sqrt (2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * u_b * t)) :=
          fun h ↦ absurd (hbx'.trans h.2) (lt_irrefl _)
        have hnot_γc : ¬ x < case5GammaC a c b u_a u_b t := not_lt.mpr (hγc_pb.trans hbx'.le)
        simp only [hnot1, hmax, true_or, ↓reduceIte]
        simp only [not_lt.mpr hax'.le, hbx', hnot_γc, and_self, ↓reduceIte]
  · have hstar_lt : case34TStar a b u_a u_b < t := not_le.mp hstar
    obtain ⟨hm_pa, hpb_m⟩ := case5_mid_lt_pa_of_tStar_lt hab hua hsum hstar_lt
    have hpba : b - Real.sqrt (-2 * u_b * t) < a + Real.sqrt (2 * u_a * t) := hpb_m.trans hm_pa
    have hnot1 : ¬ (a + Real.sqrt (2 * u_a * t) < x ∧ x < b - Real.sqrt (-2 * u_b * t)) :=
      fun h ↦ absurd (hpba.trans (h.1.trans h.2)) (lt_irrefl _)
    have hrhs_eq : case5GammaC a c b u_a u_b t = (a + b) / 2 := by
      rcases lt_trichotomy c ((a + b) / 2) with h1 | h2 | h3
      · rw [case5GammaC_of_lt h1, case5GammaCSub1_def]
        have hnot : ¬ t ≤ (c - a) ^ 2 / (2 * u_a) :=
          not_le.mpr ((case5_tc1_lt_tStar_sub1 hac h1 hua hsum).trans hstar_lt)
        simp only [hnot, hstar, ↓reduceIte]
      · rw [case5GammaC_of_eq h2, case5GammaCSub2_def]
      · rw [case5GammaC_of_gt h3, case5GammaCSub3_def]
        have hnot : ¬ t ≤ (b - c) ^ 2 / (-2 * u_b) :=
          not_le.mpr ((case5_tc1_lt_tStar_sub3 h3 hcb hua hsum).trans hstar_lt)
        simp only [hnot, hstar, ↓reduceIte]
    rw [hrhs_eq]
    simp only [hstar, ↓reduceIte, hax, hxb, true_and, hnot1]
    rcases lt_or_gt_of_ne hmid with hxm | hmx
    · have hnot2 : ¬ (max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
          (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
            x < a + Real.sqrt (2 * u_a * t))) := by
        rintro (h | ⟨h, _⟩)
        · exact absurd (hxm.trans (hm_pa.trans (lt_of_le_of_lt (le_max_left _ _) h)))
            (lt_irrefl _)
        · exact absurd (hxm.trans (lt_of_le_of_lt (le_max_right _ _) h)) (lt_irrefl _)
      simp only [hnot2, hxm, ↓reduceIte]
    · have hcond2 : max (a + Real.sqrt (2 * u_a * t)) (b - Real.sqrt (-2 * u_b * t)) < x ∨
          (max (b - Real.sqrt (-2 * u_b * t)) ((a + b) / 2) < x ∧
            x < a + Real.sqrt (2 * u_a * t)) := by
        rcases lt_or_gt_of_ne hpa with hxa | hax'
        · exact Or.inr ⟨max_lt (hpb_m.trans hmx) hmx, hxa⟩
        · exact Or.inl (max_lt hax' (hpba.trans hax'))
      simp only [hcond2, ↓reduceIte]
      simp only [not_lt.mpr hmx.le, hmx, and_self, ↓reduceIte]

/-- Global a.e. vanishing-viscosity convergence of `viscousVelocity` to `case5Velocity` for
Case 5 (`a < b`, `u_a > 0`, `u_b < 0`, `u_a + u_b = 0`). -/
theorem case5_tendsto_velocity_ae {a b u_a u_b : ℝ}
    (hab : a < b) (hua : 0 < u_a) (hub : u_b < 0) (hsum : u_a + u_b = 0) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (case5Velocity a b u_a u_b x t)) := by
  intro t ht
  set c := (a + b) / 2
  set d := b + 1
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have hbd : b < d := by dsimp only [d]; linarith
  let S : Set ℝ := {a, c, b, d, a + Real.sqrt (2 * u_a * t), b - Real.sqrt (-2 * u_b * t)}
  refine ae_of_finite_exceptions (S := S) (Set.toFinite _) fun x hx ↦ ?_
  have hxa_ne : x ≠ a := fun h ↦ hx (by simp [S, h])
  have hxc_ne : x ≠ c := fun h ↦ hx (by simp [S, h])
  have hxb_ne : x ≠ b := fun h ↦ hx (by simp [S, h])
  have hxd_ne : x ≠ d := fun h ↦ hx (by simp [S, h])
  have hpa_ne : x ≠ a + Real.sqrt (2 * u_a * t) := fun h ↦ hx (by simp [S, h])
  have hpb_ne : x ≠ b - Real.sqrt (-2 * u_b * t) := fun h ↦ hx (by simp [S, h])
  have hmid_ne : x ≠ (a + b) / 2 := hxc_ne
  rcases lt_or_gt_of_ne hxa_ne with hxa | hax
  · have hlim := tendsto_fst_prod
      (case5_limit_region1 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub hsum ht hxa)
    have ha_le_γb : a ≤ case5GammaB a b u_a u_b t := by
      rw [case5GammaB_def]
      split_ifs with hstar
      · exact le_trans (by linarith) (case5_pa_le_mid_of_le_tStar hab hua hsum hstar).2
      · linarith
    have hnot2 : ¬ (case5GammaB a b u_a u_b t < x ∧ x < b) :=
      fun h ↦ absurd (ha_le_γb.trans_lt h.1) (not_lt.mpr hxa.le)
    have hvel : case5Velocity a b u_a u_b x t = 0 := by
      rw [case5Velocity_def]
      simp [not_lt.mpr hxa.le, hnot2]
    simpa [hvel] using hlim
  · rcases lt_or_gt_of_ne hxb_ne with hxb | hbx
    · have hvel := congrArg Prod.fst (case5_region23_eq_pair (ρ_c := 0) (ρ_d := 0)
        hac hcb hbd hua hub hsum hax hxb hpa_ne hpb_ne hmid_ne)
      rw [apply_ite Prod.fst, apply_ite Prod.fst] at hvel
      dsimp only at hvel
      rcases lt_or_gt_of_ne hxc_ne with hxc | hcx
      · have hlim := tendsto_fst_prod
          (case5_limit_region2 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub hsum ht hax hxc
            hpa_ne hpb_ne hmid_ne)
        rw [apply_ite Prod.fst, apply_ite Prod.fst] at hlim
        exact hvel ▸ hlim
      · have hlim := tendsto_fst_prod
          (case5_limit_region3 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub hsum ht hcx hxb
            hpa_ne hpb_ne hmid_ne)
        rw [apply_ite Prod.fst, apply_ite Prod.fst] at hlim
        exact hvel ▸ hlim
    · have hvel : case5Velocity a b u_a u_b x t = 0 := by
        rw [case5Velocity_def]
        have hpa_le : case5GammaA a b u_a u_b t ≤ b := by
          rw [case5GammaA_def]
          split_ifs with hstar
          · exact case34_pa_le_b_of_le_tStar hab hua hub hstar
          · linarith
        have hnot1 : ¬ (a < x ∧ x < case5GammaA a b u_a u_b t) :=
          fun h ↦ absurd (h.2.trans_le hpa_le) (not_lt.mpr hbx.le)
        have hnot2 : ¬ (case5GammaB a b u_a u_b t < x ∧ x < b) :=
          fun h ↦ absurd h.2 (not_lt.mpr hbx.le)
        simp [hnot1, hnot2]
      rcases lt_or_gt_of_ne hxd_ne with hxd | hdx
      · have hlim := tendsto_fst_prod
          (case5_limit_region4 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub hsum ht hbx hxd)
        simpa [hvel] using hlim
      · have hlim := tendsto_fst_prod
          (case5_limit_region5 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hub hsum ht hdx)
        simpa [hvel] using hlim

/-- Global a.e. vanishing-viscosity convergence of `viscousPotentialR` to `twoJumpPotential`
along `case5GammaC` and `case5GammaD` for Case 5 (`a < c < b < d`, `u_a > 0`, `u_b < 0`,
`u_a + u_b = 0`). -/
theorem case5_tendsto_potentialR_ae {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hsum : u_a + u_b = 0) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (twoJumpPotential ρ_c ρ_d (case5GammaC a c b u_a u_b t) (case5GammaD d t) x)) := by
  intro t ht
  have hab : a < b := hac.trans hcb
  let S : Set ℝ :=
    {a, c, b, d, a + Real.sqrt (2 * u_a * t), b - Real.sqrt (-2 * u_b * t), (a + b) / 2}
  refine ae_of_finite_exceptions (S := S) (Set.toFinite _) fun x hx ↦ ?_
  have hxa_ne : x ≠ a := fun h ↦ hx (by simp [S, h])
  have hxc_ne : x ≠ c := fun h ↦ hx (by simp [S, h])
  have hxb_ne : x ≠ b := fun h ↦ hx (by simp [S, h])
  have hxd_ne : x ≠ d := fun h ↦ hx (by simp [S, h])
  have hpa_ne : x ≠ a + Real.sqrt (2 * u_a * t) := fun h ↦ hx (by simp [S, h])
  have hpb_ne : x ≠ b - Real.sqrt (-2 * u_b * t) := fun h ↦ hx (by simp [S, h])
  have hmid_ne : x ≠ (a + b) / 2 := fun h ↦ hx (by simp [S, h])
  have ha_le_γc : a ≤ case5GammaC a c b u_a u_b t := by
    rw [case5GammaC_def]
    split_ifs
    · rw [case5GammaCSub1_def]; split_ifs
      · exact hac.le
      · linarith [Real.sqrt_nonneg (2 * u_a * t)]
      · linarith
    · rw [case5GammaCSub2_def]; linarith
    · rw [case5GammaCSub3_def]; split_ifs with htc1 hstar
      · exact hac.le
      · exact le_trans (by linarith : a ≤ (a + b) / 2)
          (case5_pa_le_mid_of_le_tStar hab hua hsum hstar).2
      · linarith
  have hγc_le_b : case5GammaC a c b u_a u_b t ≤ b := by
    rw [case5GammaC_def]
    split_ifs
    · rw [case5GammaCSub1_def]; split_ifs with h1 h2
      · exact hcb.le
      · exact case34_pa_le_b_of_le_tStar hab hua hub h2
      · linarith
    · rw [case5GammaCSub2_def]; linarith
    · rw [case5GammaCSub3_def]; split_ifs
      · exact hcb.le
      · linarith [Real.sqrt_nonneg (-2 * u_b * t)]
      · linarith
  have hγc_le_γd : case5GammaC a c b u_a u_b t ≤ case5GammaD d t :=
    case5GammaC_le_case5GammaD hac hcb hbd hua hub
  rcases lt_or_gt_of_ne hxa_ne with hxa | hax
  · have hlim := tendsto_snd_prod
      (case5_limit_region1 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht hxa)
    have hpot := twoJumpPotential_of_lt_left (ρc := ρ_c) (ρd := ρ_d)
      (γd := case5GammaD d t) (hxa.trans_le ha_le_γc)
    simpa [hpot] using hlim
  · rcases lt_or_gt_of_ne hxb_ne with hxb | hbx
    · have hpot := congrArg Prod.snd (case5_region23_eq_pair (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd hua hub hsum hax hxb hpa_ne hpb_ne hmid_ne)
      rw [apply_ite Prod.snd, apply_ite Prod.snd] at hpot
      dsimp only at hpot
      rcases lt_or_gt_of_ne hxc_ne with hxc | hcx
      · have hlim := tendsto_snd_prod
          (case5_limit_region2 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht hax hxc
            hpa_ne hpb_ne hmid_ne)
        rw [apply_ite Prod.snd, apply_ite Prod.snd] at hlim
        simp only [hxc, ↓reduceIte] at hpot
        exact hpot ▸ hlim
      · have hlim := tendsto_snd_prod
          (case5_limit_region3 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht hcx hxb
            hpa_ne hpb_ne hmid_ne)
        rw [apply_ite Prod.snd, apply_ite Prod.snd] at hlim
        simp only [not_lt.mpr hcx.le, ↓reduceIte] at hpot
        exact hpot ▸ hlim
    · rcases lt_or_gt_of_ne hxd_ne with hxd | hdx
      · have hlim := tendsto_snd_prod
          (case5_limit_region4 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht hbx hxd)
        have hpot := twoJumpPotential_of_mem_Ico (ρc := ρ_c) (ρd := ρ_d)
          (γd := case5GammaD d t) (hγc_le_b.trans hbx.le) (by rw [case5GammaD_def]; exact hxd)
        simpa [hpot] using hlim
      · have hlim := tendsto_snd_prod
          (case5_limit_region5 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hub hsum ht hdx)
        have hpot := twoJumpPotential_of_le_right (ρc := ρ_c) (ρd := ρ_d) (x := x)
          hγc_le_γd (by rw [case5GammaD_def]; exact hdx.le)
        simpa [hpot] using hlim

end AeLimits

/-! ### 4. Distributional Density Limits for Case 5 -/

section DistributionalLimits

/-- Spacetime distributional limit of `viscousDensity` for Case 5 (`a < c < b < d`, `u_a > 0`,
`u_b < 0`, `u_a + u_b = 0`) against any compactly supported `C¹` test function `φ`. -/
theorem case5_tendsto_twoDeltaDensityPairing {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hsum : u_a + u_b = 0)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * φ x t)
      (𝓝[>] 0)
      (𝓝 (twoDeltaDensityPairing ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d) φ)) := by
  simp_rw [viscousDensity_def]
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_twoDeltaDensity_of_tendsto_potential
    (measurable_case5GammaC a c b u_a u_b) (measurable_case5GammaD d)
    (fun _ _ ↦ case5GammaC_le_case5GammaD hac hcb hbd hua hub)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε)
    (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case5_tendsto_potentialR_ae hac hcb hbd hua hub hsum)
    (fun t _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ _)
    hφ_cd hφ_supp

/-- Distributional limit in Mathlib's `𝓓'(upperHalfPlane, ℝ)` of
`Distribution.lineDerivCLM (1, 0)` applied to `viscousPotentialR` for Case 5
(`a < c < b < d`, `u_a > 0`, `u_b < 0`, `u_a + u_b = 0`). -/
theorem case5_tendsto_twoDeltaDensityDist {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hsum : u_a + u_b = 0)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane
          (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε)) volume ⊤) φ)
      (𝓝[>] 0)
      (𝓝 (twoDeltaDensityDist ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d)
        (measurable_case5GammaC a c b u_a u_b) (measurable_case5GammaD d) φ)) := by
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_lineDeriv_ofFun_twoDeltaDensity
    (measurable_case5GammaC a c b u_a u_b) (measurable_case5GammaD d)
    (fun _ _ ↦ case5GammaC_le_case5GammaD hac hcb hbd hua hub)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε)
    (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case5_tendsto_potentialR_ae hac hcb hbd hua hub hsum)
    (fun t _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ _)
    φ

end DistributionalLimits

end Papers.arxiv_2209_07142

end
