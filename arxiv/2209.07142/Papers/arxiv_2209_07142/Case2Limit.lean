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
public import Papers.arxiv_2209_07142.DistributionBridge
public import Papers.arxiv_2209_07142.CurvesCase2

/-!
# Case 2 Vanishing-Viscosity and Distributional Limits (`u_a > 0`, `u_b > 0`)

This module formalizes Case 2 (`u_a > 0`, `u_b > 0`) of Abhishek Das's paper `arXiv:2209.07142v2`
under standard Lean axioms: curve-ordering characterizations across `p_a`, `p_b`, `l`, and
`case2GammaD`, five-region pointwise limits, global Lebesgue a.e. limits across all three subcases
`d < x*`, `d = x*`, and `d > x*`, and spacetime distributional density limits.

## Main declarations

* Curve ordering: `Papers.arxiv_2209_07142.case2_pa_lt_pb_iff`,
  `Papers.arxiv_2209_07142.case2_pb_lt_pa_iff`,
  `Papers.arxiv_2209_07142.case2GammaD_eq_max`.
* Five-region pointwise limits:
  `Papers.arxiv_2209_07142.case2_limit_region1`–`Papers.arxiv_2209_07142.case2_limit_region5`.
* Global a.e. and distributional limits:
  `Papers.arxiv_2209_07142.case2_tendsto_velocity_ae`,
  `Papers.arxiv_2209_07142.case2_tendsto_potentialR_ae`,
  `Papers.arxiv_2209_07142.case2_tendsto_twoDeltaDensityPairing`,
  `Papers.arxiv_2209_07142.case2_tendsto_twoDeltaDensityDist`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v2`):
  Case 2 curves and theorem statement (lines 352–452) and five-region limit proof across Subcases
  1–3 (lines 1352–1672).

## Formalization Notes

In Case 2 (`arXiv:2209.07142v2`, lines 358–391 and 431–435), the formulas for `γ_a`, `γ_c`, and
Subcase 3 `γ_d` write `(d - a)^2` and `(d - b)^2 / (2 u_b)` where `(b - a)^2` (`t*`) and
`(d - a)^2 / (2 (u_a + u_b))` are required; this module proves the limits for the repaired curves
`case2GammaA`, `case2GammaC`, and `case2GammaD`, while `Case2Errata.lean` provides compiling
counterexamples to the unrepaired curves.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Distributions Topology

namespace Papers.arxiv_2209_07142

section Helpers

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
private lemma sq_lt_of_lt_sqrt {q p : ℝ} (h : q < Real.sqrt p) (hq : 0 ≤ q) : q ^ 2 < p := by
  have hp := le_of_not_gt fun hn ↦ by rw [Real.sqrt_eq_zero_of_nonpos hn.le] at h; linarith
  have h1 := sq_lt_sq' (by linarith) h; rwa [Real.sq_sqrt hp] at h1
private lemma lt_sq_of_sqrt_lt {p q : ℝ} (h : Real.sqrt p < q) (hp : 0 ≤ p) : p < q ^ 2 := by
  have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg p]) h; rwa [Real.sq_sqrt hp] at h1
private lemma sqrt_lt_of_lt_sq {p q : ℝ} (h : p < q ^ 2) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    Real.sqrt p < q := by rw [← Real.sqrt_sq hq]; exact Real.sqrt_lt_sqrt hp h
private lemma max_add_sqrt_eq {x₀ d w t : ℝ} (hxd : x₀ ≤ d) (hw : 0 < w) :
    (if t ≤ (d - x₀) ^ 2 / (2 * w) then d else x₀ + Real.sqrt (2 * w * t)) =
      max d (x₀ + Real.sqrt (2 * w * t)) := by
  split_ifs with h
  · have hsq : 2 * w * t ≤ (d - x₀) ^ 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * w)).mp h]
    exact (max_eq_left (by linarith [Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hxd, hsq⟩])).symm
  · have hsq : (d - x₀) ^ 2 < 2 * w * t := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * w)).mp (not_le.mp h)]
    exact (max_eq_right (by linarith [Real.lt_sqrt_of_sq_lt hsq])).symm

end Helpers

/-! ### 1. Case 2 Curve Ordering and Unified `γ_d` Characterization -/

section CurveOrdering

private lemma case2_diff_sq {u_a u_b t : ℝ} (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 ≤ t) :
    0 ≤ Real.sqrt (2 * (u_a + u_b) * t) - Real.sqrt (2 * u_b * t) ∧
      (Real.sqrt (2 * (u_a + u_b) * t) - Real.sqrt (2 * u_b * t)) ^ 2 =
        2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2 * t := by
  have h1 : Real.sqrt (2 * (u_a + u_b) * t) =
      Real.sqrt 2 * Real.sqrt (u_a + u_b) * Real.sqrt t := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt (2 * u_b * t) = Real.sqrt 2 * Real.sqrt u_b * Real.sqrt t := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  refine ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) ht)), ?_⟩
  rw [h1, h2]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  calc (Real.sqrt 2 * Real.sqrt (u_a + u_b) * Real.sqrt t -
        Real.sqrt 2 * Real.sqrt u_b * Real.sqrt t) ^ 2
      = Real.sqrt 2 ^ 2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2 * Real.sqrt t ^ 2 := by ring
    _ = 2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2 * t := by rw [hsq2, hsqt]

/-- Characterization `p_a(t) < p_b(t) ↔ t < t*` for `t ≥ 0` in Case 2. -/
theorem case2_pa_lt_pb_iff {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a) (hub : 0 < u_b)
    (ht : 0 ≤ t) : a + Real.sqrt (2 * (u_a + u_b) * t) < b + Real.sqrt (2 * u_b * t) ↔
      t < case2TStar a b u_a u_b := by
  obtain ⟨hnn, hsq⟩ := case2_diff_sq hua hub ht; have hba := sub_pos.mpr hab
  have hD := sub_pos.mpr (Real.sqrt_lt_sqrt hub.le (by linarith : u_b < u_a + u_b))
  rw [show a + Real.sqrt (2 * (u_a + u_b) * t) < b + Real.sqrt (2 * u_b * t) ↔
      Real.sqrt (2 * (u_a + u_b) * t) - Real.sqrt (2 * u_b * t) < b - a from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, case2TStar_def, lt_div_iff₀ (by positivity)]
  exact ⟨fun h ↦ by have h1 := sq_lt_sq' (by linarith) h; linarith, fun h ↦ by nlinarith⟩

/-- Characterization `p_b(t) < p_a(t) ↔ t* < t` for `t ≥ 0` in Case 2. -/
theorem case2_pb_lt_pa_iff {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a) (hub : 0 < u_b)
    (ht : 0 ≤ t) : b + Real.sqrt (2 * u_b * t) < a + Real.sqrt (2 * (u_a + u_b) * t) ↔
      case2TStar a b u_a u_b < t := by
  obtain ⟨hnn, hsq⟩ := case2_diff_sq hua hub ht; have hba := sub_pos.mpr hab
  have hD := sub_pos.mpr (Real.sqrt_lt_sqrt hub.le (by linarith : u_b < u_a + u_b))
  rw [show b + Real.sqrt (2 * u_b * t) < a + Real.sqrt (2 * (u_a + u_b) * t) ↔
      b - a < Real.sqrt (2 * (u_a + u_b) * t) - Real.sqrt (2 * u_b * t) from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, case2TStar_def, div_lt_iff₀ (by positivity)]
  exact ⟨fun h ↦ by have h1 := sq_lt_sq' (by linarith) h; linarith, fun h ↦ by nlinarith⟩

/-- Evaluation identity `expLeft = expRight` along `p_a(t)` once `b ≤ p_a(t)`. -/
theorem case2_expLeft_eq_expRight_at_pa {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) (ht : 0 < t) (hbpa : b ≤ a + Real.sqrt (2 * (u_a + u_b) * t)) :
    expLeft a (a + Real.sqrt (2 * (u_a + u_b) * t)) t =
      expRight b u_a u_b (a + Real.sqrt (2 * (u_a + u_b) * t)) t := by
  rw [expLeft_of_lt (hab.trans_le hbpa), expRight_of_le hbpa,
    add_sub_cancel_left, Real.sq_sqrt (by positivity)]; field_simp [ht.ne']

/-- Evaluation identity `expMid = expRight` along `p_b(t)` for `t > 0`. -/
theorem case2_expMid_eq_expRight_at_pb {a b u_a u_b t : ℝ} (hab : a < b) (hub : 0 < u_b)
    (ht : 0 < t) : expMid a b u_a (b + Real.sqrt (2 * u_b * t)) t =
      expRight b u_a u_b (b + Real.sqrt (2 * u_b * t)) t := by
  have hbpb : b < b + Real.sqrt (2 * u_b * t) := by
    linarith [Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hub) ht)]
  rw [expMid_of_gt hab.le hbpb, expRight_of_le hbpb.le,
    add_sub_cancel_left, Real.sq_sqrt (by positivity)]; field_simp [ht.ne']

/-- Strict ordering `l(t) < p_b(t)` for `0 < t < t*`. -/
theorem case2_line_lt_pb_of_lt_tStar {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) (ht : 0 < t) (ht_lt : t < case2TStar a b u_a u_b) :
    (a + b) / 2 + (u_a / (b - a)) * t < b + Real.sqrt (2 * u_b * t) := by
  have hbpb : b < b + Real.sqrt (2 * u_b * t) := by
    linarith [Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hub) ht)]
  have hpa_pb := (case2_pa_lt_pb_iff hab hua hub ht.le).mpr ht_lt
  have hRL := (expRight_lt_expLeft_of_gt hab hbpb ht).mpr
    (lt_sq_of_sqrt_lt (by linarith) (by positivity))
  rw [← case2_expMid_eq_expRight_at_pb hab hub ht] at hRL
  exact (expMid_lt_expLeft_of_gt hab hbpb ht).mp hRL

/-- Strict ordering `p_b(t) < l(t)` for `t* < t`. -/
theorem case2_pb_lt_line_of_tStar_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) (ht : 0 < t) (ht_gt : case2TStar a b u_a u_b < t) :
    b + Real.sqrt (2 * u_b * t) < (a + b) / 2 + (u_a / (b - a)) * t := by
  have hbpb : b < b + Real.sqrt (2 * u_b * t) := by
    linarith [Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hub) ht)]
  have hpb_pa := (case2_pb_lt_pa_iff hab hua hub ht.le).mpr ht_gt
  have hLR := (expLeft_lt_expRight_of_gt hab hbpb ht).mpr
    (sq_lt_of_lt_sqrt (by linarith) (sub_pos.mpr (hab.trans hbpb)).le)
  rw [← case2_expMid_eq_expRight_at_pb hab hub ht] at hLR
  exact (expLeft_lt_expMid_of_gt hab hbpb ht).mp hLR

/-- Strict ordering `b < p_a(t)` whenever `t_{a,1} < t` in Case 2. -/
theorem case2_b_lt_pa_of_ta1_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) (ht1 : case2Ta1 a b u_a < t) : b < a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rw [case2Ta1_def] at ht1; have ht0 : 0 < t := lt_trans (by positivity) ht1
  have hsq1 := (div_lt_iff₀ (by positivity : 0 < 2 * u_a)).mp ht1
  linarith [Real.lt_sqrt_of_sq_lt (by nlinarith : (b - a) ^ 2 < 2 * (u_a + u_b) * t)]

/-- Strict ordering `l(t) < p_a(t)` for `t_{a,1} < t < t*`. -/
theorem case2_line_lt_pa_of_ta1_lt_of_lt_tStar {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) (ht1 : case2Ta1 a b u_a < t) (ht2 : t < case2TStar a b u_a u_b) :
    (a + b) / 2 + (u_a / (b - a)) * t < a + Real.sqrt (2 * (u_a + u_b) * t) := by
  have ht : 0 < t := lt_trans (by rw [case2Ta1_def]; positivity) ht1
  have hbpa := case2_b_lt_pa_of_ta1_lt hab hua hub ht1
  have hpa_pb := (case2_pa_lt_pb_iff hab hua hub ht.le).mpr ht2
  have hMR := (expMid_lt_expRight_of_gt (u_a := u_a) hab hbpa ht).mpr
    (sq_lt_of_lt_sqrt (by linarith) (sub_pos.mpr hbpa).le)
  rw [← case2_expLeft_eq_expRight_at_pa hab hua hub ht hbpa.le] at hMR
  exact (expMid_lt_expLeft_of_gt hab hbpa ht).mp hMR

/-- Strict ordering `p_a(t) < l(t)` for `t* < t`. -/
theorem case2_pa_lt_line_of_tStar_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) (ht : 0 < t) (ht_gt : case2TStar a b u_a u_b < t) :
    a + Real.sqrt (2 * (u_a + u_b) * t) < (a + b) / 2 + (u_a / (b - a)) * t := by
  have hpb_pa := (case2_pb_lt_pa_iff hab hua hub ht.le).mpr ht_gt
  have hbpa : b < a + Real.sqrt (2 * (u_a + u_b) * t) :=
    lt_of_le_of_lt (by linarith [Real.sqrt_nonneg (2 * u_b * t)]) hpb_pa
  have hRM := (expRight_lt_expMid_of_gt (u_a := u_a) (u_b := u_b) hab hbpa ht).mpr
    (lt_sq_of_sqrt_lt (by linarith) (by positivity))
  rw [← case2_expLeft_eq_expRight_at_pa hab hua hub ht hbpa.le] at hRM
  exact (expLeft_lt_expMid_of_gt hab hbpa ht).mp hRM

/-- Unified characterization `case2GammaD = max d case2GammaB2`. -/
theorem case2GammaD_eq_max {a b d u_a u_b t : ℝ} (hab : a < b) (hbd : b < d) (hua : 0 < u_a)
    (hub : 0 < u_b) : case2GammaD a b d u_a u_b t = max d (case2GammaB2 a b u_a u_b t) := by
  have had := hab.trans hbd; have htr := case2_line_eq_pa_at_tStar hab hua hub
  have htstar_pos : 0 < case2TStar a b u_a u_b := by
    rw [case2TStar_def]
    have := sub_pos.mpr (Real.sqrt_lt_sqrt hub.le (by linarith : u_b < u_a + u_b)); positivity
  have hgt_tstar (hgt : ¬ t ≤ case2TStar a b u_a u_b) :
      case2XStar a b u_a u_b < a + Real.sqrt (2 * (u_a + u_b) * t) := by
    have hrt := Real.sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_left (not_le.mp hgt) (by positivity : 0 < 2 * (u_a + u_b)))
    linarith [htr.2.1, htr.2.2]
  have hle_tstar (hle : t ≤ case2TStar a b u_a u_b) :
      b + Real.sqrt (2 * u_b * t) ≤ case2XStar a b u_a u_b := by
    have hrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * u_b))
    linarith [htr.2.2]
  rw [case2GammaD_def, case2GammaB2_def]
  by_cases hsub1 : d < case2XStar a b u_a u_b
  · simp only [hsub1, ↓reduceIte, case2GammaDSub1_def]
    by_cases htstar : t ≤ case2TStar a b u_a u_b
    · simp only [htstar, ↓reduceIte]; exact max_add_sqrt_eq hbd.le hub
    · have hsq0 := sq_lt_of_lt_sqrt (by linarith [htr.2.2] :
        d - b < Real.sqrt (2 * u_b * case2TStar a b u_a u_b)) (sub_pos.mpr hbd).le
      have htd_lt : (d - b) ^ 2 / (2 * u_b) < case2TStar a b u_a u_b :=
        (div_lt_iff₀ (by positivity : 0 < 2 * u_b)).mpr (by linarith)
      simp only [htstar, show ¬ t ≤ (d - b) ^ 2 / (2 * u_b) from
        fun h ↦ htstar (h.trans htd_lt.le), ↓reduceIte]
      exact (max_eq_right (hsub1.trans (hgt_tstar htstar)).le).symm
  · by_cases hsub2 : d = case2XStar a b u_a u_b
    · simp only [hsub2, lt_self_iff_false, ↓reduceIte, case2GammaDSub2_def]
      by_cases htstar : t ≤ case2TStar a b u_a u_b
      · simp only [htstar, ↓reduceIte]; exact (max_eq_left (hle_tstar htstar)).symm
      · simp only [htstar, ↓reduceIte]; exact (max_eq_right (hgt_tstar htstar).le).symm
    · have hgt_xs : case2XStar a b u_a u_b < d :=
        lt_of_le_of_ne (not_lt.mp hsub1) (Ne.symm hsub2)
      simp only [hsub1, hsub2, ↓reduceIte, case2GammaDSub3_def]
      by_cases htstar : t ≤ case2TStar a b u_a u_b
      · have hsq0 := lt_sq_of_sqrt_lt (by linarith [htr.2.1, htr.2.2] :
          Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) < d - a) (by positivity)
        have htstar_lt_td : case2TStar a b u_a u_b < (d - a) ^ 2 / (2 * (u_a + u_b)) :=
          (lt_div_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mpr (by linarith)
        simp only [htstar, le_trans htstar htstar_lt_td.le, ↓reduceIte]
        exact (max_eq_left ((hle_tstar htstar).trans hgt_xs.le)).symm
      · simp only [htstar, ↓reduceIte]; exact max_add_sqrt_eq had.le (add_pos hua hub)

end CurveOrdering

/-! ### 2. Five-Region Pointwise Limits -/

section RegionLimits

private lemma case2_limit_Ioo_ab {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hax : a < x) (hxc : x ≠ c) (hxb : x < b)
    (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 < t) (hga : x ≠ a + Real.sqrt (2 * u_a * t)) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < a + Real.sqrt (2 * u_a * t) then ((x - a) / t, (0 : ℝ))
        else (0, if x < c then 0 else ρ_c))) := by
  have hxd := hxb.trans hbd
  have hMR : expMid a b u_a x t < expRight b u_a u_b x t := by
    rw [expMid_lt_expRight_of_Ioo hax hxb ht]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hxb), mul_pos hub ht]
  rcases lt_or_gt_of_ne hga with hlt | hgt
  · have hLM := (expLeft_lt_expMid_of_Ioo hax hxb ht).mpr
      (sq_lt_of_lt_sqrt (by linarith) (sub_pos.mpr hax).le)
    have hlim := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hxc hxb.ne hxd.ne hLM (hLM.trans hMR)
    simp only [not_lt.mpr hax.le, ↓reduceIte] at hlim
    rw [ite_pos' hlt]; exact hlim.1.prodMk_nhds hlim.2
  · have hML := (expMid_lt_expLeft_of_Ioo hax hxb ht).mpr
      (lt_sq_of_sqrt_lt (by linarith) (by positivity))
    have hlim := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hxc hxb.ne hxd.ne hML hMR
    simp only [not_lt.mpr hax.le, hxb, ↓reduceIte] at hlim
    rw [ite_neg' (not_lt_of_gt hgt)]; exact hlim.1.prodMk_nhds hlim.2

private lemma case2_limit_gt_b {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hbx : b < x) (hxd : x ≠ d)
    (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 < t)
    (hpa : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t))
    (hpb : x ≠ b + Real.sqrt (2 * u_b * t)) (hl : x ≠ (a + b) / 2 + (u_a / (b - a)) * t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (let pa := a + Real.sqrt (2 * (u_a + u_b) * t)
        let pb := b + Real.sqrt (2 * u_b * t); let l := (a + b) / 2 + (u_a / (b - a)) * t
        if max pa pb < x then ((0 : ℝ), if x < d then ρ_c else ρ_c + ρ_d)
        else if (pa < x ∧ x < pb) ∨ (l < x ∧ x < min pa pb) then ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  dsimp only; have hab := hac.trans hcb; have hax := hab.trans hbx; have hcx := hcb.trans hbx
  set pa := a + Real.sqrt (2 * (u_a + u_b) * t)
  set pb := b + Real.sqrt (2 * u_b * t); set l := (a + b) / 2 + (u_a / (b - a)) * t
  have hpa_lt : x < pa → expLeft a x t < expRight b u_a u_b x t := fun h ↦
    (expLeft_lt_expRight_of_gt hab hbx ht).mpr
      (sq_lt_of_lt_sqrt (by linarith) (sub_pos.mpr hax).le)
  have hlt_pa : pa < x → expRight b u_a u_b x t < expLeft a x t := fun h ↦
    (expRight_lt_expLeft_of_gt hab hbx ht).mpr (lt_sq_of_sqrt_lt (by linarith) (by positivity))
  have hpb_lt : x < pb → expMid a b u_a x t < expRight b u_a u_b x t := fun h ↦
    (expMid_lt_expRight_of_gt hab hbx ht).mpr
      (sq_lt_of_lt_sqrt (by linarith) (sub_pos.mpr hbx).le)
  have hlt_pb : pb < x → expRight b u_a u_b x t < expMid a b u_a x t := fun h ↦
    (expRight_lt_expMid_of_gt hab hbx ht).mpr (lt_sq_of_sqrt_lt (by linarith) (by positivity))
  by_cases hmax : max pa pb < x
  · rw [ite_pos' hmax]
    have hlim := tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
      hax.ne' hcx.ne' hbx.ne' hxd (hlt_pa (lt_of_le_of_lt (le_max_left _ _) hmax))
      (hlt_pb (lt_of_le_of_lt (le_max_right _ _) hmax))
    simp only [not_lt.mpr hbx.le, ↓reduceIte] at hlim; exact hlim.1.prodMk_nhds hlim.2
  · rw [ite_neg' hmax]
    by_cases hmid : (pa < x ∧ x < pb) ∨ (l < x ∧ x < min pa pb)
    · rw [ite_pos' hmid]
      have hM : expMid a b u_a x t < expLeft a x t ∧
          expMid a b u_a x t < expRight b u_a u_b x t := by
        rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(hpb_lt h2).trans (hlt_pa h1), hpb_lt h2⟩
        · exact ⟨(expMid_lt_expLeft_of_gt hab hbx ht).mpr h1,
            hpb_lt (lt_of_lt_of_le h2 (min_le_right _ _))⟩
      have hlim := tendsto_viscous_of_expMid_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
        hax.ne' hcx.ne' hbx.ne' hxd hM.1 hM.2
      simp only [not_lt.mpr hax.le, not_lt.mpr hbx.le, not_lt.mpr hcx.le, ↓reduceIte] at hlim
      exact hlim.1.prodMk_nhds hlim.2
    · rw [ite_neg' hmid]
      have hL : expLeft a x t < expMid a b u_a x t ∧
          expLeft a x t < expRight b u_a u_b x t := by
        rcases lt_or_gt_of_ne hpb with hxb' | hpb'
        · have hxa' := lt_of_le_of_ne (not_lt.mp fun hgt ↦ hmid (Or.inl ⟨hgt, hxb'⟩)) hpa
          have hxl' := lt_of_le_of_ne
            (not_lt.mp fun hgt ↦ hmid (Or.inr ⟨hgt, lt_min hxa' hxb'⟩)) hl
          exact ⟨(expLeft_lt_expMid_of_gt hab hbx ht).mpr hxl', hpa_lt hxa'⟩
        · have hxa' : x < pa := (le_max_iff.mp (not_lt.mp hmax)).elim
            (fun h1 ↦ lt_of_le_of_ne h1 hpa) (fun h1 ↦ (not_le_of_gt hpb' h1).elim)
          exact ⟨(hpa_lt hxa').trans (hlt_pb hpb'), hpa_lt hxa'⟩
      have hlim := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
        hax.ne' hcx.ne' hbx.ne' hxd hL.1 hL.2
      simp only [not_lt.mpr hax.le, ↓reduceIte] at hlim; exact hlim.1.prodMk_nhds hlim.2

/-- Case 2 (`u_a > 0`, `u_b > 0`) vanishing-viscosity limit in Region 1 (`x < a`). -/
theorem case2_limit_region1 {a c b d u_a u_b ρ_c ρ_d x t : ℝ} (hxa : x < a) (hac : a < c)
    (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 < t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
  have hab := hac.trans hcb
  have hLM : expLeft a x t < expMid a b u_a x t := by
    rw [expLeft_lt_expMid_of_lt hxa ht]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hxa), mul_pos hua ht]
  have hLR : expLeft a x t < expRight b u_a u_b x t := by
    rw [expLeft_lt_expRight_of_lt hab hxa ht]
    nlinarith [sq_pos_of_pos (sub_pos.mpr (hxa.trans hab)), mul_pos (add_pos hua hub) ht]
  have hlim := tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht
    hxa.ne (hxa.trans hac).ne (hxa.trans hab).ne (hxa.trans (hab.trans hbd)).ne hLM hLR
  simp only [hxa, ↓reduceIte] at hlim; exact hlim.1.prodMk_nhds hlim.2

/-- Case 2 (`u_a > 0`, `u_b > 0`) vanishing-viscosity limit in Region 2 (`a < x < c`). -/
theorem case2_limit_region2 {a c b d u_a u_b ρ_c ρ_d x t : ℝ} (hax : a < x) (hxc : x < c)
    (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 < t)
    (hga : x ≠ a + Real.sqrt (2 * u_a * t)) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < a + Real.sqrt (2 * u_a * t) then ((x - a) / t, (0 : ℝ)) else (0, 0))) := by
  have hlim := case2_limit_Ioo_ab (ρ_c := ρ_c) (ρ_d := ρ_d)
    (hax.trans hxc) hcb hbd hax hxc.ne (hxc.trans hcb) hua hub ht hga
  rwa [ite_pos' hxc] at hlim

/-- Case 2 (`u_a > 0`, `u_b > 0`) vanishing-viscosity limit in Region 3 (`c < x < b`). -/
theorem case2_limit_region3 {a c b d u_a u_b ρ_c ρ_d x t : ℝ} (hac : a < c) (hcx : c < x)
    (hxb : x < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 < t)
    (hga : x ≠ a + Real.sqrt (2 * u_a * t)) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < a + Real.sqrt (2 * u_a * t) then ((x - a) / t, (0 : ℝ)) else (0, ρ_c))) := by
  have hlim := case2_limit_Ioo_ab (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac (hcx.trans hxb) hbd (hac.trans hcx) hcx.ne' hxb hua hub ht hga
  rwa [ite_neg' (not_lt_of_gt hcx)] at hlim

/-- Case 2 (`u_a > 0`, `u_b > 0`) vanishing-viscosity limit in Region 4 (`b < x < d`). -/
theorem case2_limit_region4 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbx : b < x) (hxd : x < d) (hua : 0 < u_a) (hub : 0 < u_b)
    (ht : 0 < t) (hpa : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t))
    (hpb : x ≠ b + Real.sqrt (2 * u_b * t)) (hl : x ≠ (a + b) / 2 + (u_a / (b - a)) * t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (let pa := a + Real.sqrt (2 * (u_a + u_b) * t)
        let pb := b + Real.sqrt (2 * u_b * t); let l := (a + b) / 2 + (u_a / (b - a)) * t
        if max pa pb < x then ((0 : ℝ), ρ_c)
        else if (pa < x ∧ x < pb) ∨ (l < x ∧ x < min pa pb) then ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  have hlim := case2_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb (hbx.trans hxd) hbx hxd.ne hua hub ht hpa hpb hl
  dsimp only at hlim ⊢; rwa [ite_pos' hxd] at hlim

/-- Case 2 (`u_a > 0`, `u_b > 0`) vanishing-viscosity limit in Region 5 (`d < x`). -/
theorem case2_limit_region5 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hdx : d < x) (hua : 0 < u_a) (hub : 0 < u_b)
    (ht : 0 < t) (hpa : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t))
    (hpb : x ≠ b + Real.sqrt (2 * u_b * t)) (hl : x ≠ (a + b) / 2 + (u_a / (b - a)) * t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (let pa := a + Real.sqrt (2 * (u_a + u_b) * t)
        let pb := b + Real.sqrt (2 * u_b * t); let l := (a + b) / 2 + (u_a / (b - a)) * t
        if max pa pb < x then ((0 : ℝ), ρ_c + ρ_d)
        else if (pa < x ∧ x < pb) ∨ (l < x ∧ x < min pa pb) then ((x - b) / t, ρ_c)
        else ((x - a) / t, 0))) := by
  have hlim := case2_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd (hbd.trans hdx) hdx.ne' hua hub ht hpa hpb hl
  dsimp only at hlim ⊢; rwa [ite_neg' (not_lt_of_gt hdx)] at hlim

end RegionLimits

/-! ### 3. Global Almost-Everywhere Vanishing-Viscosity Limits -/

section GlobalAELimits

private lemma case2_b_lt_line {a b u_a t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (ht : case2Ta1 a b u_a < t) : b < (a + b) / 2 + (u_a / (b - a)) * t := by
  have h1 := (case2_line_eq_pa_at_ta1 hab hua).1; nlinarith [div_pos hua (sub_pos.mpr hab)]

private lemma case2_p0_le_b {a b u_a t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (ht : t ≤ case2Ta1 a b u_a) : a + Real.sqrt (2 * u_a * t) ≤ b := by
  rw [case2Ta1_def] at ht
  have hsq : 2 * u_a * t ≤ (b - a) ^ 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * u_a)).mp ht]
  linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hab).le, hsq⟩]

private lemma case2GammaC_eq_max {a c b u_a u_b t : ℝ} (hac : a < c) (hcb : c < b)
    (hua : 0 < u_a) (hub : 0 < u_b) :
    case2GammaC a c b u_a u_b t = max c (case2GammaA a b u_a u_b t) := by
  have hab := hac.trans hcb; rw [case2GammaC_def, case2GammaA_def]
  by_cases ht1 : t ≤ case2Ta1 a b u_a
  · simp only [ht1, ↓reduceIte]; exact max_add_sqrt_eq hac.le hua
  · have ht1' := not_le.mp ht1
    have hca_lt : (c - a) ^ 2 / (2 * u_a) < case2Ta1 a b u_a := by
      rw [case2Ta1_def]
      exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) (by linarith)) (by positivity)
    simp only [ht1, not_le_of_gt (hca_lt.trans ht1'), ↓reduceIte]; split_ifs
    · exact (max_eq_right (hcb.le.trans (case2_b_lt_line hab hua ht1').le)).symm
    · exact (max_eq_right (hcb.le.trans (case2_b_lt_pa_of_ta1_lt hab hua hub ht1').le)).symm

private lemma case2_gt_b_elim_left {x pa pb l : ℝ} (hxp : x < pa) (hxl : x < l) :
    ¬ max pa pb < x ∧ ¬ ((pa < x ∧ x < pb) ∨ (l < x ∧ x < min pa pb)) :=
  ⟨not_lt_of_gt (hxp.trans_le (le_max_left _ _)),
    fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ not_lt_of_gt hxp h1) (fun ⟨h1, _⟩ ↦ not_lt_of_gt hxl h1)⟩

private lemma case2_gt_b_pair {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hbx : b < x) (hxd : x ≠ d)
    (hua : 0 < u_a) (hub : 0 < u_b) (ht : 0 < t)
    (hpa : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t))
    (hpb : x ≠ b + Real.sqrt (2 * u_b * t)) (hl : x ≠ (a + b) / 2 + (u_a / (b - a)) * t) :
    Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (if x < case2GammaA a b u_a u_b t then ((x - a) / t, (0 : ℝ))
        else if x < case2GammaB2 a b u_a u_b t then ((x - b) / t, ρ_c)
        else ((0 : ℝ), if x < d then ρ_c else ρ_c + ρ_d))) := by
  have hab := hac.trans hcb
  have hlim := case2_limit_gt_b (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hbx hxd hua hub ht hpa hpb hl
  dsimp only at hlim
  set pa := a + Real.sqrt (2 * (u_a + u_b) * t)
  set pb := b + Real.sqrt (2 * u_b * t); set l := (a + b) / 2 + (u_a / (b - a)) * t
  have hle_tstar (ht2 : t ≤ case2TStar a b u_a u_b) (hlx : l < x) :
      Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
          viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
        (𝓝 (if x < pb then ((x - b) / t, ρ_c)
          else ((0 : ℝ), if x < d then ρ_c else ρ_c + ρ_d))) := by
    have hle_pa : pa ≤ pb := by
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · exact (case2_line_eq_pa_at_tStar hab hua hub).2.1.le
      · exact ((case2_pa_lt_pb_iff hab hua hub ht.le).mpr hlt).le
    rcases lt_or_gt_of_ne hpb with hxb' | hpb'
    · have hmid : (pa < x ∧ x < pb) ∨ (l < x ∧ x < min pa pb) := (lt_or_gt_of_ne hpa).elim
        (fun hxp ↦ Or.inr ⟨hlx, lt_min hxp hxb'⟩) (fun hpx ↦ Or.inl ⟨hpx, hxb'⟩)
      rw [ite_neg' (not_lt_of_gt (hxb'.trans_le (le_max_right _ _))), ite_pos' hmid] at hlim
      rwa [ite_pos' hxb']
    · rw [ite_pos' (max_lt (hle_pa.trans_lt hpb') hpb')] at hlim
      rwa [ite_neg' (not_lt_of_gt hpb')]
  rw [case2GammaA_def, case2GammaB2_def]
  by_cases ht1 : t ≤ case2Ta1 a b u_a
  · have ht_lt := lt_of_le_of_lt ht1 (case2Ta1_lt_case2TStar hab hua hub)
    have hl_le : l ≤ b := by
      dsimp only [l]; have h1 := (case2_line_eq_pa_at_ta1 hab hua).1
      nlinarith [div_nonneg hua.le (sub_pos.mpr hab).le]
    rw [ite_pos' ht1, ite_pos' ht_lt.le,
      ite_neg' (not_lt_of_gt ((case2_p0_le_b hab hua ht1).trans_lt hbx))]
    exact hle_tstar ht_lt.le (hl_le.trans_lt hbx)
  · have ht1' := not_le.mp ht1
    by_cases ht2 : t ≤ case2TStar a b u_a u_b
    · rw [ite_neg' ht1, ite_pos' ht2, ite_pos' ht2]
      rcases lt_or_gt_of_ne hl with hxl | hlx
      · have hlt_pa : x < pa := by
          rcases eq_or_lt_of_le ht2 with rfl | hlt
          · exact hxl.trans_eq (case2_line_eq_pa_at_tStar hab hua hub).1
          · exact hxl.trans (case2_line_lt_pa_of_ta1_lt_of_lt_tStar hab hua hub ht1' hlt)
        obtain ⟨h1, h2⟩ := case2_gt_b_elim_left (pb := pb) hlt_pa hxl
        rw [ite_neg' h1, ite_neg' h2] at hlim; rwa [ite_pos' hxl]
      · rw [ite_neg' (not_lt_of_gt hlx)]; exact hle_tstar ht2 hlx
    · have ht2' := not_le.mp ht2
      have hpb_pa := (case2_pb_lt_pa_iff hab hua hub ht.le).mpr ht2'
      rw [ite_neg' ht1, ite_neg' ht2, ite_neg' ht2]
      rcases lt_or_gt_of_ne hpa with hxp | hpx
      · obtain ⟨h1, h2⟩ := case2_gt_b_elim_left (pb := pb) hxp
          (hxp.trans (case2_pa_lt_line_of_tStar_lt hab hua hub ht ht2'))
        rw [ite_neg' h1, ite_neg' h2] at hlim; rwa [ite_pos' hxp]
      · rw [ite_pos' (max_lt hpx (hpb_pa.trans hpx))] at hlim
        rwa [ite_neg' (not_lt_of_gt hpx), ite_neg' (not_lt_of_gt hpx)]

private lemma case2_tendsto_pair_ae {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b) :
    ∀ t > 0, ∀ᵐ x : ℝ, Tendsto (fun ε ↦ (viscousVelocity a b u_a u_b ε x t,
        viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)) (𝓝[>] 0)
      (𝓝 (case2Velocity a b u_a u_b x t, twoJumpPotential ρ_c ρ_d
        (case2GammaC a c b u_a u_b t) (case2GammaD a b d u_a u_b t) x)) := by
  intro t ht; have hab := hac.trans hcb
  let S : Set ℝ := {a, c, b, d, a + Real.sqrt (2 * u_a * t), a + Real.sqrt (2 * (u_a + u_b) * t),
    b + Real.sqrt (2 * u_b * t), (a + b) / 2 + (u_a / (b - a)) * t}
  refine ae_of_finite_exceptions (S := S) (by simp [S]) fun x hx ↦ ?_
  have hxa : x ≠ a := fun h ↦ hx (by simp [S, h]); have hxc : x ≠ c := fun h ↦ hx (by simp [S, h])
  have hxb : x ≠ b := fun h ↦ hx (by simp [S, h]); have hxd : x ≠ d := fun h ↦ hx (by simp [S, h])
  have hp0 : x ≠ a + Real.sqrt (2 * u_a * t) := fun h ↦ hx (by simp [S, h])
  have hpa : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t) := fun h ↦ hx (by simp [S, h])
  have hpb : x ≠ b + Real.sqrt (2 * u_b * t) := fun h ↦ hx (by simp [S, h])
  have hl : x ≠ (a + b) / 2 + (u_a / (b - a)) * t := fun h ↦ hx (by simp [S, h])
  have hgc_eq := case2GammaC_eq_max (t := t) hac hcb hua hub
  have hgd_eq := case2GammaD_eq_max (t := t) hab hbd hua hub
  have hcd_le := case2GammaC_le_case2GammaD hac hcb hbd hua hub ht.le
  have hc_le_gc : c ≤ case2GammaC a c b u_a u_b t := hgc_eq ▸ le_max_left _ _
  have hd_le_gd : d ≤ case2GammaD a b d u_a u_b t := hgd_eq ▸ le_max_left _ _
  have hgb1_eq : case2GammaB1 a b u_a u_b t = max b (case2GammaA a b u_a u_b t) := by
    rw [case2GammaB1_def, case2GammaA_def]; by_cases ht1 : t ≤ case2Ta1 a b u_a
    · simp only [ht1, ↓reduceIte]; exact (max_eq_left (case2_p0_le_b hab hua ht1)).symm
    · simp only [ht1, ↓reduceIte]; split_ifs
      · exact (max_eq_right (case2_b_lt_line hab hua (not_le.mp ht1)).le).symm
      · exact (max_eq_right (case2_b_lt_pa_of_ta1_lt hab hua hub (not_le.mp ht1)).le).symm
  rcases lt_or_gt_of_ne hxa with hlt_a | hgt_a
  · have hlim := case2_limit_region1 (ρ_c := ρ_c) (ρ_d := ρ_d) hlt_a hac hcb hbd hua hub ht
    have hb_le : b ≤ case2GammaB1 a b u_a u_b t := hgb1_eq ▸ le_max_left _ _
    rwa [case2Velocity_def, ite_neg' (fun h ↦ not_lt_of_gt hlt_a h.1),
      ite_neg' (fun h ↦ not_lt_of_gt ((hlt_a.trans hab).trans_le hb_le) h.1),
      twoJumpPotential_of_lt_left (hlt_a.trans (hac.trans_le hc_le_gc))]
  · rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
    · have hlim := case2_limit_Ioo_ab (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd hgt_a hxc hlt_b hua hub ht hp0
      have hxd' : x < case2GammaD a b d u_a u_b t := hlt_b.trans (hbd.trans_le hd_le_gd)
      rw [case2Velocity_def]
      by_cases ht1 : t ≤ case2Ta1 a b u_a
      · have hga : case2GammaA a b u_a u_b t = a + Real.sqrt (2 * u_a * t) := by
          rw [case2GammaA_def, ite_pos' ht1]
        have hgb1 : case2GammaB1 a b u_a u_b t = b := by rw [case2GammaB1_def, ite_pos' ht1]
        rw [hga, hgb1]
        rcases lt_or_gt_of_ne hp0 with hxp0 | hp0x
        · rw [ite_pos' hxp0] at hlim
          rwa [ite_pos' ⟨hgt_a, hxp0⟩,
            twoJumpPotential_of_lt_left (hgc_eq ▸ hga ▸ lt_max_of_lt_right hxp0)]
        · rw [ite_neg' (not_lt_of_gt hp0x)] at hlim
          rw [ite_neg' (fun h ↦ not_lt_of_gt hp0x h.2), ite_neg' (fun h ↦ not_lt_of_gt hlt_b h.1)]
          rcases lt_or_gt_of_ne hxc with hlt_c | hgt_c
          · rw [ite_pos' hlt_c] at hlim
            rwa [twoJumpPotential_of_lt_left (hlt_c.trans_le hc_le_gc)]
          · rw [ite_neg' (not_lt_of_gt hgt_c)] at hlim
            rwa [twoJumpPotential_of_mem_Ico (hgc_eq ▸ hga ▸ max_le hgt_c.le hp0x.le) hxd']
      · have ht1' := not_le.mp ht1
        have hb_p0 : b < a + Real.sqrt (2 * u_a * t) := by
          have h := ht1'; rw [case2Ta1_def] at h
          linarith [Real.lt_sqrt_of_sq_lt
            (by linarith [(div_lt_iff₀ (by positivity : 0 < 2 * u_a)).mp h] :
              (b - a) ^ 2 < 2 * u_a * t)]
        have hxga : x < case2GammaA a b u_a u_b t := by
          rw [case2GammaA_def, ite_neg' ht1]; split_ifs
          · exact hlt_b.trans (case2_b_lt_line hab hua ht1')
          · exact hlt_b.trans (case2_b_lt_pa_of_ta1_lt hab hua hub ht1')
        rw [ite_pos' (hlt_b.trans hb_p0)] at hlim
        rwa [ite_pos' ⟨hgt_a, hxga⟩,
          twoJumpPotential_of_lt_left (hgc_eq ▸ lt_max_of_lt_right hxga)]
    · have hpair := case2_gt_b_pair (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd hgt_b hxd hua hub ht hpa hpb hl
      rw [case2Velocity_def, hgb1_eq]
      have hx_ga : x ≠ case2GammaA a b u_a u_b t := by
        rw [case2GammaA_def]; split_ifs <;> assumption
      rcases lt_or_gt_of_ne hx_ga with hlt_ga | hgt_ga
      · rw [ite_pos' hlt_ga] at hpair
        rwa [ite_pos' ⟨hgt_a, hlt_ga⟩,
          twoJumpPotential_of_lt_left (hgc_eq ▸ lt_max_of_lt_right hlt_ga)]
      · have hgc_x : case2GammaC a c b u_a u_b t ≤ x :=
          hgc_eq ▸ max_le (hcb.trans hgt_b).le hgt_ga.le
        rw [ite_neg' (not_lt_of_gt hgt_ga)] at hpair
        rw [ite_neg' (fun h ↦ not_lt_of_gt hgt_ga h.2)]
        have hx_gb2 : x ≠ case2GammaB2 a b u_a u_b t := by
          rw [case2GammaB2_def]; split_ifs <;> assumption
        rcases lt_or_gt_of_ne hx_gb2 with hlt_gb2 | hgt_gb2
        · rw [ite_pos' hlt_gb2] at hpair
          rwa [ite_pos' ⟨max_lt hgt_b hgt_ga, hlt_gb2⟩,
            twoJumpPotential_of_mem_Ico hgc_x (hgd_eq ▸ lt_max_of_lt_right hlt_gb2)]
        · rw [ite_neg' (not_lt_of_gt hgt_gb2)] at hpair
          rw [ite_neg' (fun h ↦ not_lt_of_gt hgt_gb2 h.2)]
          rcases lt_or_gt_of_ne hxd with hlt_d | hgt_d
          · rw [ite_pos' hlt_d] at hpair
            rwa [twoJumpPotential_of_mem_Ico hgc_x (hlt_d.trans_le hd_le_gd)]
          · rw [ite_neg' (not_lt_of_gt hgt_d)] at hpair
            rwa [twoJumpPotential_of_le_right hcd_le (hgd_eq ▸ max_le hgt_d.le hgt_gb2.le)]

/-- Global a.e. convergence of `viscousVelocity` to `case2Velocity` in Case 2. -/
theorem case2_tendsto_velocity_ae {a b u_a u_b : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : 0 < u_b) : ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (case2Velocity a b u_a u_b x t)) := fun t ht ↦
  (case2_tendsto_pair_ae (ρ_c := 0) (ρ_d := 0) (c := (a + b) / 2) (d := b + 1)
    (by linarith) (by linarith) (by linarith) hua hub t ht).mono fun _ ↦ tendsto_fst_of_prod

/-- Global a.e. vanishing-viscosity convergence of `viscousPotentialR` in Case 2. -/
theorem case2_tendsto_potentialR_ae {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (twoJumpPotential ρ_c ρ_d (case2GammaC a c b u_a u_b t)
          (case2GammaD a b d u_a u_b t) x)) := fun t ht ↦
  (case2_tendsto_pair_ae hac hcb hbd hua hub t ht).mono fun _ ↦ tendsto_snd_of_prod

end GlobalAELimits

/-! ### 4. Distributional Density Limits -/

section DistributionalLimits

/-- Vanishing-viscosity distributional limit of `viscousDensity` in Case 2 (`u_a > 0`,
`u_b > 0`). -/
theorem case2_tendsto_twoDeltaDensityPairing {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ),
        ∫ x : ℝ, viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * φ x t)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityPairing ρ_c ρ_d
        (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b) φ)) := by
  simp_rw [viscousDensity_def]; have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_twoDeltaDensity_of_tendsto_potential
    (measurable_case2GammaC a c b u_a u_b) (measurable_case2GammaD a b d u_a u_b)
    (fun _ ht ↦ case2GammaC_le_case2GammaD hac hcb hbd hua hub ht.le)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε) (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case2_tendsto_potentialR_ae hac hcb hbd hua hub)
    (fun _ _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ x) hφ_cd hφ_supp

/-- Vanishing-viscosity distributional limit in `𝓓'(upperHalfPlane, ℝ)` for Case 2. -/
theorem case2_tendsto_twoDeltaDensityDist {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : 0 < u_b)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane
          (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε)) volume ⊤) φ)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityDist ρ_c ρ_d (case2GammaC a c b u_a u_b)
        (case2GammaD a b d u_a u_b) (measurable_case2GammaC a c b u_a u_b)
        (measurable_case2GammaD a b d u_a u_b) φ)) := by
  have hab : a ≤ b := (hac.trans hcb).le
  exact tendsto_lineDeriv_ofFun_twoDeltaDensity
    (measurable_case2GammaC a c b u_a u_b) (measurable_case2GammaD a b d u_a u_b)
    (fun _ ht ↦ case2GammaC_le_case2GammaD hac hcb hbd hua hub ht.le)
    (fun ε hε ↦ aestronglyMeasurable_viscousPotentialR hab hε) (contDiff_viscousPotentialR_x hab)
    (fun ε _ x t _ ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case2_tendsto_potentialR_ae hac hcb hbd hua hub)
    (fun _ _ ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ x) φ

end DistributionalLimits

end Papers.arxiv_2209_07142

end
