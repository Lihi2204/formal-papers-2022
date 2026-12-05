module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06131.SpacelikeTimelikeAxisExamples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed Form (`α = 1/4`) & Rotation-Axis Intersection for Spacelike Translators (Timelike Axis)

Continuation of `SpacelikeTimelikeAxisExamples.lean` formalizing Corollary 3.3 ($\alpha = 1/4$)
and Corollary 3.4 in Section 3.1 of Aydin–López
(`arXiv:2202.06131`).

## Main declarations

- **Explicit closed form for `α = 1/4` (Corollary 3.3)**:
  `timelikeAxisSpacelikeQuarterClosedForm`, `timelikeAxisSpacelikeQuarterClosedForm_def`,
  `spacelike_timelikeAxis_quarter`, `spacelike_timelikeAxis_quarter_classification`.
- **Intersection with the rotation axis (Corollary 3.4, )**:
  `not_orthogonal_axis_spacelike_timelikeAxis`, `exists_conical_axis_spacelike_timelikeAxis`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 3.1,
  lines 250–266.

## Formalization Notes

- In Corollary 3.3 (`main.tex` line 247), the stated domain $r \in (0, \sqrt{1 - m})$ for $m < 1$
  omits the lower bound $r > \sqrt{-m}$ from Theorem 3.2 when $m < 0$: on $(0, \sqrt{-m}]$ the
  profile has $f'(r)^2 = 1 - m - r^2 \ge 1$, so `rotTimelikeAxisParam f` is timelike or degenerate
  rather than spacelike. The sharp domain $(\max(0, \sqrt{-m}), \sqrt{1 - m})$ is formalized here,
  and explicit refutations on $(0, \sqrt{-m}]$ appear in `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Interval

namespace Papers.arxiv_2202_06131

private lemma hasDerivAt_sq_quarter (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
  convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
  · ext t; simp [sq]
  · simp only [id_eq]; ring

private lemma hasDerivAt_sqrt_sub_sq {c r : ℝ} (hc : 0 < c - r ^ 2) :
    HasDerivAt (fun t ↦ Real.sqrt (c - t ^ 2)) (-r / Real.sqrt (c - r ^ 2)) r := by
  have hs_ne : Real.sqrt (c - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  convert ((hasDerivAt_sq_quarter r).const_sub c).sqrt (ne_of_gt hc) using 1
  field_simp [hs_ne]

/-! ### 1. Corollary 3.3: Explicit Closed Form for `α = 1/4` -/

/-- Closed-form antiderivative `(1/2)(r √(1 - m - r²) - (m - 1) arctan(r / √(1 - m - r²)))`
for `α = 1/4` (Corollary 3.3). -/
noncomputable def timelikeAxisSpacelikeQuarterClosedForm (m r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (1 - m - r ^ 2) -
    (m - 1) * Real.arctan (r / Real.sqrt (1 - m - r ^ 2)))

/-- Defining equation for `timelikeAxisSpacelikeQuarterClosedForm`. -/
theorem timelikeAxisSpacelikeQuarterClosedForm_def (m r : ℝ) :
    timelikeAxisSpacelikeQuarterClosedForm m r =
      (1 / 2) * (r * Real.sqrt (1 - m - r ^ 2) -
        (m - 1) * Real.arctan (r / Real.sqrt (1 - m - r ^ 2))) := rfl

private lemma quarter_profile_eq (m r : ℝ) :
    timelikeAxisSpacelikeProfileGen (1 / 4) m r = Real.sqrt (1 - m - r ^ 2) := by
  rw [timelikeAxisSpacelikeProfileGen_def]
  have h1 : (2 * ((1 : ℝ) / 4) - 1) / (2 * ((1 : ℝ) / 4)) = -1 := by norm_num
  have h2 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
  rw [h1, h2, Real.rpow_one]; congr 1; ring

private lemma hasDerivAt_quarterClosedForm {m r : ℝ} (hm : m < 1)
    (hr : r ∈ Set.Ioo 0 (Real.sqrt (1 - m))) :
    HasDerivAt (timelikeAxisSpacelikeQuarterClosedForm m)
      (timelikeAxisSpacelikeProfileGen (1 / 4) m r) r := by
  have hb_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr (by linarith)
  have hr2_lt : r ^ 2 < 1 - m := by
    calc r ^ 2 < Real.sqrt (1 - m) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)
      _ = 1 - m := Real.sq_sqrt (by linarith)
  have hu_pos : 0 < 1 - m - r ^ 2 := by linarith
  have hsq : Real.sqrt (1 - m - r ^ 2) ^ 2 = 1 - m - r ^ 2 := Real.sq_sqrt (le_of_lt hu_pos)
  have hs_ne : Real.sqrt (1 - m - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  have hu_ne : 1 - m - r ^ 2 ≠ 0 := ne_of_gt hu_pos
  have hs_at := hasDerivAt_sqrt_sub_sq hu_pos
  have hterm1 : HasDerivAt (fun t ↦ t * Real.sqrt (1 - m - t ^ 2))
      (Real.sqrt (1 - m - r ^ 2) + r * (-r / Real.sqrt (1 - m - r ^ 2))) r := by
    simpa using (hasDerivAt_id r).fun_mul hs_at
  have hquot_at : HasDerivAt (fun t ↦ t / Real.sqrt (1 - m - t ^ 2))
      ((1 - m) / ((1 - m - r ^ 2) * Real.sqrt (1 - m - r ^ 2))) r := by
    have hd := (hasDerivAt_id r).fun_div hs_at hs_ne
    convert hd using 1
    · ext y; simp
    · simp only [id_eq]; field_simp [hs_ne]; rw [hsq]; ring
  have hatan_at : HasDerivAt (fun t ↦ Real.arctan (t / Real.sqrt (1 - m - t ^ 2)))
      (1 / Real.sqrt (1 - m - r ^ 2)) r := by
    change HasDerivAt (Real.arctan ∘ fun t ↦ t / Real.sqrt (1 - m - t ^ 2)) _ r
    have hd := (Real.hasDerivAt_arctan (r / Real.sqrt (1 - m - r ^ 2))).comp r hquot_at
    convert hd using 1
    have hm1_ne : 1 - m ≠ 0 := by linarith
    field_simp [hs_ne, hu_ne, hm1_ne]; rw [hsq]; ring
  rw [quarter_profile_eq]
  have hd := (hterm1.fun_sub (hatan_at.const_mul (m - 1))).const_mul (1 / 2)
  convert hd using 1
  · ext y; unfold timelikeAxisSpacelikeQuarterClosedForm; ring
  · field_simp [hs_ne]; rw [hsq]; ring

/-- **Corollary 3.3 (sufficiency for `α = 1/4`)**: for every `m < 1`, `c₀ ∈ ℝ`, and `s ∈ {1, -1}`,
the closed-form generating curve `f(r) = c₀ + s * timelikeAxisSpacelikeQuarterClosedForm m r`
defines a spacelike rotational `K^{1/4}`-translator on `(a, √(1 - m)) × (θ₁, θ₂)` where
`a = √(-m)` if `m < 0` and `a = 0` if `0 ≤ m < 1`. -/
theorem spacelike_timelikeAxis_quarter {m c₀ s : ℝ} (hm : m < 1) (hs : s = 1 ∨ s = -1) :
    let a := if m < 0 then Real.sqrt (-m) else 0
    let b := Real.sqrt (1 - m)
    let f : ℝ → ℝ := fun r ↦ c₀ + s * timelikeAxisSpacelikeQuarterClosedForm m r
    0 ≤ a ∧ a < b ∧ DifferentiableOn ℝ f (Set.Ioo a b) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      ∀ θ₁ θ₂ : ℝ, IsSpacelikeKAlphaTranslatorOn (1 / 4) ![0, 0, 1]
        (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
        (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂)) := by
  intro a b f
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha_nonneg : 0 ≤ a := by dsimp [a]; split_ifs <;> positivity
  have hab : a < b := by
    dsimp [a, b]; split_ifs with hm_neg
    · exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    · exact hb_pos
  have hsub_full : Set.Ioo a b ⊆ Set.Ioo 0 (Real.sqrt (1 - m)) :=
    Set.Ioo_subset_Ioo ha_nonneg le_rfl
  have hrad_bounds : ∀ r ∈ Set.Ioo a b, 0 < 1 - m - r ^ 2 ∧ 1 - m - r ^ 2 < 1 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha_nonneg hr.1
    have hr2_lt : r ^ 2 < 1 - m := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos hb_pos]; exact hr.2)
        _ = 1 - m := Real.sq_sqrt (by linarith)
    refine ⟨by linarith, ?_⟩
    by_cases hm_neg : m < 0
    · have ha_eq : a = Real.sqrt (-m) := by simp [a, hm_neg]
      have ha_lt_r : Real.sqrt (-m) < r := ha_eq ▸ hr.1
      have hr2_gt : -m < r ^ 2 := by
        calc -m = Real.sqrt (-m) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (-m), ha_lt_r]
      linarith
    · push Not at hm_neg; linarith [sq_pos_of_pos hr_pos]
  have hf_hasDeriv : ∀ r ∈ Set.Ioo a b,
      HasDerivAt f (s * timelikeAxisSpacelikeProfileGen (1 / 4) m r) r := fun r hr ↦ by
    simpa [f] using ((hasDerivAt_quarterClosedForm hm (hsub_full hr)).const_mul s).const_add c₀
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun r hr ↦ (hf_hasDeriv r hr).differentiableAt.differentiableWithinAt
  have hf'_eq : ∀ r ∈ Set.Ioo a b, deriv f r = s * timelikeAxisSpacelikeProfileGen (1 / 4) m r :=
    fun r hr ↦ (hf_hasDeriv r hr).deriv
  have hprof_diff :
      DifferentiableOn ℝ (timelikeAxisSpacelikeProfileGen (1 / 4) m) (Set.Ioo a b) := by
    rw [funext (quarter_profile_eq m)]
    exact fun r hr ↦
      (hasDerivAt_sqrt_sub_sq (hrad_bounds r hr).1).differentiableAt.differentiableWithinAt
  obtain ⟨hf'_diff, htrans⟩ :=
    isSpacelikeKAlphaTranslatorOn_of_deriv_eq ha_nonneg hs hf_diff hf'_eq hprof_diff
      (fun r hr ↦ by
        rw [quarter_profile_eq]
        exact ⟨Real.sqrt_pos.mpr (hrad_bounds r hr).1,
          (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact (hrad_bounds r hr).2)⟩)
      (fun r hr ↦ by
        have hu_pos := (hrad_bounds r hr).1
        have hs_ne : Real.sqrt (1 - m - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
        have hsq : Real.sqrt (1 - m - r ^ 2) ^ 2 = 1 - m - r ^ 2 := Real.sq_sqrt (le_of_lt hu_pos)
        have hderiv_val : deriv (timelikeAxisSpacelikeProfileGen (1 / 4) m) r =
            -r / Real.sqrt (1 - m - r ^ 2) := by
          rw [funext (quarter_profile_eq m)]; exact (hasDerivAt_sqrt_sub_sq hu_pos).deriv
        rw [quarter_profile_eq, hderiv_val, hsq]
        have hden_pos : 0 < 1 - (1 - m - r ^ 2) := by linarith [(hrad_bounds r hr).2]
        have hquot : -(Real.sqrt (1 - m - r ^ 2) * (-r / Real.sqrt (1 - m - r ^ 2))) /
            (r * (1 - (1 - m - r ^ 2)) ^ 2) = 1 / (1 - (1 - m - r ^ 2)) ^ 2 := by
          field_simp [hs_ne, ne_of_gt (lt_of_le_of_lt ha_nonneg hr.1), ne_of_gt hden_pos]
        refine ⟨by rw [hquot]; exact one_div_pos.mpr (sq_pos_of_pos hden_pos), ?_⟩
        rw [hquot]
        let u := 1 - (1 - m - r ^ 2)
        have hsq' : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hden_pos)
        have hpow4 : ((1 / u ^ 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (1 / Real.sqrt u) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((1 / u ^ 2) ^ _), ← Real.rpow_mul (by positivity)]
          norm_num
          have hs_u_ne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden_pos)
          field_simp [hs_u_ne]
          calc u ^ 2 = (Real.sqrt u ^ 2) ^ 2 := by rw [hsq']
            _ = Real.sqrt u ^ 4 := by ring
        exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp hpow4)
  exact ⟨ha_nonneg, hab, hf_diff, hf'_diff, htrans⟩

/-- **Corollary 3.3 (necessity / classification for `α = 1/4`)**: every spacelike rotational
`K^{1/4}`-translator with timelike rotation axis `ℝ e₃` on `(a, b) × (θ₁, θ₂)` (`0 ≤ a < b`)
has the explicit closed-form generating curve
`f(r) = c₀ ± timelikeAxisSpacelikeQuarterClosedForm m r` with `m < 1`,
`(if m < 0 then √(-m) else 0) ≤ a`, and `b ≤ √(1 - m)`. -/
theorem spacelike_timelikeAxis_quarter_classification {a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsSpacelikeKAlphaTranslatorOn (1 / 4) ![0, 0, 1] (rotTimelikeAxisParam f) N
      (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂))) :
    ∃ m < 1, (if m < 0 then Real.sqrt (-m) else 0) ≤ a ∧ b ≤ Real.sqrt (1 - m) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + timelikeAxisSpacelikeQuarterClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - timelikeAxisSpacelikeQuarterClosedForm m r) := by
  obtain ⟨_, hmid_case, _⟩ :=
    spacelike_timelikeAxis_classification (by norm_num) ha hab hθ hf_diff hf'_diff htrans
  obtain ⟨m, hdom, c₁, hcases⟩ := hmid_case ⟨by norm_num, by norm_num⟩
  have h1 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
  have hcoef : 2 * ((1 : ℝ) / 4) / (2 * ((1 : ℝ) / 4) - 1) = -1 := by norm_num
  have ⟨hm, ha_bound, hb⟩ :
      m < 1 ∧ (if m < 0 then Real.sqrt (-m) else 0) ≤ a ∧ b ≤ Real.sqrt (1 - m) := by
    rcases hdom with ⟨hm_neg, ha_raw, hb⟩ | ⟨hm_nn, hm1, hb⟩
    · rw [h1, one_mul] at hb
      rw [hcoef, neg_one_mul] at ha_raw
      exact ⟨by linarith, by rw [ite_eq_left hm_neg]; exact ha_raw, hb⟩
    · rw [h1, one_mul] at hb
      exact ⟨hm1, by rw [ite_eq_right (not_lt.mpr hm_nn)]; exact ha, hb⟩
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 (Real.sqrt (1 - m)) := Set.Ioo_subset_Ioo ha hb
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hprim : ∀ r ∈ Set.Ioo a b,
      ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileGen (1 / 4) m t =
        timelikeAxisSpacelikeQuarterClosedForm m r -
          timelikeAxisSpacelikeQuarterClosedForm m ((a + b) / 2) := by
    intro r hr
    have hsub' : Set.uIcc ((a + b) / 2) r ⊆ Set.Ioo 0 (Real.sqrt (1 - m)) := by
      rcases le_total ((a + b) / 2) r with h | h
      · rw [Set.uIcc_of_le h]; exact (Set.Icc_subset_Ioo hmid.1 hr.2).trans hsub
      · rw [Set.uIcc_of_ge h]; exact (Set.Icc_subset_Ioo hr.1 hmid.2).trans hsub
    have hcont : ContinuousOn (timelikeAxisSpacelikeProfileGen (1 / 4) m)
        (Set.Ioo 0 (Real.sqrt (1 - m))) := by rw [funext (quarter_profile_eq m)]; fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_quarterClosedForm hm (hsub' hx)) (hcont.mono hsub').intervalIntegrable
  refine ⟨m, hm, ha_bound, hb, ?_⟩
  rcases hcases with hpos | hneg
  · exact ⟨c₁ - timelikeAxisSpacelikeQuarterClosedForm m ((a + b) / 2),
      Or.inl fun r hr ↦ by rw [hpos r hr, hprim r hr]; ring⟩
  · exact ⟨c₁ + timelikeAxisSpacelikeQuarterClosedForm m ((a + b) / 2),
      Or.inr fun r hr ↦ by rw [hneg r hr, hprim r hr]; ring⟩

/-! ### 2. Corollary 3.4: Intersection with the Rotation Axis -/

/-- **Corollary 3.4 (, non-existence of orthogonal axis intersection)**:
no spacelike rotational `K^α`-translator (`α ≠ 0`) with timelike rotation axis `ℝ e₃` on
`(0, b) × (θ₁, θ₂)` intersects the rotation axis orthogonally (`f'(r) → 0` as `r → 0⁺`). -/
theorem not_orthogonal_axis_spacelike_timelikeAxis {α b θ₁ θ₂ : ℝ} (hα : α ≠ 0)
    (hb : 0 < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b))
    (htrans : IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1] (rotTimelikeAxisParam f) N
      (rectDom2 (Set.Ioo 0 b) (Set.Ioo θ₁ θ₂))) :
    ¬ Filter.Tendsto (deriv f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro hlim
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot (le_refl 0)
  have hlim_sq : Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hlim.pow 2
  have hioo : Set.Ioo 0 b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hb
  obtain ⟨hc1, hc2, hc3⟩ :=
    spacelike_timelikeAxis_classification hα (le_refl 0) hb hθ hf_diff hf'_diff htrans
  have hmid : (0 + b) / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
  have hderiv_sq_of_int : ∀ {φ : ℝ → ℝ} {c₀ : ℝ}, ContinuousOn φ (Set.Ioo 0 b) →
      ((∀ r ∈ Set.Ioo 0 b, f r = c₀ + ∫ t in ((0 + b) / 2)..r, φ t) ∨
        (∀ r ∈ Set.Ioo 0 b, f r = c₀ - ∫ t in ((0 + b) / 2)..r, φ t)) →
      ∀ r ∈ Set.Ioo 0 b, deriv f r ^ 2 = φ r ^ 2 := by
    intro φ c₀ hφ_cont hcases r hr
    have hint_at : ∀ s ∈ Set.Ioo 0 b,
        HasDerivAt (fun u ↦ ∫ t in ((0 + b) / 2)..u, φ t) (φ s) s := by
      intro s hs
      have hsub : Set.uIcc ((0 + b) / 2) s ⊆ Set.Ioo 0 b := by
        rcases le_total ((0 + b) / 2) s with hle | hge
        · rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Ioo hmid.1 hs.2
        · rw [Set.uIcc_of_ge hge]; exact Set.Icc_subset_Ioo hs.1 hmid.2
      exact intervalIntegral.integral_hasDerivAt_right (hφ_cont.mono hsub).intervalIntegrable
        (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
    rcases hcases with hpos | hneg
    · have hdf : HasDerivAt f (φ r) r :=
        ((hint_at r hr).const_add c₀).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hpos)
      rw [hdf.deriv]
    · have hdf : HasDerivAt f (-φ r) r :=
        ((hint_at r hr).const_sub c₀).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hneg)
      rw [hdf.deriv, neg_sq]
  by_cases hα_half : α = 1 / 2
  · obtain ⟨m, hm1, hb_le, c₀, hcases⟩ := hc1 hα_half
    have hsq := hderiv_sq_of_int
      (by
        have hfun : timelikeAxisSpacelikeProfileHalf m =
            fun r ↦ Real.sqrt (1 - m⁻¹ ^ 2 * Real.exp (r ^ 2)) := by
          ext r; rw [timelikeAxisSpacelikeProfileHalf_def]
        rw [hfun]; fun_prop) hcases
    have hm_pos : 0 < m := by linarith
    have hlim2 : Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 - m⁻¹ ^ 2)) := by
      have h0 : (1 : ℝ) - m⁻¹ ^ 2 * Real.exp ((0 : ℝ) ^ 2) = 1 - m⁻¹ ^ 2 := by simp
      rw [← h0]; exact (by fun_prop : Continuous fun r : ℝ ↦
        1 - m⁻¹ ^ 2 * Real.exp (r ^ 2)).continuousWithinAt.tendsto.congr'
        (Filter.eventuallyEq_of_mem hioo fun r hr ↦ by
          rw [hsq r hr, timelikeAxisSpacelikeProfileHalf_def]
          refine (Real.sq_sqrt (sub_nonneg.mpr ?_)).symm
          have hr_lt : r < Real.sqrt (Real.log (m ^ 2)) := lt_of_lt_of_le hr.2 hb_le
          have hr_sq : r ^ 2 < Real.log (m ^ 2) := by
            calc r ^ 2 < Real.sqrt (Real.log (m ^ 2)) ^ 2 :=
                  sq_lt_sq.mpr
                    (by rw [abs_of_pos hr.1, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr_lt)
              _ = Real.log (m ^ 2) :=
                  Real.sq_sqrt (Real.log_nonneg (by nlinarith))
          have hexp : Real.exp (r ^ 2) < m ^ 2 :=
            (Real.lt_log_iff_exp_lt (sq_pos_of_pos hm_pos)).mp hr_sq
          calc m⁻¹ ^ 2 * Real.exp (r ^ 2) ≤ m⁻¹ ^ 2 * m ^ 2 :=
                mul_le_mul_of_nonneg_left (le_of_lt hexp) (sq_nonneg _)
            _ = 1 := by field_simp [ne_of_gt hm_pos])
    have heq : (0 : ℝ) = 1 - m⁻¹ ^ 2 := tendsto_nhds_unique hlim_sq hlim2
    have hinv_lt : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm1
    have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
    nlinarith
  · by_cases hα_mid : 0 < α ∧ α < 1 / 2
    · obtain ⟨m, hdom, c₀, hcases⟩ := hc2 hα_mid
      have hq_pos : 0 < 2 * α / (1 - 2 * α) :=
        div_pos (by linarith [hα_mid.1]) (by linarith [hα_mid.2])
      rcases hdom with ⟨hm_neg, ha_le, _⟩ | ⟨hm_nonneg, hm1, hb_le⟩
      · have harg_pos : 0 < 2 * α / (2 * α - 1) * m :=
          mul_pos_of_neg_of_neg
            (div_neg_of_pos_of_neg (by linarith [hα_mid.1]) (by linarith [hα_mid.2])) hm_neg
        linarith [Real.sqrt_pos.mpr harg_pos]
      · have hφ_cont : ContinuousOn (timelikeAxisSpacelikeProfileGen α m) (Set.Ioo 0 b) :=
          ContinuousOn.sqrt (continuousOn_const.sub
            (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (le_of_lt hq_pos)))
        have hsq := hderiv_sq_of_int hφ_cont hcases
        have hcont : Continuous (fun r : ℝ ↦
            1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) :=
          continuous_const.sub
            (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos))
        have hlim2 : Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (1 - m ^ (2 * α / (1 - 2 * α)))) := by
          have h0 : 1 - (m - (2 * α - 1) / (2 * α) * (0 : ℝ) ^ 2) ^ (2 * α / (1 - 2 * α)) =
              1 - m ^ (2 * α / (1 - 2 * α)) := by simp
          rw [← h0]; exact hcont.continuousWithinAt.tendsto.congr'
            (Filter.eventuallyEq_of_mem hioo fun r hr ↦ by
              rw [hsq r hr, timelikeAxisSpacelikeProfileGen_def]
              refine (Real.sq_sqrt (sub_nonneg.mpr ?_)).symm
              have hterm : 0 ≤ (1 - 2 * α) / (2 * α) * r ^ 2 :=
                mul_nonneg (div_nonneg (by linarith [hα_mid.2]) (by linarith [hα_mid.1]))
                  (sq_nonneg r)
              have hbase_nonneg : 0 ≤ m - (2 * α - 1) / (2 * α) * r ^ 2 := by
                have :
                    m - (2 * α - 1) / (2 * α) * r ^ 2 = m + (1 - 2 * α) / (2 * α) * r ^ 2 := by
                  ring
                linarith
              have hr_lt : r < Real.sqrt (2 * α / (1 - 2 * α) * (1 - m)) :=
                lt_of_lt_of_le hr.2 hb_le
              have hr_sq : r ^ 2 < 2 * α / (1 - 2 * α) * (1 - m) := by
                calc r ^ 2 < Real.sqrt (2 * α / (1 - 2 * α) * (1 - m)) ^ 2 :=
                      sq_lt_sq.mpr
                        (by rw [abs_of_pos hr.1, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr_lt)
                  _ = 2 * α / (1 - 2 * α) * (1 - m) :=
                      Real.sq_sqrt (mul_nonneg (le_of_lt hq_pos) (by linarith))
              have hle1 : m - (2 * α - 1) / (2 * α) * r ^ 2 ≤ 1 := by
                have hmul : (1 - 2 * α) / (2 * α) * r ^ 2 < 1 - m := by
                  calc (1 - 2 * α) / (2 * α) * r ^ 2
                      < (1 - 2 * α) / (2 * α) * (2 * α / (1 - 2 * α) * (1 - m)) :=
                        mul_lt_mul_of_pos_left hr_sq
                          (div_pos (by linarith [hα_mid.2]) (by linarith [hα_mid.1]))
                    _ = 1 - m := by
                        field_simp [ne_of_gt hα_mid.1, (show 1 - 2 * α ≠ 0 by linarith [hα_mid.2])]
                have :
                    m - (2 * α - 1) / (2 * α) * r ^ 2 = m + (1 - 2 * α) / (2 * α) * r ^ 2 := by
                  ring
                linarith
              exact Real.rpow_le_one hbase_nonneg hle1 (le_of_lt hq_pos))
        have heq : (0 : ℝ) = 1 - m ^ (2 * α / (1 - 2 * α)) := tendsto_nhds_unique hlim_sq hlim2
        linarith [Real.rpow_lt_one hm_nonneg hm1 hq_pos]
    · have hα_out : α < 0 ∨ 1 / 2 < α := by
        rcases lt_trichotomy α 0 with h | rfl | h
        · exact Or.inl h
        · exact False.elim (hα rfl)
        · right; by_contra hle; push Not at hle; exact hα_mid ⟨h, lt_of_le_of_ne hle hα_half⟩
      obtain ⟨m, hm1, hb_le, c₀, hcases⟩ := hc3 hα_out
      have hq_neg : 2 * α / (1 - 2 * α) < 0 := by
        rcases hα_out with h | h
        · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
        · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
      have hcoeff_pos : 0 < (2 * α - 1) / (2 * α) := by
        rcases hα_out with h | h
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact div_pos (by linarith) (by linarith)
      have hinv_pos : 0 < 2 * α / (2 * α - 1) := by
        rcases hα_out with h | h
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact div_pos (by linarith) (by linarith)
      have h2α_ne : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
      have hQ_gt1 : ∀ r ∈ Set.Ioo 0 b, 1 < m - (2 * α - 1) / (2 * α) * r ^ 2 := by
        intro r hr
        have hr_lt : r < Real.sqrt (2 * α / (2 * α - 1) * (m - 1)) := lt_of_lt_of_le hr.2 hb_le
        have hr_sq : r ^ 2 < 2 * α / (2 * α - 1) * (m - 1) := by
          calc r ^ 2 < Real.sqrt (2 * α / (2 * α - 1) * (m - 1)) ^ 2 :=
                sq_lt_sq.mpr
                  (by rw [abs_of_pos hr.1, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr_lt)
            _ = 2 * α / (2 * α - 1) * (m - 1) :=
                Real.sq_sqrt (mul_nonneg (le_of_lt hinv_pos) (by linarith))
        have hmul : (2 * α - 1) / (2 * α) * r ^ 2 < m - 1 := by
          calc (2 * α - 1) / (2 * α) * r ^ 2
              < (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * (m - 1)) :=
                mul_lt_mul_of_pos_left hr_sq hcoeff_pos
            _ = m - 1 := by field_simp [hα, h2α_ne]
        linarith
      have hφ_cont : ContinuousOn (timelikeAxisSpacelikeProfileGen α m) (Set.Ioo 0 b) :=
        ContinuousOn.sqrt (continuousOn_const.sub
          (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (by linarith [hQ_gt1 r hr])))
      have hsq := hderiv_sq_of_int hφ_cont hcases
      have hcont_at : ContinuousAt (fun r : ℝ ↦
          1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) 0 :=
        continuousAt_const.sub (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp; linarith)))
      have hlim2 : Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (1 - m ^ (2 * α / (1 - 2 * α)))) := by
        have h0 : 1 - (m - (2 * α - 1) / (2 * α) * (0 : ℝ) ^ 2) ^ (2 * α / (1 - 2 * α)) =
            1 - m ^ (2 * α / (1 - 2 * α)) := by simp
        rw [← h0]; exact hcont_at.continuousWithinAt.tendsto.congr'
          (Filter.eventuallyEq_of_mem hioo fun r hr ↦ by
            rw [hsq r hr, timelikeAxisSpacelikeProfileGen_def]
            exact (Real.sq_sqrt (sub_nonneg.mpr
              (Real.rpow_le_one_of_one_le_of_nonpos
                (le_of_lt (hQ_gt1 r hr)) (le_of_lt hq_neg)))).symm)
      have heq : (0 : ℝ) = 1 - m ^ (2 * α / (1 - 2 * α)) := tendsto_nhds_unique hlim_sq hlim2
      linarith [Real.rpow_lt_one_of_one_lt_of_neg hm1 hq_neg]

/-- **Corollary 3.4 (, existence of conical axis intersection for `0 < α < 1/2`)**:
for every `α ∈ (0, 1/2)`, the `m = 0` solution on `(0, √(2α/(1 - 2α)))` intersects the rotation
axis at a conical point (`f'(r)² → 1` as `r → 0⁺`). -/
theorem exists_conical_axis_spacelike_timelikeAxis {α θ₁ θ₂ : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) :
    ∃ f : ℝ → ℝ,
      let b := Real.sqrt (2 * α / (1 - 2 * α))
      0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
        IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1]
          (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
          (rectDom2 (Set.Ioo 0 b) (Set.Ioo θ₁ θ₂)) ∧
        Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let b := Real.sqrt (2 * α / (1 - 2 * α))
  have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hq_pos
  have ha0 : (if (0 : ℝ) < 0 then Real.sqrt (2 * α / (2 * α - 1) * 0) else 0) = 0 := by simp
  have hb0 : Real.sqrt (2 * α / (1 - 2 * α) * (1 - (0 : ℝ))) = b := by simp [b]
  have hr₀ : b / 2 ∈ Set.Ioo (if (0 : ℝ) < 0 then Real.sqrt (2 * α / (2 * α - 1) * 0) else 0)
      (Real.sqrt (2 * α / (1 - 2 * α) * (1 - 0))) := by
    rw [ha0, hb0]; exact ⟨by linarith, by linarith⟩
  obtain ⟨_, _, hf_diff, hf'_diff, hf'_eq, htrans, _, _⟩ :=
    isSpacelikeKAlphaTranslatorOn_timelikeAxis_lt_half hα_pos hα_half (zero_lt_one (α := ℝ)) hr₀
      (Or.inl rfl)
  rw [ha0, hb0] at hf_diff hf'_diff hf'_eq htrans
  let f : ℝ → ℝ := fun r ↦ 0 + 1 * ∫ t in (b / 2)..r, timelikeAxisSpacelikeProfileGen α 0 t
  refine ⟨f, hb_pos, hf_diff, hf'_diff, htrans θ₁ θ₂, ?_⟩
  have hioo : Set.Ioo 0 b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hb_pos
  have hcont : Continuous (fun r : ℝ ↦
      1 - (0 - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) :=
    continuous_const.sub (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos))
  have hsq : ∀ r ∈ Set.Ioo 0 b,
      1 - (0 - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) = deriv f r ^ 2 := by
    intro r hr
    rw [hf'_eq r hr, timelikeAxisSpacelikeProfileGen_def, mul_pow, one_pow, one_mul, Real.sq_sqrt]
    have hr2_lt : r ^ 2 < 2 * α / (1 - 2 * α) := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)
        _ = 2 * α / (1 - 2 * α) := Real.sq_sqrt (le_of_lt hq_pos)
    have hnonneg : 0 ≤ 0 - (2 * α - 1) / (2 * α) * r ^ 2 := by
      have : 0 - (2 * α - 1) / (2 * α) * r ^ 2 = (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
      rw [this]; exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg r)
    have hlt1 : (0 - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) < 1 := by
      refine Real.rpow_lt_one hnonneg ?_ hq_pos
      calc 0 - (2 * α - 1) / (2 * α) * r ^ 2 = (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
        _ < (1 - 2 * α) / (2 * α) * (2 * α / (1 - 2 * α)) :=
            mul_lt_mul_of_pos_left hr2_lt (div_pos (by linarith) (by linarith))
        _ = 1 := by field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
    linarith
  have h0 : 1 - (0 - (2 * α - 1) / (2 * α) * (0 : ℝ) ^ 2) ^ (2 * α / (1 - 2 * α)) = 1 := by
    simp [Real.zero_rpow (ne_of_gt hq_pos)]
  rw [← h0]
  exact hcont.continuousWithinAt.tendsto.congr' (Filter.eventuallyEq_of_mem hioo hsq)

end Papers.arxiv_2202_06131
