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

public import Papers.arxiv_2202_06131.SpacelikeTimelikeAxis

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constructive Sufficiency & Endpoint Limits for Spacelike Translators (Timelike Axis)

Continuation of `SpacelikeTimelikeAxis.lean` formalizing the constructive sufficiency direction
and endpoint derivative limits of Theorem 3.2 in Section 3.1
of Aydin–López (`arXiv:2202.06131`). See `SpacelikeTimelikeAxisCorollaries.lean` for Corollary 3.3
(`α = 1/4`) and Corollary 3.4.

## Main declarations

- **Sufficiency & endpoint limits (Theorem 3.2, )**:
  `isSpacelikeKAlphaTranslatorOn_timelikeAxis_half`,
  `isSpacelikeKAlphaTranslatorOn_timelikeAxis_lt_half`,
  `isSpacelikeKAlphaTranslatorOn_timelikeAxis_not_mem_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 3.1,
  lines 216–249.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Interval

namespace Papers.arxiv_2202_06131

private lemma hasDerivAt_sq' (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
  convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
  · ext t; simp [sq]
  · simp only [id_eq]; ring

private lemma twiceDiffOn_nhds' {a b r : ℝ} {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hr : r ∈ Set.Ioo a b) :
    (∀ᶠ s in nhds r, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) r :=
  ⟨Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ hs ↦
    hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hs),
   hf'_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

private lemma tendsto_deriv_zero_right_of_eq {a b s : ℝ} {f φ : ℝ → ℝ}
    (hf'_eq : ∀ r ∈ Set.Ioo a b, deriv f r = s * φ r)
    (hφ_cont : ContinuousAt φ b) (hφ_b : φ b = 0) :
    Filter.Tendsto (deriv f) (nhdsWithin b (Set.Ioo a b)) (nhds 0) := by
  have h0 : s * φ b = 0 := by rw [hφ_b, mul_zero]
  rw [← h0]
  exact (continuousAt_const.mul hφ_cont).continuousWithinAt.tendsto.congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hf'_eq r hr).symm)

/-- Verification that a generating curve `f` whose derivative equals `s * φ` (`s = ±1`) solves
the spacelike rotational `K^α`-translator condition with timelike axis `ℝ e₃`. -/
lemma isSpacelikeKAlphaTranslatorOn_of_deriv_eq {α a b s : ℝ}
    (ha : 0 ≤ a) (hs : s = 1 ∨ s = -1) {φ f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_eq : ∀ r ∈ Set.Ioo a b, deriv f r = s * φ r)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo a b))
    (hφ_bounds : ∀ r ∈ Set.Ioo a b, 0 < φ r ∧ φ r < 1)
    (hφ_ode : ∀ r ∈ Set.Ioo a b,
      0 < -(φ r * deriv φ r) / (r * (1 - φ r ^ 2) ^ 2) ∧
        (-(φ r * deriv φ r) / (r * (1 - φ r ^ 2) ^ 2)) ^ α = 1 / Real.sqrt (1 - φ r ^ 2)) :
    DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      ∀ θ₁ θ₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
        (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b) := (hφ_diff.const_mul s).congr hf'_eq
  refine ⟨hf'_diff, fun θ₁ θ₂ x hx ↦ ?_⟩
  obtain ⟨hr, _⟩ := hx
  have hr_ne : x 0 ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
  obtain ⟨hf1, hf2⟩ := twiceDiffOn_nhds' hf_diff hf'_diff hr
  have hf0 : DifferentiableAt ℝ f (x 0) := hf1.self_of_nhds
  have hf''_eq : deriv (deriv f) (x 0) = s * deriv φ (x 0) :=
    (((hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.const_mul s
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hf'_eq)).deriv
  have hderiv_sq : deriv f (x 0) ^ 2 = φ (x 0) ^ 2 := by
    rw [hf'_eq (x 0) hr, mul_pow, hs2, one_mul]
  have hsp : deriv f (x 0) ^ 2 < 1 := by
    rw [hderiv_sq]; obtain ⟨_, hlt⟩ := hφ_bounds (x 0) hr; nlinarith
  have hK_eq : PseudoEuclidean.gaussCurv minkowski3Sign (rotTimelikeAxisParam f)
      (rotTimelikeAxisSpacelikeNormal f) x =
      -(φ (x 0) * deriv φ (x 0)) / (x 0 * (1 - φ (x 0) ^ 2) ^ 2) := by
    rw [rotTimelikeAxis_gaussCurv_spacelike hf1 hf2 hr_ne hsp, hderiv_sq, hf'_eq (x 0) hr, hf''_eq]
    have hprod : (s * φ (x 0)) * (s * deriv φ (x 0)) = φ (x 0) * deriv φ (x 0) := by
      calc (s * φ (x 0)) * (s * deriv φ (x 0)) = s ^ 2 * (φ (x 0) * deriv φ (x 0)) := by ring
        _ = φ (x 0) * deriv φ (x 0) := by rw [hs2, one_mul]
    rw [hprod]
  have hsp_surf : IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) x :=
    (rotTimelikeAxis_spacelike_iff hf0 hr_ne).mpr hsp
  obtain ⟨hK_pos, hK_pow⟩ := hφ_ode (x 0) hr
  refine ⟨hsp_surf, hsp_surf.isNonDegenerateAt,
    (rotTimelikeAxisSpacelikeNormal_isUnitNormalAt hf0 hsp).1, ?_, ?_⟩
  · rwa [hK_eq]
  · rw [hK_eq, hK_pow, rotTimelikeAxisSpacelikeNormal_def, minkowski3Inner_smul_left,
      minkowski3Inner_apply, hderiv_sq]; simp

private lemma isSpacelikeKAlphaTranslatorOn_of_profile {α a b r₀ c₀ s : ℝ}
    (ha : 0 ≤ a) (hr₀ : r₀ ∈ Set.Ioo a b) (hs : s = 1 ∨ s = -1)
    {φ : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo a b))
    (hφ_bounds : ∀ r ∈ Set.Ioo a b, 0 < φ r ∧ φ r < 1)
    (hφ_ode : ∀ r ∈ Set.Ioo a b,
      0 < -(φ r * deriv φ r) / (r * (1 - φ r ^ 2) ^ 2) ∧
        (-(φ r * deriv φ r) / (r * (1 - φ r ^ 2) ^ 2)) ^ α = 1 / Real.sqrt (1 - φ r ^ 2)) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in r₀..r, φ t
    DifferentiableOn ℝ f (Set.Ioo a b) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, deriv f r = s * φ r) ∧
      ∀ θ₁ θ₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
        (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂)) := by
  intro f
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := hφ_diff.continuousOn
  have hf_hasDeriv : ∀ r ∈ Set.Ioo a b, HasDerivAt f (s * φ r) r := fun r hr ↦ by
    have hsub : Set.uIcc r₀ r ⊆ Set.Ioo a b := by
      rcases le_total r₀ r with h | h
      · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Ioo hr₀.1 hr.2
      · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Ioo hr.1 hr₀.2
    simpa [f] using ((intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.mono hsub).intervalIntegrable
      (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hr))).const_mul s).const_add c₀
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun r hr ↦ (hf_hasDeriv r hr).differentiableAt.differentiableWithinAt
  have hf'_eq : ∀ r ∈ Set.Ioo a b, deriv f r = s * φ r := fun r hr ↦ (hf_hasDeriv r hr).deriv
  obtain ⟨hf'_diff, htrans⟩ :=
    isSpacelikeKAlphaTranslatorOn_of_deriv_eq ha hs hf_diff hf'_eq hφ_diff hφ_bounds hφ_ode
  exact ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩

/-- **Theorem 3.2 (, sufficiency for `α = 1/2`)** and right-endpoint limit:
for every `m > 1`, the generating curve `f(r) = c₀ ± ∫_{r₀}^r √(1 - m⁻¹² exp(t²)) dt` defines a
spacelike rotational `K^{1/2}`-translator on `(0, √(log (m²))) × (θ₁, θ₂)` with `f'(r) → 0` as
`r → √(log (m²))⁻`. -/
theorem isSpacelikeKAlphaTranslatorOn_timelikeAxis_half {m r₀ c₀ s : ℝ} (hm : 1 < m)
    (hr₀ : r₀ ∈ Set.Ioo 0 (Real.sqrt (Real.log (m ^ 2)))) (hs : s = 1 ∨ s = -1) :
    let b := Real.sqrt (Real.log (m ^ 2))
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in r₀..r, timelikeAxisSpacelikeProfileHalf m t
    0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      (∀ r ∈ Set.Ioo 0 b, deriv f r = s * timelikeAxisSpacelikeProfileHalf m r) ∧
      (∀ θ₁ θ₂ : ℝ, IsSpacelikeKAlphaTranslatorOn (1 / 2) ![0, 0, 1]
        (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
        (rectDom2 (Set.Ioo 0 b) (Set.Ioo θ₁ θ₂))) ∧
      Filter.Tendsto (deriv f) (nhdsWithin b (Set.Ioo 0 b)) (nhds 0) := by
  intro b f
  have hm_ne : m ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log (m ^ 2) := Real.log_pos (by nlinarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hlog_pos
  have hb_sq : b ^ 2 = Real.log (m ^ 2) := Real.sq_sqrt (le_of_lt hlog_pos)
  have hrad : ∀ r ∈ Set.Ioo 0 b,
      0 < 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2) ∧ 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2) < 1 := by
    intro r hr
    have hr2_lt : r ^ 2 < Real.log (m ^ 2) := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)
        _ = Real.log (m ^ 2) := hb_sq
    have hexp_lt : Real.exp (r ^ 2) < m ^ 2 := (Real.lt_log_iff_exp_lt (by positivity)).mp hr2_lt
    have hprod_lt : m⁻¹ ^ 2 * Real.exp (r ^ 2) < 1 := by
      calc m⁻¹ ^ 2 * Real.exp (r ^ 2)
          < m⁻¹ ^ 2 * m ^ 2 := mul_lt_mul_of_pos_left hexp_lt (by positivity)
        _ = 1 := by field_simp [hm_ne]
    exact ⟨by linarith,
      by linarith [mul_pos (show 0 < m⁻¹ ^ 2 by positivity) (Real.exp_pos (r ^ 2))]⟩
  have hφ_at : ∀ r ∈ Set.Ioo 0 b,
      HasDerivAt (timelikeAxisSpacelikeProfileHalf m)
        (-(m⁻¹ ^ 2 * Real.exp (r ^ 2) * r) / timelikeAxisSpacelikeProfileHalf m r) r := by
    intro r hr
    have hg : HasDerivAt (fun t ↦ 1 - m⁻¹ ^ 2 * Real.exp (t ^ 2))
        (-m⁻¹ ^ 2 * (Real.exp (r ^ 2) * (2 * r))) r := by
      convert (((Real.hasDerivAt_exp (r ^ 2)).comp r (hasDerivAt_sq' r)).const_mul
        (m⁻¹ ^ 2)).const_sub 1 using 1
      · rfl
      · ring
    have hφ_ne : Real.sqrt (1 - m⁻¹ ^ 2 * Real.exp (r ^ 2)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hrad r hr).1)
    convert hg.sqrt (ne_of_gt (hrad r hr).1) using 1
    · ext y; rw [timelikeAxisSpacelikeProfileHalf_def]
    · rw [timelikeAxisSpacelikeProfileHalf_def]; field_simp [hφ_ne]
  obtain ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩ :=
    isSpacelikeKAlphaTranslatorOn_of_profile (le_refl 0) hr₀ hs
      (fun r hr ↦ (hφ_at r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ⟨Real.sqrt_pos.mpr (hrad r hr).1,
        (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact (hrad r hr).2)⟩)
      (fun r hr ↦ by
        have h1 : 0 < 1 - timelikeAxisSpacelikeProfileHalf m r ^ 2 := by
          rw [timelikeAxisSpacelikeProfileHalf_def, Real.sq_sqrt (le_of_lt (hrad r hr).1)]
          linarith [(hrad r hr).2]
        have h1_eq : 1 - timelikeAxisSpacelikeProfileHalf m r ^ 2 = m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
          rw [timelikeAxisSpacelikeProfileHalf_def, Real.sq_sqrt (le_of_lt (hrad r hr).1)]; ring
        have hφ_ne : timelikeAxisSpacelikeProfileHalf m r ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (hrad r hr).1)
        have hquot : -(timelikeAxisSpacelikeProfileHalf m r *
              deriv (timelikeAxisSpacelikeProfileHalf m) r) /
              (r * (1 - timelikeAxisSpacelikeProfileHalf m r ^ 2) ^ 2) =
            1 / (1 - timelikeAxisSpacelikeProfileHalf m r ^ 2) := by
          rw [(hφ_at r hr).deriv, h1_eq]
          have hexp_pos : 0 < m⁻¹ ^ 2 * Real.exp (r ^ 2) := by linarith
          field_simp [hφ_ne, ne_of_gt hr.1, ne_of_gt hexp_pos]
        refine ⟨by rw [hquot]; exact one_div_pos.mpr h1, ?_⟩
        rw [hquot, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one])
  refine ⟨hb_pos, hf_diff, hf'_diff, hf'_eq, htrans,
    tendsto_deriv_zero_right_of_eq hf'_eq
      (by
        have hfun : timelikeAxisSpacelikeProfileHalf m =
            fun r ↦ Real.sqrt (1 - m⁻¹ ^ 2 * Real.exp (r ^ 2)) := by
          ext r; rw [timelikeAxisSpacelikeProfileHalf_def]
        rw [hfun]; fun_prop) ?_⟩
  rw [timelikeAxisSpacelikeProfileHalf_def, hb_sq, Real.exp_log (by positivity)]
  have hzero : 1 - m⁻¹ ^ 2 * m ^ 2 = 0 := by field_simp [hm_ne]; ring
  rw [hzero, Real.sqrt_zero]

private lemma gen_profile_ode {α m a b : ℝ} (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (ha : 0 ≤ a)
    (hQ : ∀ r ∈ Set.Ioo a b, 0 < m - (2 * α - 1) / (2 * α) * r ^ 2)
    (hQq : ∀ r ∈ Set.Ioo a b,
      0 < (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) ∧
        (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) < 1) :
    DifferentiableOn ℝ (timelikeAxisSpacelikeProfileGen α m) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b,
        0 < timelikeAxisSpacelikeProfileGen α m r ∧ timelikeAxisSpacelikeProfileGen α m r < 1) ∧
      (∀ r ∈ Set.Ioo a b,
        0 < -(timelikeAxisSpacelikeProfileGen α m r *
          deriv (timelikeAxisSpacelikeProfileGen α m) r) /
          (r * (1 - timelikeAxisSpacelikeProfileGen α m r ^ 2) ^ 2) ∧
        (-(timelikeAxisSpacelikeProfileGen α m r *
          deriv (timelikeAxisSpacelikeProfileGen α m) r) /
          (r * (1 - timelikeAxisSpacelikeProfileGen α m r ^ 2) ^ 2)) ^ α =
          1 / Real.sqrt (1 - timelikeAxisSpacelikeProfileGen α m r ^ 2)) := by
  have h2α : 2 * α - 1 ≠ 0 := by intro h; apply hα2; linarith
  have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
  let q := 2 * α / (1 - 2 * α)
  have hφ_at : ∀ r ∈ Set.Ioo a b,
      HasDerivAt (timelikeAxisSpacelikeProfileGen α m)
        (-(r * (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (q - 1)) /
          timelikeAxisSpacelikeProfileGen α m r) r := by
    intro r hr
    have hQ_at : HasDerivAt (fun t ↦ m - (2 * α - 1) / (2 * α) * t ^ 2)
        (-((2 * α - 1) / α * r)) r := by
      convert ((hasDerivAt_sq' r).const_mul ((2 * α - 1) / (2 * α))).const_sub m using 1
      field_simp [hα]
    have hrad_pos : 0 < 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ q := by linarith [(hQq r hr).2]
    have hφ_ne : Real.sqrt (1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
    have hrpow := hQ_at.rpow_const (p := q) (Or.inl (ne_of_gt (hQ r hr)))
    convert (hrpow.const_sub 1).sqrt (ne_of_gt hrad_pos) using 1
    · ext y; rw [timelikeAxisSpacelikeProfileGen_def]
    · rw [timelikeAxisSpacelikeProfileGen_def]; dsimp [q]
      field_simp [hφ_ne, hα, h2α, h12α]; ring
  refine ⟨fun r hr ↦ (hφ_at r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ ⟨Real.sqrt_pos.mpr (by linarith [(hQq r hr).2]),
      (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; linarith [(hQq r hr).1])⟩,
    fun r hr ↦ ?_⟩
  let Q := m - (2 * α - 1) / (2 * α) * r ^ 2
  have hQ_pos : 0 < Q := hQ r hr
  have hrad_pos : 0 < 1 - Q ^ q := by linarith [(hQq r hr).2]
  have h1_eq : 1 - timelikeAxisSpacelikeProfileGen α m r ^ 2 = Q ^ q := by
    rw [timelikeAxisSpacelikeProfileGen_def]; dsimp [Q, q]
    rw [Real.sq_sqrt (le_of_lt hrad_pos)]; ring
  have hφ_ne : timelikeAxisSpacelikeProfileGen α m r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hr_ne : r ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
  have hinv_rpow : ((Q ^ q) ^ (2 : ℕ))⁻¹ = (Q ^ q) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (Q ^ q), ← Real.rpow_neg (le_of_lt (Real.rpow_pos_of_pos hQ_pos q))]
    norm_num
  have hquot : -(timelikeAxisSpacelikeProfileGen α m r *
        deriv (timelikeAxisSpacelikeProfileGen α m) r) /
        (r * (1 - timelikeAxisSpacelikeProfileGen α m r ^ 2) ^ 2) = Q ^ (1 / (2 * α - 1)) := by
    rw [(hφ_at r hr).deriv, h1_eq]
    calc -(timelikeAxisSpacelikeProfileGen α m r *
          (-(r * Q ^ (q - 1)) / timelikeAxisSpacelikeProfileGen α m r)) / (r * (Q ^ q) ^ 2)
        = ((timelikeAxisSpacelikeProfileGen α m r / timelikeAxisSpacelikeProfileGen α m r) *
            (r / r)) * (Q ^ (q - 1) * ((Q ^ q) ^ (2 : ℕ))⁻¹) := by ring
      _ = Q ^ (q - 1) * (Q ^ q) ^ (-2 : ℝ) := by
          rw [div_self hφ_ne, div_self hr_ne, hinv_rpow, one_mul, one_mul]
      _ = Q ^ ((q - 1) + q * (-2)) := by
          rw [← Real.rpow_mul (le_of_lt hQ_pos), ← Real.rpow_add hQ_pos]
      _ = Q ^ (1 / (2 * α - 1)) := by congr 1; dsimp [q]; field_simp [h2α, h12α]; ring
  refine ⟨by rw [hquot]; exact Real.rpow_pos_of_pos hQ_pos _, ?_⟩
  rw [hquot, h1_eq, ← Real.rpow_mul (le_of_lt hQ_pos)]
  calc Q ^ (1 / (2 * α - 1) * α)
      = Q ^ (-(q * (1 / 2))) := by congr 1; dsimp [q]; field_simp [h2α, h12α]; ring
    _ = (Q ^ (q * (1 / 2)))⁻¹ := Real.rpow_neg (le_of_lt hQ_pos) _
    _ = ((Q ^ q) ^ ((1 : ℝ) / 2))⁻¹ := by rw [Real.rpow_mul (le_of_lt hQ_pos)]
    _ = 1 / Real.sqrt (Q ^ q) := by rw [← Real.sqrt_eq_rpow, one_div]

/-- **Theorem 3.2 (, sufficiency for `0 < α < 1/2`)** and endpoint limits:
for `0 < α < 1/2` and `m < 1`, the profile `timelikeAxisSpacelikeProfileGen α m` generates a
spacelike rotational `K^α`-translator on `(a, b) × (θ₁, θ₂)` where `a = √(2α/(2α-1) m)` if
`m < 0` and `a = 0` if `0 ≤ m < 1`, and `b = √(2α/(1-2α) (1-m))`. Moreover `f'(r) → 0` as
`r → b⁻`, and `f'(r)² → 1` as `r → a⁺` when `m < 0`. -/
theorem isSpacelikeKAlphaTranslatorOn_timelikeAxis_lt_half {α m r₀ c₀ s : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) (hm : m < 1)
    (hr₀ : r₀ ∈ Set.Ioo (if m < 0 then Real.sqrt (2 * α / (2 * α - 1) * m) else 0)
      (Real.sqrt (2 * α / (1 - 2 * α) * (1 - m))))
    (hs : s = 1 ∨ s = -1) :
    let a := if m < 0 then Real.sqrt (2 * α / (2 * α - 1) * m) else 0
    let b := Real.sqrt (2 * α / (1 - 2 * α) * (1 - m))
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in r₀..r, timelikeAxisSpacelikeProfileGen α m t
    0 ≤ a ∧ a < b ∧ DifferentiableOn ℝ f (Set.Ioo a b) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, deriv f r = s * timelikeAxisSpacelikeProfileGen α m r) ∧
      (∀ θ₁ θ₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
        (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂))) ∧
      Filter.Tendsto (deriv f) (nhdsWithin b (Set.Ioo a b)) (nhds 0) ∧
      (m < 0 → Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin a (Set.Ioo a b)) (nhds 1)) := by
  intro a b f
  have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (mul_pos hq_pos (by linarith))
  have hb_sq : b ^ 2 = 2 * α / (1 - 2 * α) * (1 - m) :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hq_pos) (by linarith))
  have ha_nonneg : 0 ≤ a := by dsimp [a]; split_ifs <;> positivity
  have hab : a < b := by
    dsimp [a, b]; split_ifs with hm_neg
    · refine Real.sqrt_lt_sqrt (mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (le_of_lt hm_neg)) ?_
      have hdiff :
          2 * α / (1 - 2 * α) * (1 - m) - 2 * α / (2 * α - 1) * m = 2 * α / (1 - 2 * α) := by
        field_simp [show 1 - 2 * α ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]; ring
      linarith
    · exact hb_pos
  have hQ_bounds : ∀ r ∈ Set.Ioo a b, 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 ∧
      m - (2 * α - 1) / (2 * α) * r ^ 2 < 1 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha_nonneg hr.1
    have hr2_lt : r ^ 2 < 2 * α / (1 - 2 * α) * (1 - m) := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos hb_pos]; exact hr.2)
        _ = 2 * α / (1 - 2 * α) * (1 - m) := hb_sq
    have hmul : (1 - 2 * α) / (2 * α) * r ^ 2 < 1 - m := by
      calc (1 - 2 * α) / (2 * α) * r ^ 2
          < (1 - 2 * α) / (2 * α) * (2 * α / (1 - 2 * α) * (1 - m)) :=
            mul_lt_mul_of_pos_left hr2_lt (div_pos (by linarith) (by linarith))
        _ = 1 - m := by field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
    have hlt1 : m - (2 * α - 1) / (2 * α) * r ^ 2 < 1 := by
      have : m - (2 * α - 1) / (2 * α) * r ^ 2 = m + (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
      linarith
    refine ⟨?_, hlt1⟩
    by_cases hm_neg : m < 0
    · have ha_eq : a = Real.sqrt (2 * α / (2 * α - 1) * m) := by simp [a, hm_neg]
      have harg_pos : 0 < 2 * α / (2 * α - 1) * m :=
        mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)) hm_neg
      have ha_lt_r : Real.sqrt (2 * α / (2 * α - 1) * m) < r := ha_eq ▸ hr.1
      have hr2_gt : 2 * α / (2 * α - 1) * m < r ^ 2 := by
        calc 2 * α / (2 * α - 1) * m = Real.sqrt (2 * α / (2 * α - 1) * m) ^ 2 :=
              (Real.sq_sqrt (le_of_lt harg_pos)).symm
          _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * α / (2 * α - 1) * m), ha_lt_r]
      have hmul' : -m < (1 - 2 * α) / (2 * α) * r ^ 2 := by
        calc -m = (1 - 2 * α) / (2 * α) * (2 * α / (2 * α - 1) * m) := by
              field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith,
                show 2 * α - 1 ≠ 0 by linarith]; ring
          _ < (1 - 2 * α) / (2 * α) * r ^ 2 :=
              mul_lt_mul_of_pos_left hr2_gt (div_pos (by linarith) (by linarith))
      have : m - (2 * α - 1) / (2 * α) * r ^ 2 = m + (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
      linarith [this, hmul']
    · push Not at hm_neg
      have hterm : 0 < (1 - 2 * α) / (2 * α) * r ^ 2 :=
        mul_pos (div_pos (by linarith : 0 < 1 - 2 * α) (by linarith)) (sq_pos_of_pos hr_pos)
      have heq : m - (2 * α - 1) / (2 * α) * r ^ 2 = m + (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
      linarith
  obtain ⟨hφ_diff, hφ_bds, hφ_ode⟩ := gen_profile_ode (ne_of_gt hα_pos) (ne_of_lt hα_half) ha_nonneg
    (fun r hr ↦ (hQ_bounds r hr).1)
    (fun r hr ↦ ⟨Real.rpow_pos_of_pos (hQ_bounds r hr).1 _,
      Real.rpow_lt_one (le_of_lt (hQ_bounds r hr).1) (hQ_bounds r hr).2 hq_pos⟩)
  obtain ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩ :=
    isSpacelikeKAlphaTranslatorOn_of_profile ha_nonneg hr₀ hs hφ_diff hφ_bds hφ_ode
  have hQ_cont : Continuous (fun r ↦ (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (le_of_lt hq_pos)
  refine ⟨ha_nonneg, hab, hf_diff, hf'_diff, hf'_eq, htrans,
    tendsto_deriv_zero_right_of_eq hf'_eq (continuous_const.sub hQ_cont).sqrt.continuousAt ?_, ?_⟩
  · rw [timelikeAxisSpacelikeProfileGen_def]
    have hQb : m - (2 * α - 1) / (2 * α) * b ^ 2 = 1 := by
      rw [hb_sq]; field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]; ring
    rw [hQb, Real.one_rpow, sub_self, Real.sqrt_zero]
  · intro hm_neg
    have ha_eq : a = Real.sqrt (2 * α / (2 * α - 1) * m) := by simp [a, hm_neg]
    have harg_pos : 0 < 2 * α / (2 * α - 1) * m :=
      mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)) hm_neg
    have hval : 1 - (m - (2 * α - 1) / (2 * α) * a ^ 2) ^ (2 * α / (1 - 2 * α)) = 1 := by
      have hQa : m - (2 * α - 1) / (2 * α) * a ^ 2 = 0 := by
        rw [ha_eq, Real.sq_sqrt (le_of_lt harg_pos)]
        field_simp [ne_of_gt hα_pos, show 2 * α - 1 ≠ 0 by linarith]; ring
      rw [hQa, Real.zero_rpow (ne_of_gt hq_pos), sub_zero]
    rw [← hval]
    exact (continuous_const.sub hQ_cont).continuousWithinAt.tendsto.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ by
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        dsimp only [Pi.sub_apply]
        rw [hf'_eq r hr, timelikeAxisSpacelikeProfileGen_def, mul_pow, hs2, one_mul,
          Real.sq_sqrt (by linarith [(hQ_bounds r hr).1,
            Real.rpow_lt_one (le_of_lt (hQ_bounds r hr).1) (hQ_bounds r hr).2 hq_pos])])

/-- **Theorem 3.2 (, sufficiency for `α ∉ [0, 1/2]`)** and right-endpoint limit:
for `α < 0 ∨ 1/2 < α` and `m > 1`, the profile `timelikeAxisSpacelikeProfileGen α m` generates a
spacelike rotational `K^α`-translator on `(0, √(2α/(2α-1) (m-1))) × (θ₁, θ₂)` with `f'(r) → 0`
as `r → b⁻`. -/
theorem isSpacelikeKAlphaTranslatorOn_timelikeAxis_not_mem_Icc {α m r₀ c₀ s : ℝ}
    (hα_out : α < 0 ∨ 1 / 2 < α) (hm : 1 < m)
    (hr₀ : r₀ ∈ Set.Ioo 0 (Real.sqrt (2 * α / (2 * α - 1) * (m - 1))))
    (hs : s = 1 ∨ s = -1) :
    let b := Real.sqrt (2 * α / (2 * α - 1) * (m - 1))
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in r₀..r, timelikeAxisSpacelikeProfileGen α m t
    0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      (∀ r ∈ Set.Ioo 0 b, deriv f r = s * timelikeAxisSpacelikeProfileGen α m r) ∧
      (∀ θ₁ θ₂ : ℝ, IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (rotTimelikeAxisSpacelikeNormal f)
        (rectDom2 (Set.Ioo 0 b) (Set.Ioo θ₁ θ₂))) ∧
      Filter.Tendsto (deriv f) (nhdsWithin b (Set.Ioo 0 b)) (nhds 0) := by
  intro b f
  have hα : α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hα2 : α ≠ 1 / 2 := by rcases hα_out with h | h <;> linarith
  have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hcoeff_pos : 0 < 2 * α / (2 * α - 1) := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hc_pos : 0 < (2 * α - 1) / (2 * α) := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hq_neg : 2 * α / (1 - 2 * α) < 0 := by
    rcases hα_out with h | h
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (mul_pos hcoeff_pos (by linarith))
  have hb_sq : b ^ 2 = 2 * α / (2 * α - 1) * (m - 1) :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hcoeff_pos) (by linarith))
  have hQ_gt_one : ∀ r ∈ Set.Ioo 0 b, 1 < m - (2 * α - 1) / (2 * α) * r ^ 2 := by
    intro r hr
    have hr2_lt : r ^ 2 < 2 * α / (2 * α - 1) * (m - 1) := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)
        _ = 2 * α / (2 * α - 1) * (m - 1) := hb_sq
    have hmul : (2 * α - 1) / (2 * α) * r ^ 2 < m - 1 := by
      calc (2 * α - 1) / (2 * α) * r ^ 2
          < (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * (m - 1)) :=
              mul_lt_mul_of_pos_left hr2_lt hc_pos
        _ = m - 1 := by field_simp [hα, h2α]
    linarith
  obtain ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩ :=
    isSpacelikeKAlphaTranslatorOn_of_profile (le_refl 0) hr₀ hs
      (gen_profile_ode hα hα2 (le_refl 0) (fun r hr ↦ lt_trans zero_lt_one (hQ_gt_one r hr))
        (fun r hr ↦ ⟨Real.rpow_pos_of_pos (lt_trans zero_lt_one (hQ_gt_one r hr)) _,
          Real.rpow_lt_one_of_one_lt_of_neg (hQ_gt_one r hr) hq_neg⟩)).1
      (gen_profile_ode hα hα2 (le_refl 0) (fun r hr ↦ lt_trans zero_lt_one (hQ_gt_one r hr))
        (fun r hr ↦ ⟨Real.rpow_pos_of_pos (lt_trans zero_lt_one (hQ_gt_one r hr)) _,
          Real.rpow_lt_one_of_one_lt_of_neg (hQ_gt_one r hr) hq_neg⟩)).2.1
      (gen_profile_ode hα hα2 (le_refl 0) (fun r hr ↦ lt_trans zero_lt_one (hQ_gt_one r hr))
        (fun r hr ↦ ⟨Real.rpow_pos_of_pos (lt_trans zero_lt_one (hQ_gt_one r hr)) _,
          Real.rpow_lt_one_of_one_lt_of_neg (hQ_gt_one r hr) hq_neg⟩)).2.2
  have hQb : m - (2 * α - 1) / (2 * α) * b ^ 2 = 1 := by rw [hb_sq]; field_simp [hα, h2α]; ring
  refine ⟨hb_pos, hf_diff, hf'_diff, hf'_eq, htrans,
    tendsto_deriv_zero_right_of_eq hf'_eq
      (ContinuousAt.sqrt (continuousAt_const.sub
        (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by rw [hQb]; norm_num))))) ?_⟩
  rw [timelikeAxisSpacelikeProfileGen_def, hQb, Real.one_rpow, sub_self, Real.sqrt_zero]

end Papers.arxiv_2202_06131
