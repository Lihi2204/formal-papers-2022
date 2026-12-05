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

public import Papers.arxiv_2202_06131.DifferentialGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Timelike Rotational `K^α`-Translators with Timelike Rotation Axis

Formalizes Section 4.1 (`main.tex` lines 482–535) of Aydin–López (`arXiv:2202.06131`), classifying
all timelike rotational $K^\alpha$-translators in $\mathbb{R}_1^3$ whose axis of rotation is the
timelike $z$-axis $\mathbb{R} e_3$ (`rotTimelikeAxisParam`, `\eqref{p1}`, where $f'(r)^2 > 1$).

## Main declarations

- **Proposition 4.1 (, timelike axis)**:
  `speed_parallel_timelikeAxis_of_timelike`.
- **Profiles & Theorem 4.2**: `timelikeAxisTimelikeProfileHalf`,
  `timelikeAxisTimelikeProfileGen`, `timelike_timelikeAxis_classification`,
  `isTimelikeKAlphaTranslatorOn_timelikeAxis_half`,
  `isTimelikeKAlphaTranslatorOn_timelikeAxis_lt_half`,
  `isTimelikeKAlphaTranslatorOn_timelikeAxis_not_mem_Icc`.
- **Lightlike-degeneration extension (`0 < α < 1/2`)**: `timelikeAxis_timelike_spacelike_gluing`.
- **Corollary 4.3**: `not_orthogonal_axis_timelike_timelikeAxis`.
- **Corollary 4.4 (`α = 1/4`)**: `timelikeAxisTimelikeQuarterClosedForm`,
  `hasDerivAt_timelikeAxisTimelikeQuarterClosedForm`, `timelike_timelikeAxis_quarter`,
  `timelike_timelikeAxis_quarter_classification`.

## Formalization Notes

- In Corollary 4.4 (`main.tex` line 533), the stated domain $r \in (0, \sqrt{1 + m})$ with
  $m > -1$ contradicts Theorem 4.2 (, line 517): for $-1 < m \le 0$ the profile
  satisfies $f'(r)^2 = 1 + m - r^2 < 1$ everywhere (so `rotTimelikeAxisParam f` is spacelike and
  never timelike), and for $m > 0$ it ceases to be timelike on $[\sqrt{m}, \sqrt{1 + m})$. The
  sharp maximal timelike domain $m > 0$, $r \in (0, \sqrt{m})$ is proved here, and explicit
  refutations on the remaining source domain appear in `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Interval

namespace Papers.arxiv_2202_06131

/-! ### 1. Pointwise Curvature and Calculus Helpers -/

private lemma rotTimelikeAxisTimelikeNormal_apply_tm (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotTimelikeAxisTimelikeNormal f x =
      (1 / Real.sqrt (deriv f (x 0) ^ 2 - 1)) •
        ![Real.cos (x 1) * deriv f (x 0), Real.sin (x 1) * deriv f (x 0), 1] := rfl

private lemma hasDerivAt_sq_tm (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
  convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
  · ext t; exact sq t
  · simp only [id_eq]; ring

private lemma hasDerivAt_sqrt_sub_sq_tm {c r : ℝ} (hc : 0 < c - r ^ 2) :
    HasDerivAt (fun t ↦ Real.sqrt (c - t ^ 2)) (-r / Real.sqrt (c - r ^ 2)) r := by
  have hs_ne : Real.sqrt (c - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  convert ((hasDerivAt_sq_tm r).const_sub c).sqrt (ne_of_gt hc) using 1; field_simp [hs_ne]

private lemma twiceDiffOn_nhds_tm {a b r : ℝ} {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b)) (hr : r ∈ Set.Ioo a b) :
    (∀ᶠ s in nhds r, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) r :=
  ⟨Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ hs ↦
    hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hs),
   hf'_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

private lemma gaussCurv_eq_of_unitNormal_pm {Ψ N N₀ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (h : N x = N₀ x ∨ N x = -N₀ x) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N₀ x := by
  rcases h with hpos | hneg
  · have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hpos]
    simp only [PseudoEuclidean.gaussCurv_def, hpos, hsff]
  · have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        -PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hneg]
    simp only [PseudoEuclidean.gaussCurv_def, hneg, PseudoEuclidean.signedInner_neg_left,
      PseudoEuclidean.signedInner_neg_right, neg_neg, hsff, Matrix.det_neg, Fintype.card_fin]
    norm_num

private lemma timelike_timelikeAxis_pointwise {α r θ : ℝ} {v : Fin 3 → ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : ∀ᶠ s in nhds r, DifferentiableAt ℝ f s) (hf2 : DifferentiableAt ℝ (deriv f) r)
    (hr_pos : 0 < r) (htrans : IsTimelikeSurfaceAt (rotTimelikeAxisParam f) ![r, θ] ∧
      IsKAlphaTranslatorAt α v (rotTimelikeAxisParam f) N ![r, θ]) :
    1 < deriv f r ^ 2 ∧ 0 < -(deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) ∧
      (N ![r, θ] = rotTimelikeAxisTimelikeNormal f ![r, θ] ∨
        N ![r, θ] = -rotTimelikeAxisTimelikeNormal f ![r, θ]) ∧
      ((-(deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2)) ^ α =
        minkowski3Inner (N ![r, θ]) v) := by
  let x : Fin 2 → ℝ := ![r, θ]; have hf0 := hf1.self_of_nhds; have hr_ne := ne_of_gt hr_pos
  obtain ⟨htm_surf, _, hN, hK_pos, hK_eq⟩ := htrans
  have htm := (rotTimelikeAxis_timelike_iff (x := x) hf0 hr_ne).mp htm_surf
  have hN_cases := (rotTimelikeAxis_unitNormal_eq_pos_or_neg (x := x) hf0 hr_ne hN).2 htm
  have hK_val : PseudoEuclidean.gaussCurv minkowski3Sign (rotTimelikeAxisParam f) N x =
      -(deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) := by
    rw [gaussCurv_eq_of_unitNormal_pm hN_cases]
    exact rotTimelikeAxis_gaussCurv_timelike (x := x) hf1 hf2 hr_ne htm
  refine ⟨htm, ?_, hN_cases, ?_⟩ <;> rwa [← hK_val]

private lemma upper_bound_of_Ioo_sq_lt_tm {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hB : 0 ≤ B)
    (hub : ∀ r ∈ Set.Ioo a b, r ^ 2 < B) : b ≤ Real.sqrt B := by
  refine le_of_not_gt fun hgt ↦ ?_
  let r := (max a (Real.sqrt B) + b) / 2; have hmax : max a (Real.sqrt B) < b := max_lt hab hgt
  have hr_lo : a < r := lt_of_le_of_lt (le_max_left a (Real.sqrt B)) (by dsimp [r]; linarith)
  have hr_gt : Real.sqrt B < r :=
    lt_of_le_of_lt (le_max_right a (Real.sqrt B)) (by dsimp [r]; linarith)
  have hr_sq : B < r ^ 2 := by
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB).symm
      _ < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_pos (lt_of_le_of_lt ha hr_lo)]; exact hr_gt)
  linarith [hub r ⟨hr_lo, by dsimp [r]; linarith⟩]

private lemma lower_bound_of_Ioo_sq_gt_tm {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hB : 0 < B)
    (hlb : ∀ r ∈ Set.Ioo a b, B < r ^ 2) : Real.sqrt B ≤ a := by
  by_contra hlt_a; push Not at hlt_a; let r₁ := (a + min b (Real.sqrt B)) / 2
  have hr₁ : r₁ ∈ Set.Ioo a b := ⟨by dsimp [r₁]; linarith [lt_min hab hlt_a],
    by dsimp [r₁]; linarith [min_le_left b (Real.sqrt B)]⟩
  have hr₁_sq : r₁ ^ 2 < B := by
    calc r₁ ^ 2 < Real.sqrt B ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos (lt_of_le_of_lt ha hr₁.1), abs_of_pos (Real.sqrt_pos.mpr hB)]
          dsimp [r₁]; linarith [min_le_right b (Real.sqrt B)])
      _ = B := Real.sq_sqrt (le_of_lt hB)
  linarith [hlb r₁ hr₁]

/-! ### 2. Proposition 4.1: Speed Parallel to the Timelike Axis -/

/-- **Proposition 4.1 (, timelike axis)**: If a timelike rotational surface
with timelike axis `ℝ e₃` is a `K^α`-translator with speed `v ∈ ℝ₁³` on `(a, b) × (θ₁, θ₂)`
(`0 ≤ a < b`, `θ₁ < θ₂`), then `v` is parallel to the rotation axis (`v 0 = 0` and `v 1 = 0`). -/
theorem speed_parallel_timelikeAxis_of_timelike {α a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {v : Fin 3 → ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsTimelikeKAlphaTranslatorOn α v (rotTimelikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    v 0 = 0 ∧ v 1 = 0 := by
  let r : ℝ := (a + b) / 2
  have hr : r ∈ Set.Ioo a b := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  obtain ⟨hf1, hf2⟩ := twiceDiffOn_nhds_tm hf_diff hf'_diff hr
  let S := 1 / Real.sqrt (deriv f r ^ 2 - 1)
  let A := deriv f r * S * v 0; let B := deriv f r * S * v 1; let D := -S * v 2
  let φ : ℝ → ℝ := fun θ ↦ A * Real.cos θ + B * Real.sin θ + D
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  obtain ⟨htm, hK_pos, _, _⟩ := timelike_timelikeAxis_pointwise hf1 hf2 hr_pos
    (htrans ![r, (θ₁ + θ₂) / 2] ⟨hr, hθ₀⟩)
  let C := (-(deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2)) ^ α
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hK_pos α
  have hφ_sq : ∀ θ ∈ Set.Ioo θ₁ θ₂, φ θ ^ 2 = C ^ 2 ∧ 0 < C ^ 2 := fun θ hθm ↦ by
    obtain ⟨_, _, hN_cases, hK_eq⟩ := timelike_timelikeAxis_pointwise hf1 hf2 hr_pos
      (htrans ![r, θ] ⟨hr, hθm⟩)
    have hφ_eq : φ θ = minkowski3Inner (rotTimelikeAxisTimelikeNormal f ![r, θ]) v := by
      rw [rotTimelikeAxisTimelikeNormal_apply_tm]; simp [minkowski3Inner_apply, φ, A, B, D, S]; ring
    refine ⟨?_, sq_pos_of_pos hC_pos⟩; rcases hN_cases with hpos | hneg
    · rw [hφ_eq, ← hpos, ← hK_eq]
    · have h1 : φ θ = -C := by
        rw [hφ_eq]; have h2 : minkowski3Inner (N ![r, θ]) v = C := hK_eq.symm
        rw [hneg, minkowski3Inner_neg_left] at h2; linarith
      rw [h1, neg_sq]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ θ ∈ Set.Ioo θ₁ θ₂, φ θ = c := by
    rcases eq_pos_or_neg_sqrt_of_sq_eq (by fun_prop) hφ_sq with h | h
    · exact ⟨Real.sqrt (C ^ 2), h⟩
    · exact ⟨-Real.sqrt (C ^ 2), h⟩
  have hφ_hasDeriv : ∀ θ : ℝ, HasDerivAt φ (-A * Real.sin θ + B * Real.cos θ) θ := fun θ ↦ by
    convert (((Real.hasDerivAt_cos θ).const_mul A).fun_add
      ((Real.hasDerivAt_sin θ).const_mul B)).add_const D using 1; ring
  have hφ'_eq : ∀ θ ∈ Set.Ioo θ₁ θ₂, -A * Real.sin θ + B * Real.cos θ = 0 := fun θ hθm ↦
    (hφ_hasDeriv θ).unique ((hasDerivAt_const θ c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθm) hc))
  have hφ''_eq : -A * Real.cos ((θ₁ + θ₂) / 2) - B * Real.sin ((θ₁ + θ₂) / 2) = 0 := by
    have hd : HasDerivAt (fun t ↦ -A * Real.sin t + B * Real.cos t)
        (-A * Real.cos ((θ₁ + θ₂) / 2) - B * Real.sin ((θ₁ + θ₂) / 2)) ((θ₁ + θ₂) / 2) := by
      convert ((Real.hasDerivAt_sin ((θ₁ + θ₂) / 2)).const_mul (-A)).fun_add
        ((Real.hasDerivAt_cos ((θ₁ + θ₂) / 2)).const_mul B) using 1; ring
    exact hd.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ₀) hφ'_eq))
  have h1 := hφ'_eq _ hθ₀; have hA0 : A = 0 := by
    linear_combination -Real.sin ((θ₁ + θ₂) / 2) * h1 - Real.cos ((θ₁ + θ₂) / 2) * hφ''_eq -
      A * Real.cos_sq_add_sin_sq ((θ₁ + θ₂) / 2)
  have hB0 : B = 0 := by
    linear_combination Real.cos ((θ₁ + θ₂) / 2) * h1 - Real.sin ((θ₁ + θ₂) / 2) * hφ''_eq -
      B * Real.cos_sq_add_sin_sq ((θ₁ + θ₂) / 2)
  have hf'_ne : deriv f r ≠ 0 := by intro hf0; rw [hf0] at htm; norm_num at htm
  have hfac_ne : deriv f r * S ≠ 0 :=
    mul_ne_zero hf'_ne (one_div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr htm))))
  exact ⟨(mul_eq_zero.mp hA0).resolve_left hfac_ne, (mul_eq_zero.mp hB0).resolve_left hfac_ne⟩

/-! ### 3. Theorem 4.2: Generating Profiles and Classification -/

/-- Generating derivative profile `(1 + m⁻¹² exp(-r²))^(1/2)` for `α = 1/2` (`\eqref{fts}`). -/
noncomputable def timelikeAxisTimelikeProfileHalf (m r : ℝ) : ℝ :=
  (1 + m⁻¹ ^ 2 * Real.exp (-r ^ 2)) ^ ((1 : ℝ) / 2)

theorem timelikeAxisTimelikeProfileHalf_def (m r : ℝ) :
    timelikeAxisTimelikeProfileHalf m r =
      (1 + m⁻¹ ^ 2 * Real.exp (-r ^ 2)) ^ ((1 : ℝ) / 2) := rfl

/-- Generating derivative profile `(1 + (m + ((2α - 1)/(2α)) r²)^(2α/(1 - 2α)))^(1/2)` for
`α ≠ 1/2` (`\eqref{fts}`). -/
noncomputable def timelikeAxisTimelikeProfileGen (α m r : ℝ) : ℝ :=
  (1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ^ ((1 : ℝ) / 2)

theorem timelikeAxisTimelikeProfileGen_def (α m r : ℝ) :
    timelikeAxisTimelikeProfileGen α m r =
      (1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ^ ((1 : ℝ) / 2) := rfl

private lemma timelikeAxis_timelike_ode_of_translator {α a b θ₁ θ₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hθ : θ₁ < θ₂) {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsTimelikeKAlphaTranslatorOn α ![0, 0, 1] (rotTimelikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    let h : ℝ → ℝ := fun r ↦ 1 / Real.sqrt (deriv f r ^ 2 - 1)
    (∀ r ∈ Set.Ioo a b, 1 < deriv f r ^ 2 ∧ 0 < h r) ∧
      DifferentiableOn ℝ h (Set.Ioo a b) ∧
      ∀ r ∈ Set.Ioo a b, h r ^ ((α - 1) / α) * deriv h r = 1 * r := by
  intro h; have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have hpt : ∀ r ∈ Set.Ioo a b,
      1 < deriv f r ^ 2 ∧ 0 < h r ∧
        ((h r * deriv h r) / r) ^ α = h r ∧ 0 < (h r * deriv h r) / r := by
    intro r hr; have hr_pos := lt_of_le_of_lt ha hr.1
    obtain ⟨hf1, hf2⟩ := twiceDiffOn_nhds_tm hf_diff hf'_diff hr
    obtain ⟨htm, hK_pos, hN_cases, hK_eq⟩ := timelike_timelikeAxis_pointwise hf1 hf2 hr_pos
      (htrans ![r, (θ₁ + θ₂) / 2] ⟨hr, hθ₀⟩)
    have h1 : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr htm
    have hsq : Real.sqrt (deriv f r ^ 2 - 1) ^ 2 = deriv f r ^ 2 - 1 := Real.sq_sqrt (le_of_lt h1)
    have hsqrt_pos := Real.sqrt_pos.mpr h1; have hsqrt_ne := ne_of_gt hsqrt_pos
    have hinner_neg : minkowski3Inner (rotTimelikeAxisTimelikeNormal f ![r, (θ₁ + θ₂) / 2])
        ![0, 0, 1] = -h r := by
      rw [rotTimelikeAxisTimelikeNormal_apply_tm]; simp [minkowski3Inner_apply, h]
    have hN_eq : N ![r, (θ₁ + θ₂) / 2] = -rotTimelikeAxisTimelikeNormal f ![r, (θ₁ + θ₂) / 2] := by
      rcases hN_cases with hpos | hneg
      · exfalso; have hC := Real.rpow_pos_of_pos hK_pos α
        have hh := one_div_pos.mpr hsqrt_pos
        rw [hpos, hinner_neg] at hK_eq; dsimp [h] at hK_eq; linarith
      · exact hneg
    have hg_at : HasDerivAt (fun t ↦ deriv f t ^ 2 - 1) (2 * deriv f r * deriv (deriv f) r) r := by
      convert (hf2.hasDerivAt.pow 2).sub_const 1 using 1; ring
    have hh_at : HasDerivAt h (-(deriv f r * deriv (deriv f) r) /
        ((deriv f r ^ 2 - 1) * Real.sqrt (deriv f r ^ 2 - 1))) r := by
      have hinv := (hg_at.sqrt (ne_of_gt h1)).inv hsqrt_ne
      rw [show (fun y ↦ Real.sqrt (deriv f y ^ 2 - 1))⁻¹ = h from
        funext fun _ ↦ (one_div _).symm] at hinv
      convert hinv using 1; field_simp [pow_ne_zero 2 hsqrt_ne]; rw [hsq]
    have hK_eq_hh : (h r * deriv h r) / r =
        -(deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) := by
      rw [hh_at.deriv]; dsimp [h]; field_simp [hsqrt_ne, ne_of_gt h1, ne_of_gt hr_pos]; rw [hsq]
    refine ⟨htm, one_div_pos.mpr hsqrt_pos, ?_, by rw [hK_eq_hh]; exact hK_pos⟩
    rw [hK_eq_hh, hK_eq, hN_eq, minkowski3Inner_neg_left, hinner_neg, neg_neg]
  refine ⟨fun r hr ↦ ⟨(hpt r hr).1, (hpt r hr).2.1⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨_, hf2⟩ := twiceDiffOn_nhds_tm hf_diff hf'_diff hr
    exact ((differentiableAt_const (1 : ℝ)).div (((hf2.pow 2).sub_const 1).sqrt
      (ne_of_gt (sub_pos.mpr (hpt r hr).1)))
      (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hpt r hr).1)))).differentiableWithinAt
  · obtain ⟨_, hh_pos, hode_pow, hK_pos⟩ := hpt r hr
    have hbase : (h r * deriv h r) / r = h r ^ α⁻¹ := by
      calc (h r * deriv h r) / r = (((h r * deriv h r) / r) ^ α) ^ α⁻¹ :=
            (Real.rpow_rpow_inv (le_of_lt hK_pos) hα).symm
        _ = h r ^ α⁻¹ := by rw [hode_pow]
    have hmul : h r * deriv h r = 1 * r * h r ^ α⁻¹ := by
      have h1 := (div_eq_iff (ne_of_gt (lt_of_le_of_lt ha hr.1))).mp hbase; linarith
    have hexp : (α - 1) / α = -α⁻¹ + 1 := by field_simp [hα]; ring
    calc h r ^ ((α - 1) / α) * deriv h r = (h r ^ (-α⁻¹) * h r ^ (1 : ℝ)) * deriv h r := by
          rw [hexp, Real.rpow_add hh_pos]
      _ = h r ^ (-α⁻¹) * (h r * deriv h r) := by rw [Real.rpow_one]; ring
      _ = (h r ^ (-α⁻¹) * h r ^ α⁻¹) * (1 * r) := by rw [hmul]; ring
      _ = 1 * r := by rw [← Real.rpow_add hh_pos]; simp

private lemma continuousOn_timelikeProfileGen {α m a b : ℝ}
    (hQ : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2) :
    ContinuousOn (timelikeAxisTimelikeProfileGen α m) (Set.Ioo a b) := fun r hr ↦ by
  have hq_diff : HasDerivAt (fun t : ℝ ↦ (m + (2 * α - 1) / (2 * α) * t ^ 2) ^
        (2 * α / (1 - 2 * α))) _ r :=
    (((hasDerivAt_sq_tm r).const_mul ((2 * α - 1) / (2 * α))).const_add m).rpow_const
      (Or.inl (ne_of_gt (hQ r hr)))
  have hp : 0 < 1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
    linarith [Real.rpow_pos_of_pos (hQ r hr) (2 * α / (1 - 2 * α))]
  exact ((hq_diff.const_add 1).rpow_const (Or.inl (ne_of_gt hp))
    ).differentiableAt.continuousAt.continuousWithinAt

private lemma integrate_of_deriv_sq_eq_tm {a b : ℝ} (hab : a < b) {f φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (hf'_cont : ContinuousOn (deriv f) (Set.Ioo a b))
    (hφ_cont : ContinuousOn φ (Set.Ioo a b)) (hφ_nonneg : ∀ r ∈ Set.Ioo a b, 0 ≤ φ r)
    (hsq : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 = φ r ^ 2 ∧ 0 < φ r ^ 2) : ∃ c₀ : ℝ,
      (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in ((a + b) / 2)..r, φ t) ∨
      (∀ r ∈ Set.Ioo a b, f r = c₀ - ∫ t in ((a + b) / 2)..r, φ t) := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases eq_pos_or_neg_sqrt_of_sq_eq hf'_cont hsq with hpos | hneg
  · obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hmid hf_diff hφ_cont
      fun r hr ↦ by rw [hpos r hr, Real.sqrt_sq (hφ_nonneg r hr)]
    exact ⟨c₀, Or.inl hc₀⟩
  · obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hmid hf_diff hφ_cont.neg
      fun r hr ↦ by rw [hneg r hr, Real.sqrt_sq (hφ_nonneg r hr)]; rfl
    refine ⟨c₀, Or.inr fun r hr ↦ ?_⟩; rw [hc₀ r hr]; simp [intervalIntegral.integral_neg]; ring

private lemma deriv_sq_of_inv_sqrt_eq_half {f : ℝ → ℝ} {m r : ℝ} (hm : 0 < m)
    (htm : 1 < deriv f r ^ 2) (hh : 1 / Real.sqrt (deriv f r ^ 2 - 1) = m * Real.exp (r ^ 2 / 2)) :
    deriv f r ^ 2 = 1 + m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by
  have h1 : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr htm
  have hsq_eq := congrArg (· ^ 2) hh; rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt h1)] at hsq_eq
  have hmul : (deriv f r ^ 2 - 1) * (m * Real.exp (r ^ 2 / 2)) ^ 2 = 1 := by
    have h0 := congrArg ((deriv f r ^ 2 - 1) * ·) hsq_eq
    rw [mul_inv_cancel₀ (ne_of_gt h1)] at h0; exact h0.symm
  have hexp_prod : Real.exp (r ^ 2 / 2) ^ 2 * Real.exp (-r ^ 2) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have harg : (2 : ℕ) * (r ^ 2 / 2) + -r ^ 2 = 0 := by push_cast; ring
    rw [harg, Real.exp_zero]
  have h1m : deriv f r ^ 2 - 1 = m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by
    calc deriv f r ^ 2 - 1 = ((deriv f r ^ 2 - 1) * (m * Real.exp (r ^ 2 / 2)) ^ 2) *
          (m⁻¹ ^ 2 * Real.exp (-r ^ 2)) := by
          have : (m * Real.exp (r ^ 2 / 2)) ^ 2 * (m⁻¹ ^ 2 * Real.exp (-r ^ 2)) =
              (m * m⁻¹) ^ 2 * (Real.exp (r ^ 2 / 2) ^ 2 * Real.exp (-r ^ 2)) := by ring
          rw [mul_assoc, this, mul_inv_cancel₀ (ne_of_gt hm), hexp_prod]; ring
      _ = m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by rw [hmul, one_mul]
  linarith

private lemma deriv_sq_of_inv_sqrt_eq_gen {α m r : ℝ} {f : ℝ → ℝ}
    (htm : 1 < deriv f r ^ 2) (hQ : 0 < m + (2 * α - 1) / (2 * α) * r ^ 2)
    (hh : 1 / Real.sqrt (deriv f r ^ 2 - 1) =
      (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (α / (2 * α - 1))) :
    deriv f r ^ 2 = 1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
  have h1 : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr htm; let Q := m + (2 * α - 1) / (2 * α) * r ^ 2
  have hsq_eq := congrArg (· ^ 2) hh; rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt h1)] at hsq_eq
  have hrpow_prod : (Q ^ (α / (2 * α - 1))) ^ 2 * Q ^ (2 * α / (1 - 2 * α)) = 1 := by
    rw [← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul (le_of_lt hQ), ← Real.rpow_add hQ]
    have hexp : α / (2 * α - 1) * (2 : ℕ) + 2 * α / (1 - 2 * α) = 0 := by
      push_cast; rw [show 1 - 2 * α = -(2 * α - 1) by ring, div_neg, ← sub_eq_add_neg]; ring
    rw [hexp, Real.rpow_zero]
  have hmul : (deriv f r ^ 2 - 1) * (Q ^ (α / (2 * α - 1))) ^ 2 = 1 := by
    have h0 := congrArg ((deriv f r ^ 2 - 1) * ·) hsq_eq
    rw [mul_inv_cancel₀ (ne_of_gt h1)] at h0; exact h0.symm
  calc deriv f r ^ 2 = (deriv f r ^ 2 - 1) + 1 := by ring
    _ = ((deriv f r ^ 2 - 1) * (Q ^ (α / (2 * α - 1))) ^ 2) * Q ^ (2 * α / (1 - 2 * α)) + 1 := by
        rw [mul_assoc, hrpow_prod, mul_one]
    _ = 1 + Q ^ (2 * α / (1 - 2 * α)) := by rw [hmul]; ring

private lemma solve_ne_half_and_integrate {α a b : ℝ} (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (hab : a < b)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hpt : ∀ r ∈ Set.Ioo a b, 1 < deriv f r ^ 2 ∧ 0 < 1 / Real.sqrt (deriv f r ^ 2 - 1))
    (hh_ode : ∀ r ∈ Set.Ioo a b,
      (1 / Real.sqrt (deriv f r ^ 2 - 1)) ^ ((α - 1) / α) *
        deriv (fun t ↦ 1 / Real.sqrt (deriv f t ^ 2 - 1)) r = 1 * r) :
    ∃ m : ℝ, (∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t) := by
  have hh_diff : DifferentiableOn ℝ (fun r ↦ 1 / Real.sqrt (deriv f r ^ 2 - 1)) (Set.Ioo a b) :=
    fun r hr ↦ ((differentiableAt_const (1 : ℝ)).div
      (((hf'_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).pow 2).sub_const 1 |>.sqrt
        (ne_of_gt (sub_pos.mpr (hpt r hr).1)))
      (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hpt r hr).1)))).differentiableWithinAt
  obtain ⟨m, hm_sol⟩ := solve_rpow_ode_ne_half hα hα2 hab hh_diff (fun r hr ↦ (hpt r hr).2) hh_ode
  have hQ_pos : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
    have h0 := (hm_sol r hr).1; linarith
  refine ⟨m, hQ_pos, integrate_of_deriv_sq_eq_tm hab hf_diff hf'_diff.continuousOn
    (continuousOn_timelikeProfileGen hQ_pos) (fun r hr ↦ Real.rpow_nonneg (by
      linarith [Real.rpow_pos_of_pos (hQ_pos r hr) (2 * α / (1 - 2 * α))]) _) fun r hr ↦ ?_⟩
  have hp : 0 < 1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
    linarith [Real.rpow_pos_of_pos (hQ_pos r hr) (2 * α / (1 - 2 * α))]
  rw [timelikeAxisTimelikeProfileGen, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hp)]
  exact ⟨deriv_sq_of_inv_sqrt_eq_gen (hpt r hr).1 (hQ_pos r hr)
    (by convert (hm_sol r hr).2 using 2; ring), hp⟩

/-- **Theorem 4.2 (, necessity)**: Every timelike rotational `K^α`-translator
with timelike rotation axis `ℝ e₃` (`α ≠ 0`, `0 ≤ a < b`, `θ₁ < θ₂`) has generating curve
`f(r) = c₀ ± ∫_{(a+b)/2}^r φ(t) dt` given by `timelikeAxisTimelikeProfileHalf` (for `α = 1/2`)
or `timelikeAxisTimelikeProfileGen` (for `α ≠ 1/2`), with `(a, b)` inside the maximal domain. -/
theorem timelike_timelikeAxis_classification {α a b θ₁ θ₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsTimelikeKAlphaTranslatorOn α ![0, 0, 1] (rotTimelikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    (α = 1 / 2 →
      ∃ m > 0, ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileHalf m t) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileHalf m t)) ∧
    (0 < α ∧ α < 1 / 2 →
      ∃ m > 0, b ≤ Real.sqrt (2 * α / (1 - 2 * α) * m) ∧
        ∃ c₀ : ℝ,
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t) ∨
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t)) ∧
    (α < 0 ∨ 1 / 2 < α →
      ∃ m : ℝ,
        (0 ≤ m ∨ (m < 0 ∧ Real.sqrt (2 * α / (1 - 2 * α) * m) ≤ a)) ∧
        ∃ c₀ : ℝ,
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t) ∨
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t)) := by
  obtain ⟨hpt, hh_diff, hh_ode⟩ :=
    timelikeAxis_timelike_ode_of_translator hα ha hθ hf_diff hf'_diff htrans
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩; refine ⟨?_, ?_, ?_⟩
  · intro hα_half
    have hh_ode_half : ∀ r ∈ Set.Ioo a b,
        (1 / Real.sqrt (deriv f r ^ 2 - 1)) ^ (-1 : ℝ) *
          deriv (fun t ↦ 1 / Real.sqrt (deriv f t ^ 2 - 1)) r = 1 * r := fun r hr ↦ by
      have h0 := hh_ode r hr; rwa [show (α - 1) / α = -1 by rw [hα_half]; norm_num] at h0
    obtain ⟨m, hm_pos, hm_eq⟩ :=
      solve_rpow_ode_half hab hh_diff (fun r hr ↦ (hpt r hr).2) hh_ode_half
    refine ⟨m, hm_pos, integrate_of_deriv_sq_eq_tm hab hf_diff hf'_diff.continuousOn
      (by unfold timelikeAxisTimelikeProfileHalf; fun_prop)
      (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun r hr ↦ ?_⟩
    have hp : 0 < 1 + m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by positivity
    rw [timelikeAxisTimelikeProfileHalf, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hp)]
    exact ⟨deriv_sq_of_inv_sqrt_eq_half hm_pos (hpt r hr).1 (by simpa using hm_eq r hr), hp⟩
  · rintro ⟨hα_pos, hα_half⟩
    obtain ⟨m, hQ_pos, hsol⟩ :=
      solve_ne_half_and_integrate hα (ne_of_lt hα_half) hab hf_diff hf'_diff hpt hh_ode
    have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
    have hr2_ub : ∀ r ∈ Set.Ioo a b, r ^ 2 < 2 * α / (1 - 2 * α) * m := fun r hr ↦ by
      have h0 := hQ_pos r hr; have h2 : (1 - 2 * α) / (2 * α) * r ^ 2 < m := by
        have : m + (2 * α - 1) / (2 * α) * r ^ 2 = m - (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
        linarith
      calc r ^ 2 = (2 * α / (1 - 2 * α)) * ((1 - 2 * α) / (2 * α) * r ^ 2) := by
            field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
        _ < (2 * α / (1 - 2 * α)) * m := mul_lt_mul_of_pos_left h2 hq_pos
    have hm_pos : 0 < m := pos_of_mul_pos_right
      (lt_trans (sq_pos_of_pos (lt_of_le_of_lt ha hmid.1)) (hr2_ub _ hmid)) (le_of_lt hq_pos)
    exact ⟨m, hm_pos,
      upper_bound_of_Ioo_sq_lt_tm ha hab (mul_nonneg (le_of_lt hq_pos) (le_of_lt hm_pos)) hr2_ub,
      hsol⟩
  · intro hα_out
    have hα2 : α ≠ 1 / 2 := by rcases hα_out with h | h <;> linarith
    have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
    have h12α : 1 - 2 * α ≠ 0 := by rcases hα_out with h | h <;> linarith
    obtain ⟨m, hQ_pos, hsol⟩ := solve_ne_half_and_integrate hα hα2 hab hf_diff hf'_diff hpt hh_ode
    have hq_neg : 2 * α / (1 - 2 * α) < 0 := by
      rcases hα_out with h | h
      · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    refine ⟨m, ?_, hsol⟩; by_cases hm_neg : m < 0
    · right; refine ⟨hm_neg, lower_bound_of_Ioo_sq_gt_tm ha hab
        (mul_pos_of_neg_of_neg hq_neg hm_neg) fun r hr ↦ ?_⟩
      have h0 := hQ_pos r hr; have hinv_pos : 0 < 2 * α / (2 * α - 1) := by
        rcases hα_out with h | h
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact div_pos (by linarith) (by linarith)
      calc 2 * α / (1 - 2 * α) * m = (2 * α / (2 * α - 1)) * (-m) := by
            field_simp [hα, h2α, h12α]; ring
        _ < (2 * α / (2 * α - 1)) * ((2 * α - 1) / (2 * α) * r ^ 2) :=
            mul_lt_mul_of_pos_left (by linarith) hinv_pos
        _ = r ^ 2 := by field_simp [hα, h2α]
    · push Not at hm_neg; exact Or.inl hm_neg

/-! ### 4. Sufficiency and Lightlike Gluing for Theorem 4.2 -/

private lemma isTimelikeKAlphaTranslatorOn_of_deriv_eq {α a b s : ℝ}
    (ha : 0 ≤ a) (hs : s = 1 ∨ s = -1) {φ f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_eq : ∀ r ∈ Set.Ioo a b, deriv f r = s * φ r)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo a b)) (hφ_gt_one : ∀ r ∈ Set.Ioo a b, 1 < φ r)
    (hφ_ode : ∀ r ∈ Set.Ioo a b,
      0 < -(φ r * deriv φ r) / (r * (φ r ^ 2 - 1) ^ 2) ∧
        (-(φ r * deriv φ r) / (r * (φ r ^ 2 - 1) ^ 2)) ^ α = 1 / Real.sqrt (φ r ^ 2 - 1)) :
    DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      ∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (-rotTimelikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂} := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b) := (hφ_diff.const_mul s).congr hf'_eq
  refine ⟨hf'_diff, fun θ₁ θ₂ x hx ↦ ?_⟩
  obtain ⟨hr, _⟩ := hx; have hr_ne := ne_of_gt (lt_of_le_of_lt ha hr.1)
  obtain ⟨hf1, hf2⟩ := twiceDiffOn_nhds_tm hf_diff hf'_diff hr; have hf0 := hf1.self_of_nhds
  have hf''_eq : deriv (deriv f) (x 0) = s * deriv φ (x 0) :=
    (((hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.const_mul s
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hf'_eq)).deriv
  have hderiv_sq : deriv f (x 0) ^ 2 = φ (x 0) ^ 2 := by rw [hf'_eq (x 0) hr, mul_pow, hs2, one_mul]
  have htm : 1 < deriv f (x 0) ^ 2 := by rw [hderiv_sq]; have := hφ_gt_one (x 0) hr; nlinarith
  have hK_neg_eq : PseudoEuclidean.gaussCurv minkowski3Sign (rotTimelikeAxisParam f)
      (-rotTimelikeAxisTimelikeNormal f) x =
      -(φ (x 0) * deriv φ (x 0)) / (x 0 * (φ (x 0) ^ 2 - 1) ^ 2) := by
    rw [PseudoEuclidean.gaussCurv_neg]; norm_num
    rw [rotTimelikeAxis_gaussCurv_timelike hf1 hf2 hr_ne htm, hderiv_sq, hf'_eq (x 0) hr, hf''_eq]
    have hprod : (s * φ (x 0)) * (s * deriv φ (x 0)) = φ (x 0) * deriv φ (x 0) := by
      calc (s * φ (x 0)) * (s * deriv φ (x 0)) = s ^ 2 * (φ (x 0) * deriv φ (x 0)) := by ring
        _ = φ (x 0) * deriv φ (x 0) := by rw [hs2, one_mul]
    rw [hprod]
  have htm_surf := (rotTimelikeAxis_timelike_iff hf0 hr_ne).mpr htm
  obtain ⟨hK_pos, hK_pow⟩ := hφ_ode (x 0) hr; refine ⟨htm_surf, htm_surf.isNonDegenerateAt,
    PseudoEuclidean.isUnitNormalAt_neg.mpr (rotTimelikeAxisTimelikeNormal_isUnitNormalAt hf0 htm).1,
    by rwa [hK_neg_eq], ?_⟩
  rw [hK_neg_eq, hK_pow, Pi.neg_apply, minkowski3Inner_neg_left,
    rotTimelikeAxisTimelikeNormal_apply_tm, minkowski3Inner_smul_left,
    minkowski3Inner_apply, hderiv_sq]; simp

private lemma isTimelikeKAlphaTranslatorOn_of_profile {α a b r₀ c₀ s : ℝ}
    (ha : 0 ≤ a) (hr₀ : r₀ ∈ Set.Ioo a b) (hs : s = 1 ∨ s = -1) {φ : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo a b)) (hφ_gt_one : ∀ r ∈ Set.Ioo a b, 1 < φ r)
    (hφ_ode : ∀ r ∈ Set.Ioo a b,
      0 < -(φ r * deriv φ r) / (r * (φ r ^ 2 - 1) ^ 2) ∧
        (-(φ r * deriv φ r) / (r * (φ r ^ 2 - 1) ^ 2)) ^ α = 1 / Real.sqrt (φ r ^ 2 - 1)) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in r₀..r, φ t
    DifferentiableOn ℝ f (Set.Ioo a b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, deriv f r = s * φ r) ∧
      ∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (-rotTimelikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂} := by
  intro f; have hφ_cont := hφ_diff.continuousOn
  have hf_hasDeriv : ∀ r ∈ Set.Ioo a b, HasDerivAt f (s * φ r) r := fun r hr ↦ by
    have hsub : Set.uIcc r₀ r ⊆ Set.Ioo a b := by
      rcases le_total r₀ r with h | h
      · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Ioo hr₀.1 hr.2
      · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Ioo hr.1 hr₀.2
    simpa [f] using ((intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.mono hsub).intervalIntegrable (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hr))).const_mul s).const_add c₀
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun r hr ↦ (hf_hasDeriv r hr).differentiableAt.differentiableWithinAt
  have hf'_eq : ∀ r ∈ Set.Ioo a b, deriv f r = s * φ r := fun r hr ↦ (hf_hasDeriv r hr).deriv
  obtain ⟨hf'_diff, htrans⟩ :=
    isTimelikeKAlphaTranslatorOn_of_deriv_eq ha hs hf_diff hf'_eq hφ_diff hφ_gt_one hφ_ode
  exact ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩

/-- **Theorem 4.2 (, sufficiency for `α = 1/2`)**: for every `m > 0` and
`0 ≤ a < b`, `f(r) = c₀ ± ∫_{(a+b)/2}^r (1 + m⁻¹² exp(-t²))^(1/2) dt` defines a timelike
rotational `K^{1/2}`-translator on `(a, b) × (θ₁, θ₂)` (maximal domain `(0, ∞)`). -/
theorem isTimelikeKAlphaTranslatorOn_timelikeAxis_half {m a b c₀ s : ℝ} (hm : 0 < m)
    (ha : 0 ≤ a) (hab : a < b) (hs : s = 1 ∨ s = -1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileHalf m t
    DifferentiableOn ℝ f (Set.Ioo a b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, deriv f r = s * timelikeAxisTimelikeProfileHalf m r) ∧
      ∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn (1 / 2) ![0, 0, 1]
        (rotTimelikeAxisParam f) (-rotTimelikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂} := by
  intro f; have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hφ_at : ∀ r : ℝ, HasDerivAt (timelikeAxisTimelikeProfileHalf m)
      (-(m⁻¹ ^ 2 * Real.exp (-r ^ 2) * r) / timelikeAxisTimelikeProfileHalf m r) r := fun r ↦ by
    have hg := (((Real.hasDerivAt_exp (-r ^ 2)).comp r (hasDerivAt_sq_tm r).neg).const_mul
      (m⁻¹ ^ 2)).const_add 1
    have hp : 0 < 1 + m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by positivity
    have hφ_ne : timelikeAxisTimelikeProfileHalf m r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp _)
    convert hg.rpow_const (Or.inl (ne_of_gt hp)) using 1
    · ext _; rfl
    · dsimp [timelikeAxisTimelikeProfileHalf]
      have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
      rw [hexp, Real.rpow_neg (le_of_lt hp)]; field_simp [hφ_ne]
  exact isTimelikeKAlphaTranslatorOn_of_profile ha hmid hs
    (fun r _ ↦ (hφ_at r).differentiableAt.differentiableWithinAt) (fun r _ ↦ by
      rw [timelikeAxisTimelikeProfileHalf, ← Real.sqrt_eq_rpow]
      have hpos : 0 < m⁻¹ ^ 2 * Real.exp (-r ^ 2) :=
        mul_pos (sq_pos_of_pos (inv_pos.mpr hm)) (Real.exp_pos (-r ^ 2))
      exact (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; linarith))
    (fun r hr ↦ by
      have hp : 0 < 1 + m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by positivity
      have h1_eq : timelikeAxisTimelikeProfileHalf m r ^ 2 - 1 = m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by
        rw [timelikeAxisTimelikeProfileHalf, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hp)]; ring
      have h1 : 0 < timelikeAxisTimelikeProfileHalf m r ^ 2 - 1 := by rw [h1_eq]; positivity
      have hφ_ne : timelikeAxisTimelikeProfileHalf m r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp _)
      have hquot : -(timelikeAxisTimelikeProfileHalf m r *
            deriv (timelikeAxisTimelikeProfileHalf m) r) /
            (r * (timelikeAxisTimelikeProfileHalf m r ^ 2 - 1) ^ 2) =
          1 / (timelikeAxisTimelikeProfileHalf m r ^ 2 - 1) := by
        rw [(hφ_at r).deriv, h1_eq]; field_simp [hφ_ne, ne_of_gt (lt_of_le_of_lt ha hr.1),
          ne_of_gt (show 0 < m⁻¹ ^ 2 * Real.exp (-r ^ 2) by positivity)]
      refine ⟨by rw [hquot]; exact one_div_pos.mpr h1, ?_⟩
      rw [hquot, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one])

private lemma gen_timelike_profile_ode {α m a b : ℝ} (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (ha : 0 ≤ a)
    (hQ : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2) :
    DifferentiableOn ℝ (timelikeAxisTimelikeProfileGen α m) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, 1 < timelikeAxisTimelikeProfileGen α m r) ∧
      (∀ r ∈ Set.Ioo a b,
        0 < -(timelikeAxisTimelikeProfileGen α m r *
          deriv (timelikeAxisTimelikeProfileGen α m) r) /
          (r * (timelikeAxisTimelikeProfileGen α m r ^ 2 - 1) ^ 2) ∧
        (-(timelikeAxisTimelikeProfileGen α m r *
          deriv (timelikeAxisTimelikeProfileGen α m) r) /
          (r * (timelikeAxisTimelikeProfileGen α m r ^ 2 - 1) ^ 2)) ^ α =
          1 / Real.sqrt (timelikeAxisTimelikeProfileGen α m r ^ 2 - 1)) := by
  have h2α : 2 * α - 1 ≠ 0 := by intro h; apply hα2; linarith
  have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
  let q := 2 * α / (1 - 2 * α)
  have hφ_at : ∀ r ∈ Set.Ioo a b,
      HasDerivAt (timelikeAxisTimelikeProfileGen α m)
        (-(r * (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (q - 1)) /
          timelikeAxisTimelikeProfileGen α m r) r := fun r hr ↦ by
    have hQ_at : HasDerivAt (fun t ↦ m + (2 * α - 1) / (2 * α) * t ^ 2)
        ((2 * α - 1) / α * r) r := by
      convert ((hasDerivAt_sq_tm r).const_mul ((2 * α - 1) / (2 * α))).const_add m using 1
      field_simp [hα]
    have hp : 0 < 1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ q := by
      linarith [Real.rpow_pos_of_pos (hQ r hr) q]
    have hφ_ne : timelikeAxisTimelikeProfileGen α m r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp _)
    convert ((hQ_at.rpow_const (Or.inl (ne_of_gt (hQ r hr)))).const_add 1).rpow_const
      (Or.inl (ne_of_gt hp)) using 1
    · ext _; rfl
    · dsimp [timelikeAxisTimelikeProfileGen, q]
      have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
      rw [hexp, Real.rpow_neg (le_of_lt hp)]; field_simp [hφ_ne, hα, h2α, h12α]; ring
  refine ⟨fun r hr ↦ (hφ_at r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ by
      rw [timelikeAxisTimelikeProfileGen, ← Real.sqrt_eq_rpow]; exact (Real.lt_sqrt zero_le_one).mpr
        (by rw [one_pow]; linarith [Real.rpow_pos_of_pos (hQ r hr) q]),
    fun r hr ↦ ?_⟩
  let Q := m + (2 * α - 1) / (2 * α) * r ^ 2; have hQ_pos : 0 < Q := hQ r hr
  have hp : 0 < 1 + Q ^ q := by linarith [Real.rpow_pos_of_pos hQ_pos q]
  have h1_eq : timelikeAxisTimelikeProfileGen α m r ^ 2 - 1 = Q ^ q := by
    rw [timelikeAxisTimelikeProfileGen, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hp)]
    dsimp [Q, q]; ring
  have hφ_ne : timelikeAxisTimelikeProfileGen α m r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp _)
  have hr_ne := ne_of_gt (lt_of_le_of_lt ha hr.1)
  have hinv_sq : ((Q ^ q) ^ (2 : ℕ))⁻¹ = (Q ^ q) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (le_of_lt (Real.rpow_pos_of_pos hQ_pos q))]; norm_num
  have hquot : -(timelikeAxisTimelikeProfileGen α m r *
        deriv (timelikeAxisTimelikeProfileGen α m) r) /
        (r * (timelikeAxisTimelikeProfileGen α m r ^ 2 - 1) ^ 2) = Q ^ (1 / (2 * α - 1)) := by
    rw [(hφ_at r hr).deriv, h1_eq]
    calc -(timelikeAxisTimelikeProfileGen α m r *
          (-(r * Q ^ (q - 1)) / timelikeAxisTimelikeProfileGen α m r)) / (r * (Q ^ q) ^ 2)
        = ((timelikeAxisTimelikeProfileGen α m r / timelikeAxisTimelikeProfileGen α m r) *
            (r / r)) * (Q ^ (q - 1) * ((Q ^ q) ^ (2 : ℕ))⁻¹) := by ring
      _ = Q ^ ((q - 1) + q * (-2)) := by
          rw [div_self hφ_ne, div_self hr_ne, hinv_sq, ← Real.rpow_mul (le_of_lt hQ_pos),
            ← Real.rpow_add hQ_pos]; ring
      _ = Q ^ (1 / (2 * α - 1)) := by congr 1; dsimp [q]; field_simp [h2α, h12α]; ring
  refine ⟨by rw [hquot]; exact Real.rpow_pos_of_pos hQ_pos _, ?_⟩
  rw [hquot, h1_eq, ← Real.rpow_mul (le_of_lt hQ_pos)]
  calc Q ^ (1 / (2 * α - 1) * α) = Q ^ (-(q * (1 / 2))) := by
        congr 1; dsimp [q]; field_simp [h2α, h12α]; ring
    _ = 1 / Real.sqrt (Q ^ q) := by
        rw [Real.rpow_neg (le_of_lt hQ_pos), Real.rpow_mul (le_of_lt hQ_pos),
          ← Real.sqrt_eq_rpow, one_div]

private lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hq Real.tendsto_log_nhdsGT_zero)
    ).congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦
      (Real.rpow_def_of_pos hx q).symm)

/-- **Theorem 4.2 (, sufficiency for `0 < α < 1/2`)** and right-endpoint limit:
for `0 < α < 1/2` and `m > 0`, `timelikeAxisTimelikeProfileGen α m` generates a timelike
rotational `K^α`-translator on `(0, √(2α/(1 - 2α) m)) × (θ₁, θ₂)` with `f'(r)² → 1` as
`r → √(2α/(1 - 2α) m)⁻`. -/
theorem isTimelikeKAlphaTranslatorOn_timelikeAxis_lt_half {α m r₀ c₀ s : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) (hm : 0 < m)
    (hr₀ : r₀ ∈ Set.Ioo 0 (Real.sqrt (2 * α / (1 - 2 * α) * m))) (hs : s = 1 ∨ s = -1) :
    let b := Real.sqrt (2 * α / (1 - 2 * α) * m)
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in r₀..r, timelikeAxisTimelikeProfileGen α m t
    0 < b ∧ DifferentiableOn ℝ f (Set.Ioo 0 b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      (∀ r ∈ Set.Ioo 0 b, deriv f r = s * timelikeAxisTimelikeProfileGen α m r) ∧
      (∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (-rotTimelikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) ∧
      Filter.Tendsto (fun r ↦ deriv f r ^ 2) (nhdsWithin b (Set.Ioo 0 b)) (nhds 1) := by
  intro b f; have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (mul_pos hq_pos hm)
  have hb_sq : b ^ 2 = 2 * α / (1 - 2 * α) * m :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hq_pos) (le_of_lt hm))
  have hQ_pos : ∀ r ∈ Set.Ioo 0 b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
    have hr2_lt : r ^ 2 < 2 * α / (1 - 2 * α) * m := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)
        _ = 2 * α / (1 - 2 * α) * m := hb_sq
    have hmul : (1 - 2 * α) / (2 * α) * r ^ 2 < m := by
      calc (1 - 2 * α) / (2 * α) * r ^ 2 < (1 - 2 * α) / (2 * α) * (2 * α / (1 - 2 * α) * m) :=
            mul_lt_mul_of_pos_left hr2_lt (div_pos (by linarith) (by linarith))
        _ = m := by field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
    have : m + (2 * α - 1) / (2 * α) * r ^ 2 = m - (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
    linarith
  obtain ⟨hφ_diff, hφ_gt1, hφ_ode⟩ :=
    gen_timelike_profile_ode (ne_of_gt hα_pos) (ne_of_lt hα_half) (le_refl 0) hQ_pos
  obtain ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩ :=
    isTimelikeKAlphaTranslatorOn_of_profile (le_refl 0) hr₀ hs hφ_diff hφ_gt1 hφ_ode
  refine ⟨hb_pos, hf_diff, hf'_diff, hf'_eq, htrans, ?_⟩
  have hQ_tend : Filter.Tendsto (fun r ↦ m + (2 * α - 1) / (2 * α) * r ^ 2)
      (nhdsWithin b (Set.Ioo 0 b)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin hQ_pos⟩
    have h0 : m + (2 * α - 1) / (2 * α) * b ^ 2 = 0 := by
      rw [hb_sq]; field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]; ring
    rw [← h0]; exact (by fun_prop : Continuous fun r : ℝ ↦
      m + (2 * α - 1) / (2 * α) * r ^ 2).continuousWithinAt.tendsto
  have h1_tend : Filter.Tendsto (fun r ↦ 1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^
      (2 * α / (1 - 2 * α))) (nhdsWithin b (Set.Ioo 0 b)) (nhds (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_rpow_nhdsGT_zero hq_pos).comp hQ_tend)
  rw [add_zero] at h1_tend
  exact h1_tend.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hp : 0 < 1 + (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
      linarith [Real.rpow_pos_of_pos (hQ_pos r hr) (2 * α / (1 - 2 * α))]
    rw [hf'_eq r hr, timelikeAxisTimelikeProfileGen, mul_pow, hs2, one_mul,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hp)])

/-- **Theorem 4.2 (, sufficiency for `α ∉ [0, 1/2]`)**: for `α < 0 ∨ 1/2 < α` and
`m : ℝ`, `timelikeAxisTimelikeProfileGen α m` generates a timelike rotational `K^α`-translator on
`(a, b) × (θ₁, θ₂)` whenever `a ≥ 0` (for `m ≥ 0`) or `a ≥ √(2α/(1 - 2α) m)` (for `m < 0`). -/
theorem isTimelikeKAlphaTranslatorOn_timelikeAxis_not_mem_Icc {α m a b c₀ s : ℝ}
    (hα_out : α < 0 ∨ 1 / 2 < α)
    (ha : (if 0 ≤ m then 0 else Real.sqrt (2 * α / (1 - 2 * α) * m)) ≤ a)
    (hab : a < b) (hs : s = 1 ∨ s = -1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r, timelikeAxisTimelikeProfileGen α m t
    0 ≤ a ∧ DifferentiableOn ℝ f (Set.Ioo a b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, deriv f r = s * timelikeAxisTimelikeProfileGen α m r) ∧
      ∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam f) (-rotTimelikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂} := by
  intro f; have hα : α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hα2 : α ≠ 1 / 2 := by rcases hα_out with h | h <;> linarith
  have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
  have h12α : 1 - 2 * α ≠ 0 := by rcases hα_out with h | h <;> linarith
  have hc_pos : 0 < (2 * α - 1) / (2 * α) := by
    rcases hα_out with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hq_neg : 2 * α / (1 - 2 * α) < 0 := by
    rcases hα_out with h | h
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have ha_nonneg : 0 ≤ a := by
    split_ifs at ha <;> linarith [Real.sqrt_nonneg (2 * α / (1 - 2 * α) * m)]
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hQ_pos : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
    have hr_pos := lt_of_le_of_lt ha_nonneg hr.1; by_cases hm0 : 0 ≤ m
    · linarith [mul_pos hc_pos (sq_pos_of_pos hr_pos)]
    · have ha_lb : Real.sqrt (2 * α / (1 - 2 * α) * m) ≤ a := by
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hm0 h)] at ha; exact ha
      have hB_pos : 0 < 2 * α / (1 - 2 * α) * m := mul_pos_of_neg_of_neg hq_neg (not_le.mp hm0)
      have hlt : Real.sqrt (2 * α / (1 - 2 * α) * m) < r := lt_of_le_of_lt ha_lb hr.1
      have hr2_gt : 2 * α / (1 - 2 * α) * m < r ^ 2 := by
        calc 2 * α / (1 - 2 * α) * m = Real.sqrt (2 * α / (1 - 2 * α) * m) ^ 2 :=
              (Real.sq_sqrt (le_of_lt hB_pos)).symm
          _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * α / (1 - 2 * α) * m), hlt]
      have hmul : -m < (2 * α - 1) / (2 * α) * r ^ 2 := by
        calc -m = (2 * α - 1) / (2 * α) * (2 * α / (1 - 2 * α) * m) := by
              field_simp [hα, h2α, h12α]; ring
          _ < (2 * α - 1) / (2 * α) * r ^ 2 := mul_lt_mul_of_pos_left hr2_gt hc_pos
      linarith
  obtain ⟨hφ_diff, hφ_gt1, hφ_ode⟩ := gen_timelike_profile_ode hα hα2 ha_nonneg hQ_pos
  obtain ⟨hf_diff, hf'_diff, hf'_eq, htrans⟩ :=
    isTimelikeKAlphaTranslatorOn_of_profile ha_nonneg hmid hs hφ_diff hφ_gt1 hφ_ode
  exact ⟨ha_nonneg, hf_diff, hf'_diff, hf'_eq, htrans⟩

/-- **Lightlike-degeneration extension (`0 < α < 1/2`, `main.tex` line 522)**: for `m > 0`, at
`r₀ = √(2α/(1 - 2α) m)`, the timelike branch on `(0, r₀)` (parameter `m > 0`) and the spacelike
branch on `(r₀, √(2α/(1 - 2α) (1 + m)))` (parameter `-m < 0`) both satisfy `f'(r)² → 1` at `r₀`. -/
theorem timelikeAxis_timelike_spacelike_gluing {α m c₀ s : ℝ}
    (hα_pos : 0 < α) (hα_half : α < 1 / 2) (hm : 0 < m) (hs : s = 1 ∨ s = -1) :
    let r₀ := Real.sqrt (2 * α / (1 - 2 * α) * m)
    let r₁ := Real.sqrt (2 * α / (1 - 2 * α) * (1 + m))
    let fL : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in (r₀ / 2)..r, timelikeAxisTimelikeProfileGen α m t
    let φR : ℝ → ℝ := fun t ↦
      Real.sqrt (1 - (-m - (2 * α - 1) / (2 * α) * t ^ 2) ^ (2 * α / (1 - 2 * α)))
    let fR : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((r₀ + r₁) / 2)..r, φR t; 0 < r₀ ∧ r₀ < r₁ ∧
      (∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn α ![0, 0, 1]
        (rotTimelikeAxisParam fL) (-rotTimelikeAxisTimelikeNormal fL)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 r₀ ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) ∧
      Filter.Tendsto (fun r ↦ deriv fL r ^ 2) (nhdsWithin r₀ (Set.Ioo 0 r₀)) (nhds 1) ∧
      (∀ r ∈ Set.Ioo r₀ r₁, deriv fR r ^ 2 < 1) ∧
      Filter.Tendsto (fun r ↦ deriv fR r ^ 2) (nhdsWithin r₀ (Set.Ioo r₀ r₁)) (nhds 1) := by
  intro r₀ r₁ fL φR fR; have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (mul_pos hq_pos hm)
  have hr₀_sq : r₀ ^ 2 = 2 * α / (1 - 2 * α) * m :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hq_pos) (le_of_lt hm))
  have hr₁_sq : r₁ ^ 2 = 2 * α / (1 - 2 * α) * (1 + m) :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hq_pos) (by linarith))
  have hr₀_lt_r₁ : r₀ < r₁ :=
    Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hq_pos) (le_of_lt hm)) (by nlinarith)
  obtain ⟨_, _, _, _, htransL, htendL⟩ :=
    isTimelikeKAlphaTranslatorOn_timelikeAxis_lt_half hα_pos hα_half hm
      (r₀ := r₀ / 2) (c₀ := c₀) ⟨by linarith, by linarith⟩ hs
  have hQ_R : ∀ r ∈ Set.Ioo r₀ r₁, 0 < -m - (2 * α - 1) / (2 * α) * r ^ 2 ∧
      -m - (2 * α - 1) / (2 * α) * r ^ 2 < 1 := fun r hr ↦ by
    have hr_pos := lt_trans hr₀_pos hr.1; have hr2_gt : 2 * α / (1 - 2 * α) * m < r ^ 2 := by
      calc 2 * α / (1 - 2 * α) * m = r₀ ^ 2 := hr₀_sq.symm
        _ < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr₀_pos, abs_of_pos hr_pos]; exact hr.1)
    have hr2_lt : r ^ 2 < 2 * α / (1 - 2 * α) * (1 + m) := by
      calc r ^ 2 < r₁ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr_pos,
            abs_of_pos (lt_trans hr₀_pos hr₀_lt_r₁)]; exact hr.2)
        _ = 2 * α / (1 - 2 * α) * (1 + m) := hr₁_sq
    have hmul1 : m < (1 - 2 * α) / (2 * α) * r ^ 2 := by
      calc m = (1 - 2 * α) / (2 * α) * (2 * α / (1 - 2 * α) * m) := by
            field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
        _ < (1 - 2 * α) / (2 * α) * r ^ 2 :=
            mul_lt_mul_of_pos_left hr2_gt (div_pos (by linarith) (by linarith))
    have hmul2 : (1 - 2 * α) / (2 * α) * r ^ 2 < 1 + m := by
      calc (1 - 2 * α) / (2 * α) * r ^ 2 <
            (1 - 2 * α) / (2 * α) * (2 * α / (1 - 2 * α) * (1 + m)) :=
            mul_lt_mul_of_pos_left hr2_lt (div_pos (by linarith) (by linarith))
        _ = 1 + m := by field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
    have hrew : -m - (2 * α - 1) / (2 * α) * r ^ 2 = (1 - 2 * α) / (2 * α) * r ^ 2 - m := by ring
    exact ⟨by linarith, by linarith⟩
  have hφR_cont : ContinuousOn φR (Set.Ioo r₀ r₁) := fun r hr ↦ by
    have hq_at : HasDerivAt (fun t : ℝ ↦ (-m - (2 * α - 1) / (2 * α) * t ^ 2) ^
          (2 * α / (1 - 2 * α))) _ r :=
      (((hasDerivAt_sq_tm r).const_mul ((2 * α - 1) / (2 * α))).const_sub (-m)).rpow_const
        (Or.inl (ne_of_gt (hQ_R r hr).1))
    have hrad : 0 < 1 - (-m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
      linarith [Real.rpow_lt_one (le_of_lt (hQ_R r hr).1) (hQ_R r hr).2 hq_pos]
    exact ((hq_at.const_sub 1).sqrt (ne_of_gt hrad)
      ).differentiableAt.continuousAt.continuousWithinAt
  have hmidR : (r₀ + r₁) / 2 ∈ Set.Ioo r₀ r₁ := ⟨by linarith, by linarith⟩
  have hfR_deriv : ∀ r ∈ Set.Ioo r₀ r₁, deriv fR r = s * φR r := fun r hr ↦ by
    have hsub : Set.uIcc ((r₀ + r₁) / 2) r ⊆ Set.Ioo r₀ r₁ := by
      rcases le_total ((r₀ + r₁) / 2) r with h | h
      · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Ioo hmidR.1 hr.2
      · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Ioo hr.1 hmidR.2
    simpa [fR] using (((intervalIntegral.integral_hasDerivAt_right
      (hφR_cont.mono hsub).intervalIntegrable (hφR_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hφR_cont.continuousAt (isOpen_Ioo.mem_nhds hr))).const_mul s).const_add c₀).deriv
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqR : ∀ r ∈ Set.Ioo r₀ r₁,
      deriv fR r ^ 2 = 1 - (-m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
    fun r hr ↦ by
      have hrad : 0 ≤ 1 - (-m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
        linarith [Real.rpow_lt_one (le_of_lt (hQ_R r hr).1) (hQ_R r hr).2 hq_pos]
      rw [hfR_deriv r hr, mul_pow, hs2, one_mul, Real.sq_sqrt hrad]
  have hQ_R_tend : Filter.Tendsto (fun r ↦ -m - (2 * α - 1) / (2 * α) * r ^ 2)
      (nhdsWithin r₀ (Set.Ioo r₀ r₁)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      (hQ_R r hr).1⟩
    have h0 : -m - (2 * α - 1) / (2 * α) * r₀ ^ 2 = 0 := by
      rw [hr₀_sq]; field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]; ring
    rw [← h0]; exact (by fun_prop : Continuous fun r : ℝ ↦
      -m - (2 * α - 1) / (2 * α) * r ^ 2).continuousWithinAt.tendsto
  have h1_R_tend : Filter.Tendsto (fun r ↦ 1 - (-m - (2 * α - 1) / (2 * α) * r ^ 2) ^
      (2 * α / (1 - 2 * α))) (nhdsWithin r₀ (Set.Ioo r₀ r₁)) (nhds (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_rpow_nhdsGT_zero hq_pos).comp hQ_R_tend)
  rw [sub_zero] at h1_R_tend; refine ⟨hr₀_pos, hr₀_lt_r₁, htransL, htendL, fun r hr ↦ ?_,
    h1_R_tend.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hsqR r hr).symm)⟩
  rw [hsqR r hr]; linarith [Real.rpow_pos_of_pos (hQ_R r hr).1 (2 * α / (1 - 2 * α))]

/-! ### 5. Corollary 4.3 (`main.tex` line 526): Non-Existence of Orthogonal Axis Intersection -/

/-- **Corollary 4.3 (`main.tex` line 526)**: no timelike rotational `K^α`-translator with
timelike rotation axis `ℝ e₃` on `(0, b) × (θ₁, θ₂)` intersects the rotation axis orthogonally
(`f'(r) → 0` as `r → 0⁺`), since `f'(r)² > 1` everywhere on `(0, b)`. -/
theorem not_orthogonal_axis_timelike_timelikeAxis {α b θ₁ θ₂ : ℝ} {v : Fin 3 → ℝ}
    {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hb : 0 < b) (hθ : θ₁ < θ₂)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 b))
    (htrans : IsTimelikeKAlphaTranslatorOn α v (rotTimelikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    ¬ Filter.Tendsto (deriv f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro htend; have hev_sq : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), deriv f r ^ 2 < 1 := by
    have hsq := htend.pow 2; rw [zero_pow two_ne_zero] at hsq
    exact hsq.eventually (Iio_mem_nhds zero_lt_one)
  have hev_ioo : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo 0 b := by
    rw [eventually_nhdsWithin_iff]; filter_upwards [Iio_mem_nhds hb] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  obtain ⟨r, hr_lt1, hr_mem⟩ := (hev_sq.and hev_ioo).exists
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have htm : 1 < deriv f r ^ 2 :=
    (rotTimelikeAxis_timelike_iff (x := ![r, (θ₁ + θ₂) / 2])
      (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hr_mem)) (ne_of_gt hr_mem.1)).mp
      (htrans ![r, (θ₁ + θ₂) / 2] ⟨hr_mem, hθ₀⟩).1
  linarith

/-! ### 6. Corollary 4.4 (`main.tex` line 530): Explicit Closed Form for `α = 1/4` -/

/-- Explicit closed-form generating profile for `α = 1/4` with timelike axis (`main.tex` line 532):
`F(r) = (1/2) (r √(1 + m - r²) + (1 + m) arctan(r / √(1 + m - r²)))`. -/
noncomputable def timelikeAxisTimelikeQuarterClosedForm (m r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (1 + m - r ^ 2) +
    (1 + m) * Real.arctan (r / Real.sqrt (1 + m - r ^ 2)))

theorem timelikeAxisTimelikeQuarterClosedForm_def (m r : ℝ) :
    timelikeAxisTimelikeQuarterClosedForm m r =
      (1 / 2) * (r * Real.sqrt (1 + m - r ^ 2) +
        (1 + m) * Real.arctan (r / Real.sqrt (1 + m - r ^ 2))) := rfl

/-- For `m > -1` and `r ∈ (0, √(1 + m))`, `timelikeAxisTimelikeQuarterClosedForm m` has
derivative `√(1 + m - r²)`. -/
theorem hasDerivAt_timelikeAxisTimelikeQuarterClosedForm {m r : ℝ} (hm : -1 < m)
    (hr : r ∈ Set.Ioo 0 (Real.sqrt (1 + m))) :
    HasDerivAt (timelikeAxisTimelikeQuarterClosedForm m) (Real.sqrt (1 + m - r ^ 2)) r := by
  have hm1 : 0 < 1 + m := by linarith
  have hr2_lt : r ^ 2 < 1 + m := by
    calc r ^ 2 < Real.sqrt (1 + m) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos hr.1, abs_of_pos (Real.sqrt_pos.mpr hm1)]; exact hr.2)
      _ = 1 + m := Real.sq_sqrt (le_of_lt hm1)
  have hc : 0 < 1 + m - r ^ 2 := sub_pos.mpr hr2_lt
  have hs_ne : Real.sqrt (1 + m - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hsq : Real.sqrt (1 + m - r ^ 2) ^ 2 = 1 + m - r ^ 2 := Real.sq_sqrt (le_of_lt hc)
  have hu_ne : Real.sqrt (1 + m - r ^ 2) ^ 2 + r ^ 2 ≠ 0 := by rw [hsq]; linarith [sq_nonneg r]
  have hterm1 := (hasDerivAt_id r).fun_mul (hasDerivAt_sqrt_sub_sq_tm hc)
  have hquot : HasDerivAt (fun t ↦ t / Real.sqrt (1 + m - t ^ 2))
      ((1 + m) / ((1 + m - r ^ 2) * Real.sqrt (1 + m - r ^ 2))) r := by
    convert (hasDerivAt_id r).div (hasDerivAt_sqrt_sub_sq_tm hc) hs_ne using 1
    · ext t; simp
    · simp only [id_eq]; field_simp [hs_ne]; rw [hsq]; ring
  have hatan : HasDerivAt (fun t ↦ Real.arctan (t / Real.sqrt (1 + m - t ^ 2)))
      (1 / Real.sqrt (1 + m - r ^ 2)) r := by
    convert (Real.hasDerivAt_arctan (r / Real.sqrt (1 + m - r ^ 2))).comp r hquot using 1
    · ext t; rfl
    · have hm1_ne : 1 + m ≠ 0 := ne_of_gt hm1
      field_simp [hs_ne, hu_ne, hm1_ne]; rw [hsq]; ring
  convert (hterm1.fun_add (hatan.const_mul (1 + m))).const_mul (1 / 2) using 1
  · ext t; rfl
  · simp only [id_eq]; field_simp [hs_ne]; rw [hsq]; ring

/-- **Corollary 4.4 (`main.tex` line 530)**: for `m > 0`, `c₀ ∈ ℝ`, and `s ∈ {1, -1}`, the
closed-form profile `f(r) = c₀ + s * timelikeAxisTimelikeQuarterClosedForm m r` defines a timelike
rotational `K^{1/4}`-translator on its maximal timelike domain `(0, √m) ⊂ (0, √(1 + m))`. -/
theorem timelike_timelikeAxis_quarter {m c₀ s : ℝ} (hm : 0 < m) (hs : s = 1 ∨ s = -1) :
    let b := Real.sqrt m
    let f : ℝ → ℝ := fun r ↦ c₀ + s * timelikeAxisTimelikeQuarterClosedForm m r
    0 < b ∧ b < Real.sqrt (1 + m) ∧
      DifferentiableOn ℝ f (Set.Ioo 0 b) ∧ DifferentiableOn ℝ (deriv f) (Set.Ioo 0 b) ∧
      ∀ θ₁ θ₂ : ℝ, IsTimelikeKAlphaTranslatorOn (1 / 4) ![0, 0, 1]
        (rotTimelikeAxisParam f) (-rotTimelikeAxisTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b ∧ x 1 ∈ Set.Ioo θ₁ θ₂} := by
  intro b f; have hb_pos : 0 < b := Real.sqrt_pos.mpr hm
  have hb_lt : b < Real.sqrt (1 + m) := Real.sqrt_lt_sqrt (le_of_lt hm) (by linarith)
  have hsub : Set.Ioo 0 b ⊆ Set.Ioo 0 (Real.sqrt (1 + m)) :=
    Set.Ioo_subset_Ioo le_rfl (le_of_lt hb_lt)
  have hrad : ∀ r ∈ Set.Ioo 0 b, 1 < 1 + m - r ^ 2 := fun r hr ↦ by
    have hr2_lt : r ^ 2 < m := by
      calc r ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)
        _ = m := Real.sq_sqrt (le_of_lt hm)
    linarith
  have hf_at : ∀ r ∈ Set.Ioo 0 b, HasDerivAt f (s * Real.sqrt (1 + m - r ^ 2)) r := fun r hr ↦ by
    simpa [f] using ((hasDerivAt_timelikeAxisTimelikeQuarterClosedForm (by linarith)
      (hsub hr)).const_mul s).const_add c₀
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 b) :=
    fun r hr ↦ (hf_at r hr).differentiableAt.differentiableWithinAt
  have hf'_eq : ∀ r ∈ Set.Ioo 0 b, deriv f r = s * Real.sqrt (1 + m - r ^ 2) :=
    fun r hr ↦ (hf_at r hr).deriv
  have hφ_diff : DifferentiableOn ℝ (fun r ↦ Real.sqrt (1 + m - r ^ 2)) (Set.Ioo 0 b) :=
    fun r hr ↦ (hasDerivAt_sqrt_sub_sq_tm
      (by linarith [hrad r hr])).differentiableAt.differentiableWithinAt
  obtain ⟨hf'_diff, htrans⟩ := isTimelikeKAlphaTranslatorOn_of_deriv_eq (le_refl 0) hs
    hf_diff hf'_eq hφ_diff
    (fun r hr ↦ (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact hrad r hr)) (fun r hr ↦ by
      have hu_pos : 0 < 1 + m - r ^ 2 := by linarith [hrad r hr]
      have hs_ne : Real.sqrt (1 + m - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
      have hsq : Real.sqrt (1 + m - r ^ 2) ^ 2 = 1 + m - r ^ 2 := Real.sq_sqrt (le_of_lt hu_pos)
      rw [(hasDerivAt_sqrt_sub_sq_tm hu_pos).deriv, hsq]
      have hden_pos : 0 < (1 + m - r ^ 2) - 1 := by linarith [hrad r hr]
      have hquot : -(Real.sqrt (1 + m - r ^ 2) * (-r / Real.sqrt (1 + m - r ^ 2))) /
          (r * ((1 + m - r ^ 2) - 1) ^ 2) = 1 / ((1 + m - r ^ 2) - 1) ^ 2 := by
        field_simp [hs_ne, ne_of_gt hr.1, ne_of_gt hden_pos]
      refine ⟨by rw [hquot]; exact one_div_pos.mpr (sq_pos_of_pos hden_pos), ?_⟩; rw [hquot]
      let u := (1 + m - r ^ 2) - 1
      have hpow4 : ((1 / u ^ 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (1 / Real.sqrt u) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((1 / u ^ 2) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
        calc u ^ 2 = (Real.sqrt u ^ 2) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hden_pos)]
          _ = Real.sqrt u ^ 4 := by ring
      exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp hpow4)
  exact ⟨hb_pos, hb_lt, hf_diff, hf'_diff, htrans⟩

/-- **Corollary 4.4 (`α = 1/4`, necessity / classification)**: every timelike rotational
`K^{1/4}`-translator with timelike rotation axis `ℝ e₃` and speed `![0, 0, 1]` on
`(a, b) × (θ₁, θ₂)` (`0 ≤ a < b`, `θ₁ < θ₂`) has closed-form generating curve
`f(r) = c₀ ± timelikeAxisTimelikeQuarterClosedForm m r` for some `m > 0` with `b ≤ √m`. -/
theorem timelike_timelikeAxis_quarter_classification {a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsTimelikeKAlphaTranslatorOn (1 / 4) ![0, 0, 1] (rotTimelikeAxisParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    ∃ m > 0, b ≤ Real.sqrt m ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + timelikeAxisTimelikeQuarterClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - timelikeAxisTimelikeQuarterClosedForm m r) := by
  obtain ⟨_, hmid_case, _⟩ :=
    timelike_timelikeAxis_classification (by norm_num) ha hab hθ hf_diff hf'_diff htrans
  obtain ⟨m, hm_pos, hb_raw, c₁, hcases⟩ := hmid_case ⟨by norm_num, by norm_num⟩
  have h1 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
  have hb : b ≤ Real.sqrt m := by rw [h1, one_mul] at hb_raw; exact hb_raw
  have hb1 : Real.sqrt m < Real.sqrt (1 + m) := Real.sqrt_lt_sqrt (le_of_lt hm_pos) (by linarith)
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 (Real.sqrt (1 + m)) :=
    Set.Ioo_subset_Ioo ha (le_of_lt (lt_of_le_of_lt hb hb1))
  have hprof_eq : ∀ t : ℝ, timelikeAxisTimelikeProfileGen (1 / 4) m t =
      Real.sqrt (1 + m - t ^ 2) := fun t ↦ by
    rw [timelikeAxisTimelikeProfileGen_def, ← Real.sqrt_eq_rpow]
    have hc1 : (2 * ((1 : ℝ) / 4) - 1) / (2 * ((1 : ℝ) / 4)) = -1 := by norm_num
    rw [hc1, h1, Real.rpow_one]; congr 1; ring
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hprim : ∀ r ∈ Set.Ioo a b,
      ∫ t in r₀..r, timelikeAxisTimelikeProfileGen (1 / 4) m t =
        timelikeAxisTimelikeQuarterClosedForm m r -
          timelikeAxisTimelikeQuarterClosedForm m r₀ := by
    intro r hr
    have hsub' : Set.uIcc r₀ r ⊆ Set.Ioo 0 (Real.sqrt (1 + m)) := by
      rcases le_total r₀ r with h | h
      · rw [Set.uIcc_of_le h]; exact (Set.Icc_subset_Ioo hr₀.1 hr.2).trans hsub
      · rw [Set.uIcc_of_ge h]; exact (Set.Icc_subset_Ioo hr.1 hr₀.2).trans hsub
    have hcont : ContinuousOn (timelikeAxisTimelikeProfileGen (1 / 4) m)
        (Set.Ioo 0 (Real.sqrt (1 + m))) := by rw [funext hprof_eq]; fun_prop
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      (hcont.mono hsub').intervalIntegrable
    rw [hprof_eq]
    exact hasDerivAt_timelikeAxisTimelikeQuarterClosedForm (by linarith) (hsub' hx)
  refine ⟨m, hm_pos, hb, ?_⟩
  rcases hcases with hpos | hneg
  · exact ⟨c₁ - timelikeAxisTimelikeQuarterClosedForm m r₀,
      Or.inl fun r hr ↦ by rw [hpos r hr, hprim r hr]; ring⟩
  · exact ⟨c₁ + timelikeAxisTimelikeQuarterClosedForm m r₀,
      Or.inr fun r hr ↦ by rw [hneg r hr, hprim r hr]; ring⟩

end Papers.arxiv_2202_06131
