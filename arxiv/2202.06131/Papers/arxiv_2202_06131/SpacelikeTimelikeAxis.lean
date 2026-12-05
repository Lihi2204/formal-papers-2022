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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spacelike Rotational `K^α`-Translators with Timelike Rotation Axis: Speed & Necessity

Formalizes Proposition 3.1 and the necessity direction of Theorem 3.2 in Section 3.1 of
Aydin–López (`arXiv:2202.06131`), classifying
all spacelike rotational $K^\alpha$-translators in $\mathbb{R}_1^3$ whose axis of rotation is the
timelike $z$-axis $\mathbb{R} e_3$ (`rotTimelikeAxisParam`, `\eqref{p1}`). Sufficiency,
Corollary 3.3 ($\alpha = 1/4$), and Corollary 3.4 appear in
`SpacelikeTimelikeAxisExamples.lean`.

## Main declarations

- **Rectangular coordinate domains**: `rectDom2`, `mem_rectDom2`.
- **Speed parallel to the rotation axis (Proposition 3.1, )**:
  `speed_parallel_timelikeAxis_of_spacelike`.
- **Generating profiles & classification (Theorem 3.2, )**:
  `timelikeAxisSpacelikeProfileHalf`, `timelikeAxisSpacelikeProfileGen`,
  `spacelike_timelikeAxis_classification`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 3.1,
  lines 151–235.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Interval

namespace Papers.arxiv_2202_06131

/-! ### 1. Rectangular Parameter Domains in `Fin 2 → ℝ` -/

/-- Rectangular coordinate domain `{x : Fin 2 → ℝ | x 0 ∈ I ∧ x 1 ∈ J}` corresponding to
`I ×ˢ J` in `Fin 2 → ℝ` coordinates. -/
def rectDom2 (I J : Set ℝ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ∈ I ∧ x 1 ∈ J}

theorem rectDom2_def (I J : Set ℝ) :
    rectDom2 I J = {x : Fin 2 → ℝ | x 0 ∈ I ∧ x 1 ∈ J} := rfl

@[simp, grind =] theorem mem_rectDom2 (I J : Set ℝ) (x : Fin 2 → ℝ) :
    x ∈ rectDom2 I J ↔ x 0 ∈ I ∧ x 1 ∈ J := Iff.rfl

/-! ### 2. Pointwise Curvature and Calculus Helpers -/

private lemma hasDerivAt_sq (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
  convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
  · ext t; simp [sq]
  · simp only [id_eq]; ring

private lemma twiceDiffOn_nhds {a b r : ℝ} {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hr : r ∈ Set.Ioo a b) :
    (∀ᶠ s in nhds r, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) r :=
  ⟨Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ hs ↦
    hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hs),
   hf'_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

private lemma gaussCurv_eq_of_unitNormal_eq_or_neg' {Ψ N N₀ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (h : N x = N₀ x ∨ N x = -N₀ x) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N₀ x := by
  rcases h with hpos | hneg
  · rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def, hpos]
    congr 3
    apply Matrix.ext; intro i j
    simp [PseudoEuclidean.secondFundForm_apply, hpos]
  · rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def]
    have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        -PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      apply Matrix.ext; intro i j
      simp [PseudoEuclidean.secondFundForm_apply, hneg]
    rw [hneg, hsff, PseudoEuclidean.signedInner_neg_left, PseudoEuclidean.signedInner_neg_right,
      neg_neg, Matrix.det_neg, Fintype.card_fin]
    norm_num

private lemma spacelike_timelikeAxis_pointwise {α r θ : ℝ} {v : Fin 3 → ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : ∀ᶠ s in nhds r, DifferentiableAt ℝ f s)
    (hf2 : DifferentiableAt ℝ (deriv f) r)
    (hr_pos : 0 < r)
    (htrans : IsSpacelikeSurfaceAt (rotTimelikeAxisParam f) ![r, θ] ∧
      IsKAlphaTranslatorAt α v (rotTimelikeAxisParam f) N ![r, θ]) :
    deriv f r ^ 2 < 1 ∧
      0 < -(deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2) ∧
      (N ![r, θ] = rotTimelikeAxisSpacelikeNormal f ![r, θ] ∨
        N ![r, θ] = -rotTimelikeAxisSpacelikeNormal f ![r, θ]) ∧
      ((-(deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2)) ^ α =
        minkowski3Inner (N ![r, θ]) v) := by
  let x : Fin 2 → ℝ := ![r, θ]
  have hf0 : DifferentiableAt ℝ f r := hf1.self_of_nhds
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  obtain ⟨hsp_surf, _, hN, hK_pos, hK_eq⟩ := htrans
  have hsp : deriv f r ^ 2 < 1 := (rotTimelikeAxis_spacelike_iff (x := x) hf0 hr_ne).mp hsp_surf
  have hN_cases := (rotTimelikeAxis_unitNormal_eq_pos_or_neg (x := x) hf0 hr_ne hN).1 hsp
  have hK_val : PseudoEuclidean.gaussCurv minkowski3Sign (rotTimelikeAxisParam f) N x =
      -(deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2) := by
    rw [gaussCurv_eq_of_unitNormal_eq_or_neg' hN_cases]
    exact rotTimelikeAxis_gaussCurv_spacelike (x := ![r, θ]) hf1 hf2 hr_ne hsp
  refine ⟨hsp, ?_, hN_cases, ?_⟩ <;> rwa [← hK_val]

private lemma minkowski3Inner_spacelikeNormal (f : ℝ → ℝ) (r θ : ℝ) (v : Fin 3 → ℝ) :
    minkowski3Inner (rotTimelikeAxisSpacelikeNormal f ![r, θ]) v =
      -(1 / Real.sqrt (1 - deriv f r ^ 2)) *
        (Real.cos θ * deriv f r * v 0 + Real.sin θ * deriv f r * v 1 - v 2) := by
  rw [rotTimelikeAxisSpacelikeNormal_def, minkowski3Inner_smul_left, minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

private lemma upper_bound_of_Ioo_sq_lt {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hB : 0 ≤ B)
    (hub : ∀ r ∈ Set.Ioo a b, r ^ 2 < B) : b ≤ Real.sqrt B := by
  refine le_of_not_gt fun hgt ↦ ?_
  let r := (max a (Real.sqrt B) + b) / 2
  have hmax : max a (Real.sqrt B) < b := max_lt hab hgt
  have ha_le : a ≤ max a (Real.sqrt B) := le_max_left _ _
  have hsb_le : Real.sqrt B ≤ max a (Real.sqrt B) := le_max_right _ _
  have hr : r ∈ Set.Ioo a b := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_gt : Real.sqrt B < r := by dsimp [r]; linarith
  have hr_sq : B < r ^ 2 := by
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB).symm
      _ < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_pos (lt_of_le_of_lt ha hr.1)]; exact hr_gt)
  linarith [hub r hr]

/-! ### 3. Proposition 3.1: Speed Parallel to the Timelike Axis -/

/-- **Proposition 3.1**: If a spacelike rotational surface with timelike axis
`ℝ e₃` is a `K^α`-translator with speed `v ∈ ℝ₁³` (`α ≠ 0`) on `(a, b) × (θ₁, θ₂)` (`0 ≤ a < b`,
`θ₁ < θ₂`), then `v` is parallel to the rotation axis (`v 0 = 0` and `v 1 = 0`). -/
theorem speed_parallel_timelikeAxis_of_spacelike {α a b θ₁ θ₂ : ℝ} (_hα : α ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {v : Fin 3 → ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsSpacelikeKAlphaTranslatorOn α v (rotTimelikeAxisParam f) N
      (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂))) :
    v 0 = 0 ∧ v 1 = 0 := by
  let r : ℝ := (a + b) / 2
  have hr : r ∈ Set.Ioo a b := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  obtain ⟨hf1, hf2⟩ := twiceDiffOn_nhds hf_diff hf'_diff hr
  let K₀ : ℝ := -(deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2)
  let C : ℝ := K₀ ^ α
  let S : ℝ := 1 / Real.sqrt (1 - deriv f r ^ 2)
  let A : ℝ := -(deriv f r * S) * v 0
  let B : ℝ := -(deriv f r * S) * v 1
  let D : ℝ := S * v 2
  let φ : ℝ → ℝ := fun θ ↦ A * Real.cos θ + B * Real.sin θ + D
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  obtain ⟨hsp, hK_pos, _, _⟩ := spacelike_timelikeAxis_pointwise hf1 hf2 hr_pos
    (htrans ![r, (θ₁ + θ₂) / 2] ⟨hr, hθ₀⟩)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hK_pos α
  have hφ_sq : ∀ θ ∈ Set.Ioo θ₁ θ₂, φ θ ^ 2 = C ^ 2 ∧ 0 < C ^ 2 := by
    intro θ hθm
    obtain ⟨_, _, hN_cases, hK_eq⟩ := spacelike_timelikeAxis_pointwise hf1 hf2 hr_pos
      (htrans ![r, θ] ⟨hr, hθm⟩)
    have hφ_eq : φ θ = minkowski3Inner (rotTimelikeAxisSpacelikeNormal f ![r, θ]) v := by
      rw [minkowski3Inner_spacelikeNormal]; dsimp [φ, A, B, D, S]; ring
    refine ⟨?_, sq_pos_of_pos hC_pos⟩
    rcases hN_cases with hpos | hneg
    · rw [hφ_eq, ← hpos, ← hK_eq]
    · have h1 : φ θ = -C := by
        rw [hφ_eq]; have h2 : minkowski3Inner (N ![r, θ]) v = C := hK_eq.symm
        rw [hneg, minkowski3Inner_neg_left] at h2; linarith
      rw [h1, neg_sq]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ θ ∈ Set.Ioo θ₁ θ₂, φ θ = c := by
    rcases eq_pos_or_neg_sqrt_of_sq_eq (by fun_prop) hφ_sq with hpos | hneg
    · exact ⟨Real.sqrt (C ^ 2), hpos⟩
    · exact ⟨-Real.sqrt (C ^ 2), hneg⟩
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
  have h1 := hφ'_eq _ hθ₀
  have hA0 : A = 0 := by
    linear_combination -Real.sin ((θ₁ + θ₂) / 2) * h1 - Real.cos ((θ₁ + θ₂) / 2) * hφ''_eq -
      A * Real.cos_sq_add_sin_sq ((θ₁ + θ₂) / 2)
  have hB0 : B = 0 := by
    linear_combination Real.cos ((θ₁ + θ₂) / 2) * h1 - Real.sin ((θ₁ + θ₂) / 2) * hφ''_eq -
      B * Real.cos_sq_add_sin_sq ((θ₁ + θ₂) / 2)
  have hf'_ne : deriv f r ≠ 0 := fun hf0 ↦ by
    rw [hf0, zero_mul, neg_zero, zero_div] at hK_pos; exact lt_irrefl 0 hK_pos
  have hS_ne : S ≠ 0 := one_div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hsp)))
  have hfac_ne : -(deriv f r * S) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hf'_ne hS_ne)
  exact ⟨(mul_eq_zero.mp hA0).resolve_left hfac_ne, (mul_eq_zero.mp hB0).resolve_left hfac_ne⟩

/-! ### 4. Theorem 3.2: Generating Profiles and Classification -/

/-- Generating derivative profile `√(1 - m⁻¹² exp(r²))` for `α = 1/2` (`\eqref{p-rot1}`). -/
noncomputable def timelikeAxisSpacelikeProfileHalf (m r : ℝ) : ℝ :=
  Real.sqrt (1 - m⁻¹ ^ 2 * Real.exp (r ^ 2))

theorem timelikeAxisSpacelikeProfileHalf_def (m r : ℝ) :
    timelikeAxisSpacelikeProfileHalf m r = Real.sqrt (1 - m⁻¹ ^ 2 * Real.exp (r ^ 2)) := rfl

/-- Generating derivative profile `√(1 - (m - ((2α - 1)/(2α)) r²)^(2α/(1 - 2α)))` for `α ≠ 1/2`
(`\eqref{p-rot1}`). -/
noncomputable def timelikeAxisSpacelikeProfileGen (α m r : ℝ) : ℝ :=
  Real.sqrt (1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)))

theorem timelikeAxisSpacelikeProfileGen_def (α m r : ℝ) :
    timelikeAxisSpacelikeProfileGen α m r =
      Real.sqrt (1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) := rfl

private lemma timelikeAxis_spacelike_ode_of_translator {α a b θ₁ θ₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hθ : θ₁ < θ₂) {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1] (rotTimelikeAxisParam f) N
      (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂))) :
    let h : ℝ → ℝ := fun r ↦ 1 / Real.sqrt (1 - deriv f r ^ 2)
    (∀ r ∈ Set.Ioo a b, deriv f r ≠ 0 ∧ deriv f r ^ 2 < 1 ∧ 0 < h r) ∧
      DifferentiableOn ℝ h (Set.Ioo a b) ∧
      ∀ r ∈ Set.Ioo a b, h r ^ ((α - 1) / α) * deriv h r = (-1) * r := by
  intro h
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have hpt : ∀ r ∈ Set.Ioo a b,
      deriv f r ≠ 0 ∧ deriv f r ^ 2 < 1 ∧ 0 < h r ∧
      (-(h r * deriv h r) / r) ^ α = h r ∧ 0 < -(h r * deriv h r) / r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    obtain ⟨hf1, hf2⟩ := twiceDiffOn_nhds hf_diff hf'_diff hr
    obtain ⟨hsp, hK_pos, hN_cases, hK_eq⟩ := spacelike_timelikeAxis_pointwise hf1 hf2 hr_pos
      (htrans ![r, (θ₁ + θ₂) / 2] ⟨hr, hθ₀⟩)
    have h1 : 0 < 1 - deriv f r ^ 2 := sub_pos.mpr hsp
    have h1_ne : 1 - deriv f r ^ 2 ≠ 0 := ne_of_gt h1
    have hsq : Real.sqrt (1 - deriv f r ^ 2) ^ 2 = 1 - deriv f r ^ 2 := Real.sq_sqrt (le_of_lt h1)
    have hsqrt_pos : 0 < Real.sqrt (1 - deriv f r ^ 2) := Real.sqrt_pos.mpr h1
    have hsqrt_ne : Real.sqrt (1 - deriv f r ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hh_pos : 0 < h r := one_div_pos.mpr hsqrt_pos
    have hinner_pos : minkowski3Inner (rotTimelikeAxisSpacelikeNormal f ![r, (θ₁ + θ₂) / 2])
        ![0, 0, 1] = h r := by rw [minkowski3Inner_spacelikeNormal]; dsimp [h]; ring
    have hN_eq : N ![r, (θ₁ + θ₂) / 2] =
        rotTimelikeAxisSpacelikeNormal f ![r, (θ₁ + θ₂) / 2] := by
      rcases hN_cases with hpos | hneg
      · exact hpos
      · exfalso; have hC_pos : 0 < (-(deriv f r * deriv (deriv f) r) /
            (r * (1 - deriv f r ^ 2) ^ 2)) ^ α := Real.rpow_pos_of_pos hK_pos α
        rw [hneg, minkowski3Inner_neg_left, hinner_pos] at hK_eq; linarith
    have hg_at : HasDerivAt (fun t ↦ 1 - deriv f t ^ 2) (-2 * deriv f r * deriv (deriv f) r) r := by
      convert (hf2.hasDerivAt.pow 2).const_sub 1 using 1; ring
    have hh_at : HasDerivAt h ((deriv f r * deriv (deriv f) r) /
        ((1 - deriv f r ^ 2) * Real.sqrt (1 - deriv f r ^ 2))) r := by
      have hinv := (hg_at.sqrt (ne_of_gt h1)).inv hsqrt_ne
      have hfun : (fun y ↦ Real.sqrt (1 - deriv f y ^ 2))⁻¹ = h :=
        funext fun t ↦ (one_div _).symm
      rw [hfun] at hinv
      convert hinv using 1
      field_simp [hsqrt_ne, h1_ne]
      rw [hsq]
    have hK_eq_hh : -(h r * deriv h r) / r =
        -(deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2) := by
      rw [hh_at.deriv]; dsimp [h]
      field_simp [hsqrt_ne, h1_ne, hr_ne]
      rw [hsq]
    have hf'_ne : deriv f r ≠ 0 := fun hf0 ↦ by
      rw [hf0, zero_mul, neg_zero, zero_div] at hK_pos; exact lt_irrefl 0 hK_pos
    refine ⟨hf'_ne, hsp, hh_pos, ?_, ?_⟩
    · rw [hK_eq_hh, hK_eq, hN_eq, hinner_pos]
    · rw [hK_eq_hh]; exact hK_pos
  refine ⟨fun r hr ↦ ⟨(hpt r hr).1, (hpt r hr).2.1, (hpt r hr).2.2.1⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨_, hf2⟩ := twiceDiffOn_nhds hf_diff hf'_diff hr
    have h1 : 1 - deriv f r ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (hpt r hr).2.1)
    have hs_ne : Real.sqrt (1 - deriv f r ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hpt r hr).2.1))
    exact ((differentiableAt_const (1 : ℝ)).div (((hf2.pow 2).const_sub 1).sqrt h1) hs_ne
      ).differentiableWithinAt
  · obtain ⟨_, _, hh_pos, hode_pow, hK_pos⟩ := hpt r hr
    have hbase : -(h r * deriv h r) / r = h r ^ α⁻¹ := by
      calc -(h r * deriv h r) / r = ((-(h r * deriv h r) / r) ^ α) ^ α⁻¹ :=
            (Real.rpow_rpow_inv (le_of_lt hK_pos) hα).symm
        _ = h r ^ α⁻¹ := by rw [hode_pow]
    have hmul : h r * deriv h r = (-1) * r * h r ^ α⁻¹ := by
      have h1 := (div_eq_iff (ne_of_gt (lt_of_le_of_lt ha hr.1))).mp hbase; linarith
    have hexp : (α - 1) / α = -α⁻¹ + 1 := by field_simp [hα]; ring
    calc h r ^ ((α - 1) / α) * deriv h r = h r ^ (-α⁻¹ + 1) * deriv h r := by rw [hexp]
      _ = (h r ^ (-α⁻¹) * h r ^ (1 : ℝ)) * deriv h r := by rw [Real.rpow_add hh_pos]
      _ = h r ^ (-α⁻¹) * (h r * deriv h r) := by rw [Real.rpow_one]; ring
      _ = (h r ^ (-α⁻¹) * h r ^ α⁻¹) * ((-1) * r) := by rw [hmul]; ring
      _ = h r ^ (-α⁻¹ + α⁻¹) * ((-1) * r) := by rw [← Real.rpow_add hh_pos]
      _ = (-1) * r := by simp

private lemma deriv_sq_eq_half_of_h_eq {f : ℝ → ℝ} {m r : ℝ} (hm : 0 < m)
    (hsp : deriv f r ^ 2 < 1)
    (hh : 1 / Real.sqrt (1 - deriv f r ^ 2) = m * Real.exp (-r ^ 2 / 2)) :
    deriv f r ^ 2 = 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
  have h1 : 0 < 1 - deriv f r ^ 2 := sub_pos.mpr hsp
  have hsq_eq := congrArg (· ^ 2) hh
  rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt h1)] at hsq_eq
  have hmul : (1 - deriv f r ^ 2) * (m * Real.exp (-r ^ 2 / 2)) ^ 2 = 1 := by
    rw [← hsq_eq, mul_inv_cancel₀ (ne_of_gt h1)]
  have hexp_prod : Real.exp (-r ^ 2 / 2) ^ 2 * Real.exp (r ^ 2) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have harg : (2 : ℕ) * (-r ^ 2 / 2) + r ^ 2 = 0 := by push_cast; ring
    rw [harg, Real.exp_zero]
  have h1m : 1 - deriv f r ^ 2 = m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
    calc 1 - deriv f r ^ 2 = ((1 - deriv f r ^ 2) * (m * Real.exp (-r ^ 2 / 2)) ^ 2) *
          (m⁻¹ ^ 2 * Real.exp (r ^ 2)) := by
          have : (m * Real.exp (-r ^ 2 / 2)) ^ 2 * (m⁻¹ ^ 2 * Real.exp (r ^ 2)) =
              (m * m⁻¹) ^ 2 * (Real.exp (-r ^ 2 / 2) ^ 2 * Real.exp (r ^ 2)) := by ring
          rw [mul_assoc, this, mul_inv_cancel₀ (ne_of_gt hm), hexp_prod]; ring
      _ = m⁻¹ ^ 2 * Real.exp (r ^ 2) := by rw [hmul, one_mul]
  linarith

private lemma deriv_sq_eq_gen_of_h_eq {α m r : ℝ} (hα2 : α ≠ 1 / 2) {f : ℝ → ℝ}
    (hsp : deriv f r ^ 2 < 1) (hQ : 0 < m - (2 * α - 1) / (2 * α) * r ^ 2)
    (hh : 1 / Real.sqrt (1 - deriv f r ^ 2) =
      (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (α / (2 * α - 1))) :
    deriv f r ^ 2 =
      1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
  have h1 : 0 < 1 - deriv f r ^ 2 := sub_pos.mpr hsp
  have h2α : 2 * α - 1 ≠ 0 := by intro h; apply hα2; linarith
  have h12α : 1 - 2 * α ≠ 0 := by intro h; apply hα2; linarith
  let Q := m - (2 * α - 1) / (2 * α) * r ^ 2
  have hsq_eq := congrArg (· ^ 2) hh
  rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt h1)] at hsq_eq
  have hrpow_prod : (Q ^ (α / (2 * α - 1))) ^ 2 * Q ^ (2 * α / (1 - 2 * α)) = 1 := by
    rw [← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul (le_of_lt hQ), ← Real.rpow_add hQ]
    have hexp : α / (2 * α - 1) * ((2 : ℕ) : ℝ) + 2 * α / (1 - 2 * α) = 0 := by
      push_cast
      rw [div_mul_eq_mul_div, div_add_div _ _ h2α h12α, div_eq_zero_iff]
      left; ring
    rw [hexp, Real.rpow_zero]
  have hmul : (1 - deriv f r ^ 2) * (Q ^ (α / (2 * α - 1))) ^ 2 = 1 := by
    rw [← hsq_eq, mul_inv_cancel₀ (ne_of_gt h1)]
  have h1m : 1 - deriv f r ^ 2 = Q ^ (2 * α / (1 - 2 * α)) := by
    calc 1 - deriv f r ^ 2 = ((1 - deriv f r ^ 2) * (Q ^ (α / (2 * α - 1))) ^ 2) *
          Q ^ (2 * α / (1 - 2 * α)) := by rw [mul_assoc, hrpow_prod, mul_one]
      _ = Q ^ (2 * α / (1 - 2 * α)) := by rw [hmul, one_mul]
  linarith

private lemma spacelike_timelikeAxis_deriv_sq_cases {α a b θ₁ θ₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1] (rotTimelikeAxisParam f) N
      (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂))) :
    (α = 1 / 2 →
      ∃ m > 1, b ≤ Real.sqrt (Real.log (m ^ 2)) ∧
        ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 = 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2)) ∧
    (0 < α ∧ α < 1 / 2 →
      ∃ m : ℝ,
        ((m < 0 ∧ Real.sqrt (2 * α / (2 * α - 1) * m) ≤ a ∧
            b ≤ Real.sqrt (2 * α / (1 - 2 * α) * (1 - m))) ∨
          (0 ≤ m ∧ m < 1 ∧ b ≤ Real.sqrt (2 * α / (1 - 2 * α) * (1 - m)))) ∧
        ∀ r ∈ Set.Ioo a b,
          deriv f r ^ 2 = 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ∧
    (α < 0 ∨ 1 / 2 < α →
      ∃ m > 1, b ≤ Real.sqrt (2 * α / (2 * α - 1) * (m - 1)) ∧
        ∀ r ∈ Set.Ioo a b,
          deriv f r ^ 2 = 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) := by
  obtain ⟨hpt, hh_diff, hh_ode⟩ :=
    timelikeAxis_spacelike_ode_of_translator hα ha hθ hf_diff hf'_diff htrans
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (a + b) / 2 := lt_of_le_of_lt ha hmid.1
  refine ⟨?_, ?_, ?_⟩
  · intro hα_half
    have hh_ode_half : ∀ r ∈ Set.Ioo a b,
        (1 / Real.sqrt (1 - deriv f r ^ 2)) ^ (-1 : ℝ) *
          deriv (fun t ↦ 1 / Real.sqrt (1 - deriv f t ^ 2)) r = (-1) * r := fun r hr ↦ by
      have h0 := hh_ode r hr; rwa [show (α - 1) / α = -1 by rw [hα_half]; norm_num] at h0
    obtain ⟨m, hm_pos, hm_eq⟩ :=
      solve_rpow_ode_half hab hh_diff (fun r hr ↦ (hpt r hr).2.2) hh_ode_half
    have hderiv_sq : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 = 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2) :=
      fun r hr ↦ deriv_sq_eq_half_of_h_eq hm_pos (hpt r hr).2.1
        (by simpa [neg_div] using hm_eq r hr)
    have hexp_lt : ∀ r ∈ Set.Ioo a b, Real.exp (r ^ 2) < m ^ 2 := by
      intro r hr
      have h0 : 0 < 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
        rw [← hderiv_sq r hr]; exact sq_pos_of_ne_zero (hpt r hr).1
      calc Real.exp (r ^ 2) = m ^ 2 * (m⁻¹ ^ 2 * Real.exp (r ^ 2)) := by
            field_simp [ne_of_gt hm_pos]
        _ < m ^ 2 * 1 := mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hm_pos)
        _ = m ^ 2 := mul_one _
    have hm_gt_one : 1 < m := by
      have h1 := lt_trans (Real.one_lt_exp_iff.mpr (sq_pos_of_pos hmid_pos)) (hexp_lt _ hmid)
      nlinarith
    exact ⟨m, hm_gt_one, upper_bound_of_Ioo_sq_lt ha hab
      (le_of_lt (Real.log_pos (by nlinarith))) fun r hr ↦
      (Real.lt_log_iff_exp_lt (sq_pos_of_pos hm_pos)).mpr (hexp_lt r hr), hderiv_sq⟩
  · rintro ⟨hα_pos, hα_half⟩
    obtain ⟨m, hm_sol⟩ :=
      solve_rpow_ode_ne_half hα (ne_of_lt hα_half) hab hh_diff (fun r hr ↦ (hpt r hr).2.2) hh_ode
    have hQ_pos : ∀ r ∈ Set.Ioo a b, 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
      have h0 := (hm_sol r hr).1; linarith
    have hderiv_sq : ∀ r ∈ Set.Ioo a b,
        deriv f r ^ 2 = 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
      fun r hr ↦ deriv_sq_eq_gen_of_h_eq (ne_of_lt hα_half) (hpt r hr).2.1 (hQ_pos r hr)
        (by convert (hm_sol r hr).2 using 2; ring)
    have hq_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) (by linarith)
    have hr2_ub : ∀ r ∈ Set.Ioo a b, r ^ 2 < 2 * α / (1 - 2 * α) * (1 - m) := by
      intro r hr
      have hpos_sq : 0 < deriv f r ^ 2 := sq_pos_of_ne_zero (hpt r hr).1
      rw [hderiv_sq r hr] at hpos_sq
      have hQ_lt : m - (2 * α - 1) / (2 * α) * r ^ 2 < 1 := by
        by_contra hge; push Not at hge
        have : (1 : ℝ) ≤ (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
          Real.one_le_rpow hge (le_of_lt hq_pos)
        linarith
      have h2 : (1 - 2 * α) / (2 * α) * r ^ 2 < 1 - m := by
        have : m - (2 * α - 1) / (2 * α) * r ^ 2 = m + (1 - 2 * α) / (2 * α) * r ^ 2 := by ring
        linarith
      calc r ^ 2 = (2 * α / (1 - 2 * α)) * ((1 - 2 * α) / (2 * α) * r ^ 2) := by
            field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
        _ < (2 * α / (1 - 2 * α)) * (1 - m) := mul_lt_mul_of_pos_left h2 hq_pos
    have hm_lt_one : m < 1 := by
      have h2 : 0 < 2 * α / (1 - 2 * α) * (1 - m) :=
        lt_trans (sq_pos_of_pos hmid_pos) (hr2_ub _ hmid)
      nlinarith
    have hb_le : b ≤ Real.sqrt (2 * α / (1 - 2 * α) * (1 - m)) :=
      upper_bound_of_Ioo_sq_lt ha hab (mul_nonneg (le_of_lt hq_pos) (by linarith)) hr2_ub
    refine ⟨m, ?_, hderiv_sq⟩
    by_cases hm_neg : m < 0
    · left; refine ⟨hm_neg, ?_, hb_le⟩
      by_contra hlt_a; push Not at hlt_a
      let r₁ := (a + min b (Real.sqrt (2 * α / (2 * α - 1) * m))) / 2
      have hmin_gt : a < min b (Real.sqrt (2 * α / (2 * α - 1) * m)) := lt_min hab hlt_a
      have hmin_b : min b (Real.sqrt (2 * α / (2 * α - 1) * m)) ≤ b := min_le_left _ _
      have hmin_sb : min b (Real.sqrt (2 * α / (2 * α - 1) * m)) ≤
          Real.sqrt (2 * α / (2 * α - 1) * m) := min_le_right _ _
      have hr₁ : r₁ ∈ Set.Ioo a b :=
        ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
      have hr₁_lt : r₁ < Real.sqrt (2 * α / (2 * α - 1) * m) := by dsimp [r₁]; linarith
      have h0 : 0 < 2 * α / (2 * α - 1) * m :=
        mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)) hm_neg
      have hr₁_sq : r₁ ^ 2 < 2 * α / (2 * α - 1) * m := by
        calc r₁ ^ 2 < Real.sqrt (2 * α / (2 * α - 1) * m) ^ 2 :=
              sq_lt_sq.mpr (by rw [abs_of_pos (lt_of_le_of_lt ha hr₁.1),
                abs_of_pos (Real.sqrt_pos.mpr h0)]; exact hr₁_lt)
          _ = 2 * α / (2 * α - 1) * m := Real.sq_sqrt (le_of_lt h0)
      have h1 := hQ_pos r₁ hr₁
      have h2 : -m < (1 - 2 * α) / (2 * α) * r₁ ^ 2 := by
        have : m - (2 * α - 1) / (2 * α) * r₁ ^ 2 = m + (1 - 2 * α) / (2 * α) * r₁ ^ 2 := by ring
        linarith
      have h3 : 2 * α / (2 * α - 1) * m < r₁ ^ 2 := by
        calc 2 * α / (2 * α - 1) * m = (2 * α / (1 - 2 * α)) * (-m) := by
              field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith,
                show 2 * α - 1 ≠ 0 by linarith]; ring
          _ < (2 * α / (1 - 2 * α)) * ((1 - 2 * α) / (2 * α) * r₁ ^ 2) :=
              mul_lt_mul_of_pos_left h2 hq_pos
          _ = r₁ ^ 2 := by field_simp [ne_of_gt hα_pos, show 1 - 2 * α ≠ 0 by linarith]
      linarith
    · push Not at hm_neg; exact Or.inr ⟨hm_neg, hm_lt_one, hb_le⟩
  · intro hα_out
    have hα2 : α ≠ 1 / 2 := by rcases hα_out with h | h <;> linarith
    have h2α : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
    obtain ⟨m, hm_sol⟩ :=
      solve_rpow_ode_ne_half hα hα2 hab hh_diff (fun r hr ↦ (hpt r hr).2.2) hh_ode
    have hQ_pos : ∀ r ∈ Set.Ioo a b, 0 < m - (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
      have h0 := (hm_sol r hr).1; linarith
    have hderiv_sq : ∀ r ∈ Set.Ioo a b,
        deriv f r ^ 2 = 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
      fun r hr ↦ deriv_sq_eq_gen_of_h_eq hα2 (hpt r hr).2.1 (hQ_pos r hr)
        (by convert (hm_sol r hr).2 using 2; ring)
    have hq_neg : 2 * α / (1 - 2 * α) < 0 := by
      rcases hα_out with h | h
      · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    have hc_pos : 0 < (2 * α - 1) / (2 * α) := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    have hcoeff_pos : 0 < 2 * α / (2 * α - 1) := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    have hQ_gt_one : ∀ r ∈ Set.Ioo a b, 1 < m - (2 * α - 1) / (2 * α) * r ^ 2 := by
      intro r hr
      have hpos_sq : 0 < deriv f r ^ 2 := sq_pos_of_ne_zero (hpt r hr).1
      rw [hderiv_sq r hr] at hpos_sq
      by_contra hle; push Not at hle
      have : (1 : ℝ) ≤ (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hQ_pos r hr) hle (le_of_lt hq_neg)
      linarith
    have hr2_ub : ∀ r ∈ Set.Ioo a b, r ^ 2 < 2 * α / (2 * α - 1) * (m - 1) := by
      intro r hr
      have h1 := hQ_gt_one r hr
      calc r ^ 2 = (2 * α / (2 * α - 1)) * ((2 * α - 1) / (2 * α) * r ^ 2) := by
            field_simp [hα, h2α]
        _ < (2 * α / (2 * α - 1)) * (m - 1) := mul_lt_mul_of_pos_left (by linarith) hcoeff_pos
    have hm_gt_one : 1 < m := by
      have h1 := hQ_gt_one _ hmid
      have h2 := mul_pos hc_pos (sq_pos_of_pos hmid_pos)
      linarith
    exact ⟨m, hm_gt_one,
      upper_bound_of_Ioo_sq_lt ha hab (mul_nonneg (le_of_lt hcoeff_pos) (by linarith)) hr2_ub,
      hderiv_sq⟩

private lemma integrate_of_deriv_sq_eq {a b : ℝ} (hab : a < b) {f φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_cont : ContinuousOn (deriv f) (Set.Ioo a b))
    (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hφ_nonneg : ∀ r ∈ Set.Ioo a b, 0 ≤ φ r)
    (hsq : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 = φ r ^ 2 ∧ 0 < φ r ^ 2) :
    ∃ c₀ : ℝ,
      (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in ((a + b) / 2)..r, φ t) ∨
      (∀ r ∈ Set.Ioo a b, f r = c₀ - ∫ t in ((a + b) / 2)..r, φ t) := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases eq_pos_or_neg_sqrt_of_sq_eq hf'_cont hsq with hpos | hneg
  · obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hmid hf_diff hφ_cont
      fun r hr ↦ by rw [hpos r hr, Real.sqrt_sq (hφ_nonneg r hr)]
    exact ⟨c₀, Or.inl hc₀⟩
  · have hneg_cont : ContinuousOn (fun t ↦ -φ t) (Set.Ioo a b) :=
      continuous_neg.comp_continuousOn hφ_cont
    obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hmid hf_diff hneg_cont
      fun r hr ↦ by rw [hneg r hr, Real.sqrt_sq (hφ_nonneg r hr)]
    refine ⟨c₀, Or.inr fun r hr ↦ ?_⟩
    rw [hc₀ r hr, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- **Theorem 3.2 (, necessity)**: Every spacelike rotational `K^α`-translator
with timelike rotation axis `ℝ e₃` (`α ≠ 0`, `0 ≤ a < b`, `θ₁ < θ₂`) has generating curve
`f(r) = c₀ ± ∫_{(a+b)/2}^r φ(t) dt` given by `timelikeAxisSpacelikeProfileHalf` (for `α = 1/2`)
or `timelikeAxisSpacelikeProfileGen` (for `α ≠ 1/2`), with `(a, b)` contained in the stated
maximal domain. -/
theorem spacelike_timelikeAxis_classification {α a b θ₁ θ₂ : ℝ} (hα : α ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htrans : IsSpacelikeKAlphaTranslatorOn α ![0, 0, 1] (rotTimelikeAxisParam f) N
      (rectDom2 (Set.Ioo a b) (Set.Ioo θ₁ θ₂))) :
    (α = 1 / 2 →
      ∃ m > 1, b ≤ Real.sqrt (Real.log (m ^ 2)) ∧
        ∃ c₀ : ℝ,
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileHalf m t) ∨
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileHalf m t)) ∧
    (0 < α ∧ α < 1 / 2 →
      ∃ m : ℝ,
        ((m < 0 ∧ Real.sqrt (2 * α / (2 * α - 1) * m) ≤ a ∧
            b ≤ Real.sqrt (2 * α / (1 - 2 * α) * (1 - m))) ∨
          (0 ≤ m ∧ m < 1 ∧ b ≤ Real.sqrt (2 * α / (1 - 2 * α) * (1 - m)))) ∧
        ∃ c₀ : ℝ,
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileGen α m t) ∨
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileGen α m t)) ∧
    (α < 0 ∨ 1 / 2 < α →
      ∃ m > 1, b ≤ Real.sqrt (2 * α / (2 * α - 1) * (m - 1)) ∧
        ∃ c₀ : ℝ,
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ + ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileGen α m t) ∨
          (∀ r ∈ Set.Ioo a b,
            f r = c₀ - ∫ t in ((a + b) / 2)..r, timelikeAxisSpacelikeProfileGen α m t)) := by
  obtain ⟨hpt, _, _⟩ := timelikeAxis_spacelike_ode_of_translator hα ha hθ hf_diff hf'_diff htrans
  obtain ⟨hc1, hc2, hc3⟩ :=
    spacelike_timelikeAxis_deriv_sq_cases hα ha hab hθ hf_diff hf'_diff htrans
  have hcont_f' : ContinuousOn (deriv f) (Set.Ioo a b) := hf'_diff.continuousOn
  refine ⟨?_, ?_, ?_⟩
  · intro hα_half
    obtain ⟨m, hm1, hb, hderiv_sq⟩ := hc1 hα_half
    refine ⟨m, hm1, hb, integrate_of_deriv_sq_eq hab hf_diff hcont_f'
      (by unfold timelikeAxisSpacelikeProfileHalf; fun_prop)
      (fun _ _ ↦ Real.sqrt_nonneg _) fun r hr ↦ ?_⟩
    have hp : 0 < 1 - m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
      rw [← hderiv_sq r hr]; exact sq_pos_of_ne_zero (hpt r hr).1
    rw [timelikeAxisSpacelikeProfileHalf, Real.sq_sqrt (le_of_lt hp)]
    exact ⟨hderiv_sq r hr, hp⟩
  · intro hα_mid
    obtain ⟨m, hdom, hderiv_sq⟩ := hc2 hα_mid
    have hq_pos : 0 < 2 * α / (1 - 2 * α) :=
      div_pos (by linarith [hα_mid.1]) (by linarith [hα_mid.2])
    refine ⟨m, hdom, integrate_of_deriv_sq_eq hab hf_diff hcont_f'
      (ContinuousOn.sqrt (continuousOn_const.sub
        (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (le_of_lt hq_pos))))
      (fun _ _ ↦ Real.sqrt_nonneg _) fun r hr ↦ ?_⟩
    have hp : 0 < 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
      rw [← hderiv_sq r hr]; exact sq_pos_of_ne_zero (hpt r hr).1
    rw [timelikeAxisSpacelikeProfileGen, Real.sq_sqrt (le_of_lt hp)]
    exact ⟨hderiv_sq r hr, hp⟩
  · intro hα_out
    obtain ⟨m, hm1, hb, hderiv_sq⟩ := hc3 hα_out
    have hsq_prof : ∀ r ∈ Set.Ioo a b,
        deriv f r ^ 2 = timelikeAxisSpacelikeProfileGen α m r ^ 2 ∧
          0 < timelikeAxisSpacelikeProfileGen α m r ^ 2 := fun r hr ↦ by
      have hp : 0 < 1 - (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
        rw [← hderiv_sq r hr]; exact sq_pos_of_ne_zero (hpt r hr).1
      rw [timelikeAxisSpacelikeProfileGen, Real.sq_sqrt (le_of_lt hp)]
      exact ⟨hderiv_sq r hr, hp⟩
    have hcoeff_pos : 0 < (2 * α - 1) / (2 * α) := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    have hinv_pos : 0 < 2 * α / (2 * α - 1) := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    have h2α_ne : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
    refine ⟨m, hm1, hb, integrate_of_deriv_sq_eq hab hf_diff hcont_f' ?_
      (fun _ _ ↦ Real.sqrt_nonneg _) hsq_prof⟩
    unfold timelikeAxisSpacelikeProfileGen
    refine ContinuousOn.sqrt (continuousOn_const.sub
      (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (ne_of_gt ?_)))
    have hr_lt : r < Real.sqrt (2 * α / (2 * α - 1) * (m - 1)) := lt_of_lt_of_le hr.2 hb
    have hr_sq : r ^ 2 < 2 * α / (2 * α - 1) * (m - 1) := by
      calc r ^ 2 < Real.sqrt (2 * α / (2 * α - 1) * (m - 1)) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos (lt_of_le_of_lt ha hr.1),
              abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr_lt)
        _ = 2 * α / (2 * α - 1) * (m - 1) :=
            Real.sq_sqrt (mul_nonneg (le_of_lt hinv_pos) (by linarith))
    have hmul : (2 * α - 1) / (2 * α) * r ^ 2 < m - 1 := by
      calc (2 * α - 1) / (2 * α) * r ^ 2
          < (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * (m - 1)) :=
            mul_lt_mul_of_pos_left hr_sq hcoeff_pos
        _ = m - 1 := by field_simp [hα, h2α_ne]
    linarith

end Papers.arxiv_2202_06131
