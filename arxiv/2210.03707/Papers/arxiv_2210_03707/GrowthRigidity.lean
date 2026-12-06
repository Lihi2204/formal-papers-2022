module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Man Shun Ma, Yuan Shyong Ooi, Juncheol
   Pyo, "Rigidity results for mean curvature flow graphical translators moving in non-graphical
   direction", arXiv:2210.03707, https://arxiv.org/abs/2210.03707, DOI:
   https://doi.org/10.1090/proc/16546. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
public import PaperLib.Geometry.TranslatingSoliton.ParabolicEstimates
public import Papers.arxiv_2210_03707.Preliminaries

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Section 5: Graphical Translators with Sub-Square-Root Height or Slow Gradient Growth

Complete formalization of Section 5 of Ma–Ooi–Pyo
(`arXiv:2210.03707`), all inside `namespace Papers.arxiv_2210_03707`:

1. **Horizontal translator rigidity under directional `O(√|⟨q, T'⟩|)` height growth**:
   - `theorem_1_3_horizontal_subroot_growth_rigidity` (,
     `main.tex:112-118, 280-286`): if `T ⊥ e_{n+1}` and `u : ℝⁿ → ℝ` is an entire graphical
     translator with velocity `T` satisfying `|u(q)| ≤ C₁ + C₂ √|⟨q, T'⟩|` for all `q ∈ ℝⁿ`
     (`C₁, C₂ > 0`), then `u` is constant (`Σ` is a stationary horizontal hyperplane).
   - `theorem_1_3_horizontal_subroot_growth_rigidity_ambient`: ambient inner-product formulation
     using `⟪graphSplitCLE n (q, 0), T⟫_ℝ`.
2. **Non-vertical translator rigidity under `|Du(x)| = o(|x|^{1/4})` slow gradient growth**:
   - `theorem_1_4_slow_gradient_growth_rigidity_eps` and
     `theorem_1_4_slow_gradient_growth_rigidity` (,
     `main.tex:121-127, 329-335`): if `u : ℝⁿ → ℝ` is an entire graphical translator with
     non-vertical unit velocity `T` and `∇ u =o[cobounded ℝⁿ] (fun x ↦ ‖x‖ ^ (1/4))`, then `u` is
     an affine hyperplane parallel to `T` (along with the general unit-velocity extension
     `slow_gradient_growth_rigidity_any_direction`).
3. **Joint non-vacuity witnesses**:
   - `section_5_theorem_1_3_joint_witness`: concrete constant horizontal hyperplane `u(x) = 3` in
     `ℝ^{n+1}` (`n ≥ 1`) moving horizontally along `e₁`, satisfying all hypotheses of Theorem 1.3.
   - `section_5_theorem_1_4_joint_witness`: concrete non-horizontal tilted hyperplane `u(x) = x₀`
     in `ℝ³` moving along `(e₁ + e₃) / √2`, satisfying all hypotheses of Theorem 1.4.

## Source correspondence
- `main.tex` (`arXiv:2210.03707`):
  - Theorem 1.3 / 5.1 (, `main.tex:112-118, 280-324`):
    `theorem_1_3_horizontal_subroot_growth_rigidity`,
    `theorem_1_3_horizontal_subroot_growth_rigidity_ambient`.
  - Theorem 1.4 / 5.3 (, `main.tex:121-127, 329-358`):
    `theorem_1_4_slow_gradient_growth_rigidity`,
    `theorem_1_4_slow_gradient_growth_rigidity_eps`,
    `slow_gradient_growth_rigidity_any_direction`.

## Formalization Notes
None.
-/

public section

open Asymptotics Bornology Filter Function InnerProductSpace Metric Set TauCeti TopologicalSpace
  Topology TranslatingSoliton
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2210_03707

/-! ### Part 1: Theorem 1.3 / 5.1 (sub-square-root directional height growth) -/

section SubRootHeightRigidity

private lemma isConst_of_isAffineGraphFun_of_subroot_growth {n : ℕ}
    {T' : EuclideanSpace ℝ (Fin n)} (hT'_le : ‖T'‖ ≤ 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (haff : IsAffineGraphFun u)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hgrowth : ∀ q : EuclideanSpace ℝ (Fin n),
      |u q| ≤ C₁ + C₂ * Real.sqrt |⟪q, T'⟫_ℝ|) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c := by
  rcases isAffineGraphFun_iff.mp haff with ⟨a, v, hu_eq⟩
  refine ⟨a, fun x ↦ ?_⟩
  suffices hv : v = 0 by simp [hu_eq x, hv]
  by_contra hv_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let A : ℝ := ‖v‖ ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos hv_pos
  let B : ℝ := C₂ * Real.sqrt ‖v‖
  have hB_nonneg : 0 ≤ B := by positivity
  let D : ℝ := |a| + C₁ + 1
  have hD_pos : 0 < D := by positivity
  let t : ℝ := (B + D) / A + 1
  have ht_gt_one : 1 < t := by
    have : 0 < (B + D) / A := div_pos (add_pos_of_nonneg_of_pos hB_nonneg hD_pos) hA_pos
    dsimp [t]; linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
  let s : ℝ := t ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos ht_pos
  have hbound := hgrowth (s • v)
  rw [hu_eq (s • v), real_inner_smul_right, real_inner_self_eq_norm_sq] at hbound
  have hinner_le : |⟪s • v, T'⟫_ℝ| ≤ s * ‖v‖ := by
    rw [real_inner_smul_left, abs_mul, abs_of_pos hs_pos]
    have hcs : |⟪v, T'⟫_ℝ| ≤ ‖v‖ * ‖T'‖ := abs_real_inner_le_norm v T'
    have h1 : ‖v‖ * ‖T'‖ ≤ ‖v‖ * 1 :=
      mul_le_mul_of_nonneg_left hT'_le (norm_nonneg v)
    nlinarith [hs_pos]
  have hsqrt_le : Real.sqrt |⟪s • v, T'⟫_ℝ| ≤ t * Real.sqrt ‖v‖ := by
    calc Real.sqrt |⟪s • v, T'⟫_ℝ|
        ≤ Real.sqrt (s * ‖v‖) := Real.sqrt_le_sqrt hinner_le
      _ = Real.sqrt (t ^ 2) * Real.sqrt ‖v‖ := Real.sqrt_mul (sq_nonneg t) ‖v‖
      _ = t * Real.sqrt ‖v‖ := by rw [Real.sqrt_sq ht_pos.le]
  have hrhs_le : C₁ + C₂ * Real.sqrt |⟪s • v, T'⟫_ℝ| ≤ C₁ + B * t := by
    have hmul : C₂ * Real.sqrt |⟪s • v, T'⟫_ℝ| ≤ C₂ * (t * Real.sqrt ‖v‖) :=
      mul_le_mul_of_nonneg_left hsqrt_le hC₂.le
    dsimp [B]; linarith
  have hlhs_ge : s * A - |a| ≤ |a + s * ‖v‖ ^ 2| := by
    have htri : |s * ‖v‖ ^ 2| ≤ |a + s * ‖v‖ ^ 2| + |-a| := by
      have heq : s * ‖v‖ ^ 2 = (a + s * ‖v‖ ^ 2) + (-a) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    rw [abs_of_pos (mul_pos hs_pos hA_pos), abs_neg] at htri
    dsimp [A]; linarith
  have hcomb : t ^ 2 * A ≤ t * B + (|a| + C₁) := by
    dsimp [s] at hlhs_ge
    linarith [hbound, hrhs_le, hlhs_ge]
  have htA : B + D < t * A := by
    have h1 : ((B + D) / A + 1) * A = B + D + A := by
      rw [add_mul, div_mul_cancel₀ _ hA_pos.ne', one_mul]
    dsimp [t]; linarith [hA_pos]
  have ht2A : t * (B + D) < t ^ 2 * A := by
    have hmul := mul_lt_mul_of_pos_left htA ht_pos
    linarith [show t * (t * A) = t ^ 2 * A by ring]
  have htD : D < t * D := by nlinarith [ht_gt_one, hD_pos]
  dsimp [D] at htD ht2A
  linarith

/-- **Theorem 1.3 / Theorem 5.1** (, `main.tex:112-118, 280-286`):
let `T ∈ ℝ^{n+1}` be orthogonal to `e_{n+1}` and let `u : ℝⁿ → ℝ` define an entire graphical
translating soliton with velocity `T`. If there exist `C₁, C₂ > 0` such that
`|u(q)| ≤ C₁ + C₂ √|⟪q, horizontalProj T⟫_ℝ|` for all `q ∈ ℝⁿ`, then `u` is constant (`Σ` is a
stationary horizontal hyperplane). -/
theorem theorem_1_3_horizontal_subroot_growth_rigidity {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))}
    (hT_perp : ⟪T, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hgrowth : ∀ q : EuclideanSpace ℝ (Fin n),
      |u q| ≤ C₁ + C₂ * Real.sqrt |⟪q, horizontalProj T⟫_ℝ|) :
    (∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c) ∧
      IsAffineGraphFun u ∧
      ∀ t : ℝ, translatorMCFFlow T u t = u := by
  rcases isEntireGraphicalTranslator_iff.mp hu with ⟨hT_norm, _, _⟩
  have hT_last : T (Fin.last n) = 0 := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hT_perp
    exact hT_perp
  let T' : EuclideanSpace ℝ (Fin n) := horizontalProj T
  have hT'_norm : ‖T'‖ = 1 := by
    have hsq := norm_sq_eq_norm_sq_horizontalProj_add_sq_last T
    rw [hT_norm, hT_last, one_pow, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [norm_nonneg T']
  obtain ⟨CES, hCES_pos, hES⟩ := evans_spruck_graphical_mcf_gradient_estimate n
  let w := translatorMCFFlow T u
  let K₀ : ℝ := C₁ + C₂ * Real.sqrt 3
  have hK₀_pos : 0 < K₀ := by positivity
  let B₀ : ℝ := CES * (1 + K₀ / 1) * Real.exp (CES * K₀ ^ 2 * ((1 : ℝ)⁻¹ ^ 2 + (1 : ℝ)⁻¹))
  let B₁ : ℝ := CES * (1 + K₀) * Real.exp (CES * (2 * K₀ ^ 2))
  have hgrad_bdd : ∀ q : EuclideanSpace ℝ (Fin n), ‖∇ u q‖ ≤ max B₀ B₁ := fun q ↦ by
    let L : ℝ := |⟪q, T'⟫_ℝ|
    have hw_zero : ∇ (w 0) q = ∇ u q := by
      dsimp [w]
      rw [translatorMCFFlow_zero]
    by_cases hL : L ≤ 1
    · refine le_trans ?_ (le_max_left B₀ B₁)
      rw [← hw_zero]
      have hmcf := isGraphicalMCFOn_translatorMCFFlow hu
        (Set.Icc (0 - 1) 0) (Metric.closedBall q 1)
      refine hES q 0 1 1 K₀ zero_lt_one zero_lt_one hK₀_pos.le w hmcf fun t ht x hx ↦ ?_
      dsimp [w]
      rw [translatorMCFFlow_apply, hT_last, mul_zero, add_zero]
      have hx_dist : ‖x - q‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hin_le : |⟪x - t • T', T'⟫_ℝ| ≤ 3 := by
        have hdecomp : ⟪x - t • T', T'⟫_ℝ =
            ⟪q, T'⟫_ℝ + ⟪x - q, T'⟫_ℝ - t * ⟪T', T'⟫_ℝ := by
          have h1 : x - t • T' = (q + (x - q)) - t • T' := by abel
          rw [h1, inner_sub_left, inner_add_left, real_inner_smul_left]
        rw [hdecomp, real_inner_self_eq_norm_sq, hT'_norm, one_pow, mul_one]
        have hcs : |⟪x - q, T'⟫_ℝ| ≤ 1 := by
          calc |⟪x - q, T'⟫_ℝ| ≤ ‖x - q‖ * ‖T'‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul hx_dist hT'_norm.le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have htri1 := abs_sub (⟪q, T'⟫_ℝ + ⟪x - q, T'⟫_ℝ) t
        have htri2 := abs_add_le ⟪q, T'⟫_ℝ ⟪x - q, T'⟫_ℝ
        dsimp [L] at hL
        linarith
      calc |u (x - t • T')|
          ≤ C₁ + C₂ * Real.sqrt |⟪x - t • T', T'⟫_ℝ| := hgrowth _
        _ ≤ C₁ + C₂ * Real.sqrt 3 := by gcongr
    · push Not at hL
      have hL_pos : 0 < L := zero_lt_one.trans hL
      refine le_trans ?_ (le_max_right B₀ B₁)
      let ML : ℝ := C₁ + C₂ * Real.sqrt (3 * L)
      have hML_nonneg : 0 ≤ ML := by positivity
      have hmcf := isGraphicalMCFOn_translatorMCFFlow hu
        (Set.Icc (0 - L) 0) (Metric.closedBall q L)
      have hraw : ‖∇ u q‖ ≤
          CES * (1 + ML / L) * Real.exp (CES * ML ^ 2 * (L⁻¹ ^ 2 + L⁻¹)) := by
        rw [← hw_zero]
        refine hES q 0 L L ML hL_pos hL_pos hML_nonneg w hmcf fun t ht x hx ↦ ?_
        dsimp [w]
        rw [translatorMCFFlow_apply, hT_last, mul_zero, add_zero]
        have hx_dist : ‖x - q‖ ≤ L := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
        have ht_abs : |t| ≤ L := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hL_pos]⟩
        have hin_le : |⟪x - t • T', T'⟫_ℝ| ≤ 3 * L := by
          have hdecomp : ⟪x - t • T', T'⟫_ℝ =
              ⟪q, T'⟫_ℝ + ⟪x - q, T'⟫_ℝ - t * ⟪T', T'⟫_ℝ := by
            have h1 : x - t • T' = (q + (x - q)) - t • T' := by abel
            rw [h1, inner_sub_left, inner_add_left, real_inner_smul_left]
          rw [hdecomp, real_inner_self_eq_norm_sq, hT'_norm, one_pow, mul_one]
          have hcs : |⟪x - q, T'⟫_ℝ| ≤ L := by
            calc |⟪x - q, T'⟫_ℝ| ≤ ‖x - q‖ * ‖T'‖ := abs_real_inner_le_norm _ _
              _ = ‖x - q‖ := by rw [hT'_norm, mul_one]
              _ ≤ L := hx_dist
          have htri1 := abs_sub (⟪q, T'⟫_ℝ + ⟪x - q, T'⟫_ℝ) t
          have htri2 := abs_add_le ⟪q, T'⟫_ℝ ⟪x - q, T'⟫_ℝ
          dsimp [L] at *
          linarith
        calc |u (x - t • T')|
            ≤ C₁ + C₂ * Real.sqrt |⟪x - t • T', T'⟫_ℝ| := hgrowth _
          _ ≤ C₁ + C₂ * Real.sqrt (3 * L) := by gcongr
      have hsqrtL_ge_one : 1 ≤ Real.sqrt L := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL.le
      have hsqrtL_le_L : Real.sqrt L ≤ L := by
        rw [Real.sqrt_le_left hL_pos.le]
        nlinarith [hL]
      have hML_le : ML ≤ K₀ * Real.sqrt L := by
        dsimp [ML, K₀]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) L, add_mul]
        have hC1 : C₁ ≤ C₁ * Real.sqrt L := le_mul_of_one_le_right hC₁.le hsqrtL_ge_one
        linarith
      have hdiv_le : ML / L ≤ K₀ := by
        rw [div_le_iff₀ hL_pos]
        calc ML ≤ K₀ * Real.sqrt L := hML_le
          _ ≤ K₀ * L := mul_le_mul_of_nonneg_left hsqrtL_le_L hK₀_pos.le
      have hexp_arg_le : ML ^ 2 * (L⁻¹ ^ 2 + L⁻¹) ≤ 2 * K₀ ^ 2 := by
        have hML_sq : ML ^ 2 ≤ K₀ ^ 2 * L := by
          have hsq := pow_le_pow_left₀ hML_nonneg hML_le 2
          rwa [mul_pow, Real.sq_sqrt hL_pos.le] at hsq
        have hinv_le : L⁻¹ ^ 2 ≤ L⁻¹ := by
          rw [sq]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hL_pos.le) (inv_le_one_of_one_le₀ hL.le)
        calc ML ^ 2 * (L⁻¹ ^ 2 + L⁻¹)
            ≤ (K₀ ^ 2 * L) * (L⁻¹ + L⁻¹) :=
              mul_le_mul hML_sq (by linarith) (by positivity) (by positivity)
          _ = 2 * K₀ ^ 2 := by field_simp [hL_pos.ne']; ring
      have hexp_le : Real.exp (CES * ML ^ 2 * (L⁻¹ ^ 2 + L⁻¹)) ≤
          Real.exp (CES * (2 * K₀ ^ 2)) := by
        rw [mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_arg_le hCES_pos.le)
      refine hraw.trans ?_
      dsimp [B₁]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hdiv_le]) hCES_pos.le)
        hexp_le (Real.exp_pos _).le (by positivity)
  have haff : IsAffineGraphFun u :=
    isAffineGraphFun_of_entire_bounded_gradient_translator hu ⟨max B₀ B₁, hgrad_bdd⟩
  obtain ⟨c, hc⟩ := isConst_of_isAffineGraphFun_of_subroot_growth hT'_norm.le haff hC₁ hC₂ hgrowth
  refine ⟨⟨c, hc⟩, haff, fun t ↦ ?_⟩
  ext x
  rw [translatorMCFFlow_apply, hT_last, mul_zero, add_zero, hc _, hc x]

/-- Ambient inner-product formulation of **Theorem 1.3 / Theorem 5.1**, writing the directional
coordinate as `⟪graphSplitCLE n (q, 0), T⟫_ℝ`. -/
theorem theorem_1_3_horizontal_subroot_growth_rigidity_ambient {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))}
    (hT_perp : ⟪T, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hgrowth : ∀ q : EuclideanSpace ℝ (Fin n),
      |u q| ≤ C₁ + C₂ * Real.sqrt |⟪graphSplitCLE n (q, 0), T⟫_ℝ|) :
    (∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c) ∧
      IsAffineGraphFun u ∧
      ∀ t : ℝ, translatorMCFFlow T u t = u := by
  refine theorem_1_3_horizontal_subroot_growth_rigidity hT_perp hu hC₁ hC₂ fun q ↦ ?_
  have hin : ⟪graphSplitCLE n (q, 0), T⟫_ℝ = ⟪q, horizontalProj T⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
    simp
  rw [← hin]
  exact hgrowth q

end SubRootHeightRigidity

/-! ### Part 2: Theorem 1.4 / 5.3 (slow gradient growth `|Du(x)| = o(|x|^{1/4})`) -/

section SlowGradientGrowthRigidity

/-- Explicit `ε`-`R₀` slow-gradient-growth rigidity for arbitrary unit translating velocity `T`:
if `u : ℝⁿ → ℝ` is an entire graphical translator with velocity `T` such that for every `ε > 0`
there exists `R₀` with `‖∇ u x‖ ≤ ε * ‖x‖ ^ (1/4)` whenever `R₀ ≤ ‖x‖`, then `u` is affine and its
graph hyperplane is parallel to `T`. -/
theorem slow_gradient_growth_rigidity_any_direction_eps {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖x‖ → ‖∇ u x‖ ≤ ε * ‖x‖ ^ ((1 : ℝ) / 4)) :
    IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
  rcases isEntireGraphicalTranslator_iff.mp hu with ⟨hT_norm, hu_cd, _⟩
  obtain ⟨CEH, hCEH_pos, hEH⟩ := ecker_huisken_graphical_mcf_curvature_estimate n
  have haff : IsAffineGraphFun u := by
    refine isAffineGraphFun_of_graphSecondFFNormSq_eq_zero (hu_cd.of_le (by simp)) fun y₀ ↦ ?_
    have hA_nonneg : 0 ≤ graphSecondFFNormSq u y₀ :=
      graphSecondFFNormSq_nonneg (hu_cd.contDiffAt.of_le (by simp))
    by_contra hne
    have hA_pos : 0 < graphSecondFFNormSq u y₀ := lt_of_le_of_ne hA_nonneg (Ne.symm hne)
    let A₀ : ℝ := graphSecondFFNormSq u y₀
    let ε : ℝ := min 1 (A₀ / (64 * CEH + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hA_pos (by positivity))
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε4_le : ε ^ 4 ≤ A₀ / (64 * CEH + 1) := by
      have h1 : ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le_one (by decide)
      rw [pow_one] at h1
      exact h1.trans (min_le_right _ _)
    obtain ⟨R₀_raw, hR₀_raw⟩ := hgrowth ε hε_pos
    let R₀ : ℝ := max 1 R₀_raw
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hgrad_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖∇ u z‖ ^ 2) := by
      have hga_cont : Continuous (graphAreaElement u) :=
        (contDiff_iff_contDiffAt.mpr fun z ↦
          contDiffAt_graphAreaElement (k := 1)
            (by simpa using (hu_cd.of_le (by simp) : ContDiff ℝ 2 u).contDiffAt)).continuous
      have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖∇ u z‖ ^ 2) =
          fun z ↦ (graphAreaElement u z) ^ 2 - 1 := by
        ext z
        rw [graphAreaElement_apply, Real.sq_sqrt (by positivity), add_sub_cancel_left]
      rw [heq]
      exact (hga_cont.pow 2).sub continuous_const
    have hB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR₀_pos.le⟩
    obtain ⟨z_max, -, hz_max⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).exists_isMaxOn hB_ne
        hgrad_cont.continuousOn
    let M₁ : ℝ := ‖∇ u z_max‖ ^ 2
    have hM₁_nonneg : 0 ≤ M₁ := sq_nonneg _
    let K₁ : ℝ := 1 + M₁
    have hK₁_ge_one : 1 ≤ K₁ := by dsimp [K₁]; linarith
    have h1_add_grad_sq (z : EuclideanSpace ℝ (Fin n)) :
        1 + ‖∇ u z‖ ^ 2 ≤ K₁ + ε ^ 2 * Real.sqrt ‖z‖ := by
      by_cases hz : ‖z‖ ≤ R₀
      · have hmem : z ∈ Metric.closedBall 0 R₀ := by
          rwa [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖∇ u z‖ ^ 2 ≤ M₁ := hz_max hmem
        have : 0 ≤ ε ^ 2 * Real.sqrt ‖z‖ := by positivity
        dsimp [K₁]; linarith
      · push Not at hz
        have hbound := hR₀_raw z ((le_max_right 1 R₀_raw).trans hz.le)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        have hrpow_sq : (‖z‖ ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ‖z‖ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg z),
            show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        rw [mul_pow, hrpow_sq] at hsq
        dsimp [K₁]; linarith [hM₁_nonneg]
    let R : ℝ := max (max 1 (‖y₀‖ + 1)) (16 * CEH * K₁ ^ 2 / A₀ + 1)
    have hR_ge_one : 1 ≤ R :=
      le_trans (le_max_left 1 (‖y₀‖ + 1)) (le_max_left _ _)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
    have hy₀_le_R : ‖y₀‖ ≤ R := by
      have h1 : ‖y₀‖ + 1 ≤ max 1 (‖y₀‖ + 1) := le_max_right _ _
      have h2 : max 1 (‖y₀‖ + 1) ≤ R := le_max_left _ _
      linarith
    have hR_gt_bound : 16 * CEH * K₁ ^ 2 / A₀ < R := by
      have h2 : 16 * CEH * K₁ ^ 2 / A₀ + 1 ≤ R := le_max_right _ _
      linarith
    let y : EuclideanSpace ℝ (Fin n) := y₀ + R ^ 2 • horizontalProj T
    let VR : ℝ := Real.sqrt (K₁ + 2 * ε ^ 2 * R)
    have hVR_ge_one : 1 ≤ VR := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [hK₁_ge_one, (by positivity : 0 ≤ 2 * ε ^ 2 * R)])
    let w := translatorMCFFlow T u
    have hmcf := isGraphicalMCFOn_translatorMCFFlow hu
      (Set.Icc 0 (0 + R ^ 2)) (Metric.closedBall y R)
    have harea_le : ∀ t ∈ Set.Icc (0 : ℝ) (0 + R ^ 2),
        ∀ x ∈ Metric.closedBall y R, graphAreaElement (w t) x ≤ VR := fun t ht x hx ↦ by
      dsimp [w]
      rw [graphAreaElement_translatorMCFFlow]
      let z := x - t • horizontalProj T
      have hdecomp : z = (x - y) + y₀ + (R ^ 2 - t) • horizontalProj T := by
        dsimp [z, y]; rw [sub_smul]; abel
      have hx_le : ‖x - y‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
      have ht_nonneg : 0 ≤ R ^ 2 - t := by linarith [ht.2]
      have ht_le : R ^ 2 - t ≤ R ^ 2 := by linarith [ht.1]
      have hT'_le : ‖horizontalProj T‖ ≤ 1 := by
        calc ‖horizontalProj T‖ ≤ ‖T‖ := norm_horizontalProj_le T
          _ = 1 := hT_norm
      have hz_norm : ‖z‖ ≤ (2 * R) ^ 2 := by
        have h1 : ‖z‖ ≤ ‖(x - y) + y₀‖ + ‖(R ^ 2 - t) • horizontalProj T‖ := by
          rw [hdecomp]; exact norm_add_le _ _
        have h2 : ‖(x - y) + y₀‖ ≤ R + R := (norm_add_le _ _).trans (add_le_add hx_le hy₀_le_R)
        have h3 : ‖(R ^ 2 - t) • horizontalProj T‖ ≤ R ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
          calc (R ^ 2 - t) * ‖horizontalProj T‖
              ≤ (R ^ 2 - t) * 1 := mul_le_mul_of_nonneg_left hT'_le ht_nonneg
            _ = R ^ 2 - t := mul_one _
            _ ≤ R ^ 2 := ht_le
        nlinarith [hR_ge_one]
      have hsqrt_z : Real.sqrt ‖z‖ ≤ 2 * R := by
        calc Real.sqrt ‖z‖ ≤ Real.sqrt ((2 * R) ^ 2) := Real.sqrt_le_sqrt hz_norm
          _ = 2 * R := Real.sqrt_sq (by positivity)
      rw [graphAreaElement_apply]
      refine Real.sqrt_le_sqrt ?_
      calc 1 + ‖∇ u z‖ ^ 2
          ≤ K₁ + ε ^ 2 * Real.sqrt ‖z‖ := h1_add_grad_sq z
        _ ≤ K₁ + ε ^ 2 * (2 * R) := by gcongr
        _ = K₁ + 2 * ε ^ 2 * R := by ring
    have hEH_at := hEH y 0 R (R ^ 2) VR hR_pos (sq_pos_of_pos hR_pos) hVR_ge_one w hmcf harea_le
      y (Metric.mem_closedBall_self (half_pos hR_pos).le)
    have hlhs_eq : graphSecondFFNormSq (w (0 + R ^ 2)) y = A₀ := by
      dsimp [w, y, A₀]
      rw [zero_add, graphSecondFFNormSq_translatorMCFFlow, add_sub_cancel_right]
    rw [hlhs_eq] at hEH_at
    have hVR4 : VR ^ 4 ≤ 2 * K₁ ^ 2 + 8 * ε ^ 4 * R ^ 2 := by
      have hVR2 : VR ^ 2 = K₁ + 2 * ε ^ 2 * R :=
        Real.sq_sqrt (by positivity)
      have hpow4 : VR ^ 4 = (VR ^ 2) ^ 2 := by ring
      rw [hpow4, hVR2]
      nlinarith [sq_nonneg (K₁ - 2 * ε ^ 2 * R)]
    have hrhs_le : CEH * (R⁻¹ ^ 2 + (R ^ 2)⁻¹) * VR ^ 4 ≤
        4 * CEH * K₁ ^ 2 / R ^ 2 + 16 * CEH * ε ^ 4 := by
      have hfac : CEH * (R⁻¹ ^ 2 + (R ^ 2)⁻¹) = 2 * CEH / R ^ 2 := by
        rw [inv_pow, div_eq_mul_inv]; ring
      rw [hfac]
      calc 2 * CEH / R ^ 2 * VR ^ 4
          ≤ 2 * CEH / R ^ 2 * (2 * K₁ ^ 2 + 8 * ε ^ 4 * R ^ 2) :=
            mul_le_mul_of_nonneg_left hVR4 (by positivity)
        _ = 4 * CEH * K₁ ^ 2 / R ^ 2 + 16 * CEH * ε ^ 4 := by
            field_simp [hR_pos.ne']; ring
    have hterm1_lt : 4 * CEH * K₁ ^ 2 / R ^ 2 < A₀ / 4 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hR_pos) (by norm_num)]
      have hmul := (div_lt_iff₀ hA_pos).mp hR_gt_bound
      have hR_le_R2 : R ≤ R ^ 2 := by nlinarith [hR_ge_one]
      nlinarith [hA_pos]
    have hterm2_lt : 16 * CEH * ε ^ 4 < A₀ / 4 := by
      have hmul : 16 * CEH * ε ^ 4 ≤ 16 * CEH * (A₀ / (64 * CEH + 1)) :=
        mul_le_mul_of_nonneg_left hε4_le (by positivity)
      have hlt : 16 * CEH * (A₀ / (64 * CEH + 1)) < A₀ / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hA_pos, hCEH_pos]
      exact lt_of_le_of_lt hmul hlt
    linarith [hEH_at, hrhs_le, hterm1_lt, hterm2_lt]
  exact ⟨haff, (isAffineGraphFun_isEntireGraphicalTranslator_iff hT_norm haff).mp hu⟩

/-- General unit-velocity formulation of Theorem 1.4 using Mathlib's `=o[cobounded ℝⁿ]` filter. -/
theorem slow_gradient_growth_rigidity_any_direction {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hgrowth : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∇ u x) =o[cobounded (EuclideanSpace ℝ (Fin n))]
      (fun x ↦ ‖x‖ ^ ((1 : ℝ) / 4))) :
    IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
  refine slow_gradient_growth_rigidity_any_direction_eps hu fun ε hε ↦ ?_
  rcases Filter.hasBasis_cobounded_norm.eventually_iff.mp (hgrowth.def hε) with ⟨R₀, -, hR₀⟩
  refine ⟨R₀, fun x hx ↦ ?_⟩
  have h1 := hR₀ hx
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)] at h1

/-- Explicit `ε`-`R₀` formulation of **Theorem 1.4 / Theorem 5.3** (,
`main.tex:121-127, 329-335`). -/
theorem theorem_1_4_slow_gradient_growth_rigidity_eps {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖x‖ → ‖∇ u x‖ ≤ ε * ‖x‖ ^ ((1 : ℝ) / 4)) :
    IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧ IsNonVerticalDirection T := by
  rcases slow_gradient_growth_rigidity_any_direction_eps hu hgrowth with ⟨haff, horth⟩
  exact ⟨haff, horth, hT_nv⟩

/-- **Theorem 1.4 / Theorem 5.3** (, `main.tex:121-127, 329-335`):
let `u : ℝⁿ → ℝ` define an entire graphical translating soliton with non-vertical unit velocity
`T`. If `∇ u(x) = o(‖x‖^{1/4})` as `‖x‖ → ∞`, then `u` is an affine hyperplane parallel to `T`. -/
theorem theorem_1_4_slow_gradient_growth_rigidity {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} (hT_nv : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireGraphicalTranslator T u)
    (hgrowth : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∇ u x) =o[cobounded (EuclideanSpace ℝ (Fin n))]
      (fun x ↦ ‖x‖ ^ ((1 : ℝ) / 4))) :
    IsAffineGraphFun u ∧ ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 ∧ IsNonVerticalDirection T := by
  rcases slow_gradient_growth_rigidity_any_direction hu hgrowth with ⟨haff, horth⟩
  exact ⟨haff, horth, hT_nv⟩

end SlowGradientGrowthRigidity

/-! ### Part 3: Joint non-vacuity witnesses for Section 5 -/

section NonVacuityWitnesses

/-- Unconditional joint-hypothesis witness (under standard Lean axioms) for Theorem 1.3 / 5.1:
for every `n ≥ 1`, the horizontal hyperplane `u(x) = 3` in `ℝ^{n+1}` with horizontal unit velocity
`T = e₁` satisfies `⟪T, e_{n+1}⟫ = 0`, `IsEntireGraphicalTranslator T u`, and
`|u(q)| ≤ 3 + 1 · √|⟪q, horizontalProj T⟫|`. -/
theorem section_5_theorem_1_3_joint_witness {n : ℕ} (hn : 1 ≤ n) :
    let T : EuclideanSpace ℝ (Fin (n + 1)) :=
      EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 3
    ⟪T, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0 ∧
      IsEntireGraphicalTranslator T u ∧
      (∀ q : EuclideanSpace ℝ (Fin n),
        |u q| ≤ 3 + 1 * Real.sqrt |⟪q, horizontalProj T⟫_ℝ|) ∧
      ∀ t : ℝ, translatorMCFFlow T u t = u := by
  intro T u
  have hne : Fin.last n ≠ (⟨0, by omega⟩ : Fin (n + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv; omega
  have hlast : T (Fin.last n) = 0 := by
    change (EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℝ)) (Fin.last n) = 0
    rw [PiLp.single_apply, ite_eq_right hne]
  have hperp : ⟪T, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, hlast]
  have haff : IsAffineGraphFun u := isAffineGraphFun_const 3
  have hT_norm : ‖T‖ = 1 := by simp [T]
  have hgrad0 : ∇ u 0 = 0 := by
    ext i; rw [gradient_euclidean_apply]; simp [u]
  have horth : ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
    rw [inner_graphUpwardNormal_eq_div_graphAreaElement, hgrad0, inner_zero_left, hlast]
    simp
  have htrans : IsEntireGraphicalTranslator T u :=
    (isAffineGraphFun_isEntireGraphicalTranslator_iff hT_norm haff).mpr horth
  refine ⟨hperp, htrans, fun q ↦ ?_, fun t ↦ ?_⟩
  · have hpos : 0 ≤ 1 * Real.sqrt |⟪q, horizontalProj T⟫_ℝ| := by positivity
    simp only [u, show |(3 : ℝ)| = 3 by norm_num]
    linarith
  · ext x
    simp [u, hlast]

/-- Unconditional joint-hypothesis witness (under standard Lean axioms) for Theorem 1.4 / 5.3:
the non-horizontal tilted hyperplane `u(x) = x₀` in `ℝ³` moving along `T = (e₁ + e₃) / √2` is a
non-vertical entire graphical translator whose constant gradient `‖∇ u(x)‖ = 1` satisfies
`∇ u =o[cobounded ℝ²] (fun x ↦ ‖x‖ ^ (1/4))`. -/
theorem section_5_theorem_1_4_joint_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let T : EuclideanSpace ℝ (Fin 3) :=
      (Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    IsNonVerticalDirection T ∧
      IsEntireGraphicalTranslator T u ∧
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ∇ u x) =o[cobounded (EuclideanSpace ℝ (Fin 2))]
        (fun x ↦ ‖x‖ ^ ((1 : ℝ) / 4))) ∧
      IsAffineGraphFun u := by
  intro u T
  have hw := tiltedPlane_oblique_translator_entropy_witness
  dsimp only at hw
  rcases hw with ⟨htrans, hnv, -, -, -, -, -⟩
  have haff : IsAffineGraphFun u := by
    rw [isAffineGraphFun_iff]
    refine ⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun x ↦ ?_⟩
    simp [u, EuclideanSpace.inner_single_left]
  have hgrad_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖∇ u x‖ = 1 := fun x ↦ by
    have hf : fderiv ℝ u x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
    have hg : ∇ u x = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; rw [gradient_euclidean_apply, hf]; fin_cases i <;> simp
    rw [hg]; simp
  refine ⟨hnv, htrans, Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_, haff⟩
  refine (eventually_cobounded_le_norm ((ε⁻¹ + 1) ^ 4)).mono fun x hx ↦ ?_
  have hbase_pos : 0 < ε⁻¹ + 1 := by positivity
  have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
  have hrpow : ε⁻¹ + 1 ≤ ‖x‖ ^ ((1 : ℝ) / 4) := by
    have hle := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsimp : ((ε⁻¹ + 1) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ε⁻¹ + 1 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hbase_pos.le,
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
    rwa [hsimp] at hle
  rw [hgrad_norm x, Real.norm_of_nonneg (Real.rpow_nonneg hx_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left hrpow hε.le
  rw [mul_add, mul_inv_cancel₀ hε.ne', mul_one] at hmul
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2210_03707

end
