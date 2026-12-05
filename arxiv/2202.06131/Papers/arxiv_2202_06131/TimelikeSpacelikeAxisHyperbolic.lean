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

public import Papers.arxiv_2202_06131.SpacelikeAxisGeometry
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Timelike Rotational `K^α`-Translators with Spacelike Axis (`\eqref{p21}`)

Formalizes Section 4.2 (`main.tex`, lines 540–597) of Aydin–López (`arXiv:2202.06131`) for
timelike rotational $K^\alpha$-translators in $\mathbb{R}_1^3$ with spacelike rotation axis
$\mathbb{R} e_1$ parametrized by `\eqref{p21}` (`f'^2 < 1`). Under the repaired Gauss curvature
`K = +f' f'' / (r (1 - f'^2)^2)` (`main.tex` line 542 has `-`), `h = (1 - f'^2)^(-1/2)` solves
`h^{(\alpha-1)/\alpha} h' = +r`, reversing the `r^2` signs in Theorem 4.5 and Corollaries 4.6–4.7.
For `α = 1/4` (Corollary 4.7), every `m > 0` produces a genuine timelike `K^(1/4)`-translator:
the `arsinh` branch on `(0, √m)` for `0 < m < 1`, the parabola `c₀ ± (1/2) r²` on `(0, 1)` for
`m = 1`, and the logarithmic/arcosh branch on `(√(m - 1), √m)` for `m > 1`.
-/

@[expose] public section

open scoped BigOperators Matrix Interval Topology Filter

namespace Papers.arxiv_2202_06131

/-! ### 1. Algebraic & Analytic Helpers -/

private lemma gaussCurv_eq_of_unitNormal_eq_or_neg {Ψ N N₀ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (h : N x = N₀ x ∨ N x = -N₀ x) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N₀ x := by
  rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def]
  rcases h with hpos | hneg
  · have hs : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hpos]
    rw [hpos, hs]
  · have hi : minkowski3Inner (N x) (N x) = minkowski3Inner (N₀ x) (N₀ x) := by
      rw [hneg, minkowski3Inner_neg_left, minkowski3Inner_neg_right, neg_neg]
    have hs : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        -PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      ext i j; simp [PseudoEuclidean.secondFundForm_apply, hneg]
    change minkowski3Inner (N x) (N x) * (PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x).det /
        (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det =
      minkowski3Inner (N₀ x) (N₀ x) * (PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x).det /
        (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det
    rw [hi, hs, Matrix.det_neg, Fintype.card_fin]; norm_num

private lemma minkowski3Inner_hyperbolicTimelikeNormal (f : ℝ → ℝ) (x : Fin 2 → ℝ)
    (v : Fin 3 → ℝ) :
    minkowski3Inner (rotSpacelikeAxisHyperbolicTimelikeNormal f x) v =
      (v 0 + deriv f (x 0) * Real.sinh (x 1) * v 1 -
        deriv f (x 0) * Real.cosh (x 1) * v 2) / Real.sqrt (1 - deriv f (x 0) ^ 2) := by
  change minkowski3Inner ((1 / Real.sqrt (1 - deriv f (x 0) ^ 2)) •
    ![1, deriv f (x 0) * Real.sinh (x 1), deriv f (x 0) * Real.cosh (x 1)]) v = _
  rw [minkowski3Inner_smul_left, minkowski3Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; ring

private lemma minkowski3Inner_hyperbolicTimelikeNormal_e1 (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    minkowski3Inner (rotSpacelikeAxisHyperbolicTimelikeNormal f x) ![1, 0, 0] =
      1 / Real.sqrt (1 - deriv f (x 0) ^ 2) := by
  rw [minkowski3Inner_hyperbolicTimelikeNormal]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma hyperbolic_three_points_zero {A B D φ₁ φ₂ φ₃ : ℝ}
    (h12 : φ₁ ≠ φ₂) (h13 : φ₁ ≠ φ₃) (h23 : φ₂ ≠ φ₃)
    (h₁ : A + B * Real.sinh φ₁ + D * Real.cosh φ₁ = 0)
    (h₂ : A + B * Real.sinh φ₂ + D * Real.cosh φ₂ = 0)
    (h₃ : A + B * Real.sinh φ₃ + D * Real.cosh φ₃ = 0) : A = 0 ∧ B = 0 ∧ D = 0 := by
  have hq : ∀ φ, A + B * Real.sinh φ + D * Real.cosh φ = 0 →
      (B + D) * Real.exp φ ^ 2 + (2 * A) * Real.exp φ + (D - B) = 0 := fun φ hφ ↦ by
    have hexp : Real.exp φ * Real.exp (-φ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq, Real.cosh_eq] at hφ; linear_combination 2 * Real.exp φ * hφ + (B - D) * hexp
  have q₁ := hq φ₁ h₁; have q₂ := hq φ₂ h₂; have q₃ := hq φ₃ h₃
  have hd12 : (B + D) * (Real.exp φ₂ + Real.exp φ₁) + 2 * A = 0 :=
    (mul_eq_zero.mp (by linear_combination q₂ - q₁)).resolve_left
      (sub_ne_zero.mpr (Real.exp_injective.ne h12).symm)
  have hd13 : (B + D) * (Real.exp φ₃ + Real.exp φ₁) + 2 * A = 0 :=
    (mul_eq_zero.mp (by linear_combination q₃ - q₁)).resolve_left
      (sub_ne_zero.mpr (Real.exp_injective.ne h13).symm)
  have hc₂ : B + D = 0 := (mul_eq_zero.mp (by linear_combination hd13 - hd12)).resolve_right
    (sub_ne_zero.mpr (Real.exp_injective.ne h23).symm)
  have hc₁ : 2 * A = 0 := by linear_combination hd12 - (Real.exp φ₂ + Real.exp φ₁) * hc₂
  have hc₀ : D - B = 0 := by linear_combination q₁ - Real.exp φ₁ ^ 2 * hc₂ - Real.exp φ₁ * hc₁
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma pigeonhole_five_bool (P : Fin 5 → Bool) :
    ∃ i j l : Fin 5, i < j ∧ j < l ∧
      ((P i = true ∧ P j = true ∧ P l = true) ∨ (P i = false ∧ P j = false ∧ P l = false)) := by
  revert P; decide

private lemma le_of_forall_Ioo_sq_ge {a b X : ℝ} (ha : 0 ≤ a) (hab : a < b) (_hX : 0 < X)
    (h : ∀ r ∈ Set.Ioo a b, X ≤ r ^ 2) : Real.sqrt X ≤ a := by
  by_contra hlt; push Not at hlt
  let r := min ((a + b) / 2) ((a + Real.sqrt X) / 2)
  have hr : r ∈ Set.Ioo a b :=
    ⟨lt_min (by linarith) (by linarith), min_lt_iff.mpr (.inl (by linarith))⟩
  have hr_sq : r ^ 2 < X :=
    (Real.lt_sqrt (le_trans ha (le_of_lt hr.1))).mp
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  linarith [h r hr]

private lemma le_sqrt_of_forall_Ioo_sq_le {a b X : ℝ} (hab : a < b) (_hX : 0 < X)
    (h : ∀ r ∈ Set.Ioo a b, r ^ 2 ≤ X) : b ≤ Real.sqrt X := by
  by_contra hlt; push Not at hlt
  let r := max ((a + b) / 2) ((Real.sqrt X + b) / 2)
  have hr : r ∈ Set.Ioo a b :=
    ⟨lt_max_iff.mpr (.inl (by linarith)), max_lt (by linarith) (by linarith)⟩
  have hlt_r : Real.sqrt X < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hlt_r)).mp hlt_r
  linarith [h r hr]

private lemma out_Icc_signs {α : ℝ} (h : α < 0 ∨ 1 / 2 < α) :
    α ≠ 0 ∧ 2 * α - 1 ≠ 0 ∧ 1 - 2 * α ≠ 0 ∧
      0 < (2 * α - 1) / (2 * α) ∧ 0 < 2 * α / (2 * α - 1) ∧ 2 * α / (1 - 2 * α) < 0 := by
  rcases h with h1 | h2
  · exact ⟨by linarith, by linarith, by linarith, div_pos_of_neg_of_neg (by linarith)
      (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith),
      div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  · exact ⟨by linarith, by linarith, by linarith, div_pos (by linarith) (by linarith),
      div_pos (by linarith) (by linarith), div_neg_of_pos_of_neg (by linarith) (by linarith)⟩

private lemma hasDerivAt_sq_poly (c a r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + a * t ^ 2) (2 * a * r) r := by
  convert (((hasDerivAt_id r).pow 2).const_mul a).const_add c using 1
  · ext t; simp
  · simp; ring

private lemma hasDerivAt_int_profile {a b c₀ s : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Ioo a b)) {r : ℝ} (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (fun u ↦ c₀ + s * ∫ t in ((a + b) / 2)..u, g t) (s * g r) r := by
  have hr₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hsub : Set.uIcc ((a + b) / 2) r ⊆ Set.Ioo a b := by
    rcases le_total ((a + b) / 2) r with hle | hge
    · rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Ioo hr₀.1 hr.2
    · rw [Set.uIcc_of_ge hge]; exact Set.Icc_subset_Ioo hr.1 hr₀.2
  exact ((intervalIntegral.integral_hasDerivAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hg.continuousAt (isOpen_Ioo.mem_nhds hr))).const_mul s).const_add c₀

private lemma exists_signed_sqrt_integral_of_sq_eq {a b : ℝ} {f φ : ℝ → ℝ} (hab : a < b)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hsq : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 = φ r ∧ 0 < φ r) :
    ∃ c₀ : ℝ,
      (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in ((a + b) / 2)..r, Real.sqrt (φ t)) ∨
      (∀ r ∈ Set.Ioo a b, f r = c₀ - ∫ t in ((a + b) / 2)..r, Real.sqrt (φ t)) := by
  have hr₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun t ↦ Real.sqrt (φ t)) (Set.Ioo a b) :=
    Real.continuous_sqrt.comp_continuousOn hφ_cont
  rcases eq_pos_or_neg_sqrt_of_sq_eq hf2.continuousOn hsq with hpos | hneg
  · obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hpos; exact ⟨c₀, .inl hc₀⟩
  · obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1
      (hcont.neg : ContinuousOn (fun t ↦ -Real.sqrt (φ t)) (Set.Ioo a b)) hneg
    exact ⟨c₀, .inr fun r hr ↦ by
      rw [hc₀ r hr]; dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_neg, sub_eq_add_neg]⟩

private lemma rpow_ode_step {α B N r : ℝ} (hα : α ≠ 0) (hB : 0 < B) (hN : N ≠ 0)
    (hKpos : 0 < N / (r * B ^ 2)) (hK : (N / (r * B ^ 2)) ^ α = B ^ (-(1 / 2 : ℝ))) :
    (B ^ (-(1 / 2 : ℝ))) ^ ((α - 1) / α) * (N / B ^ (3 / 2 : ℝ)) = r := by
  have hKu : N / (r * B ^ 2) = (B ^ (-(1 / 2 : ℝ))) ^ (1 / α) := by
    rw [← hK, one_div, Real.rpow_rpow_inv (le_of_lt hKpos) hα]
  have hB2 : B ^ (-(1 / 2 : ℝ)) * (B ^ (3 / 2 : ℝ))⁻¹ = B⁻¹ ^ (2 : ℕ) := by
    rw [← Real.rpow_neg (le_of_lt hB), ← Real.rpow_add hB]; norm_num [Real.rpow_neg (le_of_lt hB)]
  rw [show (α - 1) / α = 1 + -(1 / α) by field_simp [hα]; ring,
    Real.rpow_add (Real.rpow_pos_of_pos hB _), Real.rpow_one,
    Real.rpow_neg (le_of_lt (Real.rpow_pos_of_pos hB _)), ← hKu, inv_div]
  calc (B ^ (-(1 / 2 : ℝ)) * (r * B ^ 2 / N)) * (N / B ^ (3 / 2 : ℝ))
      = (N * N⁻¹) * r * (B ^ 2 * (B ^ (-(1 / 2 : ℝ)) * (B ^ (3 / 2 : ℝ))⁻¹)) := by ring
    _ = r := by rw [mul_inv_cancel₀ hN, hB2, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hB)]; ring

private lemma rpow_quad_plus_ode {α m r : ℝ} (hα : α ≠ 0) (h12α : 1 - 2 * α ≠ 0)
    (hr : r ≠ 0) (hb : 0 < m + (2 * α - 1) / (2 * α) * r ^ 2) :
    HasDerivAt (fun t : ℝ ↦ (m + (2 * α - 1) / (2 * α) * t ^ 2) ^ (2 * α / (1 - 2 * α)))
      (-2 * r * (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α))) r ∧
    ((-deriv (fun t : ℝ ↦ (m + (2 * α - 1) / (2 * α) * t ^ 2) ^ (2 * α / (1 - 2 * α))) r /
        (2 * r * ((m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ^ 2)) ^ α =
      1 / Real.sqrt ((m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)))) ∧
    0 < -deriv (fun t : ℝ ↦ (m + (2 * α - 1) / (2 * α) * t ^ 2) ^ (2 * α / (1 - 2 * α))) r /
      (2 * r * ((m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ^ 2) := by
  have hb_ne : m + (2 * α - 1) / (2 * α) * r ^ 2 ≠ 0 := ne_of_gt hb
  have hd : HasDerivAt (fun t : ℝ ↦ (m + (2 * α - 1) / (2 * α) * t ^ 2) ^ (2 * α / (1 - 2 * α)))
      (-2 * r * (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α))) r := by
    convert (hasDerivAt_sq_poly m ((2 * α - 1) / (2 * α)) r).rpow_const (.inl hb_ne) using 1
    rw [show 2 * α / (1 - 2 * α) - 1 = (4 * α - 1) / (1 - 2 * α) by rw [div_sub_one h12α]; ring]
    field_simp [hα, h12α, hb_ne]; ring
  refine ⟨hd, ?_⟩; rw [hd.deriv]; set B := m + (2 * α - 1) / (2 * α) * r ^ 2
  have hB2_ne : B ^ (2 * α / (1 - 2 * α) * (2 : ℕ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb _)
  rw [show -(-2 * r * B ^ ((4 * α - 1) / (1 - 2 * α))) /
      (2 * r * (B ^ (2 * α / (1 - 2 * α))) ^ 2) = B ^ (-(1 / (1 - 2 * α))) by
    rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul (le_of_lt hb),
      show -(-2 * r * B ^ ((4 * α - 1) / (1 - 2 * α))) /
        (2 * r * B ^ (2 * α / (1 - 2 * α) * (2 : ℕ))) = B ^ ((4 * α - 1) / (1 - 2 * α)) *
          (B ^ (2 * α / (1 - 2 * α) * (2 : ℕ)))⁻¹ by field_simp [hr, hB2_ne],
      ← Real.rpow_neg (le_of_lt hb), ← Real.rpow_add hb]; congr 1; field_simp [h12α]; ring]
  refine ⟨?_, Real.rpow_pos_of_pos hb _⟩
  rw [one_div (Real.sqrt _), Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hb),
    ← Real.rpow_mul (le_of_lt hb), ← Real.rpow_neg (le_of_lt hb)]; congr 1; ring

private lemma tendsto_deriv_int_zero {b c₀ s : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_cont : ContinuousOn g (Set.Ioo 0 b)) (hg0 : ContinuousAt g 0) (hval : g 0 = 0) :
    Filter.Tendsto (deriv (fun r ↦ c₀ + s * ∫ t in ((0 + b) / 2)..r, g t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : deriv (fun r ↦ c₀ + s * ∫ t in ((0 + b) / 2)..r, g t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun r ↦ s * g r := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hb] with r hr_lt hr_pos
    exact (hasDerivAt_int_profile hb hg_cont ⟨hr_pos, hr_lt⟩).deriv
  exact (Filter.Tendsto.congr' hev.symm
    (by simpa [hval] using (Filter.Tendsto.const_mul s hg0.tendsto).mono_left nhdsWithin_le_nhds))

/-! ### 2. Proposition 4.1 (, `\eqref{p21}` Case) -/

/-- Proposition 4.1 (, spacelike `\eqref{p21}` case): If a timelike rotational
surface parametrized by `\eqref{p21}` on `Ioo a b × Ioo θ₁ θ₂` is a `K^α`-translator with speed
`v ∈ ℝ₁³`, then `v` is parallel to the rotation axis `ℝ e₁`. -/
theorem speed_parallel_spacelikeAxis_hyperbolic_of_timelike {α a b θ₁ θ₂ : ℝ} {v : Fin 3 → ℝ}
    {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn α v (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) : v 1 = 0 ∧ v 2 = 0 := by
  let r₀ : ℝ := (a + b) / 2; let θ₀ : ℝ := (θ₁ + θ₂) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hθ₀ : θ₀ ∈ Set.Ioo θ₁ θ₂ := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr₀.1)
  have hf_nhds : ∀ᶠ r in nhds r₀, DifferentiableAt ℝ f r := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
    exact hf1.differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hf_at := hf_nhds.self_of_nhds; have hf2_at := hf2.differentiableAt (isOpen_Ioo.mem_nhds hr₀)
  have htm : deriv f r₀ ^ 2 < 1 :=
    (rotSpacelikeAxisHyperbolic_timelike_iff (x := ![r₀, θ₀]) hf_at hr₀_ne).mp
      (hsol ![r₀, θ₀] ⟨hr₀, hθ₀⟩).1
  have hsq_ne : Real.sqrt (1 - deriv f r₀ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr htm))
  let K₀ : ℝ := (deriv f r₀ * deriv (deriv f) r₀) / (r₀ * (1 - deriv f r₀ ^ 2) ^ 2)
  have hK_eq : ∀ θ ∈ Set.Ioo θ₁ θ₂, PseudoEuclidean.gaussCurv minkowski3Sign
      (rotSpacelikeAxisHyperbolicParam f) N ![r₀, θ] = K₀ := fun θ hθmem ↦ by
    rw [gaussCurv_eq_of_unitNormal_eq_or_neg ((rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg
      (x := ![r₀, θ]) hf_at hr₀_ne (hsol ![r₀, θ] ⟨hr₀, hθmem⟩).2.2.1).2 htm)]
    exact rotSpacelikeAxisHyperbolic_gaussCurv_timelike (x := ![r₀, θ]) hf_nhds hf2_at hr₀_ne htm
  have hK₀_pos : 0 < K₀ := by rw [← hK_eq θ₀ hθ₀]; exact (hsol ![r₀, θ₀] ⟨hr₀, hθ₀⟩).2.2.2.1
  have hf'_ne : deriv f r₀ ≠ 0 := fun h0 ↦ by
    have : K₀ = 0 := by dsimp [K₀]; rw [h0]; ring
    linarith
  have hrel : ∀ θ ∈ Set.Ioo θ₁ θ₂,
      (v 0 + deriv f r₀ * Real.sinh θ * v 1 - deriv f r₀ * Real.cosh θ * v 2 =
        Real.sqrt (1 - deriv f r₀ ^ 2) * K₀ ^ α) ∨
      (v 0 + deriv f r₀ * Real.sinh θ * v 1 - deriv f r₀ * Real.cosh θ * v 2 =
        -Real.sqrt (1 - deriv f r₀ ^ 2) * K₀ ^ α) := fun θ hθmem ↦ by
    obtain ⟨_, _, hunit, _, htr⟩ := hsol ![r₀, θ] ⟨hr₀, hθmem⟩; rw [hK_eq θ hθmem] at htr
    rcases (rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg (x := ![r₀, θ]) hf_at hr₀_ne
      hunit).2 htm with hpos | hneg
    · left; rw [htr, hpos, minkowski3Inner_hyperbolicTimelikeNormal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hsq_ne]
    · right; rw [htr, hneg, minkowski3Inner_neg_left, minkowski3Inner_hyperbolicTimelikeNormal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hsq_ne]
  let pts : Fin 5 → ℝ := fun k ↦ θ₁ + ((k : ℝ) + 1) * (θ₂ - θ₁) / 6
  have hpts_mem : ∀ k : Fin 5, pts k ∈ Set.Ioo θ₁ θ₂ := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have : (k : ℝ) ≤ 4 := by exact_mod_cast Fin.is_le k
    dsimp [pts]; constructor <;> nlinarith
  have hpts_strict : StrictMono pts := fun i j hij ↦ by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; dsimp [pts]; nlinarith
  classical
  let P : Fin 5 → Bool := fun k ↦ decide (v 0 + deriv f r₀ * Real.sinh (pts k) * v 1 -
    deriv f r₀ * Real.cosh (pts k) * v 2 = Real.sqrt (1 - deriv f r₀ ^ 2) * K₀ ^ α)
  obtain ⟨i, j, l, hij, hjl, hsame⟩ := pigeonhole_five_bool P
  have hzero : ∃ C : ℝ, ∀ k ∈ ({i, j, l} : Finset (Fin 5)),
      C + (deriv f r₀ * v 1) * Real.sinh (pts k) + (-deriv f r₀ * v 2) * Real.cosh (pts k) = 0 := by
    rcases hsame with ⟨hi, hj, hl⟩ | ⟨hi, hj, hl⟩
    · simp only [P, decide_eq_true_eq] at hi hj hl
      refine ⟨v 0 - Real.sqrt (1 - deriv f r₀ ^ 2) * K₀ ^ α, fun k hk ↦ ?_⟩
      rcases by simpa using hk with rfl | rfl | rfl <;> linarith
    · simp only [P, decide_eq_false_iff_not] at hi hj hl
      refine ⟨v 0 + Real.sqrt (1 - deriv f r₀ ^ 2) * K₀ ^ α, fun k hk ↦ ?_⟩
      rcases by simpa using hk with hk1 | hk2 | hk3
      · rw [hk1]; linear_combination (hrel (pts i) (hpts_mem i)).resolve_left hi
      · rw [hk2]; linear_combination (hrel (pts j) (hpts_mem j)).resolve_left hj
      · rw [hk3]; linear_combination (hrel (pts l) (hpts_mem l)).resolve_left hl
  obtain ⟨C, hC⟩ := hzero
  obtain ⟨_, hB, hD⟩ := hyperbolic_three_points_zero (ne_of_lt (hpts_strict hij))
    (ne_of_lt (hpts_strict (lt_trans hij hjl))) (ne_of_lt (hpts_strict hjl))
    (hC i (by simp)) (hC j (by simp)) (hC l (by simp))
  exact ⟨(mul_eq_zero.mp hB).resolve_left hf'_ne,
    (mul_eq_zero.mp hD).resolve_left (neg_ne_zero.mpr hf'_ne)⟩

/-! ### 3. Theorem 4.5: Profiles, Classification & Maximal Domains -/

/-- Generating integrand `√(1 - m⁻¹ ^ 2 exp(-r²))` for `α = 1/2` (`\eqref{p21}`, repaired sign). -/
noncomputable def spacelikeAxisHyperbolicTimelikeProfileHalf (m r : ℝ) : ℝ :=
  Real.sqrt (1 - m⁻¹ ^ 2 * Real.exp (-r ^ 2))

/-- Generating integrand `√(1 - (m + (2α - 1)/(2α) r²)^(2α/(1 - 2α)))` (`\eqref{p21}`). -/
noncomputable def spacelikeAxisHyperbolicTimelikeProfileGen (α m r : ℝ) : ℝ :=
  Real.sqrt (1 - (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)))

private lemma timelike_spacelikeAxis_hyperbolic_ode {α a b θ₁ θ₂ : ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hα : α ≠ 0) (ha : 0 ≤ a) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn α ![1, 0, 0] (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    let u : ℝ → ℝ := fun r ↦ (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ))
    (∀ r ∈ Set.Ioo a b, deriv f r ^ 2 < 1) ∧ (∀ r ∈ Set.Ioo a b, 0 < deriv f r ^ 2) ∧
      DifferentiableOn ℝ u (Set.Ioo a b) ∧ (∀ r ∈ Set.Ioo a b, 0 < u r) ∧
      (∀ r ∈ Set.Ioo a b, u r ^ ((α - 1) / α) * deriv u r = r) := by
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  have hθ₀ : θ₀ ∈ Set.Ioo θ₁ θ₂ := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have htm : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 < 1 := fun r hr ↦
    (rotSpacelikeAxisHyperbolic_timelike_iff (x := ![r, θ₀])
      (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr))
      (ne_of_gt (lt_of_le_of_lt ha hr.1))).mp (hsol ![r, θ₀] ⟨hr, hθ₀⟩).1
  have hK_eq : ∀ r ∈ Set.Ioo a b,
      ((deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2)) ^ α =
        (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ)) ∧
      0 < (deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2) := fun r hr ↦ by
    have hr_ne : r ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
    have hf_nhds : ∀ᶠ s in nhds r, DifferentiableAt ℝ f s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hf1.differentiableAt (isOpen_Ioo.mem_nhds hs)
    obtain ⟨_, _, hunit, hKpos, htr⟩ := hsol ![r, θ₀] ⟨hr, hθ₀⟩
    have huniq := (rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg
      (x := ![r, θ₀]) hf_nhds.self_of_nhds hr_ne hunit).2 (htm r hr)
    have hKc : PseudoEuclidean.gaussCurv minkowski3Sign
        (rotSpacelikeAxisHyperbolicParam f) N ![r, θ₀] =
        (deriv f r * deriv (deriv f) r) / (r * (1 - deriv f r ^ 2) ^ 2) := by
      rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
      exact rotSpacelikeAxisHyperbolic_gaussCurv_timelike (x := ![r, θ₀]) hf_nhds
        (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr)) hr_ne (htm r hr)
    rw [hKc] at hKpos htr; have h1_pos : 0 < 1 - deriv f r ^ 2 := sub_pos.mpr (htm r hr)
    rcases huniq with hpos | hneg
    · rw [hpos, minkowski3Inner_hyperbolicTimelikeNormal_e1] at htr
      simp only [Matrix.cons_val_zero] at htr
      rw [Real.rpow_neg (le_of_lt h1_pos), ← Real.sqrt_eq_rpow, ← one_div]; exact ⟨htr, hKpos⟩
    · exfalso
      rw [hneg, minkowski3Inner_neg_left, minkowski3Inner_hyperbolicTimelikeNormal_e1] at htr
      simp only [Matrix.cons_val_zero] at htr; have := Real.rpow_pos_of_pos hKpos α
      have : -(1 / Real.sqrt (1 - deriv f r ^ 2)) < 0 :=
        neg_lt_zero.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr h1_pos))
      linarith
  dsimp only; let u : ℝ → ℝ := fun r ↦ (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ))
  have hu_at : ∀ r ∈ Set.Ioo a b,
      HasDerivAt u ((deriv f r * deriv (deriv f) r) / (1 - deriv f r ^ 2) ^ (3 / 2 : ℝ)) r := by
    intro r hr; have hf2_at := (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have h1_pos : 0 < 1 - deriv f r ^ 2 := sub_pos.mpr (htm r hr)
    have hbase : HasDerivAt (fun s ↦ 1 - deriv f s ^ 2) (-2 * deriv f r * deriv (deriv f) r) r := by
      convert (hf2_at.fun_mul hf2_at).const_sub 1 using 1 <;> [ext s; skip] <;> ring
    convert hbase.rpow_const (.inl (ne_of_gt h1_pos)) using 1
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1_pos)]
    field_simp [ne_of_gt h1_pos]
  refine ⟨htm, fun r hr ↦ sq_pos_of_ne_zero fun h0 ↦ by
      have hKp := (hK_eq r hr).2; rw [h0, zero_mul, zero_div] at hKp; linarith,
    fun r hr ↦ (hu_at r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ Real.rpow_pos_of_pos (sub_pos.mpr (htm r hr)) _, fun r hr ↦ ?_⟩
  obtain ⟨heq, hKpos⟩ := hK_eq r hr
  have hnum : deriv f r * deriv (deriv f) r ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hKpos; linarith
  rw [(hu_at r hr).deriv]; exact rpow_ode_step hα (sub_pos.mpr (htm r hr)) hnum hKpos heq

private lemma timelike_spacelikeAxis_hyperbolic_ne_half_form {α a b : ℝ} {f : ℝ → ℝ}
    (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (hab : a < b)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (htm : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 < 1) (hf'_pos_sq : ∀ r ∈ Set.Ioo a b, 0 < deriv f r ^ 2)
    (hudiff : DifferentiableOn ℝ (fun r ↦ (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ))) (Set.Ioo a b))
    (hupos : ∀ r ∈ Set.Ioo a b, 0 < (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ)))
    (huode : ∀ r ∈ Set.Ioo a b,
      ((1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ))) ^ ((α - 1) / α) *
        deriv (fun s ↦ (1 - deriv f s ^ 2) ^ (-(1 / 2 : ℝ))) r = r) :
    ∃ m : ℝ, (∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2) ∧
      (∀ r ∈ Set.Ioo a b, 0 < 1 - (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in ((a + b) / 2)..r, spacelikeAxisHyperbolicTimelikeProfileGen α m t) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - ∫ t in ((a + b) / 2)..r, spacelikeAxisHyperbolicTimelikeProfileGen α m t) := by
  have h2α_ne : 2 * α - 1 ≠ 0 := fun h ↦ hα2 (by linarith)
  have h12α_ne : 1 - 2 * α ≠ 0 := fun h ↦ hα2 (by linarith)
  obtain ⟨m, hm_int⟩ := solve_rpow_ode_ne_half (c := 1) hα hα2 hab hudiff hupos
    fun r hr ↦ by simpa [one_mul] using huode r hr
  have hb_pos : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
    have h0 := (hm_int r hr).1; linarith
  have hsq : ∀ r ∈ Set.Ioo a b,
      deriv f r ^ 2 = 1 - (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) ∧
        0 < 1 - (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := fun r hr ↦ by
    have hur : (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ)) =
        (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (α / (2 * α - 1)) := by simpa using (hm_int r hr).2
    have h2 := congrArg (fun x : ℝ ↦ x ^ (-2 : ℝ)) hur
    rw [← Real.rpow_mul (le_of_lt (sub_pos.mpr (htm r hr))),
      ← Real.rpow_mul (le_of_lt (hb_pos r hr)),
      show -(1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, Real.rpow_one,
      show α / (2 * α - 1) * (-2 : ℝ) = 2 * α / (1 - 2 * α) by
        rw [div_mul_eq_mul_div, div_eq_div_iff h2α_ne h12α_ne]; ring] at h2
    exact ⟨by linarith, by linarith [hf'_pos_sq r hr]⟩
  obtain ⟨c₀, hc₀⟩ := exists_signed_sqrt_integral_of_sq_eq hab hf1 hf2 (continuousOn_const.sub
    (ContinuousOn.rpow_const (by fun_prop) (fun r hr ↦ .inl (ne_of_gt (hb_pos r hr))))) hsq
  exact ⟨m, hb_pos, fun r hr ↦ (hsq r hr).2, c₀, hc₀⟩

/-- Theorem 4.5 (, necessity): Integral representation and sharp maximal domain
bounds for any timelike rotational `K^α`-translator parametrized by `\eqref{p21}` with speed
`(1, 0, 0)`. -/
theorem timelike_spacelikeAxis_hyperbolic_classification {α a b θ₁ θ₂ : ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hα : α ≠ 0) (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b)) (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn α ![1, 0, 0] (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    let r₀ : ℝ := (a + b) / 2
    (α = 1 / 2 → ∃ m > 0, ((1 ≤ m) ∨ (m < 1 ∧ Real.sqrt (Real.log (m⁻¹ ^ 2)) ≤ a)) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileHalf m t)
        ∨ (∀ r ∈ Set.Ioo a b,
          f r = c₀ - ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileHalf m t)) ∧
    (0 < α ∧ α < 1 / 2 → ∃ m > 0, b ≤ Real.sqrt (2 * α / (1 - 2 * α) * m) ∧
      ((m ≤ 1) ∨ (1 < m ∧ Real.sqrt (2 * α / (1 - 2 * α) * (m - 1)) ≤ a)) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileGen α m t) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileGen α m t)) ∧
    (α < 0 ∨ 1 / 2 < α → ∃ m : ℝ,
      ((1 ≤ m) ∨ (m < 1 ∧ Real.sqrt (2 * α / (2 * α - 1) * (1 - m)) ≤ a)) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileGen α m t) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileGen α m t)) := by
  have hr₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨htm, hf'_pos_sq, hudiff, hupos, huode⟩ :=
    timelike_spacelikeAxis_hyperbolic_ode hα ha hθ hf1 hf2 hsol
  refine ⟨?_, ?_, ?_⟩
  · intro hαh
    obtain ⟨m, hm, hu_eq⟩ := solve_rpow_ode_half (c := 1) hab hudiff hupos fun r hr ↦ by
      have h0 := huode r hr
      rw [hαh, show ((1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) = -1 by norm_num] at h0
      simpa using h0.trans (one_mul r).symm
    have hsq : ∀ r ∈ Set.Ioo a b, deriv f r ^ 2 = 1 - m⁻¹ ^ 2 * Real.exp (-r ^ 2) ∧
        0 < 1 - m⁻¹ ^ 2 * Real.exp (-r ^ 2) := fun r hr ↦ by
      have hur : (1 - deriv f r ^ 2) ^ (-(1 / 2 : ℝ)) = m * Real.exp (r ^ 2 / 2) := by
        simpa using hu_eq r hr
      have h2 := congrArg (· ^ 2) hur
      rw [← Real.rpow_natCast ((1 - deriv f r ^ 2) ^ _),
        ← Real.rpow_mul (le_of_lt (sub_pos.mpr (htm r hr))),
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one] at h2
      have hsq_u : (1 - deriv f r ^ 2)⁻¹ = m ^ 2 * Real.exp (r ^ 2) := by
        calc (1 - deriv f r ^ 2)⁻¹ = m ^ 2 * (Real.exp (r ^ 2 / 2) * Real.exp (r ^ 2 / 2)) := by
              rw [h2]; ring
          _ = m ^ 2 * Real.exp (r ^ 2) := by rw [← Real.exp_add]; congr 2; ring
      have hsub : 1 - deriv f r ^ 2 = m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by
        rw [← inv_inv (1 - deriv f r ^ 2), hsq_u, mul_inv, inv_pow, Real.exp_neg]
      exact ⟨by linarith, by linarith [hf'_pos_sq r hr]⟩
    obtain ⟨c₀, hc₀⟩ := exists_signed_sqrt_integral_of_sq_eq hab hf1 hf2 (by fun_prop) hsq
    refine ⟨m, hm, ?_, c₀, hc₀⟩
    rcases le_or_gt 1 m with hm1 | hm_lt
    · exact .inl hm1
    · refine .inr ⟨hm_lt, le_of_forall_Ioo_sq_ge ha hab
        (Real.log_pos (by have : 1 < m⁻¹ := (one_lt_inv₀ hm).mpr hm_lt; nlinarith)) fun r hr ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hexp_gt : Real.exp (r ^ 2) < m⁻¹ ^ 2 :=
        (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log (by positivity))
      have hmul : 1 < m⁻¹ ^ 2 * Real.exp (-r ^ 2) := by
        rw [Real.exp_neg, ← mul_inv_cancel₀ (ne_of_gt (Real.exp_pos (r ^ 2)))]
        exact mul_lt_mul_of_pos_right hexp_gt (inv_pos.mpr (Real.exp_pos _))
      linarith [(hsq r hr).2]
  · rintro ⟨hα_pos, hα_lt⟩
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos; have h12α_pos : 0 < 1 - 2 * α := by linarith
    have hcoeff_neg : (2 * α - 1) / (2 * α) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hinv_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) h12α_pos
    obtain ⟨m, hm_base, hm_lt1, c₀, hf_eq⟩ := timelike_spacelikeAxis_hyperbolic_ne_half_form
      hα_ne (ne_of_lt hα_lt) hab hf1 hf2 htm hf'_pos_sq hudiff hupos huode
    have hm_pos : 0 < m := by
      have := mul_neg_of_neg_of_pos hcoeff_neg
        (sq_pos_of_ne_zero (ne_of_gt (lt_of_le_of_lt ha hr₀.1)))
      linarith [hm_base ((a + b) / 2) hr₀]
    refine ⟨m, hm_pos, le_sqrt_of_forall_Ioo_sq_le hab (mul_pos hinv_pos hm_pos) fun r hr ↦ ?_,
      ?_, c₀, hf_eq⟩
    · by_contra hlt; push Not at hlt; have := mul_lt_mul_of_neg_left hlt hcoeff_neg
      have : (2 * α - 1) / (2 * α) * (2 * α / (1 - 2 * α) * m) = -m := by
        field_simp [hα_ne, ne_of_gt h12α_pos]; ring
      linarith [hm_base r hr]
    · rcases le_or_gt m 1 with hm1 | hm_gt
      · exact .inl hm1
      · refine .inr ⟨hm_gt, le_of_forall_Ioo_sq_ge ha hab (mul_pos hinv_pos (by linarith))
          fun r hr ↦ ?_⟩
        by_contra hlt; push Not at hlt; have := mul_lt_mul_of_neg_left hlt hcoeff_neg
        have : (2 * α - 1) / (2 * α) * (2 * α / (1 - 2 * α) * (m - 1)) = 1 - m := by
          field_simp [hα_ne, ne_of_gt h12α_pos]; ring
        have := Real.one_lt_rpow (by linarith : 1 < m + (2 * α - 1) / (2 * α) * r ^ 2) hinv_pos
        linarith [hm_lt1 r hr]
  · intro hα_out
    obtain ⟨hα_ne, h2α_ne, _, hcoeff_pos, hinv_pos, hexp_neg⟩ := out_Icc_signs hα_out
    obtain ⟨m, hm_base, hm_lt1, c₀, hf_eq⟩ := timelike_spacelikeAxis_hyperbolic_ne_half_form
      hα_ne (fun h ↦ h2α_ne (by linarith)) hab hf1 hf2 htm hf'_pos_sq hudiff hupos huode
    refine ⟨m, ?_, c₀, hf_eq⟩
    rcases le_or_gt 1 m with hm1 | hm_lt
    · exact .inl hm1
    · refine .inr ⟨hm_lt, le_of_forall_Ioo_sq_ge ha hab (mul_pos hinv_pos (by linarith))
        fun r hr ↦ ?_⟩
      by_contra hlt; push Not at hlt; have := mul_lt_mul_of_pos_left hlt hcoeff_pos
      have : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * (1 - m)) = 1 - m := by
        field_simp [hα_ne, h2α_ne]
      have h1 : 1 < (m + (2 * α - 1) / (2 * α) * r ^ 2)⁻¹ ^ (-(2 * α / (1 - 2 * α))) :=
        Real.one_lt_rpow ((one_lt_inv₀ (hm_base r hr)).mpr (by linarith)) (neg_pos.mpr hexp_neg)
      rw [Real.inv_rpow (le_of_lt (hm_base r hr)), ← Real.rpow_neg (le_of_lt (hm_base r hr)),
        neg_neg] at h1
      linarith [hm_lt1 r hr]

private lemma isTimelikeHyperbolic_of_hasDerivAt {α s a b : ℝ} {f ψ : ℝ → ℝ}
    (hs : s ^ 2 = 1) (ha : 0 ≤ a)
    (hψ_pos : ∀ r ∈ Set.Ioo a b, 0 < ψ r) (hψ_lt1 : ∀ r ∈ Set.Ioo a b, ψ r < 1)
    (hf_at : ∀ r ∈ Set.Ioo a b, HasDerivAt f (s * Real.sqrt (ψ r)) r)
    (hψ_at : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ ψ r)
    (hψ_ode : ∀ r ∈ Set.Ioo a b,
      ((deriv ψ r / (2 * r * (1 - ψ r) ^ 2)) ^ α = 1 / Real.sqrt (1 - ψ r)) ∧
      0 < deriv ψ r / (2 * r * (1 - ψ r) ^ 2)) :
    IsTimelikeKAlphaTranslatorOn α ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  intro x hr
  have hr_ne : x 0 ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
  have hrad_pos := hψ_pos (x 0) hr
  have hsq_rad_ne : Real.sqrt (ψ (x 0)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hf_nhds : ∀ᶠ r in nhds (x 0), DifferentiableAt ℝ f r := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r hr_mem; exact (hf_at r hr_mem).differentiableAt
  have hf2_at : HasDerivAt (deriv f) (s * (deriv ψ (x 0) / (2 * Real.sqrt (ψ (x 0))))) (x 0) := by
    have hev : deriv f =ᶠ[nhds (x 0)] fun r ↦ s * Real.sqrt (ψ r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with r hr_mem; exact (hf_at r hr_mem).deriv
    exact (((hψ_at (x 0) hr).hasDerivAt.sqrt (ne_of_gt hrad_pos)).const_mul
      s).congr_of_eventuallyEq hev
  have hdf : deriv f (x 0) = s * Real.sqrt (ψ (x 0)) := (hf_at (x 0) hr).deriv
  have hdf_sq : deriv f (x 0) ^ 2 = ψ (x 0) := by
    rw [hdf, mul_pow, hs, one_mul, Real.sq_sqrt (le_of_lt hrad_pos)]
  have htm : deriv f (x 0) ^ 2 < 1 := by linarith [hψ_lt1 (x 0) hr]
  have h1_pos : 0 < 1 - ψ (x 0) := sub_pos.mpr (hψ_lt1 (x 0) hr)
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign (rotSpacelikeAxisHyperbolicParam f)
      (rotSpacelikeAxisHyperbolicTimelikeNormal f) x =
      deriv ψ (x 0) / (2 * x 0 * (1 - ψ (x 0)) ^ 2) := by
    rw [rotSpacelikeAxisHyperbolic_gaussCurv_timelike hf_nhds hf2_at.differentiableAt hr_ne htm,
      hdf_sq, hdf, hf2_at.deriv]
    rw [show (s * Real.sqrt (ψ (x 0))) * (s * (deriv ψ (x 0) / (2 * Real.sqrt (ψ (x 0))))) =
        deriv ψ (x 0) / 2 by
      calc (s * Real.sqrt (ψ (x 0))) * (s * (deriv ψ (x 0) / (2 * Real.sqrt (ψ (x 0)))))
          = s ^ 2 * (Real.sqrt (ψ (x 0)) / Real.sqrt (ψ (x 0))) * (deriv ψ (x 0) / 2) := by ring
        _ = deriv ψ (x 0) / 2 := by rw [hs, div_self hsq_rad_ne]; ring]
    field_simp [hr_ne, ne_of_gt h1_pos]
  obtain ⟨hode_eq, hode_pos⟩ := hψ_ode (x 0) hr
  have htm_surf :=
    (rotSpacelikeAxisHyperbolic_timelike_iff (hf_at (x 0) hr).differentiableAt hr_ne).mpr htm
  refine ⟨htm_surf, htm_surf.isNonDegenerateAt,
    (rotSpacelikeAxisHyperbolicTimelikeNormal_isUnitNormalAt
      (hf_at (x 0) hr).differentiableAt htm).1, by rw [hK]; exact hode_pos, ?_⟩
  rw [hK, minkowski3Inner_hyperbolicTimelikeNormal_e1, hdf_sq, hode_eq]

private lemma isTimelikeHyperbolic_of_rpow_quad {α m c₀ s a b : ℝ}
    (hα : α ≠ 0) (h12α : 1 - 2 * α ≠ 0) (ha : 0 ≤ a) (hab : a < b) (hs : s ^ 2 = 1)
    (hb_pos : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2)
    (hφ_lt : ∀ r ∈ Set.Ioo a b,
      (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) < 1)
    (f : ℝ → ℝ)
    (hf_def : f = fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r,
      spacelikeAxisHyperbolicTimelikeProfileGen α m t) :
    IsTimelikeKAlphaTranslatorOn α ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  subst hf_def
  let φ : ℝ → ℝ := fun r ↦ (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) :=
    ContinuousOn.rpow_const (by fun_prop) (fun r hr ↦ .inl (ne_of_gt (hb_pos r hr)))
  refine isTimelikeHyperbolic_of_hasDerivAt (ψ := fun r ↦ 1 - φ r) hs ha
    (fun r hr ↦ sub_pos.mpr (hφ_lt r hr))
    (fun r hr ↦ by linarith [Real.rpow_pos_of_pos (hb_pos r hr) (2 * α / (1 - 2 * α))])
    (fun r hr ↦ hasDerivAt_int_profile hab
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub hφ_cont)) hr)
    (fun r hr ↦ (rpow_quad_plus_ode hα h12α (ne_of_gt (lt_of_le_of_lt ha hr.1))
      (hb_pos r hr)).1.differentiableAt.const_sub 1) fun r hr ↦ ?_
  have hode := rpow_quad_plus_ode hα h12α (ne_of_gt (lt_of_le_of_lt ha hr.1)) (hb_pos r hr)
  have hd1 : deriv (fun t ↦ 1 - φ t) r =
      -(-2 * r * (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α))) :=
    (hode.1.const_sub 1).deriv
  have hd2 : deriv (fun t ↦ (m + (2 * α - 1) / (2 * α) * t ^ 2) ^ (2 * α / (1 - 2 * α))) r =
      -2 * r * (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ ((4 * α - 1) / (1 - 2 * α)) :=
    hode.1.deriv
  have h2 := hode.2
  rw [hd2] at h2
  rw [hd1, show 1 - (1 - φ r) = φ r by ring]
  exact h2

/-- Theorem 4.5 (, sufficiency for `α = 1/2`):
`spacelikeAxisHyperbolicTimelikeProfileHalf` generates a timelike `K^(1/2)`-translator on
`(0, ∞)` (`m ≥ 1`) or `(√(log(m⁻²)), ∞)` (`0 < m < 1`). -/
theorem isTimelikeKAlphaTranslatorOn_spacelikeAxis_hyperbolic_half {m c₀ s a b : ℝ}
    (hm : 0 < m) (hdom : (1 ≤ m) ∨ (m < 1 ∧ Real.sqrt (Real.log (m⁻¹ ^ 2)) ≤ a))
    (ha : 0 ≤ a) (hab : a < b) (hs : s ^ 2 = 1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r,
      spacelikeAxisHyperbolicTimelikeProfileHalf m t
    IsTimelikeKAlphaTranslatorOn (1 / 2) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  let φ : ℝ → ℝ := fun r ↦ m⁻¹ ^ 2 * Real.exp (-r ^ 2)
  have hφ_at : ∀ r : ℝ, HasDerivAt φ (-2 * r * φ r) r := fun r ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * r) r := by
      convert (hasDerivAt_sq_poly 0 1 r).neg using 1 <;> [ext t; skip] <;> [simp; ring]
    convert (hsq.exp).const_mul (m⁻¹ ^ 2) using 1; dsimp [φ]; ring
  have hφ_pos : ∀ r ∈ Set.Ioo a b, 0 < φ r := fun r _ ↦ by dsimp [φ]; positivity
  refine isTimelikeHyperbolic_of_hasDerivAt (ψ := fun r ↦ 1 - φ r) hs ha (fun r hr ↦ ?_)
    (fun r hr ↦ by linarith [hφ_pos r hr])
    (fun r hr ↦ hasDerivAt_int_profile hab
      (by unfold spacelikeAxisHyperbolicTimelikeProfileHalf; fun_prop) hr)
    (fun r _ ↦ (hφ_at r).differentiableAt.const_sub 1) fun r hr ↦ ?_
  · have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1; dsimp [φ]; rw [sub_pos, Real.exp_neg]
    have hlt_exp : m⁻¹ ^ 2 < Real.exp (r ^ 2) := by
      rcases hdom with hm1 | ⟨hm_lt, ha_sq⟩
      · have : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
        have : m⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (le_of_lt hm)]
        linarith [Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero (ne_of_gt hr_pos))]
      · have ha_lt := lt_of_le_of_lt ha_sq hr.1
        have hsq_gt := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) ha_lt)).mp ha_lt
        exact (Real.exp_log (by positivity)).symm.trans_lt (Real.exp_lt_exp.mpr hsq_gt)
    calc m⁻¹ ^ 2 * (Real.exp (r ^ 2))⁻¹ < Real.exp (r ^ 2) * (Real.exp (r ^ 2))⁻¹ :=
          mul_lt_mul_of_pos_right hlt_exp (inv_pos.mpr (Real.exp_pos _))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))
  · have hq : -(-2 * r * φ r) / (2 * r * φ r ^ 2) = (φ r)⁻¹ := by
      field_simp [ne_of_gt (lt_of_le_of_lt ha hr.1), ne_of_gt (hφ_pos r hr)]
    rw [((hφ_at r).const_sub 1).deriv, show 1 - (1 - φ r) = φ r by ring, hq]
    exact ⟨by rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, one_div], inv_pos.mpr (hφ_pos r hr)⟩

/-- Theorem 4.5 (, sufficiency for `0 < α < 1/2`):
`spacelikeAxisHyperbolicTimelikeProfileGen` generates a timelike rotational `K^α`-translator
(`\eqref{p21}`) on its maximal domain. -/
theorem isTimelikeKAlphaTranslatorOn_spacelikeAxis_hyperbolic_lt_half {α m c₀ s a b : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / 2) (hm : 0 < m)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.sqrt (2 * α / (1 - 2 * α) * m))
    (hdom : (m ≤ 1) ∨ (1 < m ∧ Real.sqrt (2 * α / (1 - 2 * α) * (m - 1)) ≤ a))
    (hs : s ^ 2 = 1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r,
      spacelikeAxisHyperbolicTimelikeProfileGen α m t
    IsTimelikeKAlphaTranslatorOn α ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos; have h12α_pos : 0 < 1 - 2 * α := by linarith
  have hcoeff_neg : (2 * α - 1) / (2 * α) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hinv_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) h12α_pos
  have hbase_pos : ∀ r ∈ Set.Ioo a b, 0 < m + (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
    have := mul_lt_mul_of_neg_left ((Real.lt_sqrt (le_trans ha (le_of_lt hr.1))).mp
      (lt_of_lt_of_le hr.2 hb)) hcoeff_neg
    have : (2 * α - 1) / (2 * α) * (2 * α / (1 - 2 * α) * m) = -m := by
      field_simp [hα_ne, ne_of_gt h12α_pos]; ring
    linarith
  refine isTimelikeHyperbolic_of_rpow_quad hα_ne (ne_of_gt h12α_pos) ha hab hs hbase_pos
    (fun r hr ↦ Real.rpow_lt_one (le_of_lt (hbase_pos r hr)) ?_ hinv_pos) _ rfl
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  rcases hdom with hm1 | ⟨hm_gt, ha_sq⟩
  · have := mul_neg_of_neg_of_pos hcoeff_neg (sq_pos_of_ne_zero (ne_of_gt hr_pos)); linarith
  · have ha_lt := lt_of_le_of_lt ha_sq hr.1
    have := mul_lt_mul_of_neg_left
      ((Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) ha_lt)).mp ha_lt) hcoeff_neg
    have : (2 * α - 1) / (2 * α) * (2 * α / (1 - 2 * α) * (m - 1)) = 1 - m := by
      field_simp [hα_ne, ne_of_gt h12α_pos]; ring
    linarith

/-- Theorem 4.5 (, sufficiency for `α < 0 ∨ 1/2 < α`):
`spacelikeAxisHyperbolicTimelikeProfileGen` generates a timelike rotational `K^α`-translator
(`\eqref{p21}`) on its maximal domain. -/
theorem isTimelikeKAlphaTranslatorOn_spacelikeAxis_hyperbolic_not_mem_Icc {α m c₀ s a b : ℝ}
    (hα_out : α < 0 ∨ 1 / 2 < α)
    (hdom : (1 ≤ m) ∨ (m < 1 ∧ Real.sqrt (2 * α / (2 * α - 1) * (1 - m)) ≤ a))
    (ha : 0 ≤ a) (hab : a < b) (hs : s ^ 2 = 1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ∫ t in ((a + b) / 2)..r,
      spacelikeAxisHyperbolicTimelikeProfileGen α m t
    IsTimelikeKAlphaTranslatorOn α ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  obtain ⟨hα_ne, h2α_ne, h12α_ne, hcoeff_pos, hinv_pos, hexp_neg⟩ := out_Icc_signs hα_out
  have hbase_gt1 : ∀ r ∈ Set.Ioo a b, 1 < m + (2 * α - 1) / (2 * α) * r ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    rcases hdom with hm1 | ⟨hm_lt, ha_sq⟩
    · have := mul_pos hcoeff_pos (sq_pos_of_ne_zero (ne_of_gt hr_pos)); linarith
    · have ha_lt := lt_of_le_of_lt ha_sq hr.1
      have := mul_lt_mul_of_pos_left
        ((Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) ha_lt)).mp ha_lt) hcoeff_pos
      have : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * (1 - m)) = 1 - m := by
        field_simp [hα_ne, h2α_ne]
      linarith
  exact isTimelikeHyperbolic_of_rpow_quad hα_ne h12α_ne ha hab hs
    (fun r hr ↦ by linarith [hbase_gt1 r hr])
    (fun r hr ↦ Real.rpow_lt_one_of_one_lt_of_neg (hbase_gt1 r hr) hexp_neg) _ rfl

/-! ### 4. Lightlike-Degeneration Extension & Corollary 4.6 -/

/-- Lightlike-degeneration gluing (`main.tex`, line 575): for `0 < α < 1/2` and `0 < m`, at
`r₀ = √(2α/(1 - 2α) m) = √(2α/(2α - 1) (-m))`, the timelike `\eqref{p21}` branch on `(0, r₀)`
(parameter `m`) and the spacelike `\eqref{p21}` branch on `(r₀, ∞)` (parameter `-m < 0`) both
satisfy `f'(r)^2 → 1` as `r → r₀`. -/
theorem spacelikeAxis_hyperbolic_spacelike_timelike_gluing {α m : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / 2) (hm : 0 < m) :
    let r₀ : ℝ := Real.sqrt (2 * α / (1 - 2 * α) * m)
    r₀ = Real.sqrt (2 * α / (2 * α - 1) * (-m)) ∧
      Filter.Tendsto
        (fun r ↦ 1 - (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)))
        (nhdsWithin r₀ (Set.Iio r₀)) (nhds 1) ∧
      Filter.Tendsto
        (fun r ↦ 1 + ((-m) - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)))
        (nhdsWithin r₀ (Set.Ioi r₀)) (nhds 1) := by
  intro r₀; have h12α_pos : 0 < 1 - 2 * α := by linarith
  have hexp_pos : 0 < 2 * α / (1 - 2 * α) := div_pos (by linarith) h12α_pos
  have hzero : m + (2 * α - 1) / (2 * α) * r₀ ^ 2 = 0 := by
    rw [Real.sq_sqrt (le_of_lt (mul_pos hexp_pos hm))]
    field_simp [ne_of_gt hα_pos, ne_of_gt h12α_pos]; ring
  have hc_tm : ContinuousAt
      (fun r ↦ 1 - (m + (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) r₀ :=
    continuousAt_const.sub (ContinuousAt.rpow_const
      (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2)))
      (.inr (le_of_lt hexp_pos)))
  have hc_sp : ContinuousAt
      (fun r ↦ 1 + ((-m) - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) r₀ :=
    continuousAt_const.add (ContinuousAt.rpow_const
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2)))
      (.inr (le_of_lt hexp_pos)))
  refine ⟨?_, ?_, ?_⟩
  · dsimp [r₀]; congr 1; field_simp [ne_of_gt h12α_pos, show 2 * α - 1 ≠ 0 by linarith]; ring
  · simpa [hzero, Real.zero_rpow (ne_of_gt hexp_pos)] using
      hc_tm.tendsto.mono_left nhdsWithin_le_nhds
  · simpa [show (-m) - (2 * α - 1) / (2 * α) * r₀ ^ 2 = 0 by linarith,
      Real.zero_rpow (ne_of_gt hexp_pos)] using hc_sp.tendsto.mono_left nhdsWithin_le_nhds

/-- Corollary 4.6 (, repaired under `K = +f' f'' / (r (1 - f'^2)^2)`): For every
`α ≠ 0`, taking `m = 1` yields a timelike rotational `K^α`-translator parametrized by `\eqref{p21}`
on `(0, b)` meeting the rotation axis orthogonally (`lim_{r → 0⁺} f'(r) = 0`), while `m = 0` leaves
the real domain for `0 < α < 1/2`. -/
theorem exists_orthogonal_axis_timelike_spacelikeAxis_hyperbolic {α c₀ s : ℝ}
    (hα : α ≠ 0) (hs : s ^ 2 = 1) :
    ∃ (b : ℝ) (f : ℝ → ℝ), 0 < b ∧
      IsTimelikeKAlphaTranslatorOn α ![1, 0, 0]
        (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b} ∧
      Filter.Tendsto (deriv f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  by_cases hαh : α = 1 / 2
  · subst hαh
    exact ⟨1, fun r ↦ c₀ + s * ∫ t in ((0 + 1) / 2)..r,
      spacelikeAxisHyperbolicTimelikeProfileHalf 1 t, zero_lt_one,
      isTimelikeKAlphaTranslatorOn_spacelikeAxis_hyperbolic_half zero_lt_one
        (.inl le_rfl) le_rfl zero_lt_one hs,
      tendsto_deriv_int_zero zero_lt_one
        (by unfold spacelikeAxisHyperbolicTimelikeProfileHalf; fun_prop)
        (by unfold spacelikeAxisHyperbolicTimelikeProfileHalf; fun_prop)
        (by simp [spacelikeAxisHyperbolicTimelikeProfileHalf])⟩
  · have h12α_ne : 1 - 2 * α ≠ 0 := fun h ↦ hαh (by linarith)
    have hout_of_not : ¬(0 < α ∧ α < 1 / 2) → α < 0 ∨ 1 / 2 < α := fun h ↦ by
      rcases lt_or_gt_of_ne hα with h1 | h2
      · exact .inl h1
      · exact .inr (lt_of_le_of_ne (not_lt.mp fun h' ↦ h ⟨h2, h'⟩) (Ne.symm hαh))
    let b : ℝ := if 0 < α ∧ α < 1 / 2 then Real.sqrt (2 * α / (1 - 2 * α) * 1) else 1
    have hb_pos : 0 < b := by
      dsimp [b]; split_ifs with h
      · exact Real.sqrt_pos.mpr
          (mul_pos (div_pos (by linarith [h.1]) (by linarith [h.2])) zero_lt_one)
      · exact zero_lt_one
    have hsb : IsTimelikeKAlphaTranslatorOn α ![1, 0, 0]
        (rotSpacelikeAxisHyperbolicParam (fun r ↦ c₀ + s * ∫ t in ((0 + b) / 2)..r,
          spacelikeAxisHyperbolicTimelikeProfileGen α 1 t))
        (rotSpacelikeAxisHyperbolicTimelikeNormal (fun r ↦ c₀ + s * ∫ t in ((0 + b) / 2)..r,
          spacelikeAxisHyperbolicTimelikeProfileGen α 1 t))
        {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 b} ∧
        ∀ r ∈ Set.Ioo 0 b, 0 < 1 + (2 * α - 1) / (2 * α) * r ^ 2 := by
      by_cases hlt : 0 < α ∧ α < 1 / 2
      · have hb_eq : b = Real.sqrt (2 * α / (1 - 2 * α) * 1) := by dsimp [b]; split_ifs; rfl
        refine ⟨isTimelikeKAlphaTranslatorOn_spacelikeAxis_hyperbolic_lt_half hlt.1 hlt.2
          zero_lt_one le_rfl hb_pos (le_of_eq hb_eq) (.inl le_rfl) hs, fun r hr ↦ ?_⟩
        have := mul_lt_mul_of_neg_left ((Real.lt_sqrt (le_of_lt hr.1)).mp (hb_eq ▸ hr.2))
          (div_neg_of_neg_of_pos (by linarith [hlt.2]) (by linarith [hlt.1]) :
            (2 * α - 1) / (2 * α) < 0)
        have : (2 * α - 1) / (2 * α) * (2 * α / (1 - 2 * α) * 1) = -1 := by
          field_simp [hα, h12α_ne]; ring
        linarith
      · obtain ⟨_, _, _, hcoeff_pos, _, _⟩ := out_Icc_signs (hout_of_not hlt)
        refine ⟨isTimelikeKAlphaTranslatorOn_spacelikeAxis_hyperbolic_not_mem_Icc (hout_of_not hlt)
          (.inl le_rfl) le_rfl hb_pos hs, fun r hr ↦ ?_⟩
        have := mul_pos hcoeff_pos (sq_pos_of_ne_zero (ne_of_gt hr.1)); linarith
    exact ⟨b, fun r ↦ c₀ + s * ∫ t in ((0 + b) / 2)..r,
      spacelikeAxisHyperbolicTimelikeProfileGen α 1 t, hb_pos, hsb.1,
      tendsto_deriv_int_zero hb_pos
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
          (ContinuousOn.rpow_const (continuousOn_const.add
            (continuousOn_const.mul (continuousOn_id.pow 2)))
            (fun r hr ↦ .inl (ne_of_gt (hsb.2 r hr))))))
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub
          (ContinuousAt.rpow_const (continuousAt_const.add
            (continuousAt_const.mul (continuousAt_id.pow 2))) (.inl (by norm_num)))))
        (by simp [spacelikeAxisHyperbolicTimelikeProfileGen])⟩

/-! ### 5. Corollary 4.7 (`α = 1/4`): Explicit Closed-Form Solution -/

/-- Explicit closed-form generating curve for timelike rotational `K^(1/4)`-translators with
spacelike axis (`\eqref{p21}`, `m < 1`, repaired sign):
`F(r) = (1/2) (r √(1 - m + r²) + (1 - m) arsinh(r / √(1 - m)))`. -/
noncomputable def spacelikeAxisHyperbolicTimelikeQuarterClosedForm (m r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (1 - m + r ^ 2) + (1 - m) * Real.arsinh (r / Real.sqrt (1 - m)))

/-- Defining equation for `spacelikeAxisHyperbolicTimelikeQuarterClosedForm`. -/
theorem spacelikeAxisHyperbolicTimelikeQuarterClosedForm_def (m r : ℝ) :
    spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r =
      (1 / 2) * (r * Real.sqrt (1 - m + r ^ 2) +
        (1 - m) * Real.arsinh (r / Real.sqrt (1 - m))) := rfl

/-- Derivative of `spacelikeAxisHyperbolicTimelikeQuarterClosedForm m` is `√(1 - m + r²)`
for `m < 1`. -/
theorem hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterClosedForm {m : ℝ} (hm : m < 1) (r : ℝ) :
    HasDerivAt (spacelikeAxisHyperbolicTimelikeQuarterClosedForm m)
      (Real.sqrt (1 - m + r ^ 2)) r := by
  have hm1 : 0 < 1 - m := sub_pos.mpr hm
  have hsq_m_ne : Real.sqrt (1 - m) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1)
  have hrad_pos : 0 < 1 - m + r ^ 2 := by positivity
  have hsq_r_ne : Real.sqrt (1 - m + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - m + t ^ 2) (2 * r) r := by
    convert ((hasDerivAt_id r).fun_mul (hasDerivAt_id r)).const_add (1 - m) using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  have harsinh : HasDerivAt (fun t : ℝ ↦ (1 - m) * Real.arsinh (t / Real.sqrt (1 - m)))
      ((1 - m) / Real.sqrt (1 - m + r ^ 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t / Real.sqrt (1 - m)))
        ((1 / Real.sqrt (1 - m)) / Real.sqrt (1 + (r / Real.sqrt (1 - m)) ^ 2)) r := by
      convert (Real.hasDerivAt_arsinh (r / Real.sqrt (1 - m))).comp r
        ((hasDerivAt_id r).div_const (Real.sqrt (1 - m))) using 1 <;> [ext t; skip] <;> [simp; ring]
    have hsq_comb : Real.sqrt (1 - m) * Real.sqrt (1 + (r / Real.sqrt (1 - m)) ^ 2) =
        Real.sqrt (1 - m + r ^ 2) := by
      rw [← Real.sqrt_mul (le_of_lt hm1)]; congr 1
      field_simp [hsq_m_ne]; rw [Real.sq_sqrt (le_of_lt hm1)]
    convert h1.const_mul (1 - m) using 1; rw [← hsq_comb]
    field_simp [hsq_m_ne, ne_of_gt (Real.sqrt_pos.mpr (by positivity :
      0 < 1 + (r / Real.sqrt (1 - m)) ^ 2))]
  convert (((hasDerivAt_id r).fun_mul (hinner.sqrt (ne_of_gt hrad_pos))).fun_add
    harsinh).const_mul (1 / 2) using 1
  · ext y; dsimp [spacelikeAxisHyperbolicTimelikeQuarterClosedForm]
  · simp only [id_eq]; field_simp [hsq_r_ne]; rw [Real.sq_sqrt (le_of_lt hrad_pos)]; ring

/-- Corollary 4.7 (`α = 1/4`, sufficiency for `0 < m < 1`): On `(0, √m)`,
`f(r) = c₀ + s * spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r` defines a timelike
rotational `K^(1/4)`-translator with spacelike axis (`\eqref{p21}`) and speed `(1, 0, 0)`. -/
theorem timelike_spacelikeAxis_hyperbolic_quarter {m c₀ s a b : ℝ}
    (_hm_pos : 0 < m) (hm_lt : m < 1) (hs : s ^ 2 = 1)
    (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ Real.sqrt m) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r
    IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have hmr : ∀ r ∈ Set.Ioo a b, 0 < m - r ^ 2 := fun r hr ↦ by
    have := (Real.lt_sqrt (le_trans ha (le_of_lt hr.1))).mp (lt_of_lt_of_le hr.2 hb); linarith
  refine isTimelikeHyperbolic_of_hasDerivAt (ψ := fun r ↦ 1 - m + r ^ 2) hs ha
    (fun r hr ↦ by have := lt_of_le_of_lt ha hr.1; positivity)
    (fun r hr ↦ by linarith [hmr r hr])
    (fun r _ ↦ by
      simpa using ((hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterClosedForm hm_lt r).const_mul
        s).const_add c₀)
    (fun r _ ↦ by convert (hasDerivAt_sq_poly (1 - m) 1 r).differentiableAt using 1; ext t; simp)
    fun r hr ↦ ?_
  have hd : deriv (fun t : ℝ ↦ 1 - m + t ^ 2) r = 2 * r := by simp
  have hmr_r : 0 < m - r ^ 2 := hmr r hr
  have hq : 2 * r / (2 * r * (m - r ^ 2) ^ 2) = 1 / (m - r ^ 2) ^ 2 := by
    field_simp [ne_of_gt (lt_of_le_of_lt ha hr.1), ne_of_gt hmr_r]
  rw [hd, show 1 - (1 - m + r ^ 2) = m - r ^ 2 by ring, hq]; refine ⟨?_, by positivity⟩
  rw [one_div, one_div, Real.inv_rpow (sq_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (m - r ^ 2), ← Real.rpow_mul (le_of_lt (hmr r hr))]; norm_num

/-- Logarithmic closed-form generating curve for timelike rotational `K^(1/4)`-translators with
spacelike axis (`\eqref{p21}`, valid across all `m > 0` on
`((if m ≤ 1 then 0 else √(m - 1)), √m)`):
`F(r) = (1/2) (r √(1 - m + r²) + (1 - m) log(r + √(1 - m + r²)))`. -/
noncomputable def spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm (m r : ℝ) : ℝ :=
  (1 / 2) * (r * Real.sqrt (1 - m + r ^ 2) +
    (1 - m) * Real.log (r + Real.sqrt (1 - m + r ^ 2)))

/-- Defining equation for `spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm`. -/
theorem spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm_def (m r : ℝ) :
    spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r =
      (1 / 2) * (r * Real.sqrt (1 - m + r ^ 2) +
        (1 - m) * Real.log (r + Real.sqrt (1 - m + r ^ 2))) := rfl

/-- At `m = 1` and `r ≥ 0`, `spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm 1 r` simplifies
to the parabola `(1/2) r²`. -/
theorem spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm_one {r : ℝ} (hr : 0 ≤ r) :
    spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm 1 r = (1 / 2) * r ^ 2 := by
  rw [spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm_def,
    show (1 : ℝ) - 1 + r ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr]
  ring

/-- Derivative of `spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m` is `√(1 - m + r²)`
whenever `r > 0` and `1 - m + r² > 0`. -/
theorem hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm {m r : ℝ}
    (hr_pos : 0 < r) (hrad : 0 < 1 - m + r ^ 2) :
    HasDerivAt (spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m)
      (Real.sqrt (1 - m + r ^ 2)) r := by
  have hsq_r_ne : Real.sqrt (1 - m + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
  have hsum_pos : 0 < r + Real.sqrt (1 - m + r ^ 2) := by positivity
  have hsum_ne : r + Real.sqrt (1 - m + r ^ 2) ≠ 0 := ne_of_gt hsum_pos
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - m + t ^ 2) (2 * r) r := by
    convert ((hasDerivAt_id r).fun_mul (hasDerivAt_id r)).const_add (1 - m) using 1
    · ext t; simp [sq]
    · simp only [id_eq]; ring
  have hsqrt := hinner.sqrt (ne_of_gt hrad)
  have hlog : HasDerivAt (fun t ↦ Real.log (t + Real.sqrt (1 - m + t ^ 2)))
      (1 / Real.sqrt (1 - m + r ^ 2)) r := by
    convert ((hasDerivAt_id r).fun_add hsqrt).log hsum_ne using 1
    · ext t; simp
    · simp only [id_eq]; field_simp [hsq_r_ne, hsum_ne]; ring
  convert (((hasDerivAt_id r).fun_mul hsqrt).fun_add (hlog.const_mul (1 - m))).const_mul (1 / 2)
    using 1
  · ext y; dsimp [spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm]
  · simp only [id_eq]; field_simp [hsq_r_ne]; rw [Real.sq_sqrt (le_of_lt hrad)]; ring

private lemma hyperbolic_timelike_quarter_bounds {m a b r : ℝ}
    (ha : (if m ≤ 1 then 0 else Real.sqrt (m - 1)) ≤ a) (hb : b ≤ Real.sqrt m)
    (hr : r ∈ Set.Ioo a b) :
    0 < r ∧ 0 < 1 - m + r ^ 2 ∧ 0 < m - r ^ 2 := by
  have ha_nn : 0 ≤ a := by
    split_ifs at ha with hm1
    · exact ha
    · exact le_trans (Real.sqrt_nonneg _) ha
  have hr_pos : 0 < r := lt_of_le_of_lt ha_nn hr.1
  have hmr_pos : 0 < m - r ^ 2 := by
    have := (Real.lt_sqrt (le_of_lt hr_pos)).mp (lt_of_lt_of_le hr.2 hb)
    linarith
  have hrad_pos : 0 < 1 - m + r ^ 2 := by
    by_cases hm1 : m ≤ 1
    · have : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      linarith
    · push Not at hm1
      have ha_sq : Real.sqrt (m - 1) ≤ a := by simpa [not_le.mpr hm1] using ha
      have hsq_lt : Real.sqrt (m - 1) < r := lt_of_le_of_lt ha_sq hr.1
      have hr2_gt : m - 1 < r ^ 2 := by
        calc m - 1 = Real.sqrt (m - 1) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (m - 1), hsq_lt]
      linarith
  exact ⟨hr_pos, hrad_pos, hmr_pos⟩

private lemma quarter_hyperbolic_ode {m a r : ℝ} (ha : 0 ≤ a) (hr : a < r) (hm : 0 < m - r ^ 2) :
    ((2 * r / (2 * r * (m - r ^ 2) ^ 2)) ^ (1 / 4 : ℝ) = 1 / Real.sqrt (m - r ^ 2)) ∧
      0 < 2 * r / (2 * r * (m - r ^ 2) ^ 2) := by
  have hq : 2 * r / (2 * r * (m - r ^ 2) ^ 2) = 1 / (m - r ^ 2) ^ 2 := by
    field_simp [ne_of_gt (lt_of_le_of_lt ha hr), ne_of_gt hm]
  rw [hq]; refine ⟨?_, by positivity⟩
  rw [one_div, one_div, Real.inv_rpow (sq_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (m - r ^ 2), ← Real.rpow_mul (le_of_lt hm)]; norm_num

/-- **Corollary 4.7 (`α = 1/4`, `m = 1` parabola branch)**: on `(0, 1)`, the parabola
`f(r) = c₀ + s * ((1/2) r²)` (`s² = 1`) defines a timelike rotational `K^(1/4)`-translator with
spacelike axis (`\eqref{p21}`) and speed `(1, 0, 0)`. -/
theorem timelike_spacelikeAxis_hyperbolic_quarter_parabola {c₀ s a b : ℝ}
    (hs : s ^ 2 = 1) (ha : 0 ≤ a) (hb : b ≤ 1) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * ((1 / 2) * r ^ 2)
    IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have hmr : ∀ r ∈ Set.Ioo a b, 0 < 1 - r ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    have hr_lt1 : r < 1 := lt_of_lt_of_le hr.2 hb
    nlinarith
  refine isTimelikeHyperbolic_of_hasDerivAt (ψ := fun r ↦ r ^ 2) hs ha
    (fun r hr ↦ sq_pos_of_pos (lt_of_le_of_lt ha hr.1))
    (fun r hr ↦ by linarith [hmr r hr])
    (fun r hr ↦ by
      have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2) * t ^ 2) (Real.sqrt (r ^ 2)) r := by
        rw [Real.sqrt_sq (le_of_lt (lt_of_le_of_lt ha hr.1))]
        simpa using hasDerivAt_sq_poly 0 (1 / 2) r
      simpa using (hquad.const_mul s).const_add c₀)
    (fun r _ ↦ by convert (hasDerivAt_sq_poly 0 1 r).differentiableAt using 1; ext t; simp)
    fun r hr ↦ by
      have hd : deriv (fun t : ℝ ↦ t ^ 2) r = 2 * r := by simp
      rw [hd]; exact quarter_hyperbolic_ode ha hr.1 (hmr r hr)

/-- **Corollary 4.7 (`α = 1/4`, `m > 1` logarithmic/arcosh branch)**: for `m > 1`, `s² = 1`,
`√(m - 1) ≤ a`, and `b ≤ √m`,
`f(r) = c₀ + s * spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r` defines a timelike
rotational `K^(1/4)`-translator (`\eqref{p21}`) on `(√(m - 1), √m)`. -/
theorem timelike_spacelikeAxis_hyperbolic_quarter_gt_one {m c₀ s a b : ℝ}
    (hm : 1 < m) (hs : s ^ 2 = 1) (ha : Real.sqrt (m - 1) ≤ a) (hb : b ≤ Real.sqrt m) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r
    IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have ha' : (if m ≤ 1 then 0 else Real.sqrt (m - 1)) ≤ a := by
    rw [ite_eq_right (not_le.mpr hm)]; exact ha
  have ha_nn : 0 ≤ a := le_trans (Real.sqrt_nonneg _) ha
  refine isTimelikeHyperbolic_of_hasDerivAt (ψ := fun r ↦ 1 - m + r ^ 2) hs ha_nn
    (fun r hr ↦ (hyperbolic_timelike_quarter_bounds ha' hb hr).2.1)
    (fun r hr ↦ by linarith [(hyperbolic_timelike_quarter_bounds ha' hb hr).2.2])
    (fun r hr ↦ by
      obtain ⟨hr_pos, hrad, _⟩ := hyperbolic_timelike_quarter_bounds ha' hb hr
      simpa using ((hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm hr_pos
        hrad).const_mul s).const_add c₀)
    (fun r _ ↦ by convert (hasDerivAt_sq_poly (1 - m) 1 r).differentiableAt using 1; ext t; simp)
    fun r hr ↦ by
      have hd : deriv (fun t : ℝ ↦ 1 - m + t ^ 2) r = 2 * r := by simp
      rw [hd, show 1 - (1 - m + r ^ 2) = m - r ^ 2 by ring]
      exact quarter_hyperbolic_ode ha_nn hr.1 (hyperbolic_timelike_quarter_bounds ha' hb hr).2.2

/-- **Corollary 4.7 (`α = 1/4`, unified sufficiency for all `m > 0`)**: for every `m > 0`, `s² = 1`,
`(if m ≤ 1 then 0 else √(m - 1)) ≤ a`, and `b ≤ √m`,
`f(r) = c₀ + s * spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r` defines a timelike
rotational `K^(1/4)`-translator (`\eqref{p21}`) with speed `(1, 0, 0)`. -/
theorem timelike_spacelikeAxis_hyperbolic_quarter_all {m c₀ s a b : ℝ}
    (hs : s ^ 2 = 1)
    (ha : (if m ≤ 1 then 0 else Real.sqrt (m - 1)) ≤ a) (hb : b ≤ Real.sqrt m) :
    let f : ℝ → ℝ := fun r ↦ c₀ + s * spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r
    IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) (rotSpacelikeAxisHyperbolicTimelikeNormal f)
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b} := by
  have ha_nn : 0 ≤ a := by
    split_ifs at ha with hm1
    · exact ha
    · exact le_trans (Real.sqrt_nonneg _) ha
  refine isTimelikeHyperbolic_of_hasDerivAt (ψ := fun r ↦ 1 - m + r ^ 2) hs ha_nn
    (fun r hr ↦ (hyperbolic_timelike_quarter_bounds ha hb hr).2.1)
    (fun r hr ↦ by linarith [(hyperbolic_timelike_quarter_bounds ha hb hr).2.2])
    (fun r hr ↦ by
      obtain ⟨hr_pos, hrad, _⟩ := hyperbolic_timelike_quarter_bounds ha hb hr
      simpa using ((hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm hr_pos
        hrad).const_mul s).const_add c₀)
    (fun r _ ↦ by convert (hasDerivAt_sq_poly (1 - m) 1 r).differentiableAt using 1; ext t; simp)
    fun r hr ↦ by
      have hd : deriv (fun t : ℝ ↦ 1 - m + t ^ 2) r = 2 * r := by simp
      rw [hd, show 1 - (1 - m + r ^ 2) = m - r ^ 2 by ring]
      exact quarter_hyperbolic_ode ha_nn hr.1 (hyperbolic_timelike_quarter_bounds ha hb hr).2.2

private lemma hyperbolic_timelike_quarter_profile_eq (m r : ℝ) :
    spacelikeAxisHyperbolicTimelikeProfileGen (1 / 4) m r = Real.sqrt (1 - m + r ^ 2) := by
  unfold spacelikeAxisHyperbolicTimelikeProfileGen
  have h1 : (2 * ((1 : ℝ) / 4) - 1) / (2 * ((1 : ℝ) / 4)) = -1 := by norm_num
  have h2 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
  rw [h1, h2, Real.rpow_one]; congr 1; ring

/-- **Corollary 4.7 (`α = 1/4`, necessity / classification)**: every timelike rotational
`K^(1/4)`-translator parametrized by `\eqref{p21}` with speed `(1, 0, 0)` on `(a, b) × (θ₁, θ₂)`
(`0 ≤ a < b`, `θ₁ < θ₂`) has closed-form generating curve
`f(r) = c₀ ± spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r` for some `m > 0` with
`(if m ≤ 1 then 0 else √(m - 1)) ≤ a` and `b ≤ √m`. -/
theorem timelike_spacelikeAxis_hyperbolic_quarter_classification {a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    ∃ m > 0, (if m ≤ 1 then 0 else Real.sqrt (m - 1)) ≤ a ∧ b ≤ Real.sqrt m ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r) := by
  obtain ⟨_, hmid_case, _⟩ :=
    timelike_spacelikeAxis_hyperbolic_classification (by norm_num) ha hab hθ hf1 hf2 hsol
  obtain ⟨m, hm_pos, hb_raw, hdom, c₁, hcases⟩ := hmid_case ⟨by norm_num, by norm_num⟩
  have h1 : 2 * ((1 : ℝ) / 4) / (1 - 2 * ((1 : ℝ) / 4)) = 1 := by norm_num
  have hb : b ≤ Real.sqrt m := by rw [h1, one_mul] at hb_raw; exact hb_raw
  have ha_bound : (if m ≤ 1 then 0 else Real.sqrt (m - 1)) ≤ a := by
    rcases hdom with hm1 | ⟨hm_gt, ha_sq⟩
    · rw [ite_eq_left hm1]; exact ha
    · rw [ite_eq_right (not_le.mpr hm_gt)]; rw [h1, one_mul] at ha_sq; exact ha_sq
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hprim : ∀ r ∈ Set.Ioo a b,
      ∫ t in r₀..r, spacelikeAxisHyperbolicTimelikeProfileGen (1 / 4) m t =
        spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r -
          spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r₀ := by
    intro r hr
    have hsub : Set.uIcc r₀ r ⊆ Set.Ioo a b := by
      rcases le_total r₀ r with h | h
      · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Ioo hr₀.1 hr.2
      · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Ioo hr.1 hr₀.2
    have hcont : ContinuousOn (spacelikeAxisHyperbolicTimelikeProfileGen (1 / 4) m)
        (Set.Ioo a b) := by
      rw [funext (hyperbolic_timelike_quarter_profile_eq m)]; fun_prop
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      (hcont.mono hsub).intervalIntegrable
    rw [hyperbolic_timelike_quarter_profile_eq]
    obtain ⟨hx_pos, hrad, _⟩ := hyperbolic_timelike_quarter_bounds ha_bound hb (hsub hx)
    exact hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm hx_pos hrad
  refine ⟨m, hm_pos, ha_bound, hb, ?_⟩
  rcases hcases with hpos | hneg
  · exact ⟨c₁ - spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r₀,
      Or.inl fun r hr ↦ by rw [hpos r hr, hprim r hr]; ring⟩
  · exact ⟨c₁ + spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r₀,
      Or.inr fun r hr ↦ by rw [hneg r hr, hprim r hr]; ring⟩

/-- **Corollary 4.7 (`α = 1/4`, explicit three-branch classification)**: every timelike rotational
`K^(1/4)`-translator parametrized by `\eqref{p21}` with speed `(1, 0, 0)` on `(a, b) × (θ₁, θ₂)`
(`0 ≤ a < b`, `θ₁ < θ₂`) falls into one of the three explicit parameter branches:
1. `0 < m < 1` (`arsinh` branch `spacelikeAxisHyperbolicTimelikeQuarterClosedForm m` with
   `b ≤ √m`),
2. `m = 1` (parabola `c₀ ± (1/2) r²` on `(0, 1)`, so `b ≤ 1`),
3. `m > 1` (logarithmic/arcosh branch `spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m`
   on `(√(m - 1), √m)`, so `√(m - 1) ≤ a` and `b ≤ √m`). -/
theorem timelike_spacelikeAxis_hyperbolic_quarter_classification_branches {a b θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂) {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsTimelikeKAlphaTranslatorOn (1 / 4) ![1, 0, 0]
      (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    (∃ m, 0 < m ∧ m < 1 ∧ b ≤ Real.sqrt m ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r)) ∨
    (b ≤ 1 ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + (1 / 2) * r ^ 2) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - (1 / 2) * r ^ 2)) ∨
    (∃ m > 1, Real.sqrt (m - 1) ≤ a ∧ b ≤ Real.sqrt m ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ + spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r) ∨
        (∀ r ∈ Set.Ioo a b,
          f r = c₀ - spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r)) := by
  obtain ⟨m, hm_pos, ha_bound, hb, c₀, hcases⟩ :=
    timelike_spacelikeAxis_hyperbolic_quarter_classification ha hab hθ hf1 hf2 hsol
  rcases lt_trichotomy m 1 with hm_lt | rfl | hm_gt
  · left
    let r₀ : ℝ := (a + b) / 2
    have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
    let δ : ℝ → ℝ := fun r ↦ spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r -
      spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r
    have hδ_diff : DifferentiableOn ℝ δ (Set.Ioo a b) := fun r hr ↦ by
      obtain ⟨hr_pos, hrad, _⟩ := hyperbolic_timelike_quarter_bounds ha_bound hb hr
      exact ((hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm hr_pos hrad).fun_sub
        (hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterClosedForm hm_lt r)
          ).differentiableAt.differentiableWithinAt
    have hδ_deriv : ∀ r ∈ Set.Ioo a b, deriv δ r = 0 := fun r hr ↦ by
      obtain ⟨hr_pos, hrad, _⟩ := hyperbolic_timelike_quarter_bounds ha_bound hb hr
      have hd := (hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm hr_pos
        hrad).fun_sub (hasDerivAt_spacelikeAxisHyperbolicTimelikeQuarterClosedForm hm_lt r)
      rw [sub_self] at hd; exact hd.deriv
    have hδ_const : ∀ r ∈ Set.Ioo a b, δ r = δ r₀ := fun r hr ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hδ_diff hδ_deriv hr hr₀
    refine ⟨m, hm_pos, hm_lt, hb, ?_⟩
    rcases hcases with hpos | hneg
    · refine ⟨c₀ + δ r₀, Or.inl fun r hr ↦ ?_⟩
      have hcr : spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r -
          spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r = δ r₀ := hδ_const r hr
      linarith [hpos r hr]
    · refine ⟨c₀ - δ r₀, Or.inr fun r hr ↦ ?_⟩
      have hcr : spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm m r -
          spacelikeAxisHyperbolicTimelikeQuarterClosedForm m r = δ r₀ := hδ_const r hr
      linarith [hneg r hr]
  · right; left
    have hb1 : b ≤ 1 := by simpa using hb
    refine ⟨hb1, c₀, ?_⟩
    rcases hcases with hpos | hneg
    · exact Or.inl fun r hr ↦ by
        rw [hpos r hr,
          spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm_one (le_trans ha (le_of_lt hr.1))]
    · exact Or.inr fun r hr ↦ by
        rw [hneg r hr,
          spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm_one (le_trans ha (le_of_lt hr.1))]
  · right; right
    have ha_sq : Real.sqrt (m - 1) ≤ a := by rwa [ite_eq_right (not_le.mpr hm_gt)] at ha_bound
    exact ⟨m, hm_gt, ha_sq, hb, c₀, hcases⟩

end Papers.arxiv_2202_06131
