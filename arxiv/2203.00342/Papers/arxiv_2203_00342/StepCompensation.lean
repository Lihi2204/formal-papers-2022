module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2203_00342.Algorithms
public import Papers.arxiv_2203_00342.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2203_00342.Separations

/-!
# Unbounded Smooth Convex Suboptimality and Logarithmic Step Compensation

This module formalizes the unboundedness of initial-gradient-normalized suboptimality
`\eqref{eq:rem2}` over smooth convex objectives for every first-order algorithm, together with
the constant-factor gain $c = \frac{L^2}{2(L^2 - \mu^2)}$ and logarithmic step-compensation
identities from Section 5.1 of Guille-Escuret, Ibrahim, Goujaud,
and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.exists_convex_smooth_grad_ratio_gt`,
  `Papers.arxiv_2203_00342.div_twoPhase_rate_bound_eq`,
  `Papers.arxiv_2203_00342.one_lt_two_mul_one_sub_div_sq_iff`,
  `Papers.arxiv_2203_00342.rpow_one_sub_div_sq_add_one_eq_half_iff`.

## Source correspondence

- `sections/lower_bound.tex` (, `\eqref{eq:rem2}`):
  `Papers.arxiv_2203_00342.exists_convex_smooth_grad_ratio_gt`.
- `sections/lower_bound.tex` (, constant-factor step-compensation
  analysis): `Papers.arxiv_2203_00342.div_twoPhase_rate_bound_eq`,
  `Papers.arxiv_2203_00342.one_lt_two_mul_one_sub_div_sq_iff`,
  `Papers.arxiv_2203_00342.rpow_one_sub_div_sq_add_one_eq_half_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2203_00342

/-! ### Unbounded Gradient-Normalized Suboptimality on Smooth Convex Functions -/

section SmoothConvexUnbounded

private noncomputable def smoothConvexRamp (L R t : ℝ) : ℝ :=
  if -R ≤ t then t else t + (L / 2) * (t + R) ^ 2

private def smoothConvexRampDeriv (L R t : ℝ) : ℝ :=
  min 1 (1 + L * (t + R))

private lemma smoothConvexRamp_of_ge {L R t : ℝ} (ht : -R ≤ t) :
    smoothConvexRamp L R t = t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma smoothConvexRamp_of_lt {L R t : ℝ} (ht : t < -R) :
    smoothConvexRamp L R t = t + (L / 2) * (t + R) ^ 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)

private lemma smoothConvexRampDeriv_of_ge {L R t : ℝ} (hL : 0 < L) (ht : -R ≤ t) :
    smoothConvexRampDeriv L R t = 1 :=
  min_eq_left (by nlinarith)

private lemma smoothConvexRampDeriv_of_le {L R t : ℝ} (hL : 0 < L) (ht : t ≤ -R) :
    smoothConvexRampDeriv L R t = 1 + L * (t + R) :=
  min_eq_right (by nlinarith)

private lemma hasDerivAt_smoothConvexRamp {L : ℝ} (hL : 0 < L) (R t : ℝ) :
    HasDerivAt (smoothConvexRamp L R) (smoothConvexRampDeriv L R t) t := by
  rcases lt_trichotomy (-R) t with hgt | rfl | hlt
  · rw [smoothConvexRampDeriv_of_ge hL hgt.le]
    have hev : smoothConvexRamp L R =ᶠ[𝓝 t] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with s hs
      exact smoothConvexRamp_of_ge hs.le
    exact (hasDerivAt_id t).congr_of_eventuallyEq hev
  · rw [smoothConvexRampDeriv_of_ge hL le_rfl, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hL2 : 0 < L / 2 := half_pos hL
    filter_upwards [Metric.ball_mem_nhds (-R) (div_pos hε hL2)] with s hs
    have hdist : |s - -R| ≤ ε / (L / 2) := by
      simpa only [Real.dist_eq] using (Metric.mem_ball.mp hs).le
    have hmul : (L / 2) * |s - -R| ≤ ε :=
      (mul_le_mul_of_nonneg_left hdist hL2.le).trans_eq (mul_div_cancel₀ ε hL2.ne')
    rw [smoothConvexRamp_of_ge le_rfl, smul_eq_mul, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [smoothConvexRamp]
    split_ifs with hge
    · rw [show s - -R - (s - -R) = 0 by ring, abs_zero]
      exact mul_nonneg hε.le (abs_nonneg _)
    · rw [show s + L / 2 * (s + R) ^ 2 - -R - (s - -R) = (L / 2) * (s - -R) ^ 2 by ring,
        abs_mul, abs_of_pos hL2, abs_pow]
      calc (L / 2) * |s - -R| ^ 2 = ((L / 2) * |s - -R|) * |s - -R| := by ring
        _ ≤ ε * |s - -R| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  · rw [smoothConvexRampDeriv_of_le hL hlt.le]
    have hev : smoothConvexRamp L R =ᶠ[𝓝 t] fun s ↦ s + (L / 2) * (s + R) ^ 2 := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with s hs
      exact smoothConvexRamp_of_lt hs
    have hquad : HasDerivAt (fun s : ℝ ↦ s + (L / 2) * (s + R) ^ 2) (1 + L * (t + R)) t := by
      rw [show 1 + L * (t + R) = 1 + (L / 2) * ((2 : ℕ) * (t + R) ^ (2 - 1) * 1) by
        push_cast; ring]
      exact (hasDerivAt_id t).add ((((hasDerivAt_id t).add_const R).pow 2).const_mul (L / 2))
    exact hquad.congr_of_eventuallyEq hev

private lemma convexOn_smoothConvexRamp {L : ℝ} (hL : 0 < L) (R : ℝ) :
    ConvexOn ℝ Set.univ (smoothConvexRamp L R) := by
  have hdiff : Differentiable ℝ (smoothConvexRamp L R) :=
    fun t ↦ (hasDerivAt_smoothConvexRamp hL R t).differentiableAt
  have hderiv : deriv (smoothConvexRamp L R) = smoothConvexRampDeriv L R :=
    funext fun t ↦ (hasDerivAt_smoothConvexRamp hL R t).deriv
  refine Monotone.convexOn_univ_of_deriv hdiff ?_
  rw [hderiv]
  intro t₁ t₂ ht
  exact min_le_min_left 1 (by nlinarith)

private lemma abs_smoothConvexRampDeriv_sub_le {L : ℝ} (hL : 0 < L) (R t₁ t₂ : ℝ) :
    |smoothConvexRampDeriv L R t₁ - smoothConvexRampDeriv L R t₂| ≤ L * |t₁ - t₂| := by
  dsimp only [smoothConvexRampDeriv]
  set a := 1 + L * (t₁ + R)
  set b := 1 + L * (t₂ + R)
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      rcases le_total 1 a with ha | ha <;>
      rcases le_total 1 b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hab : |a - b| = L * |t₁ - t₂| := by
    rw [show a - b = L * (t₁ - t₂) by dsimp only [a, b]; ring, abs_mul, abs_of_pos hL]
  exact hmin.trans_eq hab

private lemma smoothConvexRamp_min_characterization {L : ℝ} (hL : 0 < L) (R t : ℝ) :
    -R - 1 / (2 * L) ≤ smoothConvexRamp L R t ∧
      (smoothConvexRamp L R t ≤ -R - 1 / (2 * L) ↔ t = -R - 1 / L) := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hinv_pos : 0 < 1 / L := one_div_pos.mpr hL
  have h2inv_pos : 0 < 1 / (2 * L) := div_pos one_pos (by positivity)
  have hquad_id : ∀ s : ℝ,
      (s + (L / 2) * (s + R) ^ 2) - (-R - 1 / (2 * L)) = (L / 2) * (s + R + 1 / L) ^ 2 :=
    fun s ↦ by field_simp; ring
  have hlow : -R - 1 / (2 * L) ≤ smoothConvexRamp L R t := by
    dsimp only [smoothConvexRamp]
    split_ifs with ht
    · linarith
    · linarith [hquad_id t, (by positivity : 0 ≤ (L / 2) * (t + R + 1 / L) ^ 2)]
  refine ⟨hlow, ⟨fun hle ↦ ?_, fun hteq ↦ ?_⟩⟩
  · dsimp only [smoothConvexRamp] at hle
    split_ifs at hle with ht
    · linarith
    · have hzero : t + R + 1 / L = 0 := by
        by_contra hne
        linarith [hquad_id t, mul_pos (half_pos hL) (sq_pos_of_ne_zero hne)]
      linarith
  · rw [hteq, smoothConvexRamp_of_lt (by linarith)]
    linarith [hquad_id (-R - 1 / L), show -R - 1 / L + R + 1 / L = 0 by ring]

private lemma hasGradientAt_inner_sub_x₀ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v x₀ z : E) :
    HasGradientAt (fun x : E ↦ inner ℝ v (x - x₀)) v z := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  filter_upwards with w
  rw [← inner_sub_right, ← inner_sub_right, show w - x₀ - (z - x₀) - (w - z) = 0 by abel,
    inner_zero_right, norm_zero]
  exact mul_nonneg hη.le (norm_nonneg _)

private noncomputable def smoothConvexRidge {d : ℕ} (hd : 1 ≤ d) (L R : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothConvexRamp L R (inner ℝ (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) (x - x₀))

private lemma hasGradientAt_smoothConvexRidge {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (R : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    let e₀ := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    HasGradientAt (smoothConvexRidge hd L R x₀)
      (smoothConvexRampDeriv L R (inner ℝ e₀ (x - x₀)) • e₀) x := by
  intro e₀
  have hlin := (hasGradientAt_inner_sub_x₀ e₀ x₀ x).hasFDerivAt
  have h1d := hasDerivAt_smoothConvexRamp hL R (inner ℝ e₀ (x - x₀))
  have hcomp := HasDerivAt.comp_hasFDerivAt x h1d hlin
  rw [← map_smul] at hcomp
  exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

private lemma convexOn_smoothConvexRidge {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (smoothConvexRidge hd L R x₀) := by
  have h1d := convexOn_smoothConvexRamp hL R
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only [smoothConvexRidge]
  rw [haff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact h1d.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma hasLipschitzGrad_smoothConvexRidge {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad L (smoothConvexRidge hd L R x₀)
      (gradient (smoothConvexRidge hd L R x₀)) := by
  let e₀ := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have hdiff : Differentiable ℝ (smoothConvexRidge hd L R x₀) :=
    fun x ↦ (hasGradientAt_smoothConvexRidge hd hL R x₀ x).differentiableAt
  rw [hasLipschitzGrad_gradient_iff hL.le hdiff]
  intro x y
  rw [(hasGradientAt_smoothConvexRidge hd hL R x₀ x).gradient,
    (hasGradientAt_smoothConvexRidge hd hL R x₀ y).gradient, ← sub_smul, norm_smul,
    Real.norm_eq_abs, he₀, mul_one]
  calc |smoothConvexRampDeriv L R (inner ℝ e₀ (x - x₀)) -
          smoothConvexRampDeriv L R (inner ℝ e₀ (y - x₀))|
      ≤ L * |inner ℝ e₀ (x - x₀) - inner ℝ e₀ (y - x₀)| :=
        abs_smoothConvexRampDeriv_sub_le hL R _ _
    _ = L * |inner ℝ e₀ (x - y)| := by
        rw [← inner_sub_right, show x - x₀ - (y - x₀) = x - y by abel]
    _ ≤ L * (‖e₀‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm e₀ (x - y)) hL.le
    _ = L * ‖x - y‖ := by rw [he₀, one_mul]

private lemma globalMinSet_smoothConvexRidge {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let e₀ := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    globalMinSet (smoothConvexRidge hd L R x₀) =
      {x | inner ℝ e₀ (x - x₀) = -R - 1 / L} := by
  intro e₀
  have he₀_in : inner ℝ e₀ e₀ = 1 := by
    rw [real_inner_self_eq_norm_sq,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩, one_pow]
  let yStar : EuclideanSpace ℝ (Fin d) := x₀ + (-R - 1 / L) • e₀
  have hyStar_in : inner ℝ e₀ (yStar - x₀) = -R - 1 / L := by
    dsimp only [yStar]; rw [add_sub_cancel_left, real_inner_smul_right, he₀_in, mul_one]
  have hyStar_val : smoothConvexRidge hd L R x₀ yStar = -R - 1 / (2 * L) :=
    le_antisymm ((smoothConvexRamp_min_characterization hL R _).2.mpr hyStar_in)
      (smoothConvexRamp_min_characterization hL R _).1
  ext x
  rw [mem_globalMinSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ (smoothConvexRamp_min_characterization hL R _).2.mp (hyStar_val ▸ hx yStar),
    fun hx y ↦ ((smoothConvexRamp_min_characterization hL R _).2.mpr hx).trans
      (smoothConvexRamp_min_characterization hL R _).1⟩

private lemma smoothConvexRidge_mem_and_proj {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let e₀ := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    ∃ hf : smoothConvexRidge hd L R x₀ ∈ convexMinClass (EuclideanSpace ℝ (Fin d)),
      ∀ z : EuclideanSpace ℝ (Fin d),
        ‖z - projGlobalMin hf z‖ = |inner ℝ e₀ (z - x₀) + R + 1 / L| := by
  intro e₀
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have he₀_in : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hmin := globalMinSet_smoothConvexRidge hd hL R x₀
  have hf : smoothConvexRidge hd L R x₀ ∈ convexMinClass (EuclideanSpace ℝ (Fin d)) := by
    rw [mem_convexMinClass_iff]
    refine ⟨fun x ↦ (hasGradientAt_smoothConvexRidge hd hL R x₀ x).differentiableAt, ?_,
      convex_globalMinSet_of_convexOn (convexOn_smoothConvexRidge hd hL R x₀)⟩
    rw [hmin]
    refine ⟨x₀ + (-R - 1 / L) • e₀, ?_⟩
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_right, he₀_in, mul_one]
  refine ⟨hf, fun z ↦ ?_⟩
  let p : EuclideanSpace ℝ (Fin d) := z + (-R - 1 / L - inner ℝ e₀ (z - x₀)) • e₀
  have hzp : z - p = (inner ℝ e₀ (z - x₀) + R + 1 / L) • e₀ := by
    dsimp only [p]
    rw [show z - (z + (-R - 1 / L - inner ℝ e₀ (z - x₀)) • e₀) =
        -((-R - 1 / L - inner ℝ e₀ (z - x₀)) • e₀) by abel, ← neg_smul]
    congr 1; ring
  have hp_in : inner ℝ e₀ (p - x₀) = -R - 1 / L := by
    dsimp only [p]
    rw [show z + (-R - 1 / L - inner ℝ e₀ (z - x₀)) • e₀ - x₀ =
        (z - x₀) + (-R - 1 / L - inner ℝ e₀ (z - x₀)) • e₀ by abel,
      inner_add_right, real_inner_smul_right, he₀_in, mul_one]; ring
  have hp_proj : p = projGlobalMin hf z := by
    rw [eq_projGlobalMin_iff hf, hmin]
    refine ⟨hp_in, fun y hy ↦ ?_⟩
    have hyp_orth : inner ℝ e₀ (y - p) = 0 := by
      rw [show y - p = (y - x₀) - (p - x₀) by abel, inner_sub_right, hy, hp_in, sub_self]
    rw [hzp, real_inner_smul_left, hyp_orth, mul_zero]
  rw [← hp_proj, hzp, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]

/-- On `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), the gradient-norm-normalized suboptimality ratio
`‖x_n - x_n^*‖ / ‖∇ f(x₀)‖` has no finite worst-case upper bound over convex `L`-smooth objectives:
for every `0 < L`, first-order algorithm `A`, starting point `x₀`, step index `n`, and bound `M`,
there exists a convex `L`-smooth objective `f ∈ convexMinClass (EuclideanSpace ℝ (Fin d))` with
`gradient f x₀ ≠ 0` such that
`M < ‖firstOrderOrbit A f x₀ n - projGlobalMin hf (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖`. -/
theorem exists_convex_smooth_grad_ratio_gt {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (M : ℝ) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ convexMinClass (EuclideanSpace ℝ (Fin d))),
      ConvexOn ℝ Set.univ f ∧
        TauCeti.HasLipschitzGrad L f (gradient f) ∧
        gradient f x₀ ≠ 0 ∧
        M < ‖firstOrderOrbit A f x₀ n - projGlobalMin hf (firstOrderOrbit A f x₀ n)‖ /
          ‖gradient f x₀‖ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ inner ℝ e₀ (x - x₀)
  have hℓ_grad : ∀ z, gradient ℓ z = e₀ := fun z ↦ (hasGradientAt_inner_sub_x₀ e₀ x₀ z).gradient
  have hrange_ne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let B : ℝ := (Finset.range (n + 1)).sup' hrange_ne fun j ↦ ‖firstOrderOrbit A ℓ x₀ j - x₀‖
  have hB_le : ∀ j ≤ n, ‖firstOrderOrbit A ℓ x₀ j - x₀‖ ≤ B := fun j hj ↦
    Finset.le_sup' (fun k ↦ ‖firstOrderOrbit A ℓ x₀ k - x₀‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let R : ℝ := B + max M 0 + 1
  let f : EuclideanSpace ℝ (Fin d) → ℝ := smoothConvexRidge hd L R x₀
  obtain ⟨hf, hproj_dist⟩ := smoothConvexRidge_mem_and_proj hd hL R x₀
  have h_agree_pt : ∀ j ≤ n,
      f (firstOrderOrbit A ℓ x₀ j) = ℓ (firstOrderOrbit A ℓ x₀ j) ∧
        gradient f (firstOrderOrbit A ℓ x₀ j) = e₀ := fun j hj ↦ by
    set z := firstOrderOrbit A ℓ x₀ j
    have hz_abs : |inner ℝ e₀ (z - x₀)| ≤ B :=
      (abs_real_inner_le_norm e₀ (z - x₀)).trans (by rw [he₀_norm, one_mul]; exact hB_le j hj)
    have hz_ge : -R ≤ inner ℝ e₀ (z - x₀) := by linarith [(abs_le.mp hz_abs).1, le_max_right M 0]
    refine ⟨smoothConvexRamp_of_ge hz_ge, ?_⟩
    rw [(hasGradientAt_smoothConvexRidge hd hL R x₀ z).gradient,
      smoothConvexRampDeriv_of_ge hL hz_ge, one_smul]
  have horbit_eq : ∀ k ≤ n, firstOrderOrbit A f x₀ k = firstOrderOrbit A ℓ x₀ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => intro _; rw [firstOrderOrbit_zero, firstOrderOrbit_zero]
      | succ m =>
        intro hm
        rw [firstOrderOrbit_succ, firstOrderOrbit_succ]
        congr 1; funext j
        have hj_lt : (j : ℕ) < m + 1 := j.2
        have hj_le_n : (j : ℕ) ≤ n := (Nat.le_of_lt_succ hj_lt).trans (Nat.le_of_succ_le hm)
        rw [ih j hj_lt hj_le_n, (h_agree_pt j hj_le_n).1, (h_agree_pt j hj_le_n).2, hℓ_grad]
  have hgrad_x₀ : gradient f x₀ = e₀ := by
    simpa only [firstOrderOrbit_zero] using (h_agree_pt 0 (Nat.zero_le n)).2
  have hgrad_ne : gradient f x₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖gradient f x₀‖ = 0 := by rw [h0, norm_zero]
    rw [hgrad_x₀, he₀_norm] at hn; exact one_ne_zero hn
  refine ⟨f, hf, convexOn_smoothConvexRidge hd hL R x₀,
    hasLipschitzGrad_smoothConvexRidge hd hL R x₀, hgrad_ne, ?_⟩
  rw [hgrad_x₀, he₀_norm, div_one, hproj_dist, horbit_eq n le_rfl]
  have hxn_abs : |inner ℝ e₀ (firstOrderOrbit A ℓ x₀ n - x₀)| ≤ B :=
    (abs_real_inner_le_norm e₀ _).trans (by rw [he₀_norm, one_mul]; exact hB_le n le_rfl)
  have hpos_arg : M < inner ℝ e₀ (firstOrderOrbit A ℓ x₀ n - x₀) + R + 1 / L := by
    dsimp only [R]; linarith [one_div_pos.mpr hL, (abs_le.mp hxn_abs).1, le_max_left M 0]
  exact hpos_arg.trans_le (le_abs_self _)

end SmoothConvexUnbounded

/-! ### Constant-Factor Improvement and Logarithmic Step Compensation -/

section StepCompensation

/-- For `1 ≤ n`, `0 < μ < L`, and `gNorm ≠ 0`, the ratio between the `n`-step rate expression
`(1 - μ ^ 2 / L ^ 2) ^ n * (gNorm ^ 2 / (2 * μ ^ 2))` and the two-phase squared-distance upper bound
`gNorm ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ (n - 1)` equals `2 * (1 - μ ^ 2 / L ^ 2)`, which is
`(L ^ 2 / (2 * (L ^ 2 - μ ^ 2)))⁻¹`. -/
theorem div_twoPhase_rate_bound_eq {n : ℕ} (hn : 1 ≤ n) {μ L gNorm : ℝ} (hμ : 0 < μ)
    (hμL : μ < L) (hg : gNorm ≠ 0) :
    ((1 - μ ^ 2 / L ^ 2) ^ n * (gNorm ^ 2 / (2 * μ ^ 2))) /
        (gNorm ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ (n - 1)) =
      2 * (1 - μ ^ 2 / L ^ 2) ∧
      2 * (1 - μ ^ 2 / L ^ 2) = (L ^ 2 / (2 * (L ^ 2 - μ ^ 2)))⁻¹ := by
  have hL : 0 < L := hμ.trans hμL
  have hL_ne : L ≠ 0 := hL.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hsub_pos : 0 < L ^ 2 - μ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hμL hμ.le two_ne_zero)
  have hq_pos : 0 < 1 - μ ^ 2 / L ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hL)]
    exact pow_lt_pow_left₀ hμL hμ.le two_ne_zero
  have hpow_split : (1 - μ ^ 2 / L ^ 2) ^ n =
      (1 - μ ^ 2 / L ^ 2) ^ (n - 1) * (1 - μ ^ 2 / L ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  have hpow_ne : (1 - μ ^ 2 / L ^ 2) ^ (n - 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
  have hg2_ne : gNorm ^ 2 ≠ 0 := pow_ne_zero 2 hg
  refine ⟨?_, ?_⟩
  · rw [hpow_split]; field_simp; ring
  · field_simp [hsub_pos.ne']

/-- For `0 < μ < L`, the constant-factor gain `2 * (1 - μ ^ 2 / L ^ 2)` exceeds `1` (equivalently,
`L ^ 2 / (2 * (L ^ 2 - μ ^ 2)) < 1`) if and only if `Real.sqrt 2 < L / μ`. -/
theorem one_lt_two_mul_one_sub_div_sq_iff {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    (1 < 2 * (1 - μ ^ 2 / L ^ 2) ↔ Real.sqrt 2 < L / μ) ∧
      (L ^ 2 / (2 * (L ^ 2 - μ ^ 2)) < 1 ↔ Real.sqrt 2 < L / μ) := by
  have hL : 0 < L := hμ.trans hμL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hsub_pos : 0 < L ^ 2 - μ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hμL hμ.le two_ne_zero)
  have hsqrt_iff : 2 * μ ^ 2 < L ^ 2 ↔ Real.sqrt 2 < L / μ := by
    rw [Real.sqrt_lt' (div_pos hL hμ), div_pow, lt_div_iff₀ hμ2]
  refine ⟨?_, ?_⟩
  · rw [← hsqrt_iff]
    constructor <;> intro h
    · have hm := mul_lt_mul_of_pos_right h hL2
      have hexp : 2 * (1 - μ ^ 2 / L ^ 2) * L ^ 2 = 2 * L ^ 2 - 2 * μ ^ 2 := by
        field_simp [hL.ne']
      linarith
    · rw [show 2 * (1 - μ ^ 2 / L ^ 2) = (2 * L ^ 2 - 2 * μ ^ 2) / L ^ 2 by
        field_simp [hL.ne'], one_lt_div hL2]
      linarith
  · rw [div_lt_one (mul_pos two_pos hsub_pos), ← hsqrt_iff]
    constructor <;> intro h <;> linarith

/-- Logarithmic step-compensation equivalence: for `0 < μ < L` (so `0 < 1 - μ ^ 2 / L ^ 2 < 1` and
`Real.log (1 - μ ^ 2 / L ^ 2) < 0`) and any `t : ℝ`, `(1 - μ ^ 2 / L ^ 2) ^ (t + 1) = 1 / 2` holds
if and only if `t = -Real.log 2 / Real.log (1 - μ ^ 2 / L ^ 2) - 1`. -/
theorem rpow_one_sub_div_sq_add_one_eq_half_iff {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (t : ℝ) :
    (1 - μ ^ 2 / L ^ 2) ^ (t + 1) = (1 / 2 : ℝ) ↔
      t = -Real.log 2 / Real.log (1 - μ ^ 2 / L ^ 2) - 1 := by
  have hL : 0 < L := hμ.trans hμL
  set q : ℝ := 1 - μ ^ 2 / L ^ 2
  have hq_pos : 0 < q := by
    dsimp only [q]
    rw [sub_pos, div_lt_one (sq_pos_of_pos hL)]
    exact pow_lt_pow_left₀ hμL hμ.le two_ne_zero
  have hq_lt_one : q < 1 := by
    dsimp only [q]; linarith [div_pos (sq_pos_of_pos hμ) (sq_pos_of_pos hL)]
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq_pos hq_lt_one).ne
  refine ⟨fun hpow ↦ ?_, fun ht ↦ ?_⟩
  · have hlog := congrArg Real.log hpow
    rw [Real.log_rpow hq_pos, one_div, Real.log_inv] at hlog
    linarith [(eq_div_iff hlog_ne).mpr hlog]
  · have ht1 : t + 1 = -Real.log 2 / Real.log q := by linarith
    rw [ht1, Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlog_ne, ← Real.log_inv,
      Real.exp_log (inv_pos.mpr two_pos), one_div]

end StepCompensation

end Papers.arxiv_2203_00342
