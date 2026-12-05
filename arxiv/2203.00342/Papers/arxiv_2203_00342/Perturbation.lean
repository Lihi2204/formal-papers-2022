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

public import Papers.arxiv_2203_00342.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Cosine Bump $\lambda_{\epsilon,\beta}$ and Localized Perturbation $f_{\epsilon,\beta}$

This module formalizes the trigonometric Taylor bounds, the radial cosine bump
`Papers.arxiv_2203_00342.interpBump`, and the localized perturbation objective
`Papers.arxiv_2203_00342.interpFun`, together with its piecewise formula on separated balls,
global Fréchet differentiability, and exact center evaluations from Section 4 and Appendix B of
Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.interpBump`, `Papers.arxiv_2203_00342.interpBump_def`,
  `Papers.arxiv_2203_00342.interpBump_of_lt`, `Papers.arxiv_2203_00342.interpBump_of_ge`,
  `Papers.arxiv_2203_00342.interpBump_of_lt_eq_div_rpow`,
  `Papers.arxiv_2203_00342.interpBump_zero`, `Papers.arxiv_2203_00342.interpBump_nonneg`,
  `Papers.arxiv_2203_00342.interpBump_le_one`, `Papers.arxiv_2203_00342.interpFun`,
  `Papers.arxiv_2203_00342.interpFun_def`,
  `Papers.arxiv_2203_00342.interpFun_of_forall_ge`,
  `Papers.arxiv_2203_00342.interpFun_of_lt`,
  `Papers.arxiv_2203_00342.interpFun_piecewise`,
  `Papers.arxiv_2203_00342.interpFun_apply_center`,
  `Papers.arxiv_2203_00342.differentiable_interpFun`,
  `Papers.arxiv_2203_00342.gradient_interpFun_apply_center`.

## Source correspondence

- `sections/interpolation.tex`:
  `Papers.arxiv_2203_00342.interpBump`, `Papers.arxiv_2203_00342.interpFun`.
- `sections/proof_interpolation.tex`: `Papers.arxiv_2203_00342.interpFun_piecewise`,
  `Papers.arxiv_2203_00342.differentiable_interpFun`,
  `Papers.arxiv_2203_00342.gradient_interpFun_apply_center`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2203_00342

/-! ### Trigonometric Taylor Bounds and Real Power Estimates -/

section TrigAndPowerEstimates

private lemma nonneg_of_hasDerivAt_nonneg (g g' : ℝ → ℝ) (hg0 : g 0 = 0)
    (hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s) (hnonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ g' s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici 0)) :=
    fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt
  have hg_pos : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g s := fun s hs ↦ by
    rw [interior_Ici] at hs
    rw [(hderiv s).deriv]
    exact hnonneg s hs.le
  have h0t := monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont hg_diff hg_pos
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rwa [hg0] at h0t

private lemma hasDerivAt_one_sub_sq_div_two (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2 / 2) (-s) s := by
  have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
    convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1
    push_cast; ring
  exact h2.const_sub 1

private lemma one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) by
    rcases le_total 0 θ with hθ | hθ
    · linarith [h θ hθ]
    · have hneg := h (-θ) (neg_nonneg.mpr hθ)
      simp only [even_two.neg_pow, Real.cos_neg] at hneg; linarith
  intro t ht
  exact nonneg_of_hasDerivAt_nonneg (fun s ↦ Real.cos s - (1 - s ^ 2 / 2))
    (fun s ↦ -Real.sin s - -s) (by simp)
    (fun s ↦ (Real.hasDerivAt_cos s).sub (hasDerivAt_one_sub_sq_div_two s))
    (fun s hs ↦ by linarith [Real.sin_le hs]) ht

private lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_hasDerivAt_nonneg (fun s ↦ Real.sin s - (s - s ^ 3 / 6))
    (fun s ↦ Real.cos s - (1 - s ^ 2 / 2)) (by simp) (fun s ↦ ?_)
    (fun s _ ↦ by linarith [one_sub_sq_div_two_le_cos s]) ht
  · linarith
  · have h3 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 6) (s ^ 2 / 2) s := by
      convert (hasDerivAt_pow 3 s).div_const (6 : ℝ) using 1
      push_cast; ring
    exact (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub h3)

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div (θ : ℝ) :
    Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t by
    rcases le_total 0 θ with hθ | hθ
    · linarith [h θ hθ]
    · have hneg := h (-θ) (neg_nonneg.mpr hθ)
      simp only [even_two.neg_pow, show (-θ) ^ 4 = θ ^ 4 by ring, Real.cos_neg] at hneg; linarith
  intro t ht
  refine nonneg_of_hasDerivAt_nonneg (fun s ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
    (fun s ↦ (-s + s ^ 3 / 6) - -Real.sin s) (by simp) (fun s ↦ ?_)
    (fun s hs ↦ by linarith [sub_cube_div_six_le_sin hs]) ht
  have h4 : HasDerivAt (fun r : ℝ ↦ r ^ 4 / 24) (s ^ 3 / 6) s := by
    convert (hasDerivAt_pow 4 s).div_const (24 : ℝ) using 1
    push_cast; ring
  exact ((hasDerivAt_one_sub_sq_div_two s).add h4).sub (Real.hasDerivAt_cos s)

/-- Internal perturbation estimate for `Papers.arxiv_2203_00342.interpFun`. -/
theorem pi_sq_div_four_sub_pi_pow_four_div_pos :
    0 < Real.pi ^ 2 / 4 - Real.pi ^ 4 / 48 := by
  have hsq_lt : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  rw [show Real.pi ^ 2 / 4 - Real.pi ^ 4 / 48 = Real.pi ^ 2 / 48 * (12 - Real.pi ^ 2) by ring]
  have hpi : 0 < Real.pi := Real.pi_gt_three.trans' (by norm_num)
  positivity

private lemma one_sub_rpow_le_mul_one_sub {β t : ℝ} (hβ : 0 < β) (ht_lo : (1 / 2 : ℝ) ≤ t)
    (ht_hi : t ≤ 1) :
    1 - t ^ β ≤ (β * max ((1 / 2 : ℝ) ^ (β - 1)) 1) * (1 - t) := by
  set K : ℝ := β * max ((1 / 2 : ℝ) ^ (β - 1)) 1
  let g : ℝ → ℝ := fun s ↦ K * s - s ^ β
  have hg_deriv : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, HasDerivAt g (K - β * s ^ (β - 1)) s := fun s hs ↦ by
    have hk : HasDerivAt (fun r : ℝ ↦ K * r) K s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul K
    exact hk.sub (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1])))
  have hg_nonneg : ∀ s ∈ interior (Set.Icc (1 / 2 : ℝ) 1), 0 ≤ deriv g s := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc (1 / 2 : ℝ) 1 := interior_subset hs
    rw [(hg_deriv s hs_mem).deriv]
    have hs_pow_le : s ^ (β - 1) ≤ max ((1 / 2 : ℝ) ^ (β - 1)) 1 := by
      rcases le_total (β - 1) 0 with hle | hge
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hs_mem.1 hle).trans (le_max_left _ _)
      · simpa only [Real.one_rpow] using
          (Real.rpow_le_rpow (by linarith [hs_mem.1]) hs_mem.2 hge).trans (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left hs_pow_le hβ.le]
  have hle := monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) 1)
    (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    hg_nonneg ⟨ht_lo, ht_hi⟩ ⟨by norm_num, le_rfl⟩ ht_hi
  dsimp only [g] at hle; rw [Real.one_rpow] at hle; linarith

/-- Internal perturbation estimate for `Papers.arxiv_2203_00342.interpFun`. -/
theorem self_le_rpow_sq_of_lt_half {β t : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 1) : t ≤ (t ^ β) ^ 2 := by
  rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
  · rw [Real.zero_rpow hβ_pos.ne']; norm_num
  · have h1 := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le (by linarith : 2 * β ≤ 1)
    rwa [Real.rpow_one, mul_comm, Real.rpow_mul ht_pos.le, Real.rpow_two] at h1

end TrigAndPowerEstimates

/-! ### Radial Cosine Bump $\lambda_{\epsilon,\beta}$ and Perturbation Calculus -/

section BumpCalculus

/-- The radial cosine scaling bump $\lambda_{\epsilon,\beta}(u)$, equal to
$\frac{1}{2}(1 + \cos(\pi (u / \epsilon)^\beta))$ for $u < \epsilon$ and $0$ for
$u \ge \epsilon$. -/
noncomputable def interpBump (ε β u : ℝ) : ℝ :=
  if u < ε then (1 + Real.cos (Real.pi * (u / ε) ^ β)) / 2 else 0

/-- Definitional unfolding of `Papers.arxiv_2203_00342.interpBump`. -/
theorem interpBump_def (ε β u : ℝ) :
    interpBump ε β u = if u < ε then (1 + Real.cos (Real.pi * (u / ε) ^ β)) / 2 else 0 := rfl

@[simp, grind =]
theorem interpBump_of_lt {ε β u : ℝ} (h : u < ε) :
    interpBump ε β u = (1 + Real.cos (Real.pi * (u / ε) ^ β)) / 2 := by
  rw [interpBump_def]; split_ifs; rfl

@[simp, grind =]
theorem interpBump_of_ge {ε β u : ℝ} (h : ε ≤ u) : interpBump ε β u = 0 := by
  rw [interpBump_def]; split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge h)
  · rfl

/-- Quotient-of-powers form $\frac{1}{2}(1 + \cos(\pi u^\beta / \epsilon^\beta))$ of
`Papers.arxiv_2203_00342.interpBump` on $[0, \epsilon)$. -/
theorem interpBump_of_lt_eq_div_rpow {ε β u : ℝ} (hu : 0 ≤ u) (h : u < ε) :
    interpBump ε β u = (1 + Real.cos (Real.pi * (u ^ β / ε ^ β))) / 2 := by
  rw [interpBump_of_lt h, Real.div_rpow hu (hu.trans h.le) β]

/-- At the ball center $u = 0$, `interpBump ε β 0 = 1` whenever `0 < ε` and `0 < β`. -/
theorem interpBump_zero {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) : interpBump ε β 0 = 1 := by
  rw [interpBump_of_lt hε, zero_div, Real.zero_rpow hβ.ne', mul_zero, Real.cos_zero]; norm_num

/-- Nonnegativity `0 ≤ interpBump ε β u` for all `ε β u : ℝ`. -/
theorem interpBump_nonneg (ε β u : ℝ) : 0 ≤ interpBump ε β u := by
  rw [interpBump_def]; split_ifs
  · linarith [Real.neg_one_le_cos (Real.pi * (u / ε) ^ β)]
  · exact le_rfl

/-- Upper bound `interpBump ε β u ≤ 1` for all `ε β u : ℝ`. -/
theorem interpBump_le_one (ε β u : ℝ) : interpBump ε β u ≤ 1 := by
  rw [interpBump_def]; split_ifs
  · linarith [Real.cos_le_one (Real.pi * (u / ε) ^ β)]
  · exact zero_le_one

/-- Internal perturbation estimate for `Papers.arxiv_2203_00342.interpFun`. -/
theorem mul_rpow_sq_le_one_sub_interpBump {ε β u : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hu_nonneg : 0 ≤ u) (hu_lt : u < ε) :
    (Real.pi ^ 2 / 4 - Real.pi ^ 4 / 48) * ((u / ε) ^ β) ^ 2 ≤ 1 - interpBump ε β u := by
  rw [interpBump_of_lt hu_lt]
  set s : ℝ := (u / ε) ^ β
  have hs_le := Real.rpow_le_one (div_nonneg hu_nonneg hε.le) ((div_le_one hε).mpr hu_lt.le) hβ.le
  have hs4_le : s ^ 4 ≤ s ^ 2 := by
    have hs2_le : s ^ 2 ≤ 1 := by nlinarith [Real.rpow_nonneg (div_nonneg hu_nonneg hε.le) β]
    nlinarith [sq_nonneg s]
  nlinarith [cos_le_one_sub_sq_div_two_add_pow_four_div (Real.pi * s),
    (by positivity : 0 < Real.pi ^ 4 / 48), show (Real.pi * s) ^ 2 = Real.pi ^ 2 * s ^ 2 by ring,
    show (Real.pi * s) ^ 4 = Real.pi ^ 4 * s ^ 4 by ring]

/-- Internal radial bump derivative helper for `Papers.arxiv_2203_00342.interpFun`. -/
noncomputable def interpBumpDerivCoeff (ε β u : ℝ) : ℝ :=
  if u = 0 ∨ ε ≤ u then 0
  else -(Real.pi * β / 2) * (u / ε) ^ β * Real.sin (Real.pi * (u / ε) ^ β) / u ^ 2

private lemma interpBumpDerivCoeff_of_ge {ε β u : ℝ} (h : ε ≤ u) :
    interpBumpDerivCoeff ε β u = 0 := by
  dsimp only [interpBumpDerivCoeff]; split_ifs with hc
  · rfl
  · exact absurd (Or.inr h) hc

private lemma interpBumpDerivCoeff_of_annulus {ε β u : ℝ} (hu_ne : u ≠ 0) (hu_lt : u < ε) :
    interpBumpDerivCoeff ε β u =
      -(Real.pi * β / 2) * (u / ε) ^ β * Real.sin (Real.pi * (u / ε) ^ β) / u ^ 2 := by
  dsimp only [interpBumpDerivCoeff]; split_ifs with hc
  · exact absurd hc (not_or.mpr ⟨hu_ne, not_le.mpr hu_lt⟩)
  · rfl

section SingleBumpNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def singleBumpTerm (ε β : ℝ) (x₀ v z : E) : ℝ :=
  interpBump ε β ‖z - x₀‖ * inner ℝ v (z - x₀)

/-- Internal radial bump derivative helper for `Papers.arxiv_2203_00342.interpFun`. -/
noncomputable def singleBumpGrad (ε β : ℝ) (x₀ v z : E) : E :=
  interpBump ε β ‖z - x₀‖ • v +
    (interpBumpDerivCoeff ε β ‖z - x₀‖ * inner ℝ v (z - x₀)) • (z - x₀)

/-- Definitional unfolding of `Papers.arxiv_2203_00342.singleBumpGrad`. -/
theorem singleBumpGrad_def (ε β : ℝ) (x₀ v z : E) :
    singleBumpGrad ε β x₀ v z =
      interpBump ε β ‖z - x₀‖ • v +
        (interpBumpDerivCoeff ε β ‖z - x₀‖ * inner ℝ v (z - x₀)) • (z - x₀) := rfl

/-- Vanishing of `Papers.arxiv_2203_00342.singleBumpGrad` at zero tangent vector. -/
@[simp]
theorem singleBumpGrad_zero (ε β : ℝ) (x₀ z : E) :
    singleBumpGrad ε β x₀ 0 z = 0 := by
  simp [singleBumpGrad]

private lemma singleBumpGrad_self {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (x₀ v : E) :
    singleBumpGrad ε β x₀ v x₀ = v := by
  simp [singleBumpGrad, interpBump_zero hε hβ]

private lemma singleBumpGrad_of_ge {ε β : ℝ} {x₀ v z : E} (h : ε ≤ ‖z - x₀‖) :
    singleBumpGrad ε β x₀ v z = 0 := by
  simp [singleBumpGrad, interpBump_of_ge h, interpBumpDerivCoeff_of_ge h]

/-- Internal perturbation estimate for `Papers.arxiv_2203_00342.interpFun`. -/
theorem norm_radial_remainder_le {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) {x₀ v z : E}
    (hu_pos : 0 < ‖z - x₀‖) (hu_lt : ‖z - x₀‖ < ε) :
    ‖(interpBumpDerivCoeff ε β ‖z - x₀‖ * inner ℝ v (z - x₀)) • (z - x₀)‖ ≤
      β * (Real.pi ^ 2 / 2) * ‖v‖ * ((‖z - x₀‖ / ε) ^ β) ^ 2 := by
  set u : ℝ := ‖z - x₀‖
  set s : ℝ := (u / ε) ^ β
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hu_pos hε) β
  have hpi_pos : 0 < Real.pi := Real.pi_gt_three.trans' (by norm_num)
  have hsin_le : |Real.sin (Real.pi * s)| ≤ Real.pi * s := by
    simpa only [abs_of_pos (mul_pos hpi_pos hs_pos)] using Real.abs_sin_le_abs (x := Real.pi * s)
  rw [norm_smul, Real.norm_eq_abs, interpBumpDerivCoeff_of_annulus hu_ne hu_lt]
  have habs : |-(Real.pi * β / 2) * s * Real.sin (Real.pi * s) / u ^ 2 * inner ℝ v (z - x₀)| =
      (Real.pi * β / 2) * s * |Real.sin (Real.pi * s)| * |inner ℝ v (z - x₀)| / u ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_neg,
      abs_of_pos (div_pos (mul_pos hpi_pos hβ) two_pos), abs_of_pos hs_pos,
      abs_of_pos (sq_pos_of_pos hu_pos)]
    ring
  rw [habs]
  have hnum_le : (Real.pi * β / 2) * s * |Real.sin (Real.pi * s)| * |inner ℝ v (z - x₀)| ≤
      (Real.pi * β / 2) * s * (Real.pi * s) * (‖v‖ * u) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsin_le (by positivity))
      (abs_real_inner_le_norm v (z - x₀)) (abs_nonneg _) (by positivity)
  calc (Real.pi * β / 2) * s * |Real.sin (Real.pi * s)| * |inner ℝ v (z - x₀)| / u ^ 2 * u
      ≤ (Real.pi * β / 2) * s * (Real.pi * s) * (‖v‖ * u) / u ^ 2 * u :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le (sq_nonneg u)) hu_pos.le
    _ = β * (Real.pi ^ 2 / 2) * ‖v‖ * s ^ 2 * (u ^ 2 / u ^ 2) := by ring
    _ = β * (Real.pi ^ 2 / 2) * ‖v‖ * s ^ 2 := by rw [div_self (pow_ne_zero 2 hu_ne), mul_one]

end SingleBumpNorm

section SingleBumpGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasFDerivAt_norm_sub_const {x₀ z : E} (hz : z ≠ x₀) :
    HasFDerivAt (fun w : E ↦ ‖w - x₀‖)
      (InnerProductSpace.toDual ℝ E (‖z - x₀‖⁻¹ • (z - x₀))) z := by
  have hpos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hnorm_sq : HasFDerivAt (fun w : E ↦ ‖w - x₀‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (z - x₀))) z := by
    convert ((hasFDerivAt_id z).sub_const x₀).norm_sq using 1
    · rfl
    · ext y; rw [two_smul, two_smul]; simp
  have hsqrt := hnorm_sq.sqrt (pow_ne_zero 2 hpos.ne')
  rw [show (fun w : E ↦ √(‖w - x₀‖ ^ 2)) = fun w : E ↦ ‖w - x₀‖ from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← map_smul, smul_smul] at hsqrt
  convert hsqrt using 2
  field_simp [hpos.ne']

private lemma hasGradientAt_inner_sub_const (x₀ v z : E) :
    HasGradientAt (fun w : E ↦ inner ℝ v (w - x₀)) v z := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  filter_upwards with w
  rw [← inner_sub_right, ← inner_sub_right, show w - x₀ - (z - x₀) - (w - z) = 0 by abel,
    inner_zero_right, norm_zero]
  exact mul_nonneg hη.le (norm_nonneg _)

private lemma hasGradientAt_singleBumpTerm_center {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x₀ v : E) :
    HasGradientAt (singleBumpTerm ε β x₀ v) (singleBumpGrad ε β x₀ v x₀) x₀ := by
  rw [singleBumpGrad_self hε hβ, hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hcont_bump : Filter.Tendsto (fun w : E ↦ interpBump ε β ‖w - x₀‖) (𝓝 x₀) (𝓝 1) := by
    have hfun : (fun u : ℝ ↦ (1 + Real.cos (Real.pi * (u / ε) ^ β)) / 2) ∘
        (fun w : E ↦ ‖w - x₀‖) =ᶠ[𝓝 x₀] fun w : E ↦ interpBump ε β ‖w - x₀‖ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hε] with w hw
      exact (interpBump_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)).symm
    refine Filter.Tendsto.congr' hfun ?_
    have hpow : ContinuousAt (fun u : ℝ ↦ (u / ε) ^ β) 0 :=
      ((continuous_id.div_const ε).continuousAt).rpow_const (Or.inr hβ.le)
    have hphi : ContinuousAt (fun u : ℝ ↦ (1 + Real.cos (Real.pi * (u / ε) ^ β)) / 2) 0 :=
      (continuousAt_const.add (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.mul hpow))).div_const (2 : ℝ)
    have hval : (1 + Real.cos (Real.pi * ((0 : ℝ) / ε) ^ β)) / 2 = 1 := by
      rw [zero_div, Real.zero_rpow hβ.ne', mul_zero, Real.cos_zero]; norm_num
    have hc : Continuous fun w : E ↦ ‖w - x₀‖ := (continuous_id.sub continuous_const).norm
    have hnorm0 : Filter.Tendsto (fun w : E ↦ ‖w - x₀‖) (𝓝 x₀) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hc.continuousAt (x := x₀)).tendsto
    simpa only [Function.comp_def, hval] using hphi.tendsto.comp hnorm0
  have hsmall : ∀ᶠ w : E in 𝓝 x₀, |interpBump ε β ‖w - x₀‖ - 1| * ‖v‖ ≤ η := by
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · filter_upwards with _; rw [← hv0, mul_zero]; exact hη.le
    · have hlim : Filter.Tendsto (fun w : E ↦ |interpBump ε β ‖w - x₀‖ - 1|) (𝓝 x₀) (𝓝 0) := by
        simpa only [sub_self, abs_zero] using
          (hcont_bump.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
      filter_upwards [hlim.eventually (ge_mem_nhds (div_pos hη hv_pos))] with w hw
      exact (mul_le_mul_of_nonneg_right hw hv_pos.le).trans_eq (div_mul_cancel₀ η hv_pos.ne')
  filter_upwards [hsmall] with w hw
  rw [show singleBumpTerm ε β x₀ v w - singleBumpTerm ε β x₀ v x₀ - inner ℝ v (w - x₀) =
      (interpBump ε β ‖w - x₀‖ - 1) * inner ℝ v (w - x₀) by
    simp only [singleBumpTerm, sub_self, inner_zero_right, mul_zero, sub_zero]; ring,
    Real.norm_eq_abs, abs_mul]
  calc |interpBump ε β ‖w - x₀‖ - 1| * |inner ℝ v (w - x₀)|
      ≤ |interpBump ε β ‖w - x₀‖ - 1| * (‖v‖ * ‖w - x₀‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (w - x₀)) (abs_nonneg _)
    _ = (|interpBump ε β ‖w - x₀‖ - 1| * ‖v‖) * ‖w - x₀‖ := by ring
    _ ≤ η * ‖w - x₀‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)

private lemma hasGradientAt_singleBumpTerm_annulus {ε β : ℝ} (hε : 0 < ε) {x₀ v z : E}
    (hu_pos : 0 < ‖z - x₀‖) (hu_lt : ‖z - x₀‖ < ε) :
    HasGradientAt (singleBumpTerm ε β x₀ v) (singleBumpGrad ε β x₀ v z) z := by
  set u : ℝ := ‖z - x₀‖
  have hz_ne : z ≠ x₀ := fun h ↦ by simp [u, h] at hu_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have ht_pos : 0 < u / ε := div_pos hu_pos hε
  let φ : ℝ → ℝ := fun r ↦ (1 + Real.cos (Real.pi * (r / ε) ^ β)) / 2
  have hφ_deriv : HasDerivAt φ (interpBumpDerivCoeff ε β u * u) u := by
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) (1 / ε) u := by
      simpa only [id_eq, one_div] using (hasDerivAt_id u).div_const ε
    have hrpow : HasDerivAt (fun r : ℝ ↦ (r / ε) ^ β) (1 / ε * β * (u / ε) ^ (β - 1)) u :=
      hdiv.rpow_const (Or.inl ht_pos.ne')
    have hcos : HasDerivAt φ (-Real.sin (Real.pi * (u / ε) ^ β) *
        (Real.pi * (1 / ε * β * (u / ε) ^ (β - 1))) / 2) u :=
      (((hrpow.const_mul Real.pi).cos).const_add 1).div_const 2
    convert hcos using 1
    have hrpow_split : (u / ε) ^ β = (u / ε) ^ (β - 1) * (u / ε) := by
      conv_lhs => rw [show β = (β - 1) + 1 by ring]
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    rw [interpBumpDerivCoeff_of_annulus hu_ne hu_lt, hrpow_split]
    field_simp [hu_ne, hε.ne']
  have hcomp_bump : HasFDerivAt (fun w : E ↦ φ ‖w - x₀‖)
      (InnerProductSpace.toDual ℝ E (interpBumpDerivCoeff ε β u • (z - x₀))) z := by
    have hc := HasDerivAt.comp_hasFDerivAt z hφ_deriv (hasFDerivAt_norm_sub_const hz_ne)
    rwa [← map_smul, smul_smul, mul_inv_cancel_right₀ hu_ne] at hc
  have hprod := hcomp_bump.mul (hasGradientAt_inner_sub_const x₀ v z).hasFDerivAt
  have hφ_eq : φ u = interpBump ε β u := (interpBump_of_lt hu_lt).symm
  have hgrad_eq : φ u • InnerProductSpace.toDual ℝ E v +
      inner ℝ v (z - x₀) •
        InnerProductSpace.toDual ℝ E (interpBumpDerivCoeff ε β u • (z - x₀)) =
      InnerProductSpace.toDual ℝ E (singleBumpGrad ε β x₀ v z) := by
    rw [hφ_eq, ← map_smul, ← map_smul, ← map_add, smul_smul, mul_comm (inner ℝ v (z - x₀))]
    rfl
  rw [hgrad_eq] at hprod
  have hopen : IsOpen {w : E | ‖w - x₀‖ < ε} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hev : singleBumpTerm ε β x₀ v =ᶠ[𝓝 z] fun w : E ↦ φ ‖w - x₀‖ * inner ℝ v (w - x₀) := by
    filter_upwards [hopen.mem_nhds hu_lt] with w hw
    simp [singleBumpTerm, φ, interpBump_of_lt hw]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hprod).congr_of_eventuallyEq hev

private lemma hasGradientAt_singleBumpTerm_sphere {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    {x₀ v z : E} (hu_eq : ‖z - x₀‖ = ε) :
    HasGradientAt (singleBumpTerm ε β x₀ v) (singleBumpGrad ε β x₀ v z) z := by
  rw [singleBumpGrad_of_ge hu_eq.ge, hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  set K : ℝ := β * max ((1 / 2 : ℝ) ^ (β - 1)) 1
  set M : ℝ := Real.pi ^ 2 / 4 * (K / ε) ^ 2 * (‖v‖ * ε) + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds z (lt_min (half_pos hε) (div_pos hη hM_pos))] with w hw
  have hw_dist : dist w z < min (ε / 2) (η / M) := Metric.mem_ball.mp hw
  rw [dist_eq_norm, lt_min_iff] at hw_dist
  obtain ⟨hw_lt_half, hw_lt_eta⟩ := hw_dist
  have hw_le_eta : M * ‖w - z‖ ≤ η :=
    (mul_le_mul_of_nonneg_left hw_lt_eta.le hM_pos.le).trans_eq (mul_div_cancel₀ η hM_pos.ne')
  rw [show singleBumpTerm ε β x₀ v z = 0 by simp [singleBumpTerm, interpBump_of_ge hu_eq.ge],
    sub_zero, inner_zero_left, sub_zero, Real.norm_eq_abs]
  rcases le_or_gt ε ‖w - x₀‖ with hw_ge | hw_lt
  · simp [singleBumpTerm, interpBump_of_ge hw_ge, mul_nonneg hη.le (norm_nonneg _)]
  · set u : ℝ := ‖w - x₀‖
    have hsub_le : ε - u ≤ ‖w - z‖ := by
      calc ε - u = ‖z - x₀‖ - ‖w - x₀‖ := by rw [hu_eq]
        _ ≤ ‖(z - x₀) - (w - x₀)‖ := norm_sub_norm_le _ _
        _ = ‖w - z‖ := by rw [show z - x₀ - (w - x₀) = z - w by abel, norm_sub_rev]
    set t : ℝ := u / ε
    have ht_lo : (1 / 2 : ℝ) ≤ t := by rw [div_le_div_iff₀ two_pos hε]; linarith
    have ht_hi : t ≤ 1 := (div_le_one hε).mpr hw_lt.le
    set s : ℝ := t ^ β
    have h1_sub_s_nonneg : 0 ≤ 1 - s :=
      sub_nonneg.mpr (Real.rpow_le_one (by linarith) ht_hi hβ.le)
    have h1_sub_s_le : 1 - s ≤ (K / ε) * ‖w - z‖ := by
      have hmvt : 1 - s ≤ K * (1 - t) := one_sub_rpow_le_mul_one_sub hβ ht_lo ht_hi
      rw [show 1 - t = (ε - u) / ε by dsimp only [t]; field_simp [hε.ne']] at hmvt
      exact hmvt.trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub_le hε.le) (by positivity)).trans_eq (by ring))
    have hbump_le : interpBump ε β u ≤ Real.pi ^ 2 / 4 * (K / ε) ^ 2 * ‖w - z‖ ^ 2 := by
      rw [interpBump_of_lt hw_lt,
        show 1 + Real.cos (Real.pi * s) = 1 - Real.cos (Real.pi * (1 - s)) by
          rw [show Real.pi * s = Real.pi - Real.pi * (1 - s) by ring, Real.cos_pi_sub]; ring]
      have hstep1 : (1 - Real.cos (Real.pi * (1 - s))) / 2 ≤ Real.pi ^ 2 / 4 * (1 - s) ^ 2 := by
        linarith [one_sub_sq_div_two_le_cos (Real.pi * (1 - s)),
          show (Real.pi * (1 - s)) ^ 2 = Real.pi ^ 2 * (1 - s) ^ 2 by ring]
      exact hstep1.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h1_sub_s_nonneg h1_sub_s_le 2) (by positivity)).trans_eq (by ring))
    have hin_le : |inner ℝ v (w - x₀)| ≤ ‖v‖ * ε :=
      (abs_real_inner_le_norm v (w - x₀)).trans
        (mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg v))
    dsimp only [singleBumpTerm]
    rw [abs_mul, abs_of_nonneg (interpBump_nonneg ε β u)]
    calc interpBump ε β u * |inner ℝ v (w - x₀)|
        ≤ (Real.pi ^ 2 / 4 * (K / ε) ^ 2 * ‖w - z‖ ^ 2) * (‖v‖ * ε) :=
          mul_le_mul hbump_le hin_le (abs_nonneg _) (by positivity)
      _ ≤ (M * ‖w - z‖) * ‖w - z‖ := by dsimp only [M]; linarith [sq_nonneg ‖w - z‖]
      _ ≤ η * ‖w - z‖ := mul_le_mul_of_nonneg_right hw_le_eta (norm_nonneg _)

private lemma hasGradientAt_singleBumpTerm_exterior {ε β : ℝ} {x₀ v z : E}
    (hu_gt : ε < ‖z - x₀‖) :
    HasGradientAt (singleBumpTerm ε β x₀ v) (singleBumpGrad ε β x₀ v z) z := by
  rw [singleBumpGrad_of_ge hu_gt.le]
  have hopen : IsOpen {w : E | ε < ‖w - x₀‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hev : singleBumpTerm ε β x₀ v =ᶠ[𝓝 z] fun _ : E ↦ 0 := by
    filter_upwards [hopen.mem_nhds hu_gt] with w hw
    simp [singleBumpTerm, interpBump_of_ge hw.le]
  exact (hasGradientAt_const z (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasGradientAt_singleBumpTerm {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (x₀ v z : E) :
    HasGradientAt (singleBumpTerm ε β x₀ v) (singleBumpGrad ε β x₀ v z) z := by
  rcases eq_or_lt_of_le (norm_nonneg (z - x₀)) with hu0 | hu_pos
  · rw [sub_eq_zero.mp (norm_eq_zero.mp hu0.symm)]
    exact hasGradientAt_singleBumpTerm_center hε hβ x₀ v
  · rcases lt_trichotomy ‖z - x₀‖ ε with hu_lt | hu_eq | hu_gt
    · exact hasGradientAt_singleBumpTerm_annulus hε hu_pos hu_lt
    · exact hasGradientAt_singleBumpTerm_sphere hε hβ hu_eq
    · exact hasGradientAt_singleBumpTerm_exterior hu_gt

end SingleBumpGrad

/-! ### Localized Interpolation Function $f_{\epsilon,\beta}$ -/

section InterpFunSep

private lemma norm_sub_ge_of_sep {E ι : Type*} [NormedAddCommGroup E] {x : ι → E} {ε : ℝ}
    (hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖) {z : E} {i j : ι} (hij : j ≠ i)
    (hz : ‖z - x i‖ < ε) : ε ≤ ‖z - x j‖ := by
  have h2 : 2 * ε ≤ ‖x i - x j‖ := hsep i j hij.symm
  have htri : ‖x i - x j‖ ≤ ‖z - x i‖ + ‖z - x j‖ := by
    rw [show x i - x j = (x i - z) + (z - x j) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (x i) z])
  linarith

end InterpFunSep

section InterpFunEval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The localized interpolation candidate $f_{\epsilon,\beta} : E \to \mathbb{R}$ associated with a
nonempty complete convex minimizer set `Xstar`, parameters `μ, L`, sample points `x : ι → E`,
target gradients `g : ι → E`, ball radius `ε`, and radial exponent `β`:
$$f_{\epsilon,\beta}(z) = \frac{\mu + L}{4}\|z - p(z)\|^2 +
  \sum_i \lambda_{\epsilon,\beta}(\|z - x_i\|)
  \left\langle g_i - \frac{\mu + L}{2}(x_i - p(x_i)),\, z - x_i\right\rangle.$$ -/
noncomputable def interpFun (Xstar : Set E) (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) (μ L : ℝ) (x g : ι → E) (ε β : ℝ) (z : E) : ℝ :=
  (μ + L) / 4 * ‖z - GameTheory.hilbertProjection Xstar hne hcomp hconv z‖ ^ 2 +
    ∑ i : ι, interpBump ε β ‖z - x i‖ *
      inner ℝ (g i - ((μ + L) / 2) •
        (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))) (z - x i)

/-- Definitional unfolding of `Papers.arxiv_2203_00342.interpFun`. -/
theorem interpFun_def (Xstar : Set E) (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) (μ L : ℝ) (x g : ι → E) (ε β : ℝ) (z : E) :
    interpFun Xstar hne hcomp hconv μ L x g ε β z =
      (μ + L) / 4 * ‖z - GameTheory.hilbertProjection Xstar hne hcomp hconv z‖ ^ 2 +
        ∑ i : ι, interpBump ε β ‖z - x i‖ *
          inner ℝ (g i - ((μ + L) / 2) •
            (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))) (z - x i) := rfl

/-- Outside the `ε`-balls around all sample points `x i`, `interpFun` coincides with the pure
squared-distance potential `(μ + L) / 4 * ‖z - p(z)‖ ^ 2`. -/
theorem interpFun_of_forall_ge {Xstar : Set E} (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ} {z : E}
    (hge : ∀ i : ι, ε ≤ ‖z - x i‖) :
    interpFun Xstar hne hcomp hconv μ L x g ε β z =
      (μ + L) / 4 * ‖z - GameTheory.hilbertProjection Xstar hne hcomp hconv z‖ ^ 2 := by
  rw [interpFun_def, Finset.sum_eq_zero fun i _ ↦ by rw [interpBump_of_ge (hge i), zero_mul],
    add_zero]

/-- Inside the `ε`-ball around `x i` under pairwise `2 * ε`-separation, `interpFun` reduces to the
squared-distance potential plus the single localized perturbation centered at `x i`. -/
theorem interpFun_of_lt {Xstar : Set E} (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ}
    (hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖) {i : ι} {z : E} (hz : ‖z - x i‖ < ε) :
    interpFun Xstar hne hcomp hconv μ L x g ε β z =
      (μ + L) / 4 * ‖z - GameTheory.hilbertProjection Xstar hne hcomp hconv z‖ ^ 2 +
        interpBump ε β ‖z - x i‖ *
          inner ℝ (g i - ((μ + L) / 2) •
            (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))) (z - x i) := by
  rw [interpFun_def]; congr 1
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [interpBump_of_ge (norm_sub_ge_of_sep hsep hji hz), zero_mul]

/-- Piecewise characterization of `Papers.arxiv_2203_00342.interpFun` under pairwise `2 *
ε`-separation:
either `∀ i, ε ≤ ‖z - x i‖` and only the quadratic term survives, or there exists a unique `i` with
`‖z - x i‖ < ε` and `interpFun` equals the quadratic term plus the `i`-th bump perturbation. -/
theorem interpFun_piecewise {Xstar : Set E} (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ}
    (hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖) (z : E) :
    (∀ i : ι, ε ≤ ‖z - x i‖ ∧
        interpFun Xstar hne hcomp hconv μ L x g ε β z =
          (μ + L) / 4 * ‖z - GameTheory.hilbertProjection Xstar hne hcomp hconv z‖ ^ 2) ∨
      ∃! i : ι, ‖z - x i‖ < ε ∧
        interpFun Xstar hne hcomp hconv μ L x g ε β z =
          (μ + L) / 4 * ‖z - GameTheory.hilbertProjection Xstar hne hcomp hconv z‖ ^ 2 +
            interpBump ε β ‖z - x i‖ *
              inner ℝ (g i - ((μ + L) / 2) •
                (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))) (z - x i) := by
  by_cases hex : ∃ i : ι, ‖z - x i‖ < ε
  · obtain ⟨i, hi⟩ := hex
    refine Or.inr ⟨i, ⟨hi, interpFun_of_lt hne hcomp hconv hsep hi⟩, fun j ⟨hj, _⟩ ↦ ?_⟩
    by_contra hji
    exact not_lt_of_ge (norm_sub_ge_of_sep hsep hji hi) hj
  · push Not at hex
    exact Or.inl fun i ↦ ⟨hex i, interpFun_of_forall_ge hne hcomp hconv hex⟩

/-- Exact function-value evaluation of `Papers.arxiv_2203_00342.interpFun` at every sample center
`x i` under
`0 < ε` and pairwise `2 * ε`-separation. -/
theorem interpFun_apply_center {Xstar : Set E} (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖) (i : ι) :
    interpFun Xstar hne hcomp hconv μ L x g ε β (x i) =
      (μ + L) / 4 * ‖x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i)‖ ^ 2 := by
  rw [interpFun_of_lt hne hcomp hconv hsep (by simpa using hε : ‖x i - x i‖ < ε),
    sub_self, inner_zero_right, mul_zero, add_zero]

end InterpFunEval

section InterpFunGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

private lemma hasGradientAt_interpFun {Xstar : Set E} (hne : Xstar.Nonempty)
    (hcomp : IsComplete Xstar) (hconv : Convex ℝ Xstar) (μ L : ℝ) (x g : ι → E) {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (z : E) :
    HasGradientAt (interpFun Xstar hne hcomp hconv μ L x g ε β)
      (((μ + L) / 2) • (z - GameTheory.hilbertProjection Xstar hne hcomp hconv z) +
        ∑ i : ι, singleBumpGrad ε β (x i)
          (g i - ((μ + L) / 2) •
            (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))) z) z := by
  have hquad : HasFDerivAt
      (fun w : E ↦ (μ + L) / 4 * ‖w - GameTheory.hilbertProjection Xstar hne hcomp hconv w‖ ^ 2)
      (InnerProductSpace.toDual ℝ E
        (((μ + L) / 2) • (z - GameTheory.hilbertProjection Xstar hne hcomp hconv z))) z := by
    have h1 := (hasGradientAt_const_mul_norm_sub_hilbertProjection_sq hne hcomp hconv
      ((μ + L) / 4) z).hasFDerivAt
    rwa [show 2 * ((μ + L) / 4) = (μ + L) / 2 by ring] at h1
  let v : ι → E := fun i ↦
    g i - ((μ + L) / 2) • (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))
  have hsum : HasFDerivAt (fun w : E ↦ ∑ i : ι, singleBumpTerm ε β (x i) (v i) w)
      (InnerProductSpace.toDual ℝ E (∑ i : ι, singleBumpGrad ε β (x i) (v i) z)) z := by
    rw [map_sum, show (fun w : E ↦ ∑ i : ι, singleBumpTerm ε β (x i) (v i) w) =
      ∑ i ∈ Finset.univ, singleBumpTerm ε β (x i) (v i) by ext w; simp]
    exact HasFDerivAt.sum fun i _ ↦ (hasGradientAt_singleBumpTerm hε hβ (x i) (v i) z).hasFDerivAt
  have htot := hquad.add hsum
  rw [← map_add] at htot
  exact hasGradientAt_iff_hasFDerivAt.mpr htot

/-- Global Fréchet differentiability of `Papers.arxiv_2203_00342.interpFun` on `E` for `0 < ε` and
`0 < β`. -/
theorem differentiable_interpFun {Xstar : Set E} (hne : Xstar.Nonempty) (hcomp : IsComplete Xstar)
    (hconv : Convex ℝ Xstar) (μ L : ℝ) (x g : ι → E) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    Differentiable ℝ (interpFun Xstar hne hcomp hconv μ L x g ε β) :=
  fun z ↦ (hasGradientAt_interpFun hne hcomp hconv μ L x g hε hβ z).differentiableAt

/-- Internal perturbation estimate for `Papers.arxiv_2203_00342.interpFun`. -/
theorem gradient_interpFun_of_forall_ge {Xstar : Set E} (hne : Xstar.Nonempty)
    (hcomp : IsComplete Xstar) (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) {z : E} (hge : ∀ i : ι, ε ≤ ‖z - x i‖) :
    gradient (interpFun Xstar hne hcomp hconv μ L x g ε β) z =
      ((μ + L) / 2) • (z - GameTheory.hilbertProjection Xstar hne hcomp hconv z) := by
  rw [(hasGradientAt_interpFun hne hcomp hconv μ L x g hε hβ z).gradient,
    Finset.sum_eq_zero fun i _ ↦ singleBumpGrad_of_ge (hge i), add_zero]

/-- Internal perturbation estimate for `Papers.arxiv_2203_00342.interpFun`. -/
theorem gradient_interpFun_of_lt {Xstar : Set E} (hne : Xstar.Nonempty)
    (hcomp : IsComplete Xstar) (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖) {i : ι} {z : E}
    (hz : ‖z - x i‖ < ε) :
    gradient (interpFun Xstar hne hcomp hconv μ L x g ε β) z =
      ((μ + L) / 2) • (z - GameTheory.hilbertProjection Xstar hne hcomp hconv z) +
        singleBumpGrad ε β (x i)
          (g i - ((μ + L) / 2) •
            (x i - GameTheory.hilbertProjection Xstar hne hcomp hconv (x i))) z := by
  rw [(hasGradientAt_interpFun hne hcomp hconv μ L x g hε hβ z).gradient]; congr 1
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  exact singleBumpGrad_of_ge (norm_sub_ge_of_sep hsep hji hz)

/-- Exact gradient interpolation at every sample center `x i` under `0 < ε`, `0 < β`, and pairwise
`2 * ε`-separation: `gradient (interpFun ...) (x i) = g i`. -/
theorem gradient_interpFun_apply_center {Xstar : Set E} (hne : Xstar.Nonempty)
    (hcomp : IsComplete Xstar) (hconv : Convex ℝ Xstar) {μ L : ℝ} {x g : ι → E} {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖) (i : ι) :
    gradient (interpFun Xstar hne hcomp hconv μ L x g ε β) (x i) = g i := by
  rw [gradient_interpFun_of_lt hne hcomp hconv hε hβ hsep (by simpa using hε : ‖x i - x i‖ < ε),
    singleBumpGrad_self hε hβ, add_sub_cancel]

end InterpFunGrad

end BumpCalculus

end Papers.arxiv_2203_00342
