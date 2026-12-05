module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v1),
   https://arxiv.org/abs/2204.00875v1, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The Involution KL–TV Lower Bound Function $B(w) = 2 w \mathrm{artanh}(w)$

This module defines and analyzes the lower-bound function $B(w) = 2 w \tanh^{-1}(w)$ appearing in
Domingos S. P. Salazar, *Lower bound for entropy production rate in stochastic systems far from
equilibrium* (`arXiv:2204.00875v1`), together with its extended-nonnegative variant, logistic
parameterization, first and second derivatives, strict convexity, inverse function $B^{-1}$, and
tightness comparisons against Pinsker's inequality, the Bretagnolle–Huber inequality, and the
fourth-order Taylor minorant $2 w^2 + \frac{2}{3} w^4$.

## Main declarations

* `Papers.arxiv_2204_00875.involutionKLBound`: $B(w) = 2 w \mathrm{artanh}(w)$.
* `Papers.arxiv_2204_00875.logisticHalf`: $\sigma(a) = e^{a/2} / (e^{a/2} + e^{-a/2})$ and
  the two-level identity `(p - (1 - p)) * log (p / (1 - p)) = involutionKLBound |2 * p - 1|`.
* `Papers.arxiv_2204_00875.hasDerivAt_involutionKLBound`,
  `Papers.arxiv_2204_00875.hasDerivAt_involutionKLBoundDeriv`,
  `Papers.arxiv_2204_00875.strictConvexOn_involutionKLBound_Ioo`,
  `Papers.arxiv_2204_00875.convexOn_involutionKLBound_Ico`,
  `Papers.arxiv_2204_00875.strictMonoOn_involutionKLBound`: monotonicity and strict convexity
  on `(-1, 1)` and `[0, 1)`.
* `Papers.arxiv_2204_00875.involutionKLBoundInv`: the functional inverse $B^{-1}$ on `[0, ∞)`.
* `Papers.arxiv_2204_00875.two_mul_sq_le_involutionKLBound`,
  `Papers.arxiv_2204_00875.neg_log_one_sub_sq_le_involutionKLBound`,
  `Papers.arxiv_2204_00875.two_mul_sq_add_two_thirds_pow_four_le_involutionKLBound`:
  comparisons with Pinsker's and Bretagnolle–Huber's bounds.
* `Papers.arxiv_2204_00875.eInvolutionKLBound`: `ℝ≥0∞`-valued extension taking `∞` for `1 ≤ w`.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v1`):
* Eqs. (4), (5), (11), (12): `involutionKLBound`, `logisticHalf`,
  `sub_mul_log_div_eq_involutionKLBound`, `strictConvexOn_involutionKLBound_Ioo`,
  `convexOn_involutionKLBound_Ico`.
* Remarks and Eq. (23) Taylor expansion: `two_mul_sq_le_involutionKLBound`,
  `neg_log_one_sub_sq_le_involutionKLBound`,
  `two_mul_sq_add_two_thirds_pow_four_le_involutionKLBound`,
  `exists_pinsker_gt_bretagnolleHuber`, `exists_bretagnolleHuber_gt_pinsker`.
* Eq. (36)–(38) (Appendix): `involutionKLBound_tanh_half`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open Filter Real Set
open scoped ENNReal Topology

/-! ### Core definition and algebraic identities -/

/-- The lower-bound function $B(w) = 2 w \mathrm{artanh}(w)$ on `ℝ`. -/
noncomputable def involutionKLBound (w : ℝ) : ℝ := 2 * w * Real.artanh w

/-- Definitional unfolding of `involutionKLBound`. -/
theorem involutionKLBound_def (w : ℝ) : involutionKLBound w = 2 * w * Real.artanh w := by rfl

/-- Evaluation at `0`: `B(0) = 0`. -/
@[simp, grind =]
theorem involutionKLBound_zero : involutionKLBound 0 = 0 := by
  simp [involutionKLBound_def]

/-- Evenness of `involutionKLBound`: `B(-w) = B(w)`. -/
@[simp, grind =]
theorem involutionKLBound_neg (w : ℝ) : involutionKLBound (-w) = involutionKLBound w := by
  simp [involutionKLBound_def, Real.artanh_neg_eq_neg_artanh]

/-- Absolute-value invariance of `involutionKLBound`: `B(|w|) = B(w)`. -/
@[simp, grind =]
theorem involutionKLBound_abs (w : ℝ) : involutionKLBound |w| = involutionKLBound w := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_nonpos hw, involutionKLBound_neg]

/-- Nonnegativity of `involutionKLBound` on all of `ℝ`. -/
theorem involutionKLBound_nonneg (w : ℝ) : 0 ≤ involutionKLBound w := by
  rw [← involutionKLBound_abs, involutionKLBound_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg w))
    (Real.artanh_nonneg (abs_nonneg w))

/-- Strict positivity of `involutionKLBound w` for `w ∈ (-1, 1) \ {0}`. -/
theorem involutionKLBound_pos_of_mem_Ioo_ne_zero {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) (hw0 : w ≠ 0) :
    0 < involutionKLBound w := by
  rw [← involutionKLBound_abs, involutionKLBound_def]
  have habs : |w| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hw0, abs_lt.mpr hw⟩
  exact mul_pos (mul_pos (by norm_num) habs.1) (Real.artanh_pos habs)

/-- Logarithmic representation `B(w) = w * log ((1 + w) / (1 - w))` on `[-1, 1]`. -/
theorem involutionKLBound_eq_mul_log_div {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) :
    involutionKLBound w = w * Real.log ((1 + w) / (1 - w)) := by
  rw [involutionKLBound_def, Real.artanh_eq_half_log hw]
  ring

/-- Hyperbolic-tangent evaluation `B(tanh (|x| / 2)) = |x| * tanh (|x| / 2)`. -/
theorem involutionKLBound_tanh_half (x : ℝ) :
    involutionKLBound (Real.tanh (|x| / 2)) = |x| * Real.tanh (|x| / 2) := by
  rw [involutionKLBound_def, Real.artanh_tanh]
  ring

/-- The symmetric logistic map $\sigma(a) = e^{a/2} / (e^{a/2} + e^{-a/2})$. -/
noncomputable def logisticHalf (a : ℝ) : ℝ :=
  Real.exp (a / 2) / (Real.exp (a / 2) + Real.exp (-(a / 2)))

/-- Definitional unfolding of `logisticHalf`. -/
theorem logisticHalf_def (a : ℝ) :
    logisticHalf a = Real.exp (a / 2) / (Real.exp (a / 2) + Real.exp (-(a / 2))) := by rfl

/-- Positivity and strict upper bound `logisticHalf a ∈ (0, 1)`. -/
theorem logisticHalf_mem_Ioo (a : ℝ) : logisticHalf a ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < Real.exp (a / 2) := Real.exp_pos _
  have hm : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  rw [logisticHalf_def]
  refine ⟨div_pos hp (add_pos hp hm), ?_⟩
  rw [div_lt_one (add_pos hp hm)]
  linarith

/-- Complementary value `1 - logisticHalf a = logisticHalf (-a)`. -/
theorem one_sub_logisticHalf (a : ℝ) : 1 - logisticHalf a = logisticHalf (-a) := by
  have hp : 0 < Real.exp (a / 2) := Real.exp_pos _
  have hm : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  have hden : Real.exp (a / 2) + Real.exp (-(a / 2)) ≠ 0 := (add_pos hp hm).ne'
  rw [logisticHalf_def, logisticHalf_def, show -(a : ℝ) / 2 = -(a / 2) by ring, neg_neg]
  field_simp [hden]
  ring

/-- Difference `logisticHalf a - (1 - logisticHalf a) = tanh (a / 2)`. -/
theorem logisticHalf_sub_one_sub (a : ℝ) :
    logisticHalf a - (1 - logisticHalf a) = Real.tanh (a / 2) := by
  rw [one_sub_logisticHalf, logisticHalf_def, logisticHalf_def, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  have hden : Real.exp (a / 2) + Real.exp (-(a / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [show -a / 2 = -(a / 2) by ring, neg_neg]
  field_simp [hden]
  ring

/-- Log-odds identity `log (logisticHalf a / (1 - logisticHalf a)) = a`. -/
theorem log_logisticHalf_div_one_sub (a : ℝ) :
    Real.log (logisticHalf a / (1 - logisticHalf a)) = a := by
  have hden1 : Real.exp (a / 2) + Real.exp (-(a / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [one_sub_logisticHalf, logisticHalf_def, logisticHalf_def,
    show -a / 2 = -(a / 2) by ring, neg_neg, add_comm (Real.exp (-(a / 2)))]
  rw [div_div_div_cancel_right₀ hden1, ← Real.exp_sub, show a / 2 - -(a / 2) = a by ring,
    Real.log_exp]

/-- For every `p ∈ (0, 1)`, there is `a : ℝ` with `logisticHalf a = p`. -/
theorem exists_logisticHalf_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ a : ℝ, logisticHalf a = p := by
  refine ⟨Real.log (p / (1 - p)), ?_⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hdiv : 0 < p / (1 - p) := div_pos hp.1 h1p
  have hexp_mul : Real.exp (Real.log (p / (1 - p)) / 2) *
      Real.exp (Real.log (p / (1 - p)) / 2) = p / (1 - p) := by
    rw [← Real.exp_add, add_halves, Real.exp_log hdiv]
  have hexp_neg : Real.exp (-(Real.log (p / (1 - p)) / 2)) =
      (Real.exp (Real.log (p / (1 - p)) / 2))⁻¹ := Real.exp_neg _
  rw [logisticHalf_def, hexp_neg]
  have he_pos : 0 < Real.exp (Real.log (p / (1 - p)) / 2) := Real.exp_pos _
  field_simp [he_pos.ne']
  rw [sq, hexp_mul]
  field_simp [h1p.ne']
  ring

/-- Two-level pair identity: `(p - (1 - p)) * log (p / (1 - p)) = B(|2 * p - 1|)`
for all `p ∈ (0, 1)`. -/
theorem sub_mul_log_div_eq_involutionKLBound {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (p - (1 - p)) * Real.log (p / (1 - p)) = involutionKLBound |2 * p - 1| := by
  obtain ⟨a, rfl⟩ := exists_logisticHalf_eq hp
  rw [logisticHalf_sub_one_sub, log_logisticHalf_div_one_sub,
    show 2 * logisticHalf a - 1 = logisticHalf a - (1 - logisticHalf a) by ring,
    logisticHalf_sub_one_sub, involutionKLBound_abs, involutionKLBound_def, Real.artanh_tanh]
  ring

/-! ### Derivatives, strict monotonicity, and strict convexity -/

/-- First derivative of `involutionKLBound` on `(-1, 1)`. -/
noncomputable def involutionKLBoundDeriv (w : ℝ) : ℝ :=
  2 * Real.artanh w + 2 * w / (1 - w ^ 2)

/-- Definitional unfolding of `involutionKLBoundDeriv`. -/
theorem involutionKLBoundDeriv_def (w : ℝ) :
    involutionKLBoundDeriv w = 2 * Real.artanh w + 2 * w / (1 - w ^ 2) := by rfl

/-- `involutionKLBound` has derivative `involutionKLBoundDeriv w` at every `w ∈ (-1, 1)`. -/
theorem hasDerivAt_involutionKLBound {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt involutionKLBound (involutionKLBoundDeriv w) w := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 w := by
    simpa using (hasDerivAt_id w).const_mul 2
  have h2 : HasDerivAt Real.artanh (1 - w ^ 2)⁻¹ w := Real.hasDerivAt_artanh hw
  have hmul : HasDerivAt (fun x : ℝ ↦ (2 * x) * Real.artanh x)
      (2 * Real.artanh w + (2 * w) * (1 - w ^ 2)⁻¹) w := h1.mul h2
  have heq : (fun x : ℝ ↦ (2 * x) * Real.artanh x) = involutionKLBound := by
    ext x; rw [involutionKLBound_def]
  rw [heq] at hmul
  convert hmul using 1
  rw [involutionKLBoundDeriv_def, div_eq_mul_inv]

/-- `involutionKLBoundDeriv` has derivative `4 / (1 - w^2)^2` at every `w ∈ (-1, 1)`. -/
theorem hasDerivAt_involutionKLBoundDeriv {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt involutionKLBoundDeriv (4 / (1 - w ^ 2) ^ 2) w := by
  have hden : 1 - w ^ 2 ≠ 0 := by nlinarith [hw.1, hw.2]
  have hA : HasDerivAt (fun x : ℝ ↦ 2 * Real.artanh x) (2 * (1 - w ^ 2)⁻¹) w :=
    (Real.hasDerivAt_artanh hw).const_mul 2
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 w := by
    simpa using (hasDerivAt_id w).const_mul 2
  have hq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * w)) w := by
    simpa using ((hasDerivAt_pow 2 w).const_sub 1)
  have hB : HasDerivAt (fun x : ℝ ↦ (2 * x) / (1 - x ^ 2))
      ((2 * (1 - w ^ 2) - (2 * w) * (-(2 * w))) / (1 - w ^ 2) ^ 2) w :=
    hnum.div hq hden
  have hsum := hA.add hB
  have heq : ((fun x : ℝ ↦ 2 * Real.artanh x) + fun x : ℝ ↦ 2 * x / (1 - x ^ 2)) =
      involutionKLBoundDeriv := by
    ext x; simp [involutionKLBoundDeriv_def]
  rw [heq] at hsum
  convert hsum using 1
  field_simp [hden]
  ring

/-- Continuity of `involutionKLBound` on `(-1, 1)`. -/
theorem continuousOn_involutionKLBound : ContinuousOn involutionKLBound (Ioo (-1 : ℝ) 1) :=
  fun _ hx ↦ (hasDerivAt_involutionKLBound hx).continuousAt.continuousWithinAt

/-- Strict positivity of `involutionKLBoundDeriv` on `(0, 1)`. -/
theorem involutionKLBoundDeriv_pos {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    0 < involutionKLBoundDeriv w := by
  have hden : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  rw [involutionKLBoundDeriv_def]
  exact add_pos (mul_pos (by norm_num) (Real.artanh_pos hw))
    (div_pos (mul_pos (by norm_num) hw.1) hden)

/-- `involutionKLBoundDeriv` is strictly increasing on `(-1, 1)`. -/
theorem strictMonoOn_involutionKLBoundDeriv :
    StrictMonoOn involutionKLBoundDeriv (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_involutionKLBoundDeriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_involutionKLBoundDeriv hx).deriv]
    have hden : (1 - x ^ 2) ^ 2 > 0 := sq_pos_of_ne_zero (by nlinarith [hx.1, hx.2])
    exact div_pos (by norm_num) hden

/-- Strict convexity of `involutionKLBound` on `(-1, 1)`. -/
theorem strictConvexOn_involutionKLBound_Ioo :
    StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) involutionKLBound := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo (-1 : ℝ) 1)
    continuousOn_involutionKLBound ?_
  rw [interior_Ioo]
  refine strictMonoOn_involutionKLBoundDeriv.congr fun x hx ↦ ?_
  exact (hasDerivAt_involutionKLBound hx).deriv.symm

/-- Strict convexity of `involutionKLBound` on `[0, 1)`. -/
theorem strictConvexOn_involutionKLBound_Ico :
    StrictConvexOn ℝ (Ico (0 : ℝ) 1) involutionKLBound :=
  strictConvexOn_involutionKLBound_Ioo.subset (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    (convex_Ico 0 1)

/-- Convexity of `involutionKLBound` on `[0, 1)`. -/
theorem convexOn_involutionKLBound_Ico :
    ConvexOn ℝ (Ico (0 : ℝ) 1) involutionKLBound :=
  strictConvexOn_involutionKLBound_Ico.convexOn

/-- Strict monotonicity of `involutionKLBound` on `[0, 1)`. -/
theorem strictMonoOn_involutionKLBound : StrictMonoOn involutionKLBound (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
  · exact continuousOn_involutionKLBound.mono (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_involutionKLBound ⟨by linarith [hx.1], hx.2⟩).deriv]
    exact involutionKLBoundDeriv_pos hx

/-- Monotonicity comparison for `involutionKLBound` on `[0, 1)`. -/
theorem involutionKLBound_le_involutionKLBound_iff {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    involutionKLBound x ≤ involutionKLBound y ↔ x ≤ y :=
  strictMonoOn_involutionKLBound.le_iff_le hx hy

/-- Strict monotonicity comparison for `involutionKLBound` on `[0, 1)`. -/
theorem involutionKLBound_lt_involutionKLBound_iff {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    involutionKLBound x < involutionKLBound y ↔ x < y :=
  strictMonoOn_involutionKLBound.lt_iff_lt hx hy

/-! ### Comparisons with Pinsker, Bretagnolle–Huber, and quartic Taylor bounds -/

/-- Pinsker comparison: `2 * w ^ 2 ≤ B(w)` for all `w ∈ (-1, 1)`. -/
theorem two_mul_sq_le_involutionKLBound {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    2 * w ^ 2 ≤ involutionKLBound w := by
  rw [← involutionKLBound_abs, involutionKLBound_def, show 2 * w ^ 2 = 2 * |w| * |w| by
    rw [← sq_abs]; ring]
  have habs : |w| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg w, abs_lt.mpr hw⟩
  exact mul_le_mul_of_nonneg_left (Real.self_le_artanh habs.1 habs.2)
    (mul_nonneg (by norm_num) habs.1)

/-- Strict Pinsker improvement: `2 * w ^ 2 < B(w)` for `w ∈ (-1, 1) \ {0}`. -/
theorem two_mul_sq_lt_involutionKLBound {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) (hw0 : w ≠ 0) :
    2 * w ^ 2 < involutionKLBound w := by
  have habs_pos : 0 < |w| := abs_pos.mpr hw0
  have habs_lt : |w| < 1 := abs_lt.mpr hw
  have hmem : |w| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, habs_lt⟩
  have hsub : uIcc (0 : ℝ) |w| ⊆ Ioo (-1 : ℝ) 1 :=
    Set.ordConnected_Ioo.uIcc_subset (by norm_num) hmem
  have hsubIcc : Icc (0 : ℝ) |w| ⊆ Ioo (-1 : ℝ) 1 := by
    rw [← uIcc_of_le habs_pos.le]
    exact hsub
  have hlt_artanh : |w| < Real.artanh |w| := by
    rw [← Real.integral_one_sub_sq_inv_eq_artanh hmem]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2)⁻¹) (Icc (0 : ℝ) |w|) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
      have ht' := hsubIcc ht
      nlinarith [ht'.1, ht'.2]
    have hdiff : ∀ t ∈ Ioc (0 : ℝ) |w|, (1 : ℝ) ≤ (1 - t ^ 2)⁻¹ := fun t ht ↦ by
      have ht' := hsubIcc ⟨ht.1.le, ht.2⟩
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      exact (one_le_inv₀ hpos).2 (by nlinarith [ht.1])
    have hstrict : (1 : ℝ) < (1 - |w| ^ 2)⁻¹ := by
      have hpos : 0 < 1 - |w| ^ 2 := by nlinarith [habs_pos, habs_lt]
      exact (one_lt_inv₀ hpos).2 (by nlinarith [sq_pos_of_pos habs_pos])
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      habs_pos continuousOn_const hcont hdiff ⟨|w|, ⟨habs_pos.le, le_rfl⟩, hstrict⟩
    simpa using hlt_int
  rw [← involutionKLBound_abs, involutionKLBound_def, show 2 * w ^ 2 = 2 * |w| * |w| by
    rw [← sq_abs]; ring]
  exact mul_lt_mul_of_pos_left hlt_artanh (mul_pos (by norm_num) habs_pos)

/-- Bretagnolle–Huber comparison: `-log (1 - w ^ 2) ≤ B(w)` for all `w ∈ (-1, 1)`.
Its difference has derivative `2 * artanh w ≥ 0` on `[0, 1)`. -/
theorem neg_log_one_sub_sq_le_involutionKLBound {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    -Real.log (1 - w ^ 2) ≤ involutionKLBound w := by
  let g : ℝ → ℝ := fun t ↦ involutionKLBound t + Real.log (1 - t ^ 2)
  suffices hg : 0 ≤ g |w| by
    have h_abs : g |w| = involutionKLBound w + Real.log (1 - w ^ 2) := by
      simp [g, sq_abs]
    linarith
  have habs_lt : |w| < 1 := abs_lt.mpr hw
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) |w|) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 |w|) ?_ ?_ ?_
    · refine ContinuousOn.add (continuousOn_involutionKLBound.mono fun t ht ↦
        ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 habs_lt⟩) ?_
      refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
      have ht_lt : t < 1 := lt_of_le_of_lt ht.2 habs_lt
      nlinarith [ht.1, ht_lt]
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_trans ht.2 habs_lt⟩
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) (-(2 * t) / (1 - t ^ 2)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_sub 1).log hden
      have hadd := (hasDerivAt_involutionKLBound ht_mem).add hlog
      have heq : (involutionKLBound + fun x : ℝ ↦ Real.log (1 - x ^ 2)) = g := by
        ext x; simp [g]
      rw [heq] at hadd
      exact hadd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_trans ht.2 habs_lt⟩
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) (-(2 * t) / (1 - t ^ 2)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_sub 1).log hden
      have hderiv := (hasDerivAt_involutionKLBound ht_mem).add hlog
      have heq : (involutionKLBound + fun x : ℝ ↦ Real.log (1 - x ^ 2)) = g := by
        ext x; simp [g]
      rw [heq] at hderiv
      rw [hderiv.deriv, involutionKLBoundDeriv_def]
      have hsimpl : 2 * Real.artanh t + 2 * t / (1 - t ^ 2) + -(2 * t) / (1 - t ^ 2) =
          2 * Real.artanh t := by ring
      rw [hsimpl]
      exact mul_nonneg (by norm_num) (Real.artanh_nonneg ht.1.le)
  have hg0 : g 0 = 0 := by simp [g]
  rw [← hg0]
  exact hg_mono ⟨le_rfl, abs_nonneg w⟩ ⟨abs_nonneg w, le_rfl⟩ (abs_nonneg w)

/-- Strict Bretagnolle–Huber improvement: `-log (1 - w ^ 2) < B(w)` for `w ∈ (-1, 1) \ {0}`. -/
theorem neg_log_one_sub_sq_lt_involutionKLBound {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) (hw0 : w ≠ 0) :
    -Real.log (1 - w ^ 2) < involutionKLBound w := by
  let g : ℝ → ℝ := fun t ↦ involutionKLBound t + Real.log (1 - t ^ 2)
  suffices hg : 0 < g |w| by
    have h_abs : g |w| = involutionKLBound w + Real.log (1 - w ^ 2) := by
      simp [g, sq_abs]
    linarith
  have habs_pos : 0 < |w| := abs_pos.mpr hw0
  have habs_lt : |w| < 1 := abs_lt.mpr hw
  have hg_strict : StrictMonoOn g (Icc (0 : ℝ) |w|) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 |w|) ?_ ?_
    · refine ContinuousOn.add (continuousOn_involutionKLBound.mono fun t ht ↦
        ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 habs_lt⟩) ?_
      refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
      have ht_lt : t < 1 := lt_of_le_of_lt ht.2 habs_lt
      nlinarith [ht.1, ht_lt]
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_trans ht.2 habs_lt⟩
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) (-(2 * t) / (1 - t ^ 2)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_sub 1).log hden
      have hderiv := (hasDerivAt_involutionKLBound ht_mem).add hlog
      have heq : (involutionKLBound + fun x : ℝ ↦ Real.log (1 - x ^ 2)) = g := by
        ext x; simp [g]
      rw [heq] at hderiv
      rw [hderiv.deriv, involutionKLBoundDeriv_def]
      have hsimpl : 2 * Real.artanh t + 2 * t / (1 - t ^ 2) + -(2 * t) / (1 - t ^ 2) =
          2 * Real.artanh t := by ring
      rw [hsimpl]
      exact mul_pos (by norm_num) (Real.artanh_pos ⟨ht.1, lt_trans ht.2 habs_lt⟩)
  have hg0 : g 0 = 0 := by simp [g]
  rw [← hg0]
  exact hg_strict ⟨le_rfl, habs_pos.le⟩ ⟨habs_pos.le, le_rfl⟩ habs_pos

/-- Fourth-order Taylor lower bound `2 * w ^ 2 + 2 / 3 * w ^ 4 ≤ B(w)` on `(-1, 1)`
(matching Eq. (23) of the paper). -/
theorem two_mul_sq_add_two_thirds_pow_four_le_involutionKLBound {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    2 * w ^ 2 + 2 / 3 * w ^ 4 ≤ involutionKLBound w := by
  let h : ℝ → ℝ := fun t ↦ involutionKLBound t - (2 * t ^ 2 + 2 / 3 * t ^ 4)
  let h' : ℝ → ℝ := fun t ↦ involutionKLBoundDeriv t - (4 * t + 8 / 3 * t ^ 3)
  suffices hh : 0 ≤ h |w| by
    have h_abs : h |w| = involutionKLBound w - (2 * w ^ 2 + 2 / 3 * w ^ 4) := by
      simp [h, sq_abs, show |w| ^ 4 = w ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs,
        ← pow_mul]]
    linarith
  have habs_lt : |w| < 1 := abs_lt.mpr hw
  have hderiv_at : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hp2 := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have hp4 := (hasDerivAt_pow 4 t).const_mul (2 / 3 : ℝ)
    have hsub := (hasDerivAt_involutionKLBound ht).sub (hp2.add hp4)
    have heq : (involutionKLBound - ((fun y ↦ 2 * y ^ 2) + fun y ↦ 2 / 3 * y ^ 4)) = h := by
      ext x; simp [h]
    rw [heq] at hsub
    convert hsub using 1
    simp [h']
    ring
  have hh'_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt h' (4 * t ^ 4 * (3 - 2 * t ^ 2) / (1 - t ^ 2) ^ 2) t := fun t ht ↦ by
    have h1 := (hasDerivAt_id t).const_mul (4 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (8 / 3 : ℝ)
    have hsub := (hasDerivAt_involutionKLBoundDeriv ht).sub (h1.add h3)
    have heq : (involutionKLBoundDeriv - ((fun y ↦ 4 * id y) + fun y ↦ 8 / 3 * y ^ 3)) = h' := by
      ext x; simp [h']
    rw [heq] at hsub
    convert hsub using 1
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [hden]
    ring
  have hh'_nonneg : ∀ t ∈ Icc (0 : ℝ) |w|, 0 ≤ h' t := fun t ht ↦ by
    have hh'_mono : MonotoneOn h' (Icc (0 : ℝ) |w|) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 |w|) ?_ ?_ ?_
      · exact fun x hx ↦ (hh'_deriv x ⟨by linarith [hx.1],
          lt_of_le_of_lt hx.2 habs_lt⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hh'_deriv x ⟨by linarith [hx.1],
          lt_trans hx.2 habs_lt⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], lt_trans hx.2 habs_lt⟩
        rw [(hh'_deriv x hx_mem).deriv]
        have h3 : 0 ≤ 3 - 2 * x ^ 2 := by nlinarith [hx_mem.1, hx_mem.2]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx.1.le 4)) h3)
          (sq_nonneg _)
    have hh'0 : h' 0 = 0 := by simp [h', involutionKLBoundDeriv_def]
    rw [← hh'0]
    exact hh'_mono ⟨le_rfl, abs_nonneg w⟩ ht ht.1
  have hh_mono : MonotoneOn h (Icc (0 : ℝ) |w|) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 |w|) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv_at x ⟨by linarith [hx.1],
        lt_of_le_of_lt hx.2 habs_lt⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv_at x ⟨by linarith [hx.1],
        lt_trans hx.2 habs_lt⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], lt_trans hx.2 habs_lt⟩
      rw [(hderiv_at x hx_mem).deriv]
      exact hh'_nonneg x ⟨hx.1.le, hx.2.le⟩
  have hh0 : h 0 = 0 := by simp [h]
  rw [← hh0]
  exact hh_mono ⟨le_rfl, abs_nonneg w⟩ ⟨abs_nonneg w, le_rfl⟩ (abs_nonneg w)

/-- Near equilibrium (`w = 1/2`), Pinsker's bound `2 * w ^ 2` exceeds Bretagnolle–Huber's
`-log (1 - w ^ 2)`, while `B(w)` strictly exceeds both (Fig. 1 inset). -/
theorem exists_pinsker_gt_bretagnolleHuber :
    ∃ w ∈ Ioo (0 : ℝ) 1,
      -Real.log (1 - w ^ 2) < 2 * w ^ 2 ∧ 2 * w ^ 2 < involutionKLBound w := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_,
    two_mul_sq_lt_involutionKLBound ⟨by norm_num, by norm_num⟩ (by norm_num)⟩
  have hlog : Real.log (4 / 3 : ℝ) < 1 / 2 := by
    have hlt : (4 / 3 : ℝ) < Real.exp (1 / 2) := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  have hval : -Real.log (1 - (1 / 2 : ℝ) ^ 2) = Real.log (4 / 3 : ℝ) := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  linarith

/-- Far from equilibrium (`w = 99/100`), Bretagnolle–Huber's `-log (1 - w ^ 2)` exceeds
Pinsker's `2 * w ^ 2`, while `B(w)` strictly exceeds both (Fig. 1 inset). -/
theorem exists_bretagnolleHuber_gt_pinsker :
    ∃ w ∈ Ioo (0 : ℝ) 1,
      2 * w ^ 2 < -Real.log (1 - w ^ 2) ∧ -Real.log (1 - w ^ 2) < involutionKLBound w := by
  refine ⟨99 / 100, ⟨by norm_num, by norm_num⟩, ?_,
    neg_log_one_sub_sq_lt_involutionKLBound ⟨by norm_num, by norm_num⟩ (by norm_num)⟩
  have hexp : 1 - (99 / 100 : ℝ) ^ 2 < Real.exp (-2) := by
    have hhalf := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hpow := pow_le_pow_left₀ (by norm_num) hhalf 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog : 2 < -Real.log (1 - (99 / 100 : ℝ) ^ 2) := by
    have hlt := (Real.log_lt_iff_lt_exp (by norm_num : 0 < 1 - (99 / 100 : ℝ) ^ 2)).mpr hexp
    linarith
  linarith

/-! ### Inverse function $B^{-1} : [0, \infty) \to [0, 1)$ -/

/-- For any `y ≥ 0`, there is a unique `w ∈ [0, 1)` with `involutionKLBound w = y`. -/
theorem existsUnique_involutionKLBound_eq {y : ℝ} (hy : 0 ≤ y) :
    ∃! w : ℝ, w ∈ Ico (0 : ℝ) 1 ∧ involutionKLBound w = y := by
  have hw_big : ∃ b ∈ Ico (0 : ℝ) 1, y ≤ involutionKLBound b := by
    let b : ℝ := √(1 - Real.exp (-y))
    have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
    have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    have hsub_nn : 0 ≤ 1 - Real.exp (-y) := sub_nonneg.mpr hexp_le
    have hb_lt : b < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    refine ⟨b, ⟨Real.sqrt_nonneg _, hb_lt⟩, ?_⟩
    have hb_nn : 0 ≤ √(1 - Real.exp (-y)) := Real.sqrt_nonneg _
    have hbh := neg_log_one_sub_sq_le_involutionKLBound ⟨by linarith, hb_lt⟩
    have hsq : b ^ 2 = 1 - Real.exp (-y) := Real.sq_sqrt hsub_nn
    rw [hsq, show 1 - (1 - Real.exp (-y)) = Real.exp (-y) by ring, Real.log_exp] at hbh
    linarith
  obtain ⟨b, hb_mem, hyb⟩ := hw_big
  have hcont : ContinuousOn involutionKLBound (Icc (0 : ℝ) b) :=
    continuousOn_involutionKLBound.mono fun t ht ↦
      ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hb_mem.2⟩
  have hy_mem : y ∈ Icc (involutionKLBound 0) (involutionKLBound b) := by
    rw [involutionKLBound_zero]
    exact ⟨hy, hyb⟩
  obtain ⟨w, hw_mem, hweq⟩ := intermediate_value_Icc hb_mem.1 hcont hy_mem
  refine ⟨w, ⟨⟨hw_mem.1, lt_of_le_of_lt hw_mem.2 hb_mem.2⟩, hweq⟩, ?_⟩
  rintro w' ⟨hw'_mem, hw'_eq⟩
  exact strictMonoOn_involutionKLBound.injOn hw'_mem
    ⟨hw_mem.1, lt_of_le_of_lt hw_mem.2 hb_mem.2⟩ (hw'_eq.trans hweq.symm)

/-- Functional inverse $B^{-1} : \mathbb{R} \to [0, 1)$ of `involutionKLBound` on `[0, ∞)`
(defaulting to `0` for `y < 0`). -/
noncomputable def involutionKLBoundInv (y : ℝ) : ℝ := by
  classical
  exact if hy : 0 ≤ y then (existsUnique_involutionKLBound_eq hy).choose else 0

/-- When `y < 0`, `involutionKLBoundInv y = 0`. -/
theorem involutionKLBoundInv_of_neg {y : ℝ} (hy : y < 0) : involutionKLBoundInv y = 0 := by
  classical
  rw [involutionKLBoundInv, dite_eq_right (not_le.mpr hy)]

/-- Membership `involutionKLBoundInv y ∈ [0, 1)` for all `y : ℝ`. -/
theorem involutionKLBoundInv_mem_Ico (y : ℝ) : involutionKLBoundInv y ∈ Ico (0 : ℝ) 1 := by
  classical
  by_cases hy : 0 ≤ y
  · rw [involutionKLBoundInv, dite_eq_left hy]
    exact (existsUnique_involutionKLBound_eq hy).choose_spec.1.1
  · rw [involutionKLBoundInv, dite_eq_right hy]
    exact ⟨le_rfl, zero_lt_one⟩

/-- Right-inverse identity `B(B⁻¹(y)) = y` for `y ≥ 0`. -/
@[simp]
theorem involutionKLBound_involutionKLBoundInv {y : ℝ} (hy : 0 ≤ y) :
    involutionKLBound (involutionKLBoundInv y) = y := by
  classical
  rw [involutionKLBoundInv, dite_eq_left hy]
  exact (existsUnique_involutionKLBound_eq hy).choose_spec.1.2

/-- Left-inverse identity `B⁻¹(B(w)) = w` for `w ∈ [0, 1)`. -/
@[simp]
theorem involutionKLBoundInv_involutionKLBound {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    involutionKLBoundInv (involutionKLBound w) = w := by
  have hB : 0 ≤ involutionKLBound w := involutionKLBound_nonneg w
  exact (strictMonoOn_involutionKLBound.injOn
    (involutionKLBoundInv_mem_Ico (involutionKLBound w)) hw
    (involutionKLBound_involutionKLBoundInv hB))

/-- `B⁻¹(0) = 0`. -/
@[simp, grind =]
theorem involutionKLBoundInv_zero : involutionKLBoundInv 0 = 0 := by
  simpa only [involutionKLBound_zero] using
    involutionKLBoundInv_involutionKLBound (w := 0) ⟨le_rfl, zero_lt_one⟩

/-- Order equivalence `w ≤ B⁻¹(y) ↔ B(w) ≤ y` for `w ∈ [0, 1)` and `y ≥ 0`. -/
theorem le_involutionKLBoundInv_iff {w y : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ y) :
    w ≤ involutionKLBoundInv y ↔ involutionKLBound w ≤ y := by
  rw [← involutionKLBound_le_involutionKLBound_iff hw (involutionKLBoundInv_mem_Ico y),
    involutionKLBound_involutionKLBoundInv hy]

/-- Order equivalence `B⁻¹(y) ≤ w ↔ y ≤ B(w)` for `w ∈ [0, 1)` and `y ≥ 0`. -/
theorem involutionKLBoundInv_le_iff {w y : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ y) :
    involutionKLBoundInv y ≤ w ↔ y ≤ involutionKLBound w := by
  rw [← involutionKLBound_le_involutionKLBound_iff (involutionKLBoundInv_mem_Ico y) hw,
    involutionKLBound_involutionKLBoundInv hy]

/-- Strict monotonicity of `B⁻¹` on `[0, ∞)`. -/
theorem strictMonoOn_involutionKLBoundInv : StrictMonoOn involutionKLBoundInv (Ici (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← involutionKLBound_lt_involutionKLBound_iff (involutionKLBoundInv_mem_Ico y₁)
    (involutionKLBoundInv_mem_Ico y₂), involutionKLBound_involutionKLBoundInv hy₁,
    involutionKLBound_involutionKLBoundInv hy₂]
  exact hlt

/-! ### Extended-nonnegative bound `eInvolutionKLBound` -/

/-- Extended-nonnegative lower-bound function on `[0, 1]`, taking `ENNReal.ofReal (B w)` for
`w < 1` and `∞` for `1 ≤ w`. -/
noncomputable def eInvolutionKLBound (w : ℝ) : ℝ≥0∞ :=
  ⨅ (_ : w < 1), ENNReal.ofReal (involutionKLBound w)

/-- Definitional unfolding of `eInvolutionKLBound`. -/
theorem eInvolutionKLBound_def (w : ℝ) :
    eInvolutionKLBound w = ⨅ (_ : w < 1), ENNReal.ofReal (involutionKLBound w) := by rfl

/-- Evaluation of `eInvolutionKLBound` for `w < 1`. -/
theorem eInvolutionKLBound_of_lt_one {w : ℝ} (hw : w < 1) :
    eInvolutionKLBound w = ENNReal.ofReal (involutionKLBound w) := by
  rw [eInvolutionKLBound_def, ciInf_pos hw]

/-- Evaluation of `eInvolutionKLBound` for `1 ≤ w`. -/
theorem eInvolutionKLBound_of_one_le {w : ℝ} (hw : 1 ≤ w) : eInvolutionKLBound w = ∞ := by
  rw [eInvolutionKLBound_def, iInf_neg (not_lt.mpr hw)]

/-- `eInvolutionKLBound 0 = 0`. -/
@[simp, grind =]
theorem eInvolutionKLBound_zero : eInvolutionKLBound 0 = 0 := by
  rw [eInvolutionKLBound_of_lt_one zero_lt_one, involutionKLBound_zero, ENNReal.ofReal_zero]

/-- Monotonicity of `eInvolutionKLBound` on `[0, ∞)`. -/
theorem eInvolutionKLBound_monoOn : MonotoneOn eInvolutionKLBound (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  by_cases hy1 : y < 1
  · have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
    rw [eInvolutionKLBound_of_lt_one hx1, eInvolutionKLBound_of_lt_one hy1]
    exact ENNReal.ofReal_le_ofReal ((involutionKLBound_le_involutionKLBound_iff ⟨hx, hx1⟩
      ⟨hy, hy1⟩).mpr hxy)
  · rw [eInvolutionKLBound_of_one_le (not_lt.mp hy1)]
    exact le_top

/-- Extended Pinsker comparison: `ENNReal.ofReal (2 * w ^ 2) ≤ eInvolutionKLBound w`
for `w ≥ 0`. -/
theorem ofReal_two_mul_sq_le_eInvolutionKLBound {w : ℝ} (hw : 0 ≤ w) :
    ENNReal.ofReal (2 * w ^ 2) ≤ eInvolutionKLBound w := by
  by_cases hw1 : w < 1
  · rw [eInvolutionKLBound_of_lt_one hw1]
    exact ENNReal.ofReal_le_ofReal (two_mul_sq_le_involutionKLBound ⟨by linarith, hw1⟩)
  · rw [eInvolutionKLBound_of_one_le (not_lt.mp hw1)]
    exact le_top

end Papers.arxiv_2204_00875
