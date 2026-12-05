module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09068.ImpurityModel
public import Papers.arxiv_2210_09068.ModuliMetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explanation and Boundary-Removal Generalizations (Section 5 Part 1)

This module formalizes the one-field chirality mechanism and boundary-removal construction in
Section 5 (`moduli_space_with_boundary.tex:292–312`, Eqs. (25)–(26)) of C. Adam, K. Oles,
T. Romanczukiewicz, and A. Wereszczynski, "Moduli space with a boundary" (`arXiv:2210.09068v1`):

1. **Chirality / monotonicity mechanism for non-negative prepotentials (Eq. (25))**: global
   antitonicity on `Iic 0`, monotonicity on `Ici 0`, and global minimum at `x = 0` (plus strict
   and shifted variants), instantiated on `prepotentialSG2` and `prepotentialQuarticSq`, together
   with an explicit global ODE existence witness `quarticSqBogomolnyiSol` taking values in
   `(-1, 1)`.
2. **Sign-changing `4π`-periodic prepotential and boundary removal (Eq. (26))**:
   `prepotentialFourPi`, upper-sector `kinkStar` and `phiKStarAKStar`, global diffeomorphic
   bridge `bridgeCoord`, glued field `extendedPhi`, and extended metric `extendedMetric` (`32 / 3`
   at `0`, continuous, uniformly bounded below by a positive constant, infinite geodesic length in
   both directions).

Two-scalar chiral Bogomol'nyi generalizations (Eqs. (27)–(28)) live in `TwoScalarChiral.lean`.
All results are proved under standard Lean axioms (`0` `sorry`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_09068

private theorem tendsto_nhds_zero_of_nhdsNE {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto f (𝓝[≠] 0) (𝓝 L)) (h0 : f 0 = L) : Tendsto f (𝓝 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp h ε hε with ⟨δ, hδ, hball⟩
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · simpa [h0] using hε
  · exact hball hne (Metric.mem_ball.mp hx)

/-! ### Part 1: Chirality / Monotonicity Mechanism for Non-Negative Prepotentials (Eq. (25)) -/

/-- General chirality/monotonicity theorem (Eq. (25), lines 298–300): if `W ≥ 0`, `σ ≤ 0` on
`(-∞, 0]`, `σ ≥ 0` on `[0, ∞)`, and `φ' = σ(x) * W(φ(x))`, then `φ` is antitone on `Iic 0`,
monotone on `Ici 0`, and minimized at `x = 0`. -/
theorem antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi
    {W σ φ : ℝ → ℝ} (hW : ∀ u : ℝ, 0 ≤ W u)
    (hσ_neg : ∀ x ≤ (0 : ℝ), σ x ≤ 0) (hσ_pos : ∀ x ≥ (0 : ℝ), 0 ≤ σ x)
    (hφ : ∀ x : ℝ, HasDerivAt φ (σ x * W (φ x)) x) :
    AntitoneOn φ (Iic 0) ∧ MonotoneOn φ (Ici 0) ∧ ∀ x : ℝ, φ 0 ≤ φ x := by
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ x).continuousAt
  have hdiff : Differentiable ℝ φ := fun x ↦ (hφ x).differentiableAt
  have hanti : AntitoneOn φ (Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn hdiff.differentiableOn
      fun x hx ↦ by
        rw [(hφ x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (hσ_neg x (interior_subset hx)) (hW (φ x))
  have hmono : MonotoneOn φ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn
      fun x hx ↦ by
        rw [(hφ x).deriv]; exact mul_nonneg (hσ_pos x (interior_subset hx)) (hW (φ x))
  refine ⟨hanti, hmono, fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · exact hanti (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
  · exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le

/-- Shifted chirality/monotonicity theorem centered at `a : ℝ`. -/
theorem antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi_at (a : ℝ)
    {W σ φ : ℝ → ℝ} (hW : ∀ u : ℝ, 0 ≤ W u)
    (hσ_neg : ∀ x ≤ a, σ x ≤ 0) (hσ_pos : ∀ x ≥ a, 0 ≤ σ x)
    (hφ : ∀ x : ℝ, HasDerivAt φ (σ x * W (φ x)) x) :
    AntitoneOn φ (Iic a) ∧ MonotoneOn φ (Ici a) ∧ ∀ x : ℝ, φ a ≤ φ x := by
  have hshift := antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi
    (W := W) (σ := fun y ↦ σ (y + a)) (φ := fun y ↦ φ (y + a)) hW
    (fun y hy ↦ hσ_neg (y + a) (by linarith)) (fun y hy ↦ hσ_pos (y + a) (by linarith))
    fun y ↦ by
      have hc := (hφ (y + a)).comp y ((hasDerivAt_id y).add_const a); rwa [mul_one] at hc
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x ↦ ?_⟩
  · simpa using hshift.1 (mem_Iic.mpr (by linarith [mem_Iic.mp hx]))
      (mem_Iic.mpr (by linarith [mem_Iic.mp hy])) (by linarith : x - a ≤ y - a)
  · simpa using hshift.2.1 (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith : x - a ≤ y - a)
  · simpa using hshift.2.2 (x - a)

/-- Strict chirality/monotonicity theorem when `σ < 0` on `Iio 0`, `σ > 0` on `Ioi 0`, and
`0 < W(φ(x))` everywhere. -/
theorem strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi
    {W σ φ : ℝ → ℝ} (hW : ∀ x : ℝ, 0 < W (φ x))
    (hσ_neg : ∀ x < (0 : ℝ), σ x < 0) (hσ_pos : ∀ x > (0 : ℝ), 0 < σ x)
    (hφ : ∀ x : ℝ, HasDerivAt φ (σ x * W (φ x)) x) :
    StrictAntiOn φ (Iic 0) ∧ StrictMonoOn φ (Ici 0) ∧ ∀ x ≠ (0 : ℝ), φ 0 < φ x := by
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ x).continuousAt
  have hanti : StrictAntiOn φ (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) hcont.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; rw [(hφ x).deriv]
      exact mul_neg_of_neg_of_pos (hσ_neg x hx) (hW x)
  have hmono : StrictMonoOn φ (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hφ x).deriv]; exact mul_pos (hσ_pos x hx) (hW x)
  refine ⟨hanti, hmono, fun x hx ↦ ?_⟩
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact hanti (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
  · exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Shifted strict chirality/monotonicity theorem centered at `a : ℝ`. -/
theorem strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi_at (a : ℝ)
    {W σ φ : ℝ → ℝ} (hW : ∀ x : ℝ, 0 < W (φ x))
    (hσ_neg : ∀ x < a, σ x < 0) (hσ_pos : ∀ x > a, 0 < σ x)
    (hφ : ∀ x : ℝ, HasDerivAt φ (σ x * W (φ x)) x) :
    StrictAntiOn φ (Iic a) ∧ StrictMonoOn φ (Ici a) ∧ ∀ x ≠ a, φ a < φ x := by
  have hshift := strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi
    (W := W) (σ := fun y ↦ σ (y + a)) (φ := fun y ↦ φ (y + a)) (fun y ↦ hW (y + a))
    (fun y hy ↦ hσ_neg (y + a) (by linarith)) (fun y hy ↦ hσ_pos (y + a) (by linarith))
    fun y ↦ by
      have hc := (hφ (y + a)).comp y ((hasDerivAt_id y).add_const a); rwa [mul_one] at hc
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · simpa using hshift.1 (mem_Iic.mpr (by linarith [mem_Iic.mp hx]))
      (mem_Iic.mpr (by linarith [mem_Iic.mp hy])) (by linarith : x - a < y - a)
  · simpa using hshift.2.1 (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith : x - a < y - a)
  · simpa using hshift.2.2 (x - a) (sub_ne_zero.mpr hx)

/-- Instantiation on `σ = Real.tanh` and `W = prepotentialSG2` (Eq. (25)). -/
theorem antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi_sG2 {φ : ℝ → ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (Real.tanh x * prepotentialSG2 (φ x)) x) :
    AntitoneOn φ (Iic 0) ∧ MonotoneOn φ (Ici 0) ∧ ∀ x : ℝ, φ 0 ≤ φ x :=
  antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi prepotentialSG2_nonneg
    (fun _ hx ↦ (lt_or_eq_of_le hx).elim (fun h ↦ (Real.tanh_neg_iff.mpr h).le)
      (fun h ↦ by rw [h, Real.tanh_zero])) (fun _ hx ↦ Real.tanh_nonneg hx) hφ

/-- Strict instantiation on `σ = Real.tanh` and `W = prepotentialSG2` away from `2 * k * π`. -/
theorem strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi_sG2 {φ : ℝ → ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (Real.tanh x * prepotentialSG2 (φ x)) x)
    (hnonvac : ∀ x : ℝ, ∀ k : ℤ, φ x ≠ 2 * (k : ℝ) * Real.pi) :
    StrictAntiOn φ (Iic 0) ∧ StrictMonoOn φ (Ici 0) ∧ ∀ x ≠ (0 : ℝ), φ 0 < φ x :=
  strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi
    (fun x ↦ lt_of_le_of_ne (prepotentialSG2_nonneg (φ x)) fun h0 ↦ by
      obtain ⟨k, hk⟩ := (prepotentialSG2_eq_zero_iff (φ x)).mp h0.symm; exact hnonvac x k hk)
    (fun _ hx ↦ Real.tanh_neg_iff.mpr hx)
    (fun x hx ↦ by simpa using Real.tanh_lt_tanh_iff.mpr hx) hφ

/-- Non-negative quartic-square prepotential `W(φ) = (1 - φ^2)^2` (line 303). -/
noncomputable def prepotentialQuarticSq (φ : ℝ) : ℝ := (1 - φ ^ 2) ^ 2

theorem prepotentialQuarticSq_def : prepotentialQuarticSq = fun φ ↦ (1 - φ ^ 2) ^ 2 := by rfl

@[simp]
theorem prepotentialQuarticSq_apply (φ : ℝ) : prepotentialQuarticSq φ = (1 - φ ^ 2) ^ 2 := by
  rfl

theorem prepotentialQuarticSq_nonneg (φ : ℝ) : 0 ≤ prepotentialQuarticSq φ := by
  rw [prepotentialQuarticSq_apply]; positivity

theorem prepotentialQuarticSq_eq_zero_iff (φ : ℝ) :
    prepotentialQuarticSq φ = 0 ↔ φ = 1 ∨ φ = -1 := by
  rw [prepotentialQuarticSq_apply, sq_eq_zero_iff, sub_eq_zero, eq_comm, sq_eq_one_iff]

theorem hasDerivAt_prepotentialQuarticSq (φ : ℝ) :
    HasDerivAt prepotentialQuarticSq (-4 * φ * (1 - φ ^ 2)) φ := by
  rw [prepotentialQuarticSq_def]
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * φ) φ := by
    convert (hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_pow 2 φ) using 1; ring
  convert h1.pow 2 using 1; ring

/-- Chirality/monotonicity for `W(φ) = (1 - φ^2)^2` with impurity `σ = Real.tanh` (line 303).
-/
theorem antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi_quarticSq {φ : ℝ → ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (Real.tanh x * prepotentialQuarticSq (φ x)) x) :
    AntitoneOn φ (Iic 0) ∧ MonotoneOn φ (Ici 0) ∧ ∀ x : ℝ, φ 0 ≤ φ x :=
  antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi prepotentialQuarticSq_nonneg
    (fun _ hx ↦ (lt_or_eq_of_le hx).elim (fun h ↦ (Real.tanh_neg_iff.mpr h).le)
      (fun h ↦ by rw [h, Real.tanh_zero])) (fun _ hx ↦ Real.tanh_nonneg hx) hφ

/-- Strict chirality/monotonicity for `W(φ) = (1 - φ^2)^2` away from the vacua `±1`. -/
theorem strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi_quarticSq {φ : ℝ → ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (Real.tanh x * prepotentialQuarticSq (φ x)) x)
    (hnonvac : ∀ x : ℝ, φ x ≠ 1 ∧ φ x ≠ -1) :
    StrictAntiOn φ (Iic 0) ∧ StrictMonoOn φ (Ici 0) ∧ ∀ x ≠ (0 : ℝ), φ 0 < φ x :=
  strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi
    (fun x ↦ lt_of_le_of_ne (prepotentialQuarticSq_nonneg (φ x)) fun h0 ↦
      ((prepotentialQuarticSq_eq_zero_iff (φ x)).mp h0.symm).elim (hnonvac x).1 (hnonvac x).2)
    (fun _ hx ↦ Real.tanh_neg_iff.mpr hx)
    (fun x hx ↦ by simpa using Real.tanh_lt_tanh_iff.mpr hx) hφ

/-- Explicit antiderivative `F(y) = y / (2 * (1 - y^2)) + (1 / 4) * (log (1 + y) - log (1 - y))`
of `1 / (1 - y^2)^2 = 1 / prepotentialQuarticSq y` on `(-1, 1)`. -/
noncomputable def quarticSqAntideriv (y : ℝ) : ℝ :=
  y / (2 * (1 - y ^ 2)) + (1 / 4 : ℝ) * (Real.log (1 + y) - Real.log (1 - y))

theorem quarticSqAntideriv_def :
    quarticSqAntideriv = fun y ↦
      y / (2 * (1 - y ^ 2)) + (1 / 4 : ℝ) * (Real.log (1 + y) - Real.log (1 - y)) := by rfl

@[simp]
theorem quarticSqAntideriv_apply (y : ℝ) :
    quarticSqAntideriv y =
      y / (2 * (1 - y ^ 2)) + (1 / 4 : ℝ) * (Real.log (1 + y) - Real.log (1 - y)) := by rfl

theorem quarticSqAntideriv_zero : quarticSqAntideriv 0 = 0 := by simp

theorem quarticSqAntideriv_neg (y : ℝ) : quarticSqAntideriv (-y) = -quarticSqAntideriv y := by
  rw [quarticSqAntideriv_apply, quarticSqAntideriv_apply]
  have h1 : 1 + -y = 1 - y := by ring
  have h2 : 1 - -y = 1 + y := by ring
  rw [h1, h2, neg_sq]; ring

theorem hasDerivAt_quarticSqAntideriv {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt quarticSqAntideriv (1 / prepotentialQuarticSq y) y := by
  have h1p : 1 + y ≠ 0 := by linarith [hy.1]
  have h1m : 1 - y ≠ 0 := by linarith [hy.2]
  have hsq : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u ^ 2)) (-4 * y) y := by
    convert (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)).const_mul 2) using 1; ring
  have hrat : HasDerivAt (fun u : ℝ ↦ u / (2 * (1 - u ^ 2)))
      ((1 * (2 * (1 - y ^ 2)) - y * (-4 * y)) / (2 * (1 - y ^ 2)) ^ 2) y :=
    (hasDerivAt_id y).div hden (mul_ne_zero two_ne_zero hsq)
  have hl1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + y)) y := by
    simpa using ((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id' y)).log h1p
  have hl2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - y)) y := by
    convert ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).log h1m using 1; ring
  have hsum := hrat.fun_add ((hl1.fun_sub hl2).const_mul (1 / 4 : ℝ))
  convert hsum using 1
  · funext u; rw [quarticSqAntideriv_apply]
  · rw [prepotentialQuarticSq_apply]; field_simp [h1p, h1m, hsq]; ring

theorem continuousOn_quarticSqAntideriv : ContinuousOn quarticSqAntideriv (Ioo (-1 : ℝ) 1) :=
  fun _ hy ↦ (hasDerivAt_quarticSqAntideriv hy).continuousAt.continuousWithinAt

theorem strictMonoOn_quarticSqAntideriv : StrictMonoOn quarticSqAntideriv (Ioo (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1) continuousOn_quarticSqAntideriv fun y hy ↦ by
    rw [interior_Ioo] at hy
    rw [(hasDerivAt_quarticSqAntideriv hy).deriv, prepotentialQuarticSq_apply]
    have hsq : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    positivity

theorem mem_range_quarticSqAntideriv (s : ℝ) :
    ∃ y ∈ Ioo (-1 : ℝ) 1, quarticSqAntideriv y = s := by
  let δ : ℝ := min (1 / 4 : ℝ) (1 / (8 * (|s| + 1)))
  let y₁ : ℝ := 1 - δ
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (8 * (|s| + 1)) := min_le_right _ _
  have hy₁_pos : 0 < y₁ := by dsimp [y₁]; linarith
  have hy₁_half : 1 / 2 ≤ y₁ := by dsimp [y₁]; linarith
  have hy₁_lt : y₁ < 1 := by dsimp [y₁]; linarith
  have hsub_eq : 1 - y₁ = δ := by dsimp [y₁]; ring
  have hsq_pos : 0 < 1 - y₁ ^ 2 := by nlinarith
  have hsq_le : 1 - y₁ ^ 2 ≤ 2 * δ := by
    rw [show 1 - y₁ ^ 2 = (1 - y₁) * (1 + y₁) by ring, hsub_eq]
    nlinarith [show 1 + y₁ ≤ 2 by linarith]
  have hlog_nn : 0 ≤ Real.log (1 + y₁) - Real.log (1 - y₁) := by
    have hl1 : 0 ≤ Real.log (1 + y₁) := Real.log_nonneg (by linarith)
    have hl2 : Real.log (1 - y₁) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hdiv_ge : |s| + 1 ≤ y₁ / (2 * (1 - y₁ ^ 2)) := by
    have h1 : 1 / (8 * δ) ≤ y₁ / (2 * (1 - y₁ ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : |s| + 1 ≤ 1 / (8 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 := (le_div_iff₀ (by positivity : 0 < 8 * (|s| + 1))).mp hδ_le_inv
      linarith
    exact h2.trans h1
  have hF_abs : |s| + 1 ≤ quarticSqAntideriv y₁ := by
    rw [quarticSqAntideriv_apply]; linarith
  have hF_top : s < quarticSqAntideriv y₁ := by linarith [le_abs_self s, hF_abs]
  have hF_bot : quarticSqAntideriv (-y₁) < s := by
    rw [quarticSqAntideriv_neg]; linarith [neg_abs_le s, hF_abs]
  have hIcc : Icc (-y₁) y₁ ⊆ Ioo (-1 : ℝ) 1 := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases intermediate_value_Icc (by linarith : -y₁ ≤ y₁)
    (continuousOn_quarticSqAntideriv.mono hIcc) ⟨hF_bot.le, hF_top.le⟩ with ⟨y, hy, hFy⟩
  exact ⟨y, hIcc hy, hFy⟩

/-- Global inverse of `quarticSqAntideriv` mapping `ℝ` onto `(-1, 1)`. -/
noncomputable def quarticSqAntiderivInv (s : ℝ) : ℝ :=
  Classical.choose (mem_range_quarticSqAntideriv s)

theorem quarticSqAntiderivInv_mem_Ioo (s : ℝ) : quarticSqAntiderivInv s ∈ Ioo (-1 : ℝ) 1 :=
  (Classical.choose_spec (mem_range_quarticSqAntideriv s)).1

theorem quarticSqAntideriv_quarticSqAntiderivInv (s : ℝ) :
    quarticSqAntideriv (quarticSqAntiderivInv s) = s :=
  (Classical.choose_spec (mem_range_quarticSqAntideriv s)).2

theorem continuousAt_quarticSqAntiderivInv (s₀ : ℝ) : ContinuousAt quarticSqAntiderivInv s₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let u₀ : ℝ := quarticSqAntiderivInv s₀
  have hu₀_mem : u₀ ∈ Ioo (-1 : ℝ) 1 := quarticSqAntiderivInv_mem_Ioo s₀
  have hu₀_eq : quarticSqAntideriv u₀ = s₀ := quarticSqAntideriv_quarticSqAntiderivInv s₀
  let η : ℝ := min (ε / 2) (min (u₀ + 1) (1 - u₀) / 2)
  have hη_pos : 0 < η := lt_min (by positivity)
    (div_pos (lt_min (by linarith [hu₀_mem.1]) (by linarith [hu₀_mem.2])) (by norm_num))
  have hη_eps : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have huL_mem : u₀ - η ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : η ≤ (u₀ + 1) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (min_le_left _ _) (by norm_num))
    exact ⟨by linarith [hu₀_mem.1], by linarith [hu₀_mem.2]⟩
  have huR_mem : u₀ + η ∈ Ioo (-1 : ℝ) 1 := by
    have h2 : η ≤ (1 - u₀) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (min_le_right _ _) (by norm_num))
    exact ⟨by linarith [hu₀_mem.1], by linarith [hu₀_mem.2]⟩
  have hlt1 : quarticSqAntideriv (u₀ - η) < s₀ :=
    hu₀_eq ▸ strictMonoOn_quarticSqAntideriv huL_mem hu₀_mem (by linarith)
  have hlt2 : s₀ < quarticSqAntideriv (u₀ + η) :=
    hu₀_eq ▸ strictMonoOn_quarticSqAntideriv hu₀_mem huR_mem (by linarith)
  let δ : ℝ := min (s₀ - quarticSqAntideriv (u₀ - η)) (quarticSqAntideriv (u₀ + η) - s₀)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun {s} hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs1 : quarticSqAntideriv (u₀ - η) < s := by
    linarith [(abs_lt.mp hs).1,
      min_le_left (s₀ - quarticSqAntideriv (u₀ - η)) (quarticSqAntideriv (u₀ + η) - s₀)]
  have hs2 : s < quarticSqAntideriv (u₀ + η) := by
    linarith [(abs_lt.mp hs).2,
      min_le_right (s₀ - quarticSqAntideriv (u₀ - η)) (quarticSqAntideriv (u₀ + η) - s₀)]
  have hinv_l : u₀ - η < quarticSqAntiderivInv s := by
    rw [← strictMonoOn_quarticSqAntideriv.lt_iff_lt huL_mem (quarticSqAntiderivInv_mem_Ioo s),
      quarticSqAntideriv_quarticSqAntiderivInv]
    exact hs1
  have hinv_r : quarticSqAntiderivInv s < u₀ + η := by
    rw [← strictMonoOn_quarticSqAntideriv.lt_iff_lt (quarticSqAntiderivInv_mem_Ioo s) huR_mem,
      quarticSqAntideriv_quarticSqAntiderivInv]
    exact hs2
  exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hη_eps

theorem hasDerivAt_quarticSqAntiderivInv (s₀ : ℝ) :
    HasDerivAt quarticSqAntiderivInv (prepotentialQuarticSq (quarticSqAntiderivInv s₀)) s₀ := by
  have hu_mem := quarticSqAntiderivInv_mem_Ioo s₀
  have hne : (1 / prepotentialQuarticSq (quarticSqAntiderivInv s₀)) ≠ 0 := by
    rw [prepotentialQuarticSq_apply]
    have hsq : 0 < 1 - quarticSqAntiderivInv s₀ ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
    positivity
  simpa using HasDerivAt.of_local_left_inverse (continuousAt_quarticSqAntiderivInv s₀)
    (hasDerivAt_quarticSqAntideriv hu_mem) hne
    (Eventually.of_forall fun s ↦ quarticSqAntideriv_quarticSqAntiderivInv s)

/-- Explicit 1-parameter global solution family `φ(x; a) = F⁻¹(log(cosh x) - a)` taking values
in `(-1, 1)` and solving the Bogomol'nyi ODE `φ' = tanh(x) (1 - φ^2)^2` on all of `ℝ`. -/
noncomputable def quarticSqBogomolnyiSol (a x : ℝ) : ℝ :=
  quarticSqAntiderivInv (Real.log (Real.cosh x) - a)

theorem quarticSqBogomolnyiSol_def :
    quarticSqBogomolnyiSol = fun a x ↦ quarticSqAntiderivInv (Real.log (Real.cosh x) - a) := by
  rfl

@[simp]
theorem quarticSqBogomolnyiSol_apply (a x : ℝ) :
    quarticSqBogomolnyiSol a x = quarticSqAntiderivInv (Real.log (Real.cosh x) - a) := by rfl

theorem quarticSqBogomolnyiSol_mem_Ioo (a x : ℝ) : quarticSqBogomolnyiSol a x ∈ Ioo (-1 : ℝ) 1 :=
  quarticSqAntiderivInv_mem_Ioo _

theorem quarticSqBogomolnyiSol_zero : quarticSqBogomolnyiSol 0 0 = 0 := by
  rw [quarticSqBogomolnyiSol_apply, Real.cosh_zero, Real.log_one, sub_zero]
  exact strictMonoOn_quarticSqAntideriv.injOn (quarticSqAntiderivInv_mem_Ioo 0)
    ⟨by norm_num, by norm_num⟩
    (by rw [quarticSqAntideriv_quarticSqAntiderivInv, quarticSqAntideriv_zero])

theorem hasDerivAt_quarticSqBogomolnyiSol (a x : ℝ) :
    HasDerivAt (quarticSqBogomolnyiSol a)
      (Real.tanh x * prepotentialQuarticSq (quarticSqBogomolnyiSol a x)) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh y) - a) (Real.tanh x) x :=
    (Real.hasDerivAt_log_cosh x).sub_const a
  convert (hasDerivAt_quarticSqAntiderivInv (Real.log (Real.cosh x) - a)).comp x harg using 1
  · funext y; rw [quarticSqBogomolnyiSol_apply]; rfl
  · rw [quarticSqBogomolnyiSol_apply]; ring

/-- Non-vacuity witness for `strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi_quarticSq`
(line 303): for each integration constant `a : ℝ`, `quarticSqBogomolnyiSol a` is a global
solution in `(-1, 1)` on `ℝ` with `quarticSqAntideriv (φ 0) = -a`, strictly decreasing on
`(-∞, 0]` and strictly increasing on `[0, ∞)` (with `φ 0 = 0` when `a = 0`). -/
theorem exists_global_bogomolnyi_quarticSq (a : ℝ) :
    ∃ φ : ℝ → ℝ,
      (∀ x : ℝ, φ x ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ x : ℝ, HasDerivAt φ (Real.tanh x * prepotentialQuarticSq (φ x)) x) ∧
      quarticSqAntideriv (φ 0) = -a ∧
      StrictAntiOn φ (Iic 0) ∧ StrictMonoOn φ (Ici 0) ∧ ∀ x ≠ (0 : ℝ), φ 0 < φ x := by
  have hm := strictAntiOn_Iic_and_strictMonoOn_Ici_of_bogomolnyi_quarticSq
    (hasDerivAt_quarticSqBogomolnyiSol a)
    fun x ↦ let hx := quarticSqBogomolnyiSol_mem_Ioo a x; ⟨hx.2.ne, hx.1.ne'⟩
  have h0 : quarticSqAntideriv (quarticSqBogomolnyiSol a 0) = -a := by
    rw [quarticSqBogomolnyiSol_apply, Real.cosh_zero, Real.log_one, zero_sub]
    exact quarticSqAntideriv_quarticSqAntiderivInv (-a)
  exact ⟨quarticSqBogomolnyiSol a, quarticSqBogomolnyiSol_mem_Ioo a,
    hasDerivAt_quarticSqBogomolnyiSol a, h0, hm.1, hm.2.1, hm.2.2⟩

/-! ### Part 2: Sign-Changing `4π`-Periodic Prepotential & Boundary Removal (Eq. (26)) -/

/-- Sign-changing `4π`-periodic prepotential `W_{4π}(φ) = 2 sin(φ / 2) |sin(φ / 2)|` (Eq. (26)).
-/
noncomputable def prepotentialFourPi (φ : ℝ) : ℝ := 2 * Real.sin (φ / 2) * |Real.sin (φ / 2)|

theorem prepotentialFourPi_def : prepotentialFourPi = fun φ ↦
    2 * Real.sin (φ / 2) * |Real.sin (φ / 2)| := by rfl

@[simp]
theorem prepotentialFourPi_apply (φ : ℝ) :
    prepotentialFourPi φ = 2 * Real.sin (φ / 2) * |Real.sin (φ / 2)| := by rfl

@[continuity, fun_prop]
theorem continuous_prepotentialFourPi : Continuous prepotentialFourPi := by
  rw [prepotentialFourPi_def]; fun_prop

theorem prepotentialFourPi_add_four_pi (φ : ℝ) :
    prepotentialFourPi (φ + 4 * Real.pi) = prepotentialFourPi φ := by
  rw [prepotentialFourPi_apply, prepotentialFourPi_apply,
    show (φ + 4 * Real.pi) / 2 = φ / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi]

theorem prepotentialFourPi_add_two_pi (φ : ℝ) :
    prepotentialFourPi (φ + 2 * Real.pi) = -prepotentialFourPi φ := by
  rw [prepotentialFourPi_apply, prepotentialFourPi_apply,
    show (φ + 2 * Real.pi) / 2 = φ / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]; ring

theorem prepotentialFourPi_four_pi_sub (φ : ℝ) :
    prepotentialFourPi (4 * Real.pi - φ) = -prepotentialFourPi φ := by
  rw [prepotentialFourPi_apply, prepotentialFourPi_apply,
    show (4 * Real.pi - φ) / 2 = 2 * Real.pi - φ / 2 by ring, Real.sin_two_pi_sub, abs_neg]
  ring

theorem prepotentialFourPi_sq_eq (φ : ℝ) :
    prepotentialFourPi φ ^ 2 = prepotentialSG2 φ ^ 2 := by
  rw [prepotentialFourPi_apply, prepotentialSG2_eq_two_mul_sin_sq, mul_pow, mul_pow, sq_abs]
  ring

theorem prepotentialFourPi_eq_zero_iff (φ : ℝ) :
    prepotentialFourPi φ = 0 ↔ ∃ k : ℤ, φ = 2 * (k : ℝ) * Real.pi := by
  rw [prepotentialFourPi_apply, mul_eq_zero, mul_eq_zero, abs_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0), or_self, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩

theorem prepotentialFourPi_eq_prepotentialSG2_of_mem_Icc {φ : ℝ}
    (hφ : φ ∈ Icc 0 (2 * Real.pi)) : prepotentialFourPi φ = prepotentialSG2 φ := by
  have hsin : 0 ≤ Real.sin (φ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rw [prepotentialFourPi_apply, abs_of_nonneg hsin, prepotentialSG2_eq_two_mul_sin_sq]; ring

theorem prepotentialFourPi_pos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi)) :
    0 < prepotentialFourPi φ := by
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rw [prepotentialFourPi_apply, abs_of_pos hsin]; positivity

theorem prepotentialFourPi_eq_neg_prepotentialSG2_of_mem_Icc {φ : ℝ}
    (hφ : φ ∈ Icc (2 * Real.pi) (4 * Real.pi)) :
    prepotentialFourPi φ = -prepotentialSG2 φ := by
  have hnn : 0 ≤ Real.sin ((φ - 2 * Real.pi) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rw [show (φ - 2 * Real.pi) / 2 = φ / 2 - Real.pi by ring, Real.sin_sub_pi] at hnn
  rw [prepotentialFourPi_apply, abs_of_nonpos (by linarith), prepotentialSG2_eq_two_mul_sin_sq]
  ring

theorem prepotentialFourPi_neg_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (2 * Real.pi) (4 * Real.pi)) :
    prepotentialFourPi φ < 0 := by
  have hpos : 0 < Real.sin ((φ - 2 * Real.pi) / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rw [show (φ - 2 * Real.pi) / 2 = φ / 2 - Real.pi by ring, Real.sin_sub_pi] at hpos
  rw [prepotentialFourPi_apply, abs_of_neg (by linarith)]
  nlinarith [sq_pos_of_ne_zero (by linarith : Real.sin (φ / 2) ≠ 0)]

/-- Upper-sector static kink `K^*` interpolating from `2 * π` to `4 * π` (line 311). -/
noncomputable def kinkStar (a x : ℝ) : ℝ := 3 * Real.pi + 2 * Real.arctan (x - a)

theorem kinkStar_def : kinkStar = fun a x ↦ 3 * Real.pi + 2 * Real.arctan (x - a) := by rfl

@[simp]
theorem kinkStar_apply (a x : ℝ) : kinkStar a x = 3 * Real.pi + 2 * Real.arctan (x - a) := by rfl

theorem kinkStar_eq_two_pi_add_kinkSG2 (a x : ℝ) :
    kinkStar a x = 2 * Real.pi + kinkSG2 a x := by rw [kinkStar_apply, kinkSG2_apply]; ring

theorem kinkStar_mem_Ioo (a x : ℝ) : kinkStar a x ∈ Ioo (2 * Real.pi) (4 * Real.pi) := by
  have h := kinkSG2_mem_Ioo a x; rw [kinkStar_eq_two_pi_add_kinkSG2]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem hasDerivAt_kinkStar (a x : ℝ) :
    HasDerivAt (kinkStar a) (-prepotentialFourPi (kinkStar a x)) x := by
  have hd : HasDerivAt (fun y ↦ 2 * Real.pi + kinkSG2 a y) (1 - Real.cos (kinkSG2 a x)) x := by
    convert (hasDerivAt_const x (2 * Real.pi)).add (hasDerivAt_kinkSG2 a x) using 1; ring
  have hmem := kinkStar_mem_Ioo a x
  rw [prepotentialFourPi_eq_neg_prepotentialSG2_of_mem_Icc ⟨hmem.1.le, hmem.2.le⟩, neg_neg,
    prepotentialSG2_apply, kinkStar_eq_two_pi_add_kinkSG2, add_comm (2 * Real.pi),
    Real.cos_add_two_pi]
  convert hd using 1; funext y; exact kinkStar_eq_two_pi_add_kinkSG2 a y

theorem tendsto_kinkStar_atBot (a : ℝ) : Tendsto (kinkStar a) atBot (𝓝 (2 * Real.pi)) := by
  rw [show kinkStar a = fun x ↦ 2 * Real.pi + kinkSG2 a x from
    funext (kinkStar_eq_two_pi_add_kinkSG2 a)]
  convert (tendsto_const_nhds (x := 2 * Real.pi)).add (tendsto_kinkSG2_atBot a) using 2; ring

theorem tendsto_kinkStar_atTop (a : ℝ) : Tendsto (kinkStar a) atTop (𝓝 (4 * Real.pi)) := by
  rw [show kinkStar a = fun x ↦ 2 * Real.pi + kinkSG2 a x from
    funext (kinkStar_eq_two_pi_add_kinkSG2 a)]
  convert (tendsto_const_nhds (x := 2 * Real.pi)).add (tendsto_kinkSG2_atTop a) using 2; ring

/-- Upper-sector `(K^*, AK^*)` BPS-impurity solution
`Φ_{K^*AK^*}(x; b) = 3π - 2 arctan(log(cosh x) - b)`. -/
noncomputable def phiKStarAKStar (x b : ℝ) : ℝ :=
  3 * Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - b)

theorem phiKStarAKStar_def : phiKStarAKStar = fun x b ↦
    3 * Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - b) := by rfl

@[simp]
theorem phiKStarAKStar_apply (x b : ℝ) :
    phiKStarAKStar x b = 3 * Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - b) := by rfl

theorem phiKStarAKStar_eq_four_pi_sub_phiAKK (x b : ℝ) :
    phiKStarAKStar x b = 4 * Real.pi - phiAKK x b := by
  rw [phiKStarAKStar_apply, phiAKK_apply]; ring

@[fun_prop]
theorem contDiff_phiKStarAKStar :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ phiKStarAKStar p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ phiKStarAKStar p.1 p.2) = fun p ↦ 4 * Real.pi - phiAKK p.1 p.2 from
    funext fun p ↦ phiKStarAKStar_eq_four_pi_sub_phiAKK p.1 p.2]
  exact contDiff_const.sub contDiff_phiAKK

theorem phiKStarAKStar_mem_Ioo (x b : ℝ) :
    phiKStarAKStar x b ∈ Ioo (2 * Real.pi) (4 * Real.pi) := by
  have h := phiAKK_mem_Ioo x b; rw [phiKStarAKStar_eq_four_pi_sub_phiAKK]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem phiKStarAKStar_neg_left (x b : ℝ) : phiKStarAKStar (-x) b = phiKStarAKStar x b := by
  simp_rw [phiKStarAKStar_eq_four_pi_sub_phiAKK, phiAKK_neg_left]

theorem strictMonoOn_phiKStarAKStar_Iic (b : ℝ) :
    StrictMonoOn (fun x ↦ phiKStarAKStar x b) (Iic 0) := fun x hx y hy hxy ↦ by
  dsimp only; simp_rw [phiKStarAKStar_eq_four_pi_sub_phiAKK]
  linarith [strictAntiOn_phiAKK_Iic b hx hy hxy]

theorem strictAntiOn_phiKStarAKStar_Ici (b : ℝ) :
    StrictAntiOn (fun x ↦ phiKStarAKStar x b) (Ici 0) := fun x hx y hy hxy ↦ by
  dsimp only; simp_rw [phiKStarAKStar_eq_four_pi_sub_phiAKK]
  linarith [strictMonoOn_phiAKK_Ici b hx hy hxy]

/-- Spatial Bogomol'nyi equation `∂_x Φ_{K^*AK^*} = tanh(x) * W_{4π}(Φ_{K^*AK^*})`. -/
theorem hasDerivAt_phiKStarAKStar_x (x b : ℝ) :
    HasDerivAt (fun y ↦ phiKStarAKStar y b)
      (Real.tanh x * prepotentialFourPi (phiKStarAKStar x b)) x := by
  have hd : HasDerivAt (fun y ↦ 4 * Real.pi - phiAKK y b)
      (-(Real.tanh x * prepotentialSG2 (phiAKK x b))) x := by
    convert (hasDerivAt_const x (4 * Real.pi)).sub
      (hasDerivAt_phiAKK_x_prepotential x b) using 1; ring
  have hmem := phiKStarAKStar_mem_Ioo x b
  have hW : prepotentialFourPi (phiKStarAKStar x b) = -prepotentialSG2 (phiAKK x b) := by
    rw [prepotentialFourPi_eq_neg_prepotentialSG2_of_mem_Icc ⟨hmem.1.le, hmem.2.le⟩,
      phiKStarAKStar_eq_four_pi_sub_phiAKK, prepotentialSG2_apply, prepotentialSG2_apply,
      show 4 * Real.pi - phiAKK x b = (-phiAKK x b + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg]
  rw [hW, mul_neg]
  convert hd using 1; funext y; exact phiKStarAKStar_eq_four_pi_sub_phiAKK y b

theorem hasDerivAt_phiKStarAKStar_b (x b : ℝ) :
    HasDerivAt (fun c ↦ phiKStarAKStar x c) (2 / (1 + (Real.log (Real.cosh x) - b) ^ 2)) b := by
  convert (hasDerivAt_const b (4 * Real.pi)).sub (hasDerivAt_phiAKK_a x b) using 1
  · funext c; exact phiKStarAKStar_eq_four_pi_sub_phiAKK x c
  · ring

theorem tendsto_phiKStarAKStar_atTop (b : ℝ) :
    Tendsto (fun x ↦ phiKStarAKStar x b) atTop (𝓝 (2 * Real.pi)) := by
  rw [show (fun x ↦ phiKStarAKStar x b) = fun x ↦ 4 * Real.pi - phiAKK x b from
    funext fun x ↦ phiKStarAKStar_eq_four_pi_sub_phiAKK x b]
  convert (tendsto_const_nhds (x := 4 * Real.pi)).sub (tendsto_phiAKK_atTop b) using 2; ring

theorem tendsto_phiKStarAKStar_atBot (b : ℝ) :
    Tendsto (fun x ↦ phiKStarAKStar x b) atBot (𝓝 (2 * Real.pi)) := by
  rw [show (fun x ↦ phiKStarAKStar x b) = fun x ↦ 4 * Real.pi - phiAKK x b from
    funext fun x ↦ phiKStarAKStar_eq_four_pi_sub_phiAKK x b]
  convert (tendsto_const_nhds (x := 4 * Real.pi)).sub (tendsto_phiAKK_atBot b) using 2; ring

theorem tendsto_phiKStarAKStar_right_atBot (x : ℝ) :
    Tendsto (fun b ↦ phiKStarAKStar x b) atBot (𝓝 (2 * Real.pi)) := by
  have harg : Tendsto (fun b : ℝ ↦ Real.log (Real.cosh x) - b) atBot atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_left atBot (Real.log (Real.cosh x)) tendsto_neg_atBot_atTop)
  have harc := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  convert (tendsto_const_nhds (x := 3 * Real.pi)).sub (harc.const_mul 2) using 2
  · rw [phiKStarAKStar_apply]; rfl
  · ring

/-- Global diffeomorphic parameter bridge `bridgeCoord c = |c| - c^(-2)` mapping `(-∞, 0)` onto
`ℝ` and `(0, ∞)` onto `ℝ`. -/
noncomputable def bridgeCoord (c : ℝ) : ℝ := |c| - c ^ (-2 : ℤ)

theorem bridgeCoord_def : bridgeCoord = fun c : ℝ ↦ |c| - c ^ (-2 : ℤ) := by rfl

@[simp]
theorem bridgeCoord_apply (c : ℝ) : bridgeCoord c = |c| - c ^ (-2 : ℤ) := by rfl

private theorem zpow_neg_two (c : ℝ) : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]

private theorem zpow_neg_three (c : ℝ) : c ^ (-3 : ℤ) = (c ^ 3)⁻¹ := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]

theorem bridgeCoord_even (c : ℝ) : bridgeCoord (-c) = bridgeCoord c := by
  rw [bridgeCoord_apply, bridgeCoord_apply, abs_neg, zpow_neg_two, zpow_neg_two, neg_sq]

theorem bridgeCoord_of_neg {c : ℝ} (hc : c < 0) : bridgeCoord c = -c - c ^ (-2 : ℤ) := by
  rw [bridgeCoord_apply, abs_of_neg hc]

theorem bridgeCoord_of_pos {c : ℝ} (hc : 0 < c) : bridgeCoord c = c - c ^ (-2 : ℤ) := by
  rw [bridgeCoord_apply, abs_of_pos hc]

theorem hasDerivAt_bridgeCoord_neg {c : ℝ} (hc : c < 0) :
    HasDerivAt bridgeCoord (-1 + 2 * c ^ (-3 : ℤ)) c := by
  have hd : HasDerivAt (fun y : ℝ ↦ -y - y ^ (-2 : ℤ)) (-1 + 2 * c ^ (-3 : ℤ)) c :=
    ((hasDerivAt_id c).neg.sub (hasDerivAt_zpow (-2) c (Or.inl hc.ne))).congr_deriv (by
      rw [show (-2 : ℤ) - 1 = -3 by norm_num]; push_cast; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hc] with y hy; exact bridgeCoord_of_neg hy

theorem hasDerivAt_bridgeCoord_pos {c : ℝ} (hc : 0 < c) :
    HasDerivAt bridgeCoord (1 + 2 * c ^ (-3 : ℤ)) c := by
  have hd : HasDerivAt (fun y : ℝ ↦ y - y ^ (-2 : ℤ)) (1 + 2 * c ^ (-3 : ℤ)) c :=
    ((hasDerivAt_id c).sub (hasDerivAt_zpow (-2) c (Or.inl hc.ne'))).congr_deriv (by
      rw [show (-2 : ℤ) - 1 = -3 by norm_num]; push_cast; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hc] with y hy; exact bridgeCoord_of_pos hy

theorem strictAntiOn_bridgeCoord_Iio : StrictAntiOn bridgeCoord (Iio 0) :=
  strictAntiOn_of_deriv_neg (convex_Iio 0)
    (fun c hc ↦ (hasDerivAt_bridgeCoord_neg hc).continuousAt.continuousWithinAt) fun c hc ↦ by
      rw [isOpen_Iio.interior_eq] at hc
      rw [(hasDerivAt_bridgeCoord_neg hc).deriv, zpow_neg_three]
      linarith [inv_lt_zero.mpr ((by decide : Odd 3).pow_neg hc)]

theorem strictMonoOn_bridgeCoord_Ioi : StrictMonoOn bridgeCoord (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun c hc ↦ (hasDerivAt_bridgeCoord_pos hc).continuousAt.continuousWithinAt) fun c hc ↦ by
      rw [isOpen_Ioi.interior_eq] at hc
      rw [(hasDerivAt_bridgeCoord_pos hc).deriv, zpow_neg_three]
      linarith [inv_pos.mpr (pow_pos hc 3)]

theorem tendsto_bridgeCoord_atTop : Tendsto bridgeCoord atTop atTop := by
  have hinv2 : Tendsto (fun c : ℝ ↦ c ^ (-2 : ℤ)) atTop (𝓝 0) := by
    simp_rw [zpow_neg_two]; exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  refine (tendsto_id.atTop_add hinv2.neg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  rw [bridgeCoord_of_pos hc, sub_eq_add_neg]; rfl

theorem tendsto_bridgeCoord_atBot : Tendsto bridgeCoord atBot atTop := by
  rw [show bridgeCoord = fun c ↦ bridgeCoord (-c) from funext fun c ↦ (bridgeCoord_even c).symm]
  exact tendsto_bridgeCoord_atTop.comp tendsto_neg_atBot_atTop

theorem tendsto_bridgeCoord_nhdsNE_zero : Tendsto bridgeCoord (𝓝[≠] 0) atBot := by
  have habs : Tendsto (fun c : ℝ ↦ |c|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun c : ℝ ↦ |c|) 0 := continuous_abs.continuousAt
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hsq : Tendsto (fun c : ℝ ↦ c ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun _ hc ↦ sq_pos_of_ne_zero hc)
    have h0 : ContinuousAt (fun c : ℝ ↦ c ^ 2) 0 := (continuous_pow 2).continuousAt
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hinv2 : Tendsto (fun c : ℝ ↦ c ^ (-2 : ℤ)) (𝓝[≠] 0) atTop := by
    simp_rw [zpow_neg_two]; exact tendsto_inv_nhdsGT_zero.comp hsq
  simpa only [bridgeCoord_def, sub_eq_add_neg, Function.comp_apply] using
    habs.add_atBot (tendsto_neg_atTop_atBot.comp hinv2)

theorem image_bridgeCoord_Ioi : bridgeCoord '' Ioi 0 = univ := by
  refine eq_univ_iff_forall.mpr fun b ↦ ?_
  have hlim0 : Tendsto bridgeCoord (𝓝[>] 0) atBot :=
    tendsto_bridgeCoord_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.ne')
  rcases ((hlim0.eventually (eventually_le_atBot b)).and self_mem_nhdsWithin).exists with
    ⟨c₁, hc₁b, hc₁⟩
  rcases ((tendsto_bridgeCoord_atTop.eventually (eventually_ge_atTop b)).and
    (eventually_gt_atTop (0 : ℝ))).exists with ⟨c₂, hc₂b, hc₂⟩
  rcases le_total c₁ c₂ with h12 | h21
  · have hcont : ContinuousOn bridgeCoord (Icc c₁ c₂) := fun c hc ↦
      (hasDerivAt_bridgeCoord_pos (lt_of_lt_of_le hc₁ hc.1)).continuousAt.continuousWithinAt
    rcases intermediate_value_Icc h12 hcont ⟨hc₁b, hc₂b⟩ with ⟨c, hc, rfl⟩
    exact ⟨c, lt_of_lt_of_le hc₁ hc.1, rfl⟩
  · exact ⟨c₁, hc₁, le_antisymm hc₁b
      (hc₂b.trans (strictMonoOn_bridgeCoord_Ioi.monotoneOn hc₂ hc₁ h21))⟩

theorem image_bridgeCoord_Iio : bridgeCoord '' Iio 0 = univ := by
  refine eq_univ_iff_forall.mpr fun b ↦ ?_
  rcases (image_bridgeCoord_Ioi ▸ mem_univ b : b ∈ bridgeCoord '' Ioi 0) with ⟨c, hc, rfl⟩
  exact ⟨-c, neg_lt_zero.mpr hc, bridgeCoord_even c⟩

/-- Glued global field family `extendedPhi x c` across `c = 0` (`φ = 2 * π`). -/
noncomputable def extendedPhi (x c : ℝ) : ℝ :=
  if c < 0 then phiAKK x (bridgeCoord c)
  else if c = 0 then 2 * Real.pi
  else phiKStarAKStar x (bridgeCoord c)

theorem extendedPhi_def : extendedPhi = fun x c ↦
    if c < 0 then phiAKK x (bridgeCoord c)
    else if c = 0 then 2 * Real.pi
    else phiKStarAKStar x (bridgeCoord c) := by rfl

@[simp]
theorem extendedPhi_apply (x c : ℝ) : extendedPhi x c =
    if c < 0 then phiAKK x (bridgeCoord c)
    else if c = 0 then 2 * Real.pi
    else phiKStarAKStar x (bridgeCoord c) := by rfl

theorem extendedPhi_of_neg {x c : ℝ} (hc : c < 0) :
    extendedPhi x c = phiAKK x (bridgeCoord c) := by simp [hc]

theorem extendedPhi_zero (x : ℝ) : extendedPhi x 0 = 2 * Real.pi := by simp

theorem extendedPhi_of_pos {x c : ℝ} (hc : 0 < c) :
    extendedPhi x c = phiKStarAKStar x (bridgeCoord c) := by simp [hc.not_gt, hc.ne']

theorem extendedPhi_mem_Ioo (x c : ℝ) : extendedPhi x c ∈ Ioo 0 (4 * Real.pi) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [extendedPhi_of_neg hc]; have h := phiAKK_mem_Ioo x (bridgeCoord c)
    exact ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
  · rw [extendedPhi_zero]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [extendedPhi_of_pos hc]; have h := phiKStarAKStar_mem_Ioo x (bridgeCoord c)
    exact ⟨by linarith [h.1, Real.pi_pos], h.2⟩

/-- `extendedPhi · c` solves the global `W_{4π}` BPS-impurity ODE for every `c : ℝ`. -/
theorem hasDerivAt_extendedPhi_x (x c : ℝ) :
    HasDerivAt (fun y ↦ extendedPhi y c)
      (Real.tanh x * prepotentialFourPi (extendedPhi x c)) x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp_rw [extendedPhi_of_neg hc]
    have hmem := phiAKK_mem_Ioo x (bridgeCoord c)
    rw [prepotentialFourPi_eq_prepotentialSG2_of_mem_Icc ⟨hmem.1.le, hmem.2.le⟩]
    exact hasDerivAt_phiAKK_x_prepotential x (bridgeCoord c)
  · simp_rw [extendedPhi_zero]
    rw [(prepotentialFourPi_eq_zero_iff (2 * Real.pi)).mpr ⟨1, by ring⟩, mul_zero]
    exact hasDerivAt_const x (2 * Real.pi)
  · simp_rw [extendedPhi_of_pos hc]; exact hasDerivAt_phiKStarAKStar_x x (bridgeCoord c)

theorem l2DistanceSq_extendedPhi_of_ne {c : ℝ} (hc : c ≠ 0) :
    l2DistanceSq (fun x ↦ extendedPhi x c) (fun _ ↦ 2 * Real.pi) =
      l2DistanceSq (fun x ↦ phiAKK x (bridgeCoord c)) (fun _ ↦ 2 * Real.pi) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · simp_rw [extendedPhi_of_neg hneg]
  · simp_rw [l2DistanceSq_apply, extendedPhi_of_pos hpos, phiKStarAKStar_eq_four_pi_sub_phiAKK]
    congr 1; funext x; ring

/-- Uniform and `L²` continuity of `extendedPhi` across `c = 0`. -/
theorem tendsto_extendedPhi_boundary_zero :
    Tendsto (fun c : ℝ ↦ ⨆ x : ℝ, |extendedPhi x c - 2 * Real.pi|) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun c : ℝ ↦ l2DistanceSq (fun x ↦ extendedPhi x c) (fun _ ↦ 2 * Real.pi))
        (𝓝 0) (𝓝 0) := by
  have hsup_eq : ∀ c ≠ (0 : ℝ), (⨆ x : ℝ, |extendedPhi x c - 2 * Real.pi|) =
      ⨆ x : ℝ, |phiAKK x (bridgeCoord c) - 2 * Real.pi| := fun c hc ↦ by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · simp_rw [extendedPhi_of_neg hneg]
    · simp_rw [extendedPhi_of_pos hpos, phiKStarAKStar_eq_four_pi_sub_phiAKK]
      congr 1; funext x
      rw [show 4 * Real.pi - phiAKK x (bridgeCoord c) - 2 * Real.pi =
        -(phiAKK x (bridgeCoord c) - 2 * Real.pi) by ring, abs_neg]
  have hsup_ne :=
    (tendsto_iSup_abs_phiAKK_sub_two_pi_atBot.comp tendsto_bridgeCoord_nhdsNE_zero).congr'
      (EventuallyEq.symm (eventually_mem_nhdsWithin.mono fun c hc ↦ hsup_eq c hc))
  have hl2_ne :=
    (tendsto_l2DistanceSq_phiAKK_two_pi_atBot.comp tendsto_bridgeCoord_nhdsNE_zero).congr'
      (EventuallyEq.symm
        (eventually_mem_nhdsWithin.mono fun c hc ↦ l2DistanceSq_extendedPhi_of_ne hc))
  exact ⟨tendsto_nhds_zero_of_nhdsNE hsup_ne (by simp),
    tendsto_nhds_zero_of_nhdsNE hl2_ne (by simp [l2DistanceSq_apply])⟩

@[continuity, fun_prop]
theorem continuous_extendedPhi_right (x : ℝ) : Continuous (fun c ↦ extendedPhi x c) := by
  rw [continuous_iff_continuousAt]; intro c
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hev : (fun s ↦ extendedPhi x s) =ᶠ[𝓝 c] fun s ↦ phiAKK x (bridgeCoord s) := by
      filter_upwards [Iio_mem_nhds hc] with s hs; exact extendedPhi_of_neg hs
    have hp : ContinuousAt (fun b ↦ phiAKK x b) (bridgeCoord c) :=
      (contDiff_phiAKK.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (hp.comp (hasDerivAt_bridgeCoord_neg hc).continuousAt).congr hev.symm
  · have hlim : Tendsto (fun s ↦ |extendedPhi x s - 2 * Real.pi|) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
        tendsto_extendedPhi_boundary_zero.1
      refine le_ciSup (f := fun y : ℝ ↦ |extendedPhi y s - 2 * Real.pi|) ⟨2 * Real.pi, ?_⟩ x
      rintro _ ⟨y, rfl⟩; have hm := extendedPhi_mem_Ioo y s
      exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [ContinuousAt, extendedPhi_zero]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  · have hev : (fun s ↦ extendedPhi x s) =ᶠ[𝓝 c]
        fun s ↦ phiKStarAKStar x (bridgeCoord s) := by
      filter_upwards [Ioi_mem_nhds hc] with s hs; exact extendedPhi_of_pos hs
    have hp : ContinuousAt (fun b ↦ phiKStarAKStar x b) (bridgeCoord c) :=
      (contDiff_phiKStarAKStar.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt
    exact (hp.comp (hasDerivAt_bridgeCoord_pos hc).continuousAt).congr hev.symm

/-- Extended global moduli metric `extendedMetric c` across `c = 0` (`32 / 3` at `c = 0`). -/
noncomputable def extendedMetric (c : ℝ) : ℝ :=
  if c < 0 then (1 - 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c)
  else if c = 0 then (32 / 3 : ℝ)
  else (1 + 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c)

theorem extendedMetric_def : extendedMetric = fun c : ℝ ↦
    if c < 0 then (1 - 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c)
    else if c = 0 then (32 / 3 : ℝ)
    else (1 + 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c) := by rfl

@[simp]
theorem extendedMetric_apply (c : ℝ) : extendedMetric c =
    if c < 0 then (1 - 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c)
    else if c = 0 then (32 / 3 : ℝ)
    else (1 + 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c) := by rfl

theorem extendedMetric_of_neg {c : ℝ} (hc : c < 0) :
    extendedMetric c = (1 - 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c) := by
  simp [hc]

theorem extendedMetric_zero : extendedMetric 0 = (32 / 3 : ℝ) := by simp

theorem extendedMetric_of_pos {c : ℝ} (hc : 0 < c) :
    extendedMetric c = (1 + 2 * c ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord c) := by
  simp [hc.not_gt, hc.ne']

theorem extendedMetric_even (c : ℝ) : extendedMetric (-c) = extendedMetric c := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [extendedMetric_of_pos (neg_pos.mpr hc), extendedMetric_of_neg hc, bridgeCoord_even,
      zpow_neg_three, zpow_neg_three, show (-c) ^ 3 = -(c ^ 3) by ring, inv_neg]; ring_nf
  · simp
  · rw [extendedMetric_of_neg (neg_lt_zero.mpr hc), extendedMetric_of_pos hc, bridgeCoord_even,
      zpow_neg_three, zpow_neg_three, show (-c) ^ 3 = -(c ^ 3) by ring, inv_neg]; ring_nf

theorem extendedMetric_eq_integral_deriv_sq {c : ℝ} (hc : c ≠ 0) :
    extendedMetric c = ∫ x : ℝ, deriv (fun s ↦ extendedPhi x s) c ^ 2 := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hd : ∀ x : ℝ, deriv (fun s ↦ extendedPhi x s) c =
        deriv (fun b ↦ phiAKK x b) (bridgeCoord c) * (-1 + 2 * c ^ (-3 : ℤ)) := fun x ↦ by
      have hev : (fun s ↦ extendedPhi x s) =ᶠ[𝓝 c] fun s ↦ phiAKK x (bridgeCoord s) := by
        filter_upwards [Iio_mem_nhds hneg] with s hs; exact extendedPhi_of_neg hs
      have hd1 : HasDerivAt (fun s ↦ phiAKK x (bridgeCoord s))
          (deriv (fun b ↦ phiAKK x b) (bridgeCoord c) * (-1 + 2 * c ^ (-3 : ℤ))) c := by
        rw [(hasDerivAt_phiAKK_a x (bridgeCoord c)).deriv]
        exact (hasDerivAt_phiAKK_a x (bridgeCoord c)).comp c (hasDerivAt_bridgeCoord_neg hneg)
      rw [hev.deriv_eq, hd1.deriv]
    rw [show (fun x : ℝ ↦ deriv (fun s ↦ extendedPhi x s) c ^ 2) = fun x ↦
        (1 - 2 * c ^ (-3 : ℤ)) ^ 2 * deriv (fun b ↦ phiAKK x b) (bridgeCoord c) ^ 2 from
      funext fun x ↦ by rw [hd x]; ring]
    rw [integral_const_mul, ← moduliMetric_eq_integral_deriv_sq, extendedMetric_of_neg hneg]
  · have hd : ∀ x : ℝ, deriv (fun s ↦ extendedPhi x s) c =
        -(deriv (fun b ↦ phiAKK x b) (bridgeCoord c)) * (1 + 2 * c ^ (-3 : ℤ)) := fun x ↦ by
      have hev : (fun s ↦ extendedPhi x s) =ᶠ[𝓝 c]
          fun s ↦ phiKStarAKStar x (bridgeCoord s) := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs; exact extendedPhi_of_pos hs
      have hd_b : HasDerivAt (fun b ↦ phiKStarAKStar x b)
          (-(deriv (fun b ↦ phiAKK x b) (bridgeCoord c))) (bridgeCoord c) := by
        rw [(hasDerivAt_phiAKK_a x (bridgeCoord c)).deriv]
        convert hasDerivAt_phiKStarAKStar_b x (bridgeCoord c) using 1; ring
      have hd1 : HasDerivAt (fun s ↦ phiKStarAKStar x (bridgeCoord s))
          (-(deriv (fun b ↦ phiAKK x b) (bridgeCoord c)) * (1 + 2 * c ^ (-3 : ℤ))) c :=
        hd_b.comp c (hasDerivAt_bridgeCoord_pos hpos)
      rw [hev.deriv_eq, hd1.deriv]
    rw [show (fun x : ℝ ↦ deriv (fun s ↦ extendedPhi x s) c ^ 2) = fun x ↦
        (1 + 2 * c ^ (-3 : ℤ)) ^ 2 * deriv (fun b ↦ phiAKK x b) (bridgeCoord c) ^ 2 from
      funext fun x ↦ by rw [hd x]; ring]
    rw [integral_const_mul, ← moduliMetric_eq_integral_deriv_sq, extendedMetric_of_pos hpos]

theorem extendedMetric_pos (c : ℝ) : 0 < extendedMetric c := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hnc : 0 < -c := neg_pos.mpr hc
    rw [← extendedMetric_even c, extendedMetric_of_pos hnc, zpow_neg_three]
    exact mul_pos (by positivity) (moduliMetric_pos _)
  · rw [extendedMetric_zero]; norm_num
  · rw [extendedMetric_of_pos hc, zpow_neg_three]
    exact mul_pos (by positivity) (moduliMetric_pos _)

theorem continuousAt_extendedMetric_zero : ContinuousAt extendedMetric 0 := by
  have hlim_pos : Tendsto extendedMetric (𝓝[>] 0) (𝓝 (32 / 3 : ℝ)) := by
    have hbridge_pos : Tendsto bridgeCoord (𝓝[>] 0) atBot :=
      tendsto_bridgeCoord_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.ne')
    have hmod_lim : Tendsto (fun c : ℝ ↦ (-bridgeCoord c) ^ 3 * moduliMetric (bridgeCoord c))
        (𝓝[>] 0) (𝓝 (8 / 3 : ℝ)) :=
      tendsto_neg_cube_mul_moduliMetric_atBot.comp hbridge_pos
    have hpref_lim :
        Tendsto (fun c : ℝ ↦ (c ^ 3 + 2) ^ 2 / (1 - c ^ 3) ^ 3) (𝓝[>] 0) (𝓝 (4 : ℝ)) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ (c ^ 3 + 2) ^ 2 / (1 - c ^ 3) ^ 3) 0 :=
        (((continuous_pow 3).add continuous_const).pow 2).continuousAt.div
          (((continuous_const.sub (continuous_pow 3)).pow 3).continuousAt) (by norm_num)
      have hev := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      norm_num at hev; exact hev
    have hprod := hpref_lim.mul hmod_lim
    rw [show (4 : ℝ) * (8 / 3 : ℝ) = (32 / 3 : ℝ) by norm_num] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
    have hne_c : c ≠ 0 := hc.1.ne'
    have h1c : 1 - c ^ 3 ≠ 0 := by nlinarith [pow_lt_one₀ hc.1.le hc.2 (by norm_num : 3 ≠ 0)]
    have hb_eq : -bridgeCoord c = (1 - c ^ 3) / c ^ 2 := by
      rw [bridgeCoord_of_pos hc.1, zpow_neg_two]; field_simp [hne_c]; ring
    have hpref_eq : 1 + 2 * c ^ (-3 : ℤ) = (c ^ 3 + 2) / c ^ 3 := by
      rw [zpow_neg_three]; field_simp [hne_c]
    rw [extendedMetric_of_pos hc.1, hb_eq, hpref_eq]; field_simp [hne_c, h1c]
  have hlim_ne : Tendsto extendedMetric (𝓝[≠] 0) (𝓝 (32 / 3 : ℝ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
    intro ε hε; rcases hlim_pos ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun c hne hdist ↦ (lt_or_gt_of_ne hne).elim ?_ (fun h ↦ hball h hdist)⟩
    intro hneg; rw [← extendedMetric_even c]
    exact hball (neg_pos.mpr hneg) (by simpa [Real.dist_eq] using hdist)
  rw [ContinuousAt, extendedMetric_zero]
  exact tendsto_nhds_zero_of_nhdsNE hlim_ne extendedMetric_zero

@[continuity, fun_prop]
theorem continuous_extendedMetric : Continuous extendedMetric := by
  rw [continuous_iff_continuousAt]; intro c
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hev : extendedMetric =ᶠ[𝓝 c]
        fun s ↦ (1 - 2 * s ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord s) := by
      filter_upwards [Iio_mem_nhds hc] with s hs; exact extendedMetric_of_neg hs
    have hcont_pref : ContinuousAt (fun s : ℝ ↦ (1 - 2 * s ^ (-3 : ℤ)) ^ 2) c :=
      (continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_zpow₀ c (-3) (Or.inl hc.ne)))).pow 2
    exact (hcont_pref.mul (continuous_moduliMetric.continuousAt.comp
      (hasDerivAt_bridgeCoord_neg hc).continuousAt)).congr hev.symm
  · exact continuousAt_extendedMetric_zero
  · have hev : extendedMetric =ᶠ[𝓝 c]
        fun s ↦ (1 + 2 * s ^ (-3 : ℤ)) ^ 2 * moduliMetric (bridgeCoord s) := by
      filter_upwards [Ioi_mem_nhds hc] with s hs; exact extendedMetric_of_pos hs
    have hcont_pref : ContinuousAt (fun s : ℝ ↦ (1 + 2 * s ^ (-3 : ℤ)) ^ 2) c :=
      (continuousAt_const.add
        (continuousAt_const.mul (continuousAt_zpow₀ c (-3) (Or.inl hc.ne')))).pow 2
    exact (hcont_pref.mul (continuous_moduliMetric.continuousAt.comp
      (hasDerivAt_bridgeCoord_pos hc).continuousAt)).congr hev.symm

theorem tendsto_extendedMetric_atTop : Tendsto extendedMetric atTop (𝓝 (4 * Real.pi)) := by
  have hinv3 : Tendsto (fun c : ℝ ↦ c ^ (-3 : ℤ)) atTop (𝓝 0) := by
    simp_rw [zpow_neg_three]; exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hpref : Tendsto (fun c : ℝ ↦ (1 + 2 * c ^ (-3 : ℤ)) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv3.const_mul 2)).pow 2
  have hprod := hpref.mul (tendsto_moduliMetric_atTop.comp tendsto_bridgeCoord_atTop)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc; exact (extendedMetric_of_pos hc).symm

theorem tendsto_extendedMetric_atBot : Tendsto extendedMetric atBot (𝓝 (4 * Real.pi)) := by
  rw [show extendedMetric = fun c ↦ extendedMetric (-c) from
    funext fun c ↦ (extendedMetric_even c).symm]
  exact tendsto_extendedMetric_atTop.comp tendsto_neg_atBot_atTop

/-- Uniform positive lower bound on `extendedMetric` across all of `ℝ`. -/
theorem exists_pos_le_extendedMetric : ∃ m > (0 : ℝ), ∀ c : ℝ, m ≤ extendedMetric c := by
  have h2pi_lt : 2 * Real.pi < 4 * Real.pi := by linarith [Real.pi_pos]
  rcases eventually_atTop.mp
      (tendsto_extendedMetric_atTop.eventually (eventually_ge_nhds h2pi_lt)) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hne : (Icc (-R) R).Nonempty :=
    ⟨0, by dsimp [R]; linarith [le_max_right R₀ 1], by dsimp [R]; positivity⟩
  rcases isCompact_Icc.exists_isMinOn hne continuous_extendedMetric.continuousOn with
    ⟨c₀, _, hc₀⟩
  refine ⟨min (extendedMetric c₀) (2 * Real.pi),
    lt_min (extendedMetric_pos c₀) (by positivity), fun c ↦ ?_⟩
  rcases le_total |c| R with hle | hge
  · exact (min_le_left _ _).trans (hc₀ (abs_le.mp hle))
  · rcases le_or_gt 0 c with hc0 | hc0
    · rw [abs_of_nonneg hc0] at hge
      exact (min_le_right _ _).trans (hR₀ c ((le_max_left R₀ 1).trans hge))
    · rw [abs_of_neg hc0] at hge; rw [← extendedMetric_even c]
      exact (min_le_right _ _).trans (hR₀ (-c) ((le_max_left R₀ 1).trans hge))

private theorem not_integrableOn_of_pos_le {f : ℝ → ℝ} {s : Set ℝ} {m : ℝ} (hm : 0 < m)
    (hs : MeasurableSet s) (hvol : volume s = ⊤) (hle : ∀ c : ℝ, m ≤ f c) :
    ¬ IntegrableOn f s volume := fun hint ↦ by
  have hint_const : IntegrableOn (fun _ : ℝ ↦ m) s volume := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hs] with c _; rw [Real.norm_of_nonneg hm.le]; exact hle c
  rw [integrableOn_const_iff] at hint_const
  rcases hint_const with h0 | hfin
  · exact hm.ne' (by simpa using h0)
  · exact hfin.ne hvol

/-- Infinite geodesic length in both directions (`[a₀, ∞)` and `(-∞, a₀]`): no boundary remains.
-/
theorem not_integrableOn_sqrt_extendedMetric_Ici_and_Iic (a₀ : ℝ) :
    ¬ IntegrableOn (fun c : ℝ ↦ Real.sqrt (extendedMetric c)) (Ici a₀) volume ∧
      ¬ IntegrableOn (fun c : ℝ ↦ Real.sqrt (extendedMetric c)) (Iic a₀) volume := by
  rcases exists_pos_le_extendedMetric with ⟨m, hm_pos, hm⟩
  exact ⟨not_integrableOn_of_pos_le (Real.sqrt_pos.mpr hm_pos) measurableSet_Ici
      Real.volume_Ici fun c ↦ Real.sqrt_le_sqrt (hm c),
    not_integrableOn_of_pos_le (Real.sqrt_pos.mpr hm_pos) measurableSet_Iic
      Real.volume_Iic fun c ↦ Real.sqrt_le_sqrt (hm c)⟩

theorem not_integrableOn_sqrt_extendedMetric_zero :
    ¬ IntegrableOn (fun c : ℝ ↦ Real.sqrt (extendedMetric c)) (Ici 0) volume ∧
      ¬ IntegrableOn (fun c : ℝ ↦ Real.sqrt (extendedMetric c)) (Iic 0) volume :=
  not_integrableOn_sqrt_extendedMetric_Ici_and_Iic 0

end Papers.arxiv_2210_09068
