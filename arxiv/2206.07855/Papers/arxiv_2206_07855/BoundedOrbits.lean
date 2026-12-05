/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E Hampton, James D Meiss,
   "Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map", arXiv:2206.07855
   (v1), https://arxiv.org/abs/2206.07855, DOI: https://doi.org/10.1063/5.0103436. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07855.Defs

/-!
# Bounded Orbits of the 3D Hénon Map

This module formalizes Section 4 (`\Lem{BddOrbits}`) of Hampton and Meiss (`arXiv:2206.07855v1`),
proving that for `(a, b, c) = (1, 0, 0)`, `τ = 0`, and `δ > 0`, every bounded bi-infinite orbit
of `q3dMap δ α τ σ a b c` lies in `[-κ, κ]^3`.

## Main declarations

* `Papers.arxiv_2206_07855.IsBiOrbit`, `Papers.arxiv_2206_07855.IsBoundedOrbit`,
  `Papers.arxiv_2206_07855.isBoundedOrbit_iff_norm`.
* `Papers.arxiv_2206_07855.henon3d_biOrbit_coords`,
  `Papers.arxiv_2206_07855.henon3d_forwardMap`,
  `Papers.arxiv_2206_07855.henon3d_backwardMap`.
* `Papers.arxiv_2206_07855.kappa_pos`, `Papers.arxiv_2206_07855.kappa_ge`,
  `Papers.arxiv_2206_07855.kappa_sq_eq`, `Papers.arxiv_2206_07855.kappa_forward_gap`,
  `Papers.arxiv_2206_07855.kappa_backward_gap`,
  `Papers.arxiv_2206_07855.abs_xPlus_lt_kappa`,
  `Papers.arxiv_2206_07855.abs_xMinus_lt_kappa`.
* `Papers.arxiv_2206_07855.forward_escape_of_gt_kappa`,
  `Papers.arxiv_2206_07855.case2_step_and_monotone_counterexample`,
  `Papers.arxiv_2206_07855.case3_monotone_counterexample`,
  `Papers.arxiv_2206_07855.backward_step_case3`,
  `Papers.arxiv_2206_07855.backward_escape_of_gt_kappa`,
  `Papers.arxiv_2206_07855.backward_escape_case3`.
* `Papers.arxiv_2206_07855.lem_bddOrbits`, `Papers.arxiv_2206_07855.lem_bddOrbits_norm`,
  `Papers.arxiv_2206_07855.fixedPtVec_xMinus_isBiOrbit`,
  `Papers.arxiv_2206_07855.fixedPtVec_xMinus_isBoundedOrbit`,
  `Papers.arxiv_2206_07855.fixedPtVec_xMinus_mem_cube`.

## Source correspondence

* Section 4 (`3DBif.tex:622-680`): `\Lem{BddOrbits}`, `\Eq{ForwardMap}`, `\Eq{BackwardMap}`,
  `\Eq{kappa}`, strict dominance `κ > |x_±|`, and three-case escape analysis.

## Formalization Notes

* Section 4 (`3DBif.tex:661-678`): in Case (2) of the proof of `\Lem{BddOrbits}`
  (`|x_{t-2}| ≥ max(|x_t|, |x_{t-1}|)`, `|x_{t-2}| > κ`), `3DBif.tex:663,668-669` claims
  `\Eq{BackwardMap}` yields
  `x_{t-3} ≤ δ⁻¹(-x_{t-2}^2 + (1 + |σ|)|x_{t-2}| + |α|) < -|x_{t-2}| < -κ` and monotone
  decreasing `k ↦ x_{t-k}`, and `3DBif.tex:677` claims Case (3) reduces to the same monotone
  scenario. However, `\Eq{BackwardMap}` (`3DBif.tex:641`) contains `-x_{t-1}^2` rather than
  `-x_{t-2}^2`. Genuine-orbit counterexamples are proved in
  `case2_step_and_monotone_counterexample` and `case3_monotone_counterexample`. Both
  `\Lem{BddOrbits}` (`lem_bddOrbits`) and backward unboundedness below in Case (2) and Case (3)
  remain valid and are proved sharply in `backward_escape_of_gt_kappa` and
  `backward_escape_case3`.
-/

public section

namespace Papers.arxiv_2206_07855

/-! ### Bi-infinite orbits and difference equations -/

/-- Predicate that `ξ : ℤ → Fin 3 → ℝ` is a bi-infinite orbit of `f`. -/
def IsBiOrbit (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ : ℤ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℤ, ξ (t + 1) = f (ξ t)

/-- Definitional equation for `IsBiOrbit`. -/
theorem isBiOrbit_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ : ℤ → Fin 3 → ℝ) :
    IsBiOrbit f ξ = (∀ t : ℤ, ξ (t + 1) = f (ξ t)) := by rw [IsBiOrbit]

/-- Characterization of `IsBiOrbit`. -/
@[simp]
theorem isBiOrbit_iff (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ : ℤ → Fin 3 → ℝ) :
    IsBiOrbit f ξ ↔ ∀ t : ℤ, ξ (t + 1) = f (ξ t) := by rw [IsBiOrbit]

/-- Predicate that an orbit `ξ : ℤ → Fin 3 → ℝ` is coordinatewise bounded. -/
def IsBoundedOrbit (ξ : ℤ → Fin 3 → ℝ) : Prop :=
  ∃ B : ℝ, ∀ t : ℤ, ∀ i : Fin 3, |ξ t i| ≤ B

/-- Definitional equation for `IsBoundedOrbit`. -/
theorem isBoundedOrbit_def (ξ : ℤ → Fin 3 → ℝ) :
    IsBoundedOrbit ξ = (∃ B : ℝ, ∀ t : ℤ, ∀ i : Fin 3, |ξ t i| ≤ B) := by rw [IsBoundedOrbit]

/-- Characterization of `IsBoundedOrbit`. -/
@[simp]
theorem isBoundedOrbit_iff (ξ : ℤ → Fin 3 → ℝ) :
    IsBoundedOrbit ξ ↔ ∃ B : ℝ, ∀ t : ℤ, ∀ i : Fin 3, |ξ t i| ≤ B := by rw [IsBoundedOrbit]

/-- An orbit in `Fin 3 → ℝ` is coordinatewise bounded iff its sup-norms `‖ξ t‖` are bounded. -/
theorem isBoundedOrbit_iff_norm (ξ : ℤ → Fin 3 → ℝ) :
    IsBoundedOrbit ξ ↔ ∃ B : ℝ, ∀ t : ℤ, ‖ξ t‖ ≤ B := by
  rw [isBoundedOrbit_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun t ↦ (pi_norm_le_iff_of_nonneg
      ((abs_nonneg (ξ 0 0)).trans (hB 0 0))).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hB t i⟩,
    fun ⟨B, hB⟩ ↦ ⟨B, fun t i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (ξ t) i).trans (hB t)⟩⟩

/-- Second coordinate of a bi-infinite orbit of `henon3dMap` satisfies `ξ t 1 = ξ (t - 1) 0`. -/
theorem henon3d_biOrbit_one {δ α σ : ℝ} {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) (t : ℤ) : ξ t 1 = ξ (t - 1) 0 := by
  have hstep := congrFun (hξ (t - 1)) 1
  simp only [sub_add_cancel, henon3dMap_apply] at hstep; simpa using hstep

/-- Third coordinate of a bi-infinite orbit of `henon3dMap` satisfies `ξ t 2 = ξ (t - 2) 0`. -/
theorem henon3d_biOrbit_two {δ α σ : ℝ} {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) (t : ℤ) : ξ t 2 = ξ (t - 2) 0 := by
  have hstep := congrFun (hξ (t - 1)) 2
  simp only [sub_add_cancel, henon3dMap_apply] at hstep
  have h2 : ξ t 2 = ξ (t - 1) 1 := by simpa using hstep
  rw [h2, henon3d_biOrbit_one hξ (t - 1)]; ring_nf

/-- Forward difference equation for the first coordinate of a `henon3dMap` orbit. -/
theorem henon3d_forwardMap {δ α σ : ℝ} {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) (t : ℤ) :
    ξ (t + 1) 0 = δ * ξ (t - 2) 0 + α - σ * ξ (t - 1) 0 + ξ t 0 ^ 2 := by
  have hstep := congrFun (hξ t) 0
  simp only [henon3dMap_apply, Matrix.cons_val_zero] at hstep
  rw [hstep, henon3d_biOrbit_one hξ t, henon3d_biOrbit_two hξ t]

/-- Backward difference equation for the first coordinate of a `henon3dMap` orbit when
`δ ≠ 0`. -/
theorem henon3d_backwardMap {δ α σ : ℝ} (hδ : δ ≠ 0) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) (t : ℤ) :
    ξ (t - 3) 0 = δ⁻¹ * (ξ t 0 - α + σ * ξ (t - 2) 0 - ξ (t - 1) 0 ^ 2) := by
  have hfwd := henon3d_forwardMap hξ (t - 1)
  rw [show (t - 1) + 1 = t by ring, show (t - 1) - 1 = t - 2 by ring,
    show (t - 1) - 2 = t - 3 by ring] at hfwd
  have heq : δ * ξ (t - 3) 0 = ξ t 0 - α + σ * ξ (t - 2) 0 - ξ (t - 1) 0 ^ 2 := by linarith
  rw [← heq, inv_mul_cancel_left₀ hδ]

/-- Combined coordinate, forward, and backward relations for a bi-infinite orbit of
`henon3dMap`. -/
theorem henon3d_biOrbit_coords {δ α σ : ℝ} (hδ : δ ≠ 0) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) (t : ℤ) :
    let x := fun s ↦ ξ s 0
    ξ t 1 = x (t - 1) ∧ ξ t 2 = x (t - 2) ∧
    x (t + 1) = δ * x (t - 2) + α - σ * x (t - 1) + x t ^ 2 ∧
    x (t - 3) = δ⁻¹ * (x t - α + σ * x (t - 2) - x (t - 1) ^ 2) :=
  ⟨henon3d_biOrbit_one hξ t, henon3d_biOrbit_two hξ t,
    henon3d_forwardMap hξ t, henon3d_backwardMap hδ hξ t⟩

/-! ### Properties of `κ` and dominance over `|x_±|` -/

/-- For `δ > 0`, `|σ| + δ + 1 ≤ kappa δ α σ`. -/
theorem kappa_ge {δ α σ : ℝ} (hδ : 0 < δ) : |σ| + δ + 1 ≤ kappa δ α σ := by
  rw [kappa_def]
  have hs0 : 0 ≤ |σ| + δ + 1 := by linarith [abs_nonneg σ]
  have hsqrt : |σ| + δ + 1 ≤ Real.sqrt ((|σ| + δ + 1) ^ 2 + 4 * |α|) :=
    (Real.sqrt_sq hs0).symm.trans_le (Real.sqrt_le_sqrt (by linarith [abs_nonneg α]))
  linarith

/-- For `δ > 0`, `0 < kappa δ α σ`. -/
theorem kappa_pos {δ α σ : ℝ} (hδ : 0 < δ) : 0 < kappa δ α σ := by
  linarith [kappa_ge (α := α) (σ := σ) hδ, abs_nonneg σ]

/-- `kappa δ α σ` satisfies `u^2 - (|σ| + δ + 1) * u - |α| = 0`. -/
theorem kappa_sq_eq (δ α σ : ℝ) :
    kappa δ α σ ^ 2 - (|σ| + δ + 1) * kappa δ α σ - |α| = 0 := by
  rw [kappa_def]
  have hsq : Real.sqrt ((|σ| + δ + 1) ^ 2 + 4 * |α|) ^ 2 = (|σ| + δ + 1) ^ 2 + 4 * |α| :=
    Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- Forward quadratic gap above `kappa δ α σ`: for `δ > 0` and `r > kappa δ α σ`,
`r^2 - (|σ| + δ) * r - |α| - r ≥ kappa δ α σ * (r - kappa δ α σ) > 0`. -/
theorem kappa_forward_gap {δ α σ r : ℝ} (hδ : 0 < δ) (hr : kappa δ α σ < r) :
    0 < kappa δ α σ * (r - kappa δ α σ) ∧
      kappa δ α σ * (r - kappa δ α σ) ≤ r ^ 2 - (|σ| + δ) * r - |α| - r := by
  set κ := kappa δ α σ
  have hκge : |σ| + δ + 1 ≤ κ := kappa_ge hδ
  have hsq : κ ^ 2 - (|σ| + δ + 1) * κ - |α| = 0 := kappa_sq_eq δ α σ
  have hdiff : 0 < r - κ := sub_pos.mpr hr
  have hid : r ^ 2 - (|σ| + δ) * r - |α| - r = (r + κ - (|σ| + δ + 1)) * (r - κ) := by
    linear_combination hsq
  exact ⟨mul_pos (kappa_pos hδ) hdiff, hid ▸ mul_le_mul_of_nonneg_right (by linarith) hdiff.le⟩

/-- Backward quadratic gap above `kappa δ α σ`: for `δ > 0` and `r > kappa δ α σ`,
`δ⁻¹ * (-r^2 + (1 + |σ|) * r + |α|) ≤ -r - δ⁻¹ * kappa δ α σ * (r - kappa δ α σ) < -r`. -/
theorem kappa_backward_gap {δ α σ r : ℝ} (hδ : 0 < δ) (hr : kappa δ α σ < r) :
    δ⁻¹ * (-r ^ 2 + (1 + |σ|) * r + |α|) ≤ -r - δ⁻¹ * kappa δ α σ * (r - kappa δ α σ) ∧
      -r - δ⁻¹ * kappa δ α σ * (r - kappa δ α σ) < -r := by
  obtain ⟨hpos, hgap⟩ := kappa_forward_gap hδ hr
  have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hterm : 0 < δ⁻¹ * kappa δ α σ * (r - kappa δ α σ) :=
    mul_assoc δ⁻¹ (kappa δ α σ) (r - kappa δ α σ) ▸ mul_pos hinv hpos
  have hmul : δ⁻¹ * (kappa δ α σ * (r - kappa δ α σ)) ≤
      δ⁻¹ * (r ^ 2 - (|σ| + δ) * r - |α| - r) := mul_le_mul_of_nonneg_left hgap hinv.le
  have h1 : δ⁻¹ * (-r ^ 2 + (1 + |σ|) * r + |α|) =
      -r - δ⁻¹ * (r ^ 2 - (|σ| + δ) * r - |α| - r) := by field_simp [hδ.ne']; ring
  exact ⟨by rw [h1]; linarith, by linarith⟩

private theorem abs_xSN_add_sqrt_lt_kappa {δ α σ : ℝ} (hδ : 0 < δ) (hα : α ≤ alphaSN δ σ) :
    |xSN δ σ| + Real.sqrt (alphaSN δ σ - α) < kappa δ α σ := by
  rw [xSN_def, alphaSN_def, kappa_def]; rw [alphaSN_def] at hα
  have hlin_lt : |σ - δ + 1| < |σ| + δ + 1 := by
    have h1 : |1 - δ| < 1 + δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have heq : |σ - δ + 1| = |σ + (1 - δ)| := by ring_nf
    linarith [heq, abs_add_le σ (1 - δ)]
  have hsq_lt : (σ - δ + 1) ^ 2 < (|σ| + δ + 1) ^ 2 := by
    have h0 : 0 ≤ |σ - δ + 1| := abs_nonneg _
    nlinarith [sq_abs (σ - δ + 1)]
  have hrad_lt : (σ - δ + 1) ^ 2 / 4 - α < ((|σ| + δ + 1) ^ 2 + 4 * |α|) / 4 := by
    linarith [neg_le_abs α]
  have h4 : Real.sqrt (((|σ| + δ + 1) ^ 2 + 4 * |α|) / 4) =
      Real.sqrt ((|σ| + δ + 1) ^ 2 + 4 * |α|) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_lt : Real.sqrt ((σ - δ + 1) ^ 2 / 4 - α) <
      Real.sqrt ((|σ| + δ + 1) ^ 2 + 4 * |α|) / 2 :=
    h4 ▸ Real.sqrt_lt_sqrt (sub_nonneg.mpr hα) hrad_lt
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Strict dominance `|x_+| < κ` for `δ > 0` and `α ≤ α_SN`. -/
theorem abs_xPlus_lt_kappa {δ α σ : ℝ} (hδ : 0 < δ) (hα : α ≤ alphaSN δ σ) :
    |xPlus δ α σ| < kappa δ α σ := by
  rw [xPlus_def]
  exact ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])).trans_lt
    (abs_xSN_add_sqrt_lt_kappa hδ hα)

/-- Strict dominance `|x_-| < κ` for `δ > 0` and `α ≤ α_SN`. -/
theorem abs_xMinus_lt_kappa {δ α σ : ℝ} (hδ : 0 < δ) (hα : α ≤ alphaSN δ σ) :
    |xMinus δ α σ| < kappa δ α σ := by
  rw [xMinus_def]
  exact ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])).trans_lt
    (abs_xSN_add_sqrt_lt_kappa hδ hα)

/-! ### Three escape cases and backward-step counterexamples -/

private theorem forward_step_of_gt_kappa {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (hmax : max |ξ (t - 1) 0| |ξ (t - 2) 0| ≤ |ξ t 0|) (hgt : kappa δ α σ < |ξ t 0|) :
    |ξ t 0| + kappa δ α σ * (|ξ t 0| - kappa δ α σ) ≤ ξ (t + 1) 0 ∧
      |ξ t 0| < ξ (t + 1) 0 ∧ kappa δ α σ < ξ (t + 1) 0 := by
  have hfwd := henon3d_forwardMap hξ t
  have h1 : |ξ (t - 1) 0| ≤ |ξ t 0| := (le_max_left _ _).trans hmax
  have h2 : |ξ (t - 2) 0| ≤ |ξ t 0| := (le_max_right _ _).trans hmax
  have h2_neg : -|ξ t 0| ≤ ξ (t - 2) 0 := by linarith [neg_abs_le (ξ (t - 2) 0)]
  have hterm2 : -(δ * |ξ t 0|) ≤ δ * ξ (t - 2) 0 := by nlinarith
  have hterm1 : -(|σ| * |ξ t 0|) ≤ -σ * ξ (t - 1) 0 := by
    have hle : |σ * ξ (t - 1) 0| ≤ |σ| * |ξ t 0| :=
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h1 (abs_nonneg σ))
    have hneg := neg_abs_le (-(σ * ξ (t - 1) 0))
    rw [abs_neg] at hneg; linarith
  have hquad : |ξ t 0| ^ 2 - (|σ| + δ) * |ξ t 0| - |α| ≤ ξ (t + 1) 0 := by
    rw [hfwd, ← sq_abs (ξ t 0)]; linarith [neg_abs_le α]
  obtain ⟨hpos, hgap⟩ := kappa_forward_gap hδ hgt
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Case (1) forward escape: if `δ > 0`, `|x_t| ≥ max(|x_{t-1}|, |x_{t-2}|)`, and `|x_t| > κ`,
then for `k ≥ 1`, `x_{t+k}` is strictly increasing, grows at least linearly with positive slope
`c = κ (|x_t| - κ)`, is unbounded above, and the orbit is unbounded. -/
theorem forward_escape_of_gt_kappa {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (hmax : max |ξ (t - 1) 0| |ξ (t - 2) 0| ≤ |ξ t 0|) (hgt : kappa δ α σ < |ξ t 0|) :
    ∃ c : ℝ, 0 < c ∧
      StrictMono (fun k : ℕ ↦ ξ (t + (k + 1 : ℕ)) 0) ∧
      (∀ k : ℕ, 1 ≤ k → |ξ t 0| + ((k : ℝ) - 1) * c ≤ ξ (t + k) 0) ∧
      (∀ B : ℝ, ∃ k : ℕ, B < ξ (t + k) 0) ∧ ¬ IsBoundedOrbit ξ := by
  set c := kappa δ α σ * (|ξ t 0| - kappa δ α σ)
  have hc : 0 < c := (kappa_forward_gap hδ hgt).1
  have hind : ∀ n : ℕ,
      |ξ t 0| + ((n : ℝ) + 1) * c ≤ ξ (t + (n + 1 : ℕ)) 0 ∧
      max |ξ (t + (n : ℤ)) 0| |ξ (t + (n : ℤ) - 1) 0| ≤ |ξ (t + (n + 1 : ℕ)) 0| ∧
      kappa δ α σ < |ξ (t + (n + 1 : ℕ)) 0| ∧
      ξ (t + (n + 1 : ℕ)) 0 < ξ (t + (n + 2 : ℕ)) 0 := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨h1, hlt1, hgt1⟩ := forward_step_of_gt_kappa hδ hξ hmax hgt
      have habs1 : |ξ (t + 1) 0| = ξ (t + 1) 0 := abs_of_pos ((kappa_pos hδ).trans hgt1)
      have hmax1 : max |ξ t 0| |ξ (t - 1) 0| ≤ |ξ (t + 1) 0| := by
        rw [habs1]; exact max_le hlt1.le (((le_max_left _ _).trans hmax).trans hlt1.le)
      have hmax1' : max |ξ ((t + 1) - 1) 0| |ξ ((t + 1) - 2) 0| ≤ |ξ (t + 1) 0| := by
        simpa [show (t + 1 : ℤ) - 1 = t by ring, show (t + 1 : ℤ) - 2 = t - 1 by ring] using hmax1
      have hlt2 := (forward_step_of_gt_kappa hδ hξ hmax1' (by rwa [habs1])).2.1
      rw [habs1] at hlt2
      exact ⟨by simpa using h1, by simpa using hmax1, by simpa [habs1] using hgt1,
        by rw [show t + ((0 + 2 : ℕ) : ℤ) = t + 1 + 1 by ring]; exact hlt2⟩
    | succ n ih =>
      obtain ⟨hle, hmax_n, hgt_n, _⟩ := ih
      set t' : ℤ := t + (n + 1 : ℕ)
      have hmax' : max |ξ (t' - 1) 0| |ξ (t' - 2) 0| ≤ |ξ t' 0| := by
        rw [show t' - 1 = t + (n : ℤ) by dsimp [t']; ring,
          show t' - 2 = t + (n : ℤ) - 1 by dsimp [t']; ring]; exact hmax_n
      obtain ⟨hstep, hlt_next, hgt_next⟩ := forward_step_of_gt_kappa hδ hξ hmax' hgt_n
      have hκpos : 0 < kappa δ α σ := kappa_pos hδ
      have hnc : 0 < ((n : ℝ) + 1) * c := mul_pos (by positivity) hc
      have habs_t' : |ξ t' 0| = ξ t' 0 := abs_of_pos (by linarith [abs_nonneg (ξ t 0)])
      have hgap_ge : c ≤ kappa δ α σ * (|ξ t' 0| - kappa δ α σ) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (by rw [habs_t']; linarith) _) hκpos.le
      have habs_next : |ξ (t' + 1) 0| = ξ (t' + 1) 0 := abs_of_pos (hκpos.trans hgt_next)
      have heq3 : t + ((n + 1 : ℕ) + 1 : ℕ) = t' + 1 := by dsimp [t']; ring
      have hcur_le : |ξ t' 0| ≤ |ξ (t' + 1) 0| := by rw [habs_next]; exact hlt_next.le
      have hprev_le : |ξ (t + (n : ℤ)) 0| ≤ |ξ (t' + 1) 0| :=
        ((le_max_left _ _).trans hmax_n).trans hcur_le
      have hmax_next : max |ξ (t' + 1 - 1) 0| |ξ (t' + 1 - 2) 0| ≤ |ξ (t' + 1) 0| := by
        simpa [show t' + 1 - 1 = t' by ring, show t' + 1 - 2 = t + (n : ℤ) by dsimp [t']; ring]
          using max_le hcur_le hprev_le
      have hlt2 := (forward_step_of_gt_kappa hδ hξ hmax_next (by rwa [habs_next])).2.1
      rw [habs_next] at hlt2
      refine ⟨by rw [heq3]; push_cast; linarith, ?_, by rw [heq3, habs_next]; exact hgt_next, ?_⟩
      · rw [heq3]
        exact max_le hcur_le
          (by rw [show t' - 1 = t + (n : ℤ) by dsimp [t']; ring]; exact hprev_le)
      · rwa [heq3, show t + ((n + 1 : ℕ) + 2 : ℕ) = t' + 1 + 1 by dsimp [t']; ring]
  have hunb : ∀ B : ℝ, ∃ n : ℕ, B < ξ (t + (n + 1 : ℕ)) 0 := fun B ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((B - |ξ t 0|) / c)
    have hmul : B - |ξ t 0| < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
    exact ⟨n, by nlinarith [(hind n).1]⟩
  refine ⟨c, hc, strictMono_nat_of_lt_succ fun n ↦ (hind n).2.2.2, ?_,
    fun B ↦ let ⟨n, hn⟩ := hunb B; ⟨n + 1, hn⟩, fun hbdd ↦ ?_⟩
  · intro k hk; cases k with | zero => omega | succ n =>
      have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≤ (n : ℝ) + 1 := by push_cast; linarith
      nlinarith [(hind n).1]
  · rw [isBoundedOrbit_iff] at hbdd; obtain ⟨B, hB⟩ := hbdd; obtain ⟨n, hn⟩ := hunb B
    linarith [(le_abs_self _).trans (hB (t + (n + 1 : ℕ)) 0)]

private theorem half_zero_orbit (ξ₀ : Fin 3 → ℝ) :
    ∃ ξ : ℤ → Fin 3 → ℝ, IsBiOrbit (henon3dMap (1 / 2) 0 0) ξ ∧
      ξ 0 0 = ξ₀ 0 ∧ ξ (-1) 0 = ξ₀ 1 ∧ ξ (-2) 0 = ξ₀ 2 := by
  let e : Equiv.Perm (Fin 3 → ℝ) := q3dEquiv (by norm_num : (1 / 2 : ℝ) ≠ 0) 0 0 0 1 0 0
  have hξ : IsBiOrbit (henon3dMap (1 / 2) 0 0) (fun t ↦ (e ^ t) ξ₀) := by
    rw [isBiOrbit_iff]; intro t
    rw [show e ^ (t + 1) = e * e ^ t by rw [add_comm t 1, zpow_add, zpow_one],
      Equiv.Perm.mul_apply]
    change q3dEquiv (by norm_num) 0 0 0 1 0 0 ((e ^ t) ξ₀) = henon3dMap (1 / 2) 0 0 ((e ^ t) ξ₀)
    rw [q3dEquiv_apply, henon3dMap_def]
  have h1 := henon3d_biOrbit_one hξ 0; norm_num at h1
  have h2 := henon3d_biOrbit_two hξ 0; norm_num at h2
  exact ⟨fun t ↦ (e ^ t) ξ₀, hξ, by simp, by simp [← h1], by simp [← h2]⟩

private theorem kappa_half_zero_zero : kappa (1 / 2) 0 0 = 3 / 2 := by
  rw [kappa_def, show (|0| + (1 / 2 : ℝ) + 1) ^ 2 + 4 * |0| = (3 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- Counterexample refuting the Case (2) intermediate step and monotonicity claims: even with
`0 < δ < 1`, `α ≤ alphaSN δ σ`, `|x_{t-2}| ≥ max(|x_t|, |x_{t-1}|)`, and `|x_{t-2}| > κ`,
one can have `x_{t-3} = 0 > -κ > -|x_{t-2}|` and `x_{t-4} < x_{t-5}`. -/
theorem case2_step_and_monotone_counterexample :
    ∃ (δ α σ : ℝ) (ξ : ℤ → Fin 3 → ℝ) (t : ℤ),
      0 < δ ∧ δ < 1 ∧ α ≤ alphaSN δ σ ∧ IsBiOrbit (henon3dMap δ α σ) ξ ∧
        max |ξ t 0| |ξ (t - 1) 0| ≤ |ξ (t - 2) 0| ∧ kappa δ α σ < |ξ (t - 2) 0| ∧
        ¬ (ξ (t - 3) 0 < -|ξ (t - 2) 0|) ∧ ¬ (ξ (t - 3) 0 < -kappa δ α σ) ∧
        ¬ Antitone (fun k : ℕ ↦ ξ (t - 3 - k) 0) := by
  have hδne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨ξ, hξ, hx0, hx1, hx2⟩ := half_zero_orbit ![0, 0, 3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hx0 hx1 hx2
  have hx3 : ξ (-3) 0 = 0 := by simpa [hx0, hx1, hx2] using henon3d_backwardMap hδne hξ 0
  have hx4 : ξ (-4) 0 = -18 := by
    have h := henon3d_backwardMap hδne hξ (-1); norm_num [hx1, hx2, hx3] at h ⊢; linarith
  have hx5 : ξ (-5) 0 = 6 := by
    have h := henon3d_backwardMap hδne hξ (-2); norm_num [hx2, hx3, hx4] at h ⊢; linarith
  refine ⟨1 / 2, 0, 0, ξ, 0, by norm_num, by norm_num, by rw [alphaSN_def]; norm_num, hξ,
    by norm_num [hx0, hx1, hx2], by rw [kappa_half_zero_zero]; norm_num [hx2],
    by norm_num [hx2, hx3], by rw [kappa_half_zero_zero]; norm_num [hx3], fun hanti ↦ ?_⟩
  have hle := hanti (by norm_num : (1 : ℕ) ≤ 2); norm_num [hx4, hx5] at hle

/-- Counterexample refuting the Case (3) monotonicity claim: even with `0 < δ < 1`,
`α ≤ alphaSN δ σ`, `|x_{t-1}| ≥ max(|x_t|, |x_{t-2}|)`, and `|x_{t-1}| > κ`, the backward
sequence `k ↦ x_{t-3-k}` need not be antitone (`x_{-3} = -18 < 6 = x_{-4}`). -/
theorem case3_monotone_counterexample :
    ∃ (δ α σ : ℝ) (ξ : ℤ → Fin 3 → ℝ) (t : ℤ),
      0 < δ ∧ δ < 1 ∧ α ≤ alphaSN δ σ ∧ IsBiOrbit (henon3dMap δ α σ) ξ ∧
        max |ξ t 0| |ξ (t - 2) 0| ≤ |ξ (t - 1) 0| ∧ kappa δ α σ < |ξ (t - 1) 0| ∧
        ¬ Antitone (fun k : ℕ ↦ ξ (t - 3 - k) 0) := by
  have hδne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨ξ, hξ, hx0, hx1, hx2⟩ := half_zero_orbit ![0, 3, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hx0 hx1 hx2
  have hx3 : ξ (-3) 0 = -18 := by
    have h := henon3d_backwardMap hδne hξ 0; norm_num [hx0, hx1, hx2] at h ⊢; linarith
  have hx4 : ξ (-4) 0 = 6 := by
    have h := henon3d_backwardMap hδne hξ (-1); norm_num [hx1, hx2, hx3] at h ⊢; linarith
  refine ⟨1 / 2, 0, 0, ξ, 0, by norm_num, by norm_num, by rw [alphaSN_def]; norm_num, hξ,
    by norm_num [hx0, hx1, hx2], by rw [kappa_half_zero_zero]; norm_num [hx1], fun hanti ↦ ?_⟩
  have hle := hanti (by norm_num : (0 : ℕ) ≤ 1); norm_num [hx3, hx4] at hle

/-- First backward step in Case (3): if `δ > 0`, `|x_{t-1}| ≥ max(|x_t|, |x_{t-2}|)`, and
`|x_{t-1}| > κ`, then
`x_{t-3} ≤ δ⁻¹ * (-x_{t-1}^2 + (1 + |σ|) * |x_{t-1}| + |α|) < -|x_{t-1}| ≤ -|x_{t-2}|`. -/
theorem backward_step_case3 {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (hmax : max |ξ t 0| |ξ (t - 2) 0| ≤ |ξ (t - 1) 0|) (hgt : kappa δ α σ < |ξ (t - 1) 0|) :
    ξ (t - 3) 0 ≤ δ⁻¹ * (-ξ (t - 1) 0 ^ 2 + (1 + |σ|) * |ξ (t - 1) 0| + |α|) ∧
      ξ (t - 3) 0 < -|ξ (t - 1) 0| ∧ -|ξ (t - 1) 0| ≤ -|ξ (t - 2) 0| ∧
      ξ (t - 3) 0 < -kappa δ α σ := by
  have hbwd := henon3d_backwardMap hδ.ne' hξ t
  have h0 : ξ t 0 ≤ |ξ (t - 1) 0| := (le_abs_self _).trans ((le_max_left _ _).trans hmax)
  have h2 : |ξ (t - 2) 0| ≤ |ξ (t - 1) 0| := (le_max_right _ _).trans hmax
  have hσ2 : σ * ξ (t - 2) 0 ≤ |σ| * |ξ (t - 1) 0| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h2 (abs_nonneg σ)))
  have hnum : ξ t 0 - α + σ * ξ (t - 2) 0 - ξ (t - 1) 0 ^ 2 ≤
      -ξ (t - 1) 0 ^ 2 + (1 + |σ|) * |ξ (t - 1) 0| + |α| := by linarith [neg_le_abs α]
  have hle : ξ (t - 3) 0 ≤ δ⁻¹ * (-ξ (t - 1) 0 ^ 2 + (1 + |σ|) * |ξ (t - 1) 0| + |α|) :=
    hbwd ▸ mul_le_mul_of_nonneg_left hnum (inv_pos.mpr hδ).le
  obtain ⟨hgap1, hgap2⟩ := kappa_backward_gap hδ hgt
  rw [← sq_abs (ξ (t - 1) 0)] at hle
  have hlt1 : ξ (t - 3) 0 < -|ξ (t - 1) 0| := hle.trans_lt (hgap1.trans_lt hgap2)
  rw [sq_abs (ξ (t - 1) 0)] at hle
  exact ⟨hle, hlt1, neg_le_neg h2, hlt1.trans (neg_lt_neg hgt)⟩

private theorem backward_escape_unbounded_abs {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (h0 : |ξ t 0| ≤ max |ξ (t - 1) 0| |ξ (t - 2) 0|)
    (hgt : kappa δ α σ < max |ξ (t - 1) 0| |ξ (t - 2) 0|) :
    ∀ B : ℝ, ∃ k : ℕ, B < |ξ (t - k) 0| := by
  by_contra hnot; push Not at hnot; obtain ⟨B, hB⟩ := hnot
  let u : ℕ → ℝ := fun k ↦ |ξ (t - 1 - k) 0|
  have hbdd : BddAbove (Set.range u) := ⟨B, by
    rintro _ ⟨k, rfl⟩; dsimp [u]
    rw [show t - 1 - (k : ℤ) = t - ((k + 1 : ℕ) : ℤ) by push_cast; ring]; exact hB (k + 1)⟩
  set S := iSup u
  have hu_le : ∀ k : ℕ, |ξ (t - 1 - k) 0| ≤ S := fun k ↦ le_ciSup hbdd k
  have hx1_le : |ξ (t - 1) 0| ≤ S := by simpa using hu_le 0
  have hx2_le : |ξ (t - 2) 0| ≤ S := by
    rw [show t - 2 = t - 1 - ((1 : ℕ) : ℤ) by ring]; exact hu_le 1
  have hmax_le : max |ξ (t - 1) 0| |ξ (t - 2) 0| ≤ S := max_le hx1_le hx2_le
  have hS_gt : kappa δ α σ < S := hgt.trans_le hmax_le
  have hS_nonneg : 0 ≤ S := (abs_nonneg _).trans hx1_le
  have hterm_sq : ∀ k : ℕ, |ξ (t - 1 - k) 0| ^ 2 ≤ (|σ| + δ + 1) * S + |α| := fun k ↦ by
    have hsq : ξ (t - 1 - k) 0 ^ 2 = ξ (t - 1 - k + 1) 0 - δ * ξ (t - 1 - k - 2) 0 -
        α + σ * ξ (t - 1 - k - 1) 0 := by linarith [henon3d_forwardMap hξ (t - 1 - k)]
    have hplus : |ξ (t - 1 - k + 1) 0| ≤ S := by
      cases k with
      | zero => simpa using h0.trans hmax_le
      | succ k =>
        rw [show t - 1 - ((k + 1 : ℕ) : ℤ) + 1 = t - 1 - (k : ℤ) by push_cast; ring]
        exact hu_le k
    have hm1 : |ξ (t - 1 - k - 1) 0| ≤ S := by
      rw [show t - 1 - (k : ℤ) - 1 = t - 1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hu_le (k + 1)
    have hm2 : |ξ (t - 1 - k - 2) 0| ≤ S := by
      rw [show t - 1 - (k : ℤ) - 2 = t - 1 - ((k + 2 : ℕ) : ℤ) by push_cast; ring]
      exact hu_le (k + 2)
    have htri : |ξ (t - 1 - k) 0 ^ 2| ≤
        |ξ (t - 1 - k + 1) 0| + |δ * ξ (t - 1 - k - 2) 0| + |α| + |σ * ξ (t - 1 - k - 1) 0| := by
      rw [hsq]
      linarith [abs_add_le (ξ (t - 1 - k + 1) 0 - δ * ξ (t - 1 - k - 2) 0 - α)
        (σ * ξ (t - 1 - k - 1) 0),
        abs_sub (ξ (t - 1 - k + 1) 0 - δ * ξ (t - 1 - k - 2) 0) α,
        abs_sub (ξ (t - 1 - k + 1) 0) (δ * ξ (t - 1 - k - 2) 0)]
    rw [abs_mul, abs_mul, abs_of_pos hδ] at htri
    calc |ξ (t - 1 - k) 0| ^ 2 = ξ (t - 1 - k) 0 ^ 2 := sq_abs _
      _ ≤ |ξ (t - 1 - k) 0 ^ 2| := le_abs_self _
      _ ≤ (|σ| + δ + 1) * S + |α| := by nlinarith [abs_nonneg σ]
  have hS_le : S ≤ Real.sqrt ((|σ| + δ + 1) * S + |α|) :=
    ciSup_le fun k ↦ Real.le_sqrt_of_sq_le (hterm_sq k)
  have hnonneg : 0 ≤ (|σ| + δ + 1) * S + |α| := by
    have hs0 : 0 ≤ |σ| + δ + 1 := by linarith [abs_nonneg σ]
    positivity
  have hS_sq : S ^ 2 ≤ (|σ| + δ + 1) * S + |α| :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg ((|σ| + δ + 1) * S + |α|)]) hS_le).trans_eq
      (Real.sq_sqrt hnonneg)
  obtain ⟨_, _⟩ := kappa_forward_gap hδ hS_gt; linarith

private theorem backward_escape_unbounded_below {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (h0 : |ξ t 0| ≤ max |ξ (t - 1) 0| |ξ (t - 2) 0|)
    (hgt : kappa δ α σ < max |ξ (t - 1) 0| |ξ (t - 2) 0|) :
    ∀ B : ℝ, ∃ k : ℕ, ξ (t - k) 0 < B := by
  by_contra hnot; push Not at hnot; obtain ⟨B, hB⟩ := hnot
  set M := max (-B) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMle : ∀ k : ℕ, -M ≤ ξ (t - k) 0 := fun k ↦
    (by linarith [le_max_left (-B) 0] : -M ≤ B).trans (hB k)
  have hstep_sq : ∀ k : ℕ,
      ξ (t - (k + 1 : ℕ)) 0 ^ 2 ≤ ξ (t - k) 0 + |α| + σ * ξ (t - (k + 2 : ℕ)) 0 + δ * M := by
    intro k; have hbwd := henon3d_backwardMap hδ.ne' hξ (t - k)
    rw [show (t - (k : ℤ)) - 3 = t - ((k + 3 : ℕ) : ℤ) by push_cast; ring,
      show (t - (k : ℤ)) - 2 = t - ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show (t - (k : ℤ)) - 1 = t - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hbwd
    have hmul := mul_le_mul_of_nonneg_left (hbwd ▸ hMle (k + 3)) hδ.le
    rw [mul_inv_cancel_left₀ hδ.ne'] at hmul; linarith [neg_le_abs α]
  have hupper : ∃ R : ℝ, ∀ k : ℕ, ξ (t - k) 0 ≤ R := by
    by_cases hσ : σ ≤ 0
    · set C := |α| + (-σ) * M + δ * M; set R := max 2 (max (ξ t 0) C)
      have hR2 : 2 ≤ R := le_max_left _ _
      have hRC : C ≤ R := (le_max_right _ _).trans (le_max_right _ _)
      have hR0 : 0 ≤ R := by linarith
      have hRsq : R + C ≤ R ^ 2 := by nlinarith
      refine ⟨R, fun k ↦ ?_⟩
      induction k with
      | zero =>
        rw [show t - ((0 : ℕ) : ℤ) = t by simp]
        exact (le_max_left _ _).trans (le_max_right 2 _)
      | succ k ih =>
        have hsq := hstep_sq k
        have hσm : σ * ξ (t - (k + 2 : ℕ)) 0 ≤ (-σ) * M := by
          have := mul_le_mul_of_nonpos_left (hMle (k + 2)) hσ; linarith
        exact (abs_le_of_sq_le_sq' (by linarith) hR0).2
    · have hσpos : 0 < σ := lt_of_not_ge hσ
      set A := σ ^ 2 * δ⁻¹; set B₀ := 1 + σ * δ⁻¹; set C := (1 + σ * δ⁻¹) * |α| + δ * M
      set R := max (A + B₀ + 1) (max (max (ξ (t + 1) 0) (ξ t 0)) C)
      have hA0 : 0 ≤ A := by positivity
      have hB₀1 : 1 ≤ B₀ := by linarith [mul_nonneg hσpos.le (inv_nonneg.mpr hδ.le)]
      have hRAB : A + B₀ + 1 ≤ R := le_max_left _ _
      have hRC : C ≤ R := (le_max_right _ _).trans (le_max_right _ _)
      have hRsq : A * R + B₀ * R + C ≤ R ^ 2 := by nlinarith
      have hpair : ∀ k : ℕ, ξ (t - k + 1) 0 ≤ R ∧ ξ (t - k) 0 ≤ R := fun k ↦ by
        induction k with
        | zero =>
          rw [show t - ((0 : ℕ) : ℤ) + 1 = t + 1 by simp, show t - ((0 : ℕ) : ℤ) = t by simp]
          exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
            ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)⟩
        | succ k ih =>
          have hprev : ξ (t - ((k + 1 : ℕ) : ℤ) + 1) 0 ≤ R := by
            rw [show t - ((k + 1 : ℕ) : ℤ) + 1 = t - (k : ℤ) by push_cast; ring]; exact ih.2
          refine ⟨hprev, ?_⟩
          have hbwd2 := henon3d_backwardMap hδ.ne' hξ (t - k + 1)
          rw [show t - (k : ℤ) + 1 - 3 = t - ((k + 2 : ℕ) : ℤ) by push_cast; ring,
            show t - (k : ℤ) + 1 - 2 = t - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
            show t - (k : ℤ) + 1 - 1 = t - (k : ℤ) by ring] at hbwd2
          have hx2_upper : ξ (t - (k + 2 : ℕ)) 0 ≤
              δ⁻¹ * (ξ (t - k + 1) 0 + |α| + σ * ξ (t - (k + 1 : ℕ)) 0) := by
            rw [hbwd2]; exact mul_le_mul_of_nonneg_left
              (by linarith [neg_le_abs α, sq_nonneg (ξ (t - (k : ℤ)) 0)]) (inv_pos.mpr hδ).le
          have hσx2 : σ * ξ (t - (k + 2 : ℕ)) 0 ≤
              (σ * δ⁻¹) * (ξ (t - k + 1) 0 + |α| + σ * ξ (t - (k + 1 : ℕ)) 0) :=
            (mul_le_mul_of_nonneg_left hx2_upper hσpos.le).trans_eq (by ring)
          set u := ξ (t - (k + 1 : ℕ)) 0
          have hu_quad : u ^ 2 ≤ A * u + B₀ * R + C := by
            have h1 : ξ (t - k) 0 ≤ R := ih.2
            have h2 : (σ * δ⁻¹) * ξ (t - k + 1) 0 ≤ (σ * δ⁻¹) * R :=
              mul_le_mul_of_nonneg_left ih.1 (by positivity)
            calc u ^ 2 ≤ ξ (t - k) 0 + |α| + (σ * δ⁻¹) * (ξ (t - k + 1) 0 + |α| + σ * u) +
                  δ * M := by linarith [hstep_sq k]
              _ = A * u + ξ (t - k) 0 + (σ * δ⁻¹) * ξ (t - k + 1) 0 + C := by dsimp [A, C]; ring
              _ ≤ A * u + B₀ * R + C := by dsimp [B₀]; linarith
          by_contra hu_gt; push Not at hu_gt
          have hfac : 0 < (u - R) * (u + R - A) := by nlinarith
          linarith
      exact ⟨R, fun k ↦ (hpair k).2⟩
  obtain ⟨R, hR⟩ := hupper
  obtain ⟨k, hk⟩ := backward_escape_unbounded_abs hδ hξ h0 hgt (max M R)
  have habs : |ξ (t - k) 0| ≤ max M R :=
    abs_le.mpr ⟨by linarith [hMle k, le_max_left M R], (hR k).trans (le_max_right M R)⟩
  linarith

/-- Sharp repaired Case (2) escape: if `δ > 0`, `|x_{t-2}| ≥ max(|x_t|, |x_{t-1}|)`, and
`kappa δ α σ < |x_{t-2}|`, then the backward sequence `k ↦ x_{t-k}` is unbounded below and the
orbit is not bounded. -/
theorem backward_escape_of_gt_kappa {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (hmax : max |ξ t 0| |ξ (t - 1) 0| ≤ |ξ (t - 2) 0|) (hgt : kappa δ α σ < |ξ (t - 2) 0|) :
    (∀ B : ℝ, ∃ k : ℕ, ξ (t - k) 0 < B) ∧ ¬ IsBoundedOrbit ξ := by
  have hunb := backward_escape_unbounded_below hδ hξ
    (((le_max_left _ _).trans hmax).trans (le_max_right _ _)) (hgt.trans_le (le_max_right _ _))
  refine ⟨hunb, fun hbdd ↦ ?_⟩
  rw [isBoundedOrbit_iff] at hbdd; obtain ⟨B, hB⟩ := hbdd; obtain ⟨k, hk⟩ := hunb (-B)
  linarith [(abs_le.mp (hB (t - k) 0)).1]

/-- Sharp repaired Case (3) escape: if `δ > 0`, `|x_{t-1}| ≥ max(|x_t|, |x_{t-2}|)`, and
`kappa δ α σ < |x_{t-1}|`, then `x_{t-3} < -|x_{t-1}| ≤ -|x_{t-2}|`, `k ↦ x_{t-k}` is
unbounded below, and the orbit is not bounded. -/
theorem backward_escape_case3 {δ α σ : ℝ} (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (henon3dMap δ α σ) ξ) {t : ℤ}
    (hmax : max |ξ t 0| |ξ (t - 2) 0| ≤ |ξ (t - 1) 0|) (hgt : kappa δ α σ < |ξ (t - 1) 0|) :
    ξ (t - 3) 0 < -|ξ (t - 1) 0| ∧ -|ξ (t - 1) 0| ≤ -|ξ (t - 2) 0| ∧
      (∀ B : ℝ, ∃ k : ℕ, ξ (t - k) 0 < B) ∧ ¬ IsBoundedOrbit ξ := by
  obtain ⟨_, hlt, hle, _⟩ := backward_step_case3 hδ hξ hmax hgt
  have hunb := backward_escape_unbounded_below hδ hξ
    (((le_max_left _ _).trans hmax).trans (le_max_left _ _)) (hgt.trans_le (le_max_left _ _))
  refine ⟨hlt, hle, hunb, fun hbdd ↦ ?_⟩
  rw [isBoundedOrbit_iff] at hbdd; obtain ⟨B, hB⟩ := hbdd; obtain ⟨k, hk⟩ := hunb (-B)
  linarith [(abs_le.mp (hB (t - k) 0)).1]

/-! ### Main bounded-orbits lemma and non-vacuity witness -/

/-- Every bounded bi-infinite orbit of `q3dMap δ α 0 σ 1 0 0` with `δ > 0` lies inside the cube
`[-κ, κ]^3`. -/
theorem lem_bddOrbits {δ α τ σ a b c : ℝ} (ha : a = 1) (hb : b = 0) (hc : c = 0) (hτ : τ = 0)
    (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ} (hξ : IsBiOrbit (q3dMap δ α τ σ a b c) ξ)
    (hbdd : IsBoundedOrbit ξ) :
    ∀ t : ℤ, ∀ i : Fin 3, |ξ t i| ≤ kappa δ α σ := by
  subst ha hb hc hτ
  have hξ' : IsBiOrbit (henon3dMap δ α σ) ξ := by rwa [henon3dMap_def]
  by_contra hnot; push Not at hnot; obtain ⟨t, i, hi⟩ := hnot
  have hm_gt : kappa δ α σ < max |ξ t 0| (max |ξ (t - 1) 0| |ξ (t - 2) 0|) := by
    fin_cases i
    · exact hi.trans_le (le_max_left _ _)
    · exact (by rwa [← henon3d_biOrbit_one hξ' t] : kappa δ α σ < |ξ (t - 1) 0|).trans_le
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (by rwa [← henon3d_biOrbit_two hξ' t] : kappa δ α σ < |ξ (t - 2) 0|).trans_le
        ((le_max_right _ _).trans (le_max_right _ _))
  rcases le_total |ξ (t - 1) 0| |ξ t 0| with h10 | h01
  · rcases le_total |ξ (t - 2) 0| |ξ t 0| with h20 | h02
    · obtain ⟨_, _, _, _, _, hnotbdd⟩ := forward_escape_of_gt_kappa hδ hξ' (max_le h10 h20)
        (hm_gt.trans_le (max_le le_rfl (max_le h10 h20)))
      exact hnotbdd hbdd
    · exact (backward_escape_of_gt_kappa hδ hξ' (max_le h02 (h10.trans h02))
        (hm_gt.trans_le (max_le h02 (max_le (h10.trans h02) le_rfl)))).2 hbdd
  · rcases le_total |ξ (t - 2) 0| |ξ (t - 1) 0| with h21 | h12
    · exact (backward_escape_case3 hδ hξ' (max_le h01 h21)
        (hm_gt.trans_le (max_le h01 (max_le le_rfl h21)))).2.2.2 hbdd
    · exact (backward_escape_of_gt_kappa hδ hξ' (max_le (h01.trans h12) h12)
        (hm_gt.trans_le (max_le (h01.trans h12) (max_le h12 le_rfl)))).2 hbdd

/-- Sup-norm formulation of `lem_bddOrbits`: every bounded bi-infinite orbit of
`q3dMap δ α 0 σ 1 0 0` with `δ > 0` satisfies `‖ξ t‖ ≤ kappa δ α σ` for all `t : ℤ`. -/
theorem lem_bddOrbits_norm {δ α τ σ a b c : ℝ} (ha : a = 1) (hb : b = 0) (hc : c = 0)
    (hτ : τ = 0) (hδ : 0 < δ) {ξ : ℤ → Fin 3 → ℝ}
    (hξ : IsBiOrbit (q3dMap δ α τ σ a b c) ξ) (hbdd : IsBoundedOrbit ξ) :
    ∀ t : ℤ, ‖ξ t‖ ≤ kappa δ α σ := fun t ↦
  (pi_norm_le_iff_of_nonneg (kappa_pos hδ).le).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using lem_bddOrbits ha hb hc hτ hδ hξ hbdd t i

/-- Fixed-point identity for `xMinus δ α σ` when `α ≤ alphaSN δ σ`. -/
theorem henon3dMap_fixedPtVec_xMinus {δ α σ : ℝ} (hα : α ≤ alphaSN δ σ) :
    henon3dMap δ α σ (fixedPtVec (xMinus δ α σ)) = fixedPtVec (xMinus δ α σ) := by
  have hsq : Real.sqrt (alphaSN δ σ - α) ^ 2 = alphaSN δ σ - α := Real.sq_sqrt (sub_nonneg.mpr hα)
  have hsn : alphaSN δ σ = (σ - δ + 1) ^ 2 / 4 := alphaSN_def δ σ
  have h0 : henon3dMap δ α σ (fixedPtVec (xMinus δ α σ)) 0 = fixedPtVec (xMinus δ α σ) 0 := by
    simp only [henon3dMap_apply, fixedPtVec_apply, Matrix.cons_val_zero]
    rw [xMinus_def, xSN_def]; linear_combination hsq + hsn
  ext i; fin_cases i <;> simp [h0]

/-- Non-vacuity witness: for `α ≤ alphaSN δ σ`, the constant sequence at
`fixedPtVec (xMinus δ α σ)` is a bi-infinite orbit of `q3dMap δ α 0 σ 1 0 0`. -/
theorem fixedPtVec_xMinus_isBiOrbit {δ α σ : ℝ} (hα : α ≤ alphaSN δ σ) :
    IsBiOrbit (q3dMap δ α 0 σ 1 0 0) (fun _ : ℤ ↦ fixedPtVec (xMinus δ α σ)) := by
  rw [isBiOrbit_iff, ← henon3dMap_def]; exact fun _ ↦ (henon3dMap_fixedPtVec_xMinus hα).symm

/-- Non-vacuity witness: the constant orbit at `fixedPtVec (xMinus δ α σ)` is bounded. -/
theorem fixedPtVec_xMinus_isBoundedOrbit (δ α σ : ℝ) :
    IsBoundedOrbit (fun _ : ℤ ↦ fixedPtVec (xMinus δ α σ)) := by
  rw [isBoundedOrbit_iff]; exact ⟨|xMinus δ α σ|, fun _ i ↦ by simp⟩

/-- Non-vacuity witness: for `δ > 0` and `α ≤ alphaSN δ σ`, the constant orbit at
`fixedPtVec (xMinus δ α σ)` lies strictly inside `(-κ, κ)^3`. -/
theorem fixedPtVec_xMinus_mem_cube {δ α σ : ℝ} (hδ : 0 < δ) (hα : α ≤ alphaSN δ σ) :
    ∀ t : ℤ, ∀ i : Fin 3, |(fun _ : ℤ ↦ fixedPtVec (xMinus δ α σ)) t i| < kappa δ α σ := by
  intro _ i; simp only [fixedPtVec_apply]; exact abs_xMinus_lt_kappa hδ hα

end Papers.arxiv_2206_07855

end
