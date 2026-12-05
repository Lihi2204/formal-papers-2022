module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaguerreSturmLiouville
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2208_00171.PSLET
public import Papers.arxiv_2208_00171.SomRaychaudhuriHeun

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Massless Cornell Klein–Gordon Particles in Som–Raychaudhuri Spacetime

This module formalizes Section 5.4 (`Eqs. (massless KG1)`–`(massless 9)`) of Omar Mustafa,
*"Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon
of spacetime associated degeneracies"* (`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`)
under standard Lean axioms:

1. Specialization of `pdmKG1Residual` and `heun1Residual` at `m = 0`, `V = 0`, `eA_φ = 0`,
   `S(r) = β₁ r + β₂ / r` to `Eq. (massless KG1)` and the exact `D = 2` PSLET harmonic-oscillator
   quantization (`Eqs. (massless 1)`–`(massless 2)`).
2. Fixed-point branches `N_±(E)` (`cornellMasslessN ≥ 1`), unconditional equivalence between
   `(massless 2)` and `(massless 5)`/`(massless 7)`, and conditional equivalence with the four
   fixed-point branches `(massless 6)` and `(massless 8)` when `k_z² + 2 β₁ β₂ ≥ 0`.
3. Existence and uniqueness of the positive and negative energy solutions (`E > 0`, `E < 0`)
   when `Ω ≠ 0` and `k_z² + 2 β₁ β₂ ≥ 0`.
4. Explicit branch and radicand counterexamples when `k_z² + 2 β₁ β₂ < 0` showing both failure
   of the `+√` branch in `(massless 6)` and negativity of the fixed-point square-root radicand.
5. `C^∞`, `L²((0, ∞))`-orthonormal Laguerre Sturm–Liouville radial eigenfunctions, full 4D
   `kgCovariantOp` eigenstates (including in the `k_z² + 2 β₁ β₂ < 0` regime), and STAD
   symmetry `(Ω, -ℓ) ↔ (-Ω, ℓ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2208_00171

/-! ### 1. Radial and PSLET Reduction (`Eqs. (massless KG1)`–`(massless 2)`) -/

/-- Identification of `heunOmegaTilde`, `heunLAbs`, and `heunLambda` at `m = 0`, `a = β₁`,
`b = β₂` with `Eq. (massless KG1 parameters)`. -/
theorem cornellMassless_params_eq (α Ω β₁ β₂ ℓ k_z E : ℝ) :
    heunOmegaTilde Ω E β₁ ^ 2 = Ω ^ 2 * E ^ 2 + β₁ ^ 2 ∧
      heunLAbs α ℓ β₂ ^ 2 = (ℓ / α) ^ 2 + β₂ ^ 2 ∧
      heunLambda α Ω 0 β₁ β₂ ℓ k_z E =
        E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 2 * β₁ * β₂ := by
  rw [heunOmegaTilde_def, Real.sq_sqrt (by positivity),
    heunLAbs_def, Real.sq_sqrt (by positivity), heunLambda_def]
  exact ⟨rfl, rfl, by ring⟩

/-- Specialization of `pdmKG1Residual` at `m = 0`, `V = 0`, `eA_φ = 0`, and Cornell scalar
potential `S(r) = β₁ r + β₂ / r` to `Eq. (massless KG1)`. -/
theorem cornellMassless_pde_eq {α : ℝ} (hα : α ≠ 0) (Ω β₁ β₂ ℓ k_z E : ℝ)
    (R : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) :
    pdmKG1Residual α Ω (fun _ ↦ 0) (fun _ ↦ 0) 0 (fun t ↦ β₁ * t + β₂ / t) E ℓ k_z R r =
      deriv (deriv R) r -
        ((((Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) ^ 2 - 1 / 4) / r ^ 2 +
          (Ω ^ 2 * E ^ 2 + β₁ ^ 2) * r ^ 2 -
          (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 2 * β₁ * β₂) : ℝ) : ℂ)) * R r := by
  rw [pdmKG1Residual_zero_potential_eq hα Ω 0 (fun t ↦ β₁ * t + β₂ / t) E ℓ k_z R hr,
    Real.sq_sqrt (by positivity)]
  have halg : ((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 + Ω ^ 2 * E ^ 2 * r ^ 2 +
      2 * 0 * (β₁ * r + β₂ / r) + (β₁ * r + β₂ / r) ^ 2 -
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 0 ^ 2) =
      ((ℓ / α) ^ 2 + β₂ ^ 2 - 1 / 4) / r ^ 2 + (Ω ^ 2 * E ^ 2 + β₁ ^ 2) * r ^ 2 -
        (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 2 * β₁ * β₂) := by
    field_simp [hr]
    ring
  rw [halg]

/-- Specialization of `heun1Residual` at `m = 0`, `a = β₁`, `b = β₂` to the real radial
`Eq. (massless KG1)` residual. -/
theorem cornellMassless_heun1_eq (α Ω β₁ β₂ ℓ k_z E : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    heun1Residual α Ω 0 β₁ β₂ ℓ k_z E R r =
      deriv (deriv R) r -
        (((Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) ^ 2 - 1 / 4) / r ^ 2 +
          (Ω ^ 2 * E ^ 2 + β₁ ^ 2) * r ^ 2 -
          (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 2 * β₁ * β₂)) * R r) := by
  obtain ⟨hOm, hL, hLam⟩ := cornellMassless_params_eq α Ω β₁ β₂ ℓ k_z E
  rw [heun1Residual_def, hOm, hL, hLam, Real.sq_sqrt (by positivity)]
  simp only [mul_zero, zero_mul, zero_div, add_zero]

/-- Exact `D = 2` PSLET quantization for the massless Cornell radial equation
(`Eqs. (massless 1)`–`(massless 2)`): `E₁ = E₂ = E₃ = 0` and
`E₀ = 2 √(Ω² E² + β₁²) (2 k + |L| + 1)`. -/
theorem cornellMassless_pslet_exact {α Ω β₁ β₂ ℓ E : ℝ}
    (hfreq : Ω * E ≠ 0 ∨ β₁ ≠ 0) (k : ℕ) :
    let L_abs := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
    let c := Ω ^ 2 * E ^ 2 + β₁ ^ 2
    let V : ℝ → ℝ := fun r ↦ c * r ^ 2
    let ℓ_D := psletEllD 2 L_abs
    let β : ℝ := -2 * (k : ℝ) - 3 / 2
    let lbar := psletEllBar 2 L_abs β
    let Q := lbar ^ 2
    let r₀ := (lbar ^ 2 / c) ^ (1 / 4 : ℝ)
    let omega : ℝ := 4
    let e₁ := psletE omega 1 (psletEps1 β)
    let e₂ := psletE omega 2 (psletEps2 β)
    let e₃ := psletE omega 3 (psletEps3 r₀ Q (iteratedDeriv 3 V r₀))
    let e₄ := psletE omega 4 (psletEps4 r₀ Q (iteratedDeriv 4 V r₀))
    let d₁ := psletD omega 1 (psletDelta1 β)
    let d₂ := psletD omega 2 (psletDelta2 β)
    let d₃ := psletD omega 3 (psletDelta3 β)
    let d₄ := psletD omega 4 (psletDelta4 β)
    let d₅ := psletD omega 5 (psletDelta5 r₀ Q (iteratedDeriv 5 V r₀))
    let d₆ := psletD omega 6 (psletDelta6 r₀ Q (iteratedDeriv 6 V r₀))
    let α₁ := psletAlpha1 k omega e₁ e₂ e₃ e₄
    let α₂ := psletAlpha2 k omega e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    0 < c ∧
      ℓ_D * (ℓ_D + 1) = (ℓ / α) ^ 2 + β₂ ^ 2 - 1 / 4 ∧
      lbar = 2 * (k : ℝ) + L_abs + 1 ∧
      0 < lbar ∧
      r₀ = Real.sqrt (lbar / Real.sqrt c) ∧
      psletEnergy0 Q r₀ (V r₀) = 2 * Real.sqrt c * (2 * (k : ℝ) + L_abs + 1) ∧
      psletEnergy1 Q r₀ omega β k = 0 ∧
      psletEnergy2 Q r₀ β α₁ = 0 ∧
      psletEnergy3 Q r₀ α₂ = 0 ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ =
        2 * Real.sqrt c * (2 * (k : ℝ) + L_abs + 1) ∧
      (Ω * E ≠ 0 →
        psletEnergy0 Q r₀ (V r₀) =
          2 * |Ω * E| * Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) *
            (2 * (k : ℝ) + L_abs + 1)) := by
  dsimp only
  set L_abs : ℝ := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
  set c : ℝ := Ω ^ 2 * E ^ 2 + β₁ ^ 2
  set β : ℝ := -2 * (k : ℝ) - 3 / 2
  set lbar : ℝ := psletEllBar 2 L_abs β
  have hc : 0 < c := by
    rcases hfreq with h | h
    · have hsq : 0 < (Ω * E) ^ 2 := sq_pos_of_ne_zero h
      have : Ω ^ 2 * E ^ 2 = (Ω * E) ^ 2 := by ring
      linarith [sq_nonneg β₁]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg (Ω * E)]
  have hL_nn : 0 ≤ L_abs := Real.sqrt_nonneg _
  have hlbar_eq : lbar = 2 * (k : ℝ) + L_abs + 1 := by
    rw [show lbar = psletEllBar 2 L_abs β from rfl, psletEllBar_def, psletEllD_def]
    dsimp only [β]
    ring
  have hlbar_pos : 0 < lbar := by rw [hlbar_eq]; positivity
  have hℓD : psletEllD 2 L_abs * (psletEllD 2 L_abs + 1) = (ℓ / α) ^ 2 + β₂ ^ 2 - 1 / 4 := by
    rw [psletEllD_def]
    have hsq : L_abs ^ 2 = (ℓ / α) ^ 2 + β₂ ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show (L_abs + (2 - 3) / 2) * (L_abs + (2 - 3) / 2 + 1) = L_abs ^ 2 - 1 / 4 by
      ring]
  have hho := psletHO_exact hc hlbar_pos k
  dsimp only at hho
  obtain ⟨hr0_pos, _, _, hE1, hE2, hE3, hEtot⟩ := hho
  have hr0_sq : ((lbar ^ 2 / c) ^ (1 / 4 : ℝ)) ^ 2 = lbar / Real.sqrt c := by
    rw [← Real.rpow_natCast ((lbar ^ 2 / c) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg lbar), Real.sqrt_sq hlbar_pos.le]
  have hr0_eq : (lbar ^ 2 / c) ^ (1 / 4 : ℝ) = Real.sqrt (lbar / Real.sqrt c) := by
    rw [← hr0_sq, Real.sqrt_sq hr0_pos.le]
  have hE0 : psletEnergy0 (lbar ^ 2) ((lbar ^ 2 / c) ^ (1 / 4 : ℝ))
      (c * ((lbar ^ 2 / c) ^ (1 / 4 : ℝ)) ^ 2) =
      2 * Real.sqrt c * (2 * (k : ℝ) + L_abs + 1) := by
    rw [psletEnergy0_def, hr0_sq, ← hlbar_eq]
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [hlbar_pos.ne', hsc]
    rw [Real.sq_sqrt hc.le]
    ring
  refine ⟨hc, hℓD, hlbar_eq, hlbar_pos, hr0_eq, hE0, hE1, hE2, hE3, ?_, fun hOE ↦ ?_⟩
  · rw [← hlbar_eq]
    exact hEtot
  · rw [hE0]
    have hsqrt : Real.sqrt c = |Ω * E| * Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) := by
      dsimp only [c]
      rw [← Real.sqrt_sq (abs_nonneg (Ω * E)), ← Real.sqrt_mul (by positivity)]
      congr 1
      have hOE2 : Ω ^ 2 * E ^ 2 ≠ 0 := by
        rw [← mul_pow]
        exact pow_ne_zero 2 hOE
      rw [sq_abs, mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hOE2]
    rw [hsqrt]
    ring

/-! ### 2. Fixed-Point Branches `N_±(E)` and Equivalence (`Eqs. (massless 3)`–`(massless 9)`) -/

/-- Branch parameter `N_s(E) = √(1 + β₁² / (Ω² E²)) (2 k + |L| + 1) + s (ℓ / α)`
(`Eq. (massless 9)`; `s = 1` gives `N_+`, `s = -1` gives `N_-`). -/
def cornellMasslessN (α Ω β₁ β₂ ℓ : ℝ) (k : ℕ) (s E : ℝ) : ℝ :=
  Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) *
    (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) + s * (ℓ / α)

/-- Definitional expansion of `cornellMasslessN`. -/
theorem cornellMasslessN_def (α Ω β₁ β₂ ℓ : ℝ) (k : ℕ) (s E : ℝ) :
    cornellMasslessN α Ω β₁ β₂ ℓ k s E =
      Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) + s * (ℓ / α) :=
  cornellMasslessN.eq_1 _ _ _ _ _ _ _ _

/-- Lower bound `1 ≤ N_±(E)` for `s = 1` or `s = -1`, using `|ℓ / α| ≤ |L|` and
`1 ≤ √(1 + β₁² / (Ω² E²))`. -/
theorem cornellMasslessN_ge_one (α Ω β₁ β₂ ℓ : ℝ) (k : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (E : ℝ) : 1 ≤ cornellMasslessN α Ω β₁ β₂ ℓ k s E := by
  rw [cornellMasslessN_def]
  have h1 : 1 ≤ Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ β₁ ^ 2 / (Ω ^ 2 * E ^ 2) by positivity])
  have h2 : |ℓ / α| ≤ Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg β₂])
  have hM : |ℓ / α| + 1 ≤ 2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1 := by
    linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  have hprod : |ℓ / α| + 1 ≤
      Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) := by
    nlinarith [abs_nonneg (ℓ / α)]
  rcases hs with rfl | rfl
  · linarith [neg_le_abs (ℓ / α)]
  · linarith [le_abs_self (ℓ / α)]

/-- Strict positivity `0 < N_±(E)` for `s = 1` or `s = -1`. -/
theorem cornellMasslessN_pos (α Ω β₁ β₂ ℓ : ℝ) (k : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) (E : ℝ) :
    0 < cornellMasslessN α Ω β₁ β₂ ℓ k s E :=
  lt_of_lt_of_le zero_lt_one (cornellMasslessN_ge_one α Ω β₁ β₂ ℓ k hs E)

/-- Unconditional equivalence between `Eq. (massless 2)` and the quadratic equations
`Eqs. (massless 5)` and `(massless 7)` for `Ω ≠ 0`, `E ≠ 0` and any sign of `k_z² + 2 β₁ β₂`. -/
theorem cornellMassless_quant_iff_quadratic {Ω E : ℝ} (hΩ : Ω ≠ 0) (hE : E ≠ 0)
    (α β₁ β₂ ℓ k_z : ℝ) (k : ℕ) :
    (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
      2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) ↔
      (0 < Ω ∧
        ((0 < E ∧ E ^ 2 - 2 * |Ω| * E * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E -
            (k_z ^ 2 + 2 * β₁ * β₂) = 0) ∨
         (E < 0 ∧ E ^ 2 + 2 * |Ω| * E * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E -
            (k_z ^ 2 + 2 * β₁ * β₂) = 0))) ∨
      (Ω < 0 ∧
        ((0 < E ∧ E ^ 2 - 2 * |Ω| * E * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E -
            (k_z ^ 2 + 2 * β₁ * β₂) = 0) ∨
         (E < 0 ∧ E ^ 2 + 2 * |Ω| * E * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E -
            (k_z ^ 2 + 2 * β₁ * β₂) = 0))) := by
  have hΩE : Ω * E ≠ 0 := mul_ne_zero hΩ hE
  have hsqrt : Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) =
      |Ω| * |E| * Real.sqrt (1 + β₁ ^ 2 / (Ω ^ 2 * E ^ 2)) := by
    rw [← abs_mul, ← Real.sqrt_sq (abs_nonneg (Ω * E)), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [sq_abs]
    field_simp [hΩE]
  rw [hsqrt, cornellMasslessN_def, cornellMasslessN_def]
  rcases lt_or_gt_of_ne hΩ with hΩn | hΩp <;> rcases lt_or_gt_of_ne hE with hEn | hEp
  · rw [abs_of_neg hΩn, abs_of_neg hEn]
    constructor
    · intro h
      refine Or.inr ⟨hΩn, Or.inr ⟨hEn, ?_⟩⟩
      linarith
    · rintro (⟨hpos, _⟩ | ⟨_, ⟨hpos, _⟩ | ⟨_, h⟩⟩)
      · linarith
      · linarith
      · linarith
  · rw [abs_of_neg hΩn, abs_of_pos hEp]
    constructor
    · intro h
      refine Or.inr ⟨hΩn, Or.inl ⟨hEp, ?_⟩⟩
      linarith
    · rintro (⟨hpos, _⟩ | ⟨_, ⟨_, h⟩ | ⟨hneg, _⟩⟩)
      · linarith
      · linarith
      · linarith
  · rw [abs_of_pos hΩp, abs_of_neg hEn]
    constructor
    · intro h
      refine Or.inl ⟨hΩp, Or.inr ⟨hEn, ?_⟩⟩
      linarith
    · rintro (⟨_, ⟨hpos, _⟩ | ⟨_, h⟩⟩ | ⟨hneg, _⟩)
      · linarith
      · linarith
      · linarith
  · rw [abs_of_pos hΩp, abs_of_pos hEp]
    constructor
    · intro h
      refine Or.inl ⟨hΩp, Or.inl ⟨hEp, ?_⟩⟩
      linarith
    · rintro (⟨_, ⟨_, h⟩ | ⟨hneg, _⟩⟩ | ⟨hneg, _⟩)
      · linarith
      · linarith
      · linarith

private lemma quad_pos_root_iff {E b c₀ : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) :
    (0 < E ∧ E ^ 2 - 2 * b * E - c₀ = 0) ↔ E = b + Real.sqrt (b ^ 2 + c₀) := by
  have hrad : 0 ≤ b ^ 2 + c₀ := by positivity
  constructor
  · rintro ⟨hE, hq⟩
    have hsq : (E - b) ^ 2 = Real.sqrt (b ^ 2 + c₀) ^ 2 := by
      rw [Real.sq_sqrt hrad]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · linarith
    · have hle : b ≤ Real.sqrt (b ^ 2 + c₀) := by
        nth_rw 1 [← Real.sqrt_sq hb.le]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
  · rintro rfl
    refine ⟨by positivity, ?_⟩
    have hsq := Real.sq_sqrt hrad
    linear_combination hsq

private lemma quad_neg_root_iff {E b c₀ : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) :
    (E < 0 ∧ E ^ 2 + 2 * b * E - c₀ = 0) ↔ E = -b - Real.sqrt (b ^ 2 + c₀) := by
  have h := quad_pos_root_iff (E := -E) hb hc₀
  have heq : (-E) ^ 2 - 2 * b * (-E) - c₀ = E ^ 2 + 2 * b * E - c₀ := by ring
  rw [heq] at h
  constructor <;> intro hyp
  · have hpos := h.mp ⟨by linarith [hyp.1], hyp.2⟩
    linarith
  · have hneg := h.mpr (by linarith)
    exact ⟨by linarith [hneg.1], hneg.2⟩

/-- Equivalence between `Eq. (massless 2)` and the four fixed-point branches `Eqs. (massless 6)`
and `(massless 8)` under `Ω ≠ 0`, `E ≠ 0`, and `0 ≤ k_z² + 2 β₁ β₂`. -/
theorem cornellMassless_quant_iff_fixedPoint {Ω E : ℝ} (hΩ : Ω ≠ 0) (hE : E ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) :
    (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
      2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) ↔
      (0 < Ω ∧
        (E = |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E +
            Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
              k_z ^ 2 + 2 * β₁ * β₂) ∨
         E = -|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E -
            Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
              k_z ^ 2 + 2 * β₁ * β₂))) ∨
      (Ω < 0 ∧
        (E = |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E +
            Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
              k_z ^ 2 + 2 * β₁ * β₂) ∨
         E = -|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E -
            Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
              k_z ^ 2 + 2 * β₁ * β₂))) := by
  rw [cornellMassless_quant_iff_quadratic hΩ hE α β₁ β₂ ℓ k_z k]
  have hNp := cornellMasslessN_pos α Ω β₁ β₂ ℓ k (Or.inl rfl) E
  have hNn := cornellMasslessN_pos α Ω β₁ β₂ ℓ k (Or.inr rfl) E
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  have hb_p : 0 < |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E := mul_pos hΩ_pos hNp
  have hb_n : 0 < |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E := mul_pos hΩ_pos hNn
  have hqp1 := quad_pos_root_iff (E := E) hb_p hc₀
  have hqn1 := quad_neg_root_iff (E := E) hb_n hc₀
  have hqp2 := quad_pos_root_iff (E := E) hb_n hc₀
  have hqn2 := quad_neg_root_iff (E := E) hb_p hc₀
  have hsq_p : (|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E) ^ 2 + (k_z ^ 2 + 2 * β₁ * β₂) =
      Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 + k_z ^ 2 + 2 * β₁ * β₂ := by
    rw [mul_pow, sq_abs]; ring
  have hsq_n : (|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E) ^ 2 + (k_z ^ 2 + 2 * β₁ * β₂) =
      Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 + k_z ^ 2 + 2 * β₁ * β₂ := by
    rw [mul_pow, sq_abs]; ring
  have hre1 : 2 * |Ω| * E * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E =
      2 * (|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E) * E := by ring
  have hre2 : 2 * |Ω| * E * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E =
      2 * (|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E) * E := by ring
  rw [hre1, hre2, hqp1, hqn1, hqp2, hqn2, hsq_p, hsq_n]
  simp only [neg_mul]

/-- Characterization of positive roots (`0 < E`) of `Eq. (massless 2)` by the positive fixed-point
branches in `Eqs. (massless 6)` and `(massless 8)` without needing `E ≠ 0` upfront. -/
theorem cornellMassless_pos_quant_iff_fixedPoint {Ω : ℝ} (hΩ : Ω ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) (E : ℝ) :
    (0 < E ∧
      E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) ↔
      (0 < Ω ∧ E = |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E +
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) ∨
      (Ω < 0 ∧ E = |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E +
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) := by
  have hNp := cornellMasslessN_pos α Ω β₁ β₂ ℓ k (Or.inl rfl) E
  have hNn := cornellMasslessN_pos α Ω β₁ β₂ ℓ k (Or.inr rfl) E
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  constructor
  · rintro ⟨hE, heq⟩
    rcases (cornellMassless_quant_iff_fixedPoint hΩ hE.ne' hc₀ k).mp heq with
      ⟨hΩp, h1 | h2⟩ | ⟨hΩn, h1 | h2⟩
    · exact Or.inl ⟨hΩp, h1⟩
    · have hlt : E < 0 := by
        rw [h2]
        nlinarith [mul_pos hΩ_pos hNn, Real.sqrt_nonneg
          (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 + k_z ^ 2 + 2 * β₁ * β₂)]
      linarith
    · exact Or.inr ⟨hΩn, h1⟩
    · have hlt : E < 0 := by
        rw [h2]
        nlinarith [mul_pos hΩ_pos hNp, Real.sqrt_nonneg
          (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 + k_z ^ 2 + 2 * β₁ * β₂)]
      linarith
  · rintro (⟨hΩp, h1⟩ | ⟨hΩn, h1⟩)
    · have hE : 0 < E := by
        rw [h1]
        have hsr : 0 ≤ Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂) := Real.sqrt_nonneg _
        nlinarith [mul_pos hΩ_pos hNp]
      exact ⟨hE, (cornellMassless_quant_iff_fixedPoint hΩ hE.ne' hc₀ k).mpr
        (Or.inl ⟨hΩp, Or.inl h1⟩)⟩
    · have hE : 0 < E := by
        rw [h1]
        have hsr : 0 ≤ Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂) := Real.sqrt_nonneg _
        nlinarith [mul_pos hΩ_pos hNn]
      exact ⟨hE, (cornellMassless_quant_iff_fixedPoint hΩ hE.ne' hc₀ k).mpr
        (Or.inr ⟨hΩn, Or.inl h1⟩)⟩

/-- Characterization of negative roots (`E < 0`) of `Eq. (massless 2)` by the negative fixed-point
branches in `Eqs. (massless 6)` and `(massless 8)` without needing `E ≠ 0` upfront. -/
theorem cornellMassless_neg_quant_iff_fixedPoint {Ω : ℝ} (hΩ : Ω ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) (E : ℝ) :
    (E < 0 ∧
      E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) ↔
      (0 < Ω ∧ E = -|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E -
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) ∨
      (Ω < 0 ∧ E = -|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E -
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) := by
  have hNp := cornellMasslessN_pos α Ω β₁ β₂ ℓ k (Or.inl rfl) E
  have hNn := cornellMasslessN_pos α Ω β₁ β₂ ℓ k (Or.inr rfl) E
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  constructor
  · rintro ⟨hE, heq⟩
    rcases (cornellMassless_quant_iff_fixedPoint hΩ hE.ne hc₀ k).mp heq with
      ⟨hΩp, h1 | h2⟩ | ⟨hΩn, h1 | h2⟩
    · have hgt : 0 < E := by
        rw [h1]
        have hsr : 0 ≤ Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂) := Real.sqrt_nonneg _
        nlinarith [mul_pos hΩ_pos hNp]
      linarith
    · exact Or.inl ⟨hΩp, h2⟩
    · have hgt : 0 < E := by
        rw [h1]
        have hsr : 0 ≤ Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂) := Real.sqrt_nonneg _
        nlinarith [mul_pos hΩ_pos hNn]
      linarith
    · exact Or.inr ⟨hΩn, h2⟩
  · rintro (⟨hΩp, h2⟩ | ⟨hΩn, h2⟩)
    · have hE : E < 0 := by
        rw [h2]
        nlinarith [mul_pos hΩ_pos hNn, Real.sqrt_nonneg
          (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 + k_z ^ 2 + 2 * β₁ * β₂)]
      exact ⟨hE, (cornellMassless_quant_iff_fixedPoint hΩ hE.ne hc₀ k).mpr
        (Or.inl ⟨hΩp, Or.inr h2⟩)⟩
    · have hE : E < 0 := by
        rw [h2]
        nlinarith [mul_pos hΩ_pos hNp, Real.sqrt_nonneg
          (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 + k_z ^ 2 + 2 * β₁ * β₂)]
      exact ⟨hE, (cornellMassless_quant_iff_fixedPoint hΩ hE.ne hc₀ k).mpr
        (Or.inr ⟨hΩn, Or.inr h2⟩)⟩

/-! ### 3. Existence and Uniqueness of Implicit Fixed-Point Roots (`k_z² + 2 β₁ β₂ ≥ 0`) -/

private noncomputable def cornellMasslessG (α Ω β₁ β₂ ℓ k_z : ℝ) (k : ℕ) (E : ℝ) : ℝ :=
  E - 2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E ^ 2) *
      (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) -
    2 * (ℓ / α) * Ω - (k_z ^ 2 + 2 * β₁ * β₂) / E

private lemma cornellMasslessG_mul_eq {α Ω β₁ β₂ ℓ k_z E : ℝ} (k : ℕ) (hE : 0 < E) :
    E * cornellMasslessG α Ω β₁ β₂ ℓ k_z k E =
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂)) -
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) := by
  have hsqrt : E * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E ^ 2) =
      Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hE.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hE.ne']
  dsimp only [cornellMasslessG]
  calc E * (E - 2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) -
        2 * (ℓ / α) * Ω - (k_z ^ 2 + 2 * β₁ * β₂) / E)
      = E ^ 2 - 2 * (E * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E ^ 2)) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) -
        2 * (ℓ / α) * Ω * E - E * ((k_z ^ 2 + 2 * β₁ * β₂) / E) := by ring
    _ = _ := by rw [hsqrt, mul_div_cancel₀ _ hE.ne']; ring

private lemma cornellMasslessG_strictMonoOn {α Ω β₁ β₂ ℓ k_z : ℝ}
    (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) :
    StrictMonoOn (cornellMasslessG α Ω β₁ β₂ ℓ k_z k) (Set.Ioi 0) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  have hE1_pos : 0 < E₁ := mem_Ioi.mp hE₁
  have hE2_pos : 0 < E₂ := mem_Ioi.mp hE₂
  have hM : 0 ≤ 2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1 := by positivity
  have hdiv1 : β₁ ^ 2 / E₂ ^ 2 ≤ β₁ ^ 2 / E₁ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg β₁) (sq_pos_of_pos hE1_pos)
      (pow_le_pow_left₀ hE1_pos.le hlt.le 2)
  have hsr : Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E₂ ^ 2) ≤ Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E₁ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul : 2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E₂ ^ 2) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) ≤
      2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E₁ ^ 2) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  have hdiv2 : (k_z ^ 2 + 2 * β₁ * β₂) / E₂ ≤ (k_z ^ 2 + 2 * β₁ * β₂) / E₁ :=
    div_le_div_of_nonneg_left hc₀ hE1_pos hlt.le
  dsimp only [cornellMasslessG]
  linarith

private lemma cornellMasslessG_continuousOn (α Ω β₁ β₂ ℓ k_z : ℝ) (k : ℕ) :
    ContinuousOn (cornellMasslessG α Ω β₁ β₂ ℓ k_z k) (Set.Ioi 0) := by
  have hne : ∀ E ∈ Set.Ioi (0 : ℝ), E ≠ 0 := fun _ h ↦ (mem_Ioi.mp h).ne'
  have hne2 : ∀ E ∈ Set.Ioi (0 : ℝ), E ^ 2 ≠ 0 := fun E h ↦ pow_ne_zero 2 (hne E h)
  have hrad : ContinuousOn (fun E : ℝ ↦ Ω ^ 2 + β₁ ^ 2 / E ^ 2) (Set.Ioi 0) :=
    continuousOn_const.add (continuousOn_const.div (continuousOn_pow 2) hne2)
  exact (((continuousOn_id.sub
    ((continuousOn_const.mul hrad.sqrt).mul continuousOn_const)).sub continuousOn_const).sub
    (continuousOn_const.div continuousOn_id hne))

/-- Existence and uniqueness of a positive energy `E > 0` satisfying `Eq. (massless 2)` whenever
`Ω ≠ 0` and `0 ≤ k_z² + 2 β₁ β₂`. -/
theorem cornellMassless_existsUnique_pos_energy {Ω : ℝ} (hΩ : Ω ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) :
    ∃! E : ℝ, 0 < E ∧
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) := by
  set L := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
  set M := 2 * (k : ℝ) + L + 1
  set c₀ := k_z ^ 2 + 2 * β₁ * β₂
  have hM_ge : |ℓ / α| + 1 ≤ M := by
    have hL : |ℓ / α| ≤ L := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg β₂])
    dsimp only [M]
    linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith [abs_nonneg (ℓ / α)]) hM_ge
  have hiff (E : ℝ) (hE : 0 < E) :
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - c₀ = 2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) * M) ↔
        cornellMasslessG α Ω β₁ β₂ ℓ k_z k E = 0 := by
    rw [← sub_eq_zero, ← cornellMasslessG_mul_eq k hE, mul_eq_zero, or_iff_right hE.ne']
  have hex : ∃ E : ℝ, 0 < E ∧ cornellMasslessG α Ω β₁ β₂ ℓ k_z k E = 0 := by
    by_cases hzero : β₁ = 0 ∧ c₀ = 0
    · rcases hzero with ⟨rfl, hc0⟩
      let s : ℝ := if 0 < Ω then ℓ / α else -(ℓ / α)
      have hs_eq : s * |Ω| = (ℓ / α) * Ω := by
        rcases lt_or_gt_of_ne hΩ with hΩn | hΩp
        · simp [s, not_lt.mpr hΩn.le, abs_of_neg hΩn]
        · simp [s, hΩp, abs_of_pos hΩp]
      have hMs : 1 ≤ M + s := by
        dsimp only [s]
        split_ifs <;> linarith [le_abs_self (ℓ / α), neg_le_abs (ℓ / α)]
      let E₀ : ℝ := 2 * |Ω| * (M + s)
      have hE₀_pos : 0 < E₀ := mul_pos (mul_pos two_pos (abs_pos.mpr hΩ)) (by linarith)
      refine ⟨E₀, hE₀_pos, ?_⟩
      dsimp only [cornellMasslessG]
      have hc0' : k_z ^ 2 + 2 * 0 * β₂ = 0 := hc0
      rw [zero_pow two_ne_zero, zero_div, add_zero, Real.sqrt_sq_eq_abs, hc0', zero_div,
        sub_zero]
      dsimp only [E₀]
      linarith
    · have hC₀_pos : 0 < 2 * |β₁| * M + c₀ := by
        by_cases hb1 : β₁ = 0
        · have hc_ne : c₀ ≠ 0 := fun hc0 ↦ hzero ⟨hb1, hc0⟩
          have hc_pos : 0 < c₀ := lt_of_le_of_ne hc₀ hc_ne.symm
          simpa [hb1] using hc_pos
        · have h1 : 0 < 2 * |β₁| * M :=
            mul_pos (mul_pos two_pos (abs_pos.mpr hb1)) hM_pos
          linarith
      set C₀ := 2 * |β₁| * M + c₀
      set A := 2 * |ℓ / α| * |Ω|
      let E_lo : ℝ := min 1 (C₀ / (2 * (1 + A)))
      have hA_nn : 0 ≤ A := by positivity
      have h1A_pos : 0 < 1 + A := by linarith
      have hE_lo_pos : 0 < E_lo := lt_min one_pos (by positivity)
      have hE_lo_le1 : E_lo ≤ 1 := min_le_left _ _
      have hE_lo_le2 : E_lo ≤ C₀ / (2 * (1 + A)) := min_le_right _ _
      have hmul_lo : E_lo * cornellMasslessG α Ω β₁ β₂ ℓ k_z k E_lo < 0 := by
        rw [cornellMasslessG_mul_eq k hE_lo_pos]
        have hsr : |β₁| ≤ Real.sqrt (Ω ^ 2 * E_lo ^ 2 + β₁ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E_lo)])
        have hlin : -((ℓ / α) * Ω * E_lo) ≤ |ℓ / α| * |Ω| * E_lo := by
          have h1 : -((ℓ / α) * Ω) ≤ |(ℓ / α) * Ω| := neg_le_abs _
          rw [abs_mul] at h1
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right h1 hE_lo_pos.le
        have hquad : E_lo ^ 2 + A * E_lo ≤ C₀ / 2 := by
          calc E_lo ^ 2 + A * E_lo = E_lo * (E_lo + A) := by ring
            _ ≤ E_lo * (1 + A) := mul_le_mul_of_nonneg_left (by linarith) hE_lo_pos.le
            _ ≤ (C₀ / (2 * (1 + A))) * (1 + A) :=
              mul_le_mul_of_nonneg_right hE_lo_le2 h1A_pos.le
            _ = C₀ / 2 := by field_simp [h1A_pos.ne']
        have hsrM : 2 * |β₁| * M ≤ 2 * Real.sqrt (Ω ^ 2 * E_lo ^ 2 + β₁ ^ 2) * M :=
          mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
        dsimp only [A, C₀] at hquad ⊢
        linarith
      have hg_lo : cornellMasslessG α Ω β₁ β₂ ℓ k_z k E_lo < 0 :=
        neg_of_mul_neg_right hmul_lo hE_lo_pos.le
      let B := 2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2) * M + 2 * |(ℓ / α) * Ω| + c₀
      have hB_nn : 0 ≤ B := by positivity
      let E_hi : ℝ := B + 1
      have hE_hi_ge1 : 1 ≤ E_hi := by linarith
      have hE_lo_le_hi : E_lo ≤ E_hi := hE_lo_le1.trans hE_hi_ge1
      have hg_hi : 0 < cornellMasslessG α Ω β₁ β₂ ℓ k_z k E_hi := by
        have hE_hi_sq : 1 ≤ E_hi ^ 2 := by nlinarith
        have hdiv_b : β₁ ^ 2 / E_hi ^ 2 ≤ β₁ ^ 2 :=
          div_le_self (sq_nonneg β₁) hE_hi_sq
        have hsr_hi : Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E_hi ^ 2) ≤ Real.sqrt (Ω ^ 2 + β₁ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        have hdiv_c : c₀ / E_hi ≤ c₀ := div_le_self hc₀ hE_hi_ge1
        have hmul_hi : 2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2 / E_hi ^ 2) * M ≤
            2 * Real.sqrt (Ω ^ 2 + β₁ ^ 2) * M :=
          mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
        have hlin_hi : 2 * ((ℓ / α) * Ω) ≤ 2 * |(ℓ / α) * Ω| := by
          linarith [le_abs_self ((ℓ / α) * Ω)]
        dsimp only [cornellMasslessG, E_hi, B] at hmul_hi ⊢
        linarith
      have hIcc : Set.Icc E_lo E_hi ⊆ Set.Ioi 0 :=
        fun x hx ↦ lt_of_lt_of_le hE_lo_pos hx.1
      have hmem : (0 : ℝ) ∈ Set.Icc (cornellMasslessG α Ω β₁ β₂ ℓ k_z k E_lo)
          (cornellMasslessG α Ω β₁ β₂ ℓ k_z k E_hi) := ⟨hg_lo.le, hg_hi.le⟩
      obtain ⟨E, hE_Icc, hE_root⟩ := intermediate_value_Icc hE_lo_le_hi
        ((cornellMasslessG_continuousOn α Ω β₁ β₂ ℓ k_z k).mono hIcc) hmem
      exact ⟨E, hIcc hE_Icc, hE_root⟩
  obtain ⟨E, hE_pos, hE_root⟩ := hex
  refine ⟨E, ⟨hE_pos, (hiff E hE_pos).mpr hE_root⟩, fun E' ⟨hE'_pos, hE'⟩ ↦ ?_⟩
  have hE'_root := (hiff E' hE'_pos).mp hE'
  exact (cornellMasslessG_strictMonoOn hc₀ k).injOn hE'_pos hE_pos (hE'_root.trans hE_root.symm)

/-- Existence and uniqueness of a negative energy `E < 0` satisfying `Eq. (massless 2)` whenever
`Ω ≠ 0` and `0 ≤ k_z² + 2 β₁ β₂`. -/
theorem cornellMassless_existsUnique_neg_energy {Ω : ℝ} (hΩ : Ω ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) :
    ∃! E : ℝ, E < 0 ∧
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) := by
  obtain ⟨y, hy, hy_uniq⟩ :=
    cornellMassless_existsUnique_pos_energy (neg_ne_zero.mpr hΩ) (α := α) (β₁ := β₁)
      (β₂ := β₂) (ℓ := ℓ) hc₀ k
  have hsymm (E : ℝ) :
      ((-E) ^ 2 - 2 * (ℓ / α) * (-Ω) * (-E) - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt ((-Ω) ^ 2 * (-E) ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) ↔
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) := by
    rw [show (-E) ^ 2 - 2 * (ℓ / α) * (-Ω) * (-E) - (k_z ^ 2 + 2 * β₁ * β₂) =
        E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) by ring,
      show (-Ω) ^ 2 * (-E) ^ 2 + β₁ ^ 2 = Ω ^ 2 * E ^ 2 + β₁ ^ 2 by ring]
  refine ⟨-y, ⟨by linarith [hy.1], (hsymm (-y)).mp (by simpa using hy.2)⟩, fun E ⟨hEn, hE⟩ ↦ ?_⟩
  have hEy := hy_uniq (-E) ⟨by linarith, (hsymm E).mpr hE⟩
  linarith

/-- Existence and uniqueness of the fixed-point solution on the positive branch of
`Eqs. (massless 6)` and `(massless 8)` when `Ω ≠ 0` and `0 ≤ k_z² + 2 β₁ β₂`. -/
theorem cornellMassless_existsUnique_pos_fixedPoint {Ω : ℝ} (hΩ : Ω ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) :
    ∃! E : ℝ,
      (0 < Ω ∧ E = |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E +
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) ∨
      (Ω < 0 ∧ E = |Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E +
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) := by
  simpa only [← cornellMassless_pos_quant_iff_fixedPoint hΩ hc₀ k] using
    cornellMassless_existsUnique_pos_energy hΩ hc₀ k

/-- Existence and uniqueness of the fixed-point solution on the negative branch of
`Eqs. (massless 6)` and `(massless 8)` when `Ω ≠ 0` and `0 ≤ k_z² + 2 β₁ β₂`. -/
theorem cornellMassless_existsUnique_neg_fixedPoint {Ω : ℝ} (hΩ : Ω ≠ 0)
    {α β₁ β₂ ℓ k_z : ℝ} (hc₀ : 0 ≤ k_z ^ 2 + 2 * β₁ * β₂) (k : ℕ) :
    ∃! E : ℝ,
      (0 < Ω ∧ E = -|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E -
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) ∨
      (Ω < 0 ∧ E = -|Ω| * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E -
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) := by
  simpa only [← cornellMassless_neg_quant_iff_fixedPoint hΩ hc₀ k] using
    cornellMassless_existsUnique_neg_energy hΩ hc₀ k

/-! ### 4. Branch and Radicand Counterexamples When `k_z² + 2 β₁ β₂ < 0` (`main.tex:1062-1095`) -/

/-- Counterexample showing that when `k_z² + 2 β₁ β₂ < 0`, a positive solution `E = 4` of
`Eq. (massless 2)` with `Ω > 0` misses the paper's `+√` branch in `Eq. (massless 6)` (`6 ≠ 4`)
and instead lies on the `-√` branch (`5 - 1 = 4`). -/
theorem cornellMassless_neg_discriminant_branch_counterexample :
    let α : ℝ := 1; let ℓ : ℝ := 0; let β₁ : ℝ := 4; let β₂ : ℝ := -3
    let k_z : ℝ := 0; let k : ℕ := 0; let Ω : ℝ := 3 / 4; let E : ℝ := 4
    let Np := cornellMasslessN α Ω β₁ β₂ ℓ k 1 E
    0 < Ω ∧ 0 < E ∧ k_z ^ 2 + 2 * β₁ * β₂ < 0 ∧
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
          (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) ∧
      (|Ω| * Np + Real.sqrt (Ω ^ 2 * Np ^ 2 + k_z ^ 2 + 2 * β₁ * β₂) = 6 ∧ (6 : ℝ) ≠ E) ∧
      |Ω| * Np - Real.sqrt (Ω ^ 2 * Np ^ 2 + k_z ^ 2 + 2 * β₁ * β₂) = E := by
  dsimp only
  have hN : cornellMasslessN 1 (3 / 4) 4 (-3) 0 0 1 4 = 20 / 3 := by
    rw [cornellMasslessN_def]
    rw [show 1 + (4 : ℝ) ^ 2 / ((3 / 4) ^ 2 * 4 ^ 2) = (5 / 3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num),
      show (0 / (1 : ℝ)) ^ 2 + (-3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hsr1 : Real.sqrt ((3 / 4 : ℝ) ^ 2 * 4 ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 / 4 : ℝ) ^ 2 * 4 ^ 2 + 4 ^ 2 = (5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsr2 : Real.sqrt ((0 / (1 : ℝ)) ^ 2 + (-3 : ℝ) ^ 2) = 3 := by
    rw [show (0 / (1 : ℝ)) ^ 2 + (-3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsr3 : Real.sqrt ((3 / 4 : ℝ) ^ 2 * (20 / 3) ^ 2 + 0 ^ 2 + 2 * 4 * (-3)) = 1 := by
    rw [show (3 / 4 : ℝ) ^ 2 * (20 / 3) ^ 2 + 0 ^ 2 + 2 * 4 * (-3) = (1 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hN, hsr1, hsr2, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hsr3]
  norm_num

/-- Counterexample showing that when `k_z² + 2 β₁ β₂ < 0`, the square-root radicand in
`Eq. (massless 6)` can become negative at `E > 0`. -/
theorem cornellMassless_neg_radicand_counterexample :
    (1 / 100 : ℝ) ^ 2 * cornellMasslessN 1 (1 / 100) 1 (-1) 0 0 1 10 ^ 2 +
      (0 : ℝ) ^ 2 + 2 * 1 * (-1) < 0 := by
  rw [cornellMasslessN_def]
  rw [show 1 + (1 : ℝ) ^ 2 / ((1 / 100) ^ 2 * 10 ^ 2) = 101 by norm_num,
    show (0 / (1 : ℝ)) ^ 2 + (-1 : ℝ) ^ 2 = (1 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-! ### 5. Laguerre `L²((0, ∞))` Eigenfunctions, 4D Eigenstates, and STAD Symmetry -/

/-- Smoothness (`C^∞`), `L²((0, ∞))` orthonormality, boundary decay at `0⁺` and `∞`, and
exact solution of `Eq. (massless KG1)` for the Laguerre Sturm–Liouville radial modes. -/
theorem cornellMassless_radial_eigenfunction_props {α Ω β₁ β₂ ℓ k_z E : ℝ}
    (hfreq : Ω * E ≠ 0 ∨ β₁ ≠ 0) (k : ℕ) :
    let β := Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2)
    let ξ := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
    let R : ℕ → ℝ → ℝ := fun n ↦ ODE.laguerreSturmFunction β ξ n
    (∀ j, ContDiffOn ℝ ∞ (R j) (Set.Ioi 0)) ∧
      (∀ j n, IntegrableOn (fun r ↦ R j r * R n r) (Set.Ioi 0)) ∧
      (∀ j n, ∫ r in Set.Ioi (0 : ℝ), R j r * R n r = if j = n then 1 else 0) ∧
      (∀ j, Tendsto (R j) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ j, Tendsto (R j) atTop (𝓝 0)) ∧
      ((E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
        2 * β * (2 * (k : ℝ) + ξ + 1)) →
        ∀ r ∈ Set.Ioi (0 : ℝ),
          heun1Residual α Ω 0 β₁ β₂ ℓ k_z E (R k) r = 0 ∧
            deriv (deriv (R k)) r -
              ((ξ ^ 2 - 1 / 4) / r ^ 2 + β ^ 2 * r ^ 2 -
                (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 2 * β₁ * β₂)) * R k r = 0) := by
  dsimp only
  set β := Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2)
  set ξ := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
  have hc : 0 < Ω ^ 2 * E ^ 2 + β₁ ^ 2 := by
    rcases hfreq with h | h
    · have : Ω ^ 2 * E ^ 2 = (Ω * E) ^ 2 := by ring
      linarith [sq_pos_of_ne_zero h, sq_nonneg β₁]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg (Ω * E)]
  have hβ : 0 < β := Real.sqrt_pos.mpr hc
  have hξ_nn : 0 ≤ ξ := Real.sqrt_nonneg _
  have hξ_gt1 : -1 < ξ := by linarith
  have hξ_gt_half : -1 / 2 < ξ := by linarith
  refine ⟨fun j ↦ (ODE.contDiffOn_laguerreSturmFunction β ξ j).of_le le_top,
    fun j n ↦ ODE.integrableOn_laguerreSturmFunction_mul hβ hξ_gt1 j n,
    fun j n ↦ ODE.integral_laguerreSturmFunction_mul hβ hξ_gt1 j n,
    fun j ↦ ODE.tendsto_laguerreSturmFunction_zero_right β hξ_gt_half j,
    fun j ↦ ODE.tendsto_laguerreSturmFunction_atTop hβ ξ j,
    fun hquant r hr ↦ ?_⟩
  have hode := ODE.laguerreSturmFunction_ode β ξ k (mem_Ioi.mp hr)
  have hβ2 : β ^ 2 = Ω ^ 2 * E ^ 2 + β₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hξ2 : ξ ^ 2 = (ℓ / α) ^ 2 + β₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hmain : deriv (deriv (ODE.laguerreSturmFunction β ξ k)) r -
      ((ξ ^ 2 - 1 / 4) / r ^ 2 + β ^ 2 * r ^ 2 -
        (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - 2 * β₁ * β₂)) *
        ODE.laguerreSturmFunction β ξ k r = 0 := by
    linear_combination hquant * ODE.laguerreSturmFunction β ξ k r - hode
  refine ⟨?_, hmain⟩
  rw [cornellMassless_heun1_eq, Real.sq_sqrt (by positivity), ← hβ2, ← hξ2]
  exact hmain

private lemma contDiffAt_deriv_Ioi {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace ℝ 𝕜] {f : ℝ → 𝕜} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r := by
  have hAt : ContDiffAt ℝ 2 f r :=
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) r := hAt.fderiv_right (by norm_num)
  have heq : deriv f = fun t ↦ (fderiv ℝ f t) 1 :=
    funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
  exact ⟨hAt.differentiableAt (by norm_num),
    heq ▸ (hf1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)⟩

private lemma srSeparatedWavefunction_diff {E ℓ k_z : ℝ} {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R (Set.Ioi 0)) {x : Fin 4 → ℝ} (hx1 : 0 < x 1) :
    (∀ r ∈ Set.Ioi (0 : ℝ),
        DifferentiableAt ℝ (fun t : ℝ ↦ (R t : ℂ)) r ∧
        DifferentiableAt ℝ (deriv (fun t : ℝ ↦ (R t : ℂ))) r) ∧
      (∀ μ ν : Fin 4,
        DifferentiableAt ℝ (fun s : ℝ ↦
          srSeparatedWavefunction E ℓ k_z (fun t ↦ (R t : ℂ)) (Function.update x μ s)) (x μ) ∧
        DifferentiableAt ℝ (fun s : ℝ ↦
          partialDeriv4 ν (srSeparatedWavefunction E ℓ k_z (fun t ↦ (R t : ℂ)))
            (Function.update x μ s)) (x μ)) := by
  let Rℂ : ℝ → ℂ := fun t ↦ (R t : ℂ)
  let Ψ := srSeparatedWavefunction E ℓ k_z Rℂ
  let f : ℝ → ℂ := fun t ↦ Rℂ t / ((Real.sqrt t : ℝ) : ℂ)
  let coeff (μ : Fin 4) : ℝ :=
    if μ = 0 then -E else if μ = 2 then ℓ else if μ = 3 then k_z else 0
  have hRℂ_cd : ContDiffOn ℝ ∞ Rℂ (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hR
  have hf_cd : ContDiffOn ℝ ∞ f (Set.Ioi 0) := by
    have hsq : ContDiffOn ℝ ∞ Real.sqrt (Set.Ioi 0) := fun t ht ↦
      ((Real.contDiffAt_sqrt (mem_Ioi.mp ht).ne').of_le le_top).contDiffWithinAt
    have hdiv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ R t / Real.sqrt t) (Set.Ioi 0) :=
      hR.div hsq fun t ht ↦ (Real.sqrt_pos.mpr (mem_Ioi.mp ht)).ne'
    have hf_eq : f = fun t : ℝ ↦ ((R t / Real.sqrt t : ℝ) : ℂ) := by
      ext t; simp [f, Rℂ]
    rw [hf_eq]
    exact (Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hdiv
  have hRℂ_diff : ∀ r ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ Rℂ r ∧ DifferentiableAt ℝ (deriv Rℂ) r :=
    fun _ hr ↦ contDiffAt_deriv_Ioi hRℂ_cd hr
  have hf_diff : ∀ r ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r :=
    fun _ hr ↦ contDiffAt_deriv_Ioi hf_cd hr
  have hphase_upd {μ : Fin 4} (hμ : μ ≠ 1) (y : Fin 4 → ℝ) (z : ℂ) :
      HasDerivAt (fun s : ℝ ↦
        Complex.exp (Complex.I * ((ℓ * Function.update y μ s 2 +
          k_z * Function.update y μ s 3 - E * Function.update y μ s 0 : ℝ) : ℂ)) * z)
        (Complex.I * (coeff μ : ℂ) *
          (Complex.exp (Complex.I * ((ℓ * y 2 + k_z * y 3 - E * y 0 : ℝ) : ℂ)) * z))
        (y μ) := by
    have hlin : ∀ s, ℓ * Function.update y μ s 2 + k_z * Function.update y μ s 3 -
        E * Function.update y μ s 0 =
        ℓ * y 2 + k_z * y 3 - E * y 0 + coeff μ * (s - y μ) := by
      intro s
      fin_cases μ
      · simp [coeff]; ring
      · exact absurd rfl hμ
      · simp [coeff]; ring
      · simp [coeff]; ring
    have hd : HasDerivAt (fun s : ℝ ↦
        ℓ * y 2 + k_z * y 3 - E * y 0 + coeff μ * (s - y μ)) (coeff μ) (y μ) := by
      simpa using (((hasDerivAt_id' (y μ)).sub_const (y μ)).const_mul (coeff μ)).const_add
        (ℓ * y 2 + k_z * y 3 - E * y 0)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I *
        ((ℓ * y 2 + k_z * y 3 - E * y 0 + coeff μ * (s - y μ) : ℝ) : ℂ)) * z)
        (Complex.I * (coeff μ : ℂ) *
          (Complex.exp (Complex.I * ((ℓ * y 2 + k_z * y 3 - E * y 0 : ℝ) : ℂ)) * z))
        (y μ) := by
      simpa [sub_self, mul_zero, add_zero, mul_assoc, mul_left_comm, mul_comm] using
        ((hd.ofReal_comp.const_mul Complex.I).cexp.mul_const z)
    simpa only [hlin] using hexp
  have hpd (ν : Fin 4) (y : Fin 4 → ℝ) (hy1 : 0 < y 1) :
      partialDeriv4 ν Ψ y =
        if ν = 1 then
          Complex.exp (Complex.I * ((ℓ * y 2 + k_z * y 3 - E * y 0 : ℝ) : ℂ)) * deriv f (y 1)
        else (Complex.I * (coeff ν : ℂ)) * Ψ y := by
    by_cases hν : ν = 1
    · subst hν
      have hfun : (fun s : ℝ ↦ Ψ (Function.update y 1 s)) =
          fun s : ℝ ↦ Complex.exp (Complex.I *
            ((ℓ * y 2 + k_z * y 3 - E * y 0 : ℝ) : ℂ)) * f s := by
        ext s; simp [Ψ, srSeparatedWavefunction_def, f, Rℂ]
      rw [partialDeriv4_def, hfun, (((hf_diff (y 1) hy1).1.hasDerivAt).const_mul _).deriv]
      simp
    · have hfun : (fun s : ℝ ↦ Ψ (Function.update y ν s)) =
          fun s : ℝ ↦ Complex.exp (Complex.I * ((ℓ * Function.update y ν s 2 +
            k_z * Function.update y ν s 3 -
              E * Function.update y ν s 0 : ℝ) : ℂ)) * f (y 1) := by
        ext s
        simp [Ψ, srSeparatedWavefunction_def, f, Rℂ, Function.update_of_ne (Ne.symm hν)]
      rw [partialDeriv4_def, hfun, (hphase_upd hν y (f (y 1))).deriv]
      simp [hν, Ψ, srSeparatedWavefunction_def, f, Rℂ]
  refine ⟨hRℂ_diff, fun μ ν ↦ ?_⟩
  have hΨ_mu : DifferentiableAt ℝ (fun s : ℝ ↦ Ψ (Function.update x μ s)) (x μ) := by
    by_cases hμ : μ = 1
    · subst hμ
      have hfun : (fun s : ℝ ↦ Ψ (Function.update x 1 s)) =
          fun s : ℝ ↦ Complex.exp (Complex.I *
            ((ℓ * x 2 + k_z * x 3 - E * x 0 : ℝ) : ℂ)) * f s := by
        ext s; simp [Ψ, srSeparatedWavefunction_def, f, Rℂ]
      rw [hfun]
      exact (hf_diff (x 1) hx1).1.const_mul _
    · have hfun : (fun s : ℝ ↦ Ψ (Function.update x μ s)) =
          fun s : ℝ ↦ Complex.exp (Complex.I * ((ℓ * Function.update x μ s 2 +
            k_z * Function.update x μ s 3 -
              E * Function.update x μ s 0 : ℝ) : ℂ)) * f (x 1) := by
        ext s
        simp [Ψ, srSeparatedWavefunction_def, f, Rℂ, Function.update_of_ne (Ne.symm hμ)]
      rw [hfun]
      exact (hphase_upd hμ x (f (x 1))).differentiableAt
  refine ⟨hΨ_mu, ?_⟩
  by_cases hμ1 : μ = 1
  · subst hμ1
    have hev : (fun s : ℝ ↦ partialDeriv4 ν Ψ (Function.update x 1 s)) =ᶠ[𝓝 (x 1)]
        fun s : ℝ ↦
          if ν = 1 then
            Complex.exp (Complex.I * ((ℓ * x 2 + k_z * x 3 - E * x 0 : ℝ) : ℂ)) * deriv f s
          else (Complex.I * (coeff ν : ℂ)) * Ψ (Function.update x 1 s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx1] with s hs
      have hupd1 : Function.update x 1 s 1 = s := Function.update_self _ _ _
      rw [hpd ν (Function.update x 1 s) (by rwa [hupd1])]
      simp
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    split_ifs
    · exact (hf_diff (x 1) hx1).2.const_mul _
    · exact hΨ_mu.const_mul _
  · have hfn : (fun s : ℝ ↦ partialDeriv4 ν Ψ (Function.update x μ s)) =
        fun s : ℝ ↦
          if ν = 1 then
            Complex.exp (Complex.I * ((ℓ * Function.update x μ s 2 +
              k_z * Function.update x μ s 3 - E * Function.update x μ s 0 : ℝ) : ℂ)) *
              deriv f (x 1)
          else (Complex.I * (coeff ν : ℂ)) * Ψ (Function.update x μ s) := by
      ext s
      have hupd1 : Function.update x μ s 1 = x 1 := Function.update_of_ne (Ne.symm hμ1) _ _
      rw [hpd ν (Function.update x μ s) (by rwa [hupd1]), hupd1]
    rw [hfn]
    split_ifs
    · exact (hphase_upd hμ1 x (deriv f (x 1))).differentiableAt
    · exact hΨ_mu.const_mul _

/-- Complete 4D gauge-covariant Klein–Gordon eigenstate (`Eq. (EM-KG eq)`) for a massless particle
in Som–Raychaudhuri spacetime with Cornell Lorentz scalar potential `S(r) = β₁ r + β₂ / r`. -/
theorem cornellMassless_kg_eigenstate {α Ω β₁ β₂ ℓ k_z E : ℝ} (hα : α ≠ 0)
    (hfreq : Ω * E ≠ 0 ∨ β₁ ≠ 0) (k : ℕ)
    (hquant : E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
      2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
        (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1)) :
    let β := Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2)
    let ξ := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
    let R := ODE.laguerreSturmFunction β ξ k
    let Ψ := srSeparatedWavefunction E ℓ k_z (fun r ↦ (R r : ℂ))
    ∀ x : Fin 4 → ℝ, 0 < x 1 →
      kgCovariantOp α Ω (fun _ ↦ 0) (fun _ ↦ 0) 0 (fun r ↦ β₁ * r + β₂ / r) Ψ x = 0 := by
  dsimp only
  set β := Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2)
  set ξ := Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)
  set R := ODE.laguerreSturmFunction β ξ k
  set Ψ := srSeparatedWavefunction E ℓ k_z (fun r ↦ (R r : ℂ))
  have hprops := cornellMassless_radial_eigenfunction_props
    (α := α) (β₂ := β₂) (ℓ := ℓ) (k_z := k_z) hfreq k
  dsimp only at hprops
  obtain ⟨hcd, _, _, _, _, hode⟩ := hprops
  intro x hx1
  obtain ⟨hRℂ, hΨ⟩ := srSeparatedWavefunction_diff (E := E) (ℓ := ℓ) (k_z := k_z) (hcd k) hx1
  rw [kgCovariantOp_eq_generalPDMKGOp hα 0 (fun r ↦ β₁ * r + β₂ / r) hx1 hΨ,
    generalPDMKGOp_srSeparatedWavefunction_eq_zero_iff hα (fun _ ↦ 0) (fun _ ↦ 0) 0
      (fun r ↦ β₁ * r + β₂ / r) E ℓ k_z hx1 hRℂ,
    pdmKG1Residual_cornell_eq hα Ω 0 β₁ β₂ ℓ k_z E hx1
      (fun r hr ↦ (contDiffAt_deriv_Ioi (hcd k) hr).1)
      (contDiffAt_deriv_Ioi (hcd k) hx1).2,
    (hode hquant (x 1) hx1).1]
  simp

/-- Non-vacuous 4D massless Cornell eigenstate in the negative-discriminant regime
`k_z² + 2 β₁ β₂ = -24 < 0` (`α = 1, Ω = 3/4, β₁ = 4, β₂ = -3, ℓ = 0, k_z = 0, k = 0, E = 4`). -/
theorem cornellMassless_neg_discriminant_kg_eigenstate :
    let R := ODE.laguerreSturmFunction 5 3 0
    let Ψ := srSeparatedWavefunction 4 0 0 (fun r ↦ (R r : ℂ))
    ((0 : ℝ) ^ 2 + 2 * 4 * (-3) < 0) ∧
      (∫ r in Set.Ioi (0 : ℝ), R r ^ 2 = 1) ∧
      (∀ x : Fin 4 → ℝ, 0 < x 1 →
        kgCovariantOp 1 (3 / 4) (fun _ ↦ 0) (fun _ ↦ 0) 0
          (fun r ↦ 4 * r + (-3) / r) Ψ x = 0) := by
  have hsq1 : Real.sqrt ((3 / 4 : ℝ) ^ 2 * 4 ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 / 4 : ℝ) ^ 2 * 4 ^ 2 + 4 ^ 2 = (5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt ((0 / (1 : ℝ)) ^ 2 + (-3 : ℝ) ^ 2) = 3 := by
    rw [show (0 / (1 : ℝ)) ^ 2 + (-3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hquant : (4 : ℝ) ^ 2 - 2 * (0 / 1) * (3 / 4) * 4 - (0 ^ 2 + 2 * 4 * (-3)) =
      2 * Real.sqrt ((3 / 4) ^ 2 * 4 ^ 2 + 4 ^ 2) *
        (2 * ((0 : ℕ) : ℝ) + Real.sqrt ((0 / 1) ^ 2 + (-3) ^ 2) + 1) := by
    rw [hsq1, hsq2]; norm_num
  have h4d := cornellMassless_kg_eigenstate one_ne_zero (Or.inl (by norm_num)) 0 hquant
  dsimp only at h4d
  rw [hsq1, hsq2] at h4d
  exact ⟨by norm_num, ODE.integral_laguerreSturmFunction_sq (by norm_num) (by norm_num) 0, h4d⟩

/-- Spacetime-associated degeneracy (STAD) symmetry (`main.tex:1097-1103`):
`N_+(-ℓ) = N_-(ℓ)`, `N_-(-ℓ) = N_+(ℓ)`, invariance under `Ω ↦ -Ω`, and equivalence between the
`Ω > 0` branches at `(Ω, -ℓ)` (`Eq. (massless 6)`) and the `-Ω < 0` branches at `(-Ω, ℓ)`
(`Eq. (massless 8)`). -/
theorem cornellMassless_stad_symmetry (α Ω β₁ β₂ ℓ k_z : ℝ) (k : ℕ) (s E : ℝ) :
    cornellMasslessN α Ω β₁ β₂ (-ℓ) k 1 E = cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E ∧
      cornellMasslessN α Ω β₁ β₂ (-ℓ) k (-1) E = cornellMasslessN α Ω β₁ β₂ ℓ k 1 E ∧
      cornellMasslessN α (-Ω) β₁ β₂ ℓ k s E = cornellMasslessN α Ω β₁ β₂ ℓ k s E ∧
      ((E ^ 2 - 2 * ((-ℓ) / α) * Ω * E - (k_z ^ 2 + 2 * β₁ * β₂) =
          2 * Real.sqrt (Ω ^ 2 * E ^ 2 + β₁ ^ 2) *
            (2 * (k : ℝ) + Real.sqrt (((-ℓ) / α) ^ 2 + β₂ ^ 2) + 1)) ↔
        (E ^ 2 - 2 * (ℓ / α) * (-Ω) * E - (k_z ^ 2 + 2 * β₁ * β₂) =
          2 * Real.sqrt ((-Ω) ^ 2 * E ^ 2 + β₁ ^ 2) *
            (2 * (k : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1))) ∧
      ((E = |Ω| * cornellMasslessN α Ω β₁ β₂ (-ℓ) k 1 E +
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ (-ℓ) k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) ↔
        (E = |-Ω| * cornellMasslessN α (-Ω) β₁ β₂ ℓ k (-1) E +
          Real.sqrt ((-Ω) ^ 2 * cornellMasslessN α (-Ω) β₁ β₂ ℓ k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂))) ∧
      ((E = -|Ω| * cornellMasslessN α Ω β₁ β₂ (-ℓ) k (-1) E -
          Real.sqrt (Ω ^ 2 * cornellMasslessN α Ω β₁ β₂ (-ℓ) k (-1) E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂)) ↔
        (E = -|-Ω| * cornellMasslessN α (-Ω) β₁ β₂ ℓ k 1 E -
          Real.sqrt ((-Ω) ^ 2 * cornellMasslessN α (-Ω) β₁ β₂ ℓ k 1 E ^ 2 +
            k_z ^ 2 + 2 * β₁ * β₂))) := by
  have hNp : cornellMasslessN α Ω β₁ β₂ (-ℓ) k 1 E =
      cornellMasslessN α Ω β₁ β₂ ℓ k (-1) E := by
    rw [cornellMasslessN_def, cornellMasslessN_def, neg_div, neg_sq]; ring
  have hNn : cornellMasslessN α Ω β₁ β₂ (-ℓ) k (-1) E =
      cornellMasslessN α Ω β₁ β₂ ℓ k 1 E := by
    rw [cornellMasslessN_def, cornellMasslessN_def, neg_div, neg_sq]; ring
  have hNOm : ∀ s' : ℝ,
      cornellMasslessN α (-Ω) β₁ β₂ ℓ k s' E = cornellMasslessN α Ω β₁ β₂ ℓ k s' E := fun s' ↦ by
    rw [cornellMasslessN_def, cornellMasslessN_def, neg_sq]
  refine ⟨hNp, hNn, hNOm s, ?_, ?_, ?_⟩
  · rw [neg_div, neg_sq, neg_sq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [abs_neg, neg_sq, hNOm (-1), hNp]
  · rw [abs_neg, neg_sq, hNOm 1, hNn]

end Papers.arxiv_2208_00171

end
