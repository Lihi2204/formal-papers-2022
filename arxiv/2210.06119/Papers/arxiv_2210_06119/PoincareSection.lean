/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2210_06119.TransformedSemiflow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Inverse

/-!
# Cylinder Fiber Contraction, Poincaré Return Map, and Periodic Orbits

Vertical fiber contraction on energy cylinders `C_L`, the Poincaré section
`\Sigma = {p = 0, q > 0}`,
the real-analytic Poincaré return map `R(q, r)` with uniform fiber contraction, Banach fixed-point
existence and uniqueness of `h(q)`, real-analyticity of `h` on `(0, ∞)` via the analytic implicit
function theorem, and global real-analytic periodic orbits `\gamma_q` for Murad Banaji, Balázs
Boros, and Josef Hofbauer, *The smallest bimolecular mass-action system with a vertical
Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized under standard Lean axioms.

## Main declarations

- **Cylinder fiber contraction**: `Papers.arxiv_2210_06119.hasDerivAt_transformedField_two`,
  `Papers.arxiv_2210_06119.deriv_transformedField_two_le`,
  `Papers.arxiv_2210_06119.fiberDecayRate`,
  `Papers.arxiv_2210_06119.norm_sub_transformedSemiflow_two_le`.
- **Poincaré section and return map**: `Papers.arxiv_2210_06119.poincareSection`,
  `Papers.arxiv_2210_06119.poincareMap`, `Papers.arxiv_2210_06119.poincareReturn`,
  `Papers.arxiv_2210_06119.analyticOnNhd_poincareReturn`,
  `Papers.arxiv_2210_06119.abs_sub_poincareReturn_le`,
  `Papers.arxiv_2210_06119.contractingWith_poincareReturn`.
- **Unique fixed point `h(q)`**: `Papers.arxiv_2210_06119.poincareFixedPoint`,
  `Papers.arxiv_2210_06119.poincareReturn_poincareFixedPoint`,
  `Papers.arxiv_2210_06119.eq_poincareFixedPoint_of_poincareReturn_eq`,
  `Papers.arxiv_2210_06119.tendsto_iterate_poincareReturn`,
  `Papers.arxiv_2210_06119.analyticOnNhd_poincareFixedPoint`.
- **Global real-analytic periodic orbits**: `Papers.arxiv_2210_06119.periodicOrbit3D`,
  `Papers.arxiv_2210_06119.periodicOrbit3D_eq_transformedSemiflow_of_nonneg`,
  `Papers.arxiv_2210_06119.periodicOrbit3D_periodic`,
  `Papers.arxiv_2210_06119.periodicOrbit3D_eq_self_iff_int_mul`,
  `Papers.arxiv_2210_06119.hasDerivAt_periodicOrbit3D`,
  `Papers.arxiv_2210_06119.analyticOnNhd_periodicOrbit3D`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Partial derivative bound (`lines 82–85`):
    `hasDerivAt_transformedField_two`, `deriv_transformedField_two_le`.
  - Vertical cylinder contraction (`lines 86–99`):
    `fiberDecayRate`, `norm_sub_transformedSemiflow_two_le`.
  - Poincaré section `\Sigma`, Poincaré map `P`, return map `R(q, r)`, return-map contraction,
    fixed point `h(q)`, and periodic orbits (`lines 101–112`):
    `poincareSection`, `poincareMap`, `poincareReturn`, `analyticOnNhd_poincareReturn`,
    `abs_sub_poincareReturn_le`, `poincareFixedPoint`, `analyticOnNhd_poincareFixedPoint`,
    `periodicOrbit3D`.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped ContDiff Topology

namespace Papers.arxiv_2210_06119

/-! ## 1. Vertical Fiber Contraction on Energy Cylinders `C_L` -/

/-- Exact `r`-partial derivative of the third component of `transformedField κ`:
`∂f_3/∂r (p, q, r) = -α (e^{-r} + e^{q + r})`. -/
theorem hasDerivAt_transformedField_two (κ : Fin 4 → ℝ) (p q r : ℝ) :
    HasDerivAt (fun s ↦ transformedField κ ![p, q, s] 2)
      (-hopfAlpha κ * (Real.exp (-r) + Real.exp (q + r))) r := by
  have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)
  have h2 : HasDerivAt (fun s ↦ Real.exp (q + s)) (Real.exp (q + r)) r := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (q + r)).comp r ((hasDerivAt_id r).const_add q)
  have hcomb := (h1.sub h2).const_mul (hopfAlpha κ)
  refine hcomb.const_add (-κ 0 * p) |>.congr_deriv ?_
  ring

/-- Upper bound `∂f_3/∂r (p, q, r) ≤ -2 α e^{q / 2}` for positive rates. -/
theorem deriv_transformedField_two_le {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (q r : ℝ) :
    -hopfAlpha κ * (Real.exp (-r) + Real.exp (q + r)) ≤ -2 * hopfAlpha κ * Real.exp (q / 2) := by
  have ha : 0 < hopfAlpha κ := hopfAlpha_pos hκ
  have hsq : 0 ≤ (Real.exp (-(r / 2 + q / 4)) - Real.exp (r / 2 + q / 4)) ^ 2 := sq_nonneg _
  have he1 : Real.exp (-(r / 2 + q / 4)) ^ 2 = Real.exp (-r - q / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he2 : Real.exp (r / 2 + q / 4) ^ 2 = Real.exp (r + q / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : Real.exp (-(r / 2 + q / 4)) * Real.exp (r / 2 + q / 4) = 1 := by
    rw [← Real.exp_add, show -(r / 2 + q / 4) + (r / 2 + q / 4) = 0 by ring, Real.exp_zero]
  have hsum : 2 * Real.exp (q / 2) ≤ Real.exp (-r) + Real.exp (q + r) := by
    have h2 : 2 ≤ Real.exp (-r - q / 2) + Real.exp (r + q / 2) := by nlinarith
    have hmul : 2 * Real.exp (q / 2) ≤
        Real.exp (q / 2) * (Real.exp (-r - q / 2) + Real.exp (r + q / 2)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos (q / 2)).le
    have hexp1 : Real.exp (q / 2) * Real.exp (-r - q / 2) = Real.exp (-r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (q / 2) * Real.exp (r + q / 2) = Real.exp (q + r) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  nlinarith

/-- Uniform vertical contraction rate `K(L) = 2 α exp(q̄ / 2)` on the energy cylinder
`H(p, q) = L`, where `q̄ = negTurnPoint κ L`. -/
noncomputable def fiberDecayRate (κ : Fin 4 → ℝ) (L : ℝ) : ℝ :=
  2 * hopfAlpha κ * Real.exp (negTurnPoint κ L / 2)

theorem fiberDecayRate_def (κ : Fin 4 → ℝ) (L : ℝ) :
    fiberDecayRate κ L = 2 * hopfAlpha κ * Real.exp (negTurnPoint κ L / 2) := rfl

/-- Positivity `0 < fiberDecayRate κ L` whenever `∀ i, 0 < κ i`. -/
theorem fiberDecayRate_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (L : ℝ) :
    0 < fiberDecayRate κ L := by
  have ha := hopfAlpha_pos hκ
  dsimp [fiberDecayRate]
  positivity

private lemma sub_mul_transformedField_two_le {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ}
    {p q r₁ r₂ : ℝ} (hq : negTurnPoint κ L ≤ q) :
    (r₂ - r₁) * (transformedField κ ![p, q, r₂] 2 - transformedField κ ![p, q, r₁] 2) ≤
      -fiberDecayRate κ L * (r₂ - r₁) ^ 2 := by
  have ha : 0 < hopfAlpha κ := hopfAlpha_pos hκ
  have hK_le : fiberDecayRate κ L ≤ 2 * hopfAlpha κ * Real.exp (q / 2) := by
    dsimp [fiberDecayRate]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ transformedField κ ![p, q, s] 2)
      (fun s ↦ -hopfAlpha κ * (Real.exp (-s) + Real.exp (q + s))) hlt
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_transformedField_two κ p q s).continuousAt).continuousOn
      (fun s _ ↦ hasDerivAt_transformedField_two κ p q s)
    have hdiff : transformedField κ ![p, q, r₂] 2 - transformedField κ ![p, q, r₁] 2 =
        (-hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c))) * (r₂ - r₁) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc; exact hc.symm
    have hd_le : -hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c)) ≤ -fiberDecayRate κ L :=
      (deriv_transformedField_two_le hκ q c).trans (by linarith)
    rw [hdiff, show (r₂ - r₁) * ((-hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c))) * (r₂ - r₁)) =
      (-hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c))) * (r₂ - r₁) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ transformedField κ ![p, q, s] 2)
      (fun s ↦ -hopfAlpha κ * (Real.exp (-s) + Real.exp (q + s))) hgt
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_transformedField_two κ p q s).continuousAt).continuousOn
      (fun s _ ↦ hasDerivAt_transformedField_two κ p q s)
    have hdiff : transformedField κ ![p, q, r₁] 2 - transformedField κ ![p, q, r₂] 2 =
        (-hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c))) * (r₁ - r₂) := by
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hc; exact hc.symm
    have hd_le : -hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c)) ≤ -fiberDecayRate κ L :=
      (deriv_transformedField_two_le hκ q c).trans (by linarith)
    have hrel : (r₂ - r₁) * (transformedField κ ![p, q, r₂] 2 - transformedField κ ![p, q, r₁] 2) =
        (-hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c))) * (r₂ - r₁) ^ 2 := by
      calc (r₂ - r₁) * (transformedField κ ![p, q, r₂] 2 - transformedField κ ![p, q, r₁] 2)
        _ = (r₁ - r₂) * (transformedField κ ![p, q, r₁] 2 - transformedField κ ![p, q, r₂] 2) := by
            ring
        _ = (-hopfAlpha κ * (Real.exp (-c) + Real.exp (q + c))) * (r₂ - r₁) ^ 2 := by
            rw [hdiff]; ring
    rw [hrel]
    exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)

/-- **Vertical cylinder contraction**: for any `L > 0` and `(p, q)` with `H(p, q) = L`, two
trajectories starting at `(p, q, r₁)` and `(p, q, r₂)` converge exponentially in the `r`-coordinate:
`|Φ^t_3(p, q, r₂) - Φ^t_3(p, q, r₁)| ≤ exp(-K(L) t) |r₂ - r₁|` for all `t ≥ 0`. -/
theorem norm_sub_transformedSemiflow_two_le {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ}
    (hL : 0 < L) {p q : ℝ} (hH : hamiltonianH κ ![p, q] = L) (r₁ r₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |transformedSemiflow κ t ![p, q, r₂] 2 - transformedSemiflow κ t ![p, q, r₁] 2| ≤
      Real.exp (-fiberDecayRate κ L * t) * |r₂ - r₁| := by
  let K : ℝ := fiberDecayRate κ L
  let δ : ℝ → ℝ := fun s ↦
    transformedSemiflow κ s ![p, q, r₂] 2 - transformedSemiflow κ s ![p, q, r₁] 2
  let W : ℝ → ℝ := fun s ↦ δ s ^ 2
  have hδ_d : ∀ s ≥ 0, HasDerivAt δ
      (transformedField κ (transformedSemiflow κ s ![p, q, r₂]) 2 -
        transformedField κ (transformedSemiflow κ s ![p, q, r₁]) 2) s := fun s hs ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_transformedSemiflow hκ ![p, q, r₂] hs)).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_transformedSemiflow hκ ![p, q, r₁] hs))
  have hW_d : ∀ s ≥ 0, HasDerivAt W
      (2 * δ s * (transformedField κ (transformedSemiflow κ s ![p, q, r₂]) 2 -
        transformedField κ (transformedSemiflow κ s ![p, q, r₁]) 2)) s := fun s hs ↦
    (((hδ_d s hs).mul (hδ_d s hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ sq (δ u))).congr_deriv (by ring)
  have hW_decay : W t ≤ W 0 * Real.exp (-2 * K * t) := by
    let G : ℝ → ℝ := fun s ↦ W s * Real.exp (2 * K * s)
    have hG_anti : AntitoneOn G (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s hs ↦ ((hW_d s hs.1).continuousAt.mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt)
        (f' := fun s ↦ (2 * δ s *
            (transformedField κ (transformedSemiflow κ s ![p, q, r₂]) 2 -
              transformedField κ (transformedSemiflow κ s ![p, q, r₁]) 2) +
            2 * K * W s) * Real.exp (2 * K * s))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hlin : HasDerivAt (fun u ↦ 2 * K * u) (2 * K) s := by
            simpa using (hasDerivAt_id s).const_mul (2 * K)
          have hexp : HasDerivAt (fun u ↦ Real.exp (2 * K * u))
              (Real.exp (2 * K * s) * (2 * K)) s :=
            (Real.hasDerivAt_exp (2 * K * s)).comp s hlin
          exact (((hW_d s hs.1.le).mul hexp).congr_deriv (by ring)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
          have hs_nn : 0 ≤ s := hs.1.le
          have hp1 := transformedSemiflow_proj_planarFlow hκ hs_nn ![p, q, r₁]
          have hp2 := transformedSemiflow_proj_planarFlow hκ hs_nn ![p, q, r₂]
          have hvec1 : transformedSemiflow κ s ![p, q, r₁] =
              ![planarFlow κ s ![p, q] 0, planarFlow κ s ![p, q] 1,
                transformedSemiflow κ s ![p, q, r₁] 2] := by
            ext i; fin_cases i
            · exact congrFun hp1 0
            · exact congrFun hp1 1
            · rfl
          have hvec2 : transformedSemiflow κ s ![p, q, r₂] =
              ![planarFlow κ s ![p, q] 0, planarFlow κ s ![p, q] 1,
                transformedSemiflow κ s ![p, q, r₂] 2] := by
            ext i; fin_cases i
            · exact congrFun hp2 0
            · exact congrFun hp2 1
            · rfl
          have hq_lo : negTurnPoint κ L ≤ planarFlow κ s ![p, q] 1 :=
            negTurnPoint_le_planar_coord hκ hL
              (by rw [hamiltonianH_planarFlow hκ s ![p, q]]; exact hH)
          have hstep := sub_mul_transformedField_two_le hκ
            (p := planarFlow κ s ![p, q] 0) (q := planarFlow κ s ![p, q] 1)
            (r₁ := transformedSemiflow κ s ![p, q, r₁] 2)
            (r₂ := transformedSemiflow κ s ![p, q, r₂] 2) hq_lo
          rw [← hvec1, ← hvec2] at hstep
          have hmul2 : 2 * ((transformedSemiflow κ s ![p, q, r₂] 2 -
              transformedSemiflow κ s ![p, q, r₁] 2) *
              (transformedField κ (transformedSemiflow κ s ![p, q, r₂]) 2 -
                transformedField κ (transformedSemiflow κ s ![p, q, r₁]) 2)) ≤
              2 * (-K * (transformedSemiflow κ s ![p, q, r₂] 2 -
                transformedSemiflow κ s ![p, q, r₁] 2) ^ 2) := by
            nlinarith [hstep]
          dsimp [W, δ, K] at hmul2 ⊢; linarith)
    have hle := hG_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp [G] at hle; simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-2 * K * t)).le
    rw [mul_assoc, ← Real.exp_add] at hmul
    simpa [show 2 * K * t + -2 * K * t = 0 by ring] using hmul
  have hsqrt := Real.sqrt_le_sqrt hW_decay
  have hW0 : W 0 = |r₂ - r₁| ^ 2 := by
    simp [W, δ, transformedSemiflow_zero hκ, sq_abs]
  have hexp_sq : Real.exp (-2 * K * t) = Real.exp (-K * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hW0, hexp_sq, mul_comm (|r₂ - r₁| ^ 2), ← mul_pow,
    Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))] at hsqrt
  simpa [W, δ, K, Real.sqrt_sq_eq_abs] using hsqrt

/-! ## 2. Poincaré Section `\Sigma`, First-Return Map `R(q, r)`, and Fixed Point `h(q)` -/

/-- The Poincaré section `\Sigma = {(p, q, r) ∈ ℝ³ | p = 0, q > 0}`. -/
def poincareSection : Set (Fin 3 → ℝ) := {w | w 0 = 0 ∧ 0 < w 1}

theorem poincareSection_def : poincareSection = {w | w 0 = 0 ∧ 0 < w 1} := rfl

@[simp, grind =] theorem mem_poincareSection_iff {w : Fin 3 → ℝ} :
    w ∈ poincareSection ↔ w 0 = 0 ∧ 0 < w 1 := Iff.rfl

/-- The scalar Poincaré return map `R(q, r) = Φ^{\tau_q}_3(0, q, r)` for `q > 0, r ∈ ℝ`. -/
noncomputable def poincareReturn (κ : Fin 4 → ℝ) (q r : ℝ) : ℝ :=
  transformedSemiflow κ (planarPeriod κ q) ![0, q, r] 2

theorem poincareReturn_def (κ : Fin 4 → ℝ) (q r : ℝ) :
    poincareReturn κ q r = transformedSemiflow κ (planarPeriod κ q) ![0, q, r] 2 := rfl

/-- The Poincaré first-return map `P(0, q, r) = Φ^{\tau_q}(0, q, r)` on `\Sigma`. -/
noncomputable def poincareMap (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  transformedSemiflow κ (planarPeriod κ (w 1)) w

theorem poincareMap_def (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    poincareMap κ w = transformedSemiflow κ (planarPeriod κ (w 1)) w := rfl

/-- On `\Sigma`, `P(0, q, r) = (0, q, R(q, r))`. -/
theorem poincareMap_eq_cons_poincareReturn {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) (r : ℝ) :
    poincareMap κ ![0, q, r] = ![0, q, poincareReturn κ q r] := by
  have hproj := transformedSemiflow_proj_planarFlow hκ (planarPeriod_pos hκ hq).le ![0, q, r]
  have hper := planarFlow_planarPeriod hκ hq
  ext i; fin_cases i
  · simpa [poincareMap, hper] using congrFun hproj 0
  · simpa [poincareMap, hper] using congrFun hproj 1
  · rfl

/-- Invariance of `\Sigma` under `poincareMap κ`. -/
theorem poincareMap_mem_poincareSection {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {w : Fin 3 → ℝ}
    (hw : w ∈ poincareSection) : poincareMap κ w ∈ poincareSection := by
  have hw_eq : w = ![0, w 1, w 2] := by
    ext i; fin_cases i
    · exact hw.1
    · rfl
    · rfl
  rw [hw_eq, poincareMap_eq_cons_poincareReturn hκ hw.2 (w 2)]
  simp [hw.2]

/-- Joint real-analyticity of `(q, r) ↦ poincareReturn κ q r` on `(0, ∞) × ℝ`. -/
theorem analyticOnNhd_poincareReturn {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    AnalyticOnNhd ℝ (fun qr : ℝ × ℝ ↦ poincareReturn κ qr.1 qr.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨q, r⟩ ⟨hq : 0 < q, -⟩
  let g : ℝ × ℝ → (Fin 3 → ℝ) × ℝ := fun u ↦ (![0, u.1, u.2], planarPeriod κ u.1)
  have hg_an : AnalyticAt ℝ g (q, r) := by
    have hp1 : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (![0, u.1, u.2] : Fin 3 → ℝ)) (q, r) := by
      refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_fst
      · exact analyticAt_snd
    have hp2 : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ planarPeriod κ u.1) (q, r) :=
      AnalyticAt.comp (g := planarPeriod κ) (f := Prod.fst)
        (analyticOnNhd_planarPeriod hκ q hq) (analyticAt_fst (𝕜 := ℝ))
    exact hp1.prod hp2
  have hg_mem : g (q, r) ∈ (Set.univ ×ˢ Ioi 0) := ⟨mem_univ _, planarPeriod_pos hκ hq⟩
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt _).comp
    ((analyticOnNhd_transformedSemiflow hκ (g (q, r)) hg_mem).comp hg_an)

/-- Fiber contraction bound `|R(q, r₂) - R(q, r₁)| ≤ exp(-K(H(0, q)) \tau_q) |r₂ - r₁|` for
`q > 0`. -/
theorem abs_sub_poincareReturn_le {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (r₁ r₂ : ℝ) :
    |poincareReturn κ q r₂ - poincareReturn κ q r₁| ≤
      Real.exp (-fiberDecayRate κ (hamiltonianH κ ![0, q]) * planarPeriod κ q) * |r₂ - r₁| := by
  have hL : 0 < hamiltonianH κ ![0, q] := by
    have h0 : hamiltonianH κ ![0, q] = potentialQ κ q := by simp [hamiltonianH_def]
    rw [h0]
    simpa [potentialQ_zero] using strictMonoOn_potentialQ_Ici (hκ 3) le_rfl hq.le hq
  exact norm_sub_transformedSemiflow_two_le hκ hL rfl r₁ r₂ (planarPeriod_pos hκ hq).le

/-- Strict contraction factor `< 1` for `poincareReturn κ q` (`0 < q`). -/
theorem contractionFactor_lt_one {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    Real.exp (-fiberDecayRate κ (hamiltonianH κ ![0, q]) * planarPeriod κ q) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hK := fiberDecayRate_pos hκ (hamiltonianH κ ![0, q])
  have hτ := planarPeriod_pos hκ hq
  nlinarith

/-- Banach contraction instance for `poincareReturn κ q : ℝ → ℝ` at any `q > 0`. -/
theorem contractingWith_poincareReturn {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    ContractingWith
      ⟨Real.exp (-fiberDecayRate κ (hamiltonianH κ ![0, q]) * planarPeriod κ q),
        (Real.exp_pos _).le⟩
      (poincareReturn κ q) :=
  ⟨contractionFactor_lt_one hκ hq, LipschitzWith.of_dist_le_mul fun r₂ r₁ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact abs_sub_poincareReturn_le hκ hq r₁ r₂⟩

/-- Unique fixed point `h(q)` of the Poincaré return map `R(q, ·)` for `q > 0` (totalized to `0`
otherwise). -/
noncomputable def poincareFixedPoint (κ : Fin 4 → ℝ) (q : ℝ) : ℝ :=
  if hκ : ∀ i, 0 < κ i then
    if hq : 0 < q then ContractingWith.fixedPoint (poincareReturn κ q)
      (contractingWith_poincareReturn hκ hq) else 0
  else 0

private lemma poincareFixedPoint_eq_fixedPoint {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) :
    poincareFixedPoint κ q =
      ContractingWith.fixedPoint (poincareReturn κ q) (contractingWith_poincareReturn hκ hq) := by
  simp [poincareFixedPoint, hκ, hq]

/-- Fixed-point equation `R(q, h(q)) = h(q)` for `q > 0`. -/
@[simp] theorem poincareReturn_poincareFixedPoint {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) : poincareReturn κ q (poincareFixedPoint κ q) = poincareFixedPoint κ q := by
  rw [poincareFixedPoint_eq_fixedPoint hκ hq]
  exact (contractingWith_poincareReturn hκ hq).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point `h(q)`: any `r` with `R(q, r) = r` equals `h(q)`. -/
theorem eq_poincareFixedPoint_of_poincareReturn_eq {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) {r : ℝ} (hr : poincareReturn κ q r = r) : r = poincareFixedPoint κ q := by
  rw [poincareFixedPoint_eq_fixedPoint hκ hq]
  exact (contractingWith_poincareReturn hκ hq).fixedPoint_unique hr

/-- Geometric convergence of Poincaré iterates `R(q, ·)^[n] r → h(q)` as `n → ∞`. -/
theorem tendsto_iterate_poincareReturn {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (r : ℝ) :
    Tendsto (fun n ↦ (poincareReturn κ q)^[n] r) atTop (𝓝 (poincareFixedPoint κ q)) := by
  rw [poincareFixedPoint_eq_fixedPoint hκ hq]
  exact (contractingWith_poincareReturn hκ hq).tendsto_iterate_fixedPoint r

/-- **Real-analyticity of `h(q)` (`poincareFixedPoint κ`) on `(0, ∞)`** via the analytic
implicit root theorem applied to `R(q, r) - r = 0` at `(q₀, h(q₀))`. -/
theorem analyticOnNhd_poincareFixedPoint {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    AnalyticOnNhd ℝ (poincareFixedPoint κ) (Ioi 0) := by
  intro q₀ (hq₀ : 0 < q₀)
  let F : ℝ × ℝ → ℝ := fun qr ↦ poincareReturn κ qr.1 qr.2 - qr.2
  have hF_an : AnalyticAt ℝ F (q₀, poincareFixedPoint κ q₀) :=
    (analyticOnNhd_poincareReturn hκ (q₀, poincareFixedPoint κ q₀) ⟨hq₀, mem_univ _⟩).sub
      analyticAt_snd
  have hF_zero : F (q₀, poincareFixedPoint κ q₀) = 0 :=
    sub_eq_zero.mpr (poincareReturn_poincareFixedPoint hκ hq₀)
  have hF_deriv : deriv (fun r ↦ F (q₀, r)) (poincareFixedPoint κ q₀) ≠ 0 := by
    let R₀ : ℝ → ℝ := fun r ↦ poincareReturn κ q₀ r
    have hR₀_an : AnalyticAt ℝ R₀ (poincareFixedPoint κ q₀) :=
      (analyticOnNhd_poincareReturn hκ (q₀, poincareFixedPoint κ q₀) ⟨hq₀, mem_univ _⟩).comp
        (analyticAt_const.prod analyticAt_id)
    have hR₀_d : HasDerivAt R₀ (deriv R₀ (poincareFixedPoint κ q₀)) (poincareFixedPoint κ q₀) :=
      hR₀_an.differentiableAt.hasDerivAt
    have hF_slice_d : HasDerivAt (fun r ↦ F (q₀, r)) (deriv R₀ (poincareFixedPoint κ q₀) - 1)
        (poincareFixedPoint κ q₀) := hR₀_d.sub (hasDerivAt_id _)
    rw [hF_slice_d.deriv]
    let c : ℝ := Real.exp (-fiberDecayRate κ (hamiltonianH κ ![0, q₀]) * planarPeriod κ q₀)
    have hc_lt : c < 1 := contractionFactor_lt_one hκ hq₀
    have hlim : Tendsto (fun t : ℝ ↦ (t - poincareFixedPoint κ q₀)⁻¹ •
        (R₀ t - R₀ (poincareFixedPoint κ q₀)))
        (𝓝[≠] (poincareFixedPoint κ q₀)) (𝓝 (deriv R₀ (poincareFixedPoint κ q₀))) :=
      hasDerivAt_iff_tendsto_slope.mp hR₀_d
    have hbound : ∀ t ∈ ({poincareFixedPoint κ q₀}ᶜ : Set ℝ),
        ‖(t - poincareFixedPoint κ q₀)⁻¹ • (R₀ t - R₀ (poincareFixedPoint κ q₀))‖ ≤ c := by
      intro t ht
      have hne : t - poincareFixedPoint κ q₀ ≠ 0 := sub_ne_zero.mpr ht
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hlip := abs_sub_poincareReturn_le hκ hq₀ (poincareFixedPoint κ q₀) t
      calc |t - poincareFixedPoint κ q₀|⁻¹ * |R₀ t - R₀ (poincareFixedPoint κ q₀)|
        _ ≤ |t - poincareFixedPoint κ q₀|⁻¹ * (c * |t - poincareFixedPoint κ q₀|) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg _))
        _ = c := by field_simp [abs_ne_zero.mpr hne]
    have hderiv_le : |deriv R₀ (poincareFixedPoint κ q₀)| ≤ c := by
      rw [← Real.norm_eq_abs]
      exact le_of_tendsto_of_tendsto hlim.norm tendsto_const_nhds
        (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ hbound t ht)
    linarith [(abs_le.mp hderiv_le).2]
  obtain ⟨g, hg_an, _, hg_eq, _⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF_zero hF_deriv
  have hev : ∀ᶠ q in 𝓝 q₀, g q = poincareFixedPoint κ q := by
    filter_upwards [Ioi_mem_nhds hq₀, hg_eq] with q hq hfq
    exact eq_poincareFixedPoint_of_poincareReturn_eq hκ hq (sub_eq_zero.mp hfq)
  exact hg_an.congr hev

/-! ## 3. Global Real-Analytic Periodic Orbits `\gamma_q` in `(p, q, r)` Space -/

/-- Periodic orbit `\gamma_q : ℝ → Fin 3 → ℝ` of `transformedField κ` passing through
`(0, q, h(q))` at `t = 0` with minimal positive period `\tau_q` (`0 < q`). -/
noncomputable def periodicOrbit3D (κ : Fin 4 → ℝ) (q : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  transformedSemiflow κ (t - ⌊t / planarPeriod κ q⌋ * planarPeriod κ q)
    ![0, q, poincareFixedPoint κ q]

theorem periodicOrbit3D_def (κ : Fin 4 → ℝ) (q : ℝ) (t : ℝ) :
    periodicOrbit3D κ q t =
      transformedSemiflow κ (t - ⌊t / planarPeriod κ q⌋ * planarPeriod κ q)
        ![0, q, poincareFixedPoint κ q] := rfl

private lemma periodicOrbit3D_step {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    transformedSemiflow κ (planarPeriod κ q) ![0, q, poincareFixedPoint κ q] =
      ![0, q, poincareFixedPoint κ q] := by
  have h1 : (![0, q, poincareFixedPoint κ q] : Fin 3 → ℝ) 1 = q := rfl
  calc transformedSemiflow κ (planarPeriod κ q) ![0, q, poincareFixedPoint κ q]
    _ = poincareMap κ ![0, q, poincareFixedPoint κ q] := by rw [poincareMap_def, h1]
    _ = ![0, q, poincareReturn κ q (poincareFixedPoint κ q)] :=
        poincareMap_eq_cons_poincareReturn hκ hq (poincareFixedPoint κ q)
    _ = ![0, q, poincareFixedPoint κ q] := by rw [poincareReturn_poincareFixedPoint hκ hq]

private lemma transformedSemiflow_nat_mul_planarPeriod {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {q : ℝ} (hq : 0 < q) (n : ℕ) :
    transformedSemiflow κ (n * planarPeriod κ q) ![0, q, poincareFixedPoint κ q] =
      ![0, q, poincareFixedPoint κ q] := by
  induction n with
  | zero => simp [transformedSemiflow_zero hκ]
  | succ k ih =>
      have hτ_nn : 0 ≤ planarPeriod κ q := (planarPeriod_pos hκ hq).le
      have hkτ_nn : 0 ≤ (k : ℝ) * planarPeriod κ q := mul_nonneg (Nat.cast_nonneg k) hτ_nn
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        transformedSemiflow_add hκ hτ_nn hkτ_nn, ih, periodicOrbit3D_step hκ hq]

/-- For all `t ≥ 0`, `periodicOrbit3D κ q t = transformedSemiflow κ t ![0, q, h(q)]`. -/
theorem periodicOrbit3D_eq_transformedSemiflow_of_nonneg {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    periodicOrbit3D κ q t = transformedSemiflow κ t ![0, q, poincareFixedPoint κ q] := by
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  let m : ℤ := ⌊t / planarPeriod κ q⌋
  have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg ht hτ.le)
  let n : ℕ := m.toNat
  have hm_eq : (m : ℝ) = (n : ℝ) := by
    have : (m : ℤ) = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm_nonneg).symm
    exact_mod_cast this
  let r : ℝ := t - m * planarPeriod κ q
  have hr_nn : 0 ≤ r := by
    dsimp [r, m]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (t / planarPeriod κ q))]
  have ht_eq : t = r + n * planarPeriod κ q := by dsimp [r]; rw [hm_eq]; ring
  calc periodicOrbit3D κ q t
    _ = transformedSemiflow κ r ![0, q, poincareFixedPoint κ q] := rfl
    _ = transformedSemiflow κ r
          (transformedSemiflow κ (n * planarPeriod κ q) ![0, q, poincareFixedPoint κ q]) := by
        rw [transformedSemiflow_nat_mul_planarPeriod hκ hq n]
    _ = transformedSemiflow κ (r + n * planarPeriod κ q) ![0, q, poincareFixedPoint κ q] :=
        (transformedSemiflow_add hκ hr_nn
          (mul_nonneg (Nat.cast_nonneg n) hτ.le) _).symm
    _ = transformedSemiflow κ t ![0, q, poincareFixedPoint κ q] := by rw [← ht_eq]

/-- Initial point `periodicOrbit3D κ q 0 = (0, q, h(q))`. -/
@[simp] theorem periodicOrbit3D_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    periodicOrbit3D κ q 0 = ![0, q, poincareFixedPoint κ q] := by
  rw [periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hq le_rfl, transformedSemiflow_zero hκ]

/-- Periodicity `periodicOrbit3D κ q (t + \tau_q) = periodicOrbit3D κ q t` for all `t : ℝ`. -/
theorem periodicOrbit3D_periodic {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    Function.Periodic (periodicOrbit3D κ q) (planarPeriod κ q) := by
  intro t
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  have hdiv : (t + planarPeriod κ q) / planarPeriod κ q = t / planarPeriod κ q + 1 := by
    field_simp [hτ.ne']
  dsimp [periodicOrbit3D]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

private lemma periodicOrbit3D_add_int_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (s : ℝ) (m : ℤ) :
    periodicOrbit3D κ q (s + (m : ℝ) * planarPeriod κ q) = periodicOrbit3D κ q s := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
        periodicOrbit3D_periodic hκ hq, ih]
  | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
      have hstep := periodicOrbit3D_periodic hκ hq
        (s + (-(k : ℕ) : ℤ) * planarPeriod κ q - planarPeriod κ q)
      rw [sub_add_cancel] at hstep
      exact hstep.symm.trans ih

/-- Projection of `periodicOrbit3D κ q t` onto the `(p, q)`-plane equals `planarFlow κ t ![0, q]`
for all `t : ℝ`. -/
theorem periodicOrbit3D_proj_planarFlow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (t : ℝ) :
    ![periodicOrbit3D κ q t 0, periodicOrbit3D κ q t 1] = planarFlow κ t ![0, q] := by
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  let m : ℤ := ⌊t / planarPeriod κ q⌋
  let r : ℝ := t - m * planarPeriod κ q
  have hr_nn : 0 ≤ r := by
    dsimp [r, m]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (t / planarPeriod κ q))]
  have hproj := transformedSemiflow_proj_planarFlow hκ hr_nn ![0, q, poincareFixedPoint κ q]
  have hvec : (![![0, q, poincareFixedPoint κ q] 0, ![0, q, poincareFixedPoint κ q] 1] :
      Fin 2 → ℝ) = ![0, q] := by ext i; fin_cases i <;> rfl
  rw [hvec] at hproj
  calc ![periodicOrbit3D κ q t 0, periodicOrbit3D κ q t 1]
    _ = planarFlow κ r ![0, q] := hproj
    _ = planarFlow κ r (planarFlow κ (m * planarPeriod κ q) ![0, q]) := by
        rw [(planarFlow_eq_self_iff_int_mul hκ hq _).mpr ⟨m, rfl⟩]
    _ = planarFlow κ (r + m * planarPeriod κ q) ![0, q] := (planarFlow_add hκ _ _ _).symm
    _ = planarFlow κ t ![0, q] := by congr 1; dsimp [r]; ring

/-- Minimality of `\tau_q` as the period of `periodicOrbit3D κ q`. -/
theorem periodicOrbit3D_eq_self_iff_int_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (t : ℝ) :
    periodicOrbit3D κ q t = periodicOrbit3D κ q 0 ↔ ∃ n : ℤ, t = n * planarPeriod κ q := by
  refine ⟨fun heq ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have hproj : planarFlow κ t ![0, q] = ![0, q] := by
      rw [← periodicOrbit3D_proj_planarFlow hκ hq t, heq, periodicOrbit3D_zero hκ hq]
      ext i; fin_cases i <;> rfl
    exact (planarFlow_eq_self_iff_int_mul hκ hq t).mp hproj
  · rw [hn, ← zero_add ((n : ℝ) * planarPeriod κ q)]
    exact periodicOrbit3D_add_int_mul hκ hq 0 n

/-- Global two-sided ODE solution property `HasDerivAt (periodicOrbit3D κ q)
(transformedField κ (periodicOrbit3D κ q t)) t` for all `t : ℝ`. -/
theorem hasDerivAt_periodicOrbit3D {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (t : ℝ) :
    HasDerivAt (periodicOrbit3D κ q) (transformedField κ (periodicOrbit3D κ q t)) t := by
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  let m : ℤ := ⌊t / planarPeriod κ q⌋ - 1
  have hm_lt : (m : ℝ) * planarPeriod κ q < t := by
    have hfl : ((⌊t / planarPeriod κ q⌋ : ℤ) : ℝ) ≤ t / planarPeriod κ q :=
      Int.floor_le (t / planarPeriod κ q)
    have hm_le : (m : ℝ) + 1 ≤ t / planarPeriod κ q := by
      dsimp [m]; push_cast; linarith
    have hmul := (le_div_iff₀ hτ).mp hm_le
    linarith
  have hev : ∀ᶠ s in 𝓝 t,
      periodicOrbit3D κ q s =
        transformedSemiflow κ (s - (m : ℝ) * planarPeriod κ q) ![0, q, poincareFixedPoint κ q] := by
    filter_upwards [Ioi_mem_nhds hm_lt] with s hs
    have hpos : 0 ≤ s - (m : ℝ) * planarPeriod κ q := sub_nonneg.mpr hs.le
    rw [← periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hq hpos]
    have hshift : s = (s - (m : ℝ) * planarPeriod κ q) + (m : ℝ) * planarPeriod κ q := by ring
    conv_lhs => rw [hshift]
    exact periodicOrbit3D_add_int_mul hκ hq (s - (m : ℝ) * planarPeriod κ q) m
  have hd_shift : HasDerivAt
      (fun s ↦ transformedSemiflow κ (s - (m : ℝ) * planarPeriod κ q)
        ![0, q, poincareFixedPoint κ q])
      (transformedField κ (transformedSemiflow κ (t - (m : ℝ) * planarPeriod κ q)
        ![0, q, poincareFixedPoint κ q])) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_transformedSemiflow hκ ![0, q, poincareFixedPoint κ q]
        (sub_nonneg.mpr hm_lt.le)).scomp t ((hasDerivAt_id t).sub_const _)
  rw [← hev.self_of_nhds] at hd_shift
  exact hd_shift.congr_of_eventuallyEq hev

/-- Real-analyticity of `periodicOrbit3D κ q` on all of `ℝ`
(`AnalyticOnNhd ℝ (periodicOrbit3D κ q) univ`). -/
theorem analyticOnNhd_periodicOrbit3D {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    AnalyticOnNhd ℝ (periodicOrbit3D κ q) univ := by
  intro t _
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  let m : ℤ := ⌊t / planarPeriod κ q⌋ - 1
  have hm_lt : (m : ℝ) * planarPeriod κ q < t := by
    have hfl : ((⌊t / planarPeriod κ q⌋ : ℤ) : ℝ) ≤ t / planarPeriod κ q :=
      Int.floor_le (t / planarPeriod κ q)
    have hm_le : (m : ℝ) + 1 ≤ t / planarPeriod κ q := by
      dsimp [m]; push_cast; linarith
    linarith [(le_div_iff₀ hτ).mp hm_le]
  have hev : ∀ᶠ s in 𝓝 t,
      periodicOrbit3D κ q s =
        transformedSemiflow κ (s - (m : ℝ) * planarPeriod κ q) ![0, q, poincareFixedPoint κ q] := by
    filter_upwards [Ioi_mem_nhds hm_lt] with s hs
    have hpos : 0 ≤ s - (m : ℝ) * planarPeriod κ q := sub_nonneg.mpr hs.le
    rw [← periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hq hpos]
    have hshift : s = (s - (m : ℝ) * planarPeriod κ q) + (m : ℝ) * planarPeriod κ q := by ring
    conv_lhs => rw [hshift]
    exact periodicOrbit3D_add_int_mul hκ hq (s - (m : ℝ) * planarPeriod κ q) m
  have han_shift : AnalyticAt ℝ
      (fun s ↦ transformedSemiflow κ (s - (m : ℝ) * planarPeriod κ q)
        ![0, q, poincareFixedPoint κ q]) t := by
    have harg : AnalyticAt ℝ
        (fun s : ℝ ↦ (![0, q, poincareFixedPoint κ q], s - (m : ℝ) * planarPeriod κ q)) t :=
      (analyticAt_const (𝕜 := ℝ)).prod ((analyticAt_id (𝕜 := ℝ)).sub (analyticAt_const (𝕜 := ℝ)))
    exact AnalyticAt.comp
      (g := fun x : (Fin 3 → ℝ) × ℝ ↦ transformedSemiflow κ x.2 x.1)
      (f := fun s : ℝ ↦ (![0, q, poincareFixedPoint κ q], s - (m : ℝ) * planarPeriod κ q))
      (analyticOnNhd_transformedSemiflow hκ
        (![0, q, poincareFixedPoint κ q], t - (m : ℝ) * planarPeriod κ q)
        ⟨mem_univ _, sub_pos.mpr hm_lt⟩) harg
  exact han_shift.congr (EventuallyEq.symm hev)

end Papers.arxiv_2210_06119
