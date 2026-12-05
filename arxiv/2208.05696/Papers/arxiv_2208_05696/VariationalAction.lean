/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mao, L. -C. Zhao, "Exact analytical
   soliton solutions of $N$-component coupled nonlinear Schr\"{o}dinger equations with arbitrary
   nonlinear parameters", arXiv:2208.05696 (v1), https://arxiv.org/abs/2208.05696. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2208_05696.Defs
public import Papers.arxiv_2208_05696.ExactSoliton
public import Papers.arxiv_2208_05696.HyperbolicIntegrals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Modified Lagrangian Density, Overlap Integrals, and Trial Action Integration

Formalizes the modified Lagrangian density $\mathcal{L}$, its real-valuedness, the literal printed
Eq. (`\label{int}`) and its repaired action $L$, Leibniz differentiation of the
pairwise overlap integral $G_{ij}$, and end-to-end substitution and spatial integration of
`trialShiftedSolitonComponent` (Eq. `\label{shitan}`).

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, lines 50–95)
and `Supplementalmeterial.tex` (Sec. 1, lines 51–129).

## Formalization notes

In `vectorletter.tex` (`arXiv:2208.05696v1`, lines 57 and 70), Eq. (`\label{int}`) prints
`-\sum_{j(j\neq i)}^N g_{ij} f_i^2(t) f_j^2(t) G_{ij}` without the symmetric factor `1/2`
inherited from `-\sum_{j=1}^N (g_{ij}/2)(|\tilde{\psi}_j|^2 - a_j^2 \delta_{D,j})
(|\tilde{\psi}_i|^2 - a_i^2 \delta_{D,i})` in $\mathcal{L}$ (line 57). Both
`printedIntegratedLagrangian` and the repaired `integratedLagrangian` are defined here;
see `Papers/arxiv-2208.05696/README.md` for details and counterexamples.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2208_05696

/-! ### 1. Modified Lagrangian Density and Integrated Lagrangian Eq. (`\label{int}`) -/

/-- Modified Lagrangian density $\mathcal{L}$ (`vectorletter.tex`, lines 56–57). -/
noncomputable def modifiedLagrangianDensity {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ)
    (ψt : Fin N → ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∑ i : Fin N,
    ((Complex.I / 2) *
        (star (ψt i x t) * deriv (fun s ↦ ψt i x s) t -
          ψt i x t * deriv (fun s ↦ star (ψt i x s)) t) *
        (1 - ((a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ) /
          (Complex.normSq (ψt i x t) : ℂ)) -
      (1 / 2 : ℂ) * (Complex.normSq (deriv (fun y ↦ ψt i y t) x) : ℂ) -
      ∑ j : Fin N,
        ((g i j / 2 : ℝ) : ℂ) *
          ((Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator : ℝ) : ℂ) *
          ((Complex.normSq (ψt i x t) - a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ))

/-- Definitional unfolding of `modifiedLagrangianDensity`. -/
theorem modifiedLagrangianDensity_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ)
    (ψt : Fin N → ℝ → ℝ → ℂ) (x t : ℝ) :
    modifiedLagrangianDensity g kind a ψt x t =
      ∑ i : Fin N,
        ((Complex.I / 2) *
            (star (ψt i x t) * deriv (fun s ↦ ψt i x s) t -
              ψt i x t * deriv (fun s ↦ star (ψt i x s)) t) *
            (1 - ((a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ) /
              (Complex.normSq (ψt i x t) : ℂ)) -
          (1 / 2 : ℂ) * (Complex.normSq (deriv (fun y ↦ ψt i y t) x) : ℂ) -
          ∑ j : Fin N,
            ((g i j / 2 : ℝ) : ℂ) *
              ((Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator : ℝ) : ℂ) *
              ((Complex.normSq (ψt i x t) - a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ)) := by
  unfold modifiedLagrangianDensity; rfl

private theorem hasDerivAt_star {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ star (z s)) (star z') t := by
  convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hz using 1
  · ext s; simp only [Function.comp_apply, Complex.conjCLE_apply, Complex.star_def]
  · simp only [Complex.star_def]; rfl

private theorem kinetic_time_term_im_eq_zero (z : ℝ → ℂ) (t : ℝ) :
    ((Complex.I / 2) *
      (star (z t) * deriv z t - z t * deriv (fun s ↦ star (z s)) t)).im = 0 := by
  by_cases hz : DifferentiableAt ℝ z t
  · rw [(hasDerivAt_star hz.hasDerivAt).deriv]
    simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.I_re, zero_div, Complex.div_ofNat_im,
      Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_re]; ring
  · have hz_star : ¬ DifferentiableAt ℝ (fun s ↦ star (z s)) t := by
      intro hs; apply hz
      have hcomp := (Complex.conjCLE.differentiable (star (z t))).comp t hs
      simpa only [Function.comp_def, Complex.conjCLE_apply, ← Complex.star_def, star_star] using
        hcomp
    rw [deriv_zero_of_not_differentiableAt hz, deriv_zero_of_not_differentiableAt hz_star]; simp

/-- The modified Lagrangian density $\mathcal{L}$ is purely real-valued everywhere. -/
theorem modifiedLagrangianDensity_im_eq_zero {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ)
    (ψt : Fin N → ℝ → ℝ → ℂ) (x t : ℝ) :
    (modifiedLagrangianDensity g kind a ψt x t).im = 0 := by
  unfold modifiedLagrangianDensity; rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hkin := kinetic_time_term_im_eq_zero (fun s ↦ ψt i x s) t
  have hfac : (1 - ((a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ) /
      (Complex.normSq (ψt i x t) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_im]
  have hpot : (∑ j : Fin N, ((g i j / 2 : ℝ) : ℂ) *
      ((Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator : ℝ) : ℂ) *
      ((Complex.normSq (ψt i x t) - a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ)).im = 0 := by
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hdx : ((1 / 2 : ℂ) * (Complex.normSq (deriv (fun y ↦ ψt i y t) x) : ℂ)).im = 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_im]
  simp only [Complex.sub_im, hpot, sub_zero, hdx, Complex.mul_im, hkin, hfac, mul_zero, zero_mul,
    add_zero]

/-- Literal printed integrated Lagrangian of Eq. (`\label{int}`) (`vectorletter.tex`, lines 68–72),
omitting the symmetric `1/2` factor on the off-diagonal cross-interaction sum. -/
noncomputable def printedIntegratedLagrangian {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N,
    ((2 * f i ^ 2 * φ i * (b' / w i) - 2 * f i ^ 2 * (ξ' i / w i) -
        (1 / 3) * f i ^ 2 * w i - f i ^ 2 * (φ i ^ 2 / w i) -
        (2 / 3) * g i i * (f i ^ 4 / w i)) * (1 - (kind i).darkIndicator) +
      (-2 * f i * Real.sqrt (a i ^ 2 - f i ^ 2) * b' +
        2 * a i ^ 2 * Real.arcsin (f i / a i) * b' -
        (2 / 3) * f i ^ 2 * w i - (2 / 3) * g i i * (f i ^ 4 / w i)) * (kind i).darkIndicator -
      ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j)

/-- Repaired integrated Lagrangian $L = \int_{-\infty}^{+\infty} \mathcal{L}\,dx$
with `(1 / 2)` on the off-diagonal cross-interaction sum. -/
noncomputable def integratedLagrangian {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N,
    ((2 * f i ^ 2 * φ i * (b' / w i) - 2 * f i ^ 2 * (ξ' i / w i) -
        (1 / 3) * f i ^ 2 * w i - f i ^ 2 * (φ i ^ 2 / w i) -
        (2 / 3) * g i i * (f i ^ 4 / w i)) * (1 - (kind i).darkIndicator) +
      (-2 * f i * Real.sqrt (a i ^ 2 - f i ^ 2) * b' +
        2 * a i ^ 2 * Real.arcsin (f i / a i) * b' -
        (2 / 3) * f i ^ 2 * w i - (2 / 3) * g i i * (f i ^ 4 / w i)) * (kind i).darkIndicator -
      (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j)

/-- Definitional unfolding of `printedIntegratedLagrangian`. -/
theorem printedIntegratedLagrangian_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) :
    printedIntegratedLagrangian g kind f a w φ ξ' b' G =
      ∑ i : Fin N,
        ((2 * f i ^ 2 * φ i * (b' / w i) - 2 * f i ^ 2 * (ξ' i / w i) -
            (1 / 3) * f i ^ 2 * w i - f i ^ 2 * (φ i ^ 2 / w i) -
            (2 / 3) * g i i * (f i ^ 4 / w i)) * (1 - (kind i).darkIndicator) +
          (-2 * f i * Real.sqrt (a i ^ 2 - f i ^ 2) * b' +
            2 * a i ^ 2 * Real.arcsin (f i / a i) * b' -
            (2 / 3) * f i ^ 2 * w i - (2 / 3) * g i i * (f i ^ 4 / w i)) *
            (kind i).darkIndicator -
          ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j) := by
  unfold printedIntegratedLagrangian; rfl

/-- Definitional unfolding of `integratedLagrangian`. -/
theorem integratedLagrangian_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) :
    integratedLagrangian g kind f a w φ ξ' b' G =
      ∑ i : Fin N,
        ((2 * f i ^ 2 * φ i * (b' / w i) - 2 * f i ^ 2 * (ξ' i / w i) -
            (1 / 3) * f i ^ 2 * w i - f i ^ 2 * (φ i ^ 2 / w i) -
            (2 / 3) * g i i * (f i ^ 4 / w i)) * (1 - (kind i).darkIndicator) +
          (-2 * f i * Real.sqrt (a i ^ 2 - f i ^ 2) * b' +
            2 * a i ^ 2 * Real.arcsin (f i / a i) * b' -
            (2 / 3) * f i ^ 2 * w i - (2 / 3) * g i i * (f i ^ 4 / w i)) *
            (kind i).darkIndicator -
          (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j) := by
  unfold integratedLagrangian; rfl

/-! ### 2. Width-Dependent Overlap Integral $G_{ij}$ and Leibniz Differentiation -/

/-- Pairwise overlap integral
`G_{ij}(w_i, w_j) = ∫_{-∞}^{+∞} (α_i sech^2(w_i (x - b))) (α_j sech^2(w_j (x - b))) dx`. -/
noncomputable def overlapG (k_i k_j : SolitonKind) (w_i w_j b : ℝ) : ℝ :=
  ∫ x : ℝ, (k_i.sign * Real.sech (w_i * (x - b)) ^ 2) *
    (k_j.sign * Real.sech (w_j * (x - b)) ^ 2)

/-- Definitional unfolding of `overlapG`. -/
theorem overlapG_def (k_i k_j : SolitonKind) (w_i w_j b : ℝ) :
    overlapG k_i k_j w_i w_j b =
      ∫ x : ℝ, (k_i.sign * Real.sech (w_i * (x - b)) ^ 2) *
        (k_j.sign * Real.sech (w_j * (x - b)) ^ 2) := by
  unfold overlapG; rfl

/-- Formal partial derivative $\partial_{w_i} G_{ij}(w_i, w_j)$
(`Supplementalmeterial.tex`, 93–94). -/
noncomputable def partialOverlapG (k_i k_j : SolitonKind) (w_i w_j b : ℝ) : ℝ :=
  -2 * ∫ x : ℝ,
    (k_i.sign * (x - b) * Real.sech (w_i * (x - b)) ^ 2 * Real.tanh (w_i * (x - b))) *
      (k_j.sign * Real.sech (w_j * (x - b)) ^ 2)

/-- Definitional unfolding of `partialOverlapG`. -/
theorem partialOverlapG_def (k_i k_j : SolitonKind) (w_i w_j b : ℝ) :
    partialOverlapG k_i k_j w_i w_j b =
      -2 * ∫ x : ℝ,
        (k_i.sign * (x - b) * Real.sech (w_i * (x - b)) ^ 2 * Real.tanh (w_i * (x - b))) *
          (k_j.sign * Real.sech (w_j * (x - b)) ^ 2) := by
  unfold partialOverlapG; rfl

/-- Symmetry of the overlap integral: `overlapG k_i k_j w_i w_j b = overlapG k_j k_i w_j w_i b`. -/
theorem overlapG_comm (k_i k_j : SolitonKind) (w_i w_j b : ℝ) :
    overlapG k_i k_j w_i w_j b = overlapG k_j k_i w_j w_i b :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Translation invariance of `overlapG`. -/
theorem overlapG_eq_shift_zero (k_i k_j : SolitonKind) (w_i w_j b : ℝ) :
    overlapG k_i k_j w_i w_j b = overlapG k_i k_j w_i w_j 0 := by
  unfold overlapG
  have heq : ∀ c : ℝ, (fun x : ℝ ↦ (k_i.sign * Real.sech (w_i * (x - c)) ^ 2) *
      (k_j.sign * Real.sech (w_j * (x - c)) ^ 2)) = fun x : ℝ ↦ (k_i.sign * k_j.sign) *
        (Real.sech (w_i * (x - c)) ^ 2 * Real.sech (w_j * (x - c)) ^ 2) := fun _ ↦ by ext; ring
  rw [heq b, heq 0, integral_const_mul, integral_const_mul,
    integral_sech_sq_mul_sech_sq_shift_zero w_i w_j b]; simp only [sub_zero]

/-- Translation invariance of `partialOverlapG`. -/
theorem partialOverlapG_eq_shift_zero (k_i k_j : SolitonKind) (w_i w_j b : ℝ) :
    partialOverlapG k_i k_j w_i w_j b = partialOverlapG k_i k_j w_i w_j 0 := by
  unfold partialOverlapG; congr 1
  have hshift :
      (∫ x : ℝ, (k_i.sign * (x - b) * Real.sech (w_i * (x - b)) ^ 2 *
          Real.tanh (w_i * (x - b))) * (k_j.sign * Real.sech (w_j * (x - b)) ^ 2)) =
      ∫ u : ℝ, (k_i.sign * u * Real.sech (w_i * u) ^ 2 * Real.tanh (w_i * u)) *
        (k_j.sign * Real.sech (w_j * u) ^ 2) :=
    (measurePreserving_sub_right (volume : Measure ℝ) b).integral_comp'
      (f := MeasurableEquiv.subRight b)
      (fun u : ℝ ↦ (k_i.sign * u * Real.sech (w_i * u) ^ 2 * Real.tanh (w_i * u)) *
        (k_j.sign * Real.sech (w_j * u) ^ 2))
  simpa only [sub_zero] using hshift

private theorem abs_sign_eq_one (k : SolitonKind) : |k.sign| = 1 := by cases k <;> norm_num

private theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [abs_le]
  have : Real.tanh x ^ 2 ≤ 1 := by nlinarith [sech_sq_add_tanh_sq x, sq_nonneg (Real.sech x)]
  constructor <;> nlinarith

/-- Leibniz differentiation under the integral sign for `overlapG` with respect to `w₁ > 0`. -/
theorem hasDerivAt_overlapG_left (k₁ k₂ : SolitonKind) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (b : ℝ) :
    HasDerivAt (fun u ↦ overlapG k₁ k₂ u w₂ b) (partialOverlapG k₁ k₂ w₁ w₂ b) w₁ := by
  let F : ℝ → ℝ → ℝ := fun u x ↦
    (k₁.sign * Real.sech (u * (x - b)) ^ 2) * (k₂.sign * Real.sech (w₂ * (x - b)) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun u x ↦
    -2 * ((k₁.sign * (x - b) * Real.sech (u * (x - b)) ^ 2 * Real.tanh (u * (x - b))) *
      (k₂.sign * Real.sech (w₂ * (x - b)) ^ 2))
  let bound : ℝ → ℝ := fun x ↦ 2 * |x - b| * Real.sech (w₂ * (x - b)) ^ 2
  have hF_int : Integrable (F w₁) volume := by
    have heq : F w₁ = fun x ↦ (k₁.sign * k₂.sign) *
        (Real.sech (w₁ * (x - b)) ^ 2 * Real.sech (w₂ * (x - b)) ^ 2) := by ext x; dsimp [F]; ring
    rw [heq]; exact (integrable_sech_sq_mul_sech_sq w₁ w₂ hw₁ b).const_mul _
  have h_bound : ∀ᵐ x ∂volume, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x u _ ↦ ?_; dsimp [F', bound]
    have hs1 : Real.sech (u * (x - b)) ^ 2 ≤ 1 := by
      have := (Real.sech_pos (u * (x - b))).le; have := Real.sech_le_one (u * (x - b)); nlinarith
    have hmul : Real.sech (u * (x - b)) ^ 2 * |Real.tanh (u * (x - b))| ≤ 1 := by
      simpa using mul_le_mul hs1 (abs_tanh_le_one _) (abs_nonneg _) zero_le_one
    have habs : |F' u x| = 2 * (Real.sech (u * (x - b)) ^ 2 * |Real.tanh (u * (x - b))|) *
        (|x - b| * Real.sech (w₂ * (x - b)) ^ 2) := by
      dsimp [F']; simp only [abs_mul, abs_neg, abs_sign_eq_one,
        abs_of_nonneg (sq_nonneg (Real.sech _))]; norm_num; ring
    rw [habs]
    have hnn := mul_nonneg (abs_nonneg (x - b)) (sq_nonneg (Real.sech (w₂ * (x - b))))
    linarith [mul_le_mul_of_nonneg_right (by linarith :
      2 * (Real.sech (u * (x - b)) ^ 2 * |Real.tanh (u * (x - b))|) ≤ 2 * 1) hnn]
  have hbound_int : Integrable bound volume := by
    have heq : bound = fun x ↦ 2 * |(x - b) * Real.sech (w₂ * (x - b)) ^ 2| := by
      ext x; dsimp [bound]; rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sech _))]; ring
    rw [heq]; exact (integrable_sub_mul_sech_sq hw₂ b).abs.const_mul 2
  have h_diff : ∀ᵐ x ∂volume, ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (fun v ↦ F v x) (F' u x) u := by
    refine Filter.Eventually.of_forall fun x u _ ↦ ?_
    have harg : HasDerivAt (fun v ↦ v * (x - b)) (x - b) u := by
      simpa using (hasDerivAt_id u).mul_const (x - b)
    have hsq := ((Real.hasDerivAt_sech (u * (x - b))).comp u harg).pow 2
    convert (hsq.const_mul k₁.sign).mul_const (k₂.sign * Real.sech (w₂ * (x - b)) ^ 2) using 1
    · ext v; rfl
    · dsimp [F']; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    hF_int (by fun_prop : Continuous (F' w₁)).aestronglyMeasurable h_bound hbound_int h_diff).2
  convert hres using 1
  · ext u; rfl
  · dsimp [partialOverlapG, F']; rw [integral_const_mul]

/-- Leibniz differentiation under the integral sign for `overlapG` with respect to `w₂ > 0`. -/
theorem hasDerivAt_overlapG_right (k₁ k₂ : SolitonKind) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (b : ℝ) :
    HasDerivAt (fun u ↦ overlapG k₁ k₂ w₁ u b) (partialOverlapG k₂ k₁ w₂ w₁ b) w₂ := by
  simp_rw [overlapG_comm k₁ k₂ w₁ _ b]; exact hasDerivAt_overlapG_left k₂ k₁ hw₂ hw₁ b

/-- Equal-width evaluation `G_{ij}(w, w) = α_i α_j · 4 / (3 w)`. -/
theorem overlapG_equal_width (k_i k_j : SolitonKind) {w : ℝ} (hw : 0 < w) (b : ℝ) :
    overlapG k_i k_j w w b = k_i.sign * k_j.sign * (4 / (3 * w)) := by
  unfold overlapG
  have heq : (fun x : ℝ ↦ (k_i.sign * Real.sech (w * (x - b)) ^ 2) *
      (k_j.sign * Real.sech (w * (x - b)) ^ 2)) =
      fun x : ℝ ↦ (k_i.sign * k_j.sign) * Real.sech (w * (x - b)) ^ 4 := by ext; ring
  rw [heq, integral_const_mul, integral_sech_pow_four hw b]

/-- Equal-width evaluation `∂_{w_i} G_{ij}(w, w) = -α_i α_j · 2 / (3 w^2)`. -/
theorem partialOverlapG_equal_width (k_i k_j : SolitonKind) {w : ℝ} (hw : 0 < w) (b : ℝ) :
    partialOverlapG k_i k_j w w b = -(k_i.sign * k_j.sign) * (2 / (3 * w ^ 2)) := by
  unfold partialOverlapG
  have heq : (fun x : ℝ ↦
      (k_i.sign * (x - b) * Real.sech (w * (x - b)) ^ 2 * Real.tanh (w * (x - b))) *
        (k_j.sign * Real.sech (w * (x - b)) ^ 2)) = fun x : ℝ ↦ (k_i.sign * k_j.sign) *
        ((x - b) * Real.sech (w * (x - b)) ^ 4 * Real.tanh (w * (x - b))) := by ext; ring
  rw [heq, integral_const_mul, integral_sub_mul_sech_pow_four_mul_tanh hw b]; ring

/-! ### 3. End-to-End Substitution & Integration of `trialShiftedSolitonComponent` -/

/-- Bright-component single-channel Lagrangian density for the trial ansatz. -/
noncomputable def brightComponentLagrangianDensity (g_ii f_i w_i b b' ξ_i' φ_i φ_i' x : ℝ) : ℝ :=
  f_i ^ 2 * (φ_i * b' - ξ_i' - (x - b) * φ_i') * Real.sech (w_i * (x - b)) ^ 2 -
    (1 / 2) * f_i ^ 2 * (w_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2 * Real.tanh (w_i * (x - b)) ^ 2 +
      φ_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2) - (g_ii / 2) * f_i ^ 4 * Real.sech (w_i * (x -
        b)) ^ 4

/-- Definitional unfolding of `brightComponentLagrangianDensity`. -/
theorem brightComponentLagrangianDensity_def (g_ii f_i w_i b b' ξ_i' φ_i φ_i' x : ℝ) :
    brightComponentLagrangianDensity g_ii f_i w_i b b' ξ_i' φ_i φ_i' x =
      f_i ^ 2 * (φ_i * b' - ξ_i' - (x - b) * φ_i') * Real.sech (w_i * (x - b)) ^ 2 -
        (1 / 2) * f_i ^ 2 *
          (w_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2 * Real.tanh (w_i * (x - b)) ^ 2 +
            φ_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2) -
        (g_ii / 2) * f_i ^ 4 * Real.sech (w_i * (x - b)) ^ 4 := by
  unfold brightComponentLagrangianDensity; rfl

private theorem brightDensity_decomp (g_ii f_i w_i b b' ξ_i' φ_i φ_i' : ℝ) :
    brightComponentLagrangianDensity g_ii f_i w_i b b' ξ_i' φ_i φ_i' = fun x ↦
      (((f_i ^ 2 * (φ_i * b' - ξ_i') - (1 / 2) * f_i ^ 2 * φ_i ^ 2) *
          Real.sech (w_i * (x - b)) ^ 2 +
        (-f_i ^ 2 * φ_i') * ((x - b) * Real.sech (w_i * (x - b)) ^ 2)) +
        (-(1 / 2) * f_i ^ 2 * w_i ^ 2) *
          (Real.sech (w_i * (x - b)) ^ 2 * Real.tanh (w_i * (x - b)) ^ 2)) +
        (-(g_ii / 2) * f_i ^ 4) * Real.sech (w_i * (x - b)) ^ 4 := by
  ext x; unfold brightComponentLagrangianDensity; ring

private theorem integrable_brightComponentLagrangianDensity
    (g_ii f_i : ℝ) {w_i : ℝ} (hw : 0 < w_i) (b b' ξ_i' φ_i φ_i' : ℝ) :
    Integrable (brightComponentLagrangianDensity g_ii f_i w_i b b' ξ_i' φ_i φ_i') := by
  rw [brightDensity_decomp]
  exact (((((integrable_sech_sq hw b).const_mul _).add
    ((integrable_sub_mul_sech_sq hw b).const_mul _)).add
    ((integrable_sech_sq_mul_tanh_sq hw b).const_mul _)).add
    ((integrable_sech_pow_four hw b).const_mul _))

/-- Exact spatial integral of `brightComponentLagrangianDensity` over `(-∞, +∞)`. -/
theorem integral_brightComponentLagrangianDensity
    (g_ii f_i : ℝ) {w_i : ℝ} (hw : 0 < w_i) (b b' ξ_i' φ_i φ_i' : ℝ) :
    (∫ x : ℝ, brightComponentLagrangianDensity g_ii f_i w_i b b' ξ_i' φ_i φ_i' x) =
      2 * f_i ^ 2 * φ_i * (b' / w_i) - 2 * f_i ^ 2 * (ξ_i' / w_i) -
        (1 / 3) * f_i ^ 2 * w_i - f_i ^ 2 * (φ_i ^ 2 / w_i) -
        (2 / 3) * g_ii * (f_i ^ 4 / w_i) := by
  have h1 := (integrable_sech_sq hw b).const_mul
    (f_i ^ 2 * (φ_i * b' - ξ_i') - (1 / 2) * f_i ^ 2 * φ_i ^ 2)
  have h2 := (integrable_sub_mul_sech_sq hw b).const_mul (-f_i ^ 2 * φ_i')
  have h3 := (integrable_sech_sq_mul_tanh_sq hw b).const_mul (-(1 / 2) * f_i ^ 2 * w_i ^ 2)
  have h4 := (integrable_sech_pow_four hw b).const_mul (-(g_ii / 2) * f_i ^ 4)
  rw [brightDensity_decomp, integral_add (by simpa [Pi.add_def] using (h1.add h2).add h3) h4,
    integral_add (by simpa [Pi.add_def] using h1.add h2) h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sech_sq hw b, integral_sub_mul_sech_sq_eq_zero hw b,
    integral_sech_sq_mul_tanh_sq hw b, integral_sech_pow_four hw b]
  field_simp [hw.ne']; ring

/-- Spatial gradient and self-interaction Lagrangian density of a dark soliton component. -/
noncomputable def darkSpatialComponentLagrangianDensity (g_ii f_i w_i b x : ℝ) : ℝ :=
  -(1 / 2) * (f_i * w_i * Real.sech (w_i * (x - b)) ^ 2) ^ 2 -
    (g_ii / 2) * (-f_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2) ^ 2

/-- Definitional unfolding of `darkSpatialComponentLagrangianDensity`. -/
theorem darkSpatialComponentLagrangianDensity_def (g_ii f_i w_i b x : ℝ) :
    darkSpatialComponentLagrangianDensity g_ii f_i w_i b x =
      -(1 / 2) * (f_i * w_i * Real.sech (w_i * (x - b)) ^ 2) ^ 2 -
        (g_ii / 2) * (-f_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2) ^ 2 := by
  unfold darkSpatialComponentLagrangianDensity; rfl

private theorem integrable_darkSpatialComponentLagrangianDensity
    (g_ii f_i : ℝ) {w_i : ℝ} (hw : 0 < w_i) (b : ℝ) :
    Integrable (darkSpatialComponentLagrangianDensity g_ii f_i w_i b) := by
  have heq : darkSpatialComponentLagrangianDensity g_ii f_i w_i b = fun x ↦
      (-(1 / 2) * f_i ^ 2 * w_i ^ 2 - (g_ii / 2) * f_i ^ 4) * Real.sech (w_i * (x - b)) ^ 4 := by
    ext x; unfold darkSpatialComponentLagrangianDensity; ring
  rw [heq]; exact (integrable_sech_pow_four hw b).const_mul _

/-- Exact spatial integral of `darkSpatialComponentLagrangianDensity` over `(-∞, +∞)`. -/
theorem integral_darkSpatialComponentLagrangianDensity
    (g_ii f_i : ℝ) {w_i : ℝ} (hw : 0 < w_i) (b : ℝ) :
    (∫ x : ℝ, darkSpatialComponentLagrangianDensity g_ii f_i w_i b x) =
      -(2 / 3) * f_i ^ 2 * w_i - (2 / 3) * g_ii * (f_i ^ 4 / w_i) := by
  have heq : (fun x : ℝ ↦ darkSpatialComponentLagrangianDensity g_ii f_i w_i b x) = fun x : ℝ ↦
      (-(1 / 2) * f_i ^ 2 * w_i ^ 2 - (g_ii / 2) * f_i ^ 4) * Real.sech (w_i * (x - b)) ^ 4 := by
    ext x; unfold darkSpatialComponentLagrangianDensity; ring
  rw [heq, integral_const_mul, integral_sech_pow_four hw b]; field_simp [hw.ne']; ring

private theorem normSq_exp_I_ofReal (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.normSq_apply, Complex.exp_re, Complex.exp_im]; simp [← sq, Real.cos_sq_add_sin_sq]

private theorem re_I_mul_ofReal_add_ofReal (a b : ℝ) : (Complex.I * (a : ℂ) + (b : ℂ)).re = b := by
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_add]

private theorem im_I_mul_ofReal_add_ofReal (a b : ℝ) : (Complex.I * (a : ℂ) + (b : ℂ)).im = a := by
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add]

private theorem normSq_trialShiftedSolitonComponent_sub (k : SolitonKind) (a_i : ℝ)
    (f_i w_i b ξ_i φ_i : ℝ → ℝ) (x t : ℝ) (hk : k = .dark → f_i t ^ 2 ≤ a_i ^ 2) :
    Complex.normSq (trialShiftedSolitonComponent k a_i f_i w_i b ξ_i φ_i x t) -
      a_i ^ 2 * k.darkIndicator = k.sign * f_i t ^ 2 * Real.sech (w_i t * (x - b t)) ^ 2 := by
  cases k with
  | bright =>
    rw [trialShiftedSolitonComponent_bright, trialBrightComponent_def,
      SolitonKind.darkIndicator_bright, SolitonKind.sign_bright,
      Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_I_ofReal]; ring
  | dark =>
    rw [trialShiftedSolitonComponent_dark, trialDarkComponent_def, SolitonKind.darkIndicator_dark,
      SolitonKind.sign_dark, Complex.normSq_apply, re_I_mul_ofReal_add_ofReal,
      im_I_mul_ofReal_add_ofReal, ← sq, ← sq, Real.sq_sqrt (sub_nonneg.mpr (hk rfl))]
    linear_combination -f_i t ^ 2 * Real.one_sub_tanh_sq_eq_sech_sq (w_i t * (x - b t))

private theorem kinetic_time_term_eq {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    (Complex.I / 2) * (star (z t) * deriv z t - z t * deriv (fun s ↦ star (z s)) t) =
      (((z t).im * z'.re - (z t).re * z'.im : ℝ) : ℂ) := by
  rw [hz.deriv, (hasDerivAt_star hz).deriv]; apply Complex.ext <;> simp; ring

private theorem bright_trial_channel_eq (g_ii : ℝ) (f_i w_i b ξ_i φ_i : ℝ → ℝ)
    {f_i' w_i' b' ξ_i' φ_i' t : ℝ} (hf : HasDerivAt f_i f_i' t) (hw : HasDerivAt w_i w_i' t)
    (hb : HasDerivAt b b' t) (hξ : HasDerivAt ξ_i ξ_i' t) (hφ : HasDerivAt φ_i φ_i' t) (x : ℝ) :
    let ψ := fun y s ↦ trialBrightComponent f_i w_i b ξ_i φ_i y s
    ((Complex.I / 2) *
        (star (ψ x t) * deriv (fun s ↦ ψ x s) t - ψ x t * deriv (fun s ↦ star (ψ x s)) t) -
      (1 / 2 : ℂ) * (Complex.normSq (deriv (fun y ↦ ψ y t) x) : ℂ) -
      ((g_ii / 2 : ℝ) : ℂ) * (Complex.normSq (ψ x t) : ℂ) * (Complex.normSq (ψ x t) : ℂ)).re =
      brightComponentLagrangianDensity g_ii (f_i t) (w_i t) (b t) b' ξ_i' (φ_i t) φ_i' x := by
  intro ψ
  set u := w_i t * (x - b t); set θ := ξ_i t + (x - b t) * φ_i t
  set E := Complex.exp (Complex.I * (θ : ℂ))
  have hE_norm : E.re ^ 2 + E.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← sq] using normSq_exp_I_ofReal θ
  have hR_t : HasDerivAt (fun s ↦ f_i s * Real.sech (w_i s * (x - b s)))
      (f_i' * Real.sech u +
        f_i t * (-Real.sech u * Real.tanh u * (w_i' * (x - b t) + w_i t * (-b')))) t := by
    have harg : HasDerivAt (fun s ↦ w_i s * (x - b s)) (w_i' * (x - b t) + w_i t * (-b')) t := by
      convert hw.mul ((hasDerivAt_const t x).sub hb) using 1; dsimp; ring
    convert hf.mul ((Real.hasDerivAt_sech u).comp t harg) using 1
    · ext s; dsimp [Function.comp_def]
    · simp only [Function.comp_apply]; ring
  have hE_t : HasDerivAt (fun s ↦ Complex.exp (Complex.I * ((ξ_i s + (x - b s) * φ_i s : ℝ) : ℂ)))
      (E * (Complex.I * ((ξ_i' - φ_i t * b' + (x - b t) * φ_i' : ℝ) : ℂ))) t := by
    convert (Complex.hasDerivAt_exp (Complex.I * (θ : ℂ))).comp t
      ((hξ.add (((hasDerivAt_const t x).sub hb).mul hφ)).ofReal_comp.const_mul Complex.I) using 1
    · ext s; dsimp [Function.comp_def]
    · dsimp [E, θ]; simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_zero]; ring
  set R' : ℝ := f_i' * Real.sech u -
    f_i t * Real.sech u * Real.tanh u * (w_i' * (x - b t) - w_i t * b')
  set Θ' : ℝ := ξ_i' - φ_i t * b' + (x - b t) * φ_i'
  set ψ_t' : ℂ := ((R' : ℂ) + Complex.I * ((f_i t * Real.sech u * Θ' : ℝ) : ℂ)) * E
  have hψ_t : HasDerivAt (fun s ↦ ψ x s) ψ_t' t := by
    convert hR_t.ofReal_comp.mul hE_t using 1
    · ext s; dsimp [ψ]; rw [trialBrightComponent_def]
    · dsimp [ψ_t', R', Θ', E, θ, u]; simp only [Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hkin_t :
      (Complex.I / 2) * (star (ψ x t) * deriv (fun s ↦ ψ x s) t -
        ψ x t * deriv (fun s ↦ star (ψ x s)) t) =
      ((f_i t ^ 2 * (φ_i t * b' - ξ_i' - (x - b t) * φ_i') * Real.sech u ^ 2 : ℝ) : ℂ) := by
    rw [kinetic_time_term_eq (z := fun s ↦ ψ x s) hψ_t]; congr 1
    have hre0 : (ψ x t).re = f_i t * Real.sech u * E.re := by
      dsimp [ψ]; rw [trialBrightComponent_def]; simp only [Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; rfl
    have him0 : (ψ x t).im = f_i t * Real.sech u * E.im := by
      dsimp [ψ]; rw [trialBrightComponent_def]; simp only [Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; rfl
    have hre' : ψ_t'.re = R' * E.re - f_i t * Real.sech u * Θ' * E.im := by
      dsimp [ψ_t']; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have him' : ψ_t'.im = R' * E.im + f_i t * Real.sech u * Θ' * E.re := by
      dsimp [ψ_t']; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre0, him0, hre', him']; linear_combination -f_i t ^ 2 * Real.sech u ^ 2 * Θ' * hE_norm
  have hR_x : HasDerivAt (fun y ↦ f_i t * Real.sech (w_i t * (y - b t)))
      (-f_i t * w_i t * Real.sech u * Real.tanh u) x := by
    have ha : HasDerivAt (fun y ↦ w_i t * (y - b t)) (w_i t) x := by
      simpa using ((hasDerivAt_id x).sub_const (b t)).const_mul (w_i t)
    convert ((Real.hasDerivAt_sech u).comp x ha).const_mul (f_i t) using 1
    · ext y; dsimp [Function.comp_def]
    · ring
  have hE_x : HasDerivAt (fun y ↦ Complex.exp (Complex.I * ((ξ_i t + (y - b t) * φ_i t : ℝ) : ℂ)))
      (E * (Complex.I * (φ_i t : ℂ))) x := by
    have hΘ : HasDerivAt (fun y ↦ ξ_i t + (y - b t) * φ_i t) (φ_i t) x := by
      convert (hasDerivAt_const x (ξ_i t)).add
        (((hasDerivAt_id x).sub_const (b t)).mul_const (φ_i t)) using 1
      · ext y; dsimp
      · ring
    exact (Complex.hasDerivAt_exp (Complex.I * (θ : ℂ))).comp x (hΘ.ofReal_comp.const_mul Complex.I)
  have hψ_x : HasDerivAt (fun y ↦ ψ y t)
      ((((-f_i t * w_i t * Real.sech u * Real.tanh u : ℝ) : ℂ) +
        Complex.I * ((f_i t * Real.sech u * φ_i t : ℝ) : ℂ)) * E) x := by
    convert hR_x.ofReal_comp.mul hE_x using 1
    · ext y; dsimp [ψ]; rw [trialBrightComponent_def]
    · simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hnorm_dx : Complex.normSq (deriv (fun y ↦ ψ y t) x) = f_i t ^ 2 *
      (w_i t ^ 2 * Real.sech u ^ 2 * Real.tanh u ^ 2 + φ_i t ^ 2 * Real.sech u ^ 2) := by
    rw [hψ_x.deriv, Complex.normSq_mul, normSq_exp_I_ofReal, mul_one, mul_comm Complex.I,
      Complex.normSq_add_mul_I]; ring
  have hnorm_ψ : Complex.normSq (ψ x t) = f_i t ^ 2 * Real.sech u ^ 2 := by
    dsimp [ψ]; rw [trialBrightComponent_def, Complex.normSq_mul, Complex.normSq_ofReal,
      normSq_exp_I_ofReal]; ring
  rw [hkin_t, hnorm_dx, hnorm_ψ]; simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.div_ofNat_re, zero_mul, sub_zero]
  unfold brightComponentLagrangianDensity; ring

private noncomputable def darkTimeDensity (a_i f_i w_i b f_i' w_i' b' x : ℝ) : ℝ :=
  b' * (f_i ^ 3 * Real.sqrt (a_i ^ 2 - f_i ^ 2) * w_i * Real.sech (w_i * (x - b)) ^ 4 /
      (a_i ^ 2 - f_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2)) -
    (f_i' * a_i ^ 2 * f_i ^ 2 / Real.sqrt (a_i ^ 2 - f_i ^ 2)) *
      (Real.tanh (w_i * (x - b)) * Real.sech (w_i * (x - b)) ^ 2 /
      (a_i ^ 2 - f_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2)) -
    (f_i ^ 3 * Real.sqrt (a_i ^ 2 - f_i ^ 2) * w_i') *
      ((x - b) * Real.sech (w_i * (x - b)) ^ 4 /
      (a_i ^ 2 - f_i ^ 2 * Real.sech (w_i * (x - b)) ^ 2))

private theorem integrable_darkTimeDensity (a_i f_i w_i b f_i' w_i' b' : ℝ)
    (hfa : f_i ^ 2 < a_i ^ 2) (hw : 0 < w_i) :
    Integrable (darkTimeDensity a_i f_i w_i b f_i' w_i' b') :=
  (((integrable_dark_time_integrand a_i f_i w_i b hfa hw).const_mul b').sub
    ((integrable_dark_amp_deriv_integrand a_i f_i w_i b hfa hw).const_mul _)).sub
    ((integrable_dark_width_deriv_integrand a_i f_i w_i b hfa hw).const_mul _)

private theorem integral_darkTimeDensity (a_i f_i w_i b f_i' w_i' b' : ℝ)
    (ha : 0 < a_i) (hfa : f_i ^ 2 < a_i ^ 2) (hw : 0 < w_i) :
    (∫ x : ℝ, darkTimeDensity a_i f_i w_i b f_i' w_i' b' x) =
      (-2 * f_i * Real.sqrt (a_i ^ 2 - f_i ^ 2) + 2 * a_i ^ 2 * Real.arcsin (f_i / a_i)) * b' := by
  have h1 := (integrable_dark_time_integrand a_i f_i w_i b hfa hw).const_mul b'
  have h2 := (integrable_dark_amp_deriv_integrand a_i f_i w_i b hfa hw).const_mul
    (f_i' * a_i ^ 2 * f_i ^ 2 / Real.sqrt (a_i ^ 2 - f_i ^ 2))
  have h3 := (integrable_dark_width_deriv_integrand a_i f_i w_i b hfa hw).const_mul
    (f_i ^ 3 * Real.sqrt (a_i ^ 2 - f_i ^ 2) * w_i')
  unfold darkTimeDensity; rw [integral_sub (by simpa [Pi.sub_def] using h1.sub h2) h3,
    integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_dark_time_integrand a_i f_i w_i b ha hfa hw,
    integral_dark_amp_deriv_integrand_eq_zero a_i f_i w_i b hfa hw,
    integral_dark_width_deriv_integrand_eq_zero a_i f_i w_i b hfa hw]; ring

private theorem dark_trial_channel_eq (g_ii a_i : ℝ) (f_i w_i b : ℝ → ℝ)
    {f_i' w_i' b' t : ℝ} (hf : HasDerivAt f_i f_i' t) (hw : HasDerivAt w_i w_i' t)
    (hb : HasDerivAt b b' t) (hfa : f_i t ^ 2 < a_i ^ 2) (x : ℝ) :
    let ψ := fun y s ↦ trialDarkComponent a_i f_i w_i b y s
    ((Complex.I / 2) *
        (star (ψ x t) * deriv (fun s ↦ ψ x s) t - ψ x t * deriv (fun s ↦ star (ψ x s)) t) *
        (1 - (a_i ^ 2 : ℂ) / (Complex.normSq (ψ x t) : ℂ)) -
      (1 / 2 : ℂ) * (Complex.normSq (deriv (fun y ↦ ψ y t) x) : ℂ) -
      ((g_ii / 2 : ℝ) : ℂ) * ((Complex.normSq (ψ x t) - a_i ^ 2 : ℝ) : ℂ) *
        ((Complex.normSq (ψ x t) - a_i ^ 2 : ℝ) : ℂ)).re =
      darkTimeDensity a_i (f_i t) (w_i t) (b t) f_i' w_i' b' x +
        darkSpatialComponentLagrangianDensity g_ii (f_i t) (w_i t) (b t) x := by
  intro ψ
  set u := w_i t * (x - b t); set s := Real.sqrt (a_i ^ 2 - f_i t ^ 2)
  have hdiff_pos : 0 < a_i ^ 2 - f_i t ^ 2 := sub_pos.mpr hfa
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
  have hs_sq : s ^ 2 = a_i ^ 2 - f_i t ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hsqrt_t : HasDerivAt (fun τ ↦ Real.sqrt (a_i ^ 2 - f_i τ ^ 2)) (-f_i t * f_i' / s) t := by
    have hinner : HasDerivAt (fun τ ↦ a_i ^ 2 - f_i τ ^ 2) (-2 * f_i t * f_i') t := by
      convert (hasDerivAt_const t (a_i ^ 2)).sub (hf.pow 2) using 1; ring
    convert (Real.hasDerivAt_sqrt hdiff_pos.ne').comp t hinner using 1
    · ext τ; rfl
    · change -f_i t * f_i' / s = 1 / (2 * s) * (-2 * f_i t * f_i'); field_simp [hs_ne]
  have harg_t : HasDerivAt (fun τ ↦ w_i τ * (x - b τ)) (w_i' * (x - b t) - w_i t * b') t := by
    convert hw.mul ((hasDerivAt_const t x).sub hb) using 1; dsimp; ring
  have htanh_t : HasDerivAt (fun τ ↦ f_i τ * Real.tanh (w_i τ * (x - b τ)))
      (f_i' * Real.tanh u + f_i t * Real.sech u ^ 2 * (w_i' * (x - b t) - w_i t * b')) t := by
    have ht := (hasDerivAt_tanh_sech_sq u).comp t harg_t
    convert hf.mul ht using 1
    · ext τ; rfl
    · dsimp [Function.comp_def]; ring
  set ψ_t' : ℂ := Complex.I * ((-f_i t * f_i' / s : ℝ) : ℂ) +
    ((f_i' * Real.tanh u + f_i t * Real.sech u ^ 2 * (w_i' * (x - b t) - w_i t * b') : ℝ) : ℂ)
  have hψ_t : HasDerivAt (fun τ ↦ ψ x τ) ψ_t' t := by
    convert (hsqrt_t.ofReal_comp.const_mul Complex.I).add htanh_t.ofReal_comp using 1
    ext τ; dsimp [ψ]; rw [trialDarkComponent_def]
  have hre0 : (ψ x t).re = f_i t * Real.tanh u := by
    dsimp [ψ]; rw [trialDarkComponent_def, re_I_mul_ofReal_add_ofReal]
  have him0 : (ψ x t).im = s := by
    dsimp [ψ]; rw [trialDarkComponent_def, im_I_mul_ofReal_add_ofReal]
  have hre' : ψ_t'.re = f_i' * Real.tanh u +
      f_i t * Real.sech u ^ 2 * (w_i' * (x - b t) - w_i t * b') := re_I_mul_ofReal_add_ofReal _ _
  have him' : ψ_t'.im = -f_i t * f_i' / s := im_I_mul_ofReal_add_ofReal _ _
  have hkin_t :
      (Complex.I / 2) * (star (ψ x t) * deriv (fun τ ↦ ψ x τ) t -
        ψ x t * deriv (fun τ ↦ star (ψ x τ)) t) =
      ((f_i' * a_i ^ 2 / s * Real.tanh u + s * f_i t * w_i' * (x - b t) * Real.sech u ^ 2 -
        s * f_i t * w_i t * b' * Real.sech u ^ 2 : ℝ) : ℂ) := by
    rw [kinetic_time_term_eq (z := fun τ ↦ ψ x τ) hψ_t, hre0, him0, hre', him']
    congr 1; have ha2 : s ^ 2 + f_i t ^ 2 = a_i ^ 2 := by linarith
    field_simp [hs_ne]; rw [← ha2]; ring
  have hnorm_ψ : Complex.normSq (ψ x t) = a_i ^ 2 - f_i t ^ 2 * Real.sech u ^ 2 := by
    rw [Complex.normSq_apply, hre0, him0, ← sq, ← sq, hs_sq]
    linear_combination -f_i t ^ 2 * Real.one_sub_tanh_sq_eq_sech_sq u
  set D := a_i ^ 2 - f_i t ^ 2 * Real.sech u ^ 2
  have hD_pos : 0 < D := by
    have : Real.sech u ^ 2 ≤ 1 := by
      have := (Real.sech_pos u).le; have := Real.sech_le_one u; nlinarith
    nlinarith [sq_nonneg (f_i t)]
  have hψ_x : HasDerivAt (fun y ↦ ψ y t) ((f_i t * w_i t * Real.sech u ^ 2 : ℝ) : ℂ) x := by
    have ha : HasDerivAt (fun y ↦ w_i t * (y - b t)) (w_i t) x := by
      simpa using ((hasDerivAt_id x).sub_const (b t)).const_mul (w_i t)
    convert (((hasDerivAt_tanh_sech_sq u).comp x ha).const_mul
      (f_i t)).ofReal_comp.const_add (Complex.I * (s : ℂ)) using 1
    · ext y; dsimp [ψ]; rw [trialDarkComponent_def]
    · congr 1; ring
  have hnorm_dx : Complex.normSq (deriv (fun y ↦ ψ y t) x) =
      (f_i t * w_i t * Real.sech u ^ 2) ^ 2 := by rw [hψ_x.deriv, Complex.normSq_ofReal, ← sq]
  rw [hkin_t, hnorm_ψ, hnorm_dx]
  have hcast : (((f_i' * a_i ^ 2 / s * Real.tanh u + s * f_i t * w_i' * (x - b t) *
        Real.sech u ^ 2 - s * f_i t * w_i t * b' * Real.sech u ^ 2 : ℝ) : ℂ) *
      (1 - (a_i ^ 2 : ℂ) / (D : ℂ)) -
      (1 / 2 : ℂ) * (((f_i t * w_i t * Real.sech u ^ 2) ^ 2 : ℝ) : ℂ) -
      ((g_ii / 2 : ℝ) : ℂ) * ((D - a_i ^ 2 : ℝ) : ℂ) * ((D - a_i ^ 2 : ℝ) : ℂ)) =
      (((f_i' * a_i ^ 2 / s * Real.tanh u + s * f_i t * w_i' * (x - b t) * Real.sech u ^ 2 -
        s * f_i t * w_i t * b' * Real.sech u ^ 2) * (1 - a_i ^ 2 / D) -
        (1 / 2) * (f_i t * w_i t * Real.sech u ^ 2) ^ 2 - (g_ii / 2) * (D - a_i ^ 2) ^ 2 : ℝ) :
        ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]; unfold darkTimeDensity darkSpatialComponentLagrangianDensity
  have hD_sub : D - a_i ^ 2 = -f_i t ^ 2 * Real.sech u ^ 2 := by dsimp [D]; ring
  have h1_sub : 1 - a_i ^ 2 / D = -(f_i t ^ 2 * Real.sech u ^ 2) / D := by
    field_simp [hD_pos.ne']; dsimp [D]; ring
  rw [hD_sub, h1_sub, show Real.sqrt (a_i ^ 2 - f_i t ^ 2) = s from rfl,
    show w_i t * (x - b t) = u from rfl, show a_i ^ 2 - f_i t ^ 2 * Real.sech u ^ 2 = D from rfl]
  field_simp [hD_pos.ne', hs_ne]; ring

/-- Pointwise evaluation of `(modifiedLagrangianDensity g kind a ψt x t).re` on
`trialShiftedSolitonComponent` (Eq. `\label{shitan}`). -/
theorem modifiedLagrangianDensity_trial_eq {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (f w ξ φ : Fin N → ℝ → ℝ) (b : ℝ → ℝ)
    {f' w' ξ' φ' : Fin N → ℝ} {b' : ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) t) (hw_deriv : ∀ i, HasDerivAt (w i) (w' i) t)
    (hξ : ∀ i, HasDerivAt (ξ i) (ξ' i) t) (hφ : ∀ i, HasDerivAt (φ i) (φ' i) t)
    (hb : HasDerivAt b b' t) (hdark : ∀ i, kind i = .dark → f i t ^ 2 < a i ^ 2) (x : ℝ) :
    (modifiedLagrangianDensity g kind a
      (fun i y s ↦ trialShiftedSolitonComponent (kind i) (a i) (f i) (w i) b (ξ i) (φ i) y s)
      x t).re =
    ∑ i : Fin N,
      ((brightComponentLagrangianDensity (g i i) (f i t) (w i t) (b t) b'
          (ξ' i) (φ i t) (φ' i) x) * (1 - (kind i).darkIndicator) +
        (b' * (f i t ^ 3 * Real.sqrt (a i ^ 2 - f i t ^ 2) * w i t *
            Real.sech (w i t * (x - b t)) ^ 4 /
            (a i ^ 2 - f i t ^ 2 * Real.sech (w i t * (x - b t)) ^ 2)) -
          (f' i * a i ^ 2 * f i t ^ 2 / Real.sqrt (a i ^ 2 - f i t ^ 2)) *
            (Real.tanh (w i t * (x - b t)) * Real.sech (w i t * (x - b t)) ^ 2 /
            (a i ^ 2 - f i t ^ 2 * Real.sech (w i t * (x - b t)) ^ 2)) -
          (f i t ^ 3 * Real.sqrt (a i ^ 2 - f i t ^ 2) * w' i) *
            ((x - b t) * Real.sech (w i t * (x - b t)) ^ 4 /
            (a i ^ 2 - f i t ^ 2 * Real.sech (w i t * (x - b t)) ^ 2)) +
          darkSpatialComponentLagrangianDensity (g i i) (f i t) (w i t) (b t) x) *
          (kind i).darkIndicator -
        (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i t ^ 2 * f j t ^ 2 *
          ((kind i).sign * Real.sech (w i t * (x - b t)) ^ 2) *
          ((kind j).sign * Real.sech (w j t * (x - b t)) ^ 2)) := by
  set ψt : Fin N → ℝ → ℝ → ℂ := fun i y s ↦
    trialShiftedSolitonComponent (kind i) (a i) (f i) (w i) b (ξ i) (φ i) y s
  unfold modifiedLagrangianDensity; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm_sub : ∀ j : Fin N, Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator =
      (kind j).sign * f j t ^ 2 * Real.sech (w j t * (x - b t)) ^ 2 := fun j ↦
    normSq_trialShiftedSolitonComponent_sub (kind j) (a j) (f j) (w j) b (ξ j) (φ j) x t
      (fun hj ↦ (hdark j hj).le)
  have hpot_split := (Finset.add_sum_erase Finset.univ (fun j ↦ ((g i j / 2 : ℝ) : ℂ) *
    ((Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator : ℝ) : ℂ) *
    ((Complex.normSq (ψt i x t) - a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ))
    (Finset.mem_univ i)).symm
  have hcross_re : (∑ j ∈ Finset.univ.erase i, ((g i j / 2 : ℝ) : ℂ) *
        ((Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator : ℝ) : ℂ) *
        ((Complex.normSq (ψt i x t) - a i ^ 2 * (kind i).darkIndicator : ℝ) : ℂ)).re =
      (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i t ^ 2 * f j t ^ 2 *
        ((kind i).sign * Real.sech (w i t * (x - b t)) ^ 2) *
        ((kind j).sign * Real.sech (w j t * (x - b t)) ^ 2) := by
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hnorm_sub j, hnorm_sub i, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hpot_split]; simp only [Complex.sub_re, Complex.add_re]; rw [sub_add_eq_sub_sub, hcross_re]
  congr 1; cases hk : kind i with
  | bright =>
    have hψ : ψt i = fun y s ↦ trialBrightComponent (f i) (w i) b (ξ i) (φ i) y s := by
      ext y s; simp [ψt, hk]
    rw [hψ]; simp only [SolitonKind.darkIndicator_bright, Complex.ofReal_zero, zero_div, sub_zero,
      mul_one, mul_zero, add_zero, ← Complex.sub_re]
    exact bright_trial_channel_eq (g i i) (f i) (w i) b (ξ i) (φ i)
      (hf i) (hw_deriv i) hb (hξ i) (hφ i) x
  | dark =>
    have hψ : ψt i = fun y s ↦ trialDarkComponent (a i) (f i) (w i) b y s := by
      ext y s; simp [ψt, hk]
    rw [hψ]; simp only [SolitonKind.darkIndicator_dark, sub_self, mul_zero, zero_add, mul_one,
      ← Complex.sub_re, Complex.ofReal_pow]
    exact dark_trial_channel_eq (g i i) (a i) (f i) (w i) b (hf i) (hw_deriv i) hb (hdark i hk) x

/-- End-to-end integration of `trialShiftedSolitonComponent` (Eq. `\label{shitan}`):
`(∫ x : ℝ, (modifiedLagrangianDensity g kind a ψt x t).re) = integratedLagrangian ...`. -/
theorem integral_modifiedLagrangianDensity_eq {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (f w ξ φ : Fin N → ℝ → ℝ) (b : ℝ → ℝ)
    {f' w' ξ' φ' : Fin N → ℝ} {b' : ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) t) (hw_deriv : ∀ i, HasDerivAt (w i) (w' i) t)
    (hξ : ∀ i, HasDerivAt (ξ i) (ξ' i) t) (hφ : ∀ i, HasDerivAt (φ i) (φ' i) t)
    (hb : HasDerivAt b b' t) (hw : ∀ i, 0 < w i t)
    (hdark : ∀ i, kind i = .dark → 0 < a i ∧ f i t ^ 2 < a i ^ 2) :
    (∫ x : ℝ, (modifiedLagrangianDensity g kind a
      (fun i x s ↦ trialShiftedSolitonComponent (kind i) (a i) (f i) (w i) b (ξ i) (φ i) x s)
      x t).re) =
      integratedLagrangian g kind (fun i ↦ f i t) a (fun i ↦ w i t) (fun i ↦ φ i t)
        ξ' b' (fun i j ↦ overlapG (kind i) (kind j) (w i t) (w j t) (b t)) := by
  let S : Fin N → ℝ → ℝ := fun i x ↦ (brightComponentLagrangianDensity (g i i) (f i t) (w i t)
      (b t) b' (ξ' i) (φ i t) (φ' i) x) * (1 - (kind i).darkIndicator) +
    (darkTimeDensity (a i) (f i t) (w i t) (b t) (f' i) (w' i) b' x +
      darkSpatialComponentLagrangianDensity (g i i) (f i t) (w i t) (b t) x) *
      (kind i).darkIndicator
  let C : Fin N → Fin N → ℝ → ℝ := fun i j x ↦ g i j * f i t ^ 2 * f j t ^ 2 *
    ((kind i).sign * Real.sech (w i t * (x - b t)) ^ 2) *
    ((kind j).sign * Real.sech (w j t * (x - b t)) ^ 2)
  have heq_fn : (fun x : ℝ ↦ (modifiedLagrangianDensity g kind a (fun i y s ↦
      trialShiftedSolitonComponent (kind i) (a i) (f i) (w i) b (ξ i) (φ i) y s) x t).re) =
      fun x : ℝ ↦ ∑ i : Fin N, (S i x - (1 / 2) * ∑ j ∈ Finset.univ.erase i, C i j x) := by
    ext x; exact modifiedLagrangianDensity_trial_eq g kind a f w ξ φ b hf hw_deriv hξ hφ hb
      (fun i hi ↦ (hdark i hi).2) x
  have hint_C : ∀ i j : Fin N, Integrable (C i j) := fun i j ↦ by
    have heq : C i j = fun x ↦ (g i j * f i t ^ 2 * f j t ^ 2 * (kind i).sign * (kind j).sign) *
        (Real.sech (w i t * (x - b t)) ^ 2 * Real.sech (w j t * (x - b t)) ^ 2) := by
      ext x; dsimp [C]; ring
    rw [heq]; exact (integrable_sech_sq_mul_sech_sq (w i t) (w j t) (hw i) (b t)).const_mul _
  have hint_Csum : ∀ i : Fin N,
      Integrable (fun x ↦ (1 / 2) * ∑ j ∈ Finset.univ.erase i, C i j x) := fun i ↦
    (integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_C i j).const_mul (1 / 2)
  have hSb : ∀ i, kind i = .bright → S i = brightComponentLagrangianDensity (g i i) (f i t)
      (w i t) (b t) b' (ξ' i) (φ i t) (φ' i) := fun i hk ↦ by ext x; simp [S, hk]
  have hSd : ∀ i, kind i = .dark → S i = fun x ↦ darkTimeDensity (a i) (f i t) (w i t) (b t)
      (f' i) (w' i) b' x + darkSpatialComponentLagrangianDensity (g i i) (f i t) (w i t) (b t) x :=
    fun i hk ↦ by ext x; simp [S, hk]
  have hint_S : ∀ i : Fin N, Integrable (S i) := fun i ↦ by
    cases hk : kind i
    · rw [hSb i hk]; exact integrable_brightComponentLagrangianDensity _ _ (hw i) _ _ _ _ _
    · rw [hSd i hk]; exact (integrable_darkTimeDensity _ _ _ _ _ _ _ (hdark i hk).2 (hw i)).add
        (integrable_darkSpatialComponentLagrangianDensity _ _ (hw i) _)
  rw [heq_fn, integral_finsetSum Finset.univ fun i _ ↦
    (by simpa [Pi.sub_def] using (hint_S i).sub (hint_Csum i))]
  unfold integratedLagrangian; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sub (hint_S i) (hint_Csum i), integral_const_mul,
    integral_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_C i j]
  have hcross : (∑ j ∈ Finset.univ.erase i, ∫ x : ℝ, C i j x) = ∑ j ∈ Finset.univ.erase i,
      g i j * f i t ^ 2 * f j t ^ 2 * overlapG (kind i) (kind j) (w i t) (w j t) (b t) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : C i j = fun x ↦ (g i j * f i t ^ 2 * f j t ^ 2) *
        ((kind i).sign * Real.sech (w i t * (x - b t)) ^ 2 *
          ((kind j).sign * Real.sech (w j t * (x - b t)) ^ 2)) := by ext x; dsimp [C]; ring
    rw [heq, integral_const_mul]; rfl
  rw [hcross]; congr 1; cases hk : kind i
  · rw [hSb i hk, integral_brightComponentLagrangianDensity (g i i) (f i t) (hw i) (b t) b'
      (ξ' i) (φ i t) (φ' i)]
    simp only [SolitonKind.darkIndicator_bright, sub_zero, mul_one, mul_zero, add_zero]
  · rw [hSd i hk, integral_add (integrable_darkTimeDensity _ _ _ _ _ _ _ (hdark i hk).2 (hw i))
      (integrable_darkSpatialComponentLagrangianDensity _ _ (hw i) _),
      integral_darkTimeDensity _ _ _ _ _ _ _ (hdark i hk).1 (hdark i hk).2 (hw i),
      integral_darkSpatialComponentLagrangianDensity _ _ (hw i) _]
    simp only [SolitonKind.darkIndicator_dark, sub_self, mul_zero, zero_add, mul_one]; ring

end Papers.arxiv_2208_05696
