module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Mustafa, "PDM Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime background", arXiv:2204.13298 (v1),
   https://arxiv.org/abs/2204.13298, DOI: https://doi.org/10.1140/epjp/s13360-022-03630-6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Som–Raychaudhuri and Pseudo-Gödel Cosmic String Spacetime Geometry

Formalizes Sections 1 and 3 (metric and coordinate-transformation geometry) of O. Mustafa,
*PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime background*,
`arXiv:2204.13298v1` (`main.tex`):

1. Coordinate chart `(t, r, φ, z) = (x 0, x 1, x 2, x 3)` on `{x : Fin 4 → ℝ | 0 < x 1}` and
   the Rebouças–Tiomno background limit discrepancy on Eq. (1).
2. The Som–Raychaudhuri (SR) cosmic string metric `srMetric`, inverse `srInvMetric`,
   determinant `-α^2 * r^2`, orthonormal Lorentzian coframe/frame diagonalization to
   `diag(-1, 1, 1, 1)`, smooth `ContMDiffNondegenerateMetric` realization, and proof of
   `TauCeti.Manifold.IsLorentzianMetric 3` (signature `(3, 1)`), together with closed timelike
   azimuthal curves in the noncausal region `1 < Ω^2 * r^2`.
3. The pseudo-Gödel SR-type metric `pseudoSrMetric` with radial coefficients `f(r), g(r) > 0`,
   inverse `pseudoSrInvMetric`, determinant `-α^2 * f(r) * g(r)`, `IsLorentzianMetric 3`,
   collapse to `srMetric` when `f ≡ 1, g(r) = r^2`, and the exact coordinate pullback identity
   under `r̃ = √(Q(r)) * r`, `dr̃ = √(f(r)) dr`.
4. Genuine Fréchet coordinate partial derivatives `coordPartial` (with Schwarz symmetry) and the
   covariant Klein–Gordon wave operator `kleinGordonOp`.

## Main declarations

* `Papers.arxiv_2204_13298.srCoordPt`, `Papers.arxiv_2204_13298.srChart`,
  `Papers.arxiv_2204_13298.srOpen`.
* `Papers.arxiv_2204_13298.srMetric`, `Papers.arxiv_2204_13298.srInvMetric`,
  `Papers.arxiv_2204_13298.det_srMetric`, `Papers.arxiv_2204_13298.srMetric_mul_srInvMetric`,
  `Papers.arxiv_2204_13298.srContMetric`,
  `Papers.arxiv_2204_13298.isLorentzianMetric_srContMetric`.
* `Papers.arxiv_2204_13298.pseudoSrMetric`, `Papers.arxiv_2204_13298.pseudoSrInvMetric`,
  `Papers.arxiv_2204_13298.det_pseudoSrMetric`,
  `Papers.arxiv_2204_13298.pseudoSrContMetric`,
  `Papers.arxiv_2204_13298.isLorentzianMetric_pseudoSrContMetric`,
  `Papers.arxiv_2204_13298.pseudoSr_pullback_eq`.
* `Papers.arxiv_2204_13298.coordPartial`, `Papers.arxiv_2204_13298.coordPartial_comm`,
  `Papers.arxiv_2204_13298.kleinGordonOp`.

## Source correspondence

* `main.tex`:
  - Eq. `\eqref{Godel metric}` (lines 103–108): background limit repair & counterexample.
  - Eqs. `\eqref{Som metric}`, `\eqref{g metric0}` (lines 118–148): `srMetric`, `srInvMetric`,
    `det_srMetric`, `srContMetric`, `isLorentzianMetric_srContMetric`.
  - Eqs. `\eqref{pseudo Som metric}`–`\eqref{g metric1}` (lines 309–358, 389–395):
    `pseudoSrMetric`, `pseudoSrInvMetric`, `det_pseudoSrMetric`, `pseudoSr_pullback_eq`,
    `pseudoSrMetric_collapse`.

## Formalization Notes

* Eq. `\eqref{Godel metric}` (lines 103–108) writes `\sinh(\tilde\mu r)/\tilde\mu^2` in the
  cross-term instead of `\sinh^2(\tilde\mu r)/\tilde\mu^2`, which diverges as `\tilde\mu → 0`
  rather than converging to `r^2`; logged in `README.md#formalization-notes` with counterexample and
  repair.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13298

open Bundle Filter Matrix Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

/-! ### 1. Coordinate Chart and Background Limit Note -/

/-- Construct a spacetime coordinate point `(t, r, φ, z)` in `Fin 4 → ℝ`. -/
def srCoordPt (t r φ z : ℝ) : Fin 4 → ℝ := ![t, r, φ, z]

theorem srCoordPt_def (t r φ z : ℝ) : srCoordPt t r φ z = ![t, r, φ, z] := by rfl
@[simp] theorem srCoordPt_zero (t r φ z : ℝ) : srCoordPt t r φ z 0 = t := by rfl
@[simp] theorem srCoordPt_one (t r φ z : ℝ) : srCoordPt t r φ z 1 = r := by rfl
@[simp] theorem srCoordPt_two (t r φ z : ℝ) : srCoordPt t r φ z 2 = φ := by rfl
@[simp] theorem srCoordPt_three (t r φ z : ℝ) : srCoordPt t r φ z 3 = z := by rfl
@[simp] theorem srCoordPt_eta (x : Fin 4 → ℝ) :
    srCoordPt (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

/-- Regular radial spacetime coordinate domain `{x : Fin 4 → ℝ | 0 < x 1}`. -/
def srChart : Set (Fin 4 → ℝ) := {x | 0 < x 1}

theorem srChart_def : srChart = {x : Fin 4 → ℝ | 0 < x 1} := by rfl
@[simp] theorem mem_srChart_iff {x : Fin 4 → ℝ} : x ∈ srChart ↔ 0 < x 1 := Iff.rfl

theorem mem_srChart_mk {t r φ z : ℝ} : srCoordPt t r φ z ∈ srChart ↔ 0 < r := by simp

theorem isOpen_srChart : IsOpen srChart :=
  isOpen_Ioi.preimage (continuous_apply 1)

theorem convex_srChart : Convex ℝ srChart :=
  fun _ hx _ hy _ _ ha hb hab ↦ convex_Ioi (0 : ℝ) hx hy ha hb hab

theorem isConnected_srChart : IsConnected srChart :=
  ⟨⟨srCoordPt 0 1 0 0, by simp⟩, convex_srChart.isPreconnected⟩

/-- Open submanifold `srOpen : Opens (Fin 4 → ℝ)` corresponding to `r > 0`. -/
def srOpen : Opens (Fin 4 → ℝ) := ⟨srChart, isOpen_srChart⟩

theorem srOpen_coe : (srOpen : Set (Fin 4 → ℝ)) = srChart := by rfl
@[simp] theorem mem_srOpen_iff {x : Fin 4 → ℝ} : x ∈ srOpen ↔ 0 < x 1 := Iff.rfl

private instance instPreconnectedSpaceSrOpen : PreconnectedSpace srOpen :=
  Subtype.preconnectedSpace convex_srChart.isPreconnected

/-- Canonical basepoint `(0, 1, 0, 0)` in `srOpen`. -/
def srBasePt : srOpen := ⟨srCoordPt 0 1 0 0, by simp⟩

theorem srBasePt_one : (srBasePt : Fin 4 → ℝ) 1 = 1 := by rfl

/-- Background Eq. (1) cross-term as literally written in `main.tex`: `sinh(μ r) / μ²`. -/
def godelCrossLiteral (μ r : ℝ) : ℝ := Real.sinh (μ * r) / μ ^ 2

theorem godelCrossLiteral_def (μ r : ℝ) :
    godelCrossLiteral μ r = Real.sinh (μ * r) / μ ^ 2 := by rfl

/-- Repaired Rebouças–Tiomno cross-term `sinh(μ r)² / μ²`. -/
def godelCrossRepaired (μ r : ℝ) : ℝ := Real.sinh (μ * r) ^ 2 / μ ^ 2

/-- Repaired Rebouças–Tiomno angular metric coefficient `sinh(2 μ r)² / (4 μ²)`. -/
def godelAngCoeff (μ r : ℝ) : ℝ := Real.sinh (2 * μ * r) ^ 2 / (4 * μ ^ 2)

theorem godelCrossRepaired_def (μ r : ℝ) :
    godelCrossRepaired μ r = Real.sinh (μ * r) ^ 2 / μ ^ 2 := by rfl

theorem godelAngCoeff_def (μ r : ℝ) :
    godelAngCoeff μ r = Real.sinh (2 * μ * r) ^ 2 / (4 * μ ^ 2) := by rfl

private theorem tendsto_sinh_mul_div (r : ℝ) :
    Tendsto (fun μ : ℝ ↦ Real.sinh (μ * r) / μ) (𝓝[≠] 0) (𝓝 r) := by
  have hderiv : HasDerivAt (fun μ : ℝ ↦ Real.sinh (μ * r)) r 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const r).sinh
    refine h.congr_deriv ?_
    simp
  have hslope := hderiv.tendsto_slope_zero
  simp only [zero_mul, Real.sinh_zero, sub_zero] at hslope
  refine hslope.congr' (Eventually.of_forall fun μ ↦ ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

/-- The literal Eq. (1) cross-term `sinh(μ r) / μ²` blows up at `r = 1` as `μ → 0⁺`
(erratum note: missing square on `sinh(μ r)`). -/
theorem tendsto_godelCrossLiteral_atTop_nhdsWithin_Ioi :
    Tendsto (fun μ : ℝ ↦ godelCrossLiteral μ 1) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun μ : ℝ ↦ Real.sinh (μ * 1) / μ) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_sinh_mul_div 1).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have h2 : Tendsto (fun μ : ℝ ↦ μ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hmul := h1.pos_mul_atTop zero_lt_one h2
  refine hmul.congr' (Eventually.of_forall fun μ ↦ ?_)
  simp [godelCrossLiteral_def, sq, div_eq_mul_inv, mul_assoc]

/-- The repaired Rebouças–Tiomno coefficients both converge to `r²` as `μ → 0`. -/
theorem tendsto_godelCrossRepaired_and_angCoeff (r : ℝ) :
    Tendsto (fun μ : ℝ ↦ godelCrossRepaired μ r) (𝓝[≠] 0) (𝓝 (r ^ 2)) ∧
      Tendsto (fun μ : ℝ ↦ godelAngCoeff μ r) (𝓝[≠] 0) (𝓝 (r ^ 2)) := by
  have h1 := tendsto_sinh_mul_div r
  have h2 : Tendsto (fun μ : ℝ ↦ Real.sinh (2 * μ * r) / (2 * μ)) (𝓝[≠] 0) (𝓝 r) := by
    have hcomp : Tendsto (fun μ : ℝ ↦ (2 : ℝ) * μ) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.mul continuous_id).continuousAt.mono_left
        nhdsWithin_le_nhds |>.trans (by simp),
        eventually_nhdsWithin_of_forall fun μ hμ ↦ mul_ne_zero two_ne_zero hμ⟩
    have ht := h1.comp hcomp
    refine ht.congr (fun μ ↦ ?_)
    simp [Function.comp_apply, mul_assoc]
  refine ⟨?_, ?_⟩
  · refine (h1.pow 2).congr (fun μ ↦ ?_)
    simp [godelCrossRepaired_def, div_pow]
  · refine (h2.pow 2).congr (fun μ ↦ ?_)
    rw [godelAngCoeff_def, div_pow, show (2 * μ) ^ 2 = 4 * μ ^ 2 by ring]

/-! ### 2. Som–Raychaudhuri Cosmic String Metric (Eqs. (2)–(3)) -/

/-- Covariant metric tensor `g_{μν}` of the Som–Raychaudhuri spacetime in `(t, r, φ, z)`
coordinates (`Eq. \eqref{g metric0}`). -/
def srMetric (α Ω : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-1, 0, -(α * Ω * (x 1) ^ 2), 0],
      ![0, 1, 0, 0],
      ![-(α * Ω * (x 1) ^ 2), 0, α ^ 2 * (x 1) ^ 2 * (1 - Ω ^ 2 * (x 1) ^ 2), 0],
      ![0, 0, 0, 1]]

theorem srMetric_def (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srMetric α Ω x = Matrix.of
      ![![-1, 0, -(α * Ω * (x 1) ^ 2), 0],
        ![0, 1, 0, 0],
        ![-(α * Ω * (x 1) ^ 2), 0, α ^ 2 * (x 1) ^ 2 * (1 - Ω ^ 2 * (x 1) ^ 2), 0],
        ![0, 0, 0, 1]] := by rfl

@[simp] theorem srMetric_00 (α Ω : ℝ) (x : Fin 4 → ℝ) : srMetric α Ω x 0 0 = -1 := by rfl
@[simp] theorem srMetric_02 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srMetric α Ω x 0 2 = -(α * Ω * (x 1) ^ 2) := by rfl
@[simp] theorem srMetric_11 (α Ω : ℝ) (x : Fin 4 → ℝ) : srMetric α Ω x 1 1 = 1 := by rfl
@[simp] theorem srMetric_20 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srMetric α Ω x 2 0 = -(α * Ω * (x 1) ^ 2) := by rfl
@[simp] theorem srMetric_22 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srMetric α Ω x 2 2 = α ^ 2 * (x 1) ^ 2 * (1 - Ω ^ 2 * (x 1) ^ 2) := by rfl
@[simp] theorem srMetric_33 (α Ω : ℝ) (x : Fin 4 → ℝ) : srMetric α Ω x 3 3 = 1 := by rfl

theorem isSymm_srMetric (α Ω : ℝ) (x : Fin 4 → ℝ) : (srMetric α Ω x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Contravariant inverse metric tensor `g^{μν}` of the Som–Raychaudhuri spacetime
(`Eq. \eqref{g metric0}`). -/
def srInvMetric (α Ω : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![Ω ^ 2 * (x 1) ^ 2 - 1, 0, -(Ω / α), 0],
      ![0, 1, 0, 0],
      ![-(Ω / α), 0, 1 / (α ^ 2 * (x 1) ^ 2), 0],
      ![0, 0, 0, 1]]

theorem srInvMetric_def (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srInvMetric α Ω x = Matrix.of
      ![![Ω ^ 2 * (x 1) ^ 2 - 1, 0, -(Ω / α), 0],
        ![0, 1, 0, 0],
        ![-(Ω / α), 0, 1 / (α ^ 2 * (x 1) ^ 2), 0],
        ![0, 0, 0, 1]] := by rfl

@[simp] theorem srInvMetric_00 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srInvMetric α Ω x 0 0 = Ω ^ 2 * (x 1) ^ 2 - 1 := by rfl
@[simp] theorem srInvMetric_02 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srInvMetric α Ω x 0 2 = -(Ω / α) := by rfl
@[simp] theorem srInvMetric_11 (α Ω : ℝ) (x : Fin 4 → ℝ) : srInvMetric α Ω x 1 1 = 1 := by rfl
@[simp] theorem srInvMetric_20 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srInvMetric α Ω x 2 0 = -(Ω / α) := by rfl
@[simp] theorem srInvMetric_22 (α Ω : ℝ) (x : Fin 4 → ℝ) :
    srInvMetric α Ω x 2 2 = 1 / (α ^ 2 * (x 1) ^ 2) := by rfl
@[simp] theorem srInvMetric_33 (α Ω : ℝ) (x : Fin 4 → ℝ) : srInvMetric α Ω x 3 3 = 1 := by rfl

theorem isSymm_srInvMetric (α Ω : ℝ) (x : Fin 4 → ℝ) : (srInvMetric α Ω x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact determinant `det(g) = -α^2 r^2` (`Eq. \eqref{g metric0}`). -/
theorem det_srMetric (α Ω : ℝ) (x : Fin 4 → ℝ) :
    (srMetric α Ω x).det = -(α ^ 2 * (x 1) ^ 2) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, srMetric_def, Matrix.of_apply, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring

theorem det_srMetric_ne_zero {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) :
    (srMetric α Ω x).det ≠ 0 := by
  rw [det_srMetric]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hx))

/-- Right-inverse identity `g * g⁻¹ = I` for `α ≠ 0` and `r ≠ 0`. -/
theorem srMetric_mul_srInvMetric {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) :
    srMetric α Ω x * srInvMetric α Ω x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, srMetric_def, srInvMetric_def] <;>
    field_simp [hα, hx] <;> ring

/-- Left-inverse identity `g⁻¹ * g = I` for `α ≠ 0` and `r ≠ 0`. -/
theorem srInvMetric_mul_srMetric {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) :
    srInvMetric α Ω x * srMetric α Ω x = 1 := by
  have h := congrArg Matrix.transpose (srMetric_mul_srInvMetric hα Ω hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_srInvMetric α Ω x).eq,
    (isSymm_srMetric α Ω x).eq] at h

/-- Bilinear pairing `v ⬝ᵥ (srMetric α Ω x *ᵥ w)`. -/
def srBilin (α Ω : ℝ) (x v w : Fin 4 → ℝ) : ℝ := v ⬝ᵥ (srMetric α Ω x *ᵥ w)

theorem srBilin_def (α Ω : ℝ) (x v w : Fin 4 → ℝ) :
    srBilin α Ω x v w = v ⬝ᵥ (srMetric α Ω x *ᵥ w) := by rfl

/-- Line-element form `ds² = -(dt + α Ω r² dφ)² + α² r² dφ² + dr² + dz²` (`Eq. \eqref{Som metric}`).
-/
theorem srBilin_eq_lineElement (α Ω : ℝ) (x v w : Fin 4 → ℝ) :
    srBilin α Ω x v w =
      -(v 0 + α * Ω * (x 1) ^ 2 * v 2) * (w 0 + α * Ω * (x 1) ^ 2 * w 2) +
        α ^ 2 * (x 1) ^ 2 * (v 2 * w 2) + v 1 * w 1 + v 3 * w 3 := by
  simp only [srBilin_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four, srMetric_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem srBilin_comm (α Ω : ℝ) (x v w : Fin 4 → ℝ) :
    srBilin α Ω x v w = srBilin α Ω x w v := by
  rw [srBilin_eq_lineElement, srBilin_eq_lineElement]; ring

/-- In the noncausal region `1 < Ω² r²`, the azimuthal coordinate direction `∂_φ = ![0, 0, 1, 0]`
is strictly timelike (`g(∂_φ, ∂_φ) < 0`), witnessing closed timelike circles. -/
theorem srBilin_phi_lt_zero_of_one_lt {α Ω : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (hΩ : 1 < Ω ^ 2 * (x 1) ^ 2) :
    srBilin α Ω x ![0, 0, 1, 0] ![0, 0, 1, 0] < 0 := by
  rw [srBilin_eq_lineElement]
  have hpos : 0 < α ^ 2 * (x 1) ^ 2 := mul_pos (sq_pos_of_ne_zero hα) (sq_pos_of_ne_zero hr)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

/-- Explicit orthonormal Lorentz frame `(e₀, e₁, e₂, e₃)` with `g(eᵢ, eⱼ) = diag(-1, 1, 1, 1)`
at any point with `α ≠ 0` and `x 1 ≠ 0`. -/
def srLorentzFrame (α Ω : ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![-(Ω * x 1), 0, 1 / (α * x 1), 0]
  | 3 => ![0, 0, 0, 1]

theorem srBilin_srLorentzFrame {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (i j : Fin 4) :
    srBilin α Ω x (srLorentzFrame α Ω x i) (srLorentzFrame α Ω x j) =
      Matrix.diagonal ![-1, 1, 1, 1] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [srBilin_eq_lineElement, srLorentzFrame, Matrix.diagonal] <;>
    field_simp [hα, hr] <;> ring

/-! ### 3. Smooth Lorentzian Manifold Realization -/

private def srBilinCLM (α Ω : ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) -
    (α * Ω * (x 1) ^ 2) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) +
    (α ^ 2 * (x 1) ^ 2 * (1 - Ω ^ 2 * (x 1) ^ 2)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)

private theorem srBilinCLM_apply (α Ω : ℝ) (x v w : Fin 4 → ℝ) :
    srBilinCLM α Ω x v w = srBilin α Ω x v w := by
  rw [srBilin_eq_lineElement]
  simp only [srBilinCLM, add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private def ambientBilinOfModel
    (b : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace x).symm.arrowCongr
    ((NormedSpace.fromTangentSpace x).symm.arrowCongr (.refl ℝ ℝ)) (b x)

private theorem ambientBilinOfModel_apply
    (b : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) (x : Fin 4 → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    ambientBilinOfModel b x v w =
      b x (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  simp [ambientBilinOfModel, ContinuousLinearEquiv.arrowCongr_apply]

private theorem contMDiffAt_ambient_of_contMDiffAt
    {b : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (hb : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) ∞ b x) :
    ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun y : Fin 4 → ℝ ↦
        TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) y
          (ambientBilinOfModel b y)) x := by
  rw [contMDiffAt_section_iff]
  refine hb.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
    (fun z : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ) x) ⟨y, ambientBilinOfModel b y⟩).2 v w =
    b y v w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, ambientBilinOfModel_apply]
  have hsymm (u : Fin 4 → ℝ) :
      NormedSpace.fromTangentSpace y
        ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symm y u) = u := by
    have h := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symm_apply_apply_mk
      (b := y) (by simp) ((NormedSpace.fromTangentSpace y).symm u)
    rw [trivializationAt_model_space_apply] at h
    exact (congrArg (NormedSpace.fromTangentSpace y) h).trans
      (NormedSpace.fromTangentSpace_symm_apply y u)
  rw [hsymm v, hsymm w]

private theorem contMDiffAt_srBilinCLM (α Ω : ℝ) (x : Fin 4 → ℝ) :
    ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) ∞
      (srBilinCLM α Ω) x := by
  have hx1 : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.of_le le_top)
  have hc1 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun y : Fin 4 → ℝ ↦ α * Ω * (y 1) ^ 2) x :=
    ((contDiff_const (c := α * Ω)).mul (hx1.pow 2)).contDiffAt.contMDiffAt
  have hc2 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun y : Fin 4 → ℝ ↦ α ^ 2 * (y 1) ^ 2 * (1 - Ω ^ 2 * (y 1) ^ 2)) x :=
    (((contDiff_const (c := α ^ 2)).mul (hx1.pow 2)).mul
      ((contDiff_const (c := (1 : ℝ))).sub
        ((contDiff_const (c := Ω ^ 2)).mul (hx1.pow 2)))).contDiffAt.contMDiffAt
  exact ((((contMDiffAt_const.neg.sub (hc1.smul contMDiffAt_const)).add
    contMDiffAt_const).add (hc2.smul contMDiffAt_const)).add contMDiffAt_const)

/-- The Som–Raychaudhuri metric realized as a smooth `TauCeti.Manifold.ContMDiffNondegenerateMetric`
on `srOpen = {x : Fin 4 → ℝ | 0 < x 1}` for any `α ≠ 0`. -/
def srContMetric (α Ω : ℝ) (hα : α ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := srOpen) where
  toContMDiffSection :=
    { toFun := restrictOpenTangentSpaceBilinear (ambientBilinOfModel (srBilinCLM α Ω)) srOpen
      contMDiff_toFun := fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiffAt_ambient_of_contMDiffAt (contMDiffAt_srBilinCLM α Ω x.1)) }
  symm x := ⟨fun v w ↦ by
    change restrictOpenTangentSpaceBilinear (ambientBilinOfModel (srBilinCLM α Ω)) srOpen x v w =
      restrictOpenTangentSpaceBilinear (ambientBilinOfModel (srBilinCLM α Ω)) srOpen x w v
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply,
      ambientBilinOfModel_apply, ambientBilinOfModel_apply, srBilinCLM_apply, srBilinCLM_apply]
    exact srBilin_comm α Ω x.1 _ _⟩
  nondegenerate x := by
    have hx : x.1 1 ≠ 0 := ne_of_gt x.2
    have hnd : ∀ u : Fin 4 → ℝ, (∀ w : Fin 4 → ℝ, srBilin α Ω x.1 u w = 0) → u = 0 := by
      intro u hu
      have hmul : srMetric α Ω x.1 *ᵥ u = 0 := by
        ext i; have hi := hu (Pi.single i 1); rw [srBilin_comm] at hi
        simpa [srBilin_def, dotProduct_single] using hi
      have h1 : srInvMetric α Ω x.1 *ᵥ (srMetric α Ω x.1 *ᵥ u) = 0 := by simp [hmul]
      rwa [Matrix.mulVec_mulVec, srInvMetric_mul_srMetric hα Ω hx, Matrix.one_mulVec] at h1
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).injective
      apply (NormedSpace.fromTangentSpace x.1).injective
      rw [map_zero, map_zero]
      refine hnd _ fun w ↦ ?_
      have h : restrictOpenTangentSpaceBilinear (ambientBilinOfModel (srBilinCLM α Ω))
          srOpen x v ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
            ((NormedSpace.fromTangentSpace x.1).symm w)) = 0 :=
        hv ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
          ((NormedSpace.fromTangentSpace x.1).symm w))
      rw [restrictOpenTangentSpaceBilinear_apply, ambientBilinOfModel_apply, srBilinCLM_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
      exact h
    · apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).injective
      apply (NormedSpace.fromTangentSpace x.1).injective
      rw [map_zero, map_zero]
      refine hnd _ fun w ↦ ?_
      rw [srBilin_comm]
      have h : restrictOpenTangentSpaceBilinear (ambientBilinOfModel (srBilinCLM α Ω))
          srOpen x ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
            ((NormedSpace.fromTangentSpace x.1).symm w)) v = 0 :=
        hv ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
          ((NormedSpace.fromTangentSpace x.1).symm w))
      rw [restrictOpenTangentSpaceBilinear_apply, ambientBilinOfModel_apply, srBilinCLM_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
      exact h

@[simp] theorem srContMetric_apply (α Ω : ℝ) (hα : α ≠ 0) (x : srOpen)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    srContMetric α Ω hα x v w =
      srBilin α Ω x.1
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v))
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w)) := by
  change restrictOpenTangentSpaceBilinear (ambientBilinOfModel (srBilinCLM α Ω)) srOpen x v w = _
  rw [restrictOpenTangentSpaceBilinear_apply, ambientBilinOfModel_apply, srBilinCLM_apply]

/-- Helper: any 4D bilinear metric with orthonormal frame `e` of signature `(-1, 1, 1, 1)` on
`ℝ × ℝ × ℝ × ℝ` has `QuadraticForm` signature `(3, 1)`. -/
private theorem signature_eq_three_one_of_frame
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := srOpen)}
    {x₀ : srOpen} {e : Fin 4 → Fin 4 → ℝ}
    (he : ∀ i j : Fin 4,
      g x₀ ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm
          ((NormedSpace.fromTangentSpace x₀.1).symm (e i)))
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm
          ((NormedSpace.fromTangentSpace x₀.1).symm (e j))) =
        Matrix.diagonal ![-1, 1, 1, 1] i j) :
    g.signature x₀ = (3, 1) := by
  let eqv := (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀).trans
    (NormedSpace.fromTangentSpace x₀.1)
  let u : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ := fun i ↦ eqv.symm (e i)
  have hu : ∀ i j : Fin 4, g x₀ (u i) (u j) = Matrix.diagonal ![-1, 1, 1, 1] i j := he
  let ψ : ((ℝ × ℝ × ℝ) × ℝ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ :=
    { toFun := fun p ↦ p.2 • u 0 + p.1.1 • u 1 + p.1.2.1 • u 2 + p.1.2.2 • u 3
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
          smul_eq_mul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hpair (i : Fin 4) : g x₀ (ψ p) (u i) = 0 := by rw [hp, map_zero]; rfl
    have h0 : -p.2 = 0 := by
      have hi := hpair 0
      simpa [ψ, map_add, map_smul, hu, Matrix.diagonal_apply] using hi
    have h1 : p.1.1 = 0 := by
      have hi := hpair 1
      simpa [ψ, map_add, map_smul, hu, Matrix.diagonal_apply] using hi
    have h2 : p.1.2.1 = 0 := by
      have hi := hpair 2
      simpa [ψ, map_add, map_smul, hu, Matrix.diagonal_apply] using hi
    have h3 : p.1.2.2 = 0 := by
      have hi := hpair 3
      simpa [ψ, map_add, map_smul, hu, Matrix.diagonal_apply] using hi
    exact Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) (neg_eq_zero.mp h0)
  have hdim : Module.finrank ℝ ((ℝ × ℝ × ℝ) × ℝ) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀) := by
    have h1 : Module.finrank ℝ ((ℝ × ℝ × ℝ) × ℝ) = 4 := by
      simp [Module.finrank_prod, Module.finrank_self]
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀) = 4 := by
      rw [eqv.toLinearEquiv.finrank_eq]
      simp
    rw [h1, h2]
  let Φ : ((ℝ × ℝ × ℝ) × ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ :=
    LinearEquiv.ofBijective ψ
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hψ_inj⟩
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ × ℝ) × ℝ) :=
    ((QuadraticMap.sq (R := ℝ)).prod ((QuadraticMap.sq (R := ℝ)).prod
      (QuadraticMap.sq (R := ℝ)))).prod (-(QuadraticMap.sq (R := ℝ)))
  let iso : Q₀.IsometryEquiv (g x₀).toBilinForm.toQuadraticMap :=
    { toLinearEquiv := Φ
      map_app' := fun p ↦ by
        change g x₀ (ψ p) (ψ p) = Q₀ p
        dsimp only [ψ]
        simp only [Q₀, QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply,
          LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          hu, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
          zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨iso.symm⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨iso.symm⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-- The Som–Raychaudhuri metric is a smooth `(3, 1)` Lorentzian metric on `srOpen` for all
`α ≠ 0` and `Ω : ℝ`. -/
theorem isLorentzianMetric_srContMetric (α Ω : ℝ) (hα : α ≠ 0) :
    IsLorentzianMetric 3 (srContMetric α Ω hα) := by
  refine isLorentzianMetric_of_signature_eq (x₀ := srBasePt) ?_
  refine signature_eq_three_one_of_frame (e := srLorentzFrame α Ω srBasePt.1) fun i j ↦ ?_
  rw [srContMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact srBilin_srLorentzFrame hα Ω (by simp [srBasePt]) i j

/-! ### 4. Pseudo-Gödel SR-Type Metric and Pullback Transformation (Section 3) -/

/-- Covariant metric tensor `\tilde g_{μν}` of the pseudo-Gödel SR-type spacetime
(`Eqs. \eqref{pseudo Godel metric}`, `\eqref{g metric1}`). -/
def pseudoSrMetric (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-1, 0, -(α * Ω * g (x 1)), 0],
      ![0, f (x 1), 0, 0],
      ![-(α * Ω * g (x 1)), 0, α ^ 2 * g (x 1) * (1 - Ω ^ 2 * g (x 1)), 0],
      ![0, 0, 0, 1]]

theorem pseudoSrMetric_def (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x = Matrix.of
      ![![-1, 0, -(α * Ω * g (x 1)), 0],
        ![0, f (x 1), 0, 0],
        ![-(α * Ω * g (x 1)), 0, α ^ 2 * g (x 1) * (1 - Ω ^ 2 * g (x 1)), 0],
        ![0, 0, 0, 1]] := by rfl

@[simp] theorem pseudoSrMetric_00 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x 0 0 = -1 := by rfl
@[simp] theorem pseudoSrMetric_02 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x 0 2 = -(α * Ω * g (x 1)) := by rfl
@[simp] theorem pseudoSrMetric_11 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x 1 1 = f (x 1) := by rfl
@[simp] theorem pseudoSrMetric_20 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x 2 0 = -(α * Ω * g (x 1)) := by rfl
@[simp] theorem pseudoSrMetric_22 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x 2 2 = α ^ 2 * g (x 1) * (1 - Ω ^ 2 * g (x 1)) := by rfl
@[simp] theorem pseudoSrMetric_33 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω f g x 3 3 = 1 := by rfl

theorem isSymm_pseudoSrMetric (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (pseudoSrMetric α Ω f g x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Collapse to `srMetric` when `f(r) = 1` and `g(r) = r²` (`Section 3`, lines 389–392). -/
theorem pseudoSrMetric_collapse (α Ω : ℝ) (x : Fin 4 → ℝ) :
    pseudoSrMetric α Ω (fun _ ↦ 1) (fun r ↦ r ^ 2) x = srMetric α Ω x := by rfl

/-- Contravariant inverse metric tensor `\tilde g^{μν}` (`Eq. \eqref{g metric1}`). -/
def pseudoSrInvMetric (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![Ω ^ 2 * g (x 1) - 1, 0, -(Ω / α), 0],
      ![0, 1 / f (x 1), 0, 0],
      ![-(Ω / α), 0, 1 / (α ^ 2 * g (x 1)), 0],
      ![0, 0, 0, 1]]

theorem pseudoSrInvMetric_def (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x = Matrix.of
      ![![Ω ^ 2 * g (x 1) - 1, 0, -(Ω / α), 0],
        ![0, 1 / f (x 1), 0, 0],
        ![-(Ω / α), 0, 1 / (α ^ 2 * g (x 1)), 0],
        ![0, 0, 0, 1]] := by rfl

@[simp] theorem pseudoSrInvMetric_00 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x 0 0 = Ω ^ 2 * g (x 1) - 1 := by rfl
@[simp] theorem pseudoSrInvMetric_02 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x 0 2 = -(Ω / α) := by rfl
@[simp] theorem pseudoSrInvMetric_11 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x 1 1 = 1 / f (x 1) := by rfl
@[simp] theorem pseudoSrInvMetric_20 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x 2 0 = -(Ω / α) := by rfl
@[simp] theorem pseudoSrInvMetric_22 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x 2 2 = 1 / (α ^ 2 * g (x 1)) := by rfl
@[simp] theorem pseudoSrInvMetric_33 (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pseudoSrInvMetric α Ω f g x 3 3 = 1 := by rfl

theorem isSymm_pseudoSrInvMetric (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (pseudoSrInvMetric α Ω f g x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact determinant `det(\tilde g) = -α^2 f(r) g(r)` (`Section 3`, line 358). -/
theorem det_pseudoSrMetric (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (pseudoSrMetric α Ω f g x).det = -(α ^ 2 * f (x 1) * g (x 1)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, pseudoSrMetric_def, Matrix.of_apply, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring

theorem pseudoSrMetric_mul_pseudoSrInvMetric {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {f g : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hf : f (x 1) ≠ 0) (hg : g (x 1) ≠ 0) :
    pseudoSrMetric α Ω f g x * pseudoSrInvMetric α Ω f g x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, pseudoSrMetric_def, pseudoSrInvMetric_def] <;>
    field_simp [hα, hf, hg] <;> ring

theorem pseudoSrInvMetric_mul_pseudoSrMetric {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {f g : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hf : f (x 1) ≠ 0) (hg : g (x 1) ≠ 0) :
    pseudoSrInvMetric α Ω f g x * pseudoSrMetric α Ω f g x = 1 := by
  have h := congrArg Matrix.transpose (pseudoSrMetric_mul_pseudoSrInvMetric hα Ω hf hg)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_pseudoSrInvMetric α Ω f g x).eq,
    (isSymm_pseudoSrMetric α Ω f g x).eq] at h

/-- Bilinear pairing `v ⬝ᵥ (pseudoSrMetric α Ω f g x *ᵥ w)`. -/
def pseudoSrBilin (α Ω : ℝ) (f g : ℝ → ℝ) (x v w : Fin 4 → ℝ) : ℝ :=
  v ⬝ᵥ (pseudoSrMetric α Ω f g x *ᵥ w)

theorem pseudoSrBilin_def (α Ω : ℝ) (f g : ℝ → ℝ) (x v w : Fin 4 → ℝ) :
    pseudoSrBilin α Ω f g x v w = v ⬝ᵥ (pseudoSrMetric α Ω f g x *ᵥ w) := by rfl

theorem pseudoSrBilin_eq_lineElement (α Ω : ℝ) (f g : ℝ → ℝ) (x v w : Fin 4 → ℝ) :
    pseudoSrBilin α Ω f g x v w =
      -(v 0 + α * Ω * g (x 1) * v 2) * (w 0 + α * Ω * g (x 1) * w 2) +
        α ^ 2 * g (x 1) * (v 2 * w 2) + f (x 1) * (v 1 * w 1) + v 3 * w 3 := by
  simp only [pseudoSrBilin_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four, pseudoSrMetric_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem pseudoSrBilin_comm (α Ω : ℝ) (f g : ℝ → ℝ) (x v w : Fin 4 → ℝ) :
    pseudoSrBilin α Ω f g x v w = pseudoSrBilin α Ω f g x w v := by
  rw [pseudoSrBilin_eq_lineElement, pseudoSrBilin_eq_lineElement]; ring

/-- Orthonormal Lorentz frame for `pseudoSrMetric` where `α ≠ 0`, `f(r) > 0`, `g(r) > 0`. -/
def pseudoSrLorentzFrame (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1 / Real.sqrt (f (x 1)), 0, 0]
  | 2 => ![-(Ω * Real.sqrt (g (x 1))), 0, 1 / (α * Real.sqrt (g (x 1))), 0]
  | 3 => ![0, 0, 0, 1]

theorem pseudoSrBilin_pseudoSrLorentzFrame {α : ℝ} (hα : α ≠ 0) (Ω : ℝ) {f g : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hf : 0 < f (x 1)) (hg : 0 < g (x 1)) (i j : Fin 4) :
    pseudoSrBilin α Ω f g x (pseudoSrLorentzFrame α Ω f g x i)
      (pseudoSrLorentzFrame α Ω f g x j) = Matrix.diagonal ![-1, 1, 1, 1] i j := by
  have hsf : Real.sqrt (f (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
  have hsg : Real.sqrt (g (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  have hsf2 : Real.sqrt (f (x 1)) ^ 2 = f (x 1) := Real.sq_sqrt hf.le
  have hsg2 : Real.sqrt (g (x 1)) ^ 2 = g (x 1) := Real.sq_sqrt hg.le
  fin_cases i <;> fin_cases j <;>
    simp [pseudoSrBilin_eq_lineElement, pseudoSrLorentzFrame, Matrix.diagonal] <;>
    field_simp [hα, hsf, hsg] <;> simp only [hsf2, hsg2] <;> ring

private def pseudoSrBilinCLM (α Ω : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) -
    (α * Ω * g (x 1)) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)) +
    (f (x 1)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) +
    (α ^ 2 * g (x 1) * (1 - Ω ^ 2 * g (x 1))) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)

private theorem pseudoSrBilinCLM_apply (α Ω : ℝ) (f g : ℝ → ℝ) (x v w : Fin 4 → ℝ) :
    pseudoSrBilinCLM α Ω f g x v w = pseudoSrBilin α Ω f g x v w := by
  rw [pseudoSrBilin_eq_lineElement]
  simp only [pseudoSrBilinCLM, add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem contMDiffAt_pseudoSrBilinCLM (α Ω : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {x : Fin 4 → ℝ}
    (hx : x ∈ srChart) :
    ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) ∞
      (pseudoSrBilinCLM α Ω f g) x := by
  have hx1_diff : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.of_le
      le_top).contDiffAt
  have hf_at : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ f (y 1)) x :=
    (hf.contDiffAt (Ioi_mem_nhds hx)).comp x hx1_diff
  have hg_at : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ g (y 1)) x :=
    (hg.contDiffAt (Ioi_mem_nhds hx)).comp x hx1_diff
  have hc1 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun y : Fin 4 → ℝ ↦ α * Ω * g (y 1)) x :=
    ((contDiffAt_const (c := α * Ω)).mul hg_at).contMDiffAt
  have hc2 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun y : Fin 4 → ℝ ↦ α ^ 2 * g (y 1) * (1 - Ω ^ 2 * g (y 1))) x :=
    (((contDiffAt_const (c := α ^ 2)).mul hg_at).mul
      ((contDiffAt_const (c := (1 : ℝ))).sub
        ((contDiffAt_const (c := Ω ^ 2)).mul hg_at))).contMDiffAt
  exact ((((contMDiffAt_const.neg.sub (hc1.smul contMDiffAt_const)).add
    (hf_at.contMDiffAt.smul contMDiffAt_const)).add
    (hc2.smul contMDiffAt_const)).add contMDiffAt_const)

/-- Smooth `ContMDiffNondegenerateMetric` realization of `pseudoSrMetric` on `srOpen` when `f, g`
are smooth and positive on `(0, ∞)` and `α ≠ 0`. -/
def pseudoSrContMetric (α Ω : ℝ) (hα : α ≠ 0) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hf_pos : ∀ r > 0, 0 < f r) (hg_pos : ∀ r > 0, 0 < g r) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := srOpen) where
  toContMDiffSection :=
    { toFun := restrictOpenTangentSpaceBilinear (ambientBilinOfModel (pseudoSrBilinCLM α Ω f g))
        srOpen
      contMDiff_toFun := fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiffAt_ambient_of_contMDiffAt (contMDiffAt_pseudoSrBilinCLM α Ω hf hg x.2)) }
  symm x := ⟨fun v w ↦ by
    change restrictOpenTangentSpaceBilinear (ambientBilinOfModel (pseudoSrBilinCLM α Ω f g))
      srOpen x v w = restrictOpenTangentSpaceBilinear
        (ambientBilinOfModel (pseudoSrBilinCLM α Ω f g)) srOpen x w v
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply,
      ambientBilinOfModel_apply, ambientBilinOfModel_apply,
      pseudoSrBilinCLM_apply, pseudoSrBilinCLM_apply]
    exact pseudoSrBilin_comm α Ω f g x.1 _ _⟩
  nondegenerate x := by
    have hfne : f (x.1 1) ≠ 0 := (hf_pos _ x.2).ne'
    have hgne : g (x.1 1) ≠ 0 := (hg_pos _ x.2).ne'
    have hnd : ∀ u : Fin 4 → ℝ, (∀ w : Fin 4 → ℝ, pseudoSrBilin α Ω f g x.1 u w = 0) → u = 0 := by
      intro u hu
      have hmul : pseudoSrMetric α Ω f g x.1 *ᵥ u = 0 := by
        ext i; have hi := hu (Pi.single i 1); rw [pseudoSrBilin_comm] at hi
        simpa [pseudoSrBilin_def, dotProduct_single] using hi
      have h1 : pseudoSrInvMetric α Ω f g x.1 *ᵥ (pseudoSrMetric α Ω f g x.1 *ᵥ u) = 0 := by
        simp [hmul]
      rwa [Matrix.mulVec_mulVec, pseudoSrInvMetric_mul_pseudoSrMetric hα Ω hfne hgne,
        Matrix.one_mulVec] at h1
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).injective
      apply (NormedSpace.fromTangentSpace x.1).injective
      rw [map_zero, map_zero]
      refine hnd _ fun w ↦ ?_
      have h : restrictOpenTangentSpaceBilinear (ambientBilinOfModel (pseudoSrBilinCLM α Ω f g))
          srOpen x v ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
            ((NormedSpace.fromTangentSpace x.1).symm w)) = 0 :=
        hv ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
          ((NormedSpace.fromTangentSpace x.1).symm w))
      rw [restrictOpenTangentSpaceBilinear_apply, ambientBilinOfModel_apply,
        pseudoSrBilinCLM_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply] at h
      exact h
    · apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).injective
      apply (NormedSpace.fromTangentSpace x.1).injective
      rw [map_zero, map_zero]
      refine hnd _ fun w ↦ ?_
      rw [pseudoSrBilin_comm]
      have h : restrictOpenTangentSpaceBilinear (ambientBilinOfModel (pseudoSrBilinCLM α Ω f g))
          srOpen x ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
            ((NormedSpace.fromTangentSpace x.1).symm w)) v = 0 :=
        hv ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
          ((NormedSpace.fromTangentSpace x.1).symm w))
      rw [restrictOpenTangentSpaceBilinear_apply, ambientBilinOfModel_apply,
        pseudoSrBilinCLM_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply] at h
      exact h

@[simp] theorem pseudoSrContMetric_apply (α Ω : ℝ) (hα : α ≠ 0) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hf_pos : ∀ r > 0, 0 < f r) (hg_pos : ∀ r > 0, 0 < g r)
    (x : srOpen) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    pseudoSrContMetric α Ω hα hf hg hf_pos hg_pos x v w =
      pseudoSrBilin α Ω f g x.1
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v))
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w)) := by
  change restrictOpenTangentSpaceBilinear (ambientBilinOfModel (pseudoSrBilinCLM α Ω f g))
    srOpen x v w = _
  rw [restrictOpenTangentSpaceBilinear_apply, ambientBilinOfModel_apply, pseudoSrBilinCLM_apply]

/-- Every smooth positive `pseudoSrContMetric` is a `(3, 1)` Lorentzian metric on `srOpen`. -/
theorem isLorentzianMetric_pseudoSrContMetric (α Ω : ℝ) (hα : α ≠ 0) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hf_pos : ∀ r > 0, 0 < f r) (hg_pos : ∀ r > 0, 0 < g r) :
    IsLorentzianMetric 3 (pseudoSrContMetric α Ω hα hf hg hf_pos hg_pos) := by
  refine isLorentzianMetric_of_signature_eq (x₀ := srBasePt) ?_
  refine signature_eq_three_one_of_frame
    (e := pseudoSrLorentzFrame α Ω f g srBasePt.1) fun i j ↦ ?_
  rw [pseudoSrContMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact pseudoSrBilin_pseudoSrLorentzFrame hα Ω (hf_pos _ (by simp [srBasePt]))
    (hg_pos _ (by simp [srBasePt])) i j

/-- Radial coordinate map `r̃(r) = √(Q(r)) * r` (`Eq. \eqref{PDM PT1}`). -/
def pseudoSrRadTransf (Q : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (Q r) * r

/-- Induced `g(r) = Q(r) r²` (`Section 3`, line 357). -/
def pseudoSrMetricG (Q : ℝ → ℝ) (r : ℝ) : ℝ := Q r * r ^ 2

/-- Induced `f(r) = Q(r) (1 + (Q'(r) / (2 Q(r))) r)²` (`Eq. \eqref{PDM PT2}`). -/
def pseudoSrMetricF (Q : ℝ → ℝ) (r : ℝ) : ℝ :=
  Q r * (1 + deriv Q r / (2 * Q r) * r) ^ 2

theorem pseudoSrRadTransf_def (Q : ℝ → ℝ) (r : ℝ) :
    pseudoSrRadTransf Q r = Real.sqrt (Q r) * r := by rfl
theorem pseudoSrMetricG_def (Q : ℝ → ℝ) (r : ℝ) : pseudoSrMetricG Q r = Q r * r ^ 2 := by rfl
theorem pseudoSrMetricF_def (Q : ℝ → ℝ) (r : ℝ) :
    pseudoSrMetricF Q r = Q r * (1 + deriv Q r / (2 * Q r) * r) ^ 2 := by rfl

@[simp] theorem pseudoSrRadTransf_sq {Q : ℝ → ℝ} {r : ℝ} (hQ : 0 ≤ Q r) :
    pseudoSrRadTransf Q r ^ 2 = pseudoSrMetricG Q r := by
  rw [pseudoSrRadTransf_def, pseudoSrMetricG_def, mul_pow, Real.sq_sqrt hQ]

/-- Exact derivative `d r̃ / d r = √(Q(r)) (1 + (Q'(r)/(2 Q(r))) r)` (`Eq. \eqref{PDM PT2}`). -/
theorem hasDerivAt_pseudoSrRadTransf {Q : ℝ → ℝ} {r : ℝ} (hQpos : 0 < Q r)
    (hQdiff : DifferentiableAt ℝ Q r) :
    HasDerivAt (pseudoSrRadTransf Q)
      (Real.sqrt (Q r) * (1 + deriv Q r / (2 * Q r) * r)) r := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (Q t))
      (deriv Q r / (2 * Real.sqrt (Q r))) r :=
    hQdiff.hasDerivAt.sqrt hQpos.ne'
  have hmul := hsqrt.mul (hasDerivAt_id r)
  refine hmul.congr_deriv ?_
  have hsq : Real.sqrt (Q r) ^ 2 = Q r := Real.sq_sqrt hQpos.le
  have hsne : Real.sqrt (Q r) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  dsimp only [id]
  field_simp [hsne, hQpos.ne']
  rw [hsq]
  ring

/-- Pullback identity `Jᵀ srMetric(r̃(r)) J = pseudoSrMetric f g r` for `(t, r, φ, z) ↦
(t, r̃(r), φ, z)` (`Eq. \eqref{pseudo Godel metric}`). -/
theorem pseudoSr_pullback_eq (α Ω : ℝ) {Q : ℝ → ℝ} {x : Fin 4 → ℝ} (hQpos : 0 < Q (x 1))
    (hQdiff : DifferentiableAt ℝ Q (x 1)) :
    let J : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal ![1, deriv (pseudoSrRadTransf Q) (x 1), 1, 1]
    Jᵀ * srMetric α Ω (srCoordPt (x 0) (pseudoSrRadTransf Q (x 1)) (x 2) (x 3)) * J =
      pseudoSrMetric α Ω (pseudoSrMetricF Q) (pseudoSrMetricG Q) x := by
  intro J
  have hd : deriv (pseudoSrRadTransf Q) (x 1) =
      Real.sqrt (Q (x 1)) * (1 + deriv Q (x 1) / (2 * Q (x 1)) * x 1) :=
    (hasDerivAt_pseudoSrRadTransf hQpos hQdiff).deriv
  have hdsq : deriv (pseudoSrRadTransf Q) (x 1) ^ 2 = pseudoSrMetricF Q (x 1) := by
    rw [hd, pseudoSrMetricF_def, mul_pow, Real.sq_sqrt hQpos.le]
  have hgsq : pseudoSrRadTransf Q (x 1) ^ 2 = pseudoSrMetricG Q (x 1) :=
    pseudoSrRadTransf_sq hQpos.le
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Matrix.diagonal_apply, srMetric_def, pseudoSrMetric_def, hgsq]
  linarith [hdsq]

/-! ### 5. Coordinate Partial Derivatives and Covariant Klein–Gordon Operator -/

/-- Genuine Fréchet coordinate partial derivative `∂_μ Ψ(x)` for `Ψ : (Fin 4 → ℝ) → ℂ`. -/
def coordPartial (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  fderiv ℝ Ψ x (Pi.single μ 1)

theorem coordPartial_def (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    coordPartial μ Ψ x = fderiv ℝ Ψ x (Pi.single μ 1) := by rfl

theorem coordPartial_of_hasFDerivAt {μ : Fin 4} {Ψ : (Fin 4 → ℝ) → ℂ} {L : (Fin 4 → ℝ) →L[ℝ] ℂ}
    {x : Fin 4 → ℝ} (h : HasFDerivAt Ψ L x) :
    coordPartial μ Ψ x = L (Pi.single μ 1) := by
  rw [coordPartial_def, h.fderiv]

theorem coordPartial_add (μ : Fin 4) {Ψ₁ Ψ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableAt ℝ Ψ₁ x) (h₂ : DifferentiableAt ℝ Ψ₂ x) :
    coordPartial μ (fun y ↦ Ψ₁ y + Ψ₂ y) x = coordPartial μ Ψ₁ x + coordPartial μ Ψ₂ x := by
  have h : HasFDerivAt (fun y ↦ Ψ₁ y + Ψ₂ y) (fderiv ℝ Ψ₁ x + fderiv ℝ Ψ₂ x) x :=
    h₁.hasFDerivAt.add h₂.hasFDerivAt
  rw [coordPartial_of_hasFDerivAt h, coordPartial_def, coordPartial_def]
  rfl

theorem coordPartial_sub (μ : Fin 4) {Ψ₁ Ψ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableAt ℝ Ψ₁ x) (h₂ : DifferentiableAt ℝ Ψ₂ x) :
    coordPartial μ (fun y ↦ Ψ₁ y - Ψ₂ y) x = coordPartial μ Ψ₁ x - coordPartial μ Ψ₂ x := by
  have h : HasFDerivAt (fun y ↦ Ψ₁ y - Ψ₂ y) (fderiv ℝ Ψ₁ x - fderiv ℝ Ψ₂ x) x :=
    h₁.hasFDerivAt.sub h₂.hasFDerivAt
  rw [coordPartial_of_hasFDerivAt h, coordPartial_def, coordPartial_def]
  rfl

theorem coordPartial_const_mul (μ : Fin 4) (c : ℂ) {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h : DifferentiableAt ℝ Ψ x) :
    coordPartial μ (fun y ↦ c * Ψ y) x = c * coordPartial μ Ψ x := by
  have hmul : HasFDerivAt (fun y ↦ c * Ψ y) (c • fderiv ℝ Ψ x) x :=
    h.hasFDerivAt.const_mul c
  rw [coordPartial_of_hasFDerivAt hmul, coordPartial_def, smul_apply, smul_eq_mul]

theorem coordPartial_mul (μ : Fin 4) {Ψ₁ Ψ₂ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableAt ℝ Ψ₁ x) (h₂ : DifferentiableAt ℝ Ψ₂ x) :
    coordPartial μ (fun y ↦ Ψ₁ y * Ψ₂ y) x =
      coordPartial μ Ψ₁ x * Ψ₂ x + Ψ₁ x * coordPartial μ Ψ₂ x := by
  have hmul : HasFDerivAt (fun y ↦ Ψ₁ y * Ψ₂ y) (Ψ₁ x • fderiv ℝ Ψ₂ x + Ψ₂ x • fderiv ℝ Ψ₁ x) x :=
    h₁.hasFDerivAt.mul h₂.hasFDerivAt
  rw [coordPartial_of_hasFDerivAt hmul, coordPartial_def, coordPartial_def,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem coordPartial_finset_sum {ι : Type*} (s : Finset ι) (μ : Fin 4)
    {Φ : ι → (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (h : ∀ i ∈ s, DifferentiableAt ℝ (Φ i) x) :
    coordPartial μ (fun y ↦ ∑ i ∈ s, Φ i y) x = ∑ i ∈ s, coordPartial μ (Φ i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ s, Φ i y) (∑ i ∈ s, fderiv ℝ (Φ i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (h i hi).hasFDerivAt
  rw [coordPartial_of_hasFDerivAt hsum, sum_apply]
  rfl

/-- Symmetry of mixed second coordinate partial derivatives for `C²` fields `Ψ : (Fin 4 → ℝ) → ℂ`
(Schwarz's theorem). -/
theorem coordPartial_comm {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (μ ν : Fin 4) :
    coordPartial μ (coordPartial ν Ψ) x = coordPartial ν (coordPartial μ Ψ) x := by
  have hsymm : IsSymmSndFDerivAt ℝ Ψ x := hΨ.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ Ψ) x := by
    have h1 := hΨ.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by simp)
  let ev (γ : Fin 4) : ((Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single γ (1 : ℝ))
  have hfn (γ : Fin 4) : coordPartial γ Ψ = ev γ ∘ fderiv ℝ Ψ :=
    funext fun y ↦ coordPartial_def γ Ψ y
  have hμ : HasFDerivAt (coordPartial ν Ψ) ((ev ν).comp (fderiv ℝ (fderiv ℝ Ψ) x)) x := by
    rw [hfn ν]
    exact (ev ν).hasFDerivAt.comp x hdf.hasFDerivAt
  have hν : HasFDerivAt (coordPartial μ Ψ) ((ev μ).comp (fderiv ℝ (fderiv ℝ Ψ) x)) x := by
    rw [hfn μ]
    exact (ev μ).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [coordPartial_of_hasFDerivAt hμ, coordPartial_of_hasFDerivAt hν]
  simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single μ 1) (Pi.single ν 1)

/-- Coordinate partial derivative of a function depending only on coordinate `k` vanishes for
`μ ≠ k`, and equals the 1D derivative `deriv g (x k)` when `μ = k`. -/
theorem coordPartial_comp_coord {k μ : Fin 4} {g : ℝ → ℂ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x k)) :
    coordPartial μ (fun y ↦ g (y k)) x = if μ = k then deriv g (x k) else 0 := by
  let projk : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g (y k))
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv g (x k)) ∘SL projk) x :=
    (hg.hasDerivAt.hasFDerivAt).comp x projk.hasFDerivAt
  rw [coordPartial_of_hasFDerivAt hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, projk]
  by_cases hμk : μ = k
  · subst hμk; simp [Pi.single_eq_same]
  · simp [hμk]

/-- Covariant Klein–Gordon wave operator
`(1 / √(-g)) ∑_{μ,ν} ∂_μ (√(-g) g^{μν} ∂_ν Ψ)` (`Eq. \eqref{KG-ST eq}`). -/
def kleinGordonOp (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (sqrtNegDet : (Fin 4 → ℝ) → ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ((sqrtNegDet x : ℂ))⁻¹ *
    ∑ μ : Fin 4, coordPartial μ
      (fun y ↦ ∑ ν : Fin 4, ((sqrtNegDet y * gInv y μ ν : ℝ) : ℂ) * coordPartial ν Ψ y) x

theorem kleinGordonOp_def (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (sqrtNegDet : (Fin 4 → ℝ) → ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    kleinGordonOp gInv sqrtNegDet Ψ x = ((sqrtNegDet x : ℂ))⁻¹ *
      ∑ μ : Fin 4, coordPartial μ
        (fun y ↦ ∑ ν : Fin 4,
          ((sqrtNegDet y * gInv y μ ν : ℝ) : ℂ) * coordPartial ν Ψ y) x := by rfl

end Papers.arxiv_2204_13298

end
