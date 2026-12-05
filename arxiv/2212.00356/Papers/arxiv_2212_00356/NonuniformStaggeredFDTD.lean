module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GeometricGridIteration
public import Papers.arxiv_2212_00356.Stability
public import Papers.arxiv_2212_00356.VandermondeDiscretization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric-Grid Weight Scaling, 3D Staggered Yee FDTD, and Conservation Laws (`arXiv:2212.00356`)

Formalizes the constant-`r` geometric-grid weight scaling, 3D staggered Yee FDTD update, discrete
magnetic divergence conservation, and deep-water parameter witnesses:

1. **Geometric-grid weight scaling and CFL monotonicity**: self-similarity of primary and
   midpoint-staggered geometric stencils, exact weight scaling `α_j(i) = a_j / (dx * r^i)`
   (`geomPrimary_firstDerivWeight_scaling`, `geomStaggered_firstDerivWeight_scaling`), and strict
   decrease of `dirDerivMax` with cell index `i` (`geomStretched_dirDerivMax_strictAnti`,
   `geomStretched_dirDerivMax_le_zero`).
2. **3D staggered Yee FDTD update and discrete magnetic divergence conservation**: full
   6-component leap-frog step (`yeeStaggeredStep`), discrete Gauss identity `D^+ · (D^+ × E) = 0`,
   exact conservation of `staggeredDivFwd H` for arbitrary nonuniform high-order stencils
   (`yeeStaggeredStep_stencil_div_H_conserved`), and deep-water 4th-order (`L = 2`) witnesses
   (`geomGrowth_forty_cells_witness`, `witness_deepWater_order4_stretched_fdtd`).

## Main declarations

* `Papers.arxiv_2212_00356.geomPrimaryStencil`,
  `Papers.arxiv_2212_00356.geomStaggeredStencil`,
  `Papers.arxiv_2212_00356.geomRefPrimaryFirstDerivWeight`,
  `Papers.arxiv_2212_00356.geomRefStaggeredFirstDerivWeight`,
  `Papers.arxiv_2212_00356.geomPrimary_firstDerivWeight_scaling`,
  `Papers.arxiv_2212_00356.geomStaggered_firstDerivWeight_scaling`,
  `Papers.arxiv_2212_00356.geomStretched_dirDerivMax_scaling`,
  `Papers.arxiv_2212_00356.geomStretched_dirDerivMax_strictAnti`,
  `Papers.arxiv_2212_00356.geomStretched_dirDerivMax_le_zero`.
* `Papers.arxiv_2212_00356.YeeField3D`, `Papers.arxiv_2212_00356.axisDiffX`,
  `Papers.arxiv_2212_00356.axisDiffY`, `Papers.arxiv_2212_00356.axisDiffZ`,
  `Papers.arxiv_2212_00356.staggeredCurlFwd`, `Papers.arxiv_2212_00356.staggeredCurlBwd`,
  `Papers.arxiv_2212_00356.staggeredDivFwd`, `Papers.arxiv_2212_00356.yeeStaggeredStep`,
  `Papers.arxiv_2212_00356.staggeredDivFwd_staggeredCurlFwd_eq_zero`,
  `Papers.arxiv_2212_00356.yeeStaggeredStep_div_H_conserved`,
  `Papers.arxiv_2212_00356.nonuniformStencilDiff1D`,
  `Papers.arxiv_2212_00356.staggeredFwdOffset`, `Papers.arxiv_2212_00356.staggeredBwdOffset`,
  `Papers.arxiv_2212_00356.staggeredDivFwd_staggeredCurlFwd_stencil_eq_zero`,
  `Papers.arxiv_2212_00356.yeeStaggeredStep_stencil_div_H_conserved`,
  `Papers.arxiv_2212_00356.geomGrowth_forty_cells_witness`,
  `Papers.arxiv_2212_00356.witness_deepWater_order4_stretched_fdtd`.

## Source correspondence

Section 2 (`\label{eq:gandalf}`, Yee staggering eqs. (11)–(13)), Section 2.3 weight scaling
`α_l(i) = a_l / (Δx r^i)` (lines 729–738), and Section 3.2 `r^{40} > 7` example (line 895) of
`HFD_CSEM_NUgrid.tex` (`arXiv:2212.00356`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_00356

open NumericalAnalysis PaperLib.NumericalAnalysis
open scoped BigOperators Matrix

/-! ### 1. Geometric-Grid Constant-`r` Weight Scaling and CFL Consequence -/

section GeometricGridScaling

/-- The `2L`-node primary geometric-grid stencil starting at cell index `i`. -/
def geomPrimaryStencil (x₀ dx r : ℝ) (L i : ℕ) : Fin (2 * L) → ℝ :=
  fun j ↦ geomGridNode x₀ dx r (i + j.val)

theorem geomPrimaryStencil_def (x₀ dx r : ℝ) (L i : ℕ) :
    geomPrimaryStencil x₀ dx r L i = fun j ↦ geomGridNode x₀ dx r (i + j.val) := rfl

@[simp, grind =] theorem geomPrimaryStencil_apply (x₀ dx r : ℝ) (L i : ℕ) (j : Fin (2 * L)) :
    geomPrimaryStencil x₀ dx r L i j = geomGridNode x₀ dx r (i + j.val) := rfl

/-- The `2L`-node midpoint-staggered geometric-grid stencil starting at cell index `i`. -/
noncomputable def geomStaggeredStencil (x₀ dx r : ℝ) (L i : ℕ) : Fin (2 * L) → ℝ :=
  fun j ↦ geomStaggeredNode x₀ dx r (i + j.val)

theorem geomStaggeredStencil_def (x₀ dx r : ℝ) (L i : ℕ) :
    geomStaggeredStencil x₀ dx r L i = fun j ↦ geomStaggeredNode x₀ dx r (i + j.val) := rfl

@[simp, grind =] theorem geomStaggeredStencil_apply (x₀ dx r : ℝ) (L i : ℕ) (j : Fin (2 * L)) :
    geomStaggeredStencil x₀ dx r L i j = geomStaggeredNode x₀ dx r (i + j.val) := rfl

/-- Injectivity of `geomPrimaryStencil x₀ dx r L i` when `0 < dx` and `0 < r`. -/
theorem geomPrimaryStencil_injective {x₀ dx r : ℝ} (hdx : 0 < dx) (hr : 0 < r) (L i : ℕ) :
    Function.Injective (geomPrimaryStencil x₀ dx r L i) := fun _ _ hij ↦ by
  rw [geomPrimaryStencil_apply, geomPrimaryStencil_apply] at hij
  exact Fin.ext (by have := (geomGridNode_strictMono hdx hr).injective hij; omega)

private lemma geomStaggeredNode_strictMono {x₀ dx r : ℝ} (hdx : 0 < dx) (hr : 0 < r) :
    StrictMono (geomStaggeredNode x₀ dx r) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hdiff : 0 < geomStaggeredNode x₀ dx r (k + 1) - geomStaggeredNode x₀ dx r k := by
      rw [geomStaggeredNode_succ_sub]; positivity
    linarith

/-- Injectivity of `geomStaggeredStencil x₀ dx r L i` when `0 < dx` and `0 < r`. -/
theorem geomStaggeredStencil_injective {x₀ dx r : ℝ} (hdx : 0 < dx) (hr : 0 < r) (L i : ℕ) :
    Function.Injective (geomStaggeredStencil x₀ dx r L i) := fun _ _ hij ↦ by
  rw [geomStaggeredStencil_apply, geomStaggeredStencil_apply] at hij
  exact Fin.ext (by have := (geomStaggeredNode_strictMono hdx hr).injective hij; omega)

/-- Dimensionless reference primary-grid first-derivative weights (`dx = 1`, `x₀ = 0`, `i = 0`)
evaluated at the midpoint-staggered node `L - 1`. -/
noncomputable def geomRefPrimaryFirstDerivWeight (r : ℝ) (L : ℕ) (hL : 0 < L)
    (j : Fin (2 * L)) : ℝ :=
  vandermondeWeights (geomPrimaryStencil 0 1 r L 0) (geomStaggeredNode 0 1 r (L - 1))
    ⟨1, by omega⟩ j

theorem geomRefPrimaryFirstDerivWeight_def (r : ℝ) (L : ℕ) (hL : 0 < L) (j : Fin (2 * L)) :
    geomRefPrimaryFirstDerivWeight r L hL j = vandermondeWeights (geomPrimaryStencil 0 1 r L 0)
      (geomStaggeredNode 0 1 r (L - 1)) ⟨1, by omega⟩ j := rfl

/-- Dimensionless reference staggered-grid first-derivative weights (`dx = 1`, `x₀ = 0`, `i = 0`)
evaluated at the primary node `L`. -/
noncomputable def geomRefStaggeredFirstDerivWeight (r : ℝ) (L : ℕ) (hL : 0 < L)
    (j : Fin (2 * L)) : ℝ :=
  vandermondeWeights (geomStaggeredStencil 0 1 r L 0) (geomGridNode 0 1 r L) ⟨1, by omega⟩ j

theorem geomRefStaggeredFirstDerivWeight_def (r : ℝ) (L : ℕ) (hL : 0 < L) (j : Fin (2 * L)) :
    geomRefStaggeredFirstDerivWeight r L hL j = vandermondeWeights (geomStaggeredStencil 0 1 r L 0)
      (geomGridNode 0 1 r L) ⟨1, by omega⟩ j := rfl

private lemma geomGridLength_scale (dx r : ℝ) (k : ℕ) :
    geomGridLength dx r k = dx * geomGridLength 1 r k := by
  rw [geomGridLength_def, geomGridLength_def, one_mul]

private lemma geomStaggeredNode_zero_scale (dx r : ℝ) (k : ℕ) :
    geomStaggeredNode 0 dx r k = dx * geomStaggeredNode 0 1 r k := by
  rw [geomStaggeredNode_eq, geomStaggeredNode_eq, geomGridNode_def, geomGridNode_def,
    geomGridLength_scale dx r k]; ring

private lemma geomPrimaryStencil_affine (x₀ dx r : ℝ) (L i : ℕ) :
    geomPrimaryStencil x₀ dx r L i =
      fun j ↦ (dx * r ^ i) * geomPrimaryStencil 0 1 r L 0 j + geomGridNode x₀ dx r i := by
  ext j; rw [geomPrimaryStencil_apply, geomPrimaryStencil_apply, zero_add,
    geomGridNode_def 0 1 r j.val, zero_add, mul_right_comm dx (r ^ i), ← geomGridLength_scale]
  linear_combination geomGridNode_add_sub x₀ dx r i j.val

private lemma geomStaggeredStencil_affine (x₀ dx r : ℝ) (L i : ℕ) :
    geomStaggeredStencil x₀ dx r L i =
      fun j ↦ (dx * r ^ i) * geomStaggeredStencil 0 1 r L 0 j + geomGridNode x₀ dx r i := by
  ext j; rw [geomStaggeredStencil_apply, geomStaggeredStencil_apply, zero_add,
    mul_right_comm dx (r ^ i), ← geomStaggeredNode_zero_scale dx r j.val]
  linear_combination geomStaggeredNode_add_sub x₀ dx r i j.val

/-- **Exact primary-stencil weight scaling on a constant-`r` stretched grid**:
`α_j(i) = a_j / (dx * r^i)`, so one dimensionless Vandermonde solve suffices for all `i : ℕ`. -/
theorem geomPrimary_firstDerivWeight_scaling {x₀ dx r : ℝ} {L : ℕ} (hL : 0 < L)
    (hdx : 0 < dx) (hr : 0 < r) (i : ℕ) (j : Fin (2 * L)) :
    vandermondeWeights (geomPrimaryStencil x₀ dx r L i)
        (geomStaggeredNode x₀ dx r (i + (L - 1))) ⟨1, by omega⟩ j =
      geomRefPrimaryFirstDerivWeight r L hL j / (dx * r ^ i) := by
  have htarget : geomStaggeredNode x₀ dx r (i + (L - 1)) =
      (dx * r ^ i) * geomStaggeredNode 0 1 r (L - 1) + geomGridNode x₀ dx r i := by
    have hsub := geomStaggeredNode_add_sub x₀ dx r i (L - 1)
    rw [mul_right_comm dx (r ^ i), ← geomStaggeredNode_zero_scale dx r (L - 1)]
    linear_combination hsub
  have hh : dx * r ^ i ≠ 0 := mul_ne_zero (ne_of_gt hdx) (pow_ne_zero i (ne_of_gt hr))
  rw [geomPrimaryStencil_affine, htarget,
    vandermondeWeights_affine_firstDeriv (geomPrimaryStencil_injective (x₀ := 0) one_pos hr L 0)
      (geomStaggeredNode 0 1 r (L - 1)) (dx * r ^ i) (geomGridNode x₀ dx r i) hh (by omega) j,
    geomRefPrimaryFirstDerivWeight_def, inv_mul_eq_div]

/-- **Exact staggered-stencil weight scaling on a constant-`r` stretched grid**:
`α_j(i) = a_j / (dx * r^i)`, so one dimensionless Vandermonde solve suffices for all `i : ℕ`. -/
theorem geomStaggered_firstDerivWeight_scaling {x₀ dx r : ℝ} {L : ℕ} (hL : 0 < L)
    (hdx : 0 < dx) (hr : 0 < r) (i : ℕ) (j : Fin (2 * L)) :
    vandermondeWeights (geomStaggeredStencil x₀ dx r L i)
        (geomGridNode x₀ dx r (i + L)) ⟨1, by omega⟩ j =
      geomRefStaggeredFirstDerivWeight r L hL j / (dx * r ^ i) := by
  have htarget : geomGridNode x₀ dx r (i + L) =
      (dx * r ^ i) * geomGridNode 0 1 r L + geomGridNode x₀ dx r i := by
    have hsub := geomGridNode_add_sub x₀ dx r i L
    have h0 : geomGridNode 0 1 r L = geomGridLength 1 r L := by rw [geomGridNode_def, zero_add]
    rw [h0, mul_right_comm dx (r ^ i), ← geomGridLength_scale dx r L]; linear_combination hsub
  have hh : dx * r ^ i ≠ 0 := mul_ne_zero (ne_of_gt hdx) (pow_ne_zero i (ne_of_gt hr))
  rw [geomStaggeredStencil_affine, htarget,
    vandermondeWeights_affine_firstDeriv (geomStaggeredStencil_injective (x₀ := 0) one_pos hr L 0)
      (geomGridNode 0 1 r L) (dx * r ^ i) (geomGridNode x₀ dx r i) hh (by omega) j,
    geomRefStaggeredFirstDerivWeight_def, inv_mul_eq_div]

/-- **Stretched-grid `D_x^{\max}` scaling**: at cell index `i`, the forward and backward `L¹`
weight sums and `dirDerivMax` scale by `(dx * r^i)⁻¹` relative to the reference weights, and
the reference `dirDerivMax` is strictly positive. -/
theorem geomStretched_dirDerivMax_scaling {x₀ dx r : ℝ} {L : ℕ} (hL : 0 < L)
    (hdx : 0 < dx) (hr : 0 < r) (i : ℕ) :
    let αFwd : Fin (2 * L) → ℝ := fun j ↦
      vandermondeWeights (geomPrimaryStencil x₀ dx r L i)
        (geomStaggeredNode x₀ dx r (i + (L - 1))) ⟨1, by omega⟩ j
    let αBwd : Fin (2 * L) → ℝ := fun j ↦
      vandermondeWeights (geomStaggeredStencil x₀ dx r L i)
        (geomGridNode x₀ dx r (i + L)) ⟨1, by omega⟩ j
    let aFwd := geomRefPrimaryFirstDerivWeight r L hL
    let aBwd := geomRefStaggeredFirstDerivWeight r L hL
    (∑ j : Fin (2 * L), |αFwd j| = (dx * r ^ i)⁻¹ * ∑ j : Fin (2 * L), |aFwd j|) ∧
      (∑ j : Fin (2 * L), |αBwd j| = (dx * r ^ i)⁻¹ * ∑ j : Fin (2 * L), |aBwd j|) ∧
      dirDerivMax αFwd αBwd = (dx * r ^ i)⁻¹ * dirDerivMax aFwd aBwd ∧
      0 < dirDerivMax aFwd aBwd := by
  intro αFwd αBwd aFwd aBwd
  have hinv_pos : 0 < (dx * r ^ i)⁻¹ := inv_pos.mpr (mul_pos hdx (pow_pos hr i))
  have hsumFwd : ∑ j : Fin (2 * L), |αFwd j| = (dx * r ^ i)⁻¹ * ∑ j : Fin (2 * L), |aFwd j| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [αFwd, aFwd]
    rw [geomPrimary_firstDerivWeight_scaling hL hdx hr i j, div_eq_inv_mul, abs_mul,
      abs_of_pos hinv_pos]
  have hsumBwd : ∑ j : Fin (2 * L), |αBwd j| = (dx * r ^ i)⁻¹ * ∑ j : Fin (2 * L), |aBwd j| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [αBwd, aBwd]
    rw [geomStaggered_firstDerivWeight_scaling hL hdx hr i j, div_eq_inv_mul, abs_mul,
      abs_of_pos hinv_pos]
  have hDmax : dirDerivMax αFwd αBwd = (dx * r ^ i)⁻¹ * dirDerivMax aFwd aBwd := by
    rw [dirDerivMax_def, dirDerivMax_def, hsumFwd, hsumBwd, mul_max_of_nonneg _ _ hinv_pos.le]
  have haFwd_pos : 0 < ∑ j : Fin (2 * L), |aFwd j| := by
    have hmom := vandermondeWeights_mulVec_sub_pow
      (geomPrimaryStencil_injective (x₀ := 0) one_pos hr L 0)
      (geomStaggeredNode 0 1 r (L - 1)) ⟨1, by omega⟩ ⟨1, by omega⟩
    simp only [↓reduceIte, pow_one, Matrix.mulVec, dotProduct] at hmom
    have hne : aFwd ≠ 0 := fun hz ↦ by
      have hzero : ∀ j, vandermondeWeights (geomPrimaryStencil 0 1 r L 0)
          (geomStaggeredNode 0 1 r (L - 1)) ⟨1, by omega⟩ j = 0 := fun j ↦ by
        rw [← geomRefPrimaryFirstDerivWeight_def]; exact congrFun hz j
      simp_rw [hzero] at hmom; simp at hmom
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (abs_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (aFwd j)) (Finset.mem_univ j₀))
  have href_pos : 0 < dirDerivMax aFwd aBwd := by
    rw [dirDerivMax_def]; exact lt_of_lt_of_le haFwd_pos (le_max_left _ _)
  exact ⟨hsumFwd, hsumBwd, hDmax, href_pos⟩

/-- For `1 < r`, `dirDerivMax` on a constant-`r` geometrically stretched grid is strictly
decreasing in the cell index `i`. -/
theorem geomStretched_dirDerivMax_strictAnti {x₀ dx r : ℝ} {L : ℕ} (hL : 0 < L)
    (hdx : 0 < dx) (hr : 1 < r) {i₁ i₂ : ℕ} (hi : i₁ < i₂) :
    dirDerivMax (fun j ↦ vandermondeWeights (geomPrimaryStencil x₀ dx r L i₂)
          (geomStaggeredNode x₀ dx r (i₂ + (L - 1))) ⟨1, by omega⟩ j)
        (fun j ↦ vandermondeWeights (geomStaggeredStencil x₀ dx r L i₂)
          (geomGridNode x₀ dx r (i₂ + L)) ⟨1, by omega⟩ j) <
      dirDerivMax (fun j ↦ vandermondeWeights (geomPrimaryStencil x₀ dx r L i₁)
          (geomStaggeredNode x₀ dx r (i₁ + (L - 1))) ⟨1, by omega⟩ j)
        (fun j ↦ vandermondeWeights (geomStaggeredStencil x₀ dx r L i₁)
          (geomGridNode x₀ dx r (i₁ + L)) ⟨1, by omega⟩ j) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  obtain ⟨_, _, hD1, href_pos⟩ := geomStretched_dirDerivMax_scaling (x₀ := x₀) hL hdx hr0 i₁
  obtain ⟨_, _, hD2, _⟩ := geomStretched_dirDerivMax_scaling (x₀ := x₀) hL hdx hr0 i₂
  rw [hD1, hD2]
  exact mul_lt_mul_of_pos_right (inv_strictAnti₀ (mul_pos hdx (pow_pos hr0 i₁))
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr hi) hdx)) href_pos

/-- For `1 ≤ r`, the global maximum of `dirDerivMax` over all stretched-grid cells `i : ℕ` is
attained at the smallest cell `i = 0` (width `dx`), governing the CFL time step. -/
theorem geomStretched_dirDerivMax_le_zero {x₀ dx r : ℝ} {L : ℕ} (hL : 0 < L)
    (hdx : 0 < dx) (hr : 1 ≤ r) (i : ℕ) :
    dirDerivMax (fun j ↦ vandermondeWeights (geomPrimaryStencil x₀ dx r L i)
          (geomStaggeredNode x₀ dx r (i + (L - 1))) ⟨1, by omega⟩ j)
        (fun j ↦ vandermondeWeights (geomStaggeredStencil x₀ dx r L i)
          (geomGridNode x₀ dx r (i + L)) ⟨1, by omega⟩ j) ≤
      dirDerivMax (fun j ↦ vandermondeWeights (geomPrimaryStencil x₀ dx r L 0)
          (geomStaggeredNode x₀ dx r (0 + (L - 1))) ⟨1, by omega⟩ j)
        (fun j ↦ vandermondeWeights (geomStaggeredStencil x₀ dx r L 0)
          (geomGridNode x₀ dx r (0 + L)) ⟨1, by omega⟩ j) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨_, _, hD0, href_pos⟩ := geomStretched_dirDerivMax_scaling (x₀ := x₀) hL hdx hr0 0
  obtain ⟨_, _, hDi, _⟩ := geomStretched_dirDerivMax_scaling (x₀ := x₀) hL hdx hr0 i
  rw [hD0, hDi]
  have hcell : dx * r ^ 0 ≤ dx * r ^ i := by
    rw [pow_zero, mul_one]; exact le_mul_of_one_le_right hdx.le (one_le_pow₀ hr)
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by simpa using hdx) hcell) href_pos.le

end GeometricGridScaling

/-! ### 2. 3D Staggered Yee-Grid FDTD Update and Magnetic Divergence Conservation -/

section YeeStaggeredFDTD

/-- A 3-component vector field on the 3D staggered rectilinear integer grid `ℤ × ℤ × ℤ`. -/
abbrev YeeField3D := Fin 3 → ℤ × ℤ × ℤ → ℝ

section AxisDiff

variable (D : (ℤ → ℝ) → (ℤ → ℝ)) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ)

/-- Lift of a 1D difference operator along the first (`x`) coordinate on `ℤ × ℤ × ℤ`. -/
def axisDiffX : ℝ := D (fun i ↦ u (i, p.2.1, p.2.2)) p.1

theorem axisDiffX_def : axisDiffX D u p = D (fun i ↦ u (i, p.2.1, p.2.2)) p.1 := rfl

/-- Lift of a 1D difference operator along the second (`y`) coordinate on `ℤ × ℤ × ℤ`. -/
def axisDiffY : ℝ := D (fun j ↦ u (p.1, j, p.2.2)) p.2.1

theorem axisDiffY_def : axisDiffY D u p = D (fun j ↦ u (p.1, j, p.2.2)) p.2.1 := rfl

/-- Lift of a 1D difference operator along the third (`z`) coordinate on `ℤ × ℤ × ℤ`. -/
def axisDiffZ : ℝ := D (fun k ↦ u (p.1, p.2.1, k)) p.2.2

theorem axisDiffZ_def : axisDiffZ D u p = D (fun k ↦ u (p.1, p.2.1, k)) p.2.2 := rfl

end AxisDiff

section StaggeredOperators

variable (DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd : (ℤ → ℝ) → (ℤ → ℝ)) (E H F : YeeField3D)
  (p : ℤ × ℤ × ℤ)

/-- Discrete forward curl `D^+ × E` on the 3D staggered Yee grid. -/
def staggeredCurlFwd : YeeField3D :=
  ![fun p ↦ axisDiffY DyFwd (E 2) p - axisDiffZ DzFwd (E 1) p,
    fun p ↦ axisDiffZ DzFwd (E 0) p - axisDiffX DxFwd (E 2) p,
    fun p ↦ axisDiffX DxFwd (E 1) p - axisDiffY DyFwd (E 0) p]

theorem staggeredCurlFwd_def : staggeredCurlFwd DxFwd DyFwd DzFwd E =
    ![fun p ↦ axisDiffY DyFwd (E 2) p - axisDiffZ DzFwd (E 1) p,
      fun p ↦ axisDiffZ DzFwd (E 0) p - axisDiffX DxFwd (E 2) p,
      fun p ↦ axisDiffX DxFwd (E 1) p - axisDiffY DyFwd (E 0) p] := rfl

@[simp, grind =] theorem staggeredCurlFwd_apply_zero : staggeredCurlFwd DxFwd DyFwd DzFwd E 0 p =
    axisDiffY DyFwd (E 2) p - axisDiffZ DzFwd (E 1) p := rfl

@[simp, grind =] theorem staggeredCurlFwd_apply_one : staggeredCurlFwd DxFwd DyFwd DzFwd E 1 p =
    axisDiffZ DzFwd (E 0) p - axisDiffX DxFwd (E 2) p := rfl

@[simp, grind =] theorem staggeredCurlFwd_apply_two : staggeredCurlFwd DxFwd DyFwd DzFwd E 2 p =
    axisDiffX DxFwd (E 1) p - axisDiffY DyFwd (E 0) p := rfl

/-- Discrete backward curl `D^- × H` on the 3D staggered Yee grid. -/
def staggeredCurlBwd : YeeField3D :=
  ![fun p ↦ axisDiffY DyBwd (H 2) p - axisDiffZ DzBwd (H 1) p,
    fun p ↦ axisDiffZ DzBwd (H 0) p - axisDiffX DxBwd (H 2) p,
    fun p ↦ axisDiffX DxBwd (H 1) p - axisDiffY DyBwd (H 0) p]

theorem staggeredCurlBwd_def : staggeredCurlBwd DxBwd DyBwd DzBwd H =
    ![fun p ↦ axisDiffY DyBwd (H 2) p - axisDiffZ DzBwd (H 1) p,
      fun p ↦ axisDiffZ DzBwd (H 0) p - axisDiffX DxBwd (H 2) p,
      fun p ↦ axisDiffX DxBwd (H 1) p - axisDiffY DyBwd (H 0) p] := rfl

@[simp, grind =] theorem staggeredCurlBwd_apply_zero : staggeredCurlBwd DxBwd DyBwd DzBwd H 0 p =
    axisDiffY DyBwd (H 2) p - axisDiffZ DzBwd (H 1) p := rfl

@[simp, grind =] theorem staggeredCurlBwd_apply_one : staggeredCurlBwd DxBwd DyBwd DzBwd H 1 p =
    axisDiffZ DzBwd (H 0) p - axisDiffX DxBwd (H 2) p := rfl

@[simp, grind =] theorem staggeredCurlBwd_apply_two : staggeredCurlBwd DxBwd DyBwd DzBwd H 2 p =
    axisDiffX DxBwd (H 1) p - axisDiffY DyBwd (H 0) p := rfl

/-- Discrete forward divergence `D^+ · F` on the 3D staggered Yee grid. -/
def staggeredDivFwd : ℝ :=
  axisDiffX DxFwd (F 0) p + axisDiffY DyFwd (F 1) p + axisDiffZ DzFwd (F 2) p

theorem staggeredDivFwd_def : staggeredDivFwd DxFwd DyFwd DzFwd F p =
    axisDiffX DxFwd (F 0) p + axisDiffY DyFwd (F 1) p + axisDiffZ DzFwd (F 2) p := rfl

end StaggeredOperators

/-- Full 6-component leap-frog FDTD step on the 3D staggered Yee grid with constant permeability
`μ`, diagonal permittivity tensor `ε`, forward/backward operators, and current source `J`. -/
noncomputable def yeeStaggeredStep (dt μ : ℝ) (ε : YeeField3D)
    (DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd : (ℤ → ℝ) → (ℤ → ℝ))
    (J E H : YeeField3D) : YeeField3D × YeeField3D :=
  let HNext : YeeField3D := fun c p ↦ H c p - (dt / μ) * staggeredCurlFwd DxFwd DyFwd DzFwd E c p
  let ENext : YeeField3D :=
    fun c p ↦ E c p + (dt / ε c p) * (staggeredCurlBwd DxBwd DyBwd DzBwd HNext c p - J c p)
  (ENext, HNext)

theorem yeeStaggeredStep_def (dt μ : ℝ) (ε : YeeField3D)
    (DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd : (ℤ → ℝ) → (ℤ → ℝ)) (J E H : YeeField3D) :
    yeeStaggeredStep dt μ ε DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd J E H =
      (fun c p ↦ E c p + (dt / ε c p) * (staggeredCurlBwd DxBwd DyBwd DzBwd
          (fun c' p' ↦ H c' p' - (dt / μ) * staggeredCurlFwd DxFwd DyFwd DzFwd E c' p') c p -
          J c p), fun c p ↦ H c p - (dt / μ) * staggeredCurlFwd DxFwd DyFwd DzFwd E c p) := rfl

@[simp, grind =] theorem yeeStaggeredStep_fst (dt μ : ℝ) (ε : YeeField3D)
    (DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd : (ℤ → ℝ) → (ℤ → ℝ)) (J E H : YeeField3D) :
    (yeeStaggeredStep dt μ ε DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd J E H).1 =
      fun c p ↦ E c p + (dt / ε c p) * (staggeredCurlBwd DxBwd DyBwd DzBwd
        (yeeStaggeredStep dt μ ε DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd J E H).2 c p - J c p) := rfl

@[simp, grind =] theorem yeeStaggeredStep_snd (dt μ : ℝ) (ε : YeeField3D)
    (DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd : (ℤ → ℝ) → (ℤ → ℝ)) (J E H : YeeField3D) :
    (yeeStaggeredStep dt μ ε DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd J E H).2 =
      fun c p ↦ H c p - (dt / μ) * staggeredCurlFwd DxFwd DyFwd DzFwd E c p := rfl

/-- **Discrete Gauss identity `D^+ · (D^+ × E) = 0`**: for any 1D directional operators
`DxFwd, DyFwd, DzFwd` preserving subtraction and commuting across distinct coordinate axes, the
discrete forward divergence of every discrete forward curl vanishes identically on `ℤ × ℤ × ℤ`. -/
theorem staggeredDivFwd_staggeredCurlFwd_eq_zero {DxFwd DyFwd DzFwd : (ℤ → ℝ) → (ℤ → ℝ)}
    (hSubX : ∀ f g i, DxFwd (fun t ↦ f t - g t) i = DxFwd f i - DxFwd g i)
    (hSubY : ∀ f g j, DyFwd (fun t ↦ f t - g t) j = DyFwd f j - DyFwd g j)
    (hSubZ : ∀ f g k, DzFwd (fun t ↦ f t - g t) k = DzFwd f k - DzFwd g k)
    (hXY : ∀ u p, axisDiffX DxFwd (axisDiffY DyFwd u) p = axisDiffY DyFwd (axisDiffX DxFwd u) p)
    (hYZ : ∀ u p, axisDiffY DyFwd (axisDiffZ DzFwd u) p = axisDiffZ DzFwd (axisDiffY DyFwd u) p)
    (hZX : ∀ u p, axisDiffZ DzFwd (axisDiffX DxFwd u) p = axisDiffX DxFwd (axisDiffZ DzFwd u) p)
    (E : YeeField3D) (p : ℤ × ℤ × ℤ) :
    staggeredDivFwd DxFwd DyFwd DzFwd (staggeredCurlFwd DxFwd DyFwd DzFwd E) p = 0 := by
  rw [staggeredDivFwd_def, axisDiffX_def, axisDiffY_def, axisDiffZ_def]
  simp only [staggeredCurlFwd_apply_zero, staggeredCurlFwd_apply_one, staggeredCurlFwd_apply_two]
  rw [hSubX, hSubY, hSubZ]
  change (axisDiffX DxFwd (axisDiffY DyFwd (E 2)) p - axisDiffX DxFwd (axisDiffZ DzFwd (E 1)) p) +
      (axisDiffY DyFwd (axisDiffZ DzFwd (E 0)) p - axisDiffY DyFwd (axisDiffX DxFwd (E 2)) p) +
      (axisDiffZ DzFwd (axisDiffX DxFwd (E 1)) p - axisDiffZ DzFwd (axisDiffY DyFwd (E 0)) p) = 0
  rw [hXY (E 2) p, hYZ (E 0) p, hZX (E 1) p]; ring

/-- **Exact discrete magnetic divergence conservation**: for any linear, axis-commuting 1D
difference operators `DxFwd, DyFwd, DzFwd` and constant permeability `μ`, a staggered Yee FDTD step
preserves `staggeredDivFwd H` pointwise across `ℤ × ℤ × ℤ`. -/
theorem yeeStaggeredStep_div_H_conserved (dt μ : ℝ) (ε : YeeField3D)
    {DxFwd DyFwd DzFwd : (ℤ → ℝ) → (ℤ → ℝ)} (DxBwd DyBwd DzBwd : (ℤ → ℝ) → (ℤ → ℝ))
    (hSubX : ∀ f g i, DxFwd (fun t ↦ f t - g t) i = DxFwd f i - DxFwd g i)
    (hSubY : ∀ f g j, DyFwd (fun t ↦ f t - g t) j = DyFwd f j - DyFwd g j)
    (hSubZ : ∀ f g k, DzFwd (fun t ↦ f t - g t) k = DzFwd f k - DzFwd g k)
    (hMulX : ∀ c f i, DxFwd (fun t ↦ c * f t) i = c * DxFwd f i)
    (hMulY : ∀ c f j, DyFwd (fun t ↦ c * f t) j = c * DyFwd f j)
    (hMulZ : ∀ c f k, DzFwd (fun t ↦ c * f t) k = c * DzFwd f k)
    (hXY : ∀ u p, axisDiffX DxFwd (axisDiffY DyFwd u) p = axisDiffY DyFwd (axisDiffX DxFwd u) p)
    (hYZ : ∀ u p, axisDiffY DyFwd (axisDiffZ DzFwd u) p = axisDiffZ DzFwd (axisDiffY DyFwd u) p)
    (hZX : ∀ u p, axisDiffZ DzFwd (axisDiffX DxFwd u) p = axisDiffX DxFwd (axisDiffZ DzFwd u) p)
    (J E H : YeeField3D) (p : ℤ × ℤ × ℤ) :
    staggeredDivFwd DxFwd DyFwd DzFwd
        (yeeStaggeredStep dt μ ε DxFwd DyFwd DzFwd DxBwd DyBwd DzBwd J E H).2 p =
      staggeredDivFwd DxFwd DyFwd DzFwd H p := by
  have hdivCurl := staggeredDivFwd_staggeredCurlFwd_eq_zero hSubX hSubY hSubZ hXY hYZ hZX E p
  rw [yeeStaggeredStep_snd, staggeredDivFwd_def, axisDiffX_def, axisDiffY_def, axisDiffZ_def,
    hSubX, hSubY, hSubZ, hMulX, hMulY, hMulZ]
  rw [staggeredDivFwd_def, axisDiffX_def, axisDiffY_def, axisDiffZ_def] at hdivCurl ⊢
  linear_combination -(dt / μ) * hdivCurl

/-- General 1D nonuniform finite-difference operator on `ℤ → ℝ` with node-dependent weights
`α : ℤ → Fin m → ℝ` and integer stencil map `offset : ℤ → Fin m → ℤ`. -/
def nonuniformStencilDiff1D {m : ℕ} (α : ℤ → Fin m → ℝ) (offset : ℤ → Fin m → ℤ)
    (f : ℤ → ℝ) (i : ℤ) : ℝ := ∑ l : Fin m, α i l * f (offset i l)

theorem nonuniformStencilDiff1D_def {m : ℕ} (α : ℤ → Fin m → ℝ) (offset : ℤ → Fin m → ℤ)
    (f : ℤ → ℝ) (i : ℤ) :
    nonuniformStencilDiff1D α offset f i = ∑ l : Fin m, α i l * f (offset i l) := rfl

private lemma nonuniformStencilDiff1D_sub {m : ℕ} (α : ℤ → Fin m → ℝ) (offset : ℤ → Fin m → ℤ)
    (f g : ℤ → ℝ) (i : ℤ) : nonuniformStencilDiff1D α offset (fun t ↦ f t - g t) i =
      nonuniformStencilDiff1D α offset f i - nonuniformStencilDiff1D α offset g i := by
  simp only [nonuniformStencilDiff1D_def, mul_sub, Finset.sum_sub_distrib]

private lemma nonuniformStencilDiff1D_const_mul {m : ℕ} (α : ℤ → Fin m → ℝ)
    (offset : ℤ → Fin m → ℤ) (c : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    nonuniformStencilDiff1D α offset (fun t ↦ c * f t) i =
      c * nonuniformStencilDiff1D α offset f i := by
  rw [nonuniformStencilDiff1D_def, nonuniformStencilDiff1D_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stencil_sum_comm {m₁ m₂ : ℕ} (w₁ : Fin m₁ → ℝ) (w₂ : Fin m₂ → ℝ)
    (g : Fin m₁ → Fin m₂ → ℝ) :
    (∑ a : Fin m₁, w₁ a * ∑ b : Fin m₂, w₂ b * g a b) =
      ∑ b : Fin m₂, w₂ b * ∑ a : Fin m₁, w₁ a * g a b := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma axisDiffXY_stencil_comm {mx my : ℕ} (αx : ℤ → Fin mx → ℝ) (ox : ℤ → Fin mx → ℤ)
    (αy : ℤ → Fin my → ℝ) (oy : ℤ → Fin my → ℤ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    axisDiffX (nonuniformStencilDiff1D αx ox) (axisDiffY (nonuniformStencilDiff1D αy oy) u) p =
      axisDiffY (nonuniformStencilDiff1D αy oy)
        (axisDiffX (nonuniformStencilDiff1D αx ox) u) p := by
  simp only [axisDiffX_def, axisDiffY_def, nonuniformStencilDiff1D_def]
  exact stencil_sum_comm _ _ _

private lemma axisDiffYZ_stencil_comm {my mz : ℕ} (αy : ℤ → Fin my → ℝ) (oy : ℤ → Fin my → ℤ)
    (αz : ℤ → Fin mz → ℝ) (oz : ℤ → Fin mz → ℤ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    axisDiffY (nonuniformStencilDiff1D αy oy) (axisDiffZ (nonuniformStencilDiff1D αz oz) u) p =
      axisDiffZ (nonuniformStencilDiff1D αz oz)
        (axisDiffY (nonuniformStencilDiff1D αy oy) u) p := by
  simp only [axisDiffY_def, axisDiffZ_def, nonuniformStencilDiff1D_def]
  exact stencil_sum_comm _ _ _

private lemma axisDiffZX_stencil_comm {mz mx : ℕ} (αz : ℤ → Fin mz → ℝ) (oz : ℤ → Fin mz → ℤ)
    (αx : ℤ → Fin mx → ℝ) (ox : ℤ → Fin mx → ℤ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    axisDiffZ (nonuniformStencilDiff1D αz oz) (axisDiffX (nonuniformStencilDiff1D αx ox) u) p =
      axisDiffX (nonuniformStencilDiff1D αx ox)
        (axisDiffZ (nonuniformStencilDiff1D αz oz) u) p := by
  simp only [axisDiffZ_def, axisDiffX_def, nonuniformStencilDiff1D_def]
  exact stencil_sum_comm _ _ _

/-- **Arbitrarily high-order nonuniform rectilinear `D^+ · (D^+ × E) = 0`**: for ANY 1D
stencils along `x`, `y`, and `z` (arbitrary lengths and node-dependent weights), the discrete
forward divergence of the forward curl vanishes identically on `ℤ × ℤ × ℤ`. -/
theorem staggeredDivFwd_staggeredCurlFwd_stencil_eq_zero {mx my mz : ℕ}
    (αx : ℤ → Fin mx → ℝ) (ox : ℤ → Fin mx → ℤ) (αy : ℤ → Fin my → ℝ) (oy : ℤ → Fin my → ℤ)
    (αz : ℤ → Fin mz → ℝ) (oz : ℤ → Fin mz → ℤ) (E : YeeField3D) (p : ℤ × ℤ × ℤ) :
    staggeredDivFwd (nonuniformStencilDiff1D αx ox) (nonuniformStencilDiff1D αy oy)
        (nonuniformStencilDiff1D αz oz)
        (staggeredCurlFwd (nonuniformStencilDiff1D αx ox) (nonuniformStencilDiff1D αy oy)
          (nonuniformStencilDiff1D αz oz) E) p = 0 :=
  staggeredDivFwd_staggeredCurlFwd_eq_zero (nonuniformStencilDiff1D_sub αx ox)
    (nonuniformStencilDiff1D_sub αy oy) (nonuniformStencilDiff1D_sub αz oz)
    (axisDiffXY_stencil_comm αx ox αy oy) (axisDiffYZ_stencil_comm αy oy αz oz)
    (axisDiffZX_stencil_comm αz oz αx ox) E p

/-- **Exact magnetic divergence conservation on arbitrarily nonuniform high-order rectilinear Yee
grids**: a full leap-frog FDTD step with arbitrary 1D finite-difference stencils along each axis
preserves `staggeredDivFwd H` identically. -/
theorem yeeStaggeredStep_stencil_div_H_conserved {mx my mz mx' my' mz' : ℕ} (dt μ : ℝ)
    (ε : YeeField3D) (αx : ℤ → Fin mx → ℝ) (ox : ℤ → Fin mx → ℤ)
    (αy : ℤ → Fin my → ℝ) (oy : ℤ → Fin my → ℤ) (αz : ℤ → Fin mz → ℝ) (oz : ℤ → Fin mz → ℤ)
    (αx' : ℤ → Fin mx' → ℝ) (ox' : ℤ → Fin mx' → ℤ) (αy' : ℤ → Fin my' → ℝ)
    (oy' : ℤ → Fin my' → ℤ) (αz' : ℤ → Fin mz' → ℝ) (oz' : ℤ → Fin mz' → ℤ)
    (J E H : YeeField3D) (p : ℤ × ℤ × ℤ) :
    staggeredDivFwd (nonuniformStencilDiff1D αx ox) (nonuniformStencilDiff1D αy oy)
        (nonuniformStencilDiff1D αz oz)
        (yeeStaggeredStep dt μ ε (nonuniformStencilDiff1D αx ox) (nonuniformStencilDiff1D αy oy)
          (nonuniformStencilDiff1D αz oz) (nonuniformStencilDiff1D αx' ox')
          (nonuniformStencilDiff1D αy' oy') (nonuniformStencilDiff1D αz' oz') J E H).2 p =
      staggeredDivFwd (nonuniformStencilDiff1D αx ox) (nonuniformStencilDiff1D αy oy)
        (nonuniformStencilDiff1D αz oz) H p :=
  yeeStaggeredStep_div_H_conserved dt μ ε (nonuniformStencilDiff1D αx' ox')
    (nonuniformStencilDiff1D αy' oy') (nonuniformStencilDiff1D αz' oz')
    (nonuniformStencilDiff1D_sub αx ox) (nonuniformStencilDiff1D_sub αy oy)
    (nonuniformStencilDiff1D_sub αz oz) (nonuniformStencilDiff1D_const_mul αx ox)
    (nonuniformStencilDiff1D_const_mul αy oy) (nonuniformStencilDiff1D_const_mul αz oz)
    (axisDiffXY_stencil_comm αx ox αy oy) (axisDiffYZ_stencil_comm αy oy αz oz)
    (axisDiffZX_stencil_comm αz oz αx ox) J E H p

private lemma staggeredDivFwd_stencil_zero {mx my mz : ℕ} (αx : ℤ → Fin mx → ℝ)
    (ox : ℤ → Fin mx → ℤ) (αy : ℤ → Fin my → ℝ) (oy : ℤ → Fin my → ℤ)
    (αz : ℤ → Fin mz → ℝ) (oz : ℤ → Fin mz → ℤ) (p : ℤ × ℤ × ℤ) :
    staggeredDivFwd (nonuniformStencilDiff1D αx ox) (nonuniformStencilDiff1D αy oy)
        (nonuniformStencilDiff1D αz oz) (fun _ _ ↦ 0) p = 0 := by
  simp [staggeredDivFwd_def, axisDiffX_def, axisDiffY_def, axisDiffZ_def,
    nonuniformStencilDiff1D_def]

end YeeStaggeredFDTD

/-! ### 3. Deep-Water Numerical-Example Parameter Witnesses -/

section DeepWaterWitnesses

/-- Deep-water geometric growth example: with stretching ratio `r = 1.05 = 21 / 20`, after `40`
cells the stretching factor satisfies `(21 / 20 : ℝ) ^ 40 > 7`, so the 40th cell width exceeds
`7` times the initial cell width `dx`. -/
theorem geomGrowth_forty_cells_witness {dx : ℝ} (hdx : 0 < dx) :
    (7 : ℝ) < (21 / 20 : ℝ) ^ 40 ∧ 7 * dx < geomGridSpacing dx (21 / 20) 40 := by
  have hpow : (7 : ℝ) < (21 / 20 : ℝ) ^ 40 := by norm_num
  refine ⟨hpow, ?_⟩; rw [geomGridSpacing_def]; nlinarith

/-- Forward staggered-grid stencil offset map (`eq:gandalf`): `l ↦ i + l - L + 1` covering
`i - L + 1, …, i + L`. -/
def staggeredFwdOffset (L : ℕ) (i : ℤ) (l : Fin (2 * L)) : ℤ :=
  i + (l.val : ℤ) - (L : ℤ) + 1

theorem staggeredFwdOffset_def (L : ℕ) (i : ℤ) (l : Fin (2 * L)) :
    staggeredFwdOffset L i l = i + (l.val : ℤ) - (L : ℤ) + 1 := rfl

/-- Backward staggered-grid stencil offset map (`eq:gandalf`): `l ↦ I + l - L` covering
`I - L, …, I + L - 1`. -/
def staggeredBwdOffset (L : ℕ) (I : ℤ) (l : Fin (2 * L)) : ℤ :=
  I + (l.val : ℤ) - (L : ℤ)

theorem staggeredBwdOffset_def (L : ℕ) (I : ℤ) (l : Fin (2 * L)) :
    staggeredBwdOffset L I l = I + (l.val : ℤ) - (L : ℤ) := rfl

/-- Intended-domain witness combining the 4th-order (`L = 2`) geometrically stretched grid
(`dx = 40`, `r = 21 / 20`) with exact geometric weight scaling, horizontal uniform 4th-order
weights (`Δx = Δy = 150`), quadratic exactness resolving the 2nd-order staggered inconsistency,
strict decrease of `dirDerivMax`, and discrete `∇·H = 0` conservation across a 3D Yee step using
the concrete `eq:gandalf` forward and backward staggered offsets. -/
theorem witness_deepWater_order4_stretched_fdtd (i : ℕ) (p : ℤ × ℤ × ℤ) :
    let αxy : ℤ → Fin (2 * 2) → ℝ :=
      fun _ j ↦ vandermondeWeights (uniformStaggeredNodes 2 150) 0 ⟨1, by omega⟩ j
    let αzFwd : ℤ → Fin (2 * 2) → ℝ :=
      fun k j ↦ vandermondeWeights (geomPrimaryStencil 0 40 (21 / 20) 2 k.natAbs)
        (geomStaggeredNode 0 40 (21 / 20) (k.natAbs + 1)) ⟨1, by omega⟩ j
    let αzBwd : ℤ → Fin (2 * 2) → ℝ :=
      fun k j ↦ vandermondeWeights (geomStaggeredStencil 0 40 (21 / 20) 2 k.natAbs)
        (geomGridNode 0 40 (21 / 20) (k.natAbs + 2)) ⟨1, by omega⟩ j
    let oFwd := staggeredFwdOffset 2
    let oBwd := staggeredBwdOffset 2
    (αxy 0 ⟨2, by omega⟩ = 3 / 400 ∧ αxy 0 ⟨3, by omega⟩ = -1 / 3600) ∧
      (∀ j : Fin (2 * 2), αzFwd (i : ℤ) j =
        geomRefPrimaryFirstDerivWeight (21 / 20) 2 (by omega) j / (40 * (21 / 20 : ℝ) ^ i)) ∧
      (dirDerivMax (fun j ↦ vandermondeWeights (geomPrimaryStencil 0 40 (21 / 20) 2 (i + 1))
            (geomStaggeredNode 0 40 (21 / 20) (i + 2)) ⟨1, by omega⟩ j)
          (fun j ↦ vandermondeWeights (geomStaggeredStencil 0 40 (21 / 20) 2 (i + 1))
            (geomGridNode 0 40 (21 / 20) (i + 3)) ⟨1, by omega⟩ j) <
        dirDerivMax (fun j ↦ vandermondeWeights (geomPrimaryStencil 0 40 (21 / 20) 2 i)
            (geomStaggeredNode 0 40 (21 / 20) (i + 1)) ⟨1, by omega⟩ j)
          (fun j ↦ vandermondeWeights (geomStaggeredStencil 0 40 (21 / 20) 2 i)
            (geomGridNode 0 40 (21 / 20) (i + 2)) ⟨1, by omega⟩ j)) ∧
      (∀ t₀ a₀ a₁ a₂ : ℝ, nonuniformFirstDerivOp (geomPrimaryStencil 0 40 (21 / 20) 2 i) t₀
        (by omega) (fun t ↦ a₀ + a₁ * (t - t₀) + (a₂ / 2) * (t - t₀) ^ 2) = a₁) ∧
      staggeredDivFwd (nonuniformStencilDiff1D αxy oFwd) (nonuniformStencilDiff1D αxy oFwd)
        (nonuniformStencilDiff1D αzFwd oFwd)
        (yeeStaggeredStep 1 1 (fun _ _ ↦ 1) (nonuniformStencilDiff1D αxy oFwd)
          (nonuniformStencilDiff1D αxy oFwd) (nonuniformStencilDiff1D αzFwd oFwd)
          (nonuniformStencilDiff1D αxy oBwd) (nonuniformStencilDiff1D αxy oBwd)
          (nonuniformStencilDiff1D αzBwd oBwd) (fun _ _ ↦ 0)
          ![fun q ↦ (q.1 : ℝ) + 2 * (q.2.1 : ℝ), fun _ ↦ 1, fun q ↦ (q.2.2 : ℝ)]
          (fun _ _ ↦ 0)).2 p = 0 := by
  intro αxy αzFwd αzBwd oFwd oBwd
  have hdx : (0 : ℝ) < 40 := by norm_num
  have hr1 : (1 : ℝ) < 21 / 20 := by norm_num
  have hr0 : (0 : ℝ) < 21 / 20 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hb0, hb1⟩ := staggeredUniformWeights_two (K := ℝ)
    have hw0 := (vandermondeWeights_uniformStaggered_eq (K := ℝ) 2 (by decide)
      (by norm_num : (150 : ℝ) ≠ 0) 0).1
    have hw1 := (vandermondeWeights_uniformStaggered_eq (K := ℝ) 2 (by decide)
      (by norm_num : (150 : ℝ) ≠ 0) 1).1
    exact ⟨by
        change vandermondeWeights (uniformStaggeredNodes 2 150) 0 ⟨1, by omega⟩
            ⟨2 + (0 : Fin 2).val, by omega⟩ = 3 / 400
        rw [hw0, hb0]; simp only [Fin.val_zero]; norm_num,
      by
        change vandermondeWeights (uniformStaggeredNodes 2 150) 0 ⟨1, by omega⟩
            ⟨2 + (1 : Fin 2).val, by omega⟩ = -1 / 3600
        rw [hw1, hb1]; simp only [Fin.val_one]; norm_num⟩
  · intro j
    change vandermondeWeights (geomPrimaryStencil 0 40 (21 / 20) 2 (i : ℤ).natAbs)
        (geomStaggeredNode 0 40 (21 / 20) ((i : ℤ).natAbs + 1)) ⟨1, by omega⟩ j = _
    rw [Int.natAbs_natCast]
    exact geomPrimary_firstDerivWeight_scaling (by omega) hdx hr0 i j
  · exact geomStretched_dirDerivMax_strictAnti (L := 2) (by omega) hdx hr1 (Nat.lt_succ_self i)
  · intro t₀ a₀ a₁ a₂; exact nonuniformFirstDerivOp_quad_exact
      (geomPrimaryStencil_injective hdx hr0 2 i) (by omega) t₀ a₀ a₁ a₂ (fun _ ↦ rfl)
  · exact (yeeStaggeredStep_stencil_div_H_conserved 1 1 (fun _ _ ↦ 1) αxy oFwd αxy oFwd αzFwd oFwd
      αxy oBwd αxy oBwd αzBwd oBwd (fun _ _ ↦ 0)
      ![fun q ↦ (q.1 : ℝ) + 2 * (q.2.1 : ℝ), fun _ ↦ 1, fun q ↦ (q.2.2 : ℝ)]
      (fun _ _ ↦ 0) p).trans (staggeredDivFwd_stencil_zero αxy oFwd αxy oFwd αzFwd oFwd p)

end DeepWaterWitnesses

end Papers.arxiv_2212_00356
