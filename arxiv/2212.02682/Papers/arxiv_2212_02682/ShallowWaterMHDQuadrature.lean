module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.GeneralizedMinmod
public import PaperLib.NumericalAnalysis.FiniteVolume.PathConservative
public import Papers.arxiv_2212_02682.ShallowWaterMHDEigenstructure

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Reconstruction and Logarithmic Nonconservative Quadrature for 2D SWMHD

Formalization of the piecewise linear reconstruction, synchronized divergence-free magnetic slopes,
strict interface wave-speed separation (`\label{sec321}`–`\label{sec322}`), and exact logarithmic
cell and segment-path quadratures with removable-singularity limits for 2D
shallow water magnetohydrodynamics from Chertock, Kurganov, Redle, and Wu (`arXiv:2212.02682v1`)
under standard Lean axioms.

## Main declarations

- `swmhdPrimGrid`, `swmhdSyncSigma`, `swmhdSlopeX`, `swmhdSlopeY`, `swmhdSyncSigma_mem_Icc`,
  `swmhdSlopeX_abs_three_le`, `swmhdSlopeY_abs_four_le`, `swmhdSlopeX_three_add_swmhdSlopeY_four`,
  `swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero`.
- `swmhdReconE`, `swmhdReconW`, `swmhdReconN`, `swmhdReconS`, `swmhdConsReconE`, `swmhdConsReconW`,
  `swmhdConsReconN`, `swmhdConsReconS`, `swmhdSpeedXMinus_lt_swmhdSpeedXPlus`,
  `swmhdSpeedYMinus_lt_swmhdSpeedYPlus`.
- `swmhdCellNonconsX`, `swmhdCellNonconsY`, `swmhdPathNonconsX`, `swmhdPathNonconsY`,
  `swmhdCellNonconsX_intervalIntegral`, `swmhdCellNonconsY_intervalIntegral`,
  `swmhdPathNonconsX_intervalIntegral`, `swmhdPathNonconsY_intervalIntegral`,
  `swmhdCellNonconsX_tendsto_zero`, `swmhdCellNonconsY_tendsto_zero`,
  `swmhdPathNonconsX_tendsto_self`, `swmhdPathNonconsY_tendsto_self`.

## Source correspondence

- `main.tex` lines 940–1082 (`arXiv:2212.02682v1`):
  `\label{sec321}`, `\label{sec323}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section PrimGrid

variable {ιx ιy : Type*}

/-- Pointwise cell-center primitive state $\bm W_{j,k}$ from conservative grid `U`. -/
def swmhdPrimGrid (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  swmhdToPrim (U j k)

theorem swmhdPrimGrid_def (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdPrimGrid U j k = swmhdToPrim (U j k) := rfl

@[simp, grind =] theorem swmhdPrimGrid_apply (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy)
    (i : Fin 7) : swmhdPrimGrid U j k i = swmhdToPrim (U j k) i := rfl

end PrimGrid

section Reconstruction

variable {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

/-- Synchronized divergence-free scaling factor $\sigma_{j,k} \in [0, 1]$ comparing candidate
generalized minmod slopes of $h a$ (`3`) and $h b$ (`4`) against $A = W_{j,k,5}$ and
$B = W_{j,k,6}$. -/
def swmhdSyncSigma (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : ℝ :=
  syncDivFreeFactor
    (genMinmodSlope θ dx (W (j - 1) k 3) (W j k 3) (W (j + 1) k 3)) (W j k 5)
    (genMinmodSlope θ dy (W j (k - 1) 4) (W j k 4) (W j (k + 1) 4)) (W j k 6)

theorem swmhdSyncSigma_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSyncSigma θ dx dy W j k =
      syncDivFreeFactor
        (genMinmodSlope θ dx (W (j - 1) k 3) (W j k 3) (W (j + 1) k 3)) (W j k 5)
        (genMinmodSlope θ dy (W j (k - 1) 4) (W j k 4) (W j (k + 1) 4)) (W j k 6) := rfl

/-- Reconstructed $x$-slope $(\bm W_x)_{j,k}$: $\sigma_{j,k} A_{j,k}$ at `i = 3`, generalized
minmod elsewhere. -/
def swmhdSlopeX (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  fun i ↦ if i = 3 then swmhdSyncSigma θ dx dy W j k * W j k 5
    else genMinmodSlope θ dx (W (j - 1) k i) (W j k i) (W (j + 1) k i)

theorem swmhdSlopeX_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSlopeX θ dx dy W j k = fun i ↦ if i = 3 then swmhdSyncSigma θ dx dy W j k * W j k 5
      else genMinmodSlope θ dx (W (j - 1) k i) (W j k i) (W (j + 1) k i) := rfl

theorem swmhdSlopeX_of_ne_three (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy)
    {i : Fin 7} (hi : i ≠ 3) :
    swmhdSlopeX θ dx dy W j k i =
      genMinmodSlope θ dx (W (j - 1) k i) (W j k i) (W (j + 1) k i) := by
  simp [swmhdSlopeX_def, hi]

/-- Reconstructed $y$-slope $(\bm W_y)_{j,k}$: $\sigma_{j,k} B_{j,k}$ at `i = 4`, generalized
minmod elsewhere. -/
def swmhdSlopeY (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  fun i ↦ if i = 4 then swmhdSyncSigma θ dx dy W j k * W j k 6
    else genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i)

theorem swmhdSlopeY_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSlopeY θ dx dy W j k = fun i ↦ if i = 4 then swmhdSyncSigma θ dx dy W j k * W j k 6
      else genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i) := rfl

theorem swmhdSlopeY_of_ne_four (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy)
    {i : Fin 7} (hi : i ≠ 4) :
    swmhdSlopeY θ dx dy W j k i =
      genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i) := by
  simp [swmhdSlopeY_def, hi]

section SlopeSimp
variable (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy)
@[simp, grind =] theorem swmhdSlopeX_zero : swmhdSlopeX θ dx dy W j k 0 =
    genMinmodSlope θ dx (W (j - 1) k 0) (W j k 0) (W (j + 1) k 0) := rfl
@[simp, grind =] theorem swmhdSlopeX_one : swmhdSlopeX θ dx dy W j k 1 =
    genMinmodSlope θ dx (W (j - 1) k 1) (W j k 1) (W (j + 1) k 1) := rfl
@[simp, grind =] theorem swmhdSlopeX_two : swmhdSlopeX θ dx dy W j k 2 =
    genMinmodSlope θ dx (W (j - 1) k 2) (W j k 2) (W (j + 1) k 2) := rfl
@[simp, grind =] theorem swmhdSlopeX_three :
    swmhdSlopeX θ dx dy W j k 3 = swmhdSyncSigma θ dx dy W j k * W j k 5 := rfl
@[simp, grind =] theorem swmhdSlopeX_four : swmhdSlopeX θ dx dy W j k 4 =
    genMinmodSlope θ dx (W (j - 1) k 4) (W j k 4) (W (j + 1) k 4) := rfl
@[simp, grind =] theorem swmhdSlopeX_five : swmhdSlopeX θ dx dy W j k 5 =
    genMinmodSlope θ dx (W (j - 1) k 5) (W j k 5) (W (j + 1) k 5) := rfl
@[simp, grind =] theorem swmhdSlopeX_six : swmhdSlopeX θ dx dy W j k 6 =
    genMinmodSlope θ dx (W (j - 1) k 6) (W j k 6) (W (j + 1) k 6) := rfl
@[simp, grind =] theorem swmhdSlopeY_zero : swmhdSlopeY θ dx dy W j k 0 =
    genMinmodSlope θ dy (W j (k - 1) 0) (W j k 0) (W j (k + 1) 0) := rfl
@[simp, grind =] theorem swmhdSlopeY_one : swmhdSlopeY θ dx dy W j k 1 =
    genMinmodSlope θ dy (W j (k - 1) 1) (W j k 1) (W j (k + 1) 1) := rfl
@[simp, grind =] theorem swmhdSlopeY_two : swmhdSlopeY θ dx dy W j k 2 =
    genMinmodSlope θ dy (W j (k - 1) 2) (W j k 2) (W j (k + 1) 2) := rfl
@[simp, grind =] theorem swmhdSlopeY_three : swmhdSlopeY θ dx dy W j k 3 =
    genMinmodSlope θ dy (W j (k - 1) 3) (W j k 3) (W j (k + 1) 3) := rfl
@[simp, grind =] theorem swmhdSlopeY_four :
    swmhdSlopeY θ dx dy W j k 4 = swmhdSyncSigma θ dx dy W j k * W j k 6 := rfl
@[simp, grind =] theorem swmhdSlopeY_five : swmhdSlopeY θ dx dy W j k 5 =
    genMinmodSlope θ dy (W j (k - 1) 5) (W j k 5) (W j (k + 1) 5) := rfl
@[simp, grind =] theorem swmhdSlopeY_six : swmhdSlopeY θ dx dy W j k 6 =
    genMinmodSlope θ dy (W j (k - 1) 6) (W j k 6) (W j (k + 1) 6) := rfl
end SlopeSimp

/-- The synchronized scaling factor `swmhdSyncSigma` always lies in $[0, 1]$. -/
theorem swmhdSyncSigma_mem_Icc (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSyncSigma θ dx dy W j k ∈ Set.Icc 0 1 := syncDivFreeFactor_mem_Icc _ _ _ _

theorem swmhdSyncSigma_nonneg (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    0 ≤ swmhdSyncSigma θ dx dy W j k := (swmhdSyncSigma_mem_Icc θ dx dy W j k).1

theorem swmhdSyncSigma_le_one (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSyncSigma θ dx dy W j k ≤ 1 := (swmhdSyncSigma_mem_Icc θ dx dy W j k).2

/-- Magnitude clamping of the synchronized $x$-slope of $h a$ by its candidate slope. -/
theorem swmhdSlopeX_abs_three_le (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    |swmhdSlopeX θ dx dy W j k 3| ≤
      |genMinmodSlope θ dx (W (j - 1) k 3) (W j k 3) (W (j + 1) k 3)| :=
  abs_syncDivFreeFactor_mul_left_le _ _ _ _

/-- Magnitude clamping of the synchronized $y$-slope of $h b$ by its candidate slope. -/
theorem swmhdSlopeY_abs_four_le (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    |swmhdSlopeY θ dx dy W j k 4| ≤
      |genMinmodSlope θ dy (W j (k - 1) 4) (W j k 4) (W j (k + 1) 4)| :=
  abs_syncDivFreeFactor_mul_right_le _ _ _ _

/-- Exact discrete magnetic divergence factorization:
$((ha)_x)_{j,k} + ((hb)_y)_{j,k} = \sigma_{j,k} (A_{j,k} + B_{j,k})$. -/
theorem swmhdSlopeX_three_add_swmhdSlopeY_four (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ)
    (j : ιx) (k : ιy) :
    swmhdSlopeX θ dx dy W j k 3 + swmhdSlopeY θ dx dy W j k 4 =
      swmhdSyncSigma θ dx dy W j k * (W j k 5 + W j k 6) := by
  rw [swmhdSlopeX_three, swmhdSlopeY_four, ← mul_add]

/-- Local discrete divergence-free slope cancellation whenever $A_{j,k} + B_{j,k} = 0$. -/
theorem swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero (θ dx dy : ℝ) {W : ιx → ιy → Fin 7 → ℝ}
    {j : ιx} {k : ιy} (hAB : W j k 5 + W j k 6 = 0) :
    swmhdSlopeX θ dx dy W j k 3 + swmhdSlopeY θ dx dy W j k 4 = 0 := by
  rw [swmhdSlopeX_three_add_swmhdSlopeY_four, hAB, mul_zero]

@[simp] theorem swmhdSyncSigma_const (θ dx dy : ℝ) (W₀ : Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSyncSigma θ dx dy (fun _ _ ↦ W₀) j k = 0 := by
  rw [swmhdSyncSigma_def, genMinmodSlope_const, genMinmodSlope_const, syncDivFreeFactor_def,
    syncSlopeRatio_zero_left, syncSlopeRatio_zero_left, min_self, min_eq_right zero_le_one]

@[simp] theorem swmhdSlopeX_const (θ dx dy : ℝ) (W₀ : Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSlopeX θ dx dy (fun _ _ ↦ W₀) j k = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem swmhdSlopeY_const (θ dx dy : ℝ) (W₀ : Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdSlopeY θ dx dy (fun _ _ ↦ W₀) j k = 0 := by ext i; fin_cases i <;> simp

/-- East cell-interface reconstruction state $\bm W^{\mathrm{E}}_{j,k}$. -/
def swmhdReconE (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  reconEast dx (W j k) (swmhdSlopeX θ dx dy W j k)
theorem swmhdReconE_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdReconE θ dx dy W j k = reconEast dx (W j k) (swmhdSlopeX θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdReconE_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx)
    (k : ιy) (i : Fin 7) :
    swmhdReconE θ dx dy W j k i = W j k i + (dx / 2) * swmhdSlopeX θ dx dy W j k i := by
  rw [swmhdReconE_def, reconEast_def]; rfl
/-- West cell-interface reconstruction state $\bm W^{\mathrm{W}}_{j,k}$. -/
def swmhdReconW (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  reconWest dx (W j k) (swmhdSlopeX θ dx dy W j k)
theorem swmhdReconW_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdReconW θ dx dy W j k = reconWest dx (W j k) (swmhdSlopeX θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdReconW_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx)
    (k : ιy) (i : Fin 7) :
    swmhdReconW θ dx dy W j k i = W j k i - (dx / 2) * swmhdSlopeX θ dx dy W j k i := by
  rw [swmhdReconW_def, reconWest_def]; rfl
/-- North cell-interface reconstruction state $\bm W^{\mathrm{N}}_{j,k}$. -/
def swmhdReconN (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  reconNorth dy (W j k) (swmhdSlopeY θ dx dy W j k)
theorem swmhdReconN_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdReconN θ dx dy W j k = reconNorth dy (W j k) (swmhdSlopeY θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdReconN_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx)
    (k : ιy) (i : Fin 7) :
    swmhdReconN θ dx dy W j k i = W j k i + (dy / 2) * swmhdSlopeY θ dx dy W j k i := by
  rw [swmhdReconN_def, reconNorth_def]; rfl
/-- South cell-interface reconstruction state $\bm W^{\mathrm{S}}_{j,k}$. -/
def swmhdReconS (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  reconSouth dy (W j k) (swmhdSlopeY θ dx dy W j k)
theorem swmhdReconS_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdReconS θ dx dy W j k = reconSouth dy (W j k) (swmhdSlopeY θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdReconS_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx)
    (k : ιy) (i : Fin 7) :
    swmhdReconS θ dx dy W j k i = W j k i - (dy / 2) * swmhdSlopeY θ dx dy W j k i := by
  rw [swmhdReconS_def, reconSouth_def]; rfl

/-- Conservative East interface state $\bm U^{\mathrm{E}}_{j,k}$. -/
def swmhdConsReconE (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  swmhdOfPrim (swmhdReconE θ dx dy W j k)
theorem swmhdConsReconE_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdConsReconE θ dx dy W j k = swmhdOfPrim (swmhdReconE θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdConsReconE_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 7) :
    swmhdConsReconE θ dx dy W j k i = swmhdOfPrim (swmhdReconE θ dx dy W j k) i := rfl
/-- Conservative West interface state $\bm U^{\mathrm{W}}_{j,k}$. -/
def swmhdConsReconW (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  swmhdOfPrim (swmhdReconW θ dx dy W j k)
theorem swmhdConsReconW_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdConsReconW θ dx dy W j k = swmhdOfPrim (swmhdReconW θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdConsReconW_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 7) :
    swmhdConsReconW θ dx dy W j k i = swmhdOfPrim (swmhdReconW θ dx dy W j k) i := rfl
/-- Conservative North interface state $\bm U^{\mathrm{N}}_{j,k}$. -/
def swmhdConsReconN (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  swmhdOfPrim (swmhdReconN θ dx dy W j k)
theorem swmhdConsReconN_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdConsReconN θ dx dy W j k = swmhdOfPrim (swmhdReconN θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdConsReconN_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 7) :
    swmhdConsReconN θ dx dy W j k i = swmhdOfPrim (swmhdReconN θ dx dy W j k) i := rfl
/-- Conservative South interface state $\bm U^{\mathrm{S}}_{j,k}$. -/
def swmhdConsReconS (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  swmhdOfPrim (swmhdReconS θ dx dy W j k)
theorem swmhdConsReconS_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdConsReconS θ dx dy W j k = swmhdOfPrim (swmhdReconS θ dx dy W j k) := rfl
@[simp, grind =] theorem swmhdConsReconS_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 7 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 7) :
    swmhdConsReconS θ dx dy W j k i = swmhdOfPrim (swmhdReconS θ dx dy W j k) i := rfl

/-- Strict water-depth positivity preservation at East interface $h^{\mathrm{E}}_{j,k} > 0$. -/
theorem swmhdReconE_zero_pos (dy : ℝ) {θ dx : ℝ} {W : ιx → ιy → Fin 7 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hL : 0 < W (j - 1) k 0) (hC : 0 < W j k 0) (hR : 0 < W (j + 1) k 0) :
    0 < swmhdReconE θ dx dy W j k 0 := by
  rw [swmhdReconE_apply, swmhdSlopeX_zero]; exact genMinmod_right_pos hθ0 hθ2 hdx hL hC hR
/-- Strict water-depth positivity preservation at West interface $h^{\mathrm{W}}_{j,k} > 0$. -/
theorem swmhdReconW_zero_pos (dy : ℝ) {θ dx : ℝ} {W : ιx → ιy → Fin 7 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hL : 0 < W (j - 1) k 0) (hC : 0 < W j k 0) (hR : 0 < W (j + 1) k 0) :
    0 < swmhdReconW θ dx dy W j k 0 := by
  rw [swmhdReconW_apply, swmhdSlopeX_zero]; exact genMinmod_left_pos hθ0 hθ2 hdx hL hC hR
/-- Strict water-depth positivity preservation at North interface $h^{\mathrm{N}}_{j,k} > 0$. -/
theorem swmhdReconN_zero_pos (dx : ℝ) {θ dy : ℝ} {W : ιx → ιy → Fin 7 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hS : 0 < W j (k - 1) 0) (hC : 0 < W j k 0) (hN : 0 < W j (k + 1) 0) :
    0 < swmhdReconN θ dx dy W j k 0 := by
  rw [swmhdReconN_apply, swmhdSlopeY_zero]; exact genMinmod_right_pos hθ0 hθ2 hdy hS hC hN
/-- Strict water-depth positivity preservation at South interface $h^{\mathrm{S}}_{j,k} > 0$. -/
theorem swmhdReconS_zero_pos (dx : ℝ) {θ dy : ℝ} {W : ιx → ιy → Fin 7 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hS : 0 < W j (k - 1) 0) (hC : 0 < W j k 0) (hN : 0 < W j (k + 1) 0) :
    0 < swmhdReconS θ dx dy W j k 0 := by
  rw [swmhdReconS_apply, swmhdSlopeY_zero]; exact genMinmod_left_pos hθ0 hθ2 hdy hS hC hN

end Reconstruction

section SpeedSeparation

/-- Strict positivity of the magneto-gravity wave speed $\sqrt{a_n^2 + g h}$ ($g, h > 0$). -/
theorem swmhdMagGravSpeed_pos {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (an : ℝ) :
    0 < swmhdMagGravSpeed g h an := by
  rw [swmhdMagGravSpeed_def]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg an) (mul_pos hg hh))

/-- Strict speed separation $s^- < s^+$ whenever the left wave speed $c_L > 0$. -/
theorem swmhdSpeedMinus_lt_swmhdSpeedPlus_of_left (uL : ℝ) {cL : ℝ} (uR cR : ℝ) (hcL : 0 < cL) :
    swmhdSpeedMinus uL cL uR cR < swmhdSpeedPlus uL cL uR cR := by
  rw [swmhdSpeedMinus_def, swmhdSpeedPlus_def]
  have h1 := (min_le_left (min (uL - cL) (uR - cR)) 0).trans (min_le_left _ _)
  have h2 := (le_max_left (uL + cL) (uR + cR)).trans (le_max_left _ 0)
  linarith

/-- Strict speed separation $s^- < s^+$ whenever the right wave speed $c_R > 0$. -/
theorem swmhdSpeedMinus_lt_swmhdSpeedPlus_of_right (uL cL uR : ℝ) {cR : ℝ} (hcR : 0 < cR) :
    swmhdSpeedMinus uL cL uR cR < swmhdSpeedPlus uL cL uR cR := by
  rw [swmhdSpeedMinus_def, swmhdSpeedPlus_def]
  have h1 := (min_le_left (min (uL - cL) (uR - cR)) 0).trans (min_le_right _ _)
  have h2 := (le_max_right (uL + cL) (uR + cR)).trans (le_max_left _ 0)
  linarith

/-- Strict $x$-interface speed separation $s^- < s^+$ when $g > 0$ and $h^{\mathrm{E}} > 0$. -/
theorem swmhdSpeedXMinus_lt_swmhdSpeedXPlus {g : ℝ} {WE : Fin 7 → ℝ} (WW : Fin 7 → ℝ)
    (hg : 0 < g) (hWE : 0 < WE 0) : swmhdSpeedXMinus g WE WW < swmhdSpeedXPlus g WE WW :=
  swmhdSpeedMinus_lt_swmhdSpeedPlus_of_left _ _ _ (swmhdMagGravSpeed_pos hg hWE _)
/-- Strict $x$-interface speed separation $s^- < s^+$ when $g > 0$ and $h^{\mathrm{W}} > 0$. -/
theorem swmhdSpeedXMinus_lt_swmhdSpeedXPlus_of_right {g : ℝ} (WE : Fin 7 → ℝ) {WW : Fin 7 → ℝ}
    (hg : 0 < g) (hWW : 0 < WW 0) : swmhdSpeedXMinus g WE WW < swmhdSpeedXPlus g WE WW :=
  swmhdSpeedMinus_lt_swmhdSpeedPlus_of_right _ _ _ (swmhdMagGravSpeed_pos hg hWW _)
theorem swmhdSpeedXPlus_sub_swmhdSpeedXMinus_ne_zero {g : ℝ} {WE : Fin 7 → ℝ} (WW : Fin 7 → ℝ)
    (hg : 0 < g) (hWE : 0 < WE 0) : swmhdSpeedXPlus g WE WW - swmhdSpeedXMinus g WE WW ≠ 0 :=
  sub_ne_zero.mpr (swmhdSpeedXMinus_lt_swmhdSpeedXPlus WW hg hWE).ne'
/-- Strict $y$-interface speed separation $s^- < s^+$ when $g > 0$ and $h^{\mathrm{N}} > 0$. -/
theorem swmhdSpeedYMinus_lt_swmhdSpeedYPlus {g : ℝ} {WN : Fin 7 → ℝ} (WS : Fin 7 → ℝ)
    (hg : 0 < g) (hWN : 0 < WN 0) : swmhdSpeedYMinus g WN WS < swmhdSpeedYPlus g WN WS :=
  swmhdSpeedMinus_lt_swmhdSpeedPlus_of_left _ _ _ (swmhdMagGravSpeed_pos hg hWN _)
/-- Strict $y$-interface speed separation $s^- < s^+$ when $g > 0$ and $h^{\mathrm{S}} > 0$. -/
theorem swmhdSpeedYMinus_lt_swmhdSpeedYPlus_of_right {g : ℝ} (WN : Fin 7 → ℝ) {WS : Fin 7 → ℝ}
    (hg : 0 < g) (hWS : 0 < WS 0) : swmhdSpeedYMinus g WN WS < swmhdSpeedYPlus g WN WS :=
  swmhdSpeedMinus_lt_swmhdSpeedPlus_of_right _ _ _ (swmhdMagGravSpeed_pos hg hWS _)
theorem swmhdSpeedYPlus_sub_swmhdSpeedYMinus_ne_zero {g : ℝ} {WN : Fin 7 → ℝ} (WS : Fin 7 → ℝ)
    (hg : 0 < g) (hWN : 0 < WN 0) : swmhdSpeedYPlus g WN WS - swmhdSpeedYMinus g WN WS ≠ 0 :=
  sub_ne_zero.mpr (swmhdSpeedYMinus_lt_swmhdSpeedYPlus WS hg hWN).ne'

end SpeedSeparation

/-! ### 2. Exact Logarithmic Nonconservative Cell and Path Discretizations -/

section NonconservativeQuadrature

/-- Closed-form $x$-directional cell nonconservative vector $\bm Q_{j,k}$. -/
def swmhdCellNonconsX (dx : ℝ) (W Wx : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, -Wx 3 * affineRatioCellQuad dx (W 0) (Wx 0) (W 3) (Wx 3),
    -Wx 3 * affineRatioCellQuad dx (W 0) (Wx 0) (W 4) (Wx 4),
    -W 1 * Wx 3 * dx, -W 2 * Wx 3 * dx, 0, 0]
theorem swmhdCellNonconsX_def (dx : ℝ) (W Wx : Fin 7 → ℝ) : swmhdCellNonconsX dx W Wx =
    ![0, -Wx 3 * affineRatioCellQuad dx (W 0) (Wx 0) (W 3) (Wx 3),
      -Wx 3 * affineRatioCellQuad dx (W 0) (Wx 0) (W 4) (Wx 4),
      -W 1 * Wx 3 * dx, -W 2 * Wx 3 * dx, 0, 0] := rfl
section CellNonconsXSimp
variable (dx : ℝ) (W Wx : Fin 7 → ℝ)
@[simp, grind =] theorem swmhdCellNonconsX_zero : swmhdCellNonconsX dx W Wx 0 = 0 := rfl
@[simp, grind =] theorem swmhdCellNonconsX_one :
    swmhdCellNonconsX dx W Wx 1 = -Wx 3 * affineRatioCellQuad dx (W 0) (Wx 0) (W 3) (Wx 3) := rfl
@[simp, grind =] theorem swmhdCellNonconsX_two :
    swmhdCellNonconsX dx W Wx 2 = -Wx 3 * affineRatioCellQuad dx (W 0) (Wx 0) (W 4) (Wx 4) := rfl
@[simp, grind =] theorem swmhdCellNonconsX_three :
    swmhdCellNonconsX dx W Wx 3 = -W 1 * Wx 3 * dx := rfl
@[simp, grind =] theorem swmhdCellNonconsX_four :
    swmhdCellNonconsX dx W Wx 4 = -W 2 * Wx 3 * dx := rfl
@[simp, grind =] theorem swmhdCellNonconsX_five : swmhdCellNonconsX dx W Wx 5 = 0 := rfl
@[simp, grind =] theorem swmhdCellNonconsX_six : swmhdCellNonconsX dx W Wx 6 = 0 := rfl
end CellNonconsXSimp
theorem swmhdCellNonconsX_one_of_eq_zero (dx : ℝ) (W : Fin 7 → ℝ) {Wx : Fin 7 → ℝ}
    (hhx : Wx 0 = 0) : swmhdCellNonconsX dx W Wx 1 = -(W 3 / W 0) * Wx 3 * dx := by
  rw [swmhdCellNonconsX_one, affineRatioCellQuad_of_eq_zero hhx]; ring
theorem swmhdCellNonconsX_one_of_ne_zero (dx : ℝ) (W : Fin 7 → ℝ) {Wx : Fin 7 → ℝ}
    (hhx : Wx 0 ≠ 0) : swmhdCellNonconsX dx W Wx 1 = -Wx 3 * (((W 3 * Wx 0 - W 0 * Wx 3) /
      Wx 0 ^ 2) * Real.log (reconEast dx (W 0) (Wx 0) / reconWest dx (W 0) (Wx 0)) +
      Wx 3 * dx / Wx 0) := by rw [swmhdCellNonconsX_one, affineRatioCellQuad_of_ne_zero hhx]
theorem swmhdCellNonconsX_two_of_eq_zero (dx : ℝ) (W : Fin 7 → ℝ) {Wx : Fin 7 → ℝ}
    (hhx : Wx 0 = 0) : swmhdCellNonconsX dx W Wx 2 = -(W 4 / W 0) * Wx 3 * dx := by
  rw [swmhdCellNonconsX_two, affineRatioCellQuad_of_eq_zero hhx]; ring
theorem swmhdCellNonconsX_two_of_ne_zero (dx : ℝ) (W : Fin 7 → ℝ) {Wx : Fin 7 → ℝ}
    (hhx : Wx 0 ≠ 0) : swmhdCellNonconsX dx W Wx 2 = -Wx 3 * (((W 4 * Wx 0 - W 0 * Wx 4) /
      Wx 0 ^ 2) * Real.log (reconEast dx (W 0) (Wx 0) / reconWest dx (W 0) (Wx 0)) +
      Wx 4 * dx / Wx 0) := by rw [swmhdCellNonconsX_two, affineRatioCellQuad_of_ne_zero hhx]
@[simp, grind =] theorem swmhdCellNonconsX_zero_slope (dx : ℝ) (W : Fin 7 → ℝ) :
    swmhdCellNonconsX dx W 0 = 0 := by ext i; fin_cases i <;> simp

/-- Closed-form $y$-directional cell nonconservative vector $\bm R_{j,k}$. -/
def swmhdCellNonconsY (dy : ℝ) (W Wy : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, -Wy 4 * affineRatioCellQuad dy (W 0) (Wy 0) (W 3) (Wy 3),
    -Wy 4 * affineRatioCellQuad dy (W 0) (Wy 0) (W 4) (Wy 4),
    -W 1 * Wy 4 * dy, -W 2 * Wy 4 * dy, 0, 0]
theorem swmhdCellNonconsY_def (dy : ℝ) (W Wy : Fin 7 → ℝ) : swmhdCellNonconsY dy W Wy =
    ![0, -Wy 4 * affineRatioCellQuad dy (W 0) (Wy 0) (W 3) (Wy 3),
      -Wy 4 * affineRatioCellQuad dy (W 0) (Wy 0) (W 4) (Wy 4),
      -W 1 * Wy 4 * dy, -W 2 * Wy 4 * dy, 0, 0] := rfl
section CellNonconsYSimp
variable (dy : ℝ) (W Wy : Fin 7 → ℝ)
@[simp, grind =] theorem swmhdCellNonconsY_zero : swmhdCellNonconsY dy W Wy 0 = 0 := rfl
@[simp, grind =] theorem swmhdCellNonconsY_one :
    swmhdCellNonconsY dy W Wy 1 = -Wy 4 * affineRatioCellQuad dy (W 0) (Wy 0) (W 3) (Wy 3) := rfl
@[simp, grind =] theorem swmhdCellNonconsY_two :
    swmhdCellNonconsY dy W Wy 2 = -Wy 4 * affineRatioCellQuad dy (W 0) (Wy 0) (W 4) (Wy 4) := rfl
@[simp, grind =] theorem swmhdCellNonconsY_three :
    swmhdCellNonconsY dy W Wy 3 = -W 1 * Wy 4 * dy := rfl
@[simp, grind =] theorem swmhdCellNonconsY_four :
    swmhdCellNonconsY dy W Wy 4 = -W 2 * Wy 4 * dy := rfl
@[simp, grind =] theorem swmhdCellNonconsY_five : swmhdCellNonconsY dy W Wy 5 = 0 := rfl
@[simp, grind =] theorem swmhdCellNonconsY_six : swmhdCellNonconsY dy W Wy 6 = 0 := rfl
end CellNonconsYSimp
theorem swmhdCellNonconsY_one_of_eq_zero (dy : ℝ) (W : Fin 7 → ℝ) {Wy : Fin 7 → ℝ}
    (hhy : Wy 0 = 0) : swmhdCellNonconsY dy W Wy 1 = -(W 3 / W 0) * Wy 4 * dy := by
  rw [swmhdCellNonconsY_one, affineRatioCellQuad_of_eq_zero hhy]; ring
theorem swmhdCellNonconsY_one_of_ne_zero (dy : ℝ) (W : Fin 7 → ℝ) {Wy : Fin 7 → ℝ}
    (hhy : Wy 0 ≠ 0) : swmhdCellNonconsY dy W Wy 1 = -Wy 4 * (((W 3 * Wy 0 - W 0 * Wy 3) /
      Wy 0 ^ 2) * Real.log (reconNorth dy (W 0) (Wy 0) / reconSouth dy (W 0) (Wy 0)) +
      Wy 3 * dy / Wy 0) := by
  rw [swmhdCellNonconsY_one, affineRatioCellQuad_of_ne_zero hhy,
    reconEast_def, reconNorth_def, reconWest_def, reconSouth_def]
theorem swmhdCellNonconsY_two_of_eq_zero (dy : ℝ) (W : Fin 7 → ℝ) {Wy : Fin 7 → ℝ}
    (hhy : Wy 0 = 0) : swmhdCellNonconsY dy W Wy 2 = -(W 4 / W 0) * Wy 4 * dy := by
  rw [swmhdCellNonconsY_two, affineRatioCellQuad_of_eq_zero hhy]; ring
theorem swmhdCellNonconsY_two_of_ne_zero (dy : ℝ) (W : Fin 7 → ℝ) {Wy : Fin 7 → ℝ}
    (hhy : Wy 0 ≠ 0) : swmhdCellNonconsY dy W Wy 2 = -Wy 4 * (((W 4 * Wy 0 - W 0 * Wy 4) /
      Wy 0 ^ 2) * Real.log (reconNorth dy (W 0) (Wy 0) / reconSouth dy (W 0) (Wy 0)) +
      Wy 4 * dy / Wy 0) := by
  rw [swmhdCellNonconsY_two, affineRatioCellQuad_of_ne_zero hhy,
    reconEast_def, reconNorth_def, reconWest_def, reconSouth_def]
@[simp, grind =] theorem swmhdCellNonconsY_zero_slope (dy : ℝ) (W : Fin 7 → ℝ) :
    swmhdCellNonconsY dy W 0 = 0 := by ext i; fin_cases i <;> simp

/-- Closed-form $x$-interface linear-path nonconservative vector $\bm Q_{\bm\Psi, j+1/2, k}$. -/
def swmhdPathNonconsX (WE WW : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, -(WW 3 - WE 3) * affineRatioPathQuad (WE 0) (WW 0) (WE 3) (WW 3),
    -(WW 3 - WE 3) * affineRatioPathQuad (WE 0) (WW 0) (WE 4) (WW 4),
    -(1 / 2) * (WE 1 + WW 1) * (WW 3 - WE 3), -(1 / 2) * (WE 2 + WW 2) * (WW 3 - WE 3), 0, 0]
theorem swmhdPathNonconsX_def (WE WW : Fin 7 → ℝ) : swmhdPathNonconsX WE WW =
    ![0, -(WW 3 - WE 3) * affineRatioPathQuad (WE 0) (WW 0) (WE 3) (WW 3),
      -(WW 3 - WE 3) * affineRatioPathQuad (WE 0) (WW 0) (WE 4) (WW 4),
      -(1 / 2) * (WE 1 + WW 1) * (WW 3 - WE 3),
      -(1 / 2) * (WE 2 + WW 2) * (WW 3 - WE 3), 0, 0] := rfl
section PathNonconsXSimp
variable (WE WW : Fin 7 → ℝ)
@[simp, grind =] theorem swmhdPathNonconsX_zero : swmhdPathNonconsX WE WW 0 = 0 := rfl
@[simp, grind =] theorem swmhdPathNonconsX_one : swmhdPathNonconsX WE WW 1 =
    -(WW 3 - WE 3) * affineRatioPathQuad (WE 0) (WW 0) (WE 3) (WW 3) := rfl
@[simp, grind =] theorem swmhdPathNonconsX_two : swmhdPathNonconsX WE WW 2 =
    -(WW 3 - WE 3) * affineRatioPathQuad (WE 0) (WW 0) (WE 4) (WW 4) := rfl
@[simp, grind =] theorem swmhdPathNonconsX_three :
    swmhdPathNonconsX WE WW 3 = -(1 / 2) * (WE 1 + WW 1) * (WW 3 - WE 3) := rfl
@[simp, grind =] theorem swmhdPathNonconsX_four :
    swmhdPathNonconsX WE WW 4 = -(1 / 2) * (WE 2 + WW 2) * (WW 3 - WE 3) := rfl
@[simp, grind =] theorem swmhdPathNonconsX_five : swmhdPathNonconsX WE WW 5 = 0 := rfl
@[simp, grind =] theorem swmhdPathNonconsX_six : swmhdPathNonconsX WE WW 6 = 0 := rfl
end PathNonconsXSimp
theorem swmhdPathNonconsX_one_of_sub_eq_zero {WE WW : Fin 7 → ℝ} (hh : WW 0 - WE 0 = 0) :
    swmhdPathNonconsX WE WW 1 = -(1 / 2) * (WE 3 / WE 0 + WW 3 / WW 0) * (WW 3 - WE 3) := by
  rw [swmhdPathNonconsX_one, affineRatioPathQuad_of_sub_eq_zero hh]; ring
theorem swmhdPathNonconsX_one_of_sub_ne_zero {WE WW : Fin 7 → ℝ} (hh : WW 0 - WE 0 ≠ 0) :
    swmhdPathNonconsX WE WW 1 = -(WW 3 - WE 3) * (((WE 3 * (WW 0 - WE 0) - WE 0 *
      (WW 3 - WE 3)) / (WW 0 - WE 0) ^ 2) * Real.log (WW 0 / WE 0) +
      (WW 3 - WE 3) / (WW 0 - WE 0)) := by
  rw [swmhdPathNonconsX_one, affineRatioPathQuad_of_sub_ne_zero hh]
theorem swmhdPathNonconsX_two_of_sub_eq_zero {WE WW : Fin 7 → ℝ} (hh : WW 0 - WE 0 = 0) :
    swmhdPathNonconsX WE WW 2 = -(1 / 2) * (WE 4 / WE 0 + WW 4 / WW 0) * (WW 3 - WE 3) := by
  rw [swmhdPathNonconsX_two, affineRatioPathQuad_of_sub_eq_zero hh]; ring
theorem swmhdPathNonconsX_two_of_sub_ne_zero {WE WW : Fin 7 → ℝ} (hh : WW 0 - WE 0 ≠ 0) :
    swmhdPathNonconsX WE WW 2 = -(WW 3 - WE 3) * (((WE 4 * (WW 0 - WE 0) - WE 0 *
      (WW 4 - WE 4)) / (WW 0 - WE 0) ^ 2) * Real.log (WW 0 / WE 0) +
      (WW 4 - WE 4) / (WW 0 - WE 0)) := by
  rw [swmhdPathNonconsX_two, affineRatioPathQuad_of_sub_ne_zero hh]
@[simp, grind =] theorem swmhdPathNonconsX_self (W : Fin 7 → ℝ) :
    swmhdPathNonconsX W W = 0 := by ext i; fin_cases i <;> simp

/-- Closed-form $y$-interface linear-path nonconservative vector $\bm R_{\bm\Psi, j, k+1/2}$. -/
def swmhdPathNonconsY (WN WS : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, -(WS 4 - WN 4) * affineRatioPathQuad (WN 0) (WS 0) (WN 3) (WS 3),
    -(WS 4 - WN 4) * affineRatioPathQuad (WN 0) (WS 0) (WN 4) (WS 4),
    -(1 / 2) * (WN 1 + WS 1) * (WS 4 - WN 4), -(1 / 2) * (WN 2 + WS 2) * (WS 4 - WN 4), 0, 0]
theorem swmhdPathNonconsY_def (WN WS : Fin 7 → ℝ) : swmhdPathNonconsY WN WS =
    ![0, -(WS 4 - WN 4) * affineRatioPathQuad (WN 0) (WS 0) (WN 3) (WS 3),
      -(WS 4 - WN 4) * affineRatioPathQuad (WN 0) (WS 0) (WN 4) (WS 4),
      -(1 / 2) * (WN 1 + WS 1) * (WS 4 - WN 4),
      -(1 / 2) * (WN 2 + WS 2) * (WS 4 - WN 4), 0, 0] := rfl
section PathNonconsYSimp
variable (WN WS : Fin 7 → ℝ)
@[simp, grind =] theorem swmhdPathNonconsY_zero : swmhdPathNonconsY WN WS 0 = 0 := rfl
@[simp, grind =] theorem swmhdPathNonconsY_one : swmhdPathNonconsY WN WS 1 =
    -(WS 4 - WN 4) * affineRatioPathQuad (WN 0) (WS 0) (WN 3) (WS 3) := rfl
@[simp, grind =] theorem swmhdPathNonconsY_two : swmhdPathNonconsY WN WS 2 =
    -(WS 4 - WN 4) * affineRatioPathQuad (WN 0) (WS 0) (WN 4) (WS 4) := rfl
@[simp, grind =] theorem swmhdPathNonconsY_three :
    swmhdPathNonconsY WN WS 3 = -(1 / 2) * (WN 1 + WS 1) * (WS 4 - WN 4) := rfl
@[simp, grind =] theorem swmhdPathNonconsY_four :
    swmhdPathNonconsY WN WS 4 = -(1 / 2) * (WN 2 + WS 2) * (WS 4 - WN 4) := rfl
@[simp, grind =] theorem swmhdPathNonconsY_five : swmhdPathNonconsY WN WS 5 = 0 := rfl
@[simp, grind =] theorem swmhdPathNonconsY_six : swmhdPathNonconsY WN WS 6 = 0 := rfl
end PathNonconsYSimp
theorem swmhdPathNonconsY_one_of_sub_eq_zero {WN WS : Fin 7 → ℝ} (hh : WS 0 - WN 0 = 0) :
    swmhdPathNonconsY WN WS 1 = -(1 / 2) * (WN 3 / WN 0 + WS 3 / WS 0) * (WS 4 - WN 4) := by
  rw [swmhdPathNonconsY_one, affineRatioPathQuad_of_sub_eq_zero hh]; ring
theorem swmhdPathNonconsY_one_of_sub_ne_zero {WN WS : Fin 7 → ℝ} (hh : WS 0 - WN 0 ≠ 0) :
    swmhdPathNonconsY WN WS 1 = -(WS 4 - WN 4) * (((WN 3 * (WS 0 - WN 0) - WN 0 *
      (WS 3 - WN 3)) / (WS 0 - WN 0) ^ 2) * Real.log (WS 0 / WN 0) +
      (WS 3 - WN 3) / (WS 0 - WN 0)) := by
  rw [swmhdPathNonconsY_one, affineRatioPathQuad_of_sub_ne_zero hh]
theorem swmhdPathNonconsY_two_of_sub_eq_zero {WN WS : Fin 7 → ℝ} (hh : WS 0 - WN 0 = 0) :
    swmhdPathNonconsY WN WS 2 = -(1 / 2) * (WN 4 / WN 0 + WS 4 / WS 0) * (WS 4 - WN 4) := by
  rw [swmhdPathNonconsY_two, affineRatioPathQuad_of_sub_eq_zero hh]; ring
theorem swmhdPathNonconsY_two_of_sub_ne_zero {WN WS : Fin 7 → ℝ} (hh : WS 0 - WN 0 ≠ 0) :
    swmhdPathNonconsY WN WS 2 = -(WS 4 - WN 4) * (((WN 4 * (WS 0 - WN 0) - WN 0 *
      (WS 4 - WN 4)) / (WS 0 - WN 0) ^ 2) * Real.log (WS 0 / WN 0) +
      (WS 4 - WN 4) / (WS 0 - WN 0)) := by
  rw [swmhdPathNonconsY_two, affineRatioPathQuad_of_sub_ne_zero hh]
@[simp, grind =] theorem swmhdPathNonconsY_self (W : Fin 7 → ℝ) :
    swmhdPathNonconsY W W = 0 := by ext i; fin_cases i <;> simp

private lemma swmhd_linearCellRecon1D_apply (x₀ : ℝ) (W Ws : Fin 7 → ℝ) (x : ℝ) (i : Fin 7) :
    linearCellRecon1D x₀ W Ws x i = linearCellRecon1D x₀ (W i) (Ws i) x := by
  rw [linearCellRecon1D_def, linearCellRecon1D_def]; rfl

private lemma swmhd_linearPath_apply (WL WR : Fin 7 → ℝ) (s : ℝ) (i : Fin 7) :
    linearPath WL WR s i = linearPath (WL i) (WR i) s := by
  rw [linearPath_def, linearPath_def]; rfl

private lemma swmhd_deriv_ofPrim_cellRecon (x₀ : ℝ) (W Ws : Fin 7 → ℝ) (x : ℝ) :
    deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ W Ws ξ)) x =
      ![Ws 0,
        Ws 0 * linearCellRecon1D x₀ (W 1) (Ws 1) x + linearCellRecon1D x₀ (W 0) (Ws 0) x * Ws 1,
        Ws 0 * linearCellRecon1D x₀ (W 2) (Ws 2) x + linearCellRecon1D x₀ (W 0) (Ws 0) x * Ws 2,
        Ws 3, Ws 4, Ws 5, Ws 6] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦ ?_)
  have h0 := hasDerivAt_linearCellRecon1D x₀ (W 0) (Ws 0) x
  fin_cases j
  · simpa [swmhd_linearCellRecon1D_apply] using h0
  · simpa [swmhd_linearCellRecon1D_apply] using
      h0.fun_mul (hasDerivAt_linearCellRecon1D x₀ (W 1) (Ws 1) x)
  · simpa [swmhd_linearCellRecon1D_apply] using
      h0.fun_mul (hasDerivAt_linearCellRecon1D x₀ (W 2) (Ws 2) x)
  all_goals simpa [swmhd_linearCellRecon1D_apply] using hasDerivAt_linearCellRecon1D x₀ _ _ x

private lemma swmhd_deriv_ofPrim_linearPath (WL WR : Fin 7 → ℝ) (s : ℝ) :
    deriv (fun τ ↦ swmhdOfPrim (linearPath WL WR τ)) s =
      ![WR 0 - WL 0,
        (WR 0 - WL 0) * linearPath (WL 1) (WR 1) s + linearPath (WL 0) (WR 0) s * (WR 1 - WL 1),
        (WR 0 - WL 0) * linearPath (WL 2) (WR 2) s + linearPath (WL 0) (WR 0) s * (WR 2 - WL 2),
        WR 3 - WL 3, WR 4 - WL 4, WR 5 - WL 5, WR 6 - WL 6] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦ ?_)
  have h0 := hasDerivAt_linearPath (WL 0) (WR 0) s
  fin_cases j
  · simpa [swmhd_linearPath_apply] using h0
  · simpa [swmhd_linearPath_apply] using h0.fun_mul (hasDerivAt_linearPath (WL 1) (WR 1) s)
  · simpa [swmhd_linearPath_apply] using h0.fun_mul (hasDerivAt_linearPath (WL 2) (WR 2) s)
  all_goals simpa [swmhd_linearPath_apply] using hasDerivAt_linearPath _ _ s

private lemma swmhd_cellRecon_pos_of_mem_uIcc {x₀ ds h hs : ℝ}
    (hl : 0 < reconWest ds h hs) (hr : 0 < reconEast ds h hs)
    {x : ℝ} (hx : x ∈ Set.uIcc (x₀ - ds / 2) (x₀ + ds / 2)) :
    0 < linearCellRecon1D x₀ h hs x := by
  rw [reconWest_def, smul_eq_mul] at hl; rw [reconEast_def, smul_eq_mul] at hr
  rw [linearCellRecon1D_def, smul_eq_mul]
  rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases le_total 0 hs with hhs | hhs <;> nlinarith
private lemma swmhd_linearPath_pos_of_mem_uIcc {hL hR : ℝ} (hL_pos : 0 < hL) (hR_pos : 0 < hR)
    {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) 1) : 0 < linearPath hL hR s := by
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
  rw [linearPath_def, smul_eq_mul, show hL + s * (hR - hL) = (1 - s) * hL + s * hR by ring]
  rcases hs_Icc.1.eq_or_lt with rfl | hs0
  · linarith
  · linarith [mul_nonneg (by linarith [hs_Icc.2] : 0 ≤ 1 - s) hL_pos.le, mul_pos hs0 hR_pos]
private lemma swmhd_cellQuad_div (x₀ ds c : ℝ) {h hs : ℝ} (q qs : ℝ)
    (hw : 0 < reconWest ds h hs) (he : 0 < reconEast ds h hs) (f : ℝ → ℝ)
    (hf : ∀ x, f x = c * (linearCellRecon1D x₀ q qs x / linearCellRecon1D x₀ h hs x)) :
    (∫ x in (x₀ - ds / 2)..(x₀ + ds / 2), f x) = c * affineRatioCellQuad ds h hs q qs := by
  simp_rw [hf, intervalIntegral.integral_const_mul,
    intervalIntegral_div_linearCellRecon1D x₀ ds q qs hw he]
private lemma swmhd_cellQuad_lin (x₀ ds c u us : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.uIcc (x₀ - ds / 2) (x₀ + ds / 2), f x = c * linearCellRecon1D x₀ u us x) :
    (∫ x in (x₀ - ds / 2)..(x₀ + ds / 2), f x) = c * (u * ds) := by
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_const_mul,
    intervalIntegral_linearCellRecon1D]
private lemma swmhd_pathQuad_div (c : ℝ) {hL hR : ℝ} (qL qR : ℝ) (hL₀ : 0 < hL) (hR₀ : 0 < hR)
    (f : ℝ → ℝ) (hf : ∀ s, f s = c * (linearPath qL qR s / linearPath hL hR s)) :
    (∫ s in (0 : ℝ)..1, f s) = c * affineRatioPathQuad hL hR qL qR := by
  simp_rw [hf, intervalIntegral.integral_const_mul, intervalIntegral_div_linearPath qL qR hL₀ hR₀]
private lemma swmhd_pathQuad_lin (c uL uR : ℝ) (f : ℝ → ℝ)
    (hf : ∀ s ∈ Set.uIcc (0 : ℝ) 1, f s = c * linearPath uL uR s) :
    (∫ s in (0 : ℝ)..1, f s) = c * ((uL + uR) / 2) := by
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_const_mul,
    intervalIntegral_linearPath]

private lemma swmhd_cell_integral_helper (x₀ ds : ℝ) {W Ws : Fin 7 → ℝ}
    (hw : 0 < reconWest ds (W 0) (Ws 0)) (he : 0 < reconEast ds (W 0) (Ws 0))
    (M : (Fin 7 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ) (k : Fin 7)
    (hM : ∀ U V : Fin 7 → ℝ, M U *ᵥ V = ![0, -(U 3 / U 0) * V k, -(U 4 / U 0) * V k,
      -(U 1 / U 0) * V k, -(U 2 / U 0) * V k, 0, 0])
    (hc : ∀ x, deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ W Ws ξ)) x k = Ws k) (i : Fin 7) :
    (∫ x in (x₀ - ds / 2)..(x₀ + ds / 2), (M (swmhdOfPrim (linearCellRecon1D x₀ W Ws x)) *ᵥ
      deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ W Ws ξ)) x) i) =
      ![0, -Ws k * affineRatioCellQuad ds (W 0) (Ws 0) (W 3) (Ws 3),
        -Ws k * affineRatioCellQuad ds (W 0) (Ws 0) (W 4) (Ws 4),
        -W 1 * Ws k * ds, -W 2 * Ws k * ds, 0, 0] i := by
  simp_rw [hM, hc]; fin_cases i
  · simp
  · refine (swmhd_cellQuad_div x₀ ds (-Ws k) (W 3) (Ws 3) hw he _ fun x ↦ ?_).trans rfl
    dsimp; rw [swmhd_linearCellRecon1D_apply, swmhd_linearCellRecon1D_apply]; ring
  · refine (swmhd_cellQuad_div x₀ ds (-Ws k) (W 4) (Ws 4) hw he _ fun x ↦ ?_).trans rfl
    dsimp; rw [swmhd_linearCellRecon1D_apply, swmhd_linearCellRecon1D_apply]; ring
  · refine (swmhd_cellQuad_lin x₀ ds (-Ws k) (W 1) (Ws 1) _ fun x hx ↦ ?_).trans (by dsimp; ring)
    dsimp; rw [swmhd_linearCellRecon1D_apply, swmhd_linearCellRecon1D_apply,
      mul_div_cancel_left₀ _ (swmhd_cellRecon_pos_of_mem_uIcc hw he hx).ne']; ring
  · refine (swmhd_cellQuad_lin x₀ ds (-Ws k) (W 2) (Ws 2) _ fun x hx ↦ ?_).trans (by dsimp; ring)
    dsimp; rw [swmhd_linearCellRecon1D_apply, swmhd_linearCellRecon1D_apply,
      mul_div_cancel_left₀ _ (swmhd_cellRecon_pos_of_mem_uIcc hw he hx).ne']; ring
  all_goals simp

private lemma swmhd_path_integral_helper {WL WR : Fin 7 → ℝ} (hWL : 0 < WL 0) (hWR : 0 < WR 0)
    (M : (Fin 7 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ) (k : Fin 7)
    (hM : ∀ U V : Fin 7 → ℝ, M U *ᵥ V = ![0, -(U 3 / U 0) * V k, -(U 4 / U 0) * V k,
      -(U 1 / U 0) * V k, -(U 2 / U 0) * V k, 0, 0]) (i : Fin 7) :
    (∫ s in (0 : ℝ)..1, (M (swmhdOfPrim (linearPath WL WR s)) *ᵥ (WR - WL)) i) =
      ![0, -(WR k - WL k) * affineRatioPathQuad (WL 0) (WR 0) (WL 3) (WR 3),
        -(WR k - WL k) * affineRatioPathQuad (WL 0) (WR 0) (WL 4) (WR 4),
        -(1 / 2) * (WL 1 + WR 1) * (WR k - WL k),
        -(1 / 2) * (WL 2 + WR 2) * (WR k - WL k), 0, 0] i := by
  simp_rw [hM]; fin_cases i
  · simp
  · refine (swmhd_pathQuad_div (-(WR k - WL k)) (WL 3) (WR 3) hWL hWR _ fun s ↦ ?_).trans rfl
    dsimp; rw [swmhd_linearPath_apply, swmhd_linearPath_apply]; ring
  · refine (swmhd_pathQuad_div (-(WR k - WL k)) (WL 4) (WR 4) hWL hWR _ fun s ↦ ?_).trans rfl
    dsimp; rw [swmhd_linearPath_apply, swmhd_linearPath_apply]; ring
  · refine (swmhd_pathQuad_lin (-(WR k - WL k)) (WL 1) (WR 1) _ fun s hs ↦ ?_).trans
      (by dsimp; ring)
    dsimp; rw [swmhd_linearPath_apply, swmhd_linearPath_apply,
      mul_div_cancel_left₀ _ (swmhd_linearPath_pos_of_mem_uIcc hWL hWR hs).ne']; ring
  · refine (swmhd_pathQuad_lin (-(WR k - WL k)) (WL 2) (WR 2) _ fun s hs ↦ ?_).trans
      (by dsimp; ring)
    dsimp; rw [swmhd_linearPath_apply, swmhd_linearPath_apply,
      mul_div_cancel_left₀ _ (swmhd_linearPath_pos_of_mem_uIcc hWL hWR hs).ne']; ring
  all_goals simp

private lemma swmhdNonconsQ_mulVec_eq (U V : Fin 7 → ℝ) :
    swmhdNonconsQ U *ᵥ V = ![0, -(U 3 / U 0) * V 3, -(U 4 / U 0) * V 3,
      -(U 1 / U 0) * V 3, -(U 2 / U 0) * V 3, 0, 0] := by ext i; fin_cases i <;> simp
private lemma swmhdNonconsR_mulVec_eq (U V : Fin 7 → ℝ) :
    swmhdNonconsR U *ᵥ V = ![0, -(U 3 / U 0) * V 4, -(U 4 / U 0) * V 4,
      -(U 1 / U 0) * V 4, -(U 2 / U 0) * V 4, 0, 0] := by ext i; fin_cases i <;> simp

/-- **Exact $x$-cell nonconservative quadrature**: when $h^{\mathrm{W}}, h^{\mathrm{E}} > 0$,
the cell integral of $Q(\bm U(\widetilde{\bm W}(x)))\,\partial_x\bm U(\widetilde{\bm W}(x))$
equals `swmhdCellNonconsX dx W Wx`. -/
theorem swmhdCellNonconsX_intervalIntegral (x₀ dx : ℝ) {W Wx : Fin 7 → ℝ}
    (hw : 0 < reconWest dx (W 0) (Wx 0)) (he : 0 < reconEast dx (W 0) (Wx 0)) (i : Fin 7) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
      (swmhdNonconsQ (swmhdOfPrim (linearCellRecon1D x₀ W Wx x)) *ᵥ
        deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ W Wx ξ)) x) i) =
      swmhdCellNonconsX dx W Wx i :=
  swmhd_cell_integral_helper x₀ dx hw he swmhdNonconsQ 3 swmhdNonconsQ_mulVec_eq
    (fun x ↦ by rw [swmhd_deriv_ofPrim_cellRecon]; rfl) i
/-- **Exact $y$-cell nonconservative quadrature**: when $h^{\mathrm{S}}, h^{\mathrm{N}} > 0$,
the cell integral of $R(\bm U(\widetilde{\bm W}(y)))\,\partial_y\bm U(\widetilde{\bm W}(y))$
equals `swmhdCellNonconsY dy W Wy`. -/
theorem swmhdCellNonconsY_intervalIntegral (y₀ dy : ℝ) {W Wy : Fin 7 → ℝ}
    (hs : 0 < reconSouth dy (W 0) (Wy 0)) (hn : 0 < reconNorth dy (W 0) (Wy 0)) (i : Fin 7) :
    (∫ y in (y₀ - dy / 2)..(y₀ + dy / 2),
      (swmhdNonconsR (swmhdOfPrim (linearCellRecon1D y₀ W Wy y)) *ᵥ
        deriv (fun η ↦ swmhdOfPrim (linearCellRecon1D y₀ W Wy η)) y) i) =
      swmhdCellNonconsY dy W Wy i :=
  swmhd_cell_integral_helper y₀ dy (by rwa [reconWest_def, ← reconSouth_def])
    (by rwa [reconEast_def, ← reconNorth_def]) swmhdNonconsR 4 swmhdNonconsR_mulVec_eq
    (fun y ↦ by rw [swmhd_deriv_ofPrim_cellRecon]; rfl) i
/-- **Exact $x$-path nonconservative quadrature (primitive jump form)**. -/
theorem swmhdPathNonconsX_intervalIntegral {WE WW : Fin 7 → ℝ}
    (hWE : 0 < WE 0) (hWW : 0 < WW 0) (i : Fin 7) :
    (∫ s in (0 : ℝ)..1,
      (swmhdNonconsQ (swmhdOfPrim (linearPath WE WW s)) *ᵥ (WW - WE)) i) =
      swmhdPathNonconsX WE WW i :=
  swmhd_path_integral_helper hWE hWW swmhdNonconsQ 3 swmhdNonconsQ_mulVec_eq i
/-- **Exact $x$-path nonconservative quadrature (conservative path-derivative form)**. -/
theorem swmhdPathNonconsX_intervalIntegral_deriv {WE WW : Fin 7 → ℝ}
    (hWE : 0 < WE 0) (hWW : 0 < WW 0) (i : Fin 7) :
    (∫ s in (0 : ℝ)..1,
      (swmhdNonconsQ (swmhdOfPrim (linearPath WE WW s)) *ᵥ
        deriv (fun τ ↦ swmhdOfPrim (linearPath WE WW τ)) s) i) =
      swmhdPathNonconsX WE WW i := by
  simp_rw [show ∀ s, (swmhdNonconsQ (swmhdOfPrim (linearPath WE WW s)) *ᵥ
      deriv (fun τ ↦ swmhdOfPrim (linearPath WE WW τ)) s) i =
      (swmhdNonconsQ (swmhdOfPrim (linearPath WE WW s)) *ᵥ (WW - WE)) i from fun s ↦ by
    rw [swmhd_deriv_ofPrim_linearPath]; fin_cases i <;> simp]
  exact swmhdPathNonconsX_intervalIntegral hWE hWW i
/-- **Exact $y$-path nonconservative quadrature (primitive jump form)**. -/
theorem swmhdPathNonconsY_intervalIntegral {WN WS : Fin 7 → ℝ}
    (hWN : 0 < WN 0) (hWS : 0 < WS 0) (i : Fin 7) :
    (∫ s in (0 : ℝ)..1,
      (swmhdNonconsR (swmhdOfPrim (linearPath WN WS s)) *ᵥ (WS - WN)) i) =
      swmhdPathNonconsY WN WS i :=
  swmhd_path_integral_helper hWN hWS swmhdNonconsR 4 swmhdNonconsR_mulVec_eq i
/-- **Exact $y$-path nonconservative quadrature (conservative path-derivative form)**. -/
theorem swmhdPathNonconsY_intervalIntegral_deriv {WN WS : Fin 7 → ℝ}
    (hWN : 0 < WN 0) (hWS : 0 < WS 0) (i : Fin 7) :
    (∫ s in (0 : ℝ)..1,
      (swmhdNonconsR (swmhdOfPrim (linearPath WN WS s)) *ᵥ
        deriv (fun τ ↦ swmhdOfPrim (linearPath WN WS τ)) s) i) =
      swmhdPathNonconsY WN WS i := by
  simp_rw [show ∀ s, (swmhdNonconsR (swmhdOfPrim (linearPath WN WS s)) *ᵥ
      deriv (fun τ ↦ swmhdOfPrim (linearPath WN WS τ)) s) i =
      (swmhdNonconsR (swmhdOfPrim (linearPath WN WS s)) *ᵥ (WS - WN)) i from fun s ↦ by
    rw [swmhd_deriv_ofPrim_linearPath]; fin_cases i <;> simp]
  exact swmhdPathNonconsY_intervalIntegral hWN hWS i

/-- **Removable-singularity continuity of `swmhdCellNonconsX` as $h_x \to 0$**. -/
theorem swmhdCellNonconsX_tendsto_zero (dx : ℝ) {W : Fin 7 → ℝ} (hW : 0 < W 0) (Wx : Fin 7 → ℝ) :
    Filter.Tendsto (fun hx ↦ swmhdCellNonconsX dx W (Function.update Wx 0 hx))
      (nhds 0) (nhds (swmhdCellNonconsX dx W (Function.update Wx 0 0))) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simp
  · simpa [swmhdCellNonconsX_one, affineRatioCellQuad_of_eq_zero] using
      (tendsto_affineRatioCellQuad_zero hW dx (W 3) (Wx 3)).const_mul (-Wx 3)
  · simpa [swmhdCellNonconsX_two, affineRatioCellQuad_of_eq_zero] using
      (tendsto_affineRatioCellQuad_zero hW dx (W 4) (Wx 4)).const_mul (-Wx 3)
  all_goals simp
/-- **Removable-singularity continuity of `swmhdCellNonconsY` as $h_y \to 0$**. -/
theorem swmhdCellNonconsY_tendsto_zero (dy : ℝ) {W : Fin 7 → ℝ} (hW : 0 < W 0) (Wy : Fin 7 → ℝ) :
    Filter.Tendsto (fun hy ↦ swmhdCellNonconsY dy W (Function.update Wy 0 hy))
      (nhds 0) (nhds (swmhdCellNonconsY dy W (Function.update Wy 0 0))) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simp
  · simpa [swmhdCellNonconsY_one, affineRatioCellQuad_of_eq_zero] using
      (tendsto_affineRatioCellQuad_zero hW dy (W 3) (Wy 3)).const_mul (-Wy 4)
  · simpa [swmhdCellNonconsY_two, affineRatioCellQuad_of_eq_zero] using
      (tendsto_affineRatioCellQuad_zero hW dy (W 4) (Wy 4)).const_mul (-Wy 4)
  all_goals simp
/-- **Removable-singularity continuity of `swmhdPathNonconsX` as $h^{\mathrm{W}} \to
h^{\mathrm{E}}$**. -/
theorem swmhdPathNonconsX_tendsto_self {WE : Fin 7 → ℝ} (hWE : 0 < WE 0) (WW : Fin 7 → ℝ) :
    Filter.Tendsto (fun hW ↦ swmhdPathNonconsX WE (Function.update WW 0 hW))
      (nhds (WE 0)) (nhds (swmhdPathNonconsX WE (Function.update WW 0 (WE 0)))) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simp
  · simpa [swmhdPathNonconsX_one, affineRatioPathQuad_of_sub_eq_zero (sub_self (WE 0))] using
      (tendsto_affineRatioPathQuad_self hWE (WE 3) (WW 3)).const_mul (-(WW 3 - WE 3))
  · simpa [swmhdPathNonconsX_two, affineRatioPathQuad_of_sub_eq_zero (sub_self (WE 0))] using
      (tendsto_affineRatioPathQuad_self hWE (WE 4) (WW 4)).const_mul (-(WW 3 - WE 3))
  all_goals simp
/-- **Removable-singularity continuity of `swmhdPathNonconsY` as $h^{\mathrm{S}} \to
h^{\mathrm{N}}$**. -/
theorem swmhdPathNonconsY_tendsto_self {WN : Fin 7 → ℝ} (hWN : 0 < WN 0) (WS : Fin 7 → ℝ) :
    Filter.Tendsto (fun hS ↦ swmhdPathNonconsY WN (Function.update WS 0 hS))
      (nhds (WN 0)) (nhds (swmhdPathNonconsY WN (Function.update WS 0 (WN 0)))) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simp
  · simpa [swmhdPathNonconsY_one, affineRatioPathQuad_of_sub_eq_zero (sub_self (WN 0))] using
      (tendsto_affineRatioPathQuad_self hWN (WN 3) (WS 3)).const_mul (-(WS 4 - WN 4))
  · simpa [swmhdPathNonconsY_two, affineRatioPathQuad_of_sub_eq_zero (sub_self (WN 0))] using
      (tendsto_affineRatioPathQuad_self hWN (WN 4) (WS 4)).const_mul (-(WS 4 - WN 4))
  all_goals simp

end NonconservativeQuadrature

end Papers.arxiv_2212_02682
