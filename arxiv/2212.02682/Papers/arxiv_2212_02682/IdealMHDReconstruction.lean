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
public import Papers.arxiv_2212_02682.IdealMHD2D

/-!
# Piecewise Linear Primitive Reconstruction for Augmented Ideal MHD

Formalization of the piecewise linear primitive reconstruction and synchronized divergence-free
magnetic slope limiting (`\label{sec221}`, `\label{2.14}`–`\label{2.23f}`) from Chertock,
Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean
axioms.

## Main declarations

- `idealMHDPrimGrid`, `idealMHDSyncSigma`, `idealMHDSlopeX`, `idealMHDSlopeY`,
  `idealMHDSlopeX_four_abs_le`, `idealMHDSlopeY_five_abs_le`,
  `idealMHDSlopeX_four_add_idealMHDSlopeY_five`,
  `idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero`.
- `idealMHDReconE`, `idealMHDReconW`, `idealMHDReconN`, `idealMHDReconS`,
  `idealMHDConsReconE`, `idealMHDConsReconW`, `idealMHDConsReconN`, `idealMHDConsReconS`.
- `idealMHDReconE_zero_pos`, `idealMHDReconW_zero_pos`, `idealMHDReconN_zero_pos`,
  `idealMHDReconS_zero_pos`, `idealMHDReconE_seven_pos`, `idealMHDConsReconE_seven_pos`,
  `exists_idealMHDPressure_consLinearRecon_neg`.

## Source correspondence

- `main.tex` lines 414–540 (`arXiv:2212.02682v1`):
  `\label{sec221}`, `\label{2.14}`–`\label{2.23f}`, `\label{rem21}`.

## Formalization Notes

- Equations (`\label{2.18f}`, line 473) and (`\label{2.20f}`, line 491) of `main.tex`
  (`arXiv:2212.02682v1`) print $((b_1)_y)_{j,k}$ on the second assignment instead of
  $((b_2)_y)_{j,k}$ (`5 : Fin 10`), as confirmed by line 455 ($i \ne 6$), line 471, line 654, and
  `\label{2.28f}`; `idealMHDSlopeY` assigns the synchronized slope at index `5`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section Reconstruction

variable {ιx ιy : Type*}

/-- Pointwise cell-center primitive state $\bm W_{j,k} = \bm W(\bar{\bm U}_{j,k})$ on a 2D mesh. -/
def idealMHDPrimGrid (γ : ℝ) (U : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  idealMHDToPrim γ (U j k)

lemma idealMHDPrimGrid_def (γ : ℝ) (U : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDPrimGrid γ U j k = idealMHDToPrim γ (U j k) := rfl
@[simp, grind =]
lemma idealMHDPrimGrid_apply (γ : ℝ) (U : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDPrimGrid γ U j k i = idealMHDToPrim γ (U j k) i := rfl

variable [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

/-- Synchronized magnetic slope scaling factor $\sigma_{j,k} \in [0, 1]$ comparing candidate
generalized minmod slopes of $b_1$ (`4 : Fin 10`) in $x$ and $b_2$ (`5 : Fin 10`) in $y$ against
the evolved derivative averages $\bar A_{j,k}$ (`8 : Fin 10`) and $\bar B_{j,k}$ (`9 : Fin 10`). -/
def idealMHDSyncSigma (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : ℝ :=
  syncDivFreeFactor
    (genMinmodSlope θ dx (W (j - 1) k 4) (W j k 4) (W (j + 1) k 4)) (W j k 8)
    (genMinmodSlope θ dy (W j (k - 1) 5) (W j k 5) (W j (k + 1) 5)) (W j k 9)
lemma idealMHDSyncSigma_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSyncSigma θ dx dy W j k =
      syncDivFreeFactor
        (genMinmodSlope θ dx (W (j - 1) k 4) (W j k 4) (W (j + 1) k 4)) (W j k 8)
        (genMinmodSlope θ dy (W j (k - 1) 5) (W j k 5) (W j (k + 1) 5)) (W j k 9) := rfl

/-- The synchronized magnetic scaling factor `idealMHDSyncSigma` lies in $[0, 1]$. -/
theorem idealMHDSyncSigma_mem_Icc (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSyncSigma θ dx dy W j k ∈ Set.Icc 0 1 := syncDivFreeFactor_mem_Icc _ _ _ _
theorem idealMHDSyncSigma_nonneg (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    0 ≤ idealMHDSyncSigma θ dx dy W j k := syncDivFreeFactor_nonneg _ _ _ _
theorem idealMHDSyncSigma_le_one (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSyncSigma θ dx dy W j k ≤ 1 := syncDivFreeFactor_le_one _ _ _ _

/-- Cell-centered $x$-directional primitive slope $(\bm W_x)_{j,k}$: uses $\sigma_{j,k}\bar A_{j,k}$
for $b_1$ (`4 : Fin 10`) and generalized minmod for all other components. -/
def idealMHDSlopeX (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) (i : Fin 10) : ℝ :=
  if i = 4 then idealMHDSyncSigma θ dx dy W j k * W j k 8
  else genMinmodSlope θ dx (W (j - 1) k i) (W j k i) (W (j + 1) k i)
lemma idealMHDSlopeX_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSlopeX θ dx dy W j k = fun i ↦
      if i = 4 then idealMHDSyncSigma θ dx dy W j k * W j k 8
      else genMinmodSlope θ dx (W (j - 1) k i) (W j k i) (W (j + 1) k i) := rfl
@[simp, grind =] lemma idealMHDSlopeX_four (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) :
    idealMHDSlopeX θ dx dy W j k 4 = idealMHDSyncSigma θ dx dy W j k * W j k 8 := rfl
lemma idealMHDSlopeX_of_ne_four (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy)
    {i : Fin 10} (hi : i ≠ 4) :
    idealMHDSlopeX θ dx dy W j k i =
      genMinmodSlope θ dx (W (j - 1) k i) (W j k i) (W (j + 1) k i) := ite_eq_right hi
@[simp, grind =] lemma idealMHDSlopeX_zero (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeX θ dx dy W j k 0 =
      genMinmodSlope θ dx (W (j - 1) k 0) (W j k 0) (W (j + 1) k 0) := rfl
@[simp, grind =] lemma idealMHDSlopeX_seven (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeX θ dx dy W j k 7 =
      genMinmodSlope θ dx (W (j - 1) k 7) (W j k 7) (W (j + 1) k 7) := rfl
@[simp, grind =] lemma idealMHDSlopeX_eight (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeX θ dx dy W j k 8 =
      genMinmodSlope θ dx (W (j - 1) k 8) (W j k 8) (W (j + 1) k 8) := rfl
@[simp, grind =] lemma idealMHDSlopeX_nine (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeX θ dx dy W j k 9 =
      genMinmodSlope θ dx (W (j - 1) k 9) (W j k 9) (W (j + 1) k 9) := rfl

/-- Cell-centered $y$-directional primitive slope $(\bm W_y)_{j,k}$: uses $\sigma_{j,k}\bar B_{j,k}$
for $b_2$ (`5 : Fin 10`) and generalized minmod for all other components. -/
def idealMHDSlopeY (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) (i : Fin 10) : ℝ :=
  if i = 5 then idealMHDSyncSigma θ dx dy W j k * W j k 9
  else genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i)
lemma idealMHDSlopeY_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSlopeY θ dx dy W j k = fun i ↦
      if i = 5 then idealMHDSyncSigma θ dx dy W j k * W j k 9
      else genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i) := rfl
@[simp, grind =] lemma idealMHDSlopeY_five (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) :
    idealMHDSlopeY θ dx dy W j k 5 = idealMHDSyncSigma θ dx dy W j k * W j k 9 := rfl
lemma idealMHDSlopeY_of_ne_five (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy)
    {i : Fin 10} (hi : i ≠ 5) :
    idealMHDSlopeY θ dx dy W j k i =
      genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i) := ite_eq_right hi
@[simp, grind =] lemma idealMHDSlopeY_zero (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeY θ dx dy W j k 0 =
      genMinmodSlope θ dy (W j (k - 1) 0) (W j k 0) (W j (k + 1) 0) := rfl
@[simp, grind =] lemma idealMHDSlopeY_seven (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeY θ dx dy W j k 7 =
      genMinmodSlope θ dy (W j (k - 1) 7) (W j k 7) (W j (k + 1) 7) := rfl
@[simp, grind =] lemma idealMHDSlopeY_eight (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeY θ dx dy W j k 8 =
      genMinmodSlope θ dy (W j (k - 1) 8) (W j k 8) (W j (k + 1) 8) := rfl
@[simp, grind =] lemma idealMHDSlopeY_nine (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx)
    (k : ιy) : idealMHDSlopeY θ dx dy W j k 9 =
      genMinmodSlope θ dy (W j (k - 1) 9) (W j k 9) (W j (k + 1) 9) := rfl

/-- Magnitude clamping and discrete divergence factorization for `idealMHDSlopeX` and
`idealMHDSlopeY`. -/
theorem idealMHDSlopeX_four_abs_le (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    |idealMHDSlopeX θ dx dy W j k 4| ≤
      |genMinmodSlope θ dx (W (j - 1) k 4) (W j k 4) (W (j + 1) k 4)| :=
  abs_syncDivFreeFactor_mul_left_le _ _ _ _
theorem idealMHDSlopeY_five_abs_le (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    |idealMHDSlopeY θ dx dy W j k 5| ≤
      |genMinmodSlope θ dy (W j (k - 1) 5) (W j k 5) (W j (k + 1) 5)| :=
  abs_syncDivFreeFactor_mul_right_le _ _ _ _
theorem idealMHDSlopeX_four_add_idealMHDSlopeY_five (θ dx dy : ℝ)
    (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSlopeX θ dx dy W j k 4 + idealMHDSlopeY θ dx dy W j k 5 =
      idealMHDSyncSigma θ dx dy W j k * (W j k 8 + W j k 9) := by
  rw [idealMHDSlopeX_four, idealMHDSlopeY_five, ← mul_add]
theorem idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero (θ dx dy : ℝ)
    {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy} (hAB : W j k 8 + W j k 9 = 0) :
    idealMHDSlopeX θ dx dy W j k 4 + idealMHDSlopeY θ dx dy W j k 5 = 0 := by
  rw [idealMHDSlopeX_four_add_idealMHDSlopeY_five, hAB, mul_zero]

/-- East cell-interface reconstructed primitive state $\bm W^{\mathrm{E}}_{j,k}$. -/
def idealMHDReconE (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  reconEast dx (W j k) (idealMHDSlopeX θ dx dy W j k)
lemma idealMHDReconE_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconE θ dx dy W j k = reconEast dx (W j k) (idealMHDSlopeX θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDReconE_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDReconE θ dx dy W j k i = W j k i + (dx / 2) * idealMHDSlopeX θ dx dy W j k i := by
  rw [idealMHDReconE_def, reconEast_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- West cell-interface reconstructed primitive state $\bm W^{\mathrm{W}}_{j,k}$. -/
def idealMHDReconW (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  reconWest dx (W j k) (idealMHDSlopeX θ dx dy W j k)
lemma idealMHDReconW_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconW θ dx dy W j k = reconWest dx (W j k) (idealMHDSlopeX θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDReconW_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDReconW θ dx dy W j k i = W j k i - (dx / 2) * idealMHDSlopeX θ dx dy W j k i := by
  rw [idealMHDReconW_def, reconWest_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- North cell-interface reconstructed primitive state $\bm W^{\mathrm{N}}_{j,k}$. -/
def idealMHDReconN (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  reconNorth dy (W j k) (idealMHDSlopeY θ dx dy W j k)
lemma idealMHDReconN_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconN θ dx dy W j k = reconNorth dy (W j k) (idealMHDSlopeY θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDReconN_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDReconN θ dx dy W j k i = W j k i + (dy / 2) * idealMHDSlopeY θ dx dy W j k i := by
  rw [idealMHDReconN_def, reconNorth_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- South cell-interface reconstructed primitive state $\bm W^{\mathrm{S}}_{j,k}$. -/
def idealMHDReconS (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  reconSouth dy (W j k) (idealMHDSlopeY θ dx dy W j k)
lemma idealMHDReconS_def (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconS θ dx dy W j k = reconSouth dy (W j k) (idealMHDSlopeY θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDReconS_apply (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDReconS θ dx dy W j k i = W j k i - (dy / 2) * idealMHDSlopeY θ dx dy W j k i := by
  rw [idealMHDReconS_def, reconSouth_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- East cell-interface conservative state $\bm U^{\mathrm{E}}_{j,k}$. -/
def idealMHDConsReconE (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    Fin 10 → ℝ := idealMHDOfPrim γ (idealMHDReconE θ dx dy W j k)
lemma idealMHDConsReconE_def (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDConsReconE γ θ dx dy W j k = idealMHDOfPrim γ (idealMHDReconE θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDConsReconE_apply (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDConsReconE γ θ dx dy W j k i = idealMHDOfPrim γ (idealMHDReconE θ dx dy W j k) i := rfl

/-- West cell-interface conservative state $\bm U^{\mathrm{W}}_{j,k}$. -/
def idealMHDConsReconW (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    Fin 10 → ℝ := idealMHDOfPrim γ (idealMHDReconW θ dx dy W j k)
lemma idealMHDConsReconW_def (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDConsReconW γ θ dx dy W j k = idealMHDOfPrim γ (idealMHDReconW θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDConsReconW_apply (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDConsReconW γ θ dx dy W j k i = idealMHDOfPrim γ (idealMHDReconW θ dx dy W j k) i := rfl

/-- North cell-interface conservative state $\bm U^{\mathrm{N}}_{j,k}$. -/
def idealMHDConsReconN (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    Fin 10 → ℝ := idealMHDOfPrim γ (idealMHDReconN θ dx dy W j k)
lemma idealMHDConsReconN_def (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDConsReconN γ θ dx dy W j k = idealMHDOfPrim γ (idealMHDReconN θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDConsReconN_apply (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDConsReconN γ θ dx dy W j k i = idealMHDOfPrim γ (idealMHDReconN θ dx dy W j k) i := rfl

/-- South cell-interface conservative state $\bm U^{\mathrm{S}}_{j,k}$. -/
def idealMHDConsReconS (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    Fin 10 → ℝ := idealMHDOfPrim γ (idealMHDReconS θ dx dy W j k)
lemma idealMHDConsReconS_def (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDConsReconS γ θ dx dy W j k = idealMHDOfPrim γ (idealMHDReconS θ dx dy W j k) := rfl
@[simp, grind =] lemma idealMHDConsReconS_apply (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) (i : Fin 10) :
    idealMHDConsReconS γ θ dx dy W j k i = idealMHDOfPrim γ (idealMHDReconS θ dx dy W j k) i := rfl

/-- Strict positivity of East/West/North/South reconstructed density and pressure (`0` and `7`)
for $0 \le \theta \le 2$ and positive grid spacing. -/
theorem idealMHDReconE_zero_pos {θ dx : ℝ} (dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hL : 0 < W (j - 1) k 0) (hC : 0 < W j k 0) (hR : 0 < W (j + 1) k 0) :
    0 < idealMHDReconE θ dx dy W j k 0 := by
  rw [idealMHDReconE_apply, idealMHDSlopeX_zero]; exact genMinmod_right_pos hθ0 hθ2 hdx hL hC hR
theorem idealMHDReconW_zero_pos {θ dx : ℝ} (dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hL : 0 < W (j - 1) k 0) (hC : 0 < W j k 0) (hR : 0 < W (j + 1) k 0) :
    0 < idealMHDReconW θ dx dy W j k 0 := by
  rw [idealMHDReconW_apply, idealMHDSlopeX_zero]; exact genMinmod_left_pos hθ0 hθ2 hdx hL hC hR
theorem idealMHDReconN_zero_pos {θ dy : ℝ} (dx : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hS : 0 < W j (k - 1) 0) (hC : 0 < W j k 0) (hN : 0 < W j (k + 1) 0) :
    0 < idealMHDReconN θ dx dy W j k 0 := by
  rw [idealMHDReconN_apply, idealMHDSlopeY_zero]; exact genMinmod_right_pos hθ0 hθ2 hdy hS hC hN
theorem idealMHDReconS_zero_pos {θ dy : ℝ} (dx : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hS : 0 < W j (k - 1) 0) (hC : 0 < W j k 0) (hN : 0 < W j (k + 1) 0) :
    0 < idealMHDReconS θ dx dy W j k 0 := by
  rw [idealMHDReconS_apply, idealMHDSlopeY_zero]; exact genMinmod_left_pos hθ0 hθ2 hdy hS hC hN
theorem idealMHDReconE_seven_pos {θ dx : ℝ} (dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hL : 0 < W (j - 1) k 7) (hC : 0 < W j k 7) (hR : 0 < W (j + 1) k 7) :
    0 < idealMHDReconE θ dx dy W j k 7 := by
  rw [idealMHDReconE_apply, idealMHDSlopeX_seven]; exact genMinmod_right_pos hθ0 hθ2 hdx hL hC hR
theorem idealMHDReconW_seven_pos {θ dx : ℝ} (dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hL : 0 < W (j - 1) k 7) (hC : 0 < W j k 7) (hR : 0 < W (j + 1) k 7) :
    0 < idealMHDReconW θ dx dy W j k 7 := by
  rw [idealMHDReconW_apply, idealMHDSlopeX_seven]; exact genMinmod_left_pos hθ0 hθ2 hdx hL hC hR
theorem idealMHDReconN_seven_pos {θ dy : ℝ} (dx : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hS : 0 < W j (k - 1) 7) (hC : 0 < W j k 7) (hN : 0 < W j (k + 1) 7) :
    0 < idealMHDReconN θ dx dy W j k 7 := by
  rw [idealMHDReconN_apply, idealMHDSlopeY_seven]; exact genMinmod_right_pos hθ0 hθ2 hdy hS hC hN
theorem idealMHDReconS_seven_pos {θ dy : ℝ} (dx : ℝ) {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hS : 0 < W j (k - 1) 7) (hC : 0 < W j k 7) (hN : 0 < W j (k + 1) 7) :
    0 < idealMHDReconS θ dx dy W j k 7 := by
  rw [idealMHDReconS_apply, idealMHDSlopeY_seven]; exact genMinmod_left_pos hθ0 hθ2 hdy hS hC hN

/-- Strict positivity of East/West/North/South reconstructed total energy (`7 : Fin 10`) for
$\gamma > 1$, $0 \le \theta \le 2$, positive grid spacing, and positive stencil densities and
pressures. -/
theorem idealMHDConsReconE_seven_pos {γ θ dx : ℝ} (dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    {j : ιx} {k : ιy} (hγ : 1 < γ) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hρL : 0 < W (j - 1) k 0) (hρC : 0 < W j k 0) (hρR : 0 < W (j + 1) k 0)
    (hpL : 0 < W (j - 1) k 7) (hpC : 0 < W j k 7) (hpR : 0 < W (j + 1) k 7) :
    0 < idealMHDConsReconE γ θ dx dy W j k 7 :=
  idealMHDEnergy_pos hγ (idealMHDReconE_zero_pos dy hθ0 hθ2 hdx hρL hρC hρR).le
    (idealMHDReconE_seven_pos dy hθ0 hθ2 hdx hpL hpC hpR)
theorem idealMHDConsReconW_seven_pos {γ θ dx : ℝ} (dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    {j : ιx} {k : ιy} (hγ : 1 < γ) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (hρL : 0 < W (j - 1) k 0) (hρC : 0 < W j k 0) (hρR : 0 < W (j + 1) k 0)
    (hpL : 0 < W (j - 1) k 7) (hpC : 0 < W j k 7) (hpR : 0 < W (j + 1) k 7) :
    0 < idealMHDConsReconW γ θ dx dy W j k 7 :=
  idealMHDEnergy_pos hγ (idealMHDReconW_zero_pos dy hθ0 hθ2 hdx hρL hρC hρR).le
    (idealMHDReconW_seven_pos dy hθ0 hθ2 hdx hpL hpC hpR)
theorem idealMHDConsReconN_seven_pos {γ θ dy : ℝ} (dx : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    {j : ιx} {k : ιy} (hγ : 1 < γ) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hρS : 0 < W j (k - 1) 0) (hρC : 0 < W j k 0) (hρN : 0 < W j (k + 1) 0)
    (hpS : 0 < W j (k - 1) 7) (hpC : 0 < W j k 7) (hpN : 0 < W j (k + 1) 7) :
    0 < idealMHDConsReconN γ θ dx dy W j k 7 :=
  idealMHDEnergy_pos hγ (idealMHDReconN_zero_pos dx hθ0 hθ2 hdy hρS hρC hρN).le
    (idealMHDReconN_seven_pos dx hθ0 hθ2 hdy hpS hpC hpN)
theorem idealMHDConsReconS_seven_pos {γ θ dy : ℝ} (dx : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    {j : ιx} {k : ιy} (hγ : 1 < γ) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdy : 0 < dy)
    (hρS : 0 < W j (k - 1) 0) (hρC : 0 < W j k 0) (hρN : 0 < W j (k + 1) 0)
    (hpS : 0 < W j (k - 1) 7) (hpC : 0 < W j k 7) (hpN : 0 < W j (k + 1) 7) :
    0 < idealMHDConsReconS γ θ dx dy W j k 7 :=
  idealMHDEnergy_pos hγ (idealMHDReconS_zero_pos dx hθ0 hθ2 hdy hρS hρC hρN).le
    (idealMHDReconS_seven_pos dx hθ0 hθ2 hdy hpS hpC hpN)

end Reconstruction

section PrimitiveVsConservativeWitness

/-- Concrete 3-cell witness on `ℤ × ℤ` with strictly positive cell densities and pressures
everywhere for which primitive generalized minmod reconstruction preserves strictly positive East
interface pressure (`0 < p^E`), whereas componentwise generalized minmod linear reconstruction of
the conservative variables $(\rho, \rho u, \bm b, \mathcal{E})$ produces strictly negative East
interface pressure (`idealMHDPressure 2 U^E < 0`). -/
theorem exists_idealMHDPressure_consLinearRecon_neg :
    ∃ U : ℤ → ℤ → Fin 10 → ℝ,
      (∀ j k, 0 < U j k 0 ∧ 0 < idealMHDPressure 2 (U j k)) ∧
      0 < idealMHDPressure 2 (idealMHDConsReconE 2 1 1 1 (idealMHDPrimGrid 2 U) 0 0) ∧
      idealMHDPressure 2
        (reconEast 1 (U 0 0)
          (fun i ↦ genMinmodSlope 1 1 (U (-1) 0 i) (U 0 0 i) (U 1 0 i))) < 0 := by
  let U : ℤ → ℤ → Fin 10 → ℝ := fun j _ ↦
    if j ≤ -1 then fun | 0 => 1 | 7 => 1 / 10 | _ => 0
    else if j = 0 then fun | 0 => 2 | 1 => 4 | 7 => 41 / 10 | _ => 0
    else fun | 0 => 3 | 1 => 12 | 7 => 241 / 10 | _ => 0
  have hcell : ∀ j k, 0 < U j k 0 ∧ 0 < idealMHDPressure 2 (U j k) := fun j k ↦ by
    by_cases hj1 : j ≤ -1
    · simp only [U, hj1, ↓reduceIte, idealMHDPressure_def]; norm_num
    · by_cases hj0 : j = 0
      · subst hj0; simp only [U, ↓reduceIte, idealMHDPressure_def]; norm_num
      · simp only [U, hj1, hj0, ↓reduceIte, idealMHDPressure_def]; norm_num
  refine ⟨U, hcell, ?_, ?_⟩
  · rw [idealMHDConsReconE_def, idealMHDPressure_idealMHDOfPrim _ (by norm_num)]
    apply idealMHDReconE_seven_pos 1 (by norm_num) (by norm_num) (by norm_num)
    · simpa [idealMHDPrimGrid_apply] using (hcell (-1) 0).2
    · simpa [idealMHDPrimGrid_apply] using (hcell 0 0).2
    · simpa [idealMHDPrimGrid_apply] using (hcell 1 0).2
  · rw [idealMHDPressure_def, reconEast_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, genMinmodSlope_def, minmod3_eq_ite, U]
    norm_num

end PrimitiveVsConservativeWitness

end Papers.arxiv_2212_02682
