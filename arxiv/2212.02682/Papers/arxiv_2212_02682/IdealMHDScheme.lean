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

public import Papers.arxiv_2212_02682.IdealMHDQuadrature
public import Papers.arxiv_2212_02682.IdealMHDSpeeds

/-!
# Semi-Discrete 2D PCCU Operator and Flux Cancellation for Ideal MHD

Formalization of the central-upwind numerical fluxes, the two-dimensional semi-discrete
path-conservative central-upwind (PCCU) right-hand side, constant-state well-balancing, and the
semi-discrete divergence-sum vanishing
proof (`\label{sec224}`, `\label{2.29}`–`\label{2.30}`) from Chertock, Kurganov, Redle, and Wu
(`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `idealMHDInterfaceFluxX`, `idealMHDInterfaceFluxY`, `idealMHDInterfaceFluxX_eq_hllFlux`,
  `idealMHDInterfaceFluxY_eq_hllFlux`, `idealMHDCUFluxX`, `idealMHDCUFluxY`, `idealMHDPCCURHS`.
- `idealMHDConsRecon_const`, `idealMHDCUFlux_const`, `idealMHDPCCURHS_const`.
- `idealMHDDivLinearMap`, `idealMHDPCCURHS_eight_add_nine`,
  `idealMHDSlopeX_eight_add_nine_eq_zero`, `idealMHDSlopeY_eight_add_nine_eq_zero`,
  `idealMHDRecon_eight_add_nine_eq_zero`, `idealMHDCUFluxX_eight_add_nine_eq_zero`,
  `idealMHDCUFluxY_eight_add_nine_eq_zero`, `idealMHDPCCURHS_eight_add_nine_eq_zero`.

## Source correspondence

- `main.tex` lines 369–413 and 667–734 (`arXiv:2212.02682v1`):
  `\label{sec22}`, `\label{2.30}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section PCCUScheme

/-- Central-upwind $x$-directional numerical interface flux between reconstructed primitive states
with tangential velocity derivatives. -/
def idealMHDInterfaceFluxX (γ uyE uyW : ℝ) (WE WW : Fin 10 → ℝ) : Fin 10 → ℝ :=
  hllStarFlux (idealMHDSpeedXMinus γ WE WW) (idealMHDSpeedXPlus γ WE WW)
    (idealMHDOfPrim γ WE) (idealMHDOfPrim γ WW)
    (idealMHDFluxX γ uyE (idealMHDOfPrim γ WE)) (idealMHDFluxX γ uyW (idealMHDOfPrim γ WW))
lemma idealMHDInterfaceFluxX_def (γ uyE uyW : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDInterfaceFluxX γ uyE uyW WE WW =
      hllStarFlux (idealMHDSpeedXMinus γ WE WW) (idealMHDSpeedXPlus γ WE WW)
        (idealMHDOfPrim γ WE) (idealMHDOfPrim γ WW)
        (idealMHDFluxX γ uyE (idealMHDOfPrim γ WE))
        (idealMHDFluxX γ uyW (idealMHDOfPrim γ WW)) := rfl

/-- Central-upwind $y$-directional numerical interface flux between reconstructed primitive states
with tangential velocity derivatives. -/
def idealMHDInterfaceFluxY (γ vxN vxS : ℝ) (WN WS : Fin 10 → ℝ) : Fin 10 → ℝ :=
  hllStarFlux (idealMHDSpeedYMinus γ WN WS) (idealMHDSpeedYPlus γ WN WS)
    (idealMHDOfPrim γ WN) (idealMHDOfPrim γ WS)
    (idealMHDFluxY γ vxN (idealMHDOfPrim γ WN)) (idealMHDFluxY γ vxS (idealMHDOfPrim γ WS))
lemma idealMHDInterfaceFluxY_def (γ vxN vxS : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDInterfaceFluxY γ vxN vxS WN WS =
      hllStarFlux (idealMHDSpeedYMinus γ WN WS) (idealMHDSpeedYPlus γ WN WS)
        (idealMHDOfPrim γ WN) (idealMHDOfPrim γ WS)
        (idealMHDFluxY γ vxN (idealMHDOfPrim γ WN))
        (idealMHDFluxY γ vxS (idealMHDOfPrim γ WS)) := rfl

private lemma idealMHD_hllStarFlux_eq_hllFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    {sL sR : ℝ} (hsL : sL ≤ 0) (hsR : 0 ≤ sR) (hlt : sL < sR) (uL uR fL fR : E) :
    hllStarFlux sL sR uL uR fL fR = hllFlux sL sR uL uR fL fR := by
  rcases hsL.eq_or_lt with rfl | hsL_neg
  · rw [hllFlux_of_nonneg_left le_rfl, hllStarFlux_zero_left hlt.ne']
  · rcases hsR.eq_or_lt with h0 | hsR_pos
    · rw [← h0, hllFlux_of_nonpos_right hsL_neg le_rfl, hllStarFlux_zero_right hsL_neg.ne]
    · rw [hllFlux_of_neg_of_pos hsL_neg hsR_pos]

/-- Whenever $\gamma > 0$ and the left reconstructed density and pressure are strictly positive,
`idealMHDInterfaceFluxX` and `idealMHDInterfaceFluxY` agree identically with `hllFlux`. -/
theorem idealMHDInterfaceFluxX_eq_hllFlux {γ : ℝ} (uyE uyW : ℝ) {WE WW : Fin 10 → ℝ}
    (hγ : 0 < γ) (hρ : 0 < WE 0) (hp : 0 < WE 7) :
    idealMHDInterfaceFluxX γ uyE uyW WE WW =
      hllFlux (idealMHDSpeedXMinus γ WE WW) (idealMHDSpeedXPlus γ WE WW)
        (idealMHDOfPrim γ WE) (idealMHDOfPrim γ WW)
        (idealMHDFluxX γ uyE (idealMHDOfPrim γ WE))
        (idealMHDFluxX γ uyW (idealMHDOfPrim γ WW)) :=
  idealMHD_hllStarFlux_eq_hllFlux (idealMHDSpeedXMinus_nonpos γ WE WW)
    (idealMHDSpeedXPlus_nonneg γ WE WW) (idealMHDSpeedXMinus_lt_idealMHDSpeedXPlus hρ hγ hp) _ _ _ _
theorem idealMHDInterfaceFluxY_eq_hllFlux {γ : ℝ} (vxN vxS : ℝ) {WN WS : Fin 10 → ℝ}
    (hγ : 0 < γ) (hρ : 0 < WN 0) (hp : 0 < WN 7) :
    idealMHDInterfaceFluxY γ vxN vxS WN WS =
      hllFlux (idealMHDSpeedYMinus γ WN WS) (idealMHDSpeedYPlus γ WN WS)
        (idealMHDOfPrim γ WN) (idealMHDOfPrim γ WS)
        (idealMHDFluxY γ vxN (idealMHDOfPrim γ WN))
        (idealMHDFluxY γ vxS (idealMHDOfPrim γ WS)) :=
  idealMHD_hllStarFlux_eq_hllFlux (idealMHDSpeedYMinus_nonpos γ WN WS)
    (idealMHDSpeedYPlus_nonneg γ WN WS) (idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus hρ hγ hp) _ _ _ _

variable {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

/-- Grid central-upwind numerical flux $\bm{\mathcal{F}}_{j+1/2, k}$ using cell-centered
tangential $y$-velocity slopes. -/
def idealMHDCUFluxX (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  idealMHDInterfaceFluxX γ (idealMHDSlopeY θ dx dy W j k 1)
    (idealMHDSlopeY θ dx dy W (j + 1) k 1)
    (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k)
lemma idealMHDCUFluxX_def (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDCUFluxX γ θ dx dy W j k =
      idealMHDInterfaceFluxX γ (idealMHDSlopeY θ dx dy W j k 1)
        (idealMHDSlopeY θ dx dy W (j + 1) k 1)
        (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k) := rfl

/-- Grid central-upwind numerical flux $\bm{\mathcal{G}}_{j, k+1/2}$ using cell-centered
tangential $x$-velocity slopes. -/
def idealMHDCUFluxY (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  idealMHDInterfaceFluxY γ (idealMHDSlopeX θ dx dy W j k 2)
    (idealMHDSlopeX θ dx dy W j (k + 1) 2)
    (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1))
lemma idealMHDCUFluxY_def (γ θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDCUFluxY γ θ dx dy W j k =
      idealMHDInterfaceFluxY γ (idealMHDSlopeX θ dx dy W j k 2)
        (idealMHDSlopeX θ dx dy W j (k + 1) 2)
        (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)) := rfl

/-- Agreement of `idealMHDCUFluxX` and `idealMHDCUFluxY` with `hllFlux` under $\gamma > 0$ and
strictly positive left interface density and pressure. -/
theorem idealMHDCUFluxX_eq_hllFlux {γ θ dx dy : ℝ} {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hγ : 0 < γ) (hρ : 0 < idealMHDReconE θ dx dy W j k 0)
    (hp : 0 < idealMHDReconE θ dx dy W j k 7) :
    idealMHDCUFluxX γ θ dx dy W j k =
      hllFlux
        (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j k)
          (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j k)
          (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDConsReconE γ θ dx dy W j k) (idealMHDConsReconW γ θ dx dy W (j + 1) k)
        (idealMHDFluxX γ (idealMHDSlopeY θ dx dy W j k 1) (idealMHDConsReconE γ θ dx dy W j k))
        (idealMHDFluxX γ (idealMHDSlopeY θ dx dy W (j + 1) k 1)
          (idealMHDConsReconW γ θ dx dy W (j + 1) k)) :=
  idealMHDInterfaceFluxX_eq_hllFlux _ _ hγ hρ hp
theorem idealMHDCUFluxY_eq_hllFlux {γ θ dx dy : ℝ} {W : ιx → ιy → Fin 10 → ℝ} {j : ιx} {k : ιy}
    (hγ : 0 < γ) (hρ : 0 < idealMHDReconN θ dx dy W j k 0)
    (hp : 0 < idealMHDReconN θ dx dy W j k 7) :
    idealMHDCUFluxY γ θ dx dy W j k =
      hllFlux
        (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k)
          (idealMHDReconS θ dx dy W j (k + 1)))
        (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k)
          (idealMHDReconS θ dx dy W j (k + 1)))
        (idealMHDConsReconN γ θ dx dy W j k) (idealMHDConsReconS γ θ dx dy W j (k + 1))
        (idealMHDFluxY γ (idealMHDSlopeX θ dx dy W j k 2) (idealMHDConsReconN γ θ dx dy W j k))
        (idealMHDFluxY γ (idealMHDSlopeX θ dx dy W j (k + 1) 2)
          (idealMHDConsReconS γ θ dx dy W j (k + 1))) :=
  idealMHDInterfaceFluxY_eq_hllFlux _ _ hγ hρ hp

/-- Full two-dimensional semi-discrete path-conservative central-upwind right-hand side operator
for the 10-component augmented ideal MHD system. -/
def idealMHDPCCURHS (γ θ dx dy : ℝ) (U : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) : Fin 10 → ℝ :=
  let W := idealMHDPrimGrid γ U
  pccuRHS2D dx dy
    (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
    (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
    (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
    (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
    (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
    (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
    (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
    (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
    (idealMHDCUFluxX γ θ dx dy W (j - 1) k) (idealMHDCUFluxX γ θ dx dy W j k)
    (idealMHDCellNonconsX dx (W j k) (idealMHDSlopeX θ dx dy W j k))
    (idealMHDPathNonconsX (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
    (idealMHDPathNonconsX (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
    (idealMHDCUFluxY γ θ dx dy W j (k - 1)) (idealMHDCUFluxY γ θ dx dy W j k)
    (idealMHDCellNonconsY dy (W j k) (idealMHDSlopeY θ dx dy W j k))
    (idealMHDPathNonconsY (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
    (idealMHDPathNonconsY (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
lemma idealMHDPCCURHS_def (γ θ dx dy : ℝ) (U : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDPCCURHS γ θ dx dy U j k =
      let W := idealMHDPrimGrid γ U
      pccuRHS2D dx dy
        (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
        (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
        (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
        (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
        (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
        (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
        (idealMHDCUFluxX γ θ dx dy W (j - 1) k) (idealMHDCUFluxX γ θ dx dy W j k)
        (idealMHDCellNonconsX dx (W j k) (idealMHDSlopeX θ dx dy W j k))
        (idealMHDPathNonconsX (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
        (idealMHDPathNonconsX (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDCUFluxY γ θ dx dy W j (k - 1)) (idealMHDCUFluxY γ θ dx dy W j k)
        (idealMHDCellNonconsY dy (W j k) (idealMHDSlopeY θ dx dy W j k))
        (idealMHDPathNonconsY (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
        (idealMHDPathNonconsY (idealMHDReconN θ dx dy W j k)
          (idealMHDReconS θ dx dy W j (k + 1))) := rfl

lemma idealMHDSyncSigma_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSyncSigma θ dx dy (fun _ _ ↦ W₀) j k = 0 := by
  rw [idealMHDSyncSigma_def, genMinmodSlope_const, genMinmodSlope_const, syncDivFreeFactor_def,
    syncSlopeRatio_zero_left, syncSlopeRatio_zero_left, min_self, min_eq_right zero_le_one]
lemma idealMHDSlopeX_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSlopeX θ dx dy (fun _ _ ↦ W₀) j k = 0 := by
  ext i; by_cases hi : i = 4
  · subst hi; rw [idealMHDSlopeX_four, idealMHDSyncSigma_const, zero_mul, Pi.zero_apply]
  · rw [idealMHDSlopeX_of_ne_four _ _ _ _ _ _ hi, genMinmodSlope_const, Pi.zero_apply]
lemma idealMHDSlopeY_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDSlopeY θ dx dy (fun _ _ ↦ W₀) j k = 0 := by
  ext i; by_cases hi : i = 5
  · subst hi; rw [idealMHDSlopeY_five, idealMHDSyncSigma_const, zero_mul, Pi.zero_apply]
  · rw [idealMHDSlopeY_of_ne_five _ _ _ _ _ _ hi, genMinmodSlope_const, Pi.zero_apply]
lemma idealMHDReconE_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconE θ dx dy (fun _ _ ↦ W₀) j k = W₀ := by
  rw [idealMHDReconE_def, idealMHDSlopeX_const, reconEast_zero_slope]
lemma idealMHDReconW_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconW θ dx dy (fun _ _ ↦ W₀) j k = W₀ := by
  rw [idealMHDReconW_def, idealMHDSlopeX_const, reconWest_zero_slope]
lemma idealMHDReconN_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconN θ dx dy (fun _ _ ↦ W₀) j k = W₀ := by
  rw [idealMHDReconN_def, idealMHDSlopeY_const, reconNorth_zero_slope]
lemma idealMHDReconS_const (θ dx dy : ℝ) (W₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDReconS θ dx dy (fun _ _ ↦ W₀) j k = W₀ := by
  rw [idealMHDReconS_def, idealMHDSlopeY_const, reconSouth_zero_slope]

/-- Consistency and constant-state preservation for `idealMHDCUFluxX`, `idealMHDCUFluxY`, and
`idealMHDPCCURHS` on spatially constant grids `fun _ _ ↦ U₀`. -/
theorem idealMHDConsRecon_const {γ : ℝ} (θ dx dy : ℝ) {U₀ : Fin 10 → ℝ}
    (hρ : U₀ 0 ≠ 0) (hγ : γ ≠ 1) (j : ιx) (k : ιy) :
    idealMHDConsReconE γ θ dx dy (idealMHDPrimGrid γ (fun _ _ ↦ U₀)) j k = U₀ ∧
      idealMHDConsReconW γ θ dx dy (idealMHDPrimGrid γ (fun _ _ ↦ U₀)) j k = U₀ ∧
      idealMHDConsReconN γ θ dx dy (idealMHDPrimGrid γ (fun _ _ ↦ U₀)) j k = U₀ ∧
      idealMHDConsReconS γ θ dx dy (idealMHDPrimGrid γ (fun _ _ ↦ U₀)) j k = U₀ := by
  have hgrid : idealMHDPrimGrid γ (fun (_ : ιx) (_ : ιy) ↦ U₀) =
      fun _ _ ↦ idealMHDToPrim γ U₀ := rfl
  rw [hgrid]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [idealMHDConsReconE_def, idealMHDReconE_const, idealMHDOfPrim_idealMHDToPrim hρ hγ]
  · rw [idealMHDConsReconW_def, idealMHDReconW_const, idealMHDOfPrim_idealMHDToPrim hρ hγ]
  · rw [idealMHDConsReconN_def, idealMHDReconN_const, idealMHDOfPrim_idealMHDToPrim hρ hγ]
  · rw [idealMHDConsReconS_def, idealMHDReconS_const, idealMHDOfPrim_idealMHDToPrim hρ hγ]

theorem idealMHDCUFlux_const {γ : ℝ} (θ dx dy : ℝ) {U₀ : Fin 10 → ℝ}
    (hρ : 0 < U₀ 0) (hγ_pos : 0 < γ) (hγ_ne : γ ≠ 1) (hp : 0 < idealMHDPressure γ U₀)
    (j : ιx) (k : ιy) :
    idealMHDCUFluxX γ θ dx dy (idealMHDPrimGrid γ (fun _ _ ↦ U₀)) j k = idealMHDFluxX γ 0 U₀ ∧
      idealMHDCUFluxY γ θ dx dy (idealMHDPrimGrid γ (fun _ _ ↦ U₀)) j k = idealMHDFluxY γ 0 U₀ := by
  let W₀ := idealMHDToPrim γ U₀
  have hgrid : idealMHDPrimGrid γ (fun (_ : ιx) (_ : ιy) ↦ U₀) = fun _ _ ↦ W₀ := rfl
  have hWρ : 0 < W₀ 0 := hρ; have hWp : 0 < W₀ 7 := hp
  refine ⟨?_, ?_⟩
  · rw [idealMHDCUFluxX_def, hgrid, idealMHDSlopeY_const, idealMHDSlopeY_const,
      idealMHDReconE_const, idealMHDReconW_const, Pi.zero_apply, idealMHDInterfaceFluxX_def,
      idealMHDOfPrim_idealMHDToPrim hρ.ne' hγ_ne,
      hllStarFlux_self (idealMHDSpeedXMinus_lt_idealMHDSpeedXPlus hWρ hγ_pos hWp).ne]
  · rw [idealMHDCUFluxY_def, hgrid, idealMHDSlopeX_const, idealMHDSlopeX_const,
      idealMHDReconN_const, idealMHDReconS_const, Pi.zero_apply, idealMHDInterfaceFluxY_def,
      idealMHDOfPrim_idealMHDToPrim hρ.ne' hγ_ne,
      hllStarFlux_self (idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus hWρ hγ_pos hWp).ne]

theorem idealMHDPCCURHS_const (γ θ dx dy : ℝ) (U₀ : Fin 10 → ℝ) (j : ιx) (k : ιy) :
    idealMHDPCCURHS γ θ dx dy (fun _ _ ↦ U₀) j k = 0 := by
  let W₀ := idealMHDToPrim γ U₀
  have hgrid : idealMHDPrimGrid γ (fun (_ : ιx) (_ : ιy) ↦ U₀) = fun _ _ ↦ W₀ := rfl
  rw [idealMHDPCCURHS_def]; dsimp only; rw [hgrid]; apply pccuRHS2D_eq_zero
  · rw [idealMHDCUFluxX_def, idealMHDCUFluxX_def]
    simp only [idealMHDSlopeY_const, idealMHDReconE_const, idealMHDReconW_const]
  · rw [idealMHDSlopeX_const, idealMHDCellNonconsX_def]; ext i; fin_cases i <;> simp
  · rw [idealMHDReconE_const, idealMHDReconW_const, idealMHDPathNonconsX_def]
    ext i; fin_cases i <;> simp
  · rw [idealMHDReconE_const, idealMHDReconW_const, idealMHDPathNonconsX_def]
    ext i; fin_cases i <;> simp
  · rw [idealMHDCUFluxY_def, idealMHDCUFluxY_def]
    simp only [idealMHDSlopeX_const, idealMHDReconN_const, idealMHDReconS_const]
  · rw [idealMHDSlopeY_const, idealMHDCellNonconsY_def]; ext i; fin_cases i <;> simp
  · rw [idealMHDReconN_const, idealMHDReconS_const, idealMHDPathNonconsY_def]
    ext i; fin_cases i <;> simp
  · rw [idealMHDReconN_const, idealMHDReconS_const, idealMHDPathNonconsY_def]
    ext i; fin_cases i <;> simp

end PCCUScheme

section LocalDivergenceFree

/-- Linear functional extracting $V_8 + V_9$ ($A + B$) of the ninth and tenth state components. -/
def idealMHDDivLinearMap : (Fin 10 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 8 + LinearMap.proj 9
lemma idealMHDDivLinearMap_def : idealMHDDivLinearMap =
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) 8 + LinearMap.proj 9 := rfl
@[simp, grind =] lemma idealMHDDivLinearMap_apply (V : Fin 10 → ℝ) :
    idealMHDDivLinearMap V = V 8 + V 9 := rfl
@[grind =] lemma idealMHDDivLinearMap_cellNonconsX (dx : ℝ) (W Wx : Fin 10 → ℝ) :
    idealMHDDivLinearMap (idealMHDCellNonconsX dx W Wx) = 0 := by simp
@[grind =] lemma idealMHDDivLinearMap_cellNonconsY (dy : ℝ) (W Wy : Fin 10 → ℝ) :
    idealMHDDivLinearMap (idealMHDCellNonconsY dy W Wy) = 0 := by simp
@[grind =] lemma idealMHDDivLinearMap_pathNonconsX (WE WW : Fin 10 → ℝ) :
    idealMHDDivLinearMap (idealMHDPathNonconsX WE WW) = 0 := by simp
@[grind =] lemma idealMHDDivLinearMap_pathNonconsY (WN WS : Fin 10 → ℝ) :
    idealMHDDivLinearMap (idealMHDPathNonconsY WN WS) = 0 := by simp

variable {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

/-- Exact conservative flux-difference identity for the sum of the ninth and tenth components of
`idealMHDPCCURHS`: all cell and interface nonconservative contributions drop out identically. -/
theorem idealMHDPCCURHS_eight_add_nine (γ θ dx dy : ℝ) (U : ιx → ιy → Fin 10 → ℝ)
    (j : ιx) (k : ιy) :
    idealMHDPCCURHS γ θ dx dy U j k 8 + idealMHDPCCURHS γ θ dx dy U j k 9 =
      -(dx⁻¹ * ((idealMHDCUFluxX γ θ dx dy (idealMHDPrimGrid γ U) j k 8 +
          idealMHDCUFluxX γ θ dx dy (idealMHDPrimGrid γ U) j k 9) -
        (idealMHDCUFluxX γ θ dx dy (idealMHDPrimGrid γ U) (j - 1) k 8 +
          idealMHDCUFluxX γ θ dx dy (idealMHDPrimGrid γ U) (j - 1) k 9))) +
      -(dy⁻¹ * ((idealMHDCUFluxY γ θ dx dy (idealMHDPrimGrid γ U) j k 8 +
          idealMHDCUFluxY γ θ dx dy (idealMHDPrimGrid γ U) j k 9) -
        (idealMHDCUFluxY γ θ dx dy (idealMHDPrimGrid γ U) j (k - 1) 8 +
          idealMHDCUFluxY γ θ dx dy (idealMHDPrimGrid γ U) j (k - 1) 9))) := by
  let W := idealMHDPrimGrid γ U
  have hmap := map_pccuRHS2D idealMHDDivLinearMap dx dy
    (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
    (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
    (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
    (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
    (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
    (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
    (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
    (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
    (idealMHDCUFluxX γ θ dx dy W (j - 1) k) (idealMHDCUFluxX γ θ dx dy W j k)
    (idealMHDCellNonconsX dx (W j k) (idealMHDSlopeX θ dx dy W j k))
    (idealMHDPathNonconsX (idealMHDReconE θ dx dy W (j - 1) k) (idealMHDReconW θ dx dy W j k))
    (idealMHDPathNonconsX (idealMHDReconE θ dx dy W j k) (idealMHDReconW θ dx dy W (j + 1) k))
    (idealMHDCUFluxY γ θ dx dy W j (k - 1)) (idealMHDCUFluxY γ θ dx dy W j k)
    (idealMHDCellNonconsY dy (W j k) (idealMHDSlopeY θ dx dy W j k))
    (idealMHDPathNonconsY (idealMHDReconN θ dx dy W j (k - 1)) (idealMHDReconS θ dx dy W j k))
    (idealMHDPathNonconsY (idealMHDReconN θ dx dy W j k) (idealMHDReconS θ dx dy W j (k + 1)))
  rw [← idealMHDDivLinearMap_apply, idealMHDPCCURHS_def]; dsimp only
  change idealMHDDivLinearMap (pccuRHS2D dx dy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = _
  rw [hmap]; simp [pccuRHS2D_def, pccuDirBalance_def, W]

/-- Slope cancellation $(A_x)_{j,k} + (B_x)_{j,k} = 0$ and $(A_y)_{j,k} + (B_y)_{j,k} = 0$
whenever $\bar A + \bar B = 0$ across the 3-point stencil. -/
theorem idealMHDSlopeX_eight_add_nine_eq_zero (θ dx dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    {j : ιx} {k : ιy} (hL : W (j - 1) k 8 + W (j - 1) k 9 = 0)
    (hC : W j k 8 + W j k 9 = 0) (hR : W (j + 1) k 8 + W (j + 1) k 9 = 0) :
    idealMHDSlopeX θ dx dy W j k 8 + idealMHDSlopeX θ dx dy W j k 9 = 0 := by
  rw [idealMHDSlopeX_eight, idealMHDSlopeX_nine]
  exact genMinmodSlope_add_eq_zero_of_add_eq_zero θ dx hL hC hR

theorem idealMHDSlopeY_eight_add_nine_eq_zero (θ dx dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    {j : ιx} {k : ιy} (hS : W j (k - 1) 8 + W j (k - 1) 9 = 0)
    (hC : W j k 8 + W j k 9 = 0) (hN : W j (k + 1) 8 + W j (k + 1) 9 = 0) :
    idealMHDSlopeY θ dx dy W j k 8 + idealMHDSlopeY θ dx dy W j k 9 = 0 := by
  rw [idealMHDSlopeY_eight, idealMHDSlopeY_nine]
  exact genMinmodSlope_add_eq_zero_of_add_eq_zero θ dy hS hC hN

/-- Cancellation of reconstructed $A + B$ at all four cell interfaces whenever
$\bar A_{j',k'} + \bar B_{j',k'} = 0$ everywhere on the mesh. -/
theorem idealMHDRecon_eight_add_nine_eq_zero (θ dx dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    (hW : ∀ j' k', W j' k' 8 + W j' k' 9 = 0) (j : ιx) (k : ιy) :
    idealMHDReconE θ dx dy W j k 8 + idealMHDReconE θ dx dy W j k 9 = 0 ∧
      idealMHDReconW θ dx dy W j k 8 + idealMHDReconW θ dx dy W j k 9 = 0 ∧
      idealMHDReconN θ dx dy W j k 8 + idealMHDReconN θ dx dy W j k 9 = 0 ∧
      idealMHDReconS θ dx dy W j k 8 + idealMHDReconS θ dx dy W j k 9 = 0 := by
  have hx := idealMHDSlopeX_eight_add_nine_eq_zero θ dx dy (hW (j - 1) k) (hW j k) (hW (j + 1) k)
  have hy := idealMHDSlopeY_eight_add_nine_eq_zero θ dx dy (hW j (k - 1)) (hW j k) (hW j (k + 1))
  have hc := hW j k; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [idealMHDReconE_apply, idealMHDReconE_apply]; linear_combination hc + (dx / 2) * hx
  · rw [idealMHDReconW_apply, idealMHDReconW_apply]; linear_combination hc - (dx / 2) * hx
  · rw [idealMHDReconN_apply, idealMHDReconN_apply]; linear_combination hc + (dy / 2) * hy
  · rw [idealMHDReconS_apply, idealMHDReconS_apply]; linear_combination hc - (dy / 2) * hy

/-- Vanishing of the sums $\mathcal{F}^{(9)}_{j+1/2,k} + \mathcal{F}^{(10)}_{j+1/2,k}$ and
$\mathcal{G}^{(9)}_{j,k+1/2} + \mathcal{G}^{(10)}_{j,k+1/2}$ when $\bar A + \bar B = 0$
everywhere. -/
theorem idealMHDCUFluxX_eight_add_nine_eq_zero (γ θ dx dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    (hW : ∀ j' k', W j' k' 8 + W j' k' 9 = 0) (j : ιx) (k : ιy) :
    idealMHDCUFluxX γ θ dx dy W j k 8 + idealMHDCUFluxX γ θ dx dy W j k 9 = 0 := by
  have hE : idealMHDOfPrim γ (idealMHDReconE θ dx dy W j k) 8 +
      idealMHDOfPrim γ (idealMHDReconE θ dx dy W j k) 9 = 0 :=
    (idealMHDRecon_eight_add_nine_eq_zero θ dx dy hW j k).1
  have hW1 : idealMHDOfPrim γ (idealMHDReconW θ dx dy W (j + 1) k) 8 +
      idealMHDOfPrim γ (idealMHDReconW θ dx dy W (j + 1) k) 9 = 0 :=
    (idealMHDRecon_eight_add_nine_eq_zero θ dx dy hW (j + 1) k).2.1
  rw [← idealMHDDivLinearMap_apply, idealMHDCUFluxX_def, idealMHDInterfaceFluxX_def]
  apply map_hllStarFlux_eq_zero
  · simpa using hE
  · simpa using hW1
  · rw [idealMHDDivLinearMap_apply, idealMHDFluxX_eight_add_nine, hE, mul_zero]
  · rw [idealMHDDivLinearMap_apply, idealMHDFluxX_eight_add_nine, hW1, mul_zero]

theorem idealMHDCUFluxY_eight_add_nine_eq_zero (γ θ dx dy : ℝ) {W : ιx → ιy → Fin 10 → ℝ}
    (hW : ∀ j' k', W j' k' 8 + W j' k' 9 = 0) (j : ιx) (k : ιy) :
    idealMHDCUFluxY γ θ dx dy W j k 8 + idealMHDCUFluxY γ θ dx dy W j k 9 = 0 := by
  have hN : idealMHDOfPrim γ (idealMHDReconN θ dx dy W j k) 8 +
      idealMHDOfPrim γ (idealMHDReconN θ dx dy W j k) 9 = 0 :=
    (idealMHDRecon_eight_add_nine_eq_zero θ dx dy hW j k).2.2.1
  have hS1 : idealMHDOfPrim γ (idealMHDReconS θ dx dy W j (k + 1)) 8 +
      idealMHDOfPrim γ (idealMHDReconS θ dx dy W j (k + 1)) 9 = 0 :=
    (idealMHDRecon_eight_add_nine_eq_zero θ dx dy hW j (k + 1)).2.2.2
  rw [← idealMHDDivLinearMap_apply, idealMHDCUFluxY_def, idealMHDInterfaceFluxY_def]
  apply map_hllStarFlux_eq_zero
  · simpa using hN
  · simpa using hS1
  · rw [idealMHDDivLinearMap_apply, idealMHDFluxY_eight_add_nine, hN, mul_zero]
  · rw [idealMHDDivLinearMap_apply, idealMHDFluxY_eight_add_nine, hS1, mul_zero]

/-- Semi-discrete local divergence-free vanishing: whenever $\bar A_{j',k'} + \bar B_{j',k'} = 0$
for all $j', k'$, the sum of the ninth and tenth components of `idealMHDPCCURHS` vanishes at every
cell $(j, k)$. -/
theorem idealMHDPCCURHS_eight_add_nine_eq_zero (γ θ dx dy : ℝ) {U : ιx → ιy → Fin 10 → ℝ}
    (hU : ∀ j' k', U j' k' 8 + U j' k' 9 = 0) (j : ιx) (k : ιy) :
    idealMHDPCCURHS γ θ dx dy U j k 8 + idealMHDPCCURHS γ θ dx dy U j k 9 = 0 := by
  have hW : ∀ j' k', idealMHDPrimGrid γ U j' k' 8 + idealMHDPrimGrid γ U j' k' 9 = 0 := hU
  rw [idealMHDPCCURHS_eight_add_nine, idealMHDCUFluxX_eight_add_nine_eq_zero γ θ dx dy hW j k,
    idealMHDCUFluxX_eight_add_nine_eq_zero γ θ dx dy hW (j - 1) k,
    idealMHDCUFluxY_eight_add_nine_eq_zero γ θ dx dy hW j k,
    idealMHDCUFluxY_eight_add_nine_eq_zero γ θ dx dy hW j (k - 1)]
  simp

end LocalDivergenceFree

end Papers.arxiv_2212_02682
