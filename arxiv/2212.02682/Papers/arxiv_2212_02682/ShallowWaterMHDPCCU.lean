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

public import Papers.arxiv_2212_02682.ShallowWaterMHDQuadrature

/-!
# Locally Divergence-Free 2D PCCU Scheme for Shallow Water MHD

Formalization of the two-dimensional semi-discrete path-conservative central-upwind (PCCU) scheme
for the augmented shallow water MHD system, constant-state well-balancing, and
discrete-time (SSP Runge–Kutta) and continuous-time ODE local divergence-free invariance from
Chertock, Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `swmhdCUFluxX`, `swmhdCUFluxY`, `swmhdCUFluxX_eq_hllFlux`, `swmhdCUFluxY_eq_hllFlux`,
  `swmhdGridFluxX`, `swmhdGridFluxY`, `swmhdPCCURHS`, `swmhdPCCURHS_const`.
- `swmhdDivLinearMap`, `swmhdDivFreeSubmodule`, `swmhdGridFluxX_five_add_six_eq_zero`,
  `swmhdGridFluxY_five_add_six_eq_zero`, `swmhdPCCURHS_five_add_six_eq_zero`,
  `swmhdPCCURHS_mem_divFreeSubmodule`, `swmhd_iterate_shuOsherRK3Step_divFree`.
- `swmhd_ode_divFree_of_bounded`, `swmhd_ode_divFree_fintype`, `exists_swmhd_divFree_nontrivial`,
  `exists_swmhd_not_divFree_nontrivial`.

## Source correspondence

- `main.tex` lines 931–1082 (`arXiv:2212.02682v1`): `\label{sec32}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section PCCUScheme

/-- Central-upwind $x$-interface numerical flux $\bm{\mathcal{F}}_{j+1/2, k}$ via `hllStarFlux`,
using transverse derivative `uy` on each side of the interface. -/
def swmhdCUFluxX (g uyL uyR : ℝ) (WE WW : Fin 7 → ℝ) : Fin 7 → ℝ :=
  hllStarFlux (swmhdSpeedXMinus g WE WW) (swmhdSpeedXPlus g WE WW)
    (swmhdOfPrim WE) (swmhdOfPrim WW)
    (swmhdFluxX g uyL (swmhdOfPrim WE)) (swmhdFluxX g uyR (swmhdOfPrim WW))
theorem swmhdCUFluxX_def (g uyL uyR : ℝ) (WE WW : Fin 7 → ℝ) : swmhdCUFluxX g uyL uyR WE WW =
    hllStarFlux (swmhdSpeedXMinus g WE WW) (swmhdSpeedXPlus g WE WW)
      (swmhdOfPrim WE) (swmhdOfPrim WW)
      (swmhdFluxX g uyL (swmhdOfPrim WE)) (swmhdFluxX g uyR (swmhdOfPrim WW)) := rfl

/-- Central-upwind $y$-interface numerical flux $\bm{\mathcal{G}}_{j, k+1/2}$ via `hllStarFlux`,
using transverse derivative `vx` on each side of the interface. -/
def swmhdCUFluxY (g vxL vxR : ℝ) (WN WS : Fin 7 → ℝ) : Fin 7 → ℝ :=
  hllStarFlux (swmhdSpeedYMinus g WN WS) (swmhdSpeedYPlus g WN WS)
    (swmhdOfPrim WN) (swmhdOfPrim WS)
    (swmhdFluxY g vxL (swmhdOfPrim WN)) (swmhdFluxY g vxR (swmhdOfPrim WS))
theorem swmhdCUFluxY_def (g vxL vxR : ℝ) (WN WS : Fin 7 → ℝ) : swmhdCUFluxY g vxL vxR WN WS =
    hllStarFlux (swmhdSpeedYMinus g WN WS) (swmhdSpeedYPlus g WN WS)
      (swmhdOfPrim WN) (swmhdOfPrim WS)
      (swmhdFluxY g vxL (swmhdOfPrim WN)) (swmhdFluxY g vxR (swmhdOfPrim WS)) := rfl

private lemma swmhd_hllStar_eq_hllFlux {sL sR : ℝ} (hsL : sL ≤ 0) (hsR : 0 ≤ sR)
    (hlt : sL < sR) (uL uR fL fR : Fin 7 → ℝ) :
    hllStarFlux sL sR uL uR fL fR = hllFlux sL sR uL uR fL fR := by
  rw [hllFlux_def]
  by_cases hm0 : 0 ≤ sL
  · have hm_eq := le_antisymm hsL hm0
    rw [ite_eq_left hm0, hm_eq, hllStarFlux_zero_left (hm_eq ▸ hlt).ne']
  · rw [ite_eq_right hm0]
    by_cases hp0 : sR ≤ 0
    · have hp_eq := le_antisymm hp0 hsR
      rw [ite_eq_left hp0, hp_eq, hllStarFlux_zero_right (hp_eq ▸ hlt).ne]
    · rw [ite_eq_right hp0]

/-- When $g > 0$ and $h^{\mathrm{E}} > 0$, `swmhdCUFluxX` coincides with `hllFlux`. -/
theorem swmhdCUFluxX_eq_hllFlux {g : ℝ} (uyL uyR : ℝ) {WE : Fin 7 → ℝ} (WW : Fin 7 → ℝ)
    (hg : 0 < g) (hWE : 0 < WE 0) :
    swmhdCUFluxX g uyL uyR WE WW =
      hllFlux (swmhdSpeedXMinus g WE WW) (swmhdSpeedXPlus g WE WW) (swmhdOfPrim WE)
        (swmhdOfPrim WW) (swmhdFluxX g uyL (swmhdOfPrim WE)) (swmhdFluxX g uyR (swmhdOfPrim WW)) :=
  swmhd_hllStar_eq_hllFlux (swmhdSpeedXMinus_nonpos g WE WW) (swmhdSpeedXPlus_nonneg g WE WW)
    (swmhdSpeedXMinus_lt_swmhdSpeedXPlus WW hg hWE) _ _ _ _

/-- When $g > 0$ and $h^{\mathrm{N}} > 0$, `swmhdCUFluxY` coincides with `hllFlux`. -/
theorem swmhdCUFluxY_eq_hllFlux {g : ℝ} (vxL vxR : ℝ) {WN : Fin 7 → ℝ} (WS : Fin 7 → ℝ)
    (hg : 0 < g) (hWN : 0 < WN 0) :
    swmhdCUFluxY g vxL vxR WN WS =
      hllFlux (swmhdSpeedYMinus g WN WS) (swmhdSpeedYPlus g WN WS) (swmhdOfPrim WN)
        (swmhdOfPrim WS) (swmhdFluxY g vxL (swmhdOfPrim WN)) (swmhdFluxY g vxR (swmhdOfPrim WS)) :=
  swmhd_hllStar_eq_hllFlux (swmhdSpeedYMinus_nonpos g WN WS) (swmhdSpeedYPlus_nonneg g WN WS)
    (swmhdSpeedYMinus_lt_swmhdSpeedYPlus WS hg hWN) _ _ _ _

section GridScheme
variable {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

/-- Grid-level central-upwind numerical flux $\bm{\mathcal{F}}_{j+1/2, k}$ across the East edge
of cell `(j, k)` using `(u_y)^E = (u_y)_{j,k}` and `(u_y)^W = (u_y)_{j+1,k}`. -/
def swmhdGridFluxX (g θ dx dy : ℝ) (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  let W := swmhdPrimGrid U; let Wy := swmhdSlopeY θ dx dy W
  swmhdCUFluxX g (Wy j k 1) (Wy (j + 1) k 1)
    (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k)
theorem swmhdGridFluxX_def (g θ dx dy : ℝ) (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdGridFluxX g θ dx dy U j k =
      swmhdCUFluxX g (swmhdSlopeY θ dx dy (swmhdPrimGrid U) j k 1)
        (swmhdSlopeY θ dx dy (swmhdPrimGrid U) (j + 1) k 1)
        (swmhdReconE θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid U) (j + 1) k) := rfl

/-- Grid-level central-upwind numerical flux $\bm{\mathcal{G}}_{j, k+1/2}$ across the North edge
of cell `(j, k)` using `(v_x)^N = (v_x)_{j,k}` and `(v_x)^S = (v_x)_{j,k+1}`. -/
def swmhdGridFluxY (g θ dx dy : ℝ) (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  let W := swmhdPrimGrid U; let Wx := swmhdSlopeX θ dx dy W
  swmhdCUFluxY g (Wx j k 2) (Wx j (k + 1) 2)
    (swmhdReconN θ dx dy W j k) (swmhdReconS θ dx dy W j (k + 1))
theorem swmhdGridFluxY_def (g θ dx dy : ℝ) (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdGridFluxY g θ dx dy U j k =
      swmhdCUFluxY g (swmhdSlopeX θ dx dy (swmhdPrimGrid U) j k 2)
        (swmhdSlopeX θ dx dy (swmhdPrimGrid U) j (k + 1) 2)
        (swmhdReconN θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid U) j (k + 1)) := rfl

/-- Full 2-D semi-discrete PCCU right-hand side operator `d/dt U_{j,k} = swmhdPCCURHS ... U j k`
assembled via `pccuRHS2D`. -/
def swmhdPCCURHS (g θ dx dy : ℝ) (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) : Fin 7 → ℝ :=
  let W := swmhdPrimGrid U
  let Wx := swmhdSlopeX θ dx dy W; let Wy := swmhdSlopeY θ dx dy W
  let WE := swmhdReconE θ dx dy W; let WW := swmhdReconW θ dx dy W
  let WN := swmhdReconN θ dx dy W; let WS := swmhdReconS θ dx dy W
  pccuRHS2D dx dy
    (swmhdSpeedXMinus g (WE (j - 1) k) (WW j k)) (swmhdSpeedXPlus g (WE (j - 1) k) (WW j k))
    (swmhdSpeedXMinus g (WE j k) (WW (j + 1) k)) (swmhdSpeedXPlus g (WE j k) (WW (j + 1) k))
    (swmhdSpeedYMinus g (WN j (k - 1)) (WS j k)) (swmhdSpeedYPlus g (WN j (k - 1)) (WS j k))
    (swmhdSpeedYMinus g (WN j k) (WS j (k + 1))) (swmhdSpeedYPlus g (WN j k) (WS j (k + 1)))
    (swmhdGridFluxX g θ dx dy U (j - 1) k) (swmhdGridFluxX g θ dx dy U j k)
    (swmhdCellNonconsX dx (W j k) (Wx j k))
    (swmhdPathNonconsX (WE (j - 1) k) (WW j k)) (swmhdPathNonconsX (WE j k) (WW (j + 1) k))
    (swmhdGridFluxY g θ dx dy U j (k - 1)) (swmhdGridFluxY g θ dx dy U j k)
    (swmhdCellNonconsY dy (W j k) (Wy j k))
    (swmhdPathNonconsY (WN j (k - 1)) (WS j k)) (swmhdPathNonconsY (WN j k) (WS j (k + 1)))

theorem swmhdPCCURHS_def (g θ dx dy : ℝ) (U : ιx → ιy → Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdPCCURHS g θ dx dy U j k =
      let W := swmhdPrimGrid U
      let Wx := swmhdSlopeX θ dx dy W; let Wy := swmhdSlopeY θ dx dy W
      let WE := swmhdReconE θ dx dy W; let WW := swmhdReconW θ dx dy W
      let WN := swmhdReconN θ dx dy W; let WS := swmhdReconS θ dx dy W
      pccuRHS2D dx dy
        (swmhdSpeedXMinus g (WE (j - 1) k) (WW j k)) (swmhdSpeedXPlus g (WE (j - 1) k) (WW j k))
        (swmhdSpeedXMinus g (WE j k) (WW (j + 1) k)) (swmhdSpeedXPlus g (WE j k) (WW (j + 1) k))
        (swmhdSpeedYMinus g (WN j (k - 1)) (WS j k)) (swmhdSpeedYPlus g (WN j (k - 1)) (WS j k))
        (swmhdSpeedYMinus g (WN j k) (WS j (k + 1))) (swmhdSpeedYPlus g (WN j k) (WS j (k + 1)))
        (swmhdGridFluxX g θ dx dy U (j - 1) k) (swmhdGridFluxX g θ dx dy U j k)
        (swmhdCellNonconsX dx (W j k) (Wx j k))
        (swmhdPathNonconsX (WE (j - 1) k) (WW j k)) (swmhdPathNonconsX (WE j k) (WW (j + 1) k))
        (swmhdGridFluxY g θ dx dy U j (k - 1)) (swmhdGridFluxY g θ dx dy U j k)
        (swmhdCellNonconsY dy (W j k) (Wy j k))
        (swmhdPathNonconsY (WN j (k - 1)) (WS j k)) (swmhdPathNonconsY (WN j k) (WS j (k + 1))) :=
  rfl

/-- Constant-state / lake-at-rest preservation: `swmhdPCCURHS` vanishes on constant grids. -/
theorem swmhdPCCURHS_const (g θ dx dy : ℝ) (U₀ : Fin 7 → ℝ) (j : ιx) (k : ιy) :
    swmhdPCCURHS g θ dx dy (fun _ _ ↦ U₀) j k = 0 := by
  have hW_c : (swmhdPrimGrid (ιx := ιx) (ιy := ιy) fun _ _ ↦ U₀) = fun _ _ ↦ swmhdToPrim U₀ := rfl
  have hSx := swmhdSlopeX_const (ιx := ιx) (ιy := ιy) θ dx dy (swmhdToPrim U₀)
  have hSy := swmhdSlopeY_const (ιx := ιx) (ιy := ιy) θ dx dy (swmhdToPrim U₀)
  have hE : ∀ a b, swmhdReconE θ dx dy (fun (_ : ιx) (_ : ιy) ↦ swmhdToPrim U₀) a b =
      swmhdToPrim U₀ := fun a b ↦ by ext i; simp [hSx a b]
  have hW : ∀ a b, swmhdReconW θ dx dy (fun (_ : ιx) (_ : ιy) ↦ swmhdToPrim U₀) a b =
      swmhdToPrim U₀ := fun a b ↦ by ext i; simp [hSx a b]
  have hN : ∀ a b, swmhdReconN θ dx dy (fun (_ : ιx) (_ : ιy) ↦ swmhdToPrim U₀) a b =
      swmhdToPrim U₀ := fun a b ↦ by ext i; simp [hSy a b]
  have hS : ∀ a b, swmhdReconS θ dx dy (fun (_ : ιx) (_ : ιy) ↦ swmhdToPrim U₀) a b =
      swmhdToPrim U₀ := fun a b ↦ by ext i; simp [hSy a b]
  have hfx : ∀ a, swmhdGridFluxX g θ dx dy (fun (_ : ιx) (_ : ιy) ↦ U₀) a k =
      swmhdGridFluxX g θ dx dy (fun (_ : ιx) (_ : ιy) ↦ U₀) j k := fun a ↦ by
    rw [swmhdGridFluxX_def, swmhdGridFluxX_def, hW_c, hSy, hSy, hSy, hSy, hE, hW, hE, hW]
  have hfy : ∀ b, swmhdGridFluxY g θ dx dy (fun (_ : ιx) (_ : ιy) ↦ U₀) j b =
      swmhdGridFluxY g θ dx dy (fun (_ : ιx) (_ : ιy) ↦ U₀) j k := fun b ↦ by
    rw [swmhdGridFluxY_def, swmhdGridFluxY_def, hW_c, hSx, hSx, hSx, hSx, hN, hS, hN, hS]
  rw [swmhdPCCURHS_def]; dsimp only
  rw [hW_c, hSx, hSy, hE, hW, hE, hW, hN, hS, hN, hS, swmhdCellNonconsX_zero_slope,
    swmhdCellNonconsY_zero_slope, swmhdPathNonconsX_self, swmhdPathNonconsY_self,
    hfx (j - 1), hfy (k - 1)]
  exact pccuRHS2D_eq_zero dx dy _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

end GridScheme

/-! #### Local Divergence-Free Invariance -/

section DivFreeInvariance

/-- Pointwise linear functional $U \mapsto U_5 + U_6$ extracting $A + B$ on `Fin 7 → ℝ`. -/
def swmhdDivLinearMap : (Fin 7 → ℝ) →ₗ[ℝ] ℝ where
  toFun U := U 5 + U 6
  map_add' U V := by simp only [Pi.add_apply]; ring
  map_smul' c U := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
theorem swmhdDivLinearMap_def : (swmhdDivLinearMap : (Fin 7 → ℝ) → ℝ) = fun U ↦ U 5 + U 6 := rfl
@[simp, grind =] theorem swmhdDivLinearMap_apply (U : Fin 7 → ℝ) :
    swmhdDivLinearMap U = U 5 + U 6 := rfl

/-- Submodule of 2-D grid states satisfying $A_{j,k} + B_{j,k} = 0$ at every cell `(j, k)`. -/
def swmhdDivFreeSubmodule (ιx ιy : Type*) : Submodule ℝ (ιx → ιy → Fin 7 → ℝ) where
  carrier := {U | ∀ j k, U j k 5 + U j k 6 = 0}
  zero_mem' _ _ := by simp
  add_mem' {U V} hU hV j k := by simp only [Pi.add_apply]; linarith [hU j k, hV j k]
  smul_mem' c {U} hU j k := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_add, hU j k, mul_zero]
@[simp, grind =] theorem mem_swmhdDivFreeSubmodule_iff (ιx ιy : Type*)
    (U : ιx → ιy → Fin 7 → ℝ) : U ∈ swmhdDivFreeSubmodule ιx ιy ↔ ∀ j k, U j k 5 + U j k 6 = 0 :=
  Iff.rfl

variable {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

private lemma swmhd_slopeX_five_add_six_eq_zero (θ dx dy : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : ∀ j k, U j k 5 + U j k 6 = 0) (j : ιx) (k : ιy) :
    swmhdSlopeX θ dx dy (swmhdPrimGrid U) j k 5 +
      swmhdSlopeX θ dx dy (swmhdPrimGrid U) j k 6 = 0 := by
  rw [swmhdSlopeX_five, swmhdSlopeX_six]
  exact genMinmodSlope_add_eq_zero_of_add_eq_zero θ dx (hU (j - 1) k) (hU j k) (hU (j + 1) k)

private lemma swmhd_slopeY_five_add_six_eq_zero (θ dx dy : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : ∀ j k, U j k 5 + U j k 6 = 0) (j : ιx) (k : ιy) :
    swmhdSlopeY θ dx dy (swmhdPrimGrid U) j k 5 +
      swmhdSlopeY θ dx dy (swmhdPrimGrid U) j k 6 = 0 := by
  rw [swmhdSlopeY_five, swmhdSlopeY_six]
  exact genMinmodSlope_add_eq_zero_of_add_eq_zero θ dy (hU j (k - 1)) (hU j k) (hU j (k + 1))

private lemma swmhd_add_smul_eq_zero {a b c d s : ℝ} (hab : a + b = 0) (hcd : c + d = 0) :
    (a + s * c) + (b + s * d) = 0 ∧ (a - s * c) + (b - s * d) = 0 :=
  ⟨by linear_combination hab + s * hcd, by linear_combination hab - s * hcd⟩

/-- Exact cancellation of components 5 and 6 of `swmhdGridFluxX` whenever `A + B = 0`. -/
theorem swmhdGridFluxX_five_add_six_eq_zero (g θ dx dy : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : ∀ j k, U j k 5 + U j k 6 = 0) (j : ιx) (k : ιy) :
    swmhdGridFluxX g θ dx dy U j k 5 + swmhdGridFluxX g θ dx dy U j k 6 = 0 := by
  have hE := (swmhd_add_smul_eq_zero (s := dx / 2) (hU j k)
    (swmhd_slopeX_five_add_six_eq_zero θ dx dy hU j k)).1
  have hW := (swmhd_add_smul_eq_zero (s := dx / 2) (hU (j + 1) k)
    (swmhd_slopeX_five_add_six_eq_zero θ dx dy hU (j + 1) k)).2
  rw [swmhdGridFluxX_def, swmhdCUFluxX_def]
  change swmhdDivLinearMap (hllStarFlux _ _ _ _ _ _) = 0
  exact map_hllStarFlux_eq_zero swmhdDivLinearMap _ _ hE hW
    (by rw [swmhdDivLinearMap_apply, swmhdFluxX_five_add_six]; exact mul_eq_zero_of_right _ hE)
    (by rw [swmhdDivLinearMap_apply, swmhdFluxX_five_add_six]; exact mul_eq_zero_of_right _ hW)

/-- Exact cancellation of components 5 and 6 of `swmhdGridFluxY` whenever `A + B = 0`. -/
theorem swmhdGridFluxY_five_add_six_eq_zero (g θ dx dy : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : ∀ j k, U j k 5 + U j k 6 = 0) (j : ιx) (k : ιy) :
    swmhdGridFluxY g θ dx dy U j k 5 + swmhdGridFluxY g θ dx dy U j k 6 = 0 := by
  have hN := (swmhd_add_smul_eq_zero (s := dy / 2) (hU j k)
    (swmhd_slopeY_five_add_six_eq_zero θ dx dy hU j k)).1
  have hS := (swmhd_add_smul_eq_zero (s := dy / 2) (hU j (k + 1))
    (swmhd_slopeY_five_add_six_eq_zero θ dx dy hU j (k + 1))).2
  rw [swmhdGridFluxY_def, swmhdCUFluxY_def]
  change swmhdDivLinearMap (hllStarFlux _ _ _ _ _ _) = 0
  exact map_hllStarFlux_eq_zero swmhdDivLinearMap _ _ hN hS
    (by rw [swmhdDivLinearMap_apply, swmhdFluxY_five_add_six]; exact mul_eq_zero_of_right _ hN)
    (by rw [swmhdDivLinearMap_apply, swmhdFluxY_five_add_six]; exact mul_eq_zero_of_right _ hS)

/-- Exact cancellation of components 5 and 6 of `swmhdPCCURHS` whenever `A + B = 0`. -/
theorem swmhdPCCURHS_five_add_six_eq_zero (g θ dx dy : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : ∀ j k, U j k 5 + U j k 6 = 0) (j : ιx) (k : ιy) :
    swmhdPCCURHS g θ dx dy U j k 5 + swmhdPCCURHS g θ dx dy U j k 6 = 0 := by
  rw [swmhdPCCURHS_def]
  change swmhdDivLinearMap (pccuRHS2D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = 0
  exact map_pccuRHS2D_eq_zero swmhdDivLinearMap _ _ _ _ _ _ _ _ _ _
    (by rw [swmhdDivLinearMap_apply, swmhdDivLinearMap_apply,
      swmhdGridFluxX_five_add_six_eq_zero g θ dx dy hU (j - 1) k,
      swmhdGridFluxX_five_add_six_eq_zero g θ dx dy hU j k]) (by simp) (by simp) (by simp)
    (by rw [swmhdDivLinearMap_apply, swmhdDivLinearMap_apply,
      swmhdGridFluxY_five_add_six_eq_zero g θ dx dy hU j (k - 1),
      swmhdGridFluxY_five_add_six_eq_zero g θ dx dy hU j k]) (by simp) (by simp) (by simp)

theorem swmhdPCCURHS_mem_divFreeSubmodule (g θ dx dy : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : U ∈ swmhdDivFreeSubmodule ιx ιy) :
    swmhdPCCURHS g θ dx dy U ∈ swmhdDivFreeSubmodule ιx ιy :=
  fun j k ↦ swmhdPCCURHS_five_add_six_eq_zero g θ dx dy hU j k

theorem swmhdDivFreeSubmodule_forwardEulerStep_mem (g θ dx dy τ : ℝ) {U : ιx → ιy → Fin 7 → ℝ}
    (hU : U ∈ swmhdDivFreeSubmodule ιx ιy) :
    forwardEulerStep (swmhdPCCURHS g θ dx dy) τ U ∈ swmhdDivFreeSubmodule ιx ιy :=
  forwardEulerStep_mem_submodule (fun _ hV ↦ swmhdPCCURHS_mem_divFreeSubmodule g θ dx dy hV) hU

theorem swmhdDivFreeSubmodule_shuOsherStages_mem (g θ dx dy : ℝ) (α β : ℕ → ℕ → ℝ) (Δt : ℝ)
    {U₀ : ιx → ιy → Fin 7 → ℝ} (hU₀ : U₀ ∈ swmhdDivFreeSubmodule ιx ιy) (i : ℕ) :
    shuOsherStages α β (swmhdPCCURHS g θ dx dy) Δt U₀ i ∈ swmhdDivFreeSubmodule ιx ιy :=
  shuOsherStages_mem_submodule (fun _ hV ↦ swmhdPCCURHS_mem_divFreeSubmodule g θ dx dy hV)
    α β Δt hU₀ i

theorem swmhdDivFreeSubmodule_shuOsherRK3Step_mem (g θ dx dy Δt : ℝ)
    {U₀ : ιx → ιy → Fin 7 → ℝ} (hU₀ : U₀ ∈ swmhdDivFreeSubmodule ιx ιy) :
    shuOsherRK3Step (swmhdPCCURHS g θ dx dy) Δt U₀ ∈ swmhdDivFreeSubmodule ιx ιy :=
  shuOsherRK3Step_mem_submodule (fun _ hV ↦ swmhdPCCURHS_mem_divFreeSubmodule g θ dx dy hV) Δt hU₀

theorem swmhdDivFreeSubmodule_iterate_shuOsherRK3Step_mem (g θ dx dy Δt : ℝ)
    {U₀ : ιx → ιy → Fin 7 → ℝ} (hU₀ : U₀ ∈ swmhdDivFreeSubmodule ιx ιy) (n : ℕ) :
    (shuOsherRK3Step (swmhdPCCURHS g θ dx dy) Δt)^[n] U₀ ∈ swmhdDivFreeSubmodule ιx ιy :=
  iterate_shuOsherRK3Step_mem_submodule
    (fun _ hV ↦ swmhdPCCURHS_mem_divFreeSubmodule g θ dx dy hV) Δt hU₀ n

/-- **Full discrete SSP-RK3 local divergence-free theorem**: if $A_{j,k} + B_{j,k} = 0$ initially,
then after $n$ steps of `shuOsherRK3Step`, both $A^{(n)}_{j,k} + B^{(n)}_{j,k} = 0$ and
$((ha)_x)^{(n)}_{j,k} + ((hb)_y)^{(n)}_{j,k} = 0$ hold for all `(j, k)`. -/
theorem swmhd_iterate_shuOsherRK3Step_divFree (g θ dx dy Δt : ℝ)
    {U₀ : ιx → ιy → Fin 7 → ℝ} (hU₀ : ∀ j k, U₀ j k 5 + U₀ j k 6 = 0) (n : ℕ)
    (j : ιx) (k : ιy) :
    let Un := (shuOsherRK3Step (swmhdPCCURHS g θ dx dy) Δt)^[n] U₀
    Un j k 5 + Un j k 6 = 0 ∧
      swmhdSlopeX θ dx dy (swmhdPrimGrid Un) j k 3 +
        swmhdSlopeY θ dx dy (swmhdPrimGrid Un) j k 4 = 0 := by
  intro Un
  have hUn := swmhdDivFreeSubmodule_iterate_shuOsherRK3Step_mem g θ dx dy Δt hU₀ n
  exact ⟨hUn j k, swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero θ dx dy (by simpa using hUn j k)⟩

private lemma swmhd_ofPrim_fluxX_five_add_six (g uy : ℝ) (W : Fin 7 → ℝ) :
    swmhdFluxX g uy (swmhdOfPrim W) 5 + swmhdFluxX g uy (swmhdOfPrim W) 6 =
      (if W 0 = 0 then 0 else W 1) * (W 5 + W 6) := by
  rw [swmhdFluxX_five_add_six, swmhdOfPrim_one, swmhdOfPrim_zero, swmhdOfPrim_five,
    swmhdOfPrim_six]
  split_ifs with h0 <;> [simp [h0]; rw [mul_div_cancel_left₀ _ h0]]

private lemma swmhd_ofPrim_fluxY_five_add_six (g vx : ℝ) (W : Fin 7 → ℝ) :
    swmhdFluxY g vx (swmhdOfPrim W) 5 + swmhdFluxY g vx (swmhdOfPrim W) 6 =
      (if W 0 = 0 then 0 else W 2) * (W 5 + W 6) := by
  rw [swmhdFluxY_five_add_six, swmhdOfPrim_two, swmhdOfPrim_zero, swmhdOfPrim_five,
    swmhdOfPrim_six]
  split_ifs with h0 <;> [simp [h0]; rw [mul_div_cancel_left₀ _ h0]]

private lemma swmhd_recon_div_add_le {θ ds M uL uC uR vL vC vR : ℝ}
    (hθ : 0 ≤ θ) (hds : 0 < ds)
    (hL : |uL + vL| ≤ M) (hC : |uC + vC| ≤ M) (hR : |uR + vR| ≤ M) (s : ℝ)
    (hs : s = (uC + vC) + (1 / 2) * (ds * (genMinmodSlope θ ds uL uC uR +
      genMinmodSlope θ ds vL vC vR)) ∨ s = (uC + vC) - (1 / 2) * (ds *
      (genMinmodSlope θ ds uL uC uR + genMinmodSlope θ ds vL vC vR))) :
    |s| ≤ (1 + max (2 * θ) 1 / 2) * M := by
  have hsl := abs_dx_mul_genMinmodSlope_add_le hθ hds hL hC hR
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hb : |uC + vC| + |(1 / 2 : ℝ) * (ds * (genMinmodSlope θ ds uL uC uR +
      genMinmodSlope θ ds vL vC vR))| ≤ (1 + max (2 * θ) 1 / 2) * M := by
    rw [abs_mul, h12]; nlinarith
  rcases hs with rfl | rfl
  · exact (abs_add_le _ _).trans hb
  · exact (abs_sub _ _).trans hb

private lemma swmhd_div_cuFlux_le {θ M sMax sL sR hL hR vL vR : ℝ}
    (hsMax : 0 ≤ sMax) (hsL0 : sL ≤ 0) (hsR0 : 0 ≤ sR) (hsLo : -sMax ≤ sL) (hsHi : sR ≤ sMax)
    (hvL_lo : hL ≠ 0 → sL ≤ vL) (hvL_hi : hL ≠ 0 → vL ≤ sR)
    (hvR_lo : hR ≠ 0 → sL ≤ vR) (hvR_hi : hR ≠ 0 → vR ≤ sR)
    {WL WR fL fR : Fin 7 → ℝ}
    (hdL : |WL 5 + WL 6| ≤ (1 + max (2 * θ) 1 / 2) * M)
    (hdR : |WR 5 + WR 6| ≤ (1 + max (2 * θ) 1 / 2) * M)
    (hfL : swmhdDivLinearMap fL = (if hL = 0 then 0 else vL) * (WL 5 + WL 6))
    (hfR : swmhdDivLinearMap fR = (if hR = 0 then 0 else vR) * (WR 5 + WR 6)) :
    |hllStarFlux sL sR (swmhdOfPrim WL) (swmhdOfPrim WR) fL fR 5 +
      hllStarFlux sL sR (swmhdOfPrim WL) (swmhdOfPrim WR) fL fR 6| ≤
      2 * sMax * (1 + max (2 * θ) 1 / 2) * M := by
  have huL_eq : swmhdDivLinearMap (swmhdOfPrim WL) = WL 5 + WL 6 := rfl
  have huR_eq : swmhdDivLinearMap (swmhdOfPrim WR) = WR 5 + WR 6 := rfl
  change |swmhdDivLinearMap (hllStarFlux sL sR (swmhdOfPrim WL) (swmhdOfPrim WR) fL fR)| ≤ _
  rw [map_hllStarFlux, huL_eq, huR_eq, hfL, hfR]
  have h1 : sL ≤ if hL = 0 then 0 else vL := by split_ifs with h <;> [exact hsL0; exact hvL_lo h]
  have h2 : (if hL = 0 then 0 else vL) ≤ sR := by split_ifs with h <;> [exact hsR0; exact hvL_hi h]
  have h3 : sL ≤ if hR = 0 then 0 else vR := by split_ifs with h <;> [exact hsL0; exact hvR_lo h]
  have h4 : (if hR = 0 then 0 else vR) ≤ sR := by split_ifs with h <;> [exact hsR0; exact hvR_hi h]
  calc |hllStarFlux sL sR (WL 5 + WL 6) (WR 5 + WR 6) _ _|
      ≤ (sR - sL) * max |WL 5 + WL 6| |WR 5 + WR 6| :=
          abs_hllStarFlux_advection_le _ _ hsL0 hsR0 h1 h2 h3 h4
    _ ≤ (2 * sMax) * ((1 + max (2 * θ) 1 / 2) * M) :=
          mul_le_mul (by linarith) (max_le hdL hdR) (le_max_of_le_left (abs_nonneg _))
            (by linarith)
    _ = 2 * sMax * (1 + max (2 * θ) 1 / 2) * M := by ring

private lemma swmhd_div_gridFluxX_le {g θ dx dy M sMax : ℝ}
    (hθ : 0 ≤ θ) (hdx : 0 < dx) (hsMax : 0 ≤ sMax) {U : ιx → ιy → Fin 7 → ℝ}
    (hU_bd : ∀ j k, |U j k 5 + U j k 6| ≤ M)
    (hspd : ∀ j k, -sMax ≤ swmhdSpeedXMinus g (swmhdReconE θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid U) (j + 1) k) ∧
      swmhdSpeedXPlus g (swmhdReconE θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid U) (j + 1) k) ≤ sMax) (j : ιx) (k : ιy) :
    |swmhdGridFluxX g θ dx dy U j k 5 + swmhdGridFluxX g θ dx dy U j k 6| ≤
      2 * sMax * (1 + max (2 * θ) 1 / 2) * M := by
  let W := swmhdPrimGrid U
  let WE := swmhdReconE θ dx dy W j k; let WW := swmhdReconW θ dx dy W (j + 1) k
  rw [swmhdGridFluxX_def, swmhdCUFluxX_def]
  exact swmhd_div_cuFlux_le hsMax (swmhdSpeedXMinus_nonpos g WE WW)
    (swmhdSpeedXPlus_nonneg g WE WW) (hspd j k).1 (hspd j k).2
    (fun _ ↦ swmhdSpeedXMinus_le_left g WE WW) (fun _ ↦ left_le_swmhdSpeedXPlus g WE WW)
    (fun _ ↦ swmhdSpeedXMinus_le_right g WE WW) (fun _ ↦ right_le_swmhdSpeedXPlus g WE WW)
    (swmhd_recon_div_add_le hθ hdx (hU_bd (j - 1) k) (hU_bd j k) (hU_bd (j + 1) k) _
      (Or.inl (by simp only [swmhdReconE_apply, swmhdSlopeX_five, swmhdSlopeX_six,
        swmhdPrimGrid_apply, swmhdToPrim_five, swmhdToPrim_six]; ring)))
    (swmhd_recon_div_add_le hθ hdx (hU_bd (j + 1 - 1) k) (hU_bd (j + 1) k)
      (hU_bd (j + 1 + 1) k) _ (Or.inr (by simp only [swmhdReconW_apply, swmhdSlopeX_five,
        swmhdSlopeX_six, swmhdPrimGrid_apply, swmhdToPrim_five, swmhdToPrim_six]; ring)))
    (by rw [swmhdDivLinearMap_apply, swmhd_ofPrim_fluxX_five_add_six])
    (by rw [swmhdDivLinearMap_apply, swmhd_ofPrim_fluxX_five_add_six])

private lemma swmhd_div_gridFluxY_le {g θ dx dy M sMax : ℝ}
    (hθ : 0 ≤ θ) (hdy : 0 < dy) (hsMax : 0 ≤ sMax) {U : ιx → ιy → Fin 7 → ℝ}
    (hU_bd : ∀ j k, |U j k 5 + U j k 6| ≤ M)
    (hspd : ∀ j k, -sMax ≤ swmhdSpeedYMinus g (swmhdReconN θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid U) j (k + 1)) ∧
      swmhdSpeedYPlus g (swmhdReconN θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid U) j (k + 1)) ≤ sMax) (j : ιx) (k : ιy) :
    |swmhdGridFluxY g θ dx dy U j k 5 + swmhdGridFluxY g θ dx dy U j k 6| ≤
      2 * sMax * (1 + max (2 * θ) 1 / 2) * M := by
  let W := swmhdPrimGrid U
  let WN := swmhdReconN θ dx dy W j k; let WS := swmhdReconS θ dx dy W j (k + 1)
  rw [swmhdGridFluxY_def, swmhdCUFluxY_def]
  exact swmhd_div_cuFlux_le hsMax (swmhdSpeedYMinus_nonpos g WN WS)
    (swmhdSpeedYPlus_nonneg g WN WS) (hspd j k).1 (hspd j k).2
    (fun _ ↦ swmhdSpeedYMinus_le_left g WN WS) (fun _ ↦ left_le_swmhdSpeedYPlus g WN WS)
    (fun _ ↦ swmhdSpeedYMinus_le_right g WN WS) (fun _ ↦ right_le_swmhdSpeedYPlus g WN WS)
    (swmhd_recon_div_add_le hθ hdy (hU_bd j (k - 1)) (hU_bd j k) (hU_bd j (k + 1)) _
      (Or.inl (by simp only [swmhdReconN_apply, swmhdSlopeY_five, swmhdSlopeY_six,
        swmhdPrimGrid_apply, swmhdToPrim_five, swmhdToPrim_six]; ring)))
    (swmhd_recon_div_add_le hθ hdy (hU_bd j (k + 1 - 1)) (hU_bd j (k + 1))
      (hU_bd j (k + 1 + 1)) _ (Or.inr (by simp only [swmhdReconS_apply, swmhdSlopeY_five,
        swmhdSlopeY_six, swmhdPrimGrid_apply, swmhdToPrim_five, swmhdToPrim_six]; ring)))
    (by rw [swmhdDivLinearMap_apply, swmhd_ofPrim_fluxY_five_add_six])
    (by rw [swmhdDivLinearMap_apply, swmhd_ofPrim_fluxY_five_add_six])

private lemma swmhd_div_pccuRHS_le {g θ dx dy M sMax : ℝ}
    (hθ : 0 ≤ θ) (hdx : 0 < dx) (hdy : 0 < dy) (hsMax : 0 ≤ sMax) {U : ιx → ιy → Fin 7 → ℝ}
    (hU_bd : ∀ j k, |U j k 5 + U j k 6| ≤ M)
    (hspdX : ∀ j k, -sMax ≤ swmhdSpeedXMinus g (swmhdReconE θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid U) (j + 1) k) ∧
      swmhdSpeedXPlus g (swmhdReconE θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid U) (j + 1) k) ≤ sMax)
    (hspdY : ∀ j k, -sMax ≤ swmhdSpeedYMinus g (swmhdReconN θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid U) j (k + 1)) ∧
      swmhdSpeedYPlus g (swmhdReconN θ dx dy (swmhdPrimGrid U) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid U) j (k + 1)) ≤ sMax) (j : ιx) (k : ιy) :
    |swmhdPCCURHS g θ dx dy U j k 5 + swmhdPCCURHS g θ dx dy U j k 6| ≤
      (4 * sMax * (1 + max (2 * θ) 1 / 2) * (dx⁻¹ + dy⁻¹)) * M := by
  have hfx1 := swmhd_div_gridFluxX_le hθ hdx hsMax hU_bd hspdX j k
  have hfx0 := swmhd_div_gridFluxX_le hθ hdx hsMax hU_bd hspdX (j - 1) k
  have hfy1 := swmhd_div_gridFluxY_le hθ hdy hsMax hU_bd hspdY j k
  have hfy0 := swmhd_div_gridFluxY_le hθ hdy hsMax hU_bd hspdY j (k - 1)
  have hmap : swmhdPCCURHS g θ dx dy U j k 5 + swmhdPCCURHS g θ dx dy U j k 6 =
      -(dx⁻¹ * ((swmhdGridFluxX g θ dx dy U j k 5 + swmhdGridFluxX g θ dx dy U j k 6) -
        (swmhdGridFluxX g θ dx dy U (j - 1) k 5 + swmhdGridFluxX g θ dx dy U (j - 1) k 6))) -
      dy⁻¹ * ((swmhdGridFluxY g θ dx dy U j k 5 + swmhdGridFluxY g θ dx dy U j k 6) -
        (swmhdGridFluxY g θ dx dy U j (k - 1) 5 + swmhdGridFluxY g θ dx dy U j (k - 1) 6)) := by
    rw [swmhdPCCURHS_def]
    change swmhdDivLinearMap (pccuRHS2D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = _
    rw [map_pccuRHS2D, pccuRHS2D_def, pccuDirBalance_def, pccuDirBalance_def]
    simp only [swmhdDivLinearMap_apply, swmhdCellNonconsX_five, swmhdCellNonconsX_six,
      swmhdCellNonconsY_five, swmhdCellNonconsY_six, swmhdPathNonconsX_five,
      swmhdPathNonconsX_six, swmhdPathNonconsY_five, swmhdPathNonconsY_six, add_zero, sub_zero,
      smul_eq_mul]; ring
  rw [hmap]
  have hbx : |dx⁻¹ * ((swmhdGridFluxX g θ dx dy U j k 5 + swmhdGridFluxX g θ dx dy U j k 6) -
      (swmhdGridFluxX g θ dx dy U (j - 1) k 5 + swmhdGridFluxX g θ dx dy U (j - 1) k 6))| ≤
      dx⁻¹ * (4 * sMax * (1 + max (2 * θ) 1 / 2) * M) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hdx)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (inv_pos.mpr hdx).le
  have hby : |dy⁻¹ * ((swmhdGridFluxY g θ dx dy U j k 5 + swmhdGridFluxY g θ dx dy U j k 6) -
      (swmhdGridFluxY g θ dx dy U j (k - 1) 5 + swmhdGridFluxY g θ dx dy U j (k - 1) 6))| ≤
      dy⁻¹ * (4 * sMax * (1 + max (2 * θ) 1 / 2) * M) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hdy)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (inv_pos.mpr hdy).le
  calc |-(dx⁻¹ * _) - dy⁻¹ * _|
      ≤ |dx⁻¹ * _| + |dy⁻¹ * _| := by simpa [abs_neg] using abs_sub (-(dx⁻¹ * _)) (dy⁻¹ * _)
    _ ≤ dx⁻¹ * _ + dy⁻¹ * _ := add_le_add hbx hby
    _ = _ := by ring

/-- **Continuous-time ODE local divergence-free theorem (bounded-divergence grid)**: if `U` solves
the semi-discrete SWMHD PCCU ODE on `[0, T]` with $\theta \ge 0$, $\Delta x, \Delta y > 0$,
uniformly bounded wave speeds, $|A + B| \le B$, and $A_{j,k}(0) + B_{j,k}(0) = 0$, then
$A_{j,k}(t) + B_{j,k}(t) = 0$ and $((ha)_x)_{j,k}(t) + ((hb)_y)_{j,k}(t) = 0$ on `[0, T]`. -/
theorem swmhd_ode_divFree_of_bounded {g θ dx dy T B sMax : ℝ}
    (hT : 0 ≤ T) (hθ : 0 ≤ θ) (hdx : 0 < dx) (hdy : 0 < dy) (hB : 0 ≤ B) (hsMax : 0 ≤ sMax)
    {U : ℝ → ιx → ιy → Fin 7 → ℝ} (hinit : ∀ j k, U 0 j k 5 + U 0 j k 6 = 0)
    (hode : ∀ t ∈ Set.Icc 0 T, ∀ j k i,
      HasDerivWithinAt (fun τ ↦ U τ j k i) (swmhdPCCURHS g θ dx dy (U t) j k i) (Set.Icc 0 T) t)
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ j k, |U t j k 5 + U t j k 6| ≤ B)
    (hspdX : ∀ t ∈ Set.Icc 0 T, ∀ j k, -sMax ≤ swmhdSpeedXMinus g
        (swmhdReconE θ dx dy (swmhdPrimGrid (U t)) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid (U t)) (j + 1) k) ∧
      swmhdSpeedXPlus g (swmhdReconE θ dx dy (swmhdPrimGrid (U t)) j k)
        (swmhdReconW θ dx dy (swmhdPrimGrid (U t)) (j + 1) k) ≤ sMax)
    (hspdY : ∀ t ∈ Set.Icc 0 T, ∀ j k, -sMax ≤ swmhdSpeedYMinus g
        (swmhdReconN θ dx dy (swmhdPrimGrid (U t)) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid (U t)) j (k + 1)) ∧
      swmhdSpeedYPlus g (swmhdReconN θ dx dy (swmhdPrimGrid (U t)) j k)
        (swmhdReconS θ dx dy (swmhdPrimGrid (U t)) j (k + 1)) ≤ sMax) :
    ∀ t ∈ Set.Icc 0 T, ∀ j k, U t j k 5 + U t j k 6 = 0 ∧
      swmhdSlopeX θ dx dy (swmhdPrimGrid (U t)) j k 3 +
        swmhdSlopeY θ dx dy (swmhdPrimGrid (U t)) j k 4 = 0 := by
  let D : ℝ → (ιx × ιy) → ℝ := fun t p ↦ U t p.1 p.2 5 + U t p.1 p.2 6
  let D' : ℝ → (ιx × ιy) → ℝ := fun t p ↦
    swmhdPCCURHS g θ dx dy (U t) p.1 p.2 5 + swmhdPCCURHS g θ dx dy (U t) p.1 p.2 6
  let K : ℝ := 4 * sMax * (1 + max (2 * θ) 1 / 2) * (dx⁻¹ + dy⁻¹)
  have hzero := eq_zero_of_hasDerivWithinAt_abs_le hT (by positivity : 0 ≤ K) hB
    (D := D) (D' := D') (fun p ↦ hinit p.1 p.2) (fun t ht p ↦ hbd t ht p.1 p.2)
    (fun t ht p ↦ (hode t ht p.1 p.2 5).add (hode t ht p.1 p.2 6))
    (fun t ht M _ hM p ↦ swmhd_div_pccuRHS_le hθ hdx hdy hsMax
      (fun j k ↦ hM (j, k)) (hspdX t ht) (hspdY t ht) p.1 p.2)
  intro t ht j k
  exact ⟨hzero t ht (j, k),
    swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero θ dx dy (by simpa using hzero t ht (j, k))⟩

private lemma swmhd_abs_div_le_of_inv_le {a h C Cinv : ℝ}
    (ha : |a| ≤ C) (hh : 0 < h) (hhinv : h⁻¹ ≤ Cinv) : |a / h| ≤ C * Cinv := by
  rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  exact mul_le_mul ha hhinv (inv_pos.mpr hh).le ((abs_nonneg _).trans ha)

private lemma swmhd_magGravSpeed_le {g h an Ch Can : ℝ}
    (hh : 0 < h) (hh_hi : h ≤ Ch) (han : |an| ≤ Can) (hCh : 0 ≤ Ch) (hCan : 0 ≤ Can) :
    swmhdMagGravSpeed g h an ≤ Can + |g| * Ch + 1 := by
  rw [swmhdMagGravSpeed_def]
  have hsq : an ^ 2 + g * h ≤ (Can + |g| * Ch + 1) ^ 2 := by
    have han2 : an ^ 2 ≤ Can ^ 2 := by rw [← sq_abs an]; exact pow_le_pow_left₀ (abs_nonneg _) han 2
    have hgh : g * h ≤ |g| * Ch := (le_abs_self (g * h)).trans (by
      rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_left hh_hi (abs_nonneg g))
    nlinarith [mul_nonneg (abs_nonneg g) hCh]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma swmhd_side_speed_bounds {g θ ds CU Cinv : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hds : 0 < ds) (hCU : 0 ≤ CU)
    (UL UC UR : Fin 7 → ℝ) (vIdx bIdx : Fin 7) (bSlope hS uS bS : ℝ)
    (hpos : 0 < UL 0 ∧ 0 < UC 0 ∧ 0 < UR 0)
    (hbd : (∀ i, |UL i| ≤ CU) ∧ (∀ i, |UC i| ≤ CU) ∧ (∀ i, |UR i| ≤ CU))
    (hinv : (UL 0)⁻¹ ≤ Cinv ∧ (UC 0)⁻¹ ≤ Cinv ∧ (UR 0)⁻¹ ≤ Cinv)
    (hclamp : |bSlope| ≤ |genMinmodSlope θ ds (UL bIdx) (UC bIdx) (UR bIdx)|)
    (hhS : hS = UC 0 + (ds / 2) * genMinmodSlope θ ds (UL 0) (UC 0) (UR 0) ∨
      hS = UC 0 - (ds / 2) * genMinmodSlope θ ds (UL 0) (UC 0) (UR 0))
    (huS : uS = UC vIdx / UC 0 + (ds / 2) *
        genMinmodSlope θ ds (UL vIdx / UL 0) (UC vIdx / UC 0) (UR vIdx / UR 0) ∨
      uS = UC vIdx / UC 0 - (ds / 2) *
        genMinmodSlope θ ds (UL vIdx / UL 0) (UC vIdx / UC 0) (UR vIdx / UR 0))
    (hbS : bS = UC bIdx + (ds / 2) * bSlope ∨ bS = UC bIdx - (ds / 2) * bSlope) :
    |uS| ≤ CU * Cinv ∧
      swmhdMagGravSpeed g hS (bS / hS) ≤ (CU + CU / 2) * Cinv + |g| * CU + 1 := by
  have h0_mem : hS ∈ Set.Icc (min (UL 0) (min (UC 0) (UR 0)))
      (max (UL 0) (max (UC 0) (UR 0))) := by
    rcases hhS with rfl | rfl <;> [exact genMinmod_right_mem_Icc hθ0 hθ2 hds _ _ _;
      exact genMinmod_left_mem_Icc hθ0 hθ2 hds _ _ _]
  have hhS_pos : 0 < hS := (lt_min hpos.1 (lt_min hpos.2.1 hpos.2.2)).trans_le h0_mem.1
  have hhS_hi : hS ≤ CU := h0_mem.2.trans (max_le ((le_abs_self _).trans (hbd.1 0))
    (max_le ((le_abs_self _).trans (hbd.2.1 0)) ((le_abs_self _).trans (hbd.2.2 0))))
  have hhS_inv : hS⁻¹ ≤ Cinv := by
    rcases min_le_iff.mp h0_mem.1 with h | h
    · exact (inv_anti₀ hpos.1 h).trans hinv.1
    · rcases min_le_iff.mp h with h' | h' <;>
        [exact (inv_anti₀ hpos.2.1 h').trans hinv.2.1; exact (inv_anti₀ hpos.2.2 h').trans hinv.2.2]
  have huL := swmhd_abs_div_le_of_inv_le (hbd.1 vIdx) hpos.1 hinv.1
  have huC := swmhd_abs_div_le_of_inv_le (hbd.2.1 vIdx) hpos.2.1 hinv.2.1
  have huR := swmhd_abs_div_le_of_inv_le (hbd.2.2 vIdx) hpos.2.2 hinv.2.2
  have hu_mem : uS ∈ Set.Icc (min (UL vIdx / UL 0) (min (UC vIdx / UC 0) (UR vIdx / UR 0)))
      (max (UL vIdx / UL 0) (max (UC vIdx / UC 0) (UR vIdx / UR 0))) := by
    rcases huS with rfl | rfl <;> [exact genMinmod_right_mem_Icc hθ0 hθ2 hds _ _ _;
      exact genMinmod_left_mem_Icc hθ0 hθ2 hds _ _ _]
  have huS_bd : |uS| ≤ CU * Cinv := abs_le.mpr
    ⟨(le_min (neg_le_of_abs_le huL) (le_min (neg_le_of_abs_le huC)
        (neg_le_of_abs_le huR))).trans hu_mem.1,
     hu_mem.2.trans (max_le (le_of_abs_le huL) (max_le (le_of_abs_le huC) (le_of_abs_le huR)))⟩
  have hsl : |(ds / 2) * bSlope| ≤ CU / 2 := by
    rw [abs_mul, abs_of_pos (half_pos hds)]
    have h1 : ds * |bSlope| ≤ |ds * genMinmodSlope θ ds (UL bIdx) (UC bIdx) (UR bIdx)| := by
      rw [abs_mul, abs_of_pos hds]; exact mul_le_mul_of_nonneg_left hclamp hds.le
    have h2 : |ds * genMinmodSlope θ ds (UL bIdx) (UC bIdx) (UR bIdx)| ≤ CU := by
      rw [dx_mul_genMinmodSlope hds]
      refine (abs_minmod3_le_mid _ _ _).trans ?_
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith [abs_sub (UR bIdx) (UL bIdx), hbd.1 bIdx, hbd.2.2 bIdx]
    linarith
  have hbS_bd : |bS| ≤ CU + CU / 2 := by
    rcases hbS with rfl | rfl <;>
      [exact (abs_add_le _ _).trans (add_le_add (hbd.2.1 bIdx) hsl);
       exact (abs_sub _ _).trans (add_le_add (hbd.2.1 bIdx) hsl)]
  have hCinv : 0 ≤ Cinv := (inv_pos.mpr hpos.1).le.trans hinv.1
  exact ⟨huS_bd, swmhd_magGravSpeed_le hhS_pos hhS_hi
    (swmhd_abs_div_le_of_inv_le hbS_bd hhS_pos hhS_inv) hCU (by positivity)⟩

private lemma swmhd_speedPair_bound {g sMax uL uR cL cR CU Cinv : ℝ}
    (hsMax : sMax = CU * Cinv + (CU + CU / 2) * Cinv + |g| * CU + 1) (hs0 : 0 ≤ sMax)
    (hL : |uL| ≤ CU * Cinv ∧ cL ≤ (CU + CU / 2) * Cinv + |g| * CU + 1)
    (hR : |uR| ≤ CU * Cinv ∧ cR ≤ (CU + CU / 2) * Cinv + |g| * CU + 1) :
    -sMax ≤ swmhdSpeedMinus uL cL uR cR ∧ swmhdSpeedPlus uL cL uR cR ≤ sMax := by
  have huLb := abs_le.mp hL.1; have huRb := abs_le.mp hR.1
  rw [swmhdSpeedMinus_def, swmhdSpeedPlus_def, hsMax]
  exact ⟨le_min (le_min (by linarith [hL.2]) (by linarith [hR.2])) (by rw [← hsMax]; linarith),
    max_le (max_le (by linarith [hL.2]) (by linarith [hR.2])) (by rw [← hsMax]; exact hs0)⟩

/-- **Finite-grid continuous-time ODE local divergence-free theorem**: on any `[Finite ιx]` and
`[Finite ιy]` (including periodic `ZMod Nx × ZMod Ny` meshes), when $0 \le \theta \le 2$ and
$h_{j,k}(t) > 0$ on `[0, T]`, compactness yields a uniform wave-speed bound so
$A_{j,k}(t) + B_{j,k}(t) = 0$ and $((ha)_x)_{j,k}(t) + ((hb)_y)_{j,k}(t) = 0$ on `[0, T]`. -/
theorem swmhd_ode_divFree_fintype [Finite ιx] [Finite ιy] {g θ dx dy T : ℝ}
    (hT : 0 ≤ T) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ℝ → ιx → ιy → Fin 7 → ℝ} (hinit : ∀ j k, U 0 j k 5 + U 0 j k 6 = 0)
    (hode : ∀ t ∈ Set.Icc 0 T, ∀ j k i,
      HasDerivWithinAt (fun τ ↦ U τ j k i) (swmhdPCCURHS g θ dx dy (U t) j k i) (Set.Icc 0 T) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ j k, 0 < U t j k 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ j k, U t j k 5 + U t j k 6 = 0 ∧
      swmhdSlopeX θ dx dy (swmhdPrimGrid (U t)) j k 3 +
        swmhdSlopeY θ dx dy (swmhdPrimGrid (U t)) j k 4 = 0 := by
  classical
  cases nonempty_fintype ιx; cases nonempty_fintype ιy
  rcases isEmpty_or_nonempty ιx with hEx | _; · intro _ _ j; exact hEx.elim j
  rcases isEmpty_or_nonempty ιy with hEy | _; · intro _ _ _ k; exact hEy.elim k
  have hcont_U : ∀ j k i, ContinuousOn (fun t ↦ U t j k i) (Set.Icc 0 T) :=
    fun j k i t ht ↦ (hode t ht j k i).continuousWithinAt
  let normSum : ℝ → ℝ := fun t ↦ ∑ p : ιx × ιy × Fin 7, |U t p.1 p.2.1 p.2.2|
  obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hT⟩
    (continuousOn_finsetSum _ fun (p : ιx × ιy × Fin 7) _ ↦
      continuous_abs.comp_continuousOn (hcont_U p.1 p.2.1 p.2.2))
  let CU : ℝ := normSum t₁
  have hCU : 0 ≤ CU := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hU_le : ∀ t ∈ Set.Icc 0 T, ∀ j k i, |U t j k i| ≤ CU := fun t ht j k i ↦
    (Finset.single_le_sum (f := fun p : ιx × ιy × Fin 7 ↦ |U t p.1 p.2.1 p.2.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (j, k, i))).trans (ht₁_max ht)
  let invSum : ℝ → ℝ := fun t ↦ ∑ p : ιx × ιy, (U t p.1 p.2 0)⁻¹
  obtain ⟨t₂, _, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hT⟩
    (continuousOn_finsetSum _ fun (p : ιx × ιy) _ ↦
      (hcont_U p.1 p.2 0).inv₀ fun t ht ↦ (hpos t ht p.1 p.2).ne')
  let Cinv : ℝ := invSum t₂
  have hinv_le : ∀ t ∈ Set.Icc 0 T, ∀ j k, (U t j k 0)⁻¹ ≤ Cinv := fun t ht j k ↦
    (Finset.single_le_sum (f := fun p : ιx × ιy ↦ (U t p.1 p.2 0)⁻¹)
      (fun p _ ↦ (inv_pos.mpr (hpos t ht p.1 p.2)).le) (Finset.mem_univ (j, k))).trans (ht₂_max ht)
  have hCinv : 0 ≤ Cinv := (inv_pos.mpr (hpos 0 (Set.left_mem_Icc.mpr hT)
    (Classical.arbitrary ιx) (Classical.arbitrary ιy))).le.trans
    (hinv_le 0 (Set.left_mem_Icc.mpr hT) _ _)
  let sMax : ℝ := CU * Cinv + (CU + CU / 2) * Cinv + |g| * CU + 1
  have hsMax : 0 ≤ sMax := by positivity
  let D : ℝ → (ιx × ιy) → ℝ := fun t p ↦ U t p.1 p.2 5 + U t p.1 p.2 6
  let D' : ℝ → (ιx × ιy) → ℝ := fun t p ↦
    swmhdPCCURHS g θ dx dy (U t) p.1 p.2 5 + swmhdPCCURHS g θ dx dy (U t) p.1 p.2 6
  let K : ℝ := 4 * sMax * (1 + max (2 * θ) 1 / 2) * (dx⁻¹ + dy⁻¹)
  have hzero := eq_zero_of_hasDerivWithinAt_abs_le_fintype hT (by positivity : 0 ≤ K)
    (D := D) (D' := D') (fun p ↦ hinit p.1 p.2)
    (fun t ht p ↦ (hode t ht p.1 p.2 5).add (hode t ht p.1 p.2 6))
    (fun t ht M _ hM p ↦ swmhd_div_pccuRHS_le hθ0 hdx hdy hsMax (fun j k ↦ hM (j, k))
      (fun j k ↦ by
        let W := swmhdPrimGrid (U t)
        rw [swmhdSpeedXMinus_def, swmhdSpeedXPlus_def]
        exact swmhd_speedPair_bound rfl hsMax
          (swmhd_side_speed_bounds hθ0 hθ2 hdx hCU (U t (j - 1) k) (U t j k) (U t (j + 1) k)
            1 3 (swmhdSlopeX θ dx dy W j k 3) _ _ _
            ⟨hpos t ht _ _, hpos t ht _ _, hpos t ht _ _⟩
            ⟨hU_le t ht _ _, hU_le t ht _ _, hU_le t ht _ _⟩
            ⟨hinv_le t ht _ _, hinv_le t ht _ _, hinv_le t ht _ _⟩
            (swmhdSlopeX_abs_three_le θ dx dy W j k) (Or.inl (by simp [swmhdReconE_apply]))
            (Or.inl (by simp [swmhdReconE_apply, swmhdSlopeX_one]))
            (Or.inl (by simp [swmhdReconE_apply, W])))
          (swmhd_side_speed_bounds hθ0 hθ2 hdx hCU (U t (j + 1 - 1) k) (U t (j + 1) k)
            (U t (j + 1 + 1) k) 1 3 (swmhdSlopeX θ dx dy W (j + 1) k 3) _ _ _
            ⟨hpos t ht _ _, hpos t ht _ _, hpos t ht _ _⟩
            ⟨hU_le t ht _ _, hU_le t ht _ _, hU_le t ht _ _⟩
            ⟨hinv_le t ht _ _, hinv_le t ht _ _, hinv_le t ht _ _⟩
            (swmhdSlopeX_abs_three_le θ dx dy W (j + 1) k) (Or.inr (by simp [swmhdReconW_apply]))
            (Or.inr (by simp [swmhdReconW_apply, swmhdSlopeX_one]))
            (Or.inr (by simp [swmhdReconW_apply, W]))))
      (fun j k ↦ by
        let W := swmhdPrimGrid (U t)
        rw [swmhdSpeedYMinus_def, swmhdSpeedYPlus_def]
        exact swmhd_speedPair_bound rfl hsMax
          (swmhd_side_speed_bounds hθ0 hθ2 hdy hCU (U t j (k - 1)) (U t j k) (U t j (k + 1))
            2 4 (swmhdSlopeY θ dx dy W j k 4) _ _ _
            ⟨hpos t ht _ _, hpos t ht _ _, hpos t ht _ _⟩
            ⟨hU_le t ht _ _, hU_le t ht _ _, hU_le t ht _ _⟩
            ⟨hinv_le t ht _ _, hinv_le t ht _ _, hinv_le t ht _ _⟩
            (swmhdSlopeY_abs_four_le θ dx dy W j k) (Or.inl (by simp [swmhdReconN_apply]))
            (Or.inl (by simp [swmhdReconN_apply, swmhdSlopeY_two]))
            (Or.inl (by simp [swmhdReconN_apply, W])))
          (swmhd_side_speed_bounds hθ0 hθ2 hdy hCU (U t j (k + 1 - 1)) (U t j (k + 1))
            (U t j (k + 1 + 1)) 2 4 (swmhdSlopeY θ dx dy W j (k + 1) 4) _ _ _
            ⟨hpos t ht _ _, hpos t ht _ _, hpos t ht _ _⟩
            ⟨hU_le t ht _ _, hU_le t ht _ _, hU_le t ht _ _⟩
            ⟨hinv_le t ht _ _, hinv_le t ht _ _, hinv_le t ht _ _⟩
            (swmhdSlopeY_abs_four_le θ dx dy W j (k + 1)) (Or.inr (by simp [swmhdReconS_apply]))
            (Or.inr (by simp [swmhdReconS_apply, swmhdSlopeY_two]))
            (Or.inr (by simp [swmhdReconS_apply, W])))) p.1 p.2)
  intro t ht j k
  exact ⟨hzero t ht (j, k),
    swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero θ dx dy (by simpa using hzero t ht (j, k))⟩

private def swmhdTestProfile (j : ZMod 4) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else 1

private lemma swmhdTestProfile_sigma (sgn : ℝ) (U : ZMod 4 → ZMod 4 → Fin 7 → ℝ)
    (hU : U = fun j k ↦ ![1, 0, 0, swmhdTestProfile j, sgn * swmhdTestProfile k, 1, sgn])
    (hsgn : sgn = 1 ∨ sgn = -1) :
    swmhdSyncSigma (1.3 : ℝ) 1 1 (swmhdPrimGrid U) 1 1 = 1 := by
  have ha0 : swmhdTestProfile 0 = 0 := ite_eq_left rfl
  have ha1 : swmhdTestProfile 1 = 1 := by simp [swmhdTestProfile, show (1 : ZMod 4) ≠ 0 by decide]
  have ha2 : swmhdTestProfile 2 = 2 := by
    simp [swmhdTestProfile, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
  have hcand : genMinmodSlope (1.3 : ℝ) 1 (swmhdTestProfile 0) (swmhdTestProfile 1)
      (swmhdTestProfile 2) = 1 := by
    rw [ha0, ha1, ha2, genMinmodSlope_def, minmod3_eq_ite]; norm_num
  have h0 : (1 - 1 : ZMod 4) = 0 := by decide
  have h2 : (1 + 1 : ZMod 4) = 2 := by decide
  subst hU; rw [swmhdSyncSigma_def]
  simp only [swmhdPrimGrid_apply, swmhdToPrim_three, swmhdToPrim_four, swmhdToPrim_five,
    swmhdToPrim_six, Matrix.cons_val, h0, h2]
  rw [hcand]
  rcases hsgn with rfl | rfl
  · simp [hcand, syncDivFreeFactor_def, syncSlopeRatio_def]
  · simp [genMinmodSlope_neg, hcand, syncDivFreeFactor_def, syncSlopeRatio_def]

private lemma swmhdTestProfile_ne_10 (sgn1 sgn2 : ℝ) :
    (fun j k ↦ ![1, 0, 0, swmhdTestProfile j, sgn1 * swmhdTestProfile k, 1, sgn2]) (0 : ZMod 4) 0 ≠
      (fun j k ↦ ![1, 0, 0, swmhdTestProfile j, sgn1 * swmhdTestProfile k, 1, sgn2]) 1 0 := by
  intro h; have h3 := congrFun h 3
  simp only [Matrix.cons_val, swmhdTestProfile, show (1 : ZMod 4) ≠ 0 by decide, ↓reduceIte] at h3
  norm_num at h3

/-- Positive non-constant witness on `ZMod 4 × ZMod 4`: a non-constant initial state `U₀` with
$A + B = 0$, $h > 0$, nonzero synchronized slopes, and divergence-free RK3 iterates. -/
theorem exists_swmhd_divFree_nontrivial :
    ∃ U₀ : ZMod 4 → ZMod 4 → Fin 7 → ℝ,
      U₀ (0 : ZMod 4) 0 ≠ U₀ 1 0 ∧ (∀ j k, 0 < U₀ j k 0) ∧
      U₀ ∈ swmhdDivFreeSubmodule (ZMod 4) (ZMod 4) ∧
      swmhdSlopeX (1.3 : ℝ) 1 1 (swmhdPrimGrid U₀) 1 1 3 ≠ 0 ∧
      ∀ n : ℕ, ∀ j k,
        let Un := (shuOsherRK3Step (swmhdPCCURHS 1 (1.3 : ℝ) 1 1) (0.25 : ℝ))^[n] U₀
        Un j k 5 + Un j k 6 = 0 ∧
          swmhdSlopeX (1.3 : ℝ) 1 1 (swmhdPrimGrid Un) j k 3 +
            swmhdSlopeY (1.3 : ℝ) 1 1 (swmhdPrimGrid Un) j k 4 = 0 := by
  let U₀ : ZMod 4 → ZMod 4 → Fin 7 → ℝ :=
    fun j k ↦ ![1, 0, 0, swmhdTestProfile j, (-1) * swmhdTestProfile k, 1, -1]
  have hmem : U₀ ∈ swmhdDivFreeSubmodule (ZMod 4) (ZMod 4) := fun j k ↦ by simp [U₀]
  have hsl : swmhdSlopeX (1.3 : ℝ) 1 1 (swmhdPrimGrid U₀) 1 1 3 ≠ 0 := by
    rw [swmhdSlopeX_three, swmhdTestProfile_sigma (-1) U₀ rfl (Or.inr rfl)]; simp [U₀]
  exact ⟨U₀, swmhdTestProfile_ne_10 (-1) (-1), fun j k ↦ by simp [U₀], hmem, hsl, fun n j k ↦
    swmhd_iterate_shuOsherRK3Step_divFree 1 (1.3 : ℝ) 1 1 (0.25 : ℝ) hmem n j k⟩

/-- Negative witness on `ZMod 4 × ZMod 4`: a non-constant state failing `swmhdDivFreeSubmodule`
($A + B = 2 \ne 0$) and exhibiting nonzero local discrete divergence. -/
theorem exists_swmhd_not_divFree_nontrivial :
    ∃ U₀ : ZMod 4 → ZMod 4 → Fin 7 → ℝ,
      U₀ (0 : ZMod 4) 0 ≠ U₀ 1 0 ∧ U₀ ∉ swmhdDivFreeSubmodule (ZMod 4) (ZMod 4) ∧
      swmhdSlopeX (1.3 : ℝ) 1 1 (swmhdPrimGrid U₀) 1 1 3 +
        swmhdSlopeY (1.3 : ℝ) 1 1 (swmhdPrimGrid U₀) 1 1 4 ≠ 0 := by
  let U₀ : ZMod 4 → ZMod 4 → Fin 7 → ℝ :=
    fun j k ↦ ![1, 0, 0, swmhdTestProfile j, 1 * swmhdTestProfile k, 1, 1]
  have hnot : U₀ ∉ swmhdDivFreeSubmodule (ZMod 4) (ZMod 4) := fun h ↦ by
    have h00 := h 0 0; simp [U₀] at h00
  have hdiv_ne : swmhdSlopeX (1.3 : ℝ) 1 1 (swmhdPrimGrid U₀) 1 1 3 +
      swmhdSlopeY (1.3 : ℝ) 1 1 (swmhdPrimGrid U₀) 1 1 4 ≠ 0 := by
    rw [swmhdSlopeX_three_add_swmhdSlopeY_four, swmhdTestProfile_sigma 1 U₀ rfl (Or.inl rfl)]
    simp [U₀]
  exact ⟨U₀, swmhdTestProfile_ne_10 1 1, hnot, hdiv_ne⟩

end DivFreeInvariance

end PCCUScheme

end Papers.arxiv_2212_02682
