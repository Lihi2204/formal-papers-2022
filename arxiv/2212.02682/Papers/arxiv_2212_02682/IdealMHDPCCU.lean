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

public import Papers.arxiv_2212_02682.IdealMHDScheme

/-!
# Local Divergence-Free Invariance of the 2D Ideal MHD PCCU Scheme

Formalization of the discrete-time (Forward Euler, general Shu–Osher Runge–Kutta, and 3-stage
3rd-order SSP Runge–Kutta) and continuous-time ODE local divergence-free invariance theorems for
the 2D augmented ideal MHD PCCU scheme from Chertock,
Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `IsIdealMHDDivFree`, `idealMHDDivFreeSubmodule`, `idealMHDPCCURHS_mem_divFreeSubmodule`.
- `idealMHD_forwardEulerStep_mem_divFreeSubmodule`, `idealMHD_shuOsherStages_mem_divFreeSubmodule`,
  `idealMHD_shuOsherRK3Step_mem_divFreeSubmodule`,
  `idealMHD_iterate_shuOsherRK3Step_mem_divFreeSubmodule`,
  `idealMHD_iterate_shuOsherRK3Step_divFree`.
- `idealMHDPCCURHS_abs_eight_add_nine_le`, `idealMHD_ode_divFree_of_speed_bound`,
  `idealMHD_ode_divFree_finite_of_speed_bound`.
- `exists_idealMHD_divFree_rk3_witness_zmod4`, `exists_idealMHD_not_divFree_zmod4`.

## Source correspondence

- `main.tex` lines 410–413 and 667–734 (`arXiv:2212.02682v1`):
  `\label{sec224}`, `\label{2.28f}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section DiscreteAndContinuousInvariance

/-- Discrete local divergence-free predicate $\forall j, k,\, U_{j,k}^{(9)} + U_{j,k}^{(10)} = 0$
on a 2D conservative state grid. -/
def IsIdealMHDDivFree {ιx ιy : Type*} (U : ιx → ιy → Fin 10 → ℝ) : Prop :=
  ∀ j k, U j k 8 + U j k 9 = 0
lemma isIdealMHDDivFree_def {ιx ιy : Type*} (U : ιx → ιy → Fin 10 → ℝ) :
    IsIdealMHDDivFree U = (∀ j k, U j k 8 + U j k 9 = 0) := rfl
@[simp, grind =] lemma isIdealMHDDivFree_iff {ιx ιy : Type*} (U : ιx → ιy → Fin 10 → ℝ) :
    IsIdealMHDDivFree U ↔ ∀ j k, U j k 8 + U j k 9 = 0 := Iff.rfl

/-- `ℝ`-linear subspace of 2D conservative grid states satisfying $\bar A_{j,k} + \bar B_{j,k} = 0$
at every cell $(j, k)$. -/
def idealMHDDivFreeSubmodule (ιx ιy : Type*) : Submodule ℝ (ιx → ιy → Fin 10 → ℝ) where
  carrier := {U | IsIdealMHDDivFree U}
  add_mem' ha hb j k := by simp only [Pi.add_apply]; linarith [ha j k, hb j k]
  zero_mem' _ _ := by simp
  smul_mem' c U hU j k := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hU j k, mul_zero]
lemma idealMHDDivFreeSubmodule_def (ιx ιy : Type*) :
    (idealMHDDivFreeSubmodule ιx ιy : Set (ιx → ιy → Fin 10 → ℝ)) =
      {U | IsIdealMHDDivFree U} := rfl
@[simp, grind =] lemma idealMHDDivFreeSubmodule_mem_iff {ιx ιy : Type*}
    (U : ιx → ιy → Fin 10 → ℝ) :
    U ∈ idealMHDDivFreeSubmodule ιx ιy ↔ ∀ j k, U j k 8 + U j k 9 = 0 := Iff.rfl

variable {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]

/-- `idealMHDPCCURHS` maps `idealMHDDivFreeSubmodule` into itself, and Forward Euler, arbitrary
Shu–Osher RK stages, and $n$-fold `shuOsherRK3Step` iterates preserve it. -/
theorem idealMHDPCCURHS_mem_divFreeSubmodule (γ θ dx dy : ℝ) {U : ιx → ιy → Fin 10 → ℝ}
    (hU : U ∈ idealMHDDivFreeSubmodule ιx ιy) :
    idealMHDPCCURHS γ θ dx dy U ∈ idealMHDDivFreeSubmodule ιx ιy :=
  fun j k ↦ idealMHDPCCURHS_eight_add_nine_eq_zero γ θ dx dy hU j k
theorem idealMHD_forwardEulerStep_mem_divFreeSubmodule (γ θ dx dy τ : ℝ)
    {U : ιx → ιy → Fin 10 → ℝ} (hU : U ∈ idealMHDDivFreeSubmodule ιx ιy) :
    forwardEulerStep (idealMHDPCCURHS γ θ dx dy) τ U ∈ idealMHDDivFreeSubmodule ιx ιy :=
  forwardEulerStep_mem_submodule (fun _ ↦ idealMHDPCCURHS_mem_divFreeSubmodule γ θ dx dy) hU
theorem idealMHD_shuOsherStages_mem_divFreeSubmodule (γ θ dx dy : ℝ) (α β : ℕ → ℕ → ℝ)
    (Δt : ℝ) {U₀ : ιx → ιy → Fin 10 → ℝ} (hU₀ : U₀ ∈ idealMHDDivFreeSubmodule ιx ιy) (m : ℕ) :
    shuOsherStages α β (idealMHDPCCURHS γ θ dx dy) Δt U₀ m ∈ idealMHDDivFreeSubmodule ιx ιy :=
  shuOsherStages_mem_submodule
    (fun _ ↦ idealMHDPCCURHS_mem_divFreeSubmodule γ θ dx dy) α β Δt hU₀ m
theorem idealMHD_shuOsherRK3Step_mem_divFreeSubmodule (γ θ dx dy Δt : ℝ)
    {U₀ : ιx → ιy → Fin 10 → ℝ} (hU₀ : U₀ ∈ idealMHDDivFreeSubmodule ιx ιy) :
    shuOsherRK3Step (idealMHDPCCURHS γ θ dx dy) Δt U₀ ∈ idealMHDDivFreeSubmodule ιx ιy :=
  shuOsherRK3Step_mem_submodule (fun _ ↦ idealMHDPCCURHS_mem_divFreeSubmodule γ θ dx dy) Δt hU₀
theorem idealMHD_iterate_shuOsherRK3Step_mem_divFreeSubmodule (γ θ dx dy Δt : ℝ)
    {U₀ : ιx → ιy → Fin 10 → ℝ} (hU₀ : U₀ ∈ idealMHDDivFreeSubmodule ιx ιy) (n : ℕ) :
    (shuOsherRK3Step (idealMHDPCCURHS γ θ dx dy) Δt)^[n] U₀ ∈ idealMHDDivFreeSubmodule ιx ιy :=
  iterate_shuOsherRK3Step_mem_submodule
    (fun _ ↦ idealMHDPCCURHS_mem_divFreeSubmodule γ θ dx dy) Δt hU₀ n

/-- Discrete-time local divergence-free preservation across $n$ steps of 3-stage, 3rd-order SSP
Runge–Kutta integration: if $\bar A_{j,k} + \bar B_{j,k} = 0$ holds initially everywhere, then at
every time step $n$ and every cell $(j, k)$, both $\bar A_{j,k}^n + \bar B_{j,k}^n = 0$ and the
reconstructed discrete magnetic divergence $((b_1)_x)_{j,k}^n + ((b_2)_y)_{j,k}^n = 0$ hold. -/
theorem idealMHD_iterate_shuOsherRK3Step_divFree (γ θ dx dy Δt : ℝ)
    {U₀ : ιx → ιy → Fin 10 → ℝ} (hU₀ : ∀ j k, U₀ j k 8 + U₀ j k 9 = 0)
    (n : ℕ) (j : ιx) (k : ιy) :
    let Un := (shuOsherRK3Step (idealMHDPCCURHS γ θ dx dy) Δt)^[n] U₀
    Un j k 8 + Un j k 9 = 0 ∧
      idealMHDSlopeX θ dx dy (idealMHDPrimGrid γ Un) j k 4 +
        idealMHDSlopeY θ dx dy (idealMHDPrimGrid γ Un) j k 5 = 0 := by
  have hmem := idealMHD_iterate_shuOsherRK3Step_mem_divFreeSubmodule γ θ dx dy Δt hU₀ n j k
  exact ⟨hmem, idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero θ dx dy hmem⟩

private lemma idealMHD_velX_mem_Icc_speeds (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    (idealMHDSpeedXMinus γ WE WW ≤ idealMHDOfPrim γ WE 1 / idealMHDOfPrim γ WE 0 ∧
      idealMHDOfPrim γ WE 1 / idealMHDOfPrim γ WE 0 ≤ idealMHDSpeedXPlus γ WE WW) ∧
    (idealMHDSpeedXMinus γ WE WW ≤ idealMHDOfPrim γ WW 1 / idealMHDOfPrim γ WW 0 ∧
      idealMHDOfPrim γ WW 1 / idealMHDOfPrim γ WW 0 ≤ idealMHDSpeedXPlus γ WE WW) := by
  refine ⟨?_, ?_⟩
  · by_cases hE : WE 0 = 0 <;>
      simp [hE, idealMHDSpeedXMinus_nonpos, idealMHDSpeedXPlus_nonneg,
        idealMHDSpeedXMinus_le_left, left_le_idealMHDSpeedXPlus]
  · by_cases hW : WW 0 = 0 <;>
      simp [hW, idealMHDSpeedXMinus_nonpos, idealMHDSpeedXPlus_nonneg,
        idealMHDSpeedXMinus_le_right, right_le_idealMHDSpeedXPlus]

private lemma idealMHD_velY_mem_Icc_speeds (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    (idealMHDSpeedYMinus γ WN WS ≤ idealMHDOfPrim γ WN 2 / idealMHDOfPrim γ WN 0 ∧
      idealMHDOfPrim γ WN 2 / idealMHDOfPrim γ WN 0 ≤ idealMHDSpeedYPlus γ WN WS) ∧
    (idealMHDSpeedYMinus γ WN WS ≤ idealMHDOfPrim γ WS 2 / idealMHDOfPrim γ WS 0 ∧
      idealMHDOfPrim γ WS 2 / idealMHDOfPrim γ WS 0 ≤ idealMHDSpeedYPlus γ WN WS) := by
  refine ⟨?_, ?_⟩
  · by_cases hN : WN 0 = 0 <;>
      simp [hN, idealMHDSpeedYMinus_nonpos, idealMHDSpeedYPlus_nonneg,
        idealMHDSpeedYMinus_le_left, left_le_idealMHDSpeedYPlus]
  · by_cases hS : WS 0 = 0 <;>
      simp [hS, idealMHDSpeedYMinus_nonpos, idealMHDSpeedYPlus_nonneg,
        idealMHDSpeedYMinus_le_right, right_le_idealMHDSpeedYPlus]

private lemma idealMHD_abs_recon_eight_add_nine_le {θ dx dy M : ℝ} (hθ : 0 ≤ θ)
    (hdx : 0 < dx) (hdy : 0 < dy) {W : ιx → ιy → Fin 10 → ℝ}
    (hM : ∀ j' k', |W j' k' 8 + W j' k' 9| ≤ M) (j : ιx) (k : ιy) :
    |idealMHDReconE θ dx dy W j k 8 + idealMHDReconE θ dx dy W j k 9| ≤
        (1 + max (2 * θ) 1 / 2) * M ∧
      |idealMHDReconW θ dx dy W j k 8 + idealMHDReconW θ dx dy W j k 9| ≤
        (1 + max (2 * θ) 1 / 2) * M ∧
      |idealMHDReconN θ dx dy W j k 8 + idealMHDReconN θ dx dy W j k 9| ≤
        (1 + max (2 * θ) 1 / 2) * M ∧
      |idealMHDReconS θ dx dy W j k 8 + idealMHDReconS θ dx dy W j k 9| ≤
        (1 + max (2 * θ) 1 / 2) * M := by
  have hx := abs_dx_mul_genMinmodSlope_add_le hθ hdx (hM (j - 1) k) (hM j k) (hM (j + 1) k)
  have hy := abs_dx_mul_genMinmodSlope_add_le hθ hdy (hM j (k - 1)) (hM j k) (hM j (k + 1))
  have hX : |(dx / 2) * (idealMHDSlopeX θ dx dy W j k 8 + idealMHDSlopeX θ dx dy W j k 9)| ≤
      (max (2 * θ) 1 / 2) * M := by
    rw [idealMHDSlopeX_eight, idealMHDSlopeX_nine, show (dx / 2) *
      (genMinmodSlope θ dx (W (j - 1) k 8) (W j k 8) (W (j + 1) k 8) +
        genMinmodSlope θ dx (W (j - 1) k 9) (W j k 9) (W (j + 1) k 9)) = (1 / 2) * (dx *
      (genMinmodSlope θ dx (W (j - 1) k 8) (W j k 8) (W (j + 1) k 8) +
        genMinmodSlope θ dx (W (j - 1) k 9) (W j k 9) (W (j + 1) k 9))) by ring,
      abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
  have hY : |(dy / 2) * (idealMHDSlopeY θ dx dy W j k 8 + idealMHDSlopeY θ dx dy W j k 9)| ≤
      (max (2 * θ) 1 / 2) * M := by
    rw [idealMHDSlopeY_eight, idealMHDSlopeY_nine, show (dy / 2) *
      (genMinmodSlope θ dy (W j (k - 1) 8) (W j k 8) (W j (k + 1) 8) +
        genMinmodSlope θ dy (W j (k - 1) 9) (W j k 9) (W j (k + 1) 9)) = (1 / 2) * (dy *
      (genMinmodSlope θ dy (W j (k - 1) 8) (W j k 8) (W j (k + 1) 8) +
        genMinmodSlope θ dy (W j (k - 1) 9) (W j k 9) (W j (k + 1) 9))) by ring,
      abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [idealMHDReconE_apply, idealMHDReconE_apply,
      show W j k 8 + dx / 2 * idealMHDSlopeX θ dx dy W j k 8 +
        (W j k 9 + dx / 2 * idealMHDSlopeX θ dx dy W j k 9) = (W j k 8 + W j k 9) +
          (dx / 2) * (idealMHDSlopeX θ dx dy W j k 8 + idealMHDSlopeX θ dx dy W j k 9) by ring]
    exact (abs_add_le _ _).trans (by linarith [hM j k])
  · rw [idealMHDReconW_apply, idealMHDReconW_apply,
      show W j k 8 - dx / 2 * idealMHDSlopeX θ dx dy W j k 8 +
        (W j k 9 - dx / 2 * idealMHDSlopeX θ dx dy W j k 9) = (W j k 8 + W j k 9) -
          (dx / 2) * (idealMHDSlopeX θ dx dy W j k 8 + idealMHDSlopeX θ dx dy W j k 9) by ring]
    exact (abs_sub _ _).trans (by linarith [hM j k])
  · rw [idealMHDReconN_apply, idealMHDReconN_apply,
      show W j k 8 + dy / 2 * idealMHDSlopeY θ dx dy W j k 8 +
        (W j k 9 + dy / 2 * idealMHDSlopeY θ dx dy W j k 9) = (W j k 8 + W j k 9) +
          (dy / 2) * (idealMHDSlopeY θ dx dy W j k 8 + idealMHDSlopeY θ dx dy W j k 9) by ring]
    exact (abs_add_le _ _).trans (by linarith [hM j k])
  · rw [idealMHDReconS_apply, idealMHDReconS_apply,
      show W j k 8 - dy / 2 * idealMHDSlopeY θ dx dy W j k 8 +
        (W j k 9 - dy / 2 * idealMHDSlopeY θ dx dy W j k 9) = (W j k 8 + W j k 9) -
          (dy / 2) * (idealMHDSlopeY θ dx dy W j k 8 + idealMHDSlopeY θ dx dy W j k 9) by ring]
    exact (abs_sub _ _).trans (by linarith [hM j k])

private lemma idealMHD_hllStarFlux_abs_adv_le {sL sR dL dR uL uR M S c : ℝ}
    (hsL0 : sL ≤ 0) (hsR0 : 0 ≤ sR) (hsL : -S ≤ sL) (hsR : sR ≤ S)
    (huL1 : sL ≤ uL) (huL2 : uL ≤ sR) (huR1 : sL ≤ uR) (huR2 : uR ≤ sR)
    (hdL : |dL| ≤ c * M) (hdR : |dR| ≤ c * M) :
    |hllStarFlux sL sR dL dR (uL * dL) (uR * dR)| ≤ S * (2 * c) * M := by
  have hadv := abs_hllStarFlux_advection_le dL dR hsL0 hsR0 huL1 huL2 huR1 huR2
  calc |hllStarFlux sL sR dL dR (uL * dL) (uR * dR)|
      ≤ (sR - sL) * max |dL| |dR| := hadv
    _ ≤ (2 * S) * (c * M) :=
        mul_le_mul (by linarith) (max_le hdL hdR) (le_trans (abs_nonneg _) (le_max_left _ _))
          (by linarith)
    _ = S * (2 * c) * M := by ring

/-- Quantitative $\ell^\infty$ Lipschitz bound on the divergence-sum evolution
`idealMHDPCCURHS γ θ dx dy U j k 8 + idealMHDPCCURHS γ θ dx dy U j k 9` whenever
$|U_{j',k'}^{(9)} + U_{j',k'}^{(10)}| \le M$ everywhere and the one-sided wave speeds at the four
interfaces of cell $(j, k)$ are bounded in magnitude by $S \ge 0$. -/
theorem idealMHDPCCURHS_abs_eight_add_nine_le {γ θ dx dy M S : ℝ}
    (hθ : 0 ≤ θ) (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ιx → ιy → Fin 10 → ℝ} (hM : ∀ j' k', |U j' k' 8 + U j' k' 9| ≤ M) {j : ιx} {k : ιy}
    (hsWm : -S ≤ idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ U) (j - 1) k)
      (idealMHDReconW θ dx dy (idealMHDPrimGrid γ U) j k))
    (hsWp : idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ U) (j - 1) k)
      (idealMHDReconW θ dx dy (idealMHDPrimGrid γ U) j k) ≤ S)
    (hsEm : -S ≤ idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ U) j k)
      (idealMHDReconW θ dx dy (idealMHDPrimGrid γ U) (j + 1) k))
    (hsEp : idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ U) j k)
      (idealMHDReconW θ dx dy (idealMHDPrimGrid γ U) (j + 1) k) ≤ S)
    (hsSm : -S ≤ idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ U) j (k - 1))
      (idealMHDReconS θ dx dy (idealMHDPrimGrid γ U) j k))
    (hsSp : idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ U) j (k - 1))
      (idealMHDReconS θ dx dy (idealMHDPrimGrid γ U) j k) ≤ S)
    (hsNm : -S ≤ idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ U) j k)
      (idealMHDReconS θ dx dy (idealMHDPrimGrid γ U) j (k + 1)))
    (hsNp : idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ U) j k)
      (idealMHDReconS θ dx dy (idealMHDPrimGrid γ U) j (k + 1)) ≤ S) :
    |idealMHDPCCURHS γ θ dx dy U j k 8 + idealMHDPCCURHS γ θ dx dy U j k 9| ≤
      (dx⁻¹ + dy⁻¹) * (2 * S * (2 + max (2 * θ) 1)) * M := by
  let W := idealMHDPrimGrid γ U
  have hWM : ∀ j' k', |W j' k' 8 + W j' k' 9| ≤ M := hM
  have hfX : ∀ j', -S ≤ idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j' k)
        (idealMHDReconW θ dx dy W (j' + 1) k) →
      idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j' k)
        (idealMHDReconW θ dx dy W (j' + 1) k) ≤ S →
      |idealMHDCUFluxX γ θ dx dy W j' k 8 + idealMHDCUFluxX γ θ dx dy W j' k 9| ≤
        S * (2 + max (2 * θ) 1) * M := fun j' hsL hsR ↦ by
    let WE := idealMHDReconE θ dx dy W j' k; let WW := idealMHDReconW θ dx dy W (j' + 1) k
    have hv := idealMHD_velX_mem_Icc_speeds γ WE WW
    have hE := (idealMHD_abs_recon_eight_add_nine_le hθ hdx hdy hWM j' k).1
    have hW1 := (idealMHD_abs_recon_eight_add_nine_le hθ hdx hdy hWM (j' + 1) k).2.1
    rw [← idealMHDDivLinearMap_apply, idealMHDCUFluxX_def, idealMHDInterfaceFluxX_def,
      map_hllStarFlux, idealMHDDivLinearMap_apply, idealMHDDivLinearMap_apply,
      idealMHDDivLinearMap_apply, idealMHDDivLinearMap_apply,
      idealMHDFluxX_eight_add_nine, idealMHDFluxX_eight_add_nine]
    exact (idealMHD_hllStarFlux_abs_adv_le (idealMHDSpeedXMinus_nonpos γ WE WW)
      (idealMHDSpeedXPlus_nonneg γ WE WW) hsL hsR hv.1.1 hv.1.2 hv.2.1 hv.2.2 hE hW1).trans_eq
      (by ring)
  have hfY : ∀ k', -S ≤ idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k')
        (idealMHDReconS θ dx dy W j (k' + 1)) →
      idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k')
        (idealMHDReconS θ dx dy W j (k' + 1)) ≤ S →
      |idealMHDCUFluxY γ θ dx dy W j k' 8 + idealMHDCUFluxY γ θ dx dy W j k' 9| ≤
        S * (2 + max (2 * θ) 1) * M := fun k' hsL hsR ↦ by
    let WN := idealMHDReconN θ dx dy W j k'; let WS := idealMHDReconS θ dx dy W j (k' + 1)
    have hv := idealMHD_velY_mem_Icc_speeds γ WN WS
    have hN := (idealMHD_abs_recon_eight_add_nine_le hθ hdx hdy hWM j k').2.2.1
    have hS1 := (idealMHD_abs_recon_eight_add_nine_le hθ hdx hdy hWM j (k' + 1)).2.2.2
    rw [← idealMHDDivLinearMap_apply, idealMHDCUFluxY_def, idealMHDInterfaceFluxY_def,
      map_hllStarFlux, idealMHDDivLinearMap_apply, idealMHDDivLinearMap_apply,
      idealMHDDivLinearMap_apply, idealMHDDivLinearMap_apply,
      idealMHDFluxY_eight_add_nine, idealMHDFluxY_eight_add_nine]
    exact (idealMHD_hllStarFlux_abs_adv_le (idealMHDSpeedYMinus_nonpos γ WN WS)
      (idealMHDSpeedYPlus_nonneg γ WN WS) hsL hsR hv.1.1 hv.1.2 hv.2.1 hv.2.2 hN hS1).trans_eq
      (by ring)
  have hfW := hfX (j - 1) (by simpa only [sub_add_cancel] using hsWm)
    (by simpa only [sub_add_cancel] using hsWp)
  have hfE := hfX j hsEm hsEp
  have hfS := hfY (k - 1) (by simpa only [sub_add_cancel] using hsSm)
    (by simpa only [sub_add_cancel] using hsSp)
  have hfN := hfY k hsNm hsNp
  rw [idealMHDPCCURHS_eight_add_nine]
  have hx_term : |-(dx⁻¹ * ((idealMHDCUFluxX γ θ dx dy W j k 8 +
        idealMHDCUFluxX γ θ dx dy W j k 9) - (idealMHDCUFluxX γ θ dx dy W (j - 1) k 8 +
        idealMHDCUFluxX γ θ dx dy W (j - 1) k 9)))| ≤ dx⁻¹ * (2 * S * (2 + max (2 * θ) 1) * M) := by
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hdx)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (inv_nonneg.mpr hdx.le)
  have hy_term : |-(dy⁻¹ * ((idealMHDCUFluxY γ θ dx dy W j k 8 +
        idealMHDCUFluxY γ θ dx dy W j k 9) - (idealMHDCUFluxY γ θ dx dy W j (k - 1) 8 +
        idealMHDCUFluxY γ θ dx dy W j (k - 1) 9)))| ≤ dy⁻¹ * (2 * S * (2 + max (2 * θ) 1) * M) := by
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hdy)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (inv_nonneg.mpr hdy.le)
  exact (abs_add_le _ _).trans (by linarith [hx_term, hy_term])

private lemma idealMHD_ode_rhs_bound {γ θ dx dy S : ℝ}
    (hθ : 0 ≤ θ) (hdx : 0 < dx) (hdy : 0 < dy) {T : ℝ}
    {U : ℝ → ιx → ιy → Fin 10 → ℝ}
    (hspeedX : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      -S ≤ idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconW θ dx dy (idealMHDPrimGrid γ (U t)) (j + 1) k) ∧
        idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconW θ dx dy (idealMHDPrimGrid γ (U t)) (j + 1) k) ≤ S)
    (hspeedY : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      -S ≤ idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconS θ dx dy (idealMHDPrimGrid γ (U t)) j (k + 1)) ∧
        idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconS θ dx dy (idealMHDPrimGrid γ (U t)) j (k + 1)) ≤ S)
    {τ M : ℝ} (hτ : τ ∈ Set.Icc 0 T) (hM : ∀ p : ιx × ιy, |U τ p.1 p.2 8 + U τ p.1 p.2 9| ≤ M)
    (p : ιx × ιy) :
    |idealMHDPCCURHS γ θ dx dy (U τ) p.1 p.2 8 + idealMHDPCCURHS γ θ dx dy (U τ) p.1 p.2 9| ≤
      (dx⁻¹ + dy⁻¹) * (2 * S * (2 + max (2 * θ) 1)) * M := by
  have hx := hspeedX τ hτ (p.1 - 1) p.2; rw [sub_add_cancel] at hx
  have hy := hspeedY τ hτ p.1 (p.2 - 1); rw [sub_add_cancel] at hy
  exact idealMHDPCCURHS_abs_eight_add_nine_le hθ hdx hdy (fun j' k' ↦ hM (j', k'))
    hx.1 hx.2 (hspeedX τ hτ p.1 p.2).1 (hspeedX τ hτ p.1 p.2).2
    hy.1 hy.2 (hspeedY τ hτ p.1 p.2).1 (hspeedY τ hτ p.1 p.2).2

/-- Continuous-time local divergence-free invariance of the 2D ideal MHD PCCU semi-discretization
on arbitrary 2D meshes `(ιx, ιy)` (uniformly bounded trajectories) and finite 2D meshes
`[Finite ιx] [Finite ιy]` (automatic compactness bound). -/
theorem idealMHD_ode_divFree_of_speed_bound {γ θ dx dy T B S : ℝ}
    (hT : 0 ≤ T) (hθ : 0 ≤ θ) (hdx : 0 < dx) (hdy : 0 < dy) (hB : 0 ≤ B) (hS : 0 ≤ S)
    {U : ℝ → ιx → ιy → Fin 10 → ℝ} (hinit : ∀ j k, U 0 j k 8 + U 0 j k 9 = 0)
    (hbound : ∀ t ∈ Set.Icc 0 T, ∀ j k, |U t j k 8 + U t j k 9| ≤ B)
    (hspeedX : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      -S ≤ idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconW θ dx dy (idealMHDPrimGrid γ (U t)) (j + 1) k) ∧
        idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconW θ dx dy (idealMHDPrimGrid γ (U t)) (j + 1) k) ≤ S)
    (hspeedY : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      -S ≤ idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconS θ dx dy (idealMHDPrimGrid γ (U t)) j (k + 1)) ∧
        idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconS θ dx dy (idealMHDPrimGrid γ (U t)) j (k + 1)) ≤ S)
    (hode : ∀ t ∈ Set.Icc 0 T, ∀ j k i,
      HasDerivWithinAt (fun τ ↦ U τ j k i) (idealMHDPCCURHS γ θ dx dy (U t) j k i)
        (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (j : ιx) (k : ιy) :
    U t j k 8 + U t j k 9 = 0 ∧
      idealMHDSlopeX θ dx dy (idealMHDPrimGrid γ (U t)) j k 4 +
        idealMHDSlopeY θ dx dy (idealMHDPrimGrid γ (U t)) j k 5 = 0 := by
  have hzero := eq_zero_of_hasDerivWithinAt_abs_le (ι := ιx × ιy) hT
    (K := (dx⁻¹ + dy⁻¹) * (2 * S * (2 + max (2 * θ) 1))) (by positivity) hB
    (D := fun τ p ↦ U τ p.1 p.2 8 + U τ p.1 p.2 9)
    (D' := fun τ p ↦ idealMHDPCCURHS γ θ dx dy (U τ) p.1 p.2 8 +
      idealMHDPCCURHS γ θ dx dy (U τ) p.1 p.2 9)
    (fun p ↦ hinit p.1 p.2) (fun τ hτ p ↦ hbound τ hτ p.1 p.2)
    (fun τ hτ p ↦ (hode τ hτ p.1 p.2 8).add (hode τ hτ p.1 p.2 9))
    (fun τ hτ _ _ hM p ↦ idealMHD_ode_rhs_bound hθ hdx hdy hspeedX hspeedY hτ hM p) t ht (j, k)
  exact ⟨hzero, idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero θ dx dy hzero⟩

theorem idealMHD_ode_divFree_finite_of_speed_bound [Finite ιx] [Finite ιy]
    {γ θ dx dy T S : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) (hdx : 0 < dx) (hdy : 0 < dy) (hS : 0 ≤ S)
    {U : ℝ → ιx → ιy → Fin 10 → ℝ} (hinit : ∀ j k, U 0 j k 8 + U 0 j k 9 = 0)
    (hspeedX : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      -S ≤ idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconW θ dx dy (idealMHDPrimGrid γ (U t)) (j + 1) k) ∧
        idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconW θ dx dy (idealMHDPrimGrid γ (U t)) (j + 1) k) ≤ S)
    (hspeedY : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      -S ≤ idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconS θ dx dy (idealMHDPrimGrid γ (U t)) j (k + 1)) ∧
        idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy (idealMHDPrimGrid γ (U t)) j k)
          (idealMHDReconS θ dx dy (idealMHDPrimGrid γ (U t)) j (k + 1)) ≤ S)
    (hode : ∀ t ∈ Set.Icc 0 T, ∀ j k i,
      HasDerivWithinAt (fun τ ↦ U τ j k i) (idealMHDPCCURHS γ θ dx dy (U t) j k i)
        (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (j : ιx) (k : ιy) :
    U t j k 8 + U t j k 9 = 0 ∧
      idealMHDSlopeX θ dx dy (idealMHDPrimGrid γ (U t)) j k 4 +
        idealMHDSlopeY θ dx dy (idealMHDPrimGrid γ (U t)) j k 5 = 0 := by
  have hzero := eq_zero_of_hasDerivWithinAt_abs_le_fintype (ι := ιx × ιy) hT
    (K := (dx⁻¹ + dy⁻¹) * (2 * S * (2 + max (2 * θ) 1))) (by positivity)
    (D := fun τ p ↦ U τ p.1 p.2 8 + U τ p.1 p.2 9)
    (D' := fun τ p ↦ idealMHDPCCURHS γ θ dx dy (U τ) p.1 p.2 8 +
      idealMHDPCCURHS γ θ dx dy (U τ) p.1 p.2 9)
    (fun p ↦ hinit p.1 p.2) (fun τ hτ p ↦ (hode τ hτ p.1 p.2 8).add (hode τ hτ p.1 p.2 9))
    (fun τ hτ _ _ hM p ↦ idealMHD_ode_rhs_bound hθ hdx hdy hspeedX hspeedY hτ hM p) t ht (j, k)
  exact ⟨hzero, idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero θ dx dy hzero⟩

end DiscreteAndContinuousInvariance

section Witnesses

/-- Positive and negative local divergence-free witnesses on `ZMod 4 × ZMod 4`. -/
theorem exists_idealMHD_divFree_rk3_witness_zmod4 :
    ∃ U₀ : ZMod 4 → ZMod 4 → Fin 10 → ℝ,
      IsIdealMHDDivFree U₀ ∧ U₀ 0 0 ≠ U₀ 1 0 ∧
      (∀ j k, 0 < U₀ j k 0 ∧ 0 < idealMHDPressure 2 (U₀ j k)) ∧
      IsIdealMHDDivFree (shuOsherRK3Step (idealMHDPCCURHS 2 1 1 1) (1 / 10) U₀) := by
  let U₀ : ZMod 4 → ZMod 4 → Fin 10 → ℝ := fun j _ ↦
    if j = 0 then fun | 0 => 2 | 4 => 1 | 7 => 2 | 8 => 1 | 9 => -1 | _ => 0
    else fun | 0 => 1 | 7 => 1 | _ => 0
  have hdiv : IsIdealMHDDivFree U₀ := fun j k ↦ by by_cases hj : j = 0 <;> simp [U₀, hj]
  refine ⟨U₀, hdiv, fun heq ↦ ?_, fun j k ↦ ?_,
    idealMHD_shuOsherRK3Step_mem_divFreeSubmodule 2 1 1 1 (1 / 10) hdiv⟩
  · have h0 := congrFun heq 0; simp [U₀, show (1 : ZMod 4) ≠ 0 by decide] at h0
  · by_cases hj : j = 0
    · subst hj; simp only [U₀, ↓reduceIte, idealMHDPressure_def]; norm_num
    · simp only [U₀, hj, ↓reduceIte, idealMHDPressure_def]; norm_num

theorem exists_idealMHD_not_divFree_zmod4 :
    ∃ U₀ : ZMod 4 → ZMod 4 → Fin 10 → ℝ,
      (∀ j k, 0 < U₀ j k 0 ∧ 0 < idealMHDPressure 2 (U₀ j k)) ∧ ¬ IsIdealMHDDivFree U₀ := by
  let U₀ : ZMod 4 → ZMod 4 → Fin 10 → ℝ := fun j _ ↦
    if j = 0 then fun | 0 => 1 | 7 => 1 | 8 => 1 | _ => 0
    else fun | 0 => 1 | 7 => 1 | _ => 0
  refine ⟨U₀, fun j k ↦ ?_, fun h ↦ ?_⟩
  · by_cases hj : j = 0
    · subst hj; simp only [U₀, ↓reduceIte, idealMHDPressure_def]; norm_num
    · simp only [U₀, hj, ↓reduceIte, idealMHDPressure_def]; norm_num
  · have h0 := h 0 0; simp [U₀] at h0

end Witnesses

end Papers.arxiv_2212_02682
