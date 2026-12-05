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

public import Papers.arxiv_2212_02682.IdealMHDPCCU
public import Papers.arxiv_2212_02682.ShallowWaterMHDPCCU

/-!
# Diagnostic Observables and Zero-Order Extrapolated Finite-Grid PCCU Operators

Formalization of the physical diagnostic observables (sound speed, Mach number, magnetic pressure,
and SWMHD magnetic field magnitude) and zero-order extrapolated finite-mesh (`Fin Nx × Fin Ny`)
PCCU operators with discrete SSP-RK3 local divergence-free preservation from Chertock, Kurganov,
Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean
axioms.

## Main declarations

- `idealMHDSoundSpeed`, `idealMHDMachNumber`, `idealMHDMagPressure`, `swmhdMagMagnitude`.
- `clampFin`, `extrapolateGrid2D`, `idealMHDPCCURHSExtrap`, `swmhdPCCURHSExtrap`,
  `idealMHDPCCURHSExtrap_eight_add_nine_eq_zero`,
  `idealMHD_extrap_iterate_shuOsherRK3Step_divFree`,
  `swmhdPCCURHSExtrap_five_add_six_eq_zero`, `swmhd_extrap_iterate_shuOsherRK3Step_divFree`.

## Source correspondence

- `main.tex` lines 735–862 and 1083–1154 (`arXiv:2212.02682v1`):
  `\label{sec23}`, `\label{sec33}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section Diagnostics

/-- Ideal MHD speed of sound $c_s = \sqrt{\gamma p / \rho}$. -/
def idealMHDSoundSpeed (γ ρ p : ℝ) : ℝ := Real.sqrt (γ * p / ρ)
lemma idealMHDSoundSpeed_def (γ ρ p : ℝ) :
    idealMHDSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := rfl
lemma idealMHDSoundSpeed_nonneg (γ ρ p : ℝ) : 0 ≤ idealMHDSoundSpeed γ ρ p :=
  Real.sqrt_nonneg _
/-- Strict positivity of `idealMHDSoundSpeed` when $\gamma, \rho, p > 0$. -/
theorem idealMHDSoundSpeed_pos {γ ρ p : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < idealMHDSoundSpeed γ ρ p :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)

/-- Ideal MHD Mach number $|\bm u| / c_s$ for a primitive state `W : Fin 10 → ℝ`. -/
def idealMHDMachNumber (γ : ℝ) (W : Fin 10 → ℝ) : ℝ :=
  Real.sqrt (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) / idealMHDSoundSpeed γ (W 0) (W 7)
lemma idealMHDMachNumber_def (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDMachNumber γ W =
      Real.sqrt (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) / idealMHDSoundSpeed γ (W 0) (W 7) := rfl
lemma idealMHDMachNumber_nonneg (γ : ℝ) (W : Fin 10 → ℝ) : 0 ≤ idealMHDMachNumber γ W :=
  div_nonneg (Real.sqrt_nonneg _) (idealMHDSoundSpeed_nonneg _ _ _)

/-- Ideal MHD magnetic pressure $|\bm b|^2 / 2$ for a primitive or conservative state `W`. -/
def idealMHDMagPressure (W : Fin 10 → ℝ) : ℝ :=
  (1 / 2) * (W 4 ^ 2 + W 5 ^ 2 + W 6 ^ 2)
lemma idealMHDMagPressure_def (W : Fin 10 → ℝ) :
    idealMHDMagPressure W = (1 / 2) * (W 4 ^ 2 + W 5 ^ 2 + W 6 ^ 2) := rfl
lemma idealMHDMagPressure_nonneg (W : Fin 10 → ℝ) : 0 ≤ idealMHDMagPressure W := by
  rw [idealMHDMagPressure_def]; positivity

/-- Shallow water MHD magnetic field magnitude $\sqrt{a^2 + b^2}$ from a conservative state `W`
whose magnetic entries are $W_3 = h a$ and $W_4 = h b$ with depth $W_0 = h$. -/
def swmhdMagMagnitude (W : Fin 7 → ℝ) : ℝ :=
  Real.sqrt ((W 3 / W 0) ^ 2 + (W 4 / W 0) ^ 2)
lemma swmhdMagMagnitude_def (W : Fin 7 → ℝ) :
    swmhdMagMagnitude W = Real.sqrt ((W 3 / W 0) ^ 2 + (W 4 / W 0) ^ 2) := rfl
lemma swmhdMagMagnitude_nonneg (W : Fin 7 → ℝ) : 0 ≤ swmhdMagMagnitude W :=
  Real.sqrt_nonneg _

end Diagnostics

section Extrapolation

/-- Clamps an integer coordinate `j : ℤ` to `Fin N` (`N ≠ 0`) by zero-order boundary
extrapolation: values `< 0` map to `0`, values `≥ N` map to `N - 1`, and interior values map to
their canonical residue. -/
def clampFin (N : ℕ) [NeZero N] (j : ℤ) : Fin N :=
  if _h0 : j < 0 then 0
  else if _hN : j < (N : ℤ) then ⟨j.toNat, by omega⟩
  else ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
lemma clampFin_def (N : ℕ) [NeZero N] (j : ℤ) :
    clampFin N j =
      if _h0 : j < 0 then 0
      else if _hN : j < (N : ℤ) then ⟨j.toNat, by omega⟩
      else ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := rfl
@[simp, grind =] lemma clampFin_coe {N : ℕ} [NeZero N] (i : Fin N) :
    clampFin N (i : ℤ) = i := by
  rw [clampFin_def]
  have hi0 : ¬ ((i : ℤ) < 0) := by omega
  have hiN : (i : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr i.2
  rw [dite_eq_right hi0, dite_eq_left hiN]
  ext; simp
lemma clampFin_of_neg {N : ℕ} [NeZero N] {j : ℤ} (hj : j < 0) : clampFin N j = 0 := by
  rw [clampFin_def, dite_eq_left hj]
lemma clampFin_of_ge {N : ℕ} [NeZero N] {j : ℤ} (hj : (N : ℤ) ≤ j) :
    clampFin N j = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
  rw [clampFin_def, dite_eq_right (by omega), dite_eq_right (not_lt.mpr hj)]

/-- Zero-order extrapolation of a finite 2D grid `U : Fin Nx → Fin Ny → α` to `ℤ → ℤ → α`. -/
def extrapolateGrid2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {α : Type*}
    (U : Fin Nx → Fin Ny → α) (j k : ℤ) : α :=
  U (clampFin Nx j) (clampFin Ny k)
lemma extrapolateGrid2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {α : Type*}
    (U : Fin Nx → Fin Ny → α) (j k : ℤ) :
    extrapolateGrid2D U j k = U (clampFin Nx j) (clampFin Ny k) := rfl
@[simp, grind =] lemma extrapolateGrid2D_coe {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {α : Type*}
    (U : Fin Nx → Fin Ny → α) (i : Fin Nx) (m : Fin Ny) :
    extrapolateGrid2D U (i : ℤ) (m : ℤ) = U i m := by
  rw [extrapolateGrid2D_def, clampFin_coe, clampFin_coe]

/-- Finite-grid semi-discrete ideal MHD PCCU right-hand side with zero-order boundary
extrapolation. -/
def idealMHDPCCURHSExtrap (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (γ θ dx dy : ℝ)
    (U : Fin Nx → Fin Ny → Fin 10 → ℝ) (i : Fin Nx) (m : Fin Ny) : Fin 10 → ℝ :=
  idealMHDPCCURHS γ θ dx dy (extrapolateGrid2D U) (i : ℤ) (m : ℤ)
lemma idealMHDPCCURHSExtrap_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (γ θ dx dy : ℝ)
    (U : Fin Nx → Fin Ny → Fin 10 → ℝ) (i : Fin Nx) (m : Fin Ny) :
    idealMHDPCCURHSExtrap Nx Ny γ θ dx dy U i m =
      idealMHDPCCURHS γ θ dx dy (extrapolateGrid2D U) (i : ℤ) (m : ℤ) := rfl

/-- Finite-grid semi-discrete SWMHD PCCU right-hand side with zero-order boundary extrapolation. -/
def swmhdPCCURHSExtrap (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (g θ dx dy : ℝ)
    (U : Fin Nx → Fin Ny → Fin 7 → ℝ) (i : Fin Nx) (m : Fin Ny) : Fin 7 → ℝ :=
  swmhdPCCURHS g θ dx dy (extrapolateGrid2D U) (i : ℤ) (m : ℤ)
lemma swmhdPCCURHSExtrap_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (g θ dx dy : ℝ)
    (U : Fin Nx → Fin Ny → Fin 7 → ℝ) (i : Fin Nx) (m : Fin Ny) :
    swmhdPCCURHSExtrap Nx Ny g θ dx dy U i m =
      swmhdPCCURHS g θ dx dy (extrapolateGrid2D U) (i : ℤ) (m : ℤ) := rfl

/-- Semi-discrete local divergence-free vanishing of `idealMHDPCCURHSExtrap` whenever
$U_{i,m}^{(9)} + U_{i,m}^{(10)} = 0$ on `Fin Nx × Fin Ny`. -/
theorem idealMHDPCCURHSExtrap_eight_add_nine_eq_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (γ θ dx dy : ℝ) {U : Fin Nx → Fin Ny → Fin 10 → ℝ}
    (hU : ∀ i m, U i m 8 + U i m 9 = 0) (i : Fin Nx) (m : Fin Ny) :
    idealMHDPCCURHSExtrap Nx Ny γ θ dx dy U i m 8 +
      idealMHDPCCURHSExtrap Nx Ny γ θ dx dy U i m 9 = 0 := by
  rw [idealMHDPCCURHSExtrap_def]
  exact idealMHDPCCURHS_eight_add_nine_eq_zero γ θ dx dy
    (fun j k ↦ hU (clampFin Nx j) (clampFin Ny k)) (i : ℤ) (m : ℤ)

/-- `idealMHDPCCURHSExtrap` maps `idealMHDDivFreeSubmodule (Fin Nx) (Fin Ny)` into itself. -/
theorem idealMHDPCCURHSExtrap_mem_divFreeSubmodule {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (γ θ dx dy : ℝ) {U : Fin Nx → Fin Ny → Fin 10 → ℝ}
    (hU : U ∈ idealMHDDivFreeSubmodule (Fin Nx) (Fin Ny)) :
    idealMHDPCCURHSExtrap Nx Ny γ θ dx dy U ∈ idealMHDDivFreeSubmodule (Fin Nx) (Fin Ny) :=
  fun i m ↦ idealMHDPCCURHSExtrap_eight_add_nine_eq_zero γ θ dx dy hU i m

/-- Discrete-time SSP-RK3 local divergence-free preservation on `Fin Nx × Fin Ny` under
`idealMHDPCCURHSExtrap`: both $A^n_{i,m} + B^n_{i,m} = 0$ and the reconstructed discrete magnetic
divergence vanish for every step $n \in \mathbb{N}$ and cell $(i, m)$. -/
theorem idealMHD_extrap_iterate_shuOsherRK3Step_divFree {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (γ θ dx dy Δt : ℝ) {U₀ : Fin Nx → Fin Ny → Fin 10 → ℝ}
    (hU₀ : ∀ i m, U₀ i m 8 + U₀ i m 9 = 0) (n : ℕ) (i : Fin Nx) (m : Fin Ny) :
    let Un := (shuOsherRK3Step (idealMHDPCCURHSExtrap Nx Ny γ θ dx dy) Δt)^[n] U₀
    Un i m 8 + Un i m 9 = 0 ∧
      idealMHDSlopeX θ dx dy (idealMHDPrimGrid γ (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 4 +
        idealMHDSlopeY θ dx dy (idealMHDPrimGrid γ (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 5 =
          0 := by
  intro Un
  have hmem : Un ∈ idealMHDDivFreeSubmodule (Fin Nx) (Fin Ny) :=
    iterate_shuOsherRK3Step_mem_submodule
      (fun _ hV ↦ idealMHDPCCURHSExtrap_mem_divFreeSubmodule γ θ dx dy hV) Δt hU₀ n
  exact ⟨hmem i m, idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero θ dx dy
    (by simpa [idealMHDPrimGrid_apply, extrapolateGrid2D_def] using hmem i m)⟩

/-- Semi-discrete local divergence-free vanishing of `swmhdPCCURHSExtrap` whenever
$A_{i,m} + B_{i,m} = 0$ on `Fin Nx × Fin Ny`. -/
theorem swmhdPCCURHSExtrap_five_add_six_eq_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (g θ dx dy : ℝ) {U : Fin Nx → Fin Ny → Fin 7 → ℝ}
    (hU : ∀ i m, U i m 5 + U i m 6 = 0) (i : Fin Nx) (m : Fin Ny) :
    swmhdPCCURHSExtrap Nx Ny g θ dx dy U i m 5 +
      swmhdPCCURHSExtrap Nx Ny g θ dx dy U i m 6 = 0 := by
  rw [swmhdPCCURHSExtrap_def]
  exact swmhdPCCURHS_five_add_six_eq_zero g θ dx dy
    (fun j k ↦ hU (clampFin Nx j) (clampFin Ny k)) (i : ℤ) (m : ℤ)

/-- `swmhdPCCURHSExtrap` maps `swmhdDivFreeSubmodule (Fin Nx) (Fin Ny)` into itself. -/
theorem swmhdPCCURHSExtrap_mem_divFreeSubmodule {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (g θ dx dy : ℝ) {U : Fin Nx → Fin Ny → Fin 7 → ℝ}
    (hU : U ∈ swmhdDivFreeSubmodule (Fin Nx) (Fin Ny)) :
    swmhdPCCURHSExtrap Nx Ny g θ dx dy U ∈ swmhdDivFreeSubmodule (Fin Nx) (Fin Ny) :=
  fun i m ↦ swmhdPCCURHSExtrap_five_add_six_eq_zero g θ dx dy hU i m

/-- Discrete-time SSP-RK3 local divergence-free preservation on `Fin Nx × Fin Ny` under
`swmhdPCCURHSExtrap`: both $A^n_{i,m} + B^n_{i,m} = 0$ and the reconstructed discrete magnetic
divergence vanish for every step $n \in \mathbb{N}$ and cell $(i, m)$. -/
theorem swmhd_extrap_iterate_shuOsherRK3Step_divFree {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (g θ dx dy Δt : ℝ) {U₀ : Fin Nx → Fin Ny → Fin 7 → ℝ}
    (hU₀ : ∀ i m, U₀ i m 5 + U₀ i m 6 = 0) (n : ℕ) (i : Fin Nx) (m : Fin Ny) :
    let Un := (shuOsherRK3Step (swmhdPCCURHSExtrap Nx Ny g θ dx dy) Δt)^[n] U₀
    Un i m 5 + Un i m 6 = 0 ∧
      swmhdSlopeX θ dx dy (swmhdPrimGrid (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 3 +
        swmhdSlopeY θ dx dy (swmhdPrimGrid (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 4 = 0 := by
  intro Un
  have hmem : Un ∈ swmhdDivFreeSubmodule (Fin Nx) (Fin Ny) :=
    iterate_shuOsherRK3Step_mem_submodule
      (fun _ hV ↦ swmhdPCCURHSExtrap_mem_divFreeSubmodule g θ dx dy hV) Δt hU₀ n
  exact ⟨hmem i m, swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero θ dx dy
    (by simpa [swmhdPrimGrid_apply, extrapolateGrid2D_def] using hmem i m)⟩

end Extrapolation

end Papers.arxiv_2212_02682
