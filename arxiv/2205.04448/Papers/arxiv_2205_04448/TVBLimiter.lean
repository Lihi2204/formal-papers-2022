/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04448.DiscretePoissonAndFlux

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Total-Variation-Bounded and Total-Energy-Conserving Slope Limiter

This module formalizes §3.6 (including Remark 3.7) and a §4.3 explosion-inspired shock witness from
Weijie Zhang, Yulong Xing, and Eirik Endeve, *Energy conserving and well-balanced discontinuous
Galerkin methods for the Euler–Poisson equations in spherical symmetry*, `arXiv:2205.04448`
(staged 2022-05-09 snapshot; `mnras_body.tex`, ll. 886–978,
1192–1200):
1. **Cell moments, midpoints, and unweighted vs. $r^2$-weighted averages (`eq:tvd0`)**: closed-form
   evaluation, strict positivity, linearity, constant reproduction, and exact $r^2$-moment recovery.
2. **Slopes, Cockburn–Shu TVB minmod (`eq:tvd0.5`), and linear reconstruction (`eq:tvd1`)**: broken
   degree preservation, exact slope recovery, cellwise $r^2$-average conservation, and global mass
   conservation.
3. **TEC energy shift (`eq:tvd2`) and well-balanced TVB+TEC limiter (Remark 3.7)**: broken-space
   closure, exact hydrostatic equilibrium invariance ($\boldsymbol{u}_h =
   \boldsymbol{u}_h^e$), and exact cellwise and global mass, momentum, and total energy
   conservation.
4. **Explosion shock witness (`exam_explosion`)**: physically admissible $N = 2$, $k = 1$ state on
   $[0, 2]$ demonstrating genuine slope limiting alongside exact mass and total energy conservation.

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* **Moments and averages**: `cellRSqMoment`, `cellRSqMoment_eq`, `cellRSqMoment_pos`,
  `cellRSqMoment_pos_of_zero_le`, `cellMidpoint`, `cellMidpoint_mem_meshOpenCell`,
  `cellMidpoint_succ_sub`, `cellMidpoint_succ_sub_pos`, `scalarStdAvg`, `cellStdAvg`,
  `scalarRSqAvg`, `cellRSqAvg`, `integral_eval_mul_r_sq_eq_scalarRSqAvg`,
  `integral_eval_mul_r_sq_eq_cellRSqAvg`.
* **Slopes and TVB limiter**: `cellTraceSlope`, `cellForwardSlope`, `cellBackwardSlope`, `minmod3`,
  `tvbMinmod`, `pochikBeta`, `tvbLimitedSlope`, `IsTroubledCell`, `not_isTroubledCell_zero`,
  `linearReconstructPoly`, `linearReconstructPoly_mem_degreeLE_one`, `deriv_linearReconstructPoly`,
  `traceSlope_linearReconstructPoly`, `integral_linearReconstructPoly_scalarRSqAvg_mul_r_sq`,
  `tvbLimitWithIndicator`, `tvbLimit`, `isVectorBrokenPoly_tvbLimitWithIndicator`,
  `integral_tvbLimitWithIndicator_mul_r_sq`, `cellRSqAvg_tvbLimitWithIndicator`,
  `global_mass_tvbLimitWithIndicator`.
* **TEC correction and WB+TVB+TEC limiter**: `cellTotalEnergy`, `globalTotalEnergy`,
  `globalTotalEnergy_eq_integral`, `tecEnergyShift`, `tecCorrectEnergy`, `tecEnergyShift_self`,
  `tecCorrectEnergy_self`, `cellTotalEnergy_tecCorrectEnergy`, `globalTotalEnergy_tecCorrectEnergy`,
  `wbTvbTecLimit`, `tvbTecLimit`, `isVectorBrokenPoly_wbTvbTecLimit`, `wbTvbTecLimit_eq_of_eq`,
  `wbTvbTecLimit_self`, `integral_wbTvbTecLimit_zero_mul_r_sq`,
  `integral_wbTvbTecLimit_one_mul_r_sq`, `global_mass_wbTvbTecLimit`,
  `global_momentum_wbTvbTecLimit`, `cellTotalEnergy_wbTvbTecLimit`,
  `globalTotalEnergy_wbTvbTecLimit`, `integral_totalEnergy_wbTvbTecLimit`.
* **Explosion shock witness**: `explosionMesh`, `explosionShockState`,
  `isPhysicalEulerState_explosionShockState`, `isTroubledCell_explosionShockState`,
  `explosion_shock_wbTvbTecLimit_properties`.

## Source correspondence

* Section 3.6 (`eq:tvd0`, ll. 892–907): `cellRSqMoment`, `cellMidpoint`, `scalarStdAvg`,
  `cellStdAvg`, `scalarRSqAvg`, `cellRSqAvg`.
* Section 3.6 (`eq:tvd0.5`, `eq:tvd1`, ll. 902–922): `cellTraceSlope`, `cellForwardSlope`,
  `cellBackwardSlope`, `minmod3`, `tvbMinmod`, `pochikBeta`, `tvbLimitedSlope`, `IsTroubledCell`,
  `linearReconstructPoly`, `tvbLimitWithIndicator`, `tvbLimit`,
  `integral_tvbLimitWithIndicator_mul_r_sq`, `global_mass_tvbLimitWithIndicator`.
* Section 3.6 (`eq:tvd2` and Remark 3.7, ll. 955–977): `cellTotalEnergy`, `globalTotalEnergy`,
  `tecEnergyShift`, `tecCorrectEnergy`, `cellTotalEnergy_tecCorrectEnergy`, `wbTvbTecLimit`,
  `tvbTecLimit`, `wbTvbTecLimit_eq_of_eq`, `cellTotalEnergy_wbTvbTecLimit`,
  `globalTotalEnergy_wbTvbTecLimit`.
* Section 4.3 (`exam_explosion`, ll. 1192–1200): `explosionMesh`, `explosionShockState`,
  `explosion_shock_wbTvbTecLimit_properties`.

## Formalization Notes

* In `eq:tvd2` (l. 957), `\phi_h` is printed in `\rho_h\phi_h - \tilde{\rho}_h\tilde{\Phi}_h` for
  `\Phi_h` (l. 960); both potentials are formalized uniformly via `discretePotential`.
* In l. 959, `\int_{K_j}(E_h + \frac{1}{2}\rho_h\Phi_h)\,\mathrm{d}r` omits the spherical factor
  `r^2` present in `eq:total-energy`, `eq:total-energy-ef`, and `eq:tvd2`; `cellTotalEnergy`
  includes `r^2`.
* Step 4 of the summary (l. 972) conflates pre-step vs. pre-limiting density and potential in
  `E_h^{n+1}`; `eq:tvd2` (ll. 957–960) and Remark 3.7 (ll. 975–977) define the a posteriori map
  `(\rho_h, m_h, E_h)^T \mapsto (\tilde{\rho}_h, \tilde{m}_h, \tilde{\tilde{E}}_h)^T` formalized as
  `wbTvbTecLimit` and `tvbTecLimit`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

/-! ### Private polynomial, vector, and integrability helpers -/

private lemma poly_eval_cont (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

private lemma poly_eval_intervalIntegrable (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ p.eval r) volume a b :=
  (poly_eval_cont p).intervalIntegrable a b

private lemma poly_eval_mul_r_sq_intervalIntegrable (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ p.eval r * r ^ 2) volume a b :=
  ((poly_eval_cont p).mul (continuous_pow 2)).intervalIntegrable a b

private lemma intervalIntegrable_evalBrokenPoly_mul_global {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (v : Fin N → ℝ[X]) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (x 0) (x (Fin.last N)))) :
    IntervalIntegrable (fun r ↦ evalBrokenPoly x v r * g r) volume (x 0) (x (Fin.last N)) := by
  suffices ∀ m : Fin (N + 1),
      IntervalIntegrable (fun r ↦ evalBrokenPoly x v r * g r) volume (x 0) (x m) from
    this (Fin.last N)
  intro m; induction m using Fin.induction with
  | zero => exact IntervalIntegrable.refl
  | succ j ih =>
    have hg_cell : ContinuousOn g (meshCell x j) := by
      rw [meshCell_apply]
      exact hg.mono (Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)))
    exact ih.trans (intervalIntegrable_evalBrokenPoly_mul hx v hg_cell)

private lemma reflectEulerState_zero_vec : reflectEulerState 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-! ### §3.6 Cell moments, midpoints, and unweighted vs. `r^2`-weighted cell averages -/

section CellMomentsAndAverages

variable {N : ℕ}

/-- Spherical radial volume weight moment $\int_{x_j}^{x_{j+1}} r^2\,\mathrm{d}r$ on cell $K_j$. -/
noncomputable def cellRSqMoment (x : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  ∫ r in x j.castSucc..x j.succ, r ^ 2
lemma cellRSqMoment_def (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellRSqMoment x j = ∫ r in x j.castSucc..x j.succ, r ^ 2 := rfl

/-- Closed-form evaluation $\int_{x_j}^{x_{j+1}} r^2\,\mathrm{d}r = (x_{j+1}^3 - x_j^3) / 3$. -/
theorem cellRSqMoment_eq (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellRSqMoment x j = ((x j.succ) ^ 3 - (x j.castSucc) ^ 3) / 3 := by
  rw [cellRSqMoment_def]
  have hderiv : ∀ r ∈ Set.uIcc (x j.castSucc) (x j.succ),
      HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (r ^ 2) r := fun r _ ↦ by
    convert (hasDerivAt_pow 3 r).div_const (3 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable _ _)]; ring

/-- Strict positivity of `cellRSqMoment x j` on an interval mesh whenever $0 \le x_j$. -/
theorem cellRSqMoment_pos {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {j : Fin N}
    (hj : 0 ≤ x j.castSucc) : 0 < cellRSqMoment x j := by
  rw [cellRSqMoment_eq]
  have hlt := hx.lt_succ j
  have hfac : (x j.succ) ^ 3 - (x j.castSucc) ^ 3 =
      (x j.succ - x j.castSucc) *
        ((x j.succ) ^ 2 + x j.succ * x j.castSucc + (x j.castSucc) ^ 2) := by ring
  have hpos_num : 0 < (x j.succ) ^ 3 - (x j.castSucc) ^ 3 := by
    rw [hfac]; exact mul_pos (sub_pos.mpr hlt) (by nlinarith)
  linarith

/-- Strict positivity of `cellRSqMoment x j` for every cell $j$ when $0 \le x_0$. -/
theorem cellRSqMoment_pos_of_zero_le {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0)
    (j : Fin N) : 0 < cellRSqMoment x j :=
  cellRSqMoment_pos hx (hx0.trans (hx.monotone (Fin.zero_le j.castSucc)))

/-- Midpoint $r_j = (x_{j+1} + x_j) / 2$ of the $j$-th radial mesh cell $K_j$. -/
noncomputable def cellMidpoint (x : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  (x j.succ + x j.castSucc) / 2
lemma cellMidpoint_def (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellMidpoint x j = (x j.succ + x j.castSucc) / 2 := rfl

/-- On an interval mesh, every cell midpoint $r_j$ lies in the open cell $(x_j, x_{j+1})$. -/
theorem cellMidpoint_mem_meshOpenCell {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (j : Fin N) :
    cellMidpoint x j ∈ meshOpenCell x j := by
  rw [meshOpenCell_apply, Set.mem_Ioo, cellMidpoint_def]
  have hlt := hx.lt_succ j; exact ⟨by linarith, by linarith⟩

/-- On an interval mesh, every cell midpoint $r_j$ lies in the closed cell $[x_j, x_{j+1}]$. -/
theorem cellMidpoint_mem_meshCell {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (j : Fin N) :
    cellMidpoint x j ∈ meshCell x j := by
  have hm := cellMidpoint_mem_meshOpenCell hx j
  rw [meshCell_apply]; rw [meshOpenCell_apply] at hm; exact Ioo_subset_Icc_self hm

/-- Distance between adjacent cell midpoints: $r_{j+1} - r_j = (\Delta r_{j+1} + \Delta r_j) / 2$.
-/
theorem cellMidpoint_succ_sub (x : Fin (N + 1) → ℝ) (j : ℕ) (hj : j + 1 < N) :
    cellMidpoint x ⟨j + 1, hj⟩ - cellMidpoint x ⟨j, Nat.lt_of_succ_lt hj⟩ =
      (meshStep x ⟨j + 1, hj⟩ + meshStep x ⟨j, Nat.lt_of_succ_lt hj⟩) / 2 := by
  have hshare : (⟨j + 1, hj⟩ : Fin N).castSucc = (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin N).succ :=
    Fin.ext rfl
  simp only [cellMidpoint_def, meshStep_apply, hshare]; ring

/-- Adjacent cell midpoints are strictly increasing on an interval mesh: $0 < r_{j+1} - r_j$. -/
theorem cellMidpoint_succ_sub_pos {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (j : ℕ)
    (hj : j + 1 < N) :
    0 < cellMidpoint x ⟨j + 1, hj⟩ - cellMidpoint x ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rw [cellMidpoint_succ_sub]
  linarith [hx.meshStep_pos ⟨j + 1, hj⟩, hx.meshStep_pos ⟨j, Nat.lt_of_succ_lt hj⟩]

/-- Unweighted scalar cell average $\bar{p}_j = (\int_{K_j} p(r)\,\mathrm{d}r) / \Delta r_j$. -/
noncomputable def scalarStdAvg (x : Fin (N + 1) → ℝ) (p : ℝ[X]) (j : Fin N) : ℝ :=
  (∫ r in x j.castSucc..x j.succ, p.eval r) / meshStep x j
lemma scalarStdAvg_def (x : Fin (N + 1) → ℝ) (p : ℝ[X]) (j : Fin N) :
    scalarStdAvg x p j = (∫ r in x j.castSucc..x j.succ, p.eval r) / meshStep x j := rfl

/-- Unweighted conservative state cell average $\bar{\boldsymbol{u}}_j \in \mathbb{R}^3$. -/
noncomputable def cellStdAvg (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    Fin 3 → ℝ := fun i ↦ scalarStdAvg x (uh i j) j
lemma cellStdAvg_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellStdAvg x uh j = fun i ↦ scalarStdAvg x (uh i j) j := rfl
@[simp, grind =] lemma cellStdAvg_apply (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) (i : Fin 3) : cellStdAvg x uh j i = scalarStdAvg x (uh i j) j := rfl

/-- Spherically $r^2$-weighted scalar cell average
$\tilde{p}_j = (\int_{K_j} p(r)\,r^2\,\mathrm{d}r) / (\int_{K_j} r^2\,\mathrm{d}r)$. -/
noncomputable def scalarRSqAvg (x : Fin (N + 1) → ℝ) (p : ℝ[X]) (j : Fin N) : ℝ :=
  (∫ r in x j.castSucc..x j.succ, p.eval r * r ^ 2) / cellRSqMoment x j
lemma scalarRSqAvg_def (x : Fin (N + 1) → ℝ) (p : ℝ[X]) (j : Fin N) :
    scalarRSqAvg x p j = (∫ r in x j.castSucc..x j.succ, p.eval r * r ^ 2) / cellRSqMoment x j :=
  rfl

/-- Spherically $r^2$-weighted conservative state cell average
$\tilde{\boldsymbol{u}}_j \in \mathbb{R}^3$. -/
noncomputable def cellRSqAvg (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    Fin 3 → ℝ := fun i ↦ scalarRSqAvg x (uh i j) j
lemma cellRSqAvg_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellRSqAvg x uh j = fun i ↦ scalarRSqAvg x (uh i j) j := rfl
@[simp, grind =] lemma cellRSqAvg_apply (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) (i : Fin 3) : cellRSqAvg x uh j i = scalarRSqAvg x (uh i j) j := rfl

@[simp, grind =] theorem scalarStdAvg_zero (x : Fin (N + 1) → ℝ) (j : Fin N) :
    scalarStdAvg x 0 j = 0 := by simp [scalarStdAvg_def]
@[simp, grind =] theorem cellStdAvg_zero (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellStdAvg x 0 j = 0 := by ext i; simp
@[simp, grind =] theorem scalarRSqAvg_zero (x : Fin (N + 1) → ℝ) (j : Fin N) :
    scalarRSqAvg x 0 j = 0 := by simp [scalarRSqAvg_def]
@[simp, grind =] theorem cellRSqAvg_zero (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellRSqAvg x 0 j = 0 := by ext i; simp

/-- Additivity of the unweighted scalar cell average `scalarStdAvg`. -/
theorem scalarStdAvg_add (x : Fin (N + 1) → ℝ) (p q : ℝ[X]) (j : Fin N) :
    scalarStdAvg x (p + q) j = scalarStdAvg x p j + scalarStdAvg x q j := by
  simp only [scalarStdAvg_def, Polynomial.eval_add]
  rw [intervalIntegral.integral_add (poly_eval_intervalIntegrable p _ _)
    (poly_eval_intervalIntegrable q _ _), add_div]
/-- Homogeneity of the unweighted scalar cell average `scalarStdAvg`. -/
theorem scalarStdAvg_smul (x : Fin (N + 1) → ℝ) (c : ℝ) (p : ℝ[X]) (j : Fin N) :
    scalarStdAvg x (c • p) j = c * scalarStdAvg x p j := by
  simp only [scalarStdAvg_def, Polynomial.eval_smul, smul_eq_mul,
    intervalIntegral.integral_const_mul, mul_div_assoc]
/-- Subtraction linearity of `scalarStdAvg`. -/
theorem scalarStdAvg_sub (x : Fin (N + 1) → ℝ) (p q : ℝ[X]) (j : Fin N) :
    scalarStdAvg x (p - q) j = scalarStdAvg x p j - scalarStdAvg x q j := by
  rw [sub_eq_add_neg, scalarStdAvg_add, show -q = (-1 : ℝ) • q by simp, scalarStdAvg_smul]; ring

/-- Additivity of the unweighted vector cell average `cellStdAvg`. -/
theorem cellStdAvg_add (x : Fin (N + 1) → ℝ) (uh vh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellStdAvg x (uh + vh) j = cellStdAvg x uh j + cellStdAvg x vh j :=
  funext fun i ↦ scalarStdAvg_add x (uh i j) (vh i j) j
/-- Scalar multiplication linearity of `cellStdAvg`. -/
theorem cellStdAvg_smul (x : Fin (N + 1) → ℝ) (c : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellStdAvg x (c • uh) j = c • cellStdAvg x uh j :=
  funext fun i ↦ scalarStdAvg_smul x c (uh i j) j
/-- Subtraction linearity of `cellStdAvg`. -/
theorem cellStdAvg_sub (x : Fin (N + 1) → ℝ) (uh vh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellStdAvg x (uh - vh) j = cellStdAvg x uh j - cellStdAvg x vh j :=
  funext fun i ↦ scalarStdAvg_sub x (uh i j) (vh i j) j

/-- Additivity of the $r^2$-weighted scalar cell average `scalarRSqAvg`. -/
theorem scalarRSqAvg_add (x : Fin (N + 1) → ℝ) (p q : ℝ[X]) (j : Fin N) :
    scalarRSqAvg x (p + q) j = scalarRSqAvg x p j + scalarRSqAvg x q j := by
  have hcongr : (∫ r in x j.castSucc..x j.succ, (p + q).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (p.eval r * r ^ 2 + q.eval r * r ^ 2) :=
    intervalIntegral.integral_congr fun r _ ↦ by simp only [Polynomial.eval_add]; ring
  rw [scalarRSqAvg_def, scalarRSqAvg_def, scalarRSqAvg_def, hcongr,
    intervalIntegral.integral_add (poly_eval_mul_r_sq_intervalIntegrable p _ _)
      (poly_eval_mul_r_sq_intervalIntegrable q _ _), add_div]
/-- Homogeneity of the $r^2$-weighted scalar cell average `scalarRSqAvg`. -/
theorem scalarRSqAvg_smul (x : Fin (N + 1) → ℝ) (c : ℝ) (p : ℝ[X]) (j : Fin N) :
    scalarRSqAvg x (c • p) j = c * scalarRSqAvg x p j := by
  have hcongr : (∫ r in x j.castSucc..x j.succ, (c • p).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, c * (p.eval r * r ^ 2) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      simp only [Polynomial.eval_smul, smul_eq_mul]; ring
  rw [scalarRSqAvg_def, scalarRSqAvg_def, hcongr, intervalIntegral.integral_const_mul,
    mul_div_assoc]
/-- Subtraction linearity of `scalarRSqAvg`. -/
theorem scalarRSqAvg_sub (x : Fin (N + 1) → ℝ) (p q : ℝ[X]) (j : Fin N) :
    scalarRSqAvg x (p - q) j = scalarRSqAvg x p j - scalarRSqAvg x q j := by
  rw [sub_eq_add_neg, scalarRSqAvg_add, show -q = (-1 : ℝ) • q by simp, scalarRSqAvg_smul]; ring

/-- Additivity of the $r^2$-weighted vector cell average `cellRSqAvg`. -/
theorem cellRSqAvg_add (x : Fin (N + 1) → ℝ) (uh vh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellRSqAvg x (uh + vh) j = cellRSqAvg x uh j + cellRSqAvg x vh j :=
  funext fun i ↦ scalarRSqAvg_add x (uh i j) (vh i j) j
/-- Scalar multiplication linearity of `cellRSqAvg`. -/
theorem cellRSqAvg_smul (x : Fin (N + 1) → ℝ) (c : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellRSqAvg x (c • uh) j = c • cellRSqAvg x uh j :=
  funext fun i ↦ scalarRSqAvg_smul x c (uh i j) j
/-- Subtraction linearity of `cellRSqAvg`. -/
theorem cellRSqAvg_sub (x : Fin (N + 1) → ℝ) (uh vh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellRSqAvg x (uh - vh) j = cellRSqAvg x uh j - cellRSqAvg x vh j :=
  funext fun i ↦ scalarRSqAvg_sub x (uh i j) (vh i j) j

/-- Unweighted cell average of `Polynomial.C c` on an interval mesh equals `c`. -/
theorem scalarStdAvg_C {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (c : ℝ) (j : Fin N) :
    scalarStdAvg x (Polynomial.C c) j = c := by
  rw [scalarStdAvg_def]; simp only [Polynomial.eval_C, intervalIntegral.integral_const,
    smul_eq_mul, ← meshStep_apply, mul_div_cancel_left₀ c (hx.meshStep_pos j).ne']
/-- Unweighted vector cell average of a cellwise constant state reproduces the constant vector. -/
theorem cellStdAvg_const {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (c : Fin 3 → ℝ)
    (j : Fin N) : cellStdAvg x (fun i _ ↦ Polynomial.C (c i)) j = c :=
  funext fun i ↦ scalarStdAvg_C hx (c i) j
/-- Spherically $r^2$-weighted cell average of `Polynomial.C c` when $0 \le x_0$. -/
theorem scalarRSqAvg_C {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (c : ℝ)
    (j : Fin N) : scalarRSqAvg x (Polynomial.C c) j = c := by
  rw [scalarRSqAvg_def]; simp only [Polynomial.eval_C, intervalIntegral.integral_const_mul,
    ← cellRSqMoment_def, mul_div_cancel_right₀ c (cellRSqMoment_pos_of_zero_le hx hx0 j).ne']
/-- Spherically $r^2$-weighted vector cell average of a constant state reproduces the constant. -/
theorem cellRSqAvg_const {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0)
    (c : Fin 3 → ℝ) (j : Fin N) : cellRSqAvg x (fun i _ ↦ Polynomial.C (c i)) j = c :=
  funext fun i ↦ scalarRSqAvg_C hx hx0 (c i) j

/-- Fundamental scalar $r^2$-moment identity when $0 \le x_0$. -/
theorem integral_eval_mul_r_sq_eq_scalarRSqAvg {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (hx0 : 0 ≤ x 0) (p : ℝ[X]) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ, p.eval r * r ^ 2) =
      scalarRSqAvg x p j * cellRSqMoment x j := by
  rw [scalarRSqAvg_def, div_mul_cancel₀ _ (cellRSqMoment_pos_of_zero_le hx hx0 j).ne']
/-- Fundamental componentwise $r^2$-moment identity for conservative DG states. -/
theorem integral_eval_mul_r_sq_eq_cellRSqAvg {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (hx0 : 0 ≤ x 0) (uh : Fin 3 → Fin N → ℝ[X]) (i : Fin 3) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ, (uh i j).eval r * r ^ 2) =
      cellRSqAvg x uh j i * cellRSqMoment x j :=
  integral_eval_mul_r_sq_eq_scalarRSqAvg hx hx0 (uh i j) j

end CellMomentsAndAverages

/-! ### §3.6 Slopes, Cockburn–Shu TVB minmod, and `r^2`-conserving linear reconstruction -/

section SlopesAndTVBLimiter

variable {N : ℕ}

/-- Interior cell trace slope
$\Delta \boldsymbol{u}_j = (\boldsymbol{u}_{h,j+1/2}^- - \boldsymbol{u}_{h,j-1/2}^+) / \Delta r_j$.
-/
noncomputable def cellTraceSlope (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    Fin 3 → ℝ := fun i ↦ (cellRightTrace x (uh i) j - cellLeftTrace x (uh i) j) / meshStep x j
lemma cellTraceSlope_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellTraceSlope x uh j =
      fun i ↦ (cellRightTrace x (uh i) j - cellLeftTrace x (uh i) j) / meshStep x j := rfl
@[simp, grind =] lemma cellTraceSlope_apply (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) (i : Fin 3) : cellTraceSlope x uh j i =
      (cellRightTrace x (uh i) j - cellLeftTrace x (uh i) j) / meshStep x j := rfl

/-- Forward finite-difference slope $\Delta \boldsymbol{u}_j^F$ between cell $j$ and cell $j + 1$,
using a reflecting (`reflOuter = true`) or transmissive (`reflOuter = false`) ghost cell at the
outer boundary $j + 1 = N$. -/
noncomputable def cellForwardSlope (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) : Fin 3 → ℝ :=
  if h : j.val + 1 < N then
    fun i ↦ (cellStdAvg x uh ⟨j.val + 1, h⟩ i - cellStdAvg x uh j i) /
      (cellMidpoint x ⟨j.val + 1, h⟩ - cellMidpoint x j)
  else
    let uGhost := if reflOuter then reflectEulerState (cellStdAvg x uh j) else cellStdAvg x uh j
    fun i ↦ (uGhost i - cellStdAvg x uh j i) / (2 * x j.succ - cellMidpoint x j - cellMidpoint x j)
lemma cellForwardSlope_def (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellForwardSlope reflOuter x uh j =
      if h : j.val + 1 < N then
        fun i ↦ (cellStdAvg x uh ⟨j.val + 1, h⟩ i - cellStdAvg x uh j i) /
          (cellMidpoint x ⟨j.val + 1, h⟩ - cellMidpoint x j)
      else
        let uGhost :=
          if reflOuter then reflectEulerState (cellStdAvg x uh j) else cellStdAvg x uh j
        fun i ↦ (uGhost i - cellStdAvg x uh j i) /
          (2 * x j.succ - cellMidpoint x j - cellMidpoint x j) := rfl

/-- Backward finite-difference slope $\Delta \boldsymbol{u}_j^B$ between cell $j - 1$ and cell $j$,
using a reflecting ghost cell across the inner boundary $x_0$ when $j = 0$. -/
noncomputable def cellBackwardSlope (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) : Fin 3 → ℝ :=
  if 0 < j.val then
    let jPrev : Fin N := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    fun i ↦ (cellStdAvg x uh j i - cellStdAvg x uh jPrev i) /
      (cellMidpoint x j - cellMidpoint x jPrev)
  else
    fun i ↦ (cellStdAvg x uh j i - reflectEulerState (cellStdAvg x uh j) i) /
      (cellMidpoint x j - (2 * x j.castSucc - cellMidpoint x j))
lemma cellBackwardSlope_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellBackwardSlope x uh j =
      if 0 < j.val then
        let jPrev : Fin N := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        fun i ↦ (cellStdAvg x uh j i - cellStdAvg x uh jPrev i) /
          (cellMidpoint x j - cellMidpoint x jPrev)
      else
        fun i ↦ (cellStdAvg x uh j i - reflectEulerState (cellStdAvg x uh j) i) /
          (cellMidpoint x j - (2 * x j.castSucc - cellMidpoint x j)) := rfl

/-- Evaluation of `cellForwardSlope` on interior cells $j + 1 < N$. -/
theorem cellForwardSlope_of_lt (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N} (h : j.val + 1 < N) (i : Fin 3) :
    cellForwardSlope reflOuter x uh j i =
      (cellStdAvg x uh ⟨j.val + 1, h⟩ i - cellStdAvg x uh j i) /
        (cellMidpoint x ⟨j.val + 1, h⟩ - cellMidpoint x j) := by simp [cellForwardSlope_def, h]

/-- Evaluation of `cellForwardSlope` at the outer boundary cell $j + 1 = N$. -/
theorem cellForwardSlope_of_last (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N} (h : j.val + 1 = N) (i : Fin 3) :
    cellForwardSlope reflOuter x uh j i =
      ((if reflOuter then reflectEulerState (cellStdAvg x uh j) else cellStdAvg x uh j) i -
        cellStdAvg x uh j i) / meshStep x j := by
  have hnot : ¬ (j.val + 1 < N) := by omega
  have hstep : 2 * x j.succ - cellMidpoint x j - cellMidpoint x j = meshStep x j := by
    rw [cellMidpoint_def, meshStep_apply]; ring
  simp [cellForwardSlope_def, hnot, hstep]

/-- Evaluation of `cellBackwardSlope` on non-initial cells $0 < j$. -/
theorem cellBackwardSlope_of_pos (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N}
    (h : 0 < j.val) (i : Fin 3) :
    cellBackwardSlope x uh j i =
      (cellStdAvg x uh j i -
        cellStdAvg x uh ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ i) /
        (cellMidpoint x j -
          cellMidpoint x ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) := by
  simp [cellBackwardSlope_def, h]

/-- Evaluation of `cellBackwardSlope` at the innermost cell $j = 0$. -/
theorem cellBackwardSlope_of_zero (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N}
    (h : j.val = 0) (i : Fin 3) :
    cellBackwardSlope x uh j i =
      (cellStdAvg x uh j i - reflectEulerState (cellStdAvg x uh j) i) / meshStep x j := by
  have hnot : ¬ (0 < j.val) := by omega
  have hstep : cellMidpoint x j - (2 * x j.castSucc - cellMidpoint x j) = meshStep x j := by
    rw [cellMidpoint_def, meshStep_apply]; ring
  simp [cellBackwardSlope_def, hnot, hstep]

@[simp, grind =] theorem cellTraceSlope_zero (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellTraceSlope x 0 j = 0 := by ext i; simp
@[simp, grind =] theorem cellForwardSlope_zero (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (j : Fin N) : cellForwardSlope reflOuter x 0 j = 0 := by
  rw [cellForwardSlope_def]; split_ifs <;> ext i <;> simp [reflectEulerState_zero_vec]
@[simp, grind =] theorem cellBackwardSlope_zero (x : Fin (N + 1) → ℝ) (j : Fin N) :
    cellBackwardSlope x 0 j = 0 := by
  rw [cellBackwardSlope_def]; split_ifs <;> ext i <;> simp [reflectEulerState_zero_vec]

/-- Three-argument `minmod` limiter returning the smallest-magnitude input when all three arguments
share a strict sign, and $0$ otherwise. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
  else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
  else 0
lemma minmod3_def (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := rfl

/-- Cockburn–Shu's TVB modified `minmod` function: returns $a$ unchanged when $|a| \le M \Delta r^2$
and applies `minmod3 a b c` otherwise. -/
noncomputable def tvbMinmod (M Δr a b c : ℝ) : ℝ :=
  if |a| ≤ M * Δr ^ 2 then a else minmod3 a b c
lemma tvbMinmod_def (M Δr a b c : ℝ) :
    tvbMinmod M Δr a b c = if |a| ≤ M * Δr ^ 2 then a else minmod3 a b c := rfl

@[simp, grind =] theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by simp [minmod3_def]
@[simp, grind =] theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by simp [minmod3_def]
@[simp, grind =] theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by simp [minmod3_def]
@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  rw [minmod3_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [not_lt.mpr ha.le, ha]
  · simp
  · simp [ha]
@[simp, grind =] theorem tvbMinmod_zero_left (M Δr b c : ℝ) : tvbMinmod M Δr 0 b c = 0 := by
  rw [tvbMinmod_def]; split_ifs <;> simp

/-- Contraction bound $|\mathrm{minmod}_3(a, b, c)| \le \min(|a|, \min(|b|, |c|))$. -/
theorem abs_minmod3_le_min (a b c : ℝ) : |minmod3 a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmod3_def]
  split_ifs with hp hn
  · rcases hp with ⟨ha, hb, hc⟩
    rw [abs_of_pos (lt_min ha (lt_min hb hc)), abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
  · rcases hn with ⟨ha, hb, hc⟩
    rw [abs_of_neg (max_lt ha (max_lt hb hc)), abs_of_neg ha, abs_of_neg hb, abs_of_neg hc,
      ← min_neg_neg, ← min_neg_neg]
  · simp

/-- Contraction bound $|\mathrm{minmod}_3(a, b, c)| \le |a|$. -/
theorem abs_minmod3_le_left (a b c : ℝ) : |minmod3 a b c| ≤ |a| :=
  (abs_minmod3_le_min a b c).trans (min_le_left _ _)
/-- Contraction bound $|\mathrm{minmod}_3(a, b, c)| \le |b|$. -/
theorem abs_minmod3_le_mid (a b c : ℝ) : |minmod3 a b c| ≤ |b| :=
  (abs_minmod3_le_min a b c).trans ((min_le_right _ _).trans (min_le_left _ _))
/-- Contraction bound $|\mathrm{minmod}_3(a, b, c)| \le |c|$. -/
theorem abs_minmod3_le_right (a b c : ℝ) : |minmod3 a b c| ≤ |c| :=
  (abs_minmod3_le_min a b c).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Odd symmetry $\mathrm{minmod}_3(-a, -b, -c) = -\mathrm{minmod}_3(a, b, c)$. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  rw [minmod3_def, minmod3_def]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · rcases hp with ⟨ha, hb, hc⟩
    have hnp : ¬ (0 < -a ∧ 0 < -b ∧ 0 < -c) := fun h ↦ by linarith [h.1]
    have hnn : -a < 0 ∧ -b < 0 ∧ -c < 0 := ⟨by linarith, by linarith, by linarith⟩
    rw [ite_eq_right hnp, ite_eq_left hnn, ite_eq_left ⟨ha, hb, hc⟩, max_neg_neg, max_neg_neg]
  · by_cases hn : a < 0 ∧ b < 0 ∧ c < 0
    · rcases hn with ⟨ha, hb, hc⟩
      have hpp : 0 < -a ∧ 0 < -b ∧ 0 < -c := ⟨by linarith, by linarith, by linarith⟩
      rw [ite_eq_left hpp, ite_eq_right hp, ite_eq_left ⟨ha, hb, hc⟩, min_neg_neg, min_neg_neg]
    · have hnp : ¬ (0 < -a ∧ 0 < -b ∧ 0 < -c) := fun ⟨ha, hb, hc⟩ ↦
        hn ⟨by linarith, by linarith, by linarith⟩
      have hnn : ¬ (-a < 0 ∧ -b < 0 ∧ -c < 0) := fun ⟨ha, hb, hc⟩ ↦
        hp ⟨by linarith, by linarith, by linarith⟩
      rw [ite_eq_right hnp, ite_eq_right hnn, ite_eq_right hp, ite_eq_right hn, neg_zero]
/-- Odd symmetry of `tvbMinmod` in its three slope arguments. -/
theorem tvbMinmod_neg (M Δr a b c : ℝ) :
    tvbMinmod M Δr (-a) (-b) (-c) = -tvbMinmod M Δr a b c := by
  rw [tvbMinmod_def, tvbMinmod_def, abs_neg]; split_ifs; exacts [rfl, minmod3_neg a b c]
/-- At TVB threshold $M = 0$, `tvbMinmod` reduces directly to `minmod3`. -/
@[simp, grind =] theorem tvbMinmod_zero_M (Δr a b c : ℝ) :
    tvbMinmod 0 Δr a b c = minmod3 a b c := by
  rw [tvbMinmod_def, zero_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right (not_le.mpr (abs_pos.mpr ha))]

/-- Sign preservation $0 \le a \cdot \mathrm{minmod}_3(a, b, c)$. -/
theorem mul_minmod3_nonneg (a b c : ℝ) : 0 ≤ a * minmod3 a b c := by
  rw [minmod3_def]
  split_ifs with hp hn
  · exact mul_nonneg hp.1.le (lt_min hp.1 (lt_min hp.2.1 hp.2.2)).le
  · exact mul_nonneg_of_nonpos_of_nonpos hn.1.le (max_lt hn.1 (max_lt hn.2.1 hn.2.2)).le
  · simp
/-- Sign preservation $0 \le a \cdot \mathrm{tvbMinmod}(M, \Delta r, a, b, c)$. -/
theorem mul_tvbMinmod_nonneg (M Δr a b c : ℝ) : 0 ≤ a * tvbMinmod M Δr a b c := by
  rw [tvbMinmod_def]; split_ifs; exacts [mul_self_nonneg a, mul_minmod3_nonneg a b c]
/-- Magnitude bound $|\mathrm{tvbMinmod}(M, \Delta r, a, b, c)| \le |a|$. -/
theorem abs_tvbMinmod_le_left (M Δr a b c : ℝ) : |tvbMinmod M Δr a b c| ≤ |a| := by
  rw [tvbMinmod_def]; split_ifs; exacts [le_rfl, abs_minmod3_le_left a b c]

/-- Default spherical TVB slope-limiting parameter $\beta = 7 / 4 = 1.75$. -/
noncomputable def pochikBeta : ℝ := 7 / 4
lemma pochikBeta_def : pochikBeta = 7 / 4 := rfl
/-- Strict positivity $0 < \beta$ of `pochikBeta`. -/
theorem pochikBeta_pos : 0 < pochikBeta := by norm_num [pochikBeta_def]

/-- Componentwise TVB-limited slope vector
$\tilde{\Delta}\boldsymbol{u}_j = \mathrm{tvbMinmod}(M, \Delta r_j, \Delta\boldsymbol{u}_j,
\beta\Delta\boldsymbol{u}_j^F, \beta\Delta\boldsymbol{u}_j^B)$. -/
noncomputable def tvbLimitedSlope (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) : Fin 3 → ℝ :=
  fun i ↦ tvbMinmod M (meshStep x j) (cellTraceSlope x uh j i)
    (β * cellForwardSlope reflOuter x uh j i) (β * cellBackwardSlope x uh j i)
lemma tvbLimitedSlope_def (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    tvbLimitedSlope M β reflOuter x uh j =
      fun i ↦ tvbMinmod M (meshStep x j) (cellTraceSlope x uh j i)
        (β * cellForwardSlope reflOuter x uh j i) (β * cellBackwardSlope x uh j i) := rfl
@[simp, grind =] lemma tvbLimitedSlope_apply (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (i : Fin 3) :
    tvbLimitedSlope M β reflOuter x uh j i =
      tvbMinmod M (meshStep x j) (cellTraceSlope x uh j i)
        (β * cellForwardSlope reflOuter x uh j i) (β * cellBackwardSlope x uh j i) := rfl
@[simp, grind =] theorem tvbLimitedSlope_zero (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (j : Fin N) : tvbLimitedSlope M β reflOuter x 0 j = 0 := by ext i; simp

/-- Troubled-cell predicate: cell $K_j$ is marked troubled under indicator field `ind` when its
TVB-limited slope vector differs from its interior trace slope vector. -/
def IsTroubledCell (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) (ind : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) : Prop :=
  tvbLimitedSlope M β reflOuter x ind j ≠ cellTraceSlope x ind j
lemma isTroubledCell_def (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (ind : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    IsTroubledCell M β reflOuter x ind j =
      (tvbLimitedSlope M β reflOuter x ind j ≠ cellTraceSlope x ind j) := rfl
@[simp, grind =] lemma isTroubledCell_iff (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (ind : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    IsTroubledCell M β reflOuter x ind j ↔
      tvbLimitedSlope M β reflOuter x ind j ≠ cellTraceSlope x ind j := Iff.rfl

/-- The zero indicator field never triggers any troubled cell, for arbitrary $M, \beta, x$. -/
theorem not_isTroubledCell_zero (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (j : Fin N) : ¬ IsTroubledCell M β reflOuter x 0 j := by simp

/-- Spherically $r^2$-average-preserving linear polynomial reconstruction on cell $K_j$:
$\tilde{u}_{j}^0 + s (r - r_j)$ with
$\tilde{u}_j^0 = \tilde{u}_j - s (\int_{K_j}(r - r_j)r^2\,\mathrm{d}r) /
(\int_{K_j} r^2\,\mathrm{d}r)$. -/
noncomputable def linearReconstructPoly (x : Fin (N + 1) → ℝ) (u_tilde slope : ℝ)
    (j : Fin N) : ℝ[X] :=
  let u_tilde_0 := u_tilde -
    slope * ((∫ r in x j.castSucc..x j.succ, (r - cellMidpoint x j) * r ^ 2) / cellRSqMoment x j)
  Polynomial.C u_tilde_0 + Polynomial.C slope * (Polynomial.X - Polynomial.C (cellMidpoint x j))
lemma linearReconstructPoly_def (x : Fin (N + 1) → ℝ) (u_tilde slope : ℝ) (j : Fin N) :
    linearReconstructPoly x u_tilde slope j =
      Polynomial.C (u_tilde - slope *
        ((∫ r in x j.castSucc..x j.succ, (r - cellMidpoint x j) * r ^ 2) / cellRSqMoment x j)) +
        Polynomial.C slope * (Polynomial.X - Polynomial.C (cellMidpoint x j)) := rfl

@[simp, grind =] theorem eval_linearReconstructPoly (x : Fin (N + 1) → ℝ) (u_tilde slope : ℝ)
    (j : Fin N) (r : ℝ) :
    (linearReconstructPoly x u_tilde slope j).eval r =
      u_tilde - slope *
        ((∫ τ in x j.castSucc..x j.succ, (τ - cellMidpoint x j) * τ ^ 2) / cellRSqMoment x j) +
        slope * (r - cellMidpoint x j) := by simp [linearReconstructPoly_def]
@[simp, grind =] theorem linearReconstructPoly_zero_slope (x : Fin (N + 1) → ℝ) (u_tilde : ℝ)
    (j : Fin N) : linearReconstructPoly x u_tilde 0 j = Polynomial.C u_tilde := by
  simp [linearReconstructPoly_def]

/-- `linearReconstructPoly` belongs to `Polynomial.degreeLE ℝ 1`. -/
theorem linearReconstructPoly_mem_degreeLE_one (x : Fin (N + 1) → ℝ) (u_tilde slope : ℝ)
    (j : Fin N) : linearReconstructPoly x u_tilde slope j ∈ Polynomial.degreeLE ℝ 1 := by
  rw [linearReconstructPoly_def]
  have hC : ∀ c : ℝ, Polynomial.C c ∈ Polynomial.degreeLE ℝ 1 := fun c ↦
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by decide))
  refine Submodule.add_mem _ (hC _) ?_; rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ slope
    (Submodule.sub_mem _ (Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le) (hC _))
/-- For every $k \ge 1$, `linearReconstructPoly` lies in `Polynomial.degreeLE ℝ k`. -/
theorem linearReconstructPoly_mem_degreeLE {k : ℕ} (hk : 1 ≤ k) (x : Fin (N + 1) → ℝ)
    (u_tilde slope : ℝ) (j : Fin N) :
    linearReconstructPoly x u_tilde slope j ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr
    ((Polynomial.mem_degreeLE.mp (linearReconstructPoly_mem_degreeLE_one x u_tilde slope j)).trans
      (WithBot.coe_le_coe.mpr hk))

/-- Formal polynomial derivative of `linearReconstructPoly` equals `Polynomial.C slope`. -/
@[simp, grind =] theorem derivative_linearReconstructPoly (x : Fin (N + 1) → ℝ)
    (u_tilde slope : ℝ) (j : Fin N) :
    Polynomial.derivative (linearReconstructPoly x u_tilde slope j) = Polynomial.C slope := by
  simp [linearReconstructPoly_def]
/-- Analytic radial derivative of `linearReconstructPoly` equals `slope` everywhere on $\mathbb{R}$.
-/
theorem deriv_linearReconstructPoly (x : Fin (N + 1) → ℝ) (u_tilde slope : ℝ) (j : Fin N)
    (r : ℝ) : deriv (fun s ↦ (linearReconstructPoly x u_tilde slope j).eval s) r = slope := by
  rw [(linearReconstructPoly x u_tilde slope j).deriv, derivative_linearReconstructPoly,
    Polynomial.eval_C]
/-- On any interval mesh cell $K_j$, the interior trace slope of `linearReconstructPoly` equals
`slope`. -/
theorem traceSlope_linearReconstructPoly {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (u_tilde slope : ℝ) (j : Fin N) :
    ((linearReconstructPoly x u_tilde slope j).eval (x j.succ) -
      (linearReconstructPoly x u_tilde slope j).eval (x j.castSucc)) / meshStep x j = slope := by
  have hdiff : (linearReconstructPoly x u_tilde slope j).eval (x j.succ) -
      (linearReconstructPoly x u_tilde slope j).eval (x j.castSucc) = slope * meshStep x j := by
    rw [eval_linearReconstructPoly, eval_linearReconstructPoly, meshStep_apply]; ring
  rw [hdiff, mul_div_cancel_right₀ slope (hx.meshStep_pos j).ne']

/-- Exact $r^2$-weighted moment of `linearReconstructPoly` whenever $0 \le x_j$. -/
theorem integral_linearReconstructPoly_mul_r_sq {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (u_tilde slope : ℝ) {j : Fin N} (hj : 0 ≤ x j.castSucc) :
    (∫ r in x j.castSucc..x j.succ,
        (linearReconstructPoly x u_tilde slope j).eval r * r ^ 2) =
      u_tilde * cellRSqMoment x j := by
  set M₂ := cellRSqMoment x j
  set M₃ := ∫ τ in x j.castSucc..x j.succ, (τ - cellMidpoint x j) * τ ^ 2
  set u₀ := u_tilde - slope * (M₃ / M₂)
  have hM₂ : M₂ ≠ 0 := (cellRSqMoment_pos hx hj).ne'
  have hcongr : ∀ r : ℝ, (linearReconstructPoly x u_tilde slope j).eval r * r ^ 2 =
      u₀ * r ^ 2 + slope * ((r - cellMidpoint x j) * r ^ 2) := fun r ↦ by
    rw [eval_linearReconstructPoly]; dsimp only [u₀, M₂, M₃]; ring
  have hint1 : IntervalIntegrable (fun r ↦ u₀ * r ^ 2) volume (x j.castSucc) (x j.succ) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun r ↦ slope * ((r - cellMidpoint x j) * r ^ 2)) volume
      (x j.castSucc) (x j.succ) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).mul
      (continuous_pow 2))).intervalIntegrable _ _
  simp_rw [hcongr]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change u₀ * M₂ + slope * M₃ = u_tilde * M₂
  dsimp only [u₀]; rw [sub_mul, mul_assoc, div_mul_cancel₀ M₃ hM₂]; ring

/-- Exact $r^2$-weighted integral preservation of `linearReconstructPoly` applied to
`scalarRSqAvg x p j` when $0 \le x_0$. -/
theorem integral_linearReconstructPoly_scalarRSqAvg_mul_r_sq {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (p : ℝ[X]) (slope : ℝ) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ,
        (linearReconstructPoly x (scalarRSqAvg x p j) slope j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, p.eval r * r ^ 2 := by
  rw [integral_linearReconstructPoly_mul_r_sq hx _ slope
      (hx0.trans (hx.monotone (Fin.zero_le j.castSucc))),
    ← integral_eval_mul_r_sq_eq_scalarRSqAvg hx hx0 p j]

/-- Spherical TVB slope limiter on `uh` driven by a separate troubled-cell indicator field `ind`
(`ind = uh` for standard TVB limiting; `ind = uh - uhe` for well-balanced TVB limiting). -/
noncomputable def tvbLimitWithIndicator (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (ind uh : Fin 3 → Fin N → ℝ[X]) : Fin 3 → Fin N → ℝ[X] := by
  classical
  exact fun i j ↦
    if IsTroubledCell M β reflOuter x ind j then
      linearReconstructPoly x (cellRSqAvg x uh j i) (tvbLimitedSlope M β reflOuter x uh j i) j
    else uh i j
lemma tvbLimitWithIndicator_def (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (ind uh : Fin 3 → Fin N → ℝ[X]) (i : Fin 3) (j : Fin N) :
    tvbLimitWithIndicator M β reflOuter x ind uh i j =
      @ite ℝ[X] (IsTroubledCell M β reflOuter x ind j) (Classical.propDecidable _)
        (linearReconstructPoly x (cellRSqAvg x uh j i) (tvbLimitedSlope M β reflOuter x uh j i) j)
        (uh i j) := rfl

/-- Standard spherical TVB slope limiter (`ind = uh`). -/
noncomputable def tvbLimit (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : Fin 3 → Fin N → ℝ[X] :=
  tvbLimitWithIndicator M β reflOuter x uh uh
lemma tvbLimit_def (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    tvbLimit M β reflOuter x uh = tvbLimitWithIndicator M β reflOuter x uh uh := rfl

/-- Evaluation of `tvbLimitWithIndicator` on a troubled cell. -/
theorem tvbLimitWithIndicator_of_isTroubledCell {M β : ℝ} {reflOuter : Bool}
    {x : Fin (N + 1) → ℝ} {ind : Fin 3 → Fin N → ℝ[X]} (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N}
    (ht : IsTroubledCell M β reflOuter x ind j) (i : Fin 3) :
    tvbLimitWithIndicator M β reflOuter x ind uh i j =
      linearReconstructPoly x (cellRSqAvg x uh j i) (tvbLimitedSlope M β reflOuter x uh j i) j := by
  rw [tvbLimitWithIndicator_def, ite_eq_left ht]
/-- Evaluation of `tvbLimitWithIndicator` on an untroubled cell. -/
theorem tvbLimitWithIndicator_of_not_isTroubledCell {M β : ℝ} {reflOuter : Bool}
    {x : Fin (N + 1) → ℝ} {ind : Fin 3 → Fin N → ℝ[X]} (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N}
    (ht : ¬ IsTroubledCell M β reflOuter x ind j) (i : Fin 3) :
    tvbLimitWithIndicator M β reflOuter x ind uh i j = uh i j := by
  rw [tvbLimitWithIndicator_def, ite_eq_right ht]
/-- Under the zero indicator field, `tvbLimitWithIndicator` leaves every state `uh` unchanged. -/
@[simp, grind =] theorem tvbLimitWithIndicator_zero_indicator (M β : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    tvbLimitWithIndicator M β reflOuter x 0 uh = uh := by
  ext i j : 2
  exact tvbLimitWithIndicator_of_not_isTroubledCell uh (not_isTroubledCell_zero M β reflOuter x j) i
@[simp, grind =] theorem tvbLimit_zero (M β : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) :
    tvbLimit M β reflOuter x 0 = 0 := by rw [tvbLimit_def, tvbLimitWithIndicator_zero_indicator]

/-- For $1 \le k$, `tvbLimitWithIndicator` preserves `IsVectorBrokenPoly k`. -/
theorem isVectorBrokenPoly_tvbLimitWithIndicator {k : ℕ} (hk : 1 ≤ k) (M β : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (ind : Fin 3 → Fin N → ℝ[X]) {uh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) :
    IsVectorBrokenPoly k (tvbLimitWithIndicator M β reflOuter x ind uh) := by
  classical
  rw [isVectorBrokenPoly_iff] at huh ⊢
  intro i; have huhi := huh i; rw [isBrokenPoly_iff] at huhi ⊢; intro j
  by_cases ht : IsTroubledCell M β reflOuter x ind j
  · rw [tvbLimitWithIndicator_of_isTroubledCell uh ht]
    exact linearReconstructPoly_mem_degreeLE hk x _ _ j
  · rw [tvbLimitWithIndicator_of_not_isTroubledCell uh ht]; exact huhi j
/-- For $1 \le k$, `tvbLimit` preserves `IsVectorBrokenPoly k`. -/
theorem isVectorBrokenPoly_tvbLimit {k : ℕ} (hk : 1 ≤ k) (M β : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) {uh : Fin 3 → Fin N → ℝ[X]} (huh : IsVectorBrokenPoly k uh) :
    IsVectorBrokenPoly k (tvbLimit M β reflOuter x uh) :=
  isVectorBrokenPoly_tvbLimitWithIndicator hk M β reflOuter x uh huh

/-- **Cellwise $r^2$-weighted integral conservation of `tvbLimitWithIndicator`**. -/
theorem integral_tvbLimitWithIndicator_mul_r_sq (M β : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0)
    (ind uh : Fin 3 → Fin N → ℝ[X]) (i : Fin 3) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ,
        (tvbLimitWithIndicator M β reflOuter x ind uh i j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (uh i j).eval r * r ^ 2 := by
  classical
  by_cases ht : IsTroubledCell M β reflOuter x ind j
  · rw [tvbLimitWithIndicator_of_isTroubledCell uh ht, cellRSqAvg_apply]
    exact integral_linearReconstructPoly_scalarRSqAvg_mul_r_sq hx hx0 (uh i j) _ j
  · rw [tvbLimitWithIndicator_of_not_isTroubledCell uh ht]

/-- **Cellwise $r^2$-weighted average conservation of `tvbLimitWithIndicator`**. -/
theorem cellRSqAvg_tvbLimitWithIndicator (M β : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (ind uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellRSqAvg x (tvbLimitWithIndicator M β reflOuter x ind uh) j = cellRSqAvg x uh j := by
  ext i; simp only [cellRSqAvg_apply, scalarRSqAvg_def,
    integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hx0 ind uh i j]
/-- Cellwise $r^2$-weighted average conservation of `tvbLimit`. -/
theorem cellRSqAvg_tvbLimit (M β : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellRSqAvg x (tvbLimit M β reflOuter x uh) j = cellRSqAvg x uh j :=
  cellRSqAvg_tvbLimitWithIndicator M β reflOuter hx hx0 uh uh j

/-- **Global spherical component conservation of `tvbLimitWithIndicator`** across $[x_0, x_N]$. -/
theorem global_integral_tvbLimitWithIndicator_mul_r_sq (M β : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0)
    (ind uh : Fin 3 → Fin N → ℝ[X]) (i : Fin 3) :
    (∫ r in x 0..x (Fin.last N),
        evalBrokenPoly x (tvbLimitWithIndicator M β reflOuter x ind uh i) r * r ^ 2) =
      ∫ r in x 0..x (Fin.last N), evalBrokenPoly x (uh i) r * r ^ 2 := by
  have hg : ContinuousOn (fun r : ℝ ↦ r ^ 2) (Set.Icc (x 0) (x (Fin.last N))) :=
    continuousOn_id.pow 2
  rw [integral_evalBrokenPoly_mul_eq_sum hx _ hg, integral_evalBrokenPoly_mul_eq_sum hx _ hg]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hx0 ind uh i j
/-- **Global spherical mass conservation of `tvbLimitWithIndicator`**. -/
theorem global_mass_tvbLimitWithIndicator (M β : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (ind uh : Fin 3 → Fin N → ℝ[X]) :
    (∫ r in x 0..x (Fin.last N),
        evalBrokenPoly x (tvbLimitWithIndicator M β reflOuter x ind uh 0) r * r ^ 2) =
      ∫ r in x 0..x (Fin.last N), evalBrokenPoly x (uh 0) r * r ^ 2 :=
  global_integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hx0 ind uh 0
/-- **Global spherical mass conservation of `tvbLimit`**. -/
theorem global_mass_tvbLimit (M β : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (uh : Fin 3 → Fin N → ℝ[X]) :
    (∫ r in x 0..x (Fin.last N), evalBrokenPoly x (tvbLimit M β reflOuter x uh 0) r * r ^ 2) =
      ∫ r in x 0..x (Fin.last N), evalBrokenPoly x (uh 0) r * r ^ 2 :=
  global_mass_tvbLimitWithIndicator M β reflOuter hx hx0 uh uh

end SlopesAndTVBLimiter

/-! ### §3.6 Total-energy-conserving energy correction and well-balanced TVB+TEC limiter -/

section TotalEnergyConservingLimiter

variable {N : ℕ}

/-- Cellwise spherical total energy functional
$\int_{K_j} (E_{h,j}(r) + \frac{1}{2}\rho_{h,j}(r)\,\Phi_h(r))\,r^2\,\mathrm{d}r$. -/
noncomputable def cellTotalEnergy (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) : ℝ :=
  ∫ r in x j.castSucc..x j.succ,
    ((uh 2 j).eval r + (1 / 2 : ℝ) * (uh 0 j).eval r * discretePotential G x g0 ΦR (uh 0) r) *
      r ^ 2
lemma cellTotalEnergy_def (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellTotalEnergy G x g0 ΦR uh j =
      ∫ r in x j.castSucc..x j.succ,
        ((uh 2 j).eval r + (1 / 2 : ℝ) * (uh 0 j).eval r * discretePotential G x g0 ΦR (uh 0) r) *
          r ^ 2 := rfl

/-- Global discrete spherical total energy
$\sum_{j=0}^{N-1} \int_{K_j} (E_{h,j} + \frac{1}{2}\rho_{h,j}\,\Phi_h)\,r^2\,\mathrm{d}r$. -/
noncomputable def globalTotalEnergy (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  ∑ j : Fin N, cellTotalEnergy G x g0 ΦR uh j
lemma globalTotalEnergy_def (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    globalTotalEnergy G x g0 ΦR uh = ∑ j : Fin N, cellTotalEnergy G x g0 ΦR uh j := rfl

private lemma cellTotalEnergy_congr_zero_two (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    {u v : Fin 3 → Fin N → ℝ[X]} (h0 : u 0 = v 0) (h2 : u 2 = v 2) (j : Fin N) :
    cellTotalEnergy G x g0 ΦR u j = cellTotalEnergy G x g0 ΦR v j := by
  simp only [cellTotalEnergy_def, h0, h2]

private lemma cell_grav_energy_intervalIntegrable {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρ : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρ) (q : ℝ[X]) (j : Fin N) :
    IntervalIntegrable (fun r ↦ (1 / 2 : ℝ) * q.eval r * discretePotential G x g0 ΦR ρ r * r ^ 2)
      volume (x j.castSucc) (x j.succ) := by
  have hΦ_cell : ContinuousOn (discretePotential G x g0 ΦR ρ) (meshCell x j) := by
    rw [meshCell_apply]
    exact (continuousOn_discretePotential G hx hbc ΦR hρ).mono
      (Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)))
  have hcont : ContinuousOn
      (fun r ↦ (1 / 2 : ℝ) * q.eval r * discretePotential G x g0 ΦR ρ r * r ^ 2)
      (meshCell x j) :=
    ((continuousOn_const.mul (poly_eval_cont q).continuousOn).mul hΦ_cell).mul
      (continuousOn_id.pow 2)
  rw [meshCell_apply] at hcont
  exact hcont.intervalIntegrable_of_Icc (hx.le_succ j)

/-- Equivalence between `globalTotalEnergy` and the global domain integral
$\int_{x_0}^{x_N} (E_h(r) + \frac{1}{2}\rho_h(r)\,\Phi_h(r))\,r^2\,\mathrm{d}r$. -/
theorem globalTotalEnergy_eq_integral {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {uh : Fin 3 → Fin N → ℝ[X]} (hρ : IsBrokenPoly k (uh 0)) :
    globalTotalEnergy G x g0 ΦR uh =
      ∫ r in x 0..x (Fin.last N),
        (evalBrokenPoly x (uh 2) r +
          (1 / 2 : ℝ) * evalBrokenPoly x (uh 0) r * discretePotential G x g0 ΦR (uh 0) r) *
          r ^ 2 := by
  let Φ := discretePotential G x g0 ΦR (uh 0)
  have hΦ_cont := continuousOn_discretePotential G hx hbc ΦR hρ
  have hg₁_cont : ContinuousOn (fun r : ℝ ↦ r ^ 2) (Set.Icc (x 0) (x (Fin.last N))) :=
    continuousOn_id.pow 2
  have hg₂_cont : ContinuousOn (fun r : ℝ ↦ (1 / 2 : ℝ) * Φ r * r ^ 2)
      (Set.Icc (x 0) (x (Fin.last N))) :=
    (continuousOn_const.mul hΦ_cont).mul hg₁_cont
  have hint₁ := intervalIntegrable_evalBrokenPoly_mul_global hx (uh 2) hg₁_cont
  have hint₂ := intervalIntegrable_evalBrokenPoly_mul_global hx (uh 0) hg₂_cont
  have hrhs_congr : (∫ r in x 0..x (Fin.last N),
        (evalBrokenPoly x (uh 2) r + (1 / 2 : ℝ) * evalBrokenPoly x (uh 0) r * Φ r) * r ^ 2) =
      ∫ r in x 0..x (Fin.last N),
        (evalBrokenPoly x (uh 2) r * r ^ 2 +
          evalBrokenPoly x (uh 0) r * ((1 / 2 : ℝ) * Φ r * r ^ 2)) :=
    intervalIntegral.integral_congr fun r _ ↦ by ring
  change globalTotalEnergy G x g0 ΦR uh =
    ∫ r in x 0..x (Fin.last N),
      (evalBrokenPoly x (uh 2) r + (1 / 2 : ℝ) * evalBrokenPoly x (uh 0) r * Φ r) * r ^ 2
  rw [hrhs_congr, intervalIntegral.integral_add hint₁ hint₂,
    integral_evalBrokenPoly_mul_eq_sum hx (uh 2) hg₁_cont,
    integral_evalBrokenPoly_mul_eq_sum hx (uh 0) hg₂_cont, ← Finset.sum_add_distrib,
    globalTotalEnergy_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc₁ := poly_eval_mul_r_sq_intervalIntegrable (uh 2 j) (x j.castSucc) (x j.succ)
  have hc₂ : IntervalIntegrable (fun r ↦ (uh 0 j).eval r * ((1 / 2 : ℝ) * Φ r * r ^ 2)) volume
      (x j.castSucc) (x j.succ) :=
    (cell_grav_energy_intervalIntegrable G hx hbc ΦR hρ (uh 0 j) j).congr fun _ _ ↦ by ring
  rw [← intervalIntegral.integral_add hc₁ hc₂, cellTotalEnergy_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Cellwise constant energy shift
$(\int_{K_j} \frac{1}{2}(\rho_{\mathrm{old}}\Phi_{\mathrm{old}} -
\rho_{\mathrm{new}}\Phi_{\mathrm{new}})\,r^2\,\mathrm{d}r) / (\int_{K_j} r^2\,\mathrm{d}r)$
restoring exact total energy after density limiting. -/
noncomputable def tecEnergyShift (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ_old ρ_new : Fin N → ℝ[X]) (j : Fin N) : ℝ :=
  let Φ_old := discretePotential G x g0 ΦR ρ_old
  let Φ_new := discretePotential G x g0 ΦR ρ_new
  (∫ r in x j.castSucc..x j.succ,
    (1 / 2 : ℝ) * ((ρ_old j).eval r * Φ_old r - (ρ_new j).eval r * Φ_new r) * r ^ 2) /
    cellRSqMoment x j
lemma tecEnergyShift_def (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ_old ρ_new : Fin N → ℝ[X]) (j : Fin N) :
    tecEnergyShift G x g0 ΦR ρ_old ρ_new j =
      (∫ r in x j.castSucc..x j.succ,
        (1 / 2 : ℝ) *
          ((ρ_old j).eval r * discretePotential G x g0 ΦR ρ_old r -
            (ρ_new j).eval r * discretePotential G x g0 ΦR ρ_new r) * r ^ 2) /
        cellRSqMoment x j := rfl

/-- Total-energy-conserving cellwise energy polynomial
$\tilde{\tilde{E}}_{h,j} = \tilde{E}_{h,j} + \mathrm{tecEnergyShift}_j$. -/
noncomputable def tecCorrectEnergy (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ_old ρ_new E_tilde : Fin N → ℝ[X]) (j : Fin N) : ℝ[X] :=
  E_tilde j + Polynomial.C (tecEnergyShift G x g0 ΦR ρ_old ρ_new j)
lemma tecCorrectEnergy_def (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ_old ρ_new E_tilde : Fin N → ℝ[X]) (j : Fin N) :
    tecCorrectEnergy G x g0 ΦR ρ_old ρ_new E_tilde j =
      E_tilde j + Polynomial.C (tecEnergyShift G x g0 ΦR ρ_old ρ_new j) := rfl

/-- When post-limiting density equals pre-limiting density, `tecEnergyShift` vanishes. -/
@[simp, grind =] theorem tecEnergyShift_self (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ : Fin N → ℝ[X]) (j : Fin N) : tecEnergyShift G x g0 ΦR ρ ρ j = 0 := by
  simp [tecEnergyShift_def]

/-- When post-limiting density equals pre-limiting density, `tecCorrectEnergy` is the identity. -/
@[simp, grind =] theorem tecCorrectEnergy_self (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ E_tilde : Fin N → ℝ[X]) : tecCorrectEnergy G x g0 ΦR ρ ρ E_tilde = E_tilde := by
  ext j : 1; simp [tecCorrectEnergy_def]

/-- Adding the cellwise constant `tecEnergyShift` preserves `IsBrokenPoly k` for any $k \in
\mathbb{N}$. -/
theorem isBrokenPoly_tecCorrectEnergy {k : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρ_old ρ_new : Fin N → ℝ[X]) {E_tilde : Fin N → ℝ[X]} (hE : IsBrokenPoly k E_tilde) :
    IsBrokenPoly k (tecCorrectEnergy G x g0 ΦR ρ_old ρ_new E_tilde) :=
  hE.add (IsBrokenPoly.const k (tecEnergyShift G x g0 ΦR ρ_old ρ_new))

/-- **Exact cellwise total energy preservation of `tecCorrectEnergy`**. -/
theorem cellTotalEnergy_tecCorrectEnergy {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρ_old ρ_new : Fin N → ℝ[X]} (hρ_old : IsBrokenPoly k ρ_old) (hρ_new : IsBrokenPoly k ρ_new)
    (m_old m_new E_old E_tilde : Fin N → ℝ[X]) {j : Fin N}
    (hE : (∫ r in x j.castSucc..x j.succ, (E_tilde j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (E_old j).eval r * r ^ 2) :
    cellTotalEnergy G x g0 ΦR
        ![ρ_new, m_new, tecCorrectEnergy G x g0 ΦR ρ_old ρ_new E_tilde] j =
      cellTotalEnergy G x g0 ΦR ![ρ_old, m_old, E_old] j := by
  let Φ_old := discretePotential G x g0 ΦR ρ_old
  let Φ_new := discretePotential G x g0 ΦR ρ_new
  let s := tecEnergyShift G x g0 ΦR ρ_old ρ_new j
  have hM₂ : cellRSqMoment x j ≠ 0 := (cellRSqMoment_pos_of_zero_le hx hbc.zero_le j).ne'
  have hint_E_old := poly_eval_mul_r_sq_intervalIntegrable (E_old j) (x j.castSucc) (x j.succ)
  have hint_E_tilde := poly_eval_mul_r_sq_intervalIntegrable (E_tilde j) (x j.castSucc) (x j.succ)
  have hint_s : IntervalIntegrable (fun r ↦ s * r ^ 2) volume (x j.castSucc) (x j.succ) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hint_grav_old := cell_grav_energy_intervalIntegrable G hx hbc ΦR hρ_old (ρ_old j) j
  have hint_grav_new := cell_grav_energy_intervalIntegrable G hx hbc ΦR hρ_new (ρ_new j) j
  have hs_int : (∫ r in x j.castSucc..x j.succ, s * r ^ 2) =
      (∫ r in x j.castSucc..x j.succ, (1 / 2 : ℝ) * (ρ_old j).eval r * Φ_old r * r ^ 2) -
        ∫ r in x j.castSucc..x j.succ, (1 / 2 : ℝ) * (ρ_new j).eval r * Φ_new r * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, ← cellRSqMoment_def]; dsimp only [s]
    rw [tecEnergyShift_def, div_mul_cancel₀ _ hM₂, ← intervalIntegral.integral_sub hint_grav_old
      hint_grav_new]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hlhs_congr :
      cellTotalEnergy G x g0 ΦR
        ![ρ_new, m_new, tecCorrectEnergy G x g0 ΦR ρ_old ρ_new E_tilde] j =
      ∫ r in x j.castSucc..x j.succ,
        (((E_tilde j).eval r * r ^ 2 + s * r ^ 2) +
          (1 / 2 : ℝ) * (ρ_new j).eval r * Φ_new r * r ^ 2) := by
    rw [cellTotalEnergy_def, vec3_zero, vec3_two, tecCorrectEnergy_def]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_C]; ring
  have hrhs_congr :
      cellTotalEnergy G x g0 ΦR ![ρ_old, m_old, E_old] j =
      ∫ r in x j.castSucc..x j.succ,
        ((E_old j).eval r * r ^ 2 + (1 / 2 : ℝ) * (ρ_old j).eval r * Φ_old r * r ^ 2) := by
    rw [cellTotalEnergy_def, vec3_zero, vec3_two]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hlhs_congr, intervalIntegral.integral_add (hint_E_tilde.add hint_s) hint_grav_new,
    intervalIntegral.integral_add hint_E_tilde hint_s, hs_int, hE,
    hrhs_congr, intervalIntegral.integral_add hint_E_old hint_grav_old]; ring

/-- **Exact global total energy preservation of `tecCorrectEnergy`** across all cells $K_j$. -/
theorem globalTotalEnergy_tecCorrectEnergy {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρ_old ρ_new : Fin N → ℝ[X]} (hρ_old : IsBrokenPoly k ρ_old) (hρ_new : IsBrokenPoly k ρ_new)
    (m_old m_new E_old E_tilde : Fin N → ℝ[X])
    (hE : ∀ j : Fin N, (∫ r in x j.castSucc..x j.succ, (E_tilde j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (E_old j).eval r * r ^ 2) :
    globalTotalEnergy G x g0 ΦR
        ![ρ_new, m_new, tecCorrectEnergy G x g0 ΦR ρ_old ρ_new E_tilde] =
      globalTotalEnergy G x g0 ΦR ![ρ_old, m_old, E_old] := by
  rw [globalTotalEnergy_def, globalTotalEnergy_def]
  exact Finset.sum_congr rfl fun j _ ↦
    cellTotalEnergy_tecCorrectEnergy G hx hbc ΦR hρ_old hρ_new m_old m_new E_old E_tilde (hE j)

/-- Combined well-balanced, total-variation-bounded, and total-energy-conserving slope limiter:
detects troubled cells via the fluctuation indicator $\boldsymbol{u}_h - \boldsymbol{u}_h^e$,
applies `tvbLimitWithIndicator` to $\boldsymbol{u}_h$, and applies `tecCorrectEnergy`. -/
noncomputable def wbTvbTecLimit (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh uhe : Fin 3 → Fin N → ℝ[X]) : Fin 3 → Fin N → ℝ[X] :=
  let u_tilde := tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh
  ![u_tilde 0, u_tilde 1, tecCorrectEnergy G x g0 ΦR (uh 0) (u_tilde 0) (u_tilde 2)]
lemma wbTvbTecLimit_def (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh uhe : Fin 3 → Fin N → ℝ[X]) :
    wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe =
      let u_tilde := tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh
      ![u_tilde 0, u_tilde 1, tecCorrectEnergy G x g0 ΦR (uh 0) (u_tilde 0) (u_tilde 2)] := rfl
@[simp, grind =] lemma wbTvbTecLimit_apply_zero (M β G : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X]) :
    wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 0 =
      tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh 0 := rfl
@[simp, grind =] lemma wbTvbTecLimit_apply_one (M β G : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X]) :
    wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 1 =
      tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh 1 := rfl
@[simp, grind =] lemma wbTvbTecLimit_apply_two (M β G : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X]) :
    wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 2 =
      tecCorrectEnergy G x g0 ΦR (uh 0)
        (tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh 0)
        (tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh 2) := rfl

/-- Standard (non-equilibrium-shifted, `uhe = 0`) total-energy-conserving TVB slope limiter. -/
noncomputable def tvbTecLimit (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : Fin 3 → Fin N → ℝ[X] :=
  wbTvbTecLimit M β G reflOuter x g0 ΦR uh 0
lemma tvbTecLimit_def (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    tvbTecLimit M β G reflOuter x g0 ΦR uh = wbTvbTecLimit M β G reflOuter x g0 ΦR uh 0 := rfl

/-- `tvbTecLimit` coincides with `tvbLimit` on density and momentum and `tecCorrectEnergy` on
energy. -/
theorem tvbTecLimit_eq (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    tvbTecLimit M β G reflOuter x g0 ΦR uh =
      ![tvbLimit M β reflOuter x uh 0, tvbLimit M β reflOuter x uh 1,
        tecCorrectEnergy G x g0 ΦR (uh 0) (tvbLimit M β reflOuter x uh 0)
          (tvbLimit M β reflOuter x uh 2)] := by
  rw [tvbTecLimit_def, wbTvbTecLimit_def, sub_zero, ← tvbLimit_def]

/-- **Broken polynomial space closure of `wbTvbTecLimit`** for $1 \le k$. -/
theorem isVectorBrokenPoly_wbTvbTecLimit {k : ℕ} (hk : 1 ≤ k) (M β G : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) (uhe : Fin 3 → Fin N → ℝ[X]) :
    IsVectorBrokenPoly k (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe) := by
  have hu_tilde := isVectorBrokenPoly_tvbLimitWithIndicator hk M β reflOuter x (uh - uhe) huh
  rw [isVectorBrokenPoly_iff] at hu_tilde ⊢; intro i; fin_cases i
  · exact hu_tilde 0
  · exact hu_tilde 1
  · exact isBrokenPoly_tecCorrectEnergy G x g0 ΦR (uh 0) _ (hu_tilde 2)

/-- For $1 \le k$, `tvbTecLimit` preserves `IsVectorBrokenPoly k`. -/
theorem isVectorBrokenPoly_tvbTecLimit {k : ℕ} (hk : 1 ≤ k) (M β G : ℝ) (reflOuter : Bool)
    (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) :
    IsVectorBrokenPoly k (tvbTecLimit M β G reflOuter x g0 ΦR uh) :=
  isVectorBrokenPoly_wbTvbTecLimit hk M β G reflOuter x g0 ΦR huh 0

/-- **Exact well-balanced invariance of `wbTvbTecLimit`**: whenever $\boldsymbol{u}_h =
\boldsymbol{u}_h^e$, `wbTvbTecLimit` acts as the exact identity. -/
theorem wbTvbTecLimit_eq_of_eq (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (g0 ΦR : ℝ) {uh uhe : Fin 3 → Fin N → ℝ[X]} (heq : uh = uhe) :
    wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe = uh := by
  subst heq; ext i : 1; fin_cases i <;> simp

@[simp, grind =] theorem wbTvbTecLimit_self (M β G : ℝ) (reflOuter : Bool) (x : Fin (N + 1) → ℝ)
    (g0 ΦR : ℝ) (uhe : Fin 3 → Fin N → ℝ[X]) :
    wbTvbTecLimit M β G reflOuter x g0 ΦR uhe uhe = uhe :=
  wbTvbTecLimit_eq_of_eq M β G reflOuter x g0 ΦR rfl

/-- **Exact cellwise mass conservation of `wbTvbTecLimit`**. -/
theorem integral_wbTvbTecLimit_zero_mul_r_sq (M β G : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR : ℝ)
    (uh uhe : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ,
        (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 0 j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (uh 0 j).eval r * r ^ 2 :=
  integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hx0 (uh - uhe) uh 0 j
/-- **Exact cellwise radial momentum conservation of `wbTvbTecLimit`**. -/
theorem integral_wbTvbTecLimit_one_mul_r_sq (M β G : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR : ℝ)
    (uh uhe : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    (∫ r in x j.castSucc..x j.succ,
        (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 1 j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (uh 1 j).eval r * r ^ 2 :=
  integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hx0 (uh - uhe) uh 1 j
/-- Cellwise $r^2$-weighted density average conservation of `wbTvbTecLimit`. -/
theorem cellRSqAvg_wbTvbTecLimit_zero (M β G : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) :
    cellRSqAvg x (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe) j 0 = cellRSqAvg x uh j 0 := by
  simp only [wbTvbTecLimit_apply_zero, cellRSqAvg_apply]
  exact congrFun (cellRSqAvg_tvbLimitWithIndicator M β reflOuter hx hx0 (uh - uhe) uh j) 0
/-- Cellwise $r^2$-weighted momentum average conservation of `wbTvbTecLimit`. -/
theorem cellRSqAvg_wbTvbTecLimit_one (M β G : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) :
    cellRSqAvg x (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe) j 1 = cellRSqAvg x uh j 1 := by
  simp only [wbTvbTecLimit_apply_one, cellRSqAvg_apply]
  exact congrFun (cellRSqAvg_tvbLimitWithIndicator M β reflOuter hx hx0 (uh - uhe) uh j) 1
/-- **Global spherical mass conservation of `wbTvbTecLimit`**. -/
theorem global_mass_wbTvbTecLimit (M β G : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X]) :
    (∫ r in x 0..x (Fin.last N),
        evalBrokenPoly x (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 0) r * r ^ 2) =
      ∫ r in x 0..x (Fin.last N), evalBrokenPoly x (uh 0) r * r ^ 2 :=
  global_mass_tvbLimitWithIndicator M β reflOuter hx hx0 (uh - uhe) uh
/-- **Global spherical radial momentum conservation of `wbTvbTecLimit`**. -/
theorem global_momentum_wbTvbTecLimit (M β G : ℝ) (reflOuter : Bool) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR : ℝ) (uh uhe : Fin 3 → Fin N → ℝ[X]) :
    (∫ r in x 0..x (Fin.last N),
        evalBrokenPoly x (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe 1) r * r ^ 2) =
      ∫ r in x 0..x (Fin.last N), evalBrokenPoly x (uh 1) r * r ^ 2 :=
  global_integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hx0 (uh - uhe) uh 1

/-- **Exact cellwise total energy conservation of `wbTvbTecLimit`**. -/
theorem cellTotalEnergy_wbTvbTecLimit {k : ℕ} (hk : 1 ≤ k) (M β G : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    (ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]} (huh : IsVectorBrokenPoly k uh)
    (uhe : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    cellTotalEnergy G x g0 ΦR (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe) j =
      cellTotalEnergy G x g0 ΦR uh j := by
  let u_tilde := tvbLimitWithIndicator M β reflOuter x (uh - uhe) uh
  have hu_tilde := isVectorBrokenPoly_tvbLimitWithIndicator hk M β reflOuter x (uh - uhe) huh
  have hρ_old : IsBrokenPoly k (uh 0) := (isVectorBrokenPoly_iff k uh).mp huh 0
  have hρ_new : IsBrokenPoly k (u_tilde 0) := (isVectorBrokenPoly_iff k u_tilde).mp hu_tilde 0
  have hE_int :=
    integral_tvbLimitWithIndicator_mul_r_sq M β reflOuter hx hbc.zero_le (uh - uhe) uh 2 j
  rw [wbTvbTecLimit_def, cellTotalEnergy_congr_zero_two G x g0 ΦR
    (u := uh) (v := ![uh 0, uh 1, uh 2]) rfl rfl j]
  exact cellTotalEnergy_tecCorrectEnergy G hx hbc ΦR hρ_old hρ_new (uh 1) (u_tilde 1)
    (uh 2) (u_tilde 2) hE_int

/-- **Exact global total energy conservation of `wbTvbTecLimit`**. -/
theorem globalTotalEnergy_wbTvbTecLimit {k : ℕ} (hk : 1 ≤ k) (M β G : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    (ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]} (huh : IsVectorBrokenPoly k uh)
    (uhe : Fin 3 → Fin N → ℝ[X]) :
    globalTotalEnergy G x g0 ΦR (wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe) =
      globalTotalEnergy G x g0 ΦR uh := by
  rw [globalTotalEnergy_def, globalTotalEnergy_def]
  exact Finset.sum_congr rfl fun j _ ↦
    cellTotalEnergy_wbTvbTecLimit hk M β G reflOuter hx hbc ΦR huh uhe j

/-- **Exact global integral total energy conservation of `wbTvbTecLimit`** across $[x_0, x_N]$. -/
theorem integral_totalEnergy_wbTvbTecLimit {k : ℕ} (hk : 1 ≤ k) (M β G : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    (ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]} (huh : IsVectorBrokenPoly k uh)
    (uhe : Fin 3 → Fin N → ℝ[X]) :
    let u_lim := wbTvbTecLimit M β G reflOuter x g0 ΦR uh uhe
    (∫ r in x 0..x (Fin.last N),
        (evalBrokenPoly x (u_lim 2) r +
          (1 / 2 : ℝ) * evalBrokenPoly x (u_lim 0) r * discretePotential G x g0 ΦR (u_lim 0) r) *
          r ^ 2) =
      ∫ r in x 0..x (Fin.last N),
        (evalBrokenPoly x (uh 2) r +
          (1 / 2 : ℝ) * evalBrokenPoly x (uh 0) r * discretePotential G x g0 ΦR (uh 0) r) *
          r ^ 2 := by
  intro u_lim
  have hu_lim := isVectorBrokenPoly_wbTvbTecLimit hk M β G reflOuter x g0 ΦR huh uhe
  rw [← globalTotalEnergy_eq_integral G hx hbc ΦR ((isVectorBrokenPoly_iff k u_lim).mp hu_lim 0),
    ← globalTotalEnergy_eq_integral G hx hbc ΦR ((isVectorBrokenPoly_iff k uh).mp huh 0)]
  exact globalTotalEnergy_wbTvbTecLimit hk M β G reflOuter hx hbc ΦR huh uhe

/-- Exact global total energy conservation of the standard `tvbTecLimit` operator. -/
theorem globalTotalEnergy_tvbTecLimit {k : ℕ} (hk : 1 ≤ k) (M β G : ℝ) (reflOuter : Bool)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    (ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]} (huh : IsVectorBrokenPoly k uh) :
    globalTotalEnergy G x g0 ΦR (tvbTecLimit M β G reflOuter x g0 ΦR uh) =
      globalTotalEnergy G x g0 ΦR uh :=
  globalTotalEnergy_wbTvbTecLimit hk M β G reflOuter hx hbc ΦR huh 0

end TotalEnergyConservingLimiter

/-! ### §4.3 Nontrivial explosion-inspired shock witness on a 2-cell spherical mesh -/

section ExplosionShockWitness

/-- Explicit 2-cell radial mesh $x = (0, 1, 2)$ starting at the spherical center $x_0 = 0$. -/
def explosionMesh : Fin 3 → ℝ := ![0, 1, 2]
lemma explosionMesh_def : explosionMesh = ![0, 1, 2] := rfl

/-- `explosionMesh` is a strictly increasing 1D interval mesh. -/
theorem isIntervalMesh_explosionMesh : IsIntervalMesh explosionMesh := by
  rw [isIntervalMesh_iff]; intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [explosionMesh_def]

/-- `explosionMesh` with central flux $g_0 = 0$ satisfies `ValidRadialPoissonBC`. -/
theorem validRadialPoissonBC_explosionMesh : ValidRadialPoissonBC explosionMesh 0 :=
  Or.inl ⟨rfl, rfl⟩

/-- Piecewise-linear ($k = 1$) conservative state on `explosionMesh` with zero initial momentum and
a 10-fold core overdensity and overpressure jump across $r = 1$, exhibiting a positive interior
slope overshoot $\rho_0(r) = 10 + 2r$, $E_0(r) = 100 + 20r$ on $K_0 = [0, 1]$ vs. ambient
$\rho_1(r) = 1$, $E_1(r) = 1$ on $K_1 = [1, 2]$. -/
noncomputable def explosionShockState : Fin 3 → Fin 2 → ℝ[X] :=
  ![![Polynomial.C 10 + Polynomial.C 2 * Polynomial.X, Polynomial.C 1],
    ![0, 0],
    ![Polynomial.C 100 + Polynomial.C 20 * Polynomial.X, Polynomial.C 1] ]
lemma explosionShockState_def :
    explosionShockState =
      ![![Polynomial.C 10 + Polynomial.C 2 * Polynomial.X, Polynomial.C 1],
        ![0, 0],
        ![Polynomial.C 100 + Polynomial.C 20 * Polynomial.X, Polynomial.C 1] ] := rfl

@[simp] private lemma explosionShockState_zero_zero :
    explosionShockState 0 0 = Polynomial.C 10 + Polynomial.C 2 * Polynomial.X := rfl
@[simp] private lemma explosionShockState_zero_one :
    explosionShockState 0 1 = Polynomial.C 1 := rfl
@[simp] private lemma explosionShockState_one (j : Fin 2) :
    explosionShockState 1 j = 0 := by fin_cases j <;> rfl
@[simp] private lemma explosionShockState_two_zero :
    explosionShockState 2 0 = Polynomial.C 100 + Polynomial.C 20 * Polynomial.X := rfl
@[simp] private lemma explosionShockState_two_one :
    explosionShockState 2 1 = Polynomial.C 1 := rfl

/-- `explosionShockState` belongs to `IsVectorBrokenPoly 1`. -/
theorem isVectorBrokenPoly_explosionShockState : IsVectorBrokenPoly 1 explosionShockState := by
  have hlin : ∀ a b : ℝ, Polynomial.C a + Polynomial.C b * Polynomial.X ∈
      Polynomial.degreeLE ℝ 1 := fun a b ↦ by
    have hC : ∀ c : ℝ, Polynomial.C c ∈ Polynomial.degreeLE ℝ 1 := fun c ↦
      Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by decide))
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.add_mem _ (hC a)
      (Submodule.smul_mem _ b (Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le))
  have hconst : ∀ c : ℝ, Polynomial.C c ∈ Polynomial.degreeLE ℝ 1 := fun c ↦
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by decide))
  rw [isVectorBrokenPoly_iff]; intro i; rw [isBrokenPoly_iff]; intro j
  fin_cases i <;> fin_cases j <;>
    first | exact hlin _ _ | exact hconst 1 | exact Submodule.zero_mem _

/-- Every cellwise evaluation of `explosionShockState` on its closed mesh cell is physically
admissible (`IsPhysicalEulerState 2`, with $\rho > 0$ and $p > 0$). -/
theorem isPhysicalEulerState_explosionShockState (j : Fin 2) {r : ℝ}
    (hr : r ∈ meshCell explosionMesh j) :
    IsPhysicalEulerState 2 (evalVectorCell explosionShockState j r) := by
  rw [meshCell_apply, Set.mem_Icc] at hr; rw [isPhysicalEulerState_iff]
  fin_cases j
  · have hr0 : 0 ≤ r := by simpa [explosionMesh_def] using hr.1
    refine ⟨by norm_num, ?_, ?_⟩
    · change 0 < (explosionShockState 0 0).eval r
      simp only [explosionShockState_zero_zero, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; linarith
    · rw [statePressure_def, stateInternalEnergy_def]
      change 0 < (2 - 1) * ((explosionShockState 2 0).eval r -
        (explosionShockState 1 0).eval r ^ 2 / (2 * (explosionShockState 0 0).eval r))
      simp only [explosionShockState_two_zero, explosionShockState_one,
        explosionShockState_zero_zero, Polynomial.eval_zero, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, sub_zero]; linarith
  · refine ⟨by norm_num, ?_, ?_⟩
    · change 0 < (explosionShockState 0 1).eval r; simp
    · rw [statePressure_def, stateInternalEnergy_def]
      change 0 < (2 - 1) * ((explosionShockState 2 1).eval r -
        (explosionShockState 1 1).eval r ^ 2 / (2 * (explosionShockState 0 1).eval r)); simp

private lemma explosionShockState_bwdSlope_zero :
    cellBackwardSlope explosionMesh explosionShockState 0 0 = 0 := by
  rw [cellBackwardSlope_of_zero explosionMesh explosionShockState rfl 0,
    reflectEulerState_zero, sub_self, zero_div]

/-- On the core cell $K_0 = [0, 1]$, `explosionShockState` exhibits a positive interior density
trace slope $+2$ alongside a negative forward finite-difference slope $-10$ across the shock at
$r = 1$, triggering `IsTroubledCell` under $M = 0$ and $\beta = \mathrm{pochikBeta}$. -/
theorem isTroubledCell_explosionShockState (reflOuter : Bool) :
    cellTraceSlope explosionMesh explosionShockState 0 0 = 2 ∧
      cellForwardSlope reflOuter explosionMesh explosionShockState 0 0 = -10 ∧
      IsTroubledCell 0 pochikBeta reflOuter explosionMesh explosionShockState 0 := by
  have hstep0 : meshStep explosionMesh 0 = 1 := by simp [meshStep_apply, explosionMesh_def]
  have hx0 : explosionMesh (0 : Fin 2).castSucc = 0 := rfl
  have hx1 : explosionMesh (0 : Fin 2).succ = 1 := rfl
  have htrace : cellTraceSlope explosionMesh explosionShockState 0 0 = 2 := by
    rw [cellTraceSlope_apply, cellRightTrace_apply, cellLeftTrace_apply, hstep0, hx0, hx1]
    simp only [explosionShockState_zero_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; norm_num
  have havg0 : cellStdAvg explosionMesh explosionShockState 0 0 = 11 := by
    rw [cellStdAvg_apply, scalarStdAvg_def, hstep0, div_one, hx0, hx1]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 10 * t + t ^ 2) ((explosionShockState 0 0).eval r) r := fun r _ ↦ by
      have hp : (explosionShockState 0 0).eval r = 10 + 2 * r := by simp
      rw [hp]; exact (((hasDerivAt_id r).const_mul (10 : ℝ)).fun_add
        (hasDerivAt_pow 2 r)).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (poly_eval_intervalIntegrable _ 0 1)]; norm_num
  have havg1 : cellStdAvg explosionMesh explosionShockState 1 0 = 1 := by
    rw [cellStdAvg_apply, explosionShockState_zero_one]
    exact scalarStdAvg_C isIntervalMesh_explosionMesh 1 1
  have hfwd : cellForwardSlope reflOuter explosionMesh explosionShockState 0 0 = -10 := by
    rw [cellForwardSlope_of_lt reflOuter explosionMesh explosionShockState (by decide) 0]
    change (cellStdAvg explosionMesh explosionShockState 1 0 -
      cellStdAvg explosionMesh explosionShockState 0 0) /
      (cellMidpoint explosionMesh 1 - cellMidpoint explosionMesh 0) = -10
    rw [havg1, havg0]; simp only [cellMidpoint_def, explosionMesh_def]; norm_num
  refine ⟨htrace, hfwd, ?_⟩
  rw [isTroubledCell_iff]; intro heq; have h0 := congrFun heq 0
  rw [tvbLimitedSlope_apply, htrace, explosionShockState_bwdSlope_zero, mul_zero,
    tvbMinmod_zero_M, minmod3_zero_right] at h0; norm_num at h0

/-- **Intended-domain shock-limiting theorem**: on `explosionShockState` ($N = 2$, $k = 1$,
$M = 0$, $\beta = \mathrm{pochikBeta} = 7 / 4$, $G = 1$, reflecting outer boundary), the combined
limiter `wbTvbTecLimit` genuinely modifies the oscillatory piecewise-linear state, remains in
`IsVectorBrokenPoly 1`, and conserves both global spherical mass and `globalTotalEnergy`. -/
theorem explosion_shock_wbTvbTecLimit_properties :
    let u_lim := wbTvbTecLimit 0 pochikBeta 1 true explosionMesh 0 0 explosionShockState 0
    u_lim ≠ explosionShockState ∧
      IsVectorBrokenPoly 1 u_lim ∧
      (∫ r in explosionMesh 0..explosionMesh (Fin.last 2),
          evalBrokenPoly explosionMesh (u_lim 0) r * r ^ 2) =
        (∫ r in explosionMesh 0..explosionMesh (Fin.last 2),
          evalBrokenPoly explosionMesh (explosionShockState 0) r * r ^ 2) ∧
      globalTotalEnergy 1 explosionMesh 0 0 u_lim =
        globalTotalEnergy 1 explosionMesh 0 0 explosionShockState := by
  intro u_lim
  have hx := isIntervalMesh_explosionMesh
  have hbc := validRadialPoissonBC_explosionMesh
  have huh := isVectorBrokenPoly_explosionShockState
  refine ⟨?_, isVectorBrokenPoly_wbTvbTecLimit le_rfl 0 pochikBeta 1 true explosionMesh 0 0 huh 0,
    global_mass_wbTvbTecLimit 0 pochikBeta 1 true hx hbc.zero_le 0 0 explosionShockState 0,
    globalTotalEnergy_wbTvbTecLimit le_rfl 0 pochikBeta 1 true hx hbc 0 huh 0⟩
  intro heq
  have htroubled := (isTroubledCell_explosionShockState true).2.2
  have hslope0 : tvbLimitedSlope 0 pochikBeta true explosionMesh explosionShockState 0 0 = 0 := by
    rw [tvbLimitedSlope_apply, explosionShockState_bwdSlope_zero, mul_zero, tvbMinmod_zero_M,
      minmod3_zero_right]
  have hpoly_eq : u_lim 0 0 = explosionShockState 0 0 := by rw [heq]
  have hu_lim_0 : u_lim 0 0 =
      Polynomial.C (cellRSqAvg explosionMesh explosionShockState 0 0) := by
    dsimp only [u_lim]
    rw [wbTvbTecLimit_apply_zero, sub_zero,
      tvbLimitWithIndicator_of_isTroubledCell explosionShockState htroubled 0, hslope0,
      linearReconstructPoly_zero_slope]
  rw [hu_lim_0] at hpoly_eq
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval 1 - p.eval 0) hpoly_eq
  simp only [Polynomial.eval_C, sub_self, explosionShockState_zero_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X] at heval
  norm_num at heval

end ExplosionShockWitness

end Papers.arxiv_2205_04448
