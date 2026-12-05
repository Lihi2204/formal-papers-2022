module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Sharma, Shilpa Sood, "Impact of
   Radiation and Slip Conditions on MHD Flow of Nanofluid Past an Exponentially Stretched
   Surface", arXiv:2211.04028, https://arxiv.org/abs/2211.04028. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04028.KellerBox
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockTridiagonal.Sweeping

import Mathlib.Tactic.FinCases

/-!
# Keller-Box Block-Tridiagonal System, Block LU Sweeping, and Newton Step

Formalizes the Cebeci–Bradshaw `5 × 5` block-tridiagonal system, block LU factorization, Thomas
solver, quadratic Newton residual decay, and a `J = 2` witness from Section 3.2.4 of Sharma and
Sood (`arXiv:2211.04028`) under standard Lean axioms.

## Main declarations

* Blocks: `kellerBlockD`, `paperBlockD1`, `kellerBlockE`, `kellerBlockF`, `kellerBlockTridiag`.
* Packing & bridge: `packKellerDelta`, `unpackKellerDelta`, `packKellerRHS`, `unpackKellerRHS`,
  `satisfiesLinearizedKellerBC_unpackKellerDelta`, `packKellerDelta_unpackKellerDelta`,
  `unpackKellerDelta_packKellerDelta`, `kellerBlockTridiag_mulVec_eq`,
  `kellerCellLinearMap_eq_iff_blockTridiag`.
* Block LU & sweep: `kellerAlpha`, `kellerBeta`, `kellerGamma`, `kellerLFactor`, `kellerUFactor`,
  `kellerBlockForward`, `kellerBlockBackward`, `kellerBlockSolve`, `kellerBlockTridiag_eq_L_mul_U`,
  `det_kellerBlockTridiag_eq_prod_alpha`, `isUnit_kellerBlockTridiag_of_isUnit_alpha`,
  `kellerLFactor_mulVec_eq_iff`, `kellerUFactor_mulVec_eq_iff`.
* Newton & witness: `kellerBlockSystem_solve_eq`, `kellerBlockSystem_unique`,
  `kellerNewtonStep_residual_bound`, `concreteBlockParams`, `concreteBlockGrid`,
  `concreteBlockState`, `concreteBlockWitness`.

## Source correspondence

* Section 3.2.4, Eqs. (28)–(30): `kellerBlockD`, `kellerBlockE`, `kellerBlockF`,
  `kellerBlockTridiag`, `packKellerDelta`, `unpackKellerDelta`,
  `kellerCellLinearMap_eq_iff_blockTridiag`, `kellerAlpha`, `kellerBeta`, `kellerGamma`,
  `kellerLFactor`, `kellerUFactor`, `kellerBlockTridiag_eq_L_mul_U`.
* Section 3.2.4, Eqs. (31)–(35): `kellerBlockForward`, `kellerBlockBackward`, `kellerBlockSolve`,
  `kellerBlockSystem_solve_eq`, `kellerNewtonStep_residual_bound`.

## Formalization Notes

* Section 3.2.4 prints `[D_1]` without `- A₁ λ` and `- δ` (`paperBlockD1` vs `kellerBlockD`).
* Section 3.2.4, Eq. (30) prints `[D_j][Γ_j] = [F_j]` (`j ≥ 2`) instead of `[α_j][Γ_j] = [F_j]`
  (`kellerAlpha_mul_kellerGamma`) and omits `[β_j] = [E_j]` (`kellerBeta`).
-/

@[expose] public section

namespace Papers.arxiv_2211_04028

open scoped Matrix
open PaperLib.Matrix

noncomputable section

/-! ### 1. Cebeci–Bradshaw `5 × 5` Blocks -/

/-- Diagonal `5 × 5` block `[D_k]` on `(m + 1)` cells with wall-slip/thermal-jump coupling. -/
def kellerBlockD (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (k : Fin (m + 1)) : Matrix (Fin 5) (Fin 5) ℝ := Fin.cases
  (Matrix.of ![![-(g.h 0 / 2) * (p.A1 * p.lam), 0, 1, 0, 0],
    ![-(p.A1 * p.lam + g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
    ![0, -(p.del + g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
    ![newtonD2 p g w 0 + newtonD6 p g w 0 * (p.A1 * p.lam), 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
    ![newtonE6 g w 0 * (p.A1 * p.lam), newtonE2 p g w 0 + newtonE8 g w 0 * p.del,
      newtonE3 g w 0, 0, newtonE1 p g w 0]])
  (fun j ↦ Matrix.of ![![-(g.h j.succ / 2), 0, 1, 0, 0], ![-1, 0, 0, -(g.h j.succ / 2), 0],
    ![0, -1, 0, 0, -(g.h j.succ / 2)],
    ![newtonD6 p g w j.succ, 0, newtonD3 g w j.succ, newtonD1 p g w j.succ, 0],
    ![newtonE6 g w j.succ, newtonE8 g w j.succ, newtonE3 g w j.succ, 0, newtonE1 p g w j.succ]]) k

/-- Definitional unfolding of `kellerBlockD`. -/
theorem kellerBlockD_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (k : Fin (m + 1)) : kellerBlockD p g w k = Fin.cases
  (Matrix.of ![![-(g.h 0 / 2) * (p.A1 * p.lam), 0, 1, 0, 0],
    ![-(p.A1 * p.lam + g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
    ![0, -(p.del + g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
    ![newtonD2 p g w 0 + newtonD6 p g w 0 * (p.A1 * p.lam), 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
    ![newtonE6 g w 0 * (p.A1 * p.lam), newtonE2 p g w 0 + newtonE8 g w 0 * p.del,
      newtonE3 g w 0, 0, newtonE1 p g w 0]])
  (fun j ↦ Matrix.of ![![-(g.h j.succ / 2), 0, 1, 0, 0], ![-1, 0, 0, -(g.h j.succ / 2), 0],
    ![0, -1, 0, 0, -(g.h j.succ / 2)],
    ![newtonD6 p g w j.succ, 0, newtonD3 g w j.succ, newtonD1 p g w j.succ, 0],
    ![newtonE6 g w j.succ, newtonE8 g w j.succ, newtonE3 g w j.succ, 0,
      newtonE1 p g w j.succ]]) k := rfl

/-- Initial diagonal block `kellerBlockD p g w 0`. -/
theorem kellerBlockD_zero (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) : kellerBlockD p g w 0 = Matrix.of ![
  ![-(g.h 0 / 2) * (p.A1 * p.lam), 0, 1, 0, 0],
  ![-(p.A1 * p.lam + g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
  ![0, -(p.del + g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
  ![newtonD2 p g w 0 + newtonD6 p g w 0 * (p.A1 * p.lam), 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
  ![newtonE6 g w 0 * (p.A1 * p.lam), newtonE2 p g w 0 + newtonE8 g w 0 * p.del,
    newtonE3 g w 0, 0, newtonE1 p g w 0]] := rfl

/-- Interior/final diagonal block `kellerBlockD p g w j.succ`. -/
theorem kellerBlockD_succ (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) : kellerBlockD p g w j.succ = Matrix.of ![
  ![-(g.h j.succ / 2), 0, 1, 0, 0], ![-1, 0, 0, -(g.h j.succ / 2), 0],
  ![0, -1, 0, 0, -(g.h j.succ / 2)],
  ![newtonD6 p g w j.succ, 0, newtonD3 g w j.succ, newtonD1 p g w j.succ, 0],
  ![newtonE6 g w j.succ, newtonE8 g w j.succ, newtonE3 g w j.succ, 0,
    newtonE1 p g w j.succ]] := Fin.cases_succ (i := j)

/-- Entrywise evaluation of `kellerBlockD`. -/
@[simp, grind =] theorem kellerBlockD_apply (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (k : Fin (m + 1)) (r c : Fin 5) :
    kellerBlockD p g w k r c = Fin.cases
  (![![-(g.h 0 / 2) * (p.A1 * p.lam), 0, 1, 0, 0],
    ![-(p.A1 * p.lam + g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
    ![0, -(p.del + g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
    ![newtonD2 p g w 0 + newtonD6 p g w 0 * (p.A1 * p.lam), 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
    ![newtonE6 g w 0 * (p.A1 * p.lam), newtonE2 p g w 0 + newtonE8 g w 0 * p.del,
      newtonE3 g w 0, 0, newtonE1 p g w 0]] : Fin 5 → Fin 5 → ℝ)
  (fun j ↦ (![![-(g.h j.succ / 2), 0, 1, 0, 0], ![-1, 0, 0, -(g.h j.succ / 2), 0],
    ![0, -1, 0, 0, -(g.h j.succ / 2)],
    ![newtonD6 p g w j.succ, 0, newtonD3 g w j.succ, newtonD1 p g w j.succ, 0],
    ![newtonE6 g w j.succ, newtonE8 g w j.succ, newtonE3 g w j.succ, 0,
      newtonE1 p g w j.succ]] : Fin 5 → Fin 5 → ℝ)) k r c := by induction k using Fin.cases with
  | zero => rfl
  | succ _ => rw [kellerBlockD_succ, Fin.cases_succ]; rfl

/-- Literal `[D_1]` printed in the paper without wall-slip/thermal-jump couplings (erratum). -/
def paperBlockD1 (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1)) :
    Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![0, 0, 1, 0, 0], ![-(g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
  ![0, -(g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
  ![newtonD2 p g w 0, 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
  ![0, newtonE2 p g w 0, newtonE3 g w 0, 0, newtonE1 p g w 0]]

/-- Definitional unfolding of `paperBlockD1`. -/
theorem paperBlockD1_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) : paperBlockD1 p g w = Matrix.of ![
  ![0, 0, 1, 0, 0], ![-(g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
  ![0, -(g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
  ![newtonD2 p g w 0, 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
  ![0, newtonE2 p g w 0, newtonE3 g w 0, 0, newtonE1 p g w 0]] := rfl

/-- Entrywise evaluation of `paperBlockD1`. -/
@[simp] theorem paperBlockD1_apply (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (r c : Fin 5) :
    paperBlockD1 p g w r c = (![![0, 0, 1, 0, 0], ![-(g.h 0 / 2), 0, 0, -(g.h 0 / 2), 0],
      ![0, -(g.h 0 / 2), 0, 0, -(g.h 0 / 2)],
      ![newtonD2 p g w 0, 0, newtonD3 g w 0, newtonD1 p g w 0, 0],
      ![0, newtonE2 p g w 0, newtonE3 g w 0, 0, newtonE1 p g w 0]] : Fin 5 → Fin 5 → ℝ) r c := rfl

/-- Whenever `p.A1 * p.lam ≠ 0`, `paperBlockD1` differs from `kellerBlockD p g w 0`. -/
theorem paperBlockD1_ne_kellerBlockD_zero {p : ODEParams} {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hslip : p.A1 * p.lam ≠ 0) :
    paperBlockD1 p g w ≠ kellerBlockD p g w 0 := by
  intro heq; have h00 := congr_fun (congr_fun heq 0) 0
  simp only [paperBlockD1_apply, kellerBlockD_apply, Fin.cases_zero, Fin.isValue,
    Matrix.cons_val_zero] at h00
  exact mul_ne_zero (neg_ne_zero.mpr (by linarith [g.h_pos 0])) hslip h00.symm

/-- Subdiagonal `5 × 5` block `[E_{j+2}]` on cell `j.succ` of the Cebeci–Bradshaw matrix. -/
def kellerBlockE (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (j : Fin m) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![0, 0, -1, 0, 0], ![0, 0, 0, -(g.h j.succ / 2), 0], ![0, 0, 0, 0, -(g.h j.succ / 2)],
  ![0, 0, newtonD4 g w j.succ, newtonD2 p g w j.succ, 0],
  ![0, 0, newtonE4 g w j.succ, 0, newtonE2 p g w j.succ]]

/-- Definitional unfolding of `kellerBlockE`. -/
theorem kellerBlockE_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) : kellerBlockE p g w j = Matrix.of ![
  ![0, 0, -1, 0, 0], ![0, 0, 0, -(g.h j.succ / 2), 0], ![0, 0, 0, 0, -(g.h j.succ / 2)],
  ![0, 0, newtonD4 g w j.succ, newtonD2 p g w j.succ, 0],
  ![0, 0, newtonE4 g w j.succ, 0, newtonE2 p g w j.succ]] := rfl

/-- Initial subdiagonal block `kellerBlockE p g w 0` for grids with at least two cells. -/
theorem kellerBlockE_zero (p : ODEParams) {n : ℕ} (g : KellerGrid (n + 2))
    (w : KellerState (n + 2)) : kellerBlockE p g w (0 : Fin (n + 1)) = Matrix.of ![
  ![0, 0, -1, 0, 0], ![0, 0, 0, -(g.h 1 / 2), 0], ![0, 0, 0, 0, -(g.h 1 / 2)],
  ![0, 0, newtonD4 g w 1, newtonD2 p g w 1, 0],
  ![0, 0, newtonE4 g w 1, 0, newtonE2 p g w 1]] := by simp [kellerBlockE_def, Fin.succ_zero_eq_one]

/-- Successor subdiagonal block `kellerBlockE p g w j.succ`. -/
theorem kellerBlockE_succ (p : ODEParams) {n : ℕ} (g : KellerGrid (n + 2))
    (w : KellerState (n + 2)) (j : Fin n) : kellerBlockE p g w j.succ = Matrix.of ![
  ![0, 0, -1, 0, 0], ![0, 0, 0, -(g.h j.succ.succ / 2), 0], ![0, 0, 0, 0, -(g.h j.succ.succ / 2)],
  ![0, 0, newtonD4 g w j.succ.succ, newtonD2 p g w j.succ.succ, 0],
  ![0, 0, newtonE4 g w j.succ.succ, 0, newtonE2 p g w j.succ.succ]] := rfl

/-- Entrywise evaluation of `kellerBlockE`. -/
@[simp, grind =] theorem kellerBlockE_apply (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) (r c : Fin 5) : kellerBlockE p g w j r c =
  (![![0, 0, -1, 0, 0], ![0, 0, 0, -(g.h j.succ / 2), 0], ![0, 0, 0, 0, -(g.h j.succ / 2)],
    ![0, 0, newtonD4 g w j.succ, newtonD2 p g w j.succ, 0],
    ![0, 0, newtonE4 g w j.succ, 0, newtonE2 p g w j.succ]] : Fin 5 → Fin 5 → ℝ) r c := rfl

/-- Superdiagonal `5 × 5` block `[F_{j+1}]` on cell `j.castSucc`. -/
def kellerBlockF (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (j : Fin m) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![-(g.h j.castSucc / 2), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
  ![newtonD5 p g w j.castSucc, 0, 0, 0, 0],
  ![newtonE5 g w j.castSucc, newtonE7 g w j.castSucc, 0, 0, 0]]

/-- Definitional unfolding of `kellerBlockF`. -/
theorem kellerBlockF_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) : kellerBlockF p g w j = Matrix.of ![
  ![-(g.h j.castSucc / 2), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
  ![newtonD5 p g w j.castSucc, 0, 0, 0, 0],
  ![newtonE5 g w j.castSucc, newtonE7 g w j.castSucc, 0, 0, 0]] := rfl

/-- Initial superdiagonal block `kellerBlockF p g w 0` for grids with at least two cells. -/
theorem kellerBlockF_zero (p : ODEParams) {n : ℕ} (g : KellerGrid (n + 2))
    (w : KellerState (n + 2)) : kellerBlockF p g w (0 : Fin (n + 1)) = Matrix.of ![
  ![-(g.h 0 / 2), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
  ![newtonD5 p g w 0, 0, 0, 0, 0], ![newtonE5 g w 0, newtonE7 g w 0, 0, 0, 0]] := by
  simp [kellerBlockF_def, Fin.castSucc_zero]

/-- Successor superdiagonal block `kellerBlockF p g w j.succ`. -/
theorem kellerBlockF_succ (p : ODEParams) {n : ℕ} (g : KellerGrid (n + 2))
    (w : KellerState (n + 2)) (j : Fin n) : kellerBlockF p g w j.succ = Matrix.of ![
  ![-(g.h j.succ.castSucc / 2), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
  ![newtonD5 p g w j.succ.castSucc, 0, 0, 0, 0],
  ![newtonE5 g w j.succ.castSucc, newtonE7 g w j.succ.castSucc, 0, 0, 0]] := rfl

/-- Entrywise evaluation of `kellerBlockF`. -/
@[simp, grind =] theorem kellerBlockF_apply (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) (r c : Fin 5) : kellerBlockF p g w j r c =
  (![![-(g.h j.castSucc / 2), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![newtonD5 p g w j.castSucc, 0, 0, 0, 0],
    ![newtonE5 g w j.castSucc, newtonE7 g w j.castSucc, 0, 0, 0]] : Fin 5 → Fin 5 → ℝ) r c := rfl

/-- Global `(m + 1) × (m + 1)` block-tridiagonal matrix `[D]` of `5 × 5` Cebeci–Bradshaw blocks. -/
def kellerBlockTridiag (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1)) :
    Matrix (Σ _ : Fin (m + 1), Fin 5) (Σ _ : Fin (m + 1), Fin 5) ℝ :=
  blockTridiag (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w)

/-- Definitional unfolding of `kellerBlockTridiag`. -/
theorem kellerBlockTridiag_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) : kellerBlockTridiag p g w =
      blockTridiag (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w) := rfl

/-! ### 2. Packing and Unpacking Maps -/

/-- Packs a discrete increment state `δ : KellerState (m + 1)` into the Cebeci–Bradshaw
block-vector ordering on `Σ _ : Fin (m + 1), Fin 5`. -/
def packKellerDelta {m : ℕ} (δ : KellerState (m + 1)) : (Σ _ : Fin (m + 1), Fin 5) → ℝ :=
  fun ⟨k, i⟩ ↦ Fin.cases (![kN δ 0, kO δ 0, kF δ 1, kN δ 1, kO δ 1])
    (fun j ↦ ![kM δ j.castSucc.succ, kTheta δ j.castSucc.succ,
      kF δ j.succ.succ, kN δ j.succ.succ, kO δ j.succ.succ]) k i
/-- Definitional unfolding of `packKellerDelta`. -/
theorem packKellerDelta_def {m : ℕ} (δ : KellerState (m + 1)) : packKellerDelta δ =
    fun ⟨k, i⟩ ↦ Fin.cases (![kN δ 0, kO δ 0, kF δ 1, kN δ 1, kO δ 1])
      (fun j ↦ ![kM δ j.castSucc.succ, kTheta δ j.castSucc.succ,
        kF δ j.succ.succ, kN δ j.succ.succ, kO δ j.succ.succ]) k i := rfl
/-- Initial block of `packKellerDelta`. -/
theorem packKellerDelta_zero {m : ℕ} (δ : KellerState (m + 1)) (i : Fin 5) :
    packKellerDelta δ ⟨0, i⟩ = ![kN δ 0, kO δ 0, kF δ 1, kN δ 1, kO δ 1] i := rfl
/-- Subsequent blocks of `packKellerDelta`. -/
theorem packKellerDelta_succ {m : ℕ} (δ : KellerState (m + 1)) (j : Fin m) (i : Fin 5) :
    packKellerDelta δ ⟨j.succ, i⟩ = ![kM δ j.castSucc.succ, kTheta δ j.castSucc.succ,
      kF δ j.succ.succ, kN δ j.succ.succ, kO δ j.succ.succ] i :=
  congr_fun (Fin.cases_succ (motive := fun _ ↦ Fin 5 → ℝ) (i := j)) i
/-- Pointwise evaluation of `packKellerDelta`. -/
@[simp, grind =] theorem packKellerDelta_apply {m : ℕ} (δ : KellerState (m + 1))
    (k : Fin (m + 1)) (i : Fin 5) :
    packKellerDelta δ ⟨k, i⟩ = Fin.cases (![kN δ 0, kO δ 0, kF δ 1, kN δ 1, kO δ 1] : Fin 5 → ℝ)
      (fun j ↦ (![kM δ j.castSucc.succ, kTheta δ j.castSucc.succ,
        kF δ j.succ.succ, kN δ j.succ.succ, kO δ j.succ.succ] : Fin 5 → ℝ)) k i := rfl

private lemma packKellerDelta_tail {m : ℕ} (δ : KellerState (m + 1)) (r : Fin (m + 1)) :
    packKellerDelta δ ⟨r, 2⟩ = kF δ r.succ ∧ packKellerDelta δ ⟨r, 3⟩ = kN δ r.succ ∧
      packKellerDelta δ ⟨r, 4⟩ = kO δ r.succ := by induction r using Fin.cases with
  | zero => simp [Fin.succ_zero_eq_one]
  | succ _ => simp

/-- Unpacks a block vector `v : (Σ _ : Fin (m + 1), Fin 5) → ℝ` into a `KellerState (m + 1)`
embedding the linearized wall and far-field boundary conditions. -/
def unpackKellerDelta (p : ODEParams) {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    KellerState (m + 1) :=
  Fin.cases ![0, p.A1 * p.lam * v ⟨0, 0⟩, v ⟨0, 0⟩, p.del * v ⟨0, 1⟩, v ⟨0, 1⟩]
    (Fin.lastCases ![v ⟨Fin.last m, 2⟩, 0, v ⟨Fin.last m, 3⟩, 0, v ⟨Fin.last m, 4⟩]
      fun j ↦ ![v ⟨j.castSucc, 2⟩, v ⟨j.succ, 0⟩, v ⟨j.castSucc, 3⟩,
        v ⟨j.succ, 1⟩, v ⟨j.castSucc, 4⟩])
/-- Definitional unfolding of `unpackKellerDelta`. -/
theorem unpackKellerDelta_def (p : ODEParams) {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerDelta p v =
      Fin.cases ![0, p.A1 * p.lam * v ⟨0, 0⟩, v ⟨0, 0⟩, p.del * v ⟨0, 1⟩, v ⟨0, 1⟩]
        (Fin.lastCases ![v ⟨Fin.last m, 2⟩, 0, v ⟨Fin.last m, 3⟩, 0, v ⟨Fin.last m, 4⟩]
          fun j ↦ ![v ⟨j.castSucc, 2⟩, v ⟨j.succ, 0⟩, v ⟨j.castSucc, 3⟩,
            v ⟨j.succ, 1⟩, v ⟨j.castSucc, 4⟩]) := rfl
/-- Wall node (`k = 0`) of `unpackKellerDelta`. -/
theorem unpackKellerDelta_zero (p : ODEParams) {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerDelta p v 0 =
      ![0, p.A1 * p.lam * v ⟨0, 0⟩, v ⟨0, 0⟩, p.del * v ⟨0, 1⟩, v ⟨0, 1⟩] := rfl
/-- Successor node `r.succ` of `unpackKellerDelta`. -/
theorem unpackKellerDelta_succ (p : ODEParams) {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ)
    (r : Fin (m + 1)) : unpackKellerDelta p v r.succ =
      Fin.lastCases ![v ⟨Fin.last m, 2⟩, 0, v ⟨Fin.last m, 3⟩, 0, v ⟨Fin.last m, 4⟩]
        (fun j ↦ ![v ⟨j.castSucc, 2⟩, v ⟨j.succ, 0⟩, v ⟨j.castSucc, 3⟩,
          v ⟨j.succ, 1⟩, v ⟨j.castSucc, 4⟩]) r := Fin.cases_succ (i := r)
/-- Far-field boundary node `Fin.last (m + 1)` of `unpackKellerDelta`. -/
theorem unpackKellerDelta_last (p : ODEParams) {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerDelta p v (Fin.last (m + 1)) =
      ![v ⟨Fin.last m, 2⟩, 0, v ⟨Fin.last m, 3⟩, 0, v ⟨Fin.last m, 4⟩] := by
  rw [← Fin.succ_last, unpackKellerDelta_succ, Fin.lastCases_last]
/-- Interior node `j.castSucc.succ` of `unpackKellerDelta`. -/
theorem unpackKellerDelta_castSucc_succ (p : ODEParams) {m : ℕ}
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) (j : Fin m) :
    unpackKellerDelta p v j.castSucc.succ = ![v ⟨j.castSucc, 2⟩, v ⟨j.succ, 0⟩,
      v ⟨j.castSucc, 3⟩, v ⟨j.succ, 1⟩, v ⟨j.castSucc, 4⟩] := by
  rw [unpackKellerDelta_succ, Fin.lastCases_castSucc]
/-- Pointwise evaluation of `unpackKellerDelta`. -/
@[simp, grind =] theorem unpackKellerDelta_apply (p : ODEParams) {m : ℕ}
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) (k : Fin (m + 2)) (i : Fin 5) :
    unpackKellerDelta p v k i =
      Fin.cases (![0, p.A1 * p.lam * v ⟨0, 0⟩, v ⟨0, 0⟩, p.del * v ⟨0, 1⟩, v ⟨0, 1⟩] : Fin 5 → ℝ)
        (Fin.lastCases
          (![v ⟨Fin.last m, 2⟩, 0, v ⟨Fin.last m, 3⟩, 0, v ⟨Fin.last m, 4⟩] : Fin 5 → ℝ)
          fun j ↦ (![v ⟨j.castSucc, 2⟩, v ⟨j.succ, 0⟩, v ⟨j.castSucc, 3⟩,
            v ⟨j.succ, 1⟩, v ⟨j.castSucc, 4⟩] : Fin 5 → ℝ)) k i := rfl

private lemma unpackKellerDelta_tail (p : ODEParams) {m : ℕ}
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) (r : Fin (m + 1)) :
    kF (unpackKellerDelta p v) r.succ = v ⟨r, 2⟩ ∧
      kN (unpackKellerDelta p v) r.succ = v ⟨r, 3⟩ ∧
      kO (unpackKellerDelta p v) r.succ = v ⟨r, 4⟩ := by
  induction r using Fin.lastCases with
  | last => refine ⟨by rw [kF_apply, Fin.succ_last, unpackKellerDelta_last]; rfl,
      by rw [kN_apply, Fin.succ_last, unpackKellerDelta_last]; rfl,
      by rw [kO_apply, Fin.succ_last, unpackKellerDelta_last]; rfl⟩
  | cast _ => refine ⟨by rw [kF_apply, unpackKellerDelta_castSucc_succ]; rfl,
      by rw [kN_apply, unpackKellerDelta_castSucc_succ]; rfl,
      by rw [kO_apply, unpackKellerDelta_castSucc_succ]; rfl⟩

/-- Packs a cell-wise right-hand side `rhs` onto `Σ _ : Fin (m + 1), Fin 5`. -/
def packKellerRHS {m : ℕ} (rhs : Fin (m + 1) → Fin 5 → ℝ) : (Σ _ : Fin (m + 1), Fin 5) → ℝ :=
  fun ⟨k, i⟩ ↦ rhs k i
/-- Definitional unfolding of `packKellerRHS`. -/
theorem packKellerRHS_def {m : ℕ} (rhs : Fin (m + 1) → Fin 5 → ℝ) :
    packKellerRHS rhs = fun ⟨k, i⟩ ↦ rhs k i := rfl
/-- Pointwise evaluation of `packKellerRHS`. -/
@[simp, grind =] theorem packKellerRHS_apply {m : ℕ} (rhs : Fin (m + 1) → Fin 5 → ℝ)
    (k : Fin (m + 1)) (i : Fin 5) : packKellerRHS rhs ⟨k, i⟩ = rhs k i := rfl

/-- Unpacks a block vector `v : (Σ _ : Fin (m + 1), Fin 5) → ℝ` into a cell-wise array. -/
def unpackKellerRHS {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) : Fin (m + 1) → Fin 5 → ℝ :=
  fun k i ↦ v ⟨k, i⟩
/-- Definitional unfolding of `unpackKellerRHS`. -/
theorem unpackKellerRHS_def {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerRHS v = fun k i ↦ v ⟨k, i⟩ := rfl
/-- Pointwise evaluation of `unpackKellerRHS`. -/
@[simp, grind =] theorem unpackKellerRHS_apply {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ)
    (k : Fin (m + 1)) (i : Fin 5) : unpackKellerRHS v k i = v ⟨k, i⟩ := rfl

/-- Right-inverse identity `packKellerRHS (unpackKellerRHS v) = v`. -/
@[simp] theorem packKellerRHS_unpackKellerRHS {m : ℕ} (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    packKellerRHS (unpackKellerRHS v) = v := rfl
/-- Left-inverse identity `unpackKellerRHS (packKellerRHS rhs) = rhs`. -/
@[simp] theorem unpackKellerRHS_packKellerRHS {m : ℕ} (rhs : Fin (m + 1) → Fin 5 → ℝ) :
    unpackKellerRHS (packKellerRHS rhs) = rhs := rfl

/-- Additivity of `packKellerRHS`. -/
theorem packKellerRHS_add {m : ℕ} (r₁ r₂ : Fin (m + 1) → Fin 5 → ℝ) :
    packKellerRHS (r₁ + r₂) = packKellerRHS r₁ + packKellerRHS r₂ := rfl
/-- Scalar homogeneity of `packKellerRHS`. -/
theorem packKellerRHS_smul {m : ℕ} (c : ℝ) (r : Fin (m + 1) → Fin 5 → ℝ) :
    packKellerRHS (c • r) = c • packKellerRHS r := rfl

/-- Additivity of `unpackKellerRHS`. -/
theorem unpackKellerRHS_add {m : ℕ} (v₁ v₂ : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerRHS (v₁ + v₂) = unpackKellerRHS v₁ + unpackKellerRHS v₂ := rfl
/-- Scalar homogeneity of `unpackKellerRHS`. -/
theorem unpackKellerRHS_smul {m : ℕ} (c : ℝ) (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerRHS (c • v) = c • unpackKellerRHS v := rfl

/-- Every unpacked state `unpackKellerDelta p v` satisfies `SatisfiesLinearizedKellerBC p`. -/
theorem satisfiesLinearizedKellerBC_unpackKellerDelta (p : ODEParams) {m : ℕ}
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) : SatisfiesLinearizedKellerBC p (unpackKellerDelta p v) :=
  (satisfiesLinearizedKellerBC_iff _ _).mpr ⟨rfl, rfl, rfl,
    by rw [kM_apply, unpackKellerDelta_last]; rfl,
    by rw [kTheta_apply, unpackKellerDelta_last]; rfl⟩

/-- Packing after unpacking recovers the original block vector `v`. -/
@[simp] theorem packKellerDelta_unpackKellerDelta (p : ODEParams) {m : ℕ}
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) : packKellerDelta (unpackKellerDelta p v) = v := by
  ext ⟨k, i⟩; induction k using Fin.cases with
  | zero =>
    fin_cases i
    · rw [packKellerDelta_zero, kN_apply, unpackKellerDelta_zero]; rfl
    · rw [packKellerDelta_zero, kO_apply, unpackKellerDelta_zero]; rfl
    · exact (packKellerDelta_tail _ 0).1.trans (unpackKellerDelta_tail p v 0).1
    · exact (packKellerDelta_tail _ 0).2.1.trans (unpackKellerDelta_tail p v 0).2.1
    · exact (packKellerDelta_tail _ 0).2.2.trans (unpackKellerDelta_tail p v 0).2.2
  | succ j =>
    fin_cases i
    · rw [packKellerDelta_succ, kM_apply, unpackKellerDelta_castSucc_succ]; rfl
    · rw [packKellerDelta_succ, kTheta_apply, unpackKellerDelta_castSucc_succ]; rfl
    · exact (packKellerDelta_tail _ j.succ).1.trans (unpackKellerDelta_tail p v j.succ).1
    · exact (packKellerDelta_tail _ j.succ).2.1.trans (unpackKellerDelta_tail p v j.succ).2.1
    · exact (packKellerDelta_tail _ j.succ).2.2.trans (unpackKellerDelta_tail p v j.succ).2.2

/-- Unpacking after packing recovers any `δ` satisfying `SatisfiesLinearizedKellerBC p δ`. -/
theorem unpackKellerDelta_packKellerDelta (p : ODEParams) {m : ℕ} (δ : KellerState (m + 1))
    (hδ : SatisfiesLinearizedKellerBC p δ) : unpackKellerDelta p (packKellerDelta δ) = δ := by
  rw [satisfiesLinearizedKellerBC_iff] at hδ; rcases hδ with ⟨hf0, hm0, hθ0, hml, hθl⟩
  ext k i; induction k using Fin.cases with
  | zero =>
    rw [unpackKellerDelta_zero]; fin_cases i
    · simpa [kF_apply] using hf0.symm
    · simpa [kM_apply, kN_apply] using hm0.symm
    · rfl
    · simpa [kTheta_apply, kO_apply] using hθ0.symm
    · rfl
  | succ r => induction r using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, unpackKellerDelta_last]; fin_cases i
      · exact (packKellerDelta_tail δ (Fin.last m)).1.trans (by rw [Fin.succ_last, kF_apply]; rfl)
      · simpa [kM_apply] using hml.symm
      · exact (packKellerDelta_tail δ (Fin.last m)).2.1.trans (by rw [Fin.succ_last, kN_apply]; rfl)
      · simpa [kTheta_apply] using hθl.symm
      · exact (packKellerDelta_tail δ (Fin.last m)).2.2.trans (by rw [Fin.succ_last, kO_apply]; rfl)
    | cast j =>
      rw [unpackKellerDelta_castSucc_succ]; fin_cases i
      · exact (packKellerDelta_tail δ j.castSucc).1.trans (by rw [kF_apply]; rfl)
      · exact (packKellerDelta_succ δ j 0).trans rfl
      · exact (packKellerDelta_tail δ j.castSucc).2.1.trans (by rw [kN_apply]; rfl)
      · exact (packKellerDelta_succ δ j 1).trans rfl
      · exact (packKellerDelta_tail δ j.castSucc).2.2.trans (by rw [kO_apply]; rfl)

/-- Additivity of `packKellerDelta`. -/
theorem packKellerDelta_add {m : ℕ} (δ₁ δ₂ : KellerState (m + 1)) :
    packKellerDelta (δ₁ + δ₂) = packKellerDelta δ₁ + packKellerDelta δ₂ := by
  ext ⟨k, i⟩; induction k using Fin.cases with
  | zero => fin_cases i <;> simp [kF_apply, kN_apply, kO_apply]
  | succ _ => fin_cases i <;> simp [kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply]

/-- Scalar homogeneity of `packKellerDelta`. -/
theorem packKellerDelta_smul {m : ℕ} (c : ℝ) (δ : KellerState (m + 1)) :
    packKellerDelta (c • δ) = c • packKellerDelta δ := by
  ext ⟨k, i⟩; induction k using Fin.cases with
  | zero => fin_cases i <;> simp [kF_apply, kN_apply, kO_apply]
  | succ _ => fin_cases i <;> simp [kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply]

/-- Additivity of `unpackKellerDelta`. -/
theorem unpackKellerDelta_add (p : ODEParams) {m : ℕ} (v₁ v₂ : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerDelta p (v₁ + v₂) = unpackKellerDelta p v₁ + unpackKellerDelta p v₂ := by
  ext k i; induction k using Fin.cases with
  | zero => simp only [Pi.add_apply, unpackKellerDelta_zero]; fin_cases i <;> simp <;> ring
  | succ r => induction r using Fin.lastCases with
    | last => simp only [Pi.add_apply, Fin.succ_last, unpackKellerDelta_last]; fin_cases i <;> simp
    | cast _ => simp only [Pi.add_apply, unpackKellerDelta_castSucc_succ]; fin_cases i <;> simp

/-- Scalar homogeneity of `unpackKellerDelta`. -/
theorem unpackKellerDelta_smul (p : ODEParams) {m : ℕ} (c : ℝ)
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) :
    unpackKellerDelta p (c • v) = c • unpackKellerDelta p v := by
  ext k i; induction k using Fin.cases with
  | zero => simp only [Pi.smul_apply, unpackKellerDelta_zero]; fin_cases i <;> simp <;> ring
  | succ r => induction r using Fin.lastCases with
    | last => simp only [Pi.smul_apply, Fin.succ_last, unpackKellerDelta_last]; fin_cases i <;> simp
    | cast _ => simp only [Pi.smul_apply, unpackKellerDelta_castSucc_succ]; fin_cases i <;> simp

/-! ### 3. Equivalence with `kellerCellLinearMap` -/

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma mulVec5_0 (a0 a1 a2 a3 a4 : ℝ) (r1 r2 r3 r4 : Fin 5 → ℝ) (v0 v1 v2 v3 v4 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3, a4], r1, r2, r3, r4] *ᵥ ![v0, v1, v2, v3, v4]) 0 =
      a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3 + a4 * v4 := by
  change ![a0, a1, a2, a3, a4] ⬝ᵥ _ = _; rw [dotProduct, Fin.sum_univ_five]; rfl
private lemma mulVec5_1 (a0 a1 a2 a3 a4 : ℝ) (r0 r2 r3 r4 : Fin 5 → ℝ) (v0 v1 v2 v3 v4 : ℝ) :
    (Matrix.of ![r0, ![a0, a1, a2, a3, a4], r2, r3, r4] *ᵥ ![v0, v1, v2, v3, v4]) 1 =
      a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3 + a4 * v4 := by
  change ![a0, a1, a2, a3, a4] ⬝ᵥ _ = _; rw [dotProduct, Fin.sum_univ_five]; rfl
private lemma mulVec5_2 (a0 a1 a2 a3 a4 : ℝ) (r0 r1 r3 r4 : Fin 5 → ℝ) (v0 v1 v2 v3 v4 : ℝ) :
    (Matrix.of ![r0, r1, ![a0, a1, a2, a3, a4], r3, r4] *ᵥ ![v0, v1, v2, v3, v4]) 2 =
      a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3 + a4 * v4 := by
  change (![r0, r1, ![a0, a1, a2, a3, a4], r3, r4] 2) ⬝ᵥ _ = _; simp [dotProduct, Fin.sum_univ_five]
private lemma mulVec5_3 (a0 a1 a2 a3 a4 : ℝ) (r0 r1 r2 r4 : Fin 5 → ℝ) (v0 v1 v2 v3 v4 : ℝ) :
    (Matrix.of ![r0, r1, r2, ![a0, a1, a2, a3, a4], r4] *ᵥ ![v0, v1, v2, v3, v4]) 3 =
      a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3 + a4 * v4 := by
  change (![r0, r1, r2, ![a0, a1, a2, a3, a4], r4] 3) ⬝ᵥ _ = _; simp [dotProduct, Fin.sum_univ_five]
private lemma mulVec5_4 (a0 a1 a2 a3 a4 : ℝ) (r0 r1 r2 r3 : Fin 5 → ℝ) (v0 v1 v2 v3 v4 : ℝ) :
    (Matrix.of ![r0, r1, r2, r3, ![a0, a1, a2, a3, a4]] *ᵥ ![v0, v1, v2, v3, v4]) 4 =
      a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3 + a4 * v4 := by
  change (![r0, r1, r2, r3, ![a0, a1, a2, a3, a4]] 4) ⬝ᵥ _ = _; simp [dotProduct, Fin.sum_univ_five]

private lemma packKellerDelta_rowVec {m : ℕ} (δ : KellerState (m + 1)) (r : Fin (m + 1)) :
    (fun s ↦ packKellerDelta δ ⟨r, s⟩) = ![packKellerDelta δ ⟨r, 0⟩,
      packKellerDelta δ ⟨r, 1⟩, δ r.succ 0, δ r.succ 2, δ r.succ 4] := by
  ext s; fin_cases s <;> first | rfl | exact (packKellerDelta_tail _ _).1 |
    exact (packKellerDelta_tail _ _).2.1 | exact (packKellerDelta_tail _ _).2.2

private lemma packKellerDelta_succVec {m : ℕ} (δ : KellerState (m + 1)) (j : Fin m) :
    (fun s ↦ packKellerDelta δ ⟨j.succ, s⟩) = ![δ j.castSucc.succ 1, δ j.castSucc.succ 3,
      δ j.succ.succ 0, δ j.succ.succ 2, δ j.succ.succ 4] := funext (packKellerDelta_succ δ j)

private lemma keller_row0 (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (k : Fin (m + 1)) : kellerCellLinearMap p g w k δ 0 =
      (δ k.succ 0 - δ k.castSucc 0) - g.h k * (δ k.succ 1 + δ k.castSucc 1) / 2 := rfl
private lemma keller_row1 (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (k : Fin (m + 1)) : kellerCellLinearMap p g w k δ 1 =
      (δ k.succ 1 - δ k.castSucc 1) - g.h k * (δ k.succ 2 + δ k.castSucc 2) / 2 := rfl
private lemma keller_row2 (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (k : Fin (m + 1)) : kellerCellLinearMap p g w k δ 2 =
      (δ k.succ 3 - δ k.castSucc 3) - g.h k * (δ k.succ 4 + δ k.castSucc 4) / 2 := rfl
private lemma keller_row3 (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (k : Fin (m + 1)) : kellerCellLinearMap p g w k δ 3 =
      newtonD1 p g w k * δ k.succ 2 + newtonD2 p g w k * δ k.castSucc 2 +
        newtonD3 g w k * δ k.succ 0 + newtonD4 g w k * δ k.castSucc 0 +
        newtonD5 p g w k * δ k.succ 1 + newtonD6 p g w k * δ k.castSucc 1 := rfl
private lemma keller_row4 (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (k : Fin (m + 1)) : kellerCellLinearMap p g w k δ 4 =
      newtonE1 p g w k * δ k.succ 4 + newtonE2 p g w k * δ k.castSucc 4 +
        newtonE3 g w k * δ k.succ 0 + newtonE4 g w k * δ k.castSucc 0 +
        newtonE5 g w k * δ k.succ 1 + newtonE6 g w k * δ k.castSucc 1 +
        newtonE7 g w k * δ k.succ 3 + newtonE8 g w k * δ k.castSucc 3 := rfl

/-- `kellerBlockTridiag p g w *ᵥ packKellerDelta δ` equals `kellerCellLinearMap p g w k δ`
whenever `SatisfiesLinearizedKellerBC p δ`. -/
theorem kellerBlockTridiag_mulVec_eq (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (hδ : SatisfiesLinearizedKellerBC p δ)
    (k : Fin (m + 1)) (i : Fin 5) :
    (kellerBlockTridiag p g w *ᵥ packKellerDelta δ) ⟨k, i⟩ = kellerCellLinearMap p g w k δ i := by
  rw [satisfiesLinearizedKellerBC_iff] at hδ; rcases hδ with ⟨hf0, hm0, hθ0, hml, hθl⟩
  simp only [kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply] at hf0 hm0 hθ0 hml hθl
  cases m with
  | zero =>
    obtain rfl : k = 0 := Fin.eq_zero k
    have hmv := congr_fun (blockTridiag_mulVec_zero_blocks
      (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w) (packKellerDelta δ)) i
    have hvec : (fun r ↦ packKellerDelta δ ⟨0, r⟩) = ![δ 0 2, δ 0 4, δ 1 0, δ 1 2, δ 1 4] :=
      funext (packKellerDelta_zero δ)
    have hm1 : δ 1 1 = 0 := hml; have hθ1 : δ 1 3 = 0 := hθl
    have hs0 : (0 : Fin 1).succ = 1 := rfl; have hc0 : (0 : Fin 1).castSucc = 0 := rfl
    rw [kellerBlockTridiag_def, hmv, kellerBlockD_zero, hvec]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · rw [mulVec5_0, keller_row0, hs0, hc0, hf0, hm0, hm1]; ring
    · rw [mulVec5_1, keller_row1, hs0, hc0, hm0, hm1]; ring
    · rw [mulVec5_2, keller_row2, hs0, hc0, hθ0, hθ1]; ring
    · rw [mulVec5_3, keller_row3, hs0, hc0, hf0, hm0, hm1]; ring
    · rw [mulVec5_4, keller_row4, hs0, hc0, hf0, hm0, hθ0, hm1, hθ1]; ring
  | succ n => induction k using Fin.cases with
    | zero =>
      have hv0 : (fun r ↦ packKellerDelta δ ⟨0, r⟩) = ![δ 0 2, δ 0 4, δ 1 0, δ 1 2, δ 1 4] :=
        funext (packKellerDelta_zero δ)
      have hs0 : (0 : Fin (n + 2)).succ = 1 := Fin.succ_zero_eq_one
      have hc0 : (0 : Fin (n + 2)).castSucc = 0 := Fin.castSucc_zero
      rw [kellerBlockTridiag_def, blockTridiag_mulVec_zero, kellerBlockD_zero,
        kellerBlockF_zero, hv0, packKellerDelta_succVec δ 0, Fin.castSucc_zero,
        Fin.succ_zero_eq_one]
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · rw [mulVec5_0, mulVec5_0, keller_row0, hs0, hc0, hf0, hm0]; ring
      · rw [mulVec5_1, mulVec5_1, keller_row1, hs0, hc0, hm0]; ring
      · rw [mulVec5_2, mulVec5_2, keller_row2, hs0, hc0, hθ0]; ring
      · rw [mulVec5_3, mulVec5_3, keller_row3, hs0, hc0, hf0, hm0]; ring
      · rw [mulVec5_4, mulVec5_4, keller_row4, hs0, hc0, hf0, hm0, hθ0]; ring
    | succ r => induction r using Fin.lastCases with
      | last =>
        have hlast_eq : Fin.last (n + 1) = (Fin.last n).succ := (Fin.succ_last n).symm
        have hs1' : (Fin.last n).succ.succ = Fin.last (n + 2) := by simp [Fin.succ_last]
        have hc1' : (Fin.last n).succ.castSucc = (Fin.last n).castSucc.succ := rfl
        rw [Fin.succ_last, kellerBlockTridiag_def, blockTridiag_mulVec_last, hlast_eq,
          kellerBlockD_succ, kellerBlockE_def, packKellerDelta_rowVec δ (Fin.last n).castSucc,
          packKellerDelta_succVec δ (Fin.last n)]
        rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
        · rw [mulVec5_0, mulVec5_0, keller_row0, hs1', hc1', hml]; ring
        · rw [mulVec5_1, mulVec5_1, keller_row1, hs1', hc1', hml]; ring
        · rw [mulVec5_2, mulVec5_2, keller_row2, hs1', hc1', hθl]; ring
        · rw [mulVec5_3, mulVec5_3, keller_row3, hs1', hc1', hml]; ring
        · rw [mulVec5_4, mulVec5_4, keller_row4, hs1', hc1', hml, hθl]; ring
      | cast j =>
        have hfc : j.succ.castSucc = j.castSucc.succ := Fin.castSucc_succ j
        have hcc : j.castSucc.castSucc.succ = j.castSucc.succ.castSucc := rfl
        rw [kellerBlockTridiag_def, blockTridiag_mulVec_castSucc_succ,
          kellerBlockD_succ, kellerBlockE_def, kellerBlockF_def,
          packKellerDelta_rowVec δ j.castSucc.castSucc, packKellerDelta_succVec δ j.castSucc,
          packKellerDelta_succVec δ j.succ]
        rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
        · rw [mulVec5_0, mulVec5_0, mulVec5_0, keller_row0, hfc, hcc]; ring
        · rw [mulVec5_1, mulVec5_1, mulVec5_1, keller_row1, hfc, hcc]; ring
        · rw [mulVec5_2, mulVec5_2, mulVec5_2, keller_row2, hfc, hcc]; ring
        · rw [mulVec5_3, mulVec5_3, mulVec5_3, keller_row3, hfc, hcc]; ring
        · rw [mulVec5_4, mulVec5_4, mulVec5_4, keller_row4, hfc, hcc]; ring

/-- Equivalence between `kellerCellLinearMap p g w k δ = rhs k` and
`kellerBlockTridiag p g w *ᵥ packKellerDelta δ = packKellerRHS rhs`. -/
theorem kellerCellLinearMap_eq_iff_blockTridiag (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (rhs : Fin (m + 1) → Fin 5 → ℝ)
    (hδ : SatisfiesLinearizedKellerBC p δ) :
    (∀ k : Fin (m + 1), kellerCellLinearMap p g w k δ = rhs k) ↔
      kellerBlockTridiag p g w *ᵥ packKellerDelta δ = packKellerRHS rhs := by
  constructor
  · intro h; ext ⟨k, i⟩; rw [kellerBlockTridiag_mulVec_eq p g w δ hδ k i, h k, packKellerRHS_apply]
  · intro h k; ext i; rw [← kellerBlockTridiag_mulVec_eq p g w δ hδ k i, h, packKellerRHS_apply]

/-! ### 4. Block LU Factorization, Sweeping Thomas Solver, and Newton Residual Decay -/

/-- Forward-sweeping `5 × 5` diagonal Schur pivot `[α_k]` of `kellerBlockTridiag`. -/
def kellerAlpha (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1)) :
    Fin (m + 1) → Matrix (Fin 5) (Fin 5) ℝ :=
  blockTridiagSchur (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w)

/-- Definitional unfolding of `kellerAlpha`. -/
theorem kellerAlpha_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1)) :
    kellerAlpha p g w =
      blockTridiagSchur (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w) := rfl

/-- Subdiagonal block `[β_{j+2}] = [E_{j+2}]` of `[L]`. -/
def kellerBeta (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (j : Fin m) : Matrix (Fin 5) (Fin 5) ℝ := kellerBlockE p g w j

/-- Definitional unfolding of `kellerBeta`. -/
theorem kellerBeta_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (j : Fin m) : kellerBeta p g w j = kellerBlockE p g w j := rfl

/-- Superdiagonal block `[Γ_{j+1}] = [α_{j+1}]⁻¹ [F_{j+1}]` of `[U]`. -/
def kellerGamma (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (j : Fin m) : Matrix (Fin 5) (Fin 5) ℝ :=
  (kellerAlpha p g w j.castSucc)⁻¹ * kellerBlockF p g w j

/-- Definitional unfolding of `kellerGamma`. -/
theorem kellerGamma_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (j : Fin m) :
    kellerGamma p g w j = (kellerAlpha p g w j.castSucc)⁻¹ * kellerBlockF p g w j := rfl

/-- Initial Schur pivot identity `α₀ = D₀`. -/
@[simp] theorem kellerAlpha_zero (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) : kellerAlpha p g w 0 = kellerBlockD p g w 0 :=
  blockTridiagSchur_zero _ _ _

/-- Schur-complement recurrence `α_{j+1} = D_{j+1} - β_j Γ_j`. -/
@[simp] theorem kellerAlpha_succ (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) : kellerAlpha p g w j.succ =
      kellerBlockD p g w j.succ - kellerBeta p g w j * kellerGamma p g w j := by
  rw [kellerAlpha_def, blockTridiagSchur_succ, kellerBeta_def, kellerGamma_def,
    Matrix.mul_assoc]; rfl

/-- Pivot elimination identity `α_j Γ_j = F_j` when `α_j` is invertible. -/
theorem kellerAlpha_mul_kellerGamma (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (j : Fin m) (hα : IsUnit (kellerAlpha p g w j.castSucc)) :
    kellerAlpha p g w j.castSucc * kellerGamma p g w j = kellerBlockF p g w j := by
  rw [kellerGamma_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hα), Matrix.one_mul]

/-- Block lower bidiagonal factor `[L]` with diagonal `α_k` and subdiagonal `β_j`. -/
def kellerLFactor (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1)) :
    Matrix (Σ _ : Fin (m + 1), Fin 5) (Σ _ : Fin (m + 1), Fin 5) ℝ :=
  blockTridiag (kellerAlpha p g w) (kellerBeta p g w) (fun _ ↦ 0)

/-- Definitional unfolding of `kellerLFactor`. -/
theorem kellerLFactor_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) : kellerLFactor p g w =
      blockTridiag (kellerAlpha p g w) (kellerBeta p g w) (fun _ ↦ 0) := rfl

/-- Unit block upper bidiagonal factor `[U]` with superdiagonal blocks `Γ_j`. -/
def kellerUFactor (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1)) :
    Matrix (Σ _ : Fin (m + 1), Fin 5) (Σ _ : Fin (m + 1), Fin 5) ℝ :=
  blockTridiagUnitUpper (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w)

/-- Definitional unfolding of `kellerUFactor`. -/
theorem kellerUFactor_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) : kellerUFactor p g w =
      blockTridiagUnitUpper (kellerBlockD p g w) (kellerBlockE p g w)
        (kellerBlockF p g w) := rfl

/-- Forward sweep `[G]` solving `[L][G] = [T]`. -/
def kellerBlockForward (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (rhs : Fin (m + 1) → Fin 5 → ℝ) : Fin (m + 1) → Fin 5 → ℝ :=
  blockTridiagForward (kellerAlpha p g w) (kellerBeta p g w) rhs

/-- Definitional unfolding of `kellerBlockForward`. -/
theorem kellerBlockForward_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (rhs : Fin (m + 1) → Fin 5 → ℝ) : kellerBlockForward p g w rhs =
      blockTridiagForward (kellerAlpha p g w) (kellerBeta p g w) rhs := rfl

/-- Initial forward-sweep vector `G₀ = α₀⁻¹ T₀`. -/
@[simp] theorem kellerBlockForward_zero (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (rhs : Fin (m + 1) → Fin 5 → ℝ) :
    kellerBlockForward p g w rhs 0 = (kellerAlpha p g w 0)⁻¹ *ᵥ rhs 0 :=
  blockTridiagForward_zero _ _ _

/-- Forward-sweep recurrence `G_{j+1} = α_{j+1}⁻¹ (T_{j+1} - β_j G_j)`. -/
@[simp] theorem kellerBlockForward_succ (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (rhs : Fin (m + 1) → Fin 5 → ℝ) (j : Fin m) :
    kellerBlockForward p g w rhs j.succ = (kellerAlpha p g w j.succ)⁻¹ *ᵥ
      (rhs j.succ - kellerBeta p g w j *ᵥ kellerBlockForward p g w rhs j.castSucc) :=
  blockTridiagForward_succ _ _ _ j

/-- Backward substitution `[δ]` solving `[U][δ] = [G]`. -/
def kellerBlockBackward (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (y : Fin (m + 1) → Fin 5 → ℝ) : Fin (m + 1) → Fin 5 → ℝ :=
  blockTridiagBackward (kellerAlpha p g w) (kellerBlockF p g w) y

/-- Definitional unfolding of `kellerBlockBackward`. -/
theorem kellerBlockBackward_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (y : Fin (m + 1) → Fin 5 → ℝ) : kellerBlockBackward p g w y =
      blockTridiagBackward (kellerAlpha p g w) (kellerBlockF p g w) y := rfl

/-- Terminal backward-substitution vector `δ_{m+1} = G_{m+1}`. -/
@[simp] theorem kellerBlockBackward_last (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (y : Fin (m + 1) → Fin 5 → ℝ) :
    kellerBlockBackward p g w y (Fin.last m) = y (Fin.last m) :=
  blockTridiagBackward_last _ _ _

/-- Backward-substitution recurrence `δ_j = G_j - Γ_j δ_{j+1}`. -/
@[simp] theorem kellerBlockBackward_castSucc (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (y : Fin (m + 1) → Fin 5 → ℝ) (j : Fin m) :
    kellerBlockBackward p g w y j.castSucc =
      y j.castSucc - kellerGamma p g w j *ᵥ kellerBlockBackward p g w y j.succ := by
  rw [kellerBlockBackward_def, blockTridiagBackward_castSucc, kellerGamma_def,
    Matrix.mulVec_mulVec]

/-- Complete forward/backward block Thomas solver for `kellerBlockTridiag p g w`. -/
def kellerBlockSolve (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1)) (w : KellerState (m + 1))
    (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) : (Σ _ : Fin (m + 1), Fin 5) → ℝ :=
  blockTridiagSolve (kellerBlockD p g w) (kellerBlockE p g w) (kellerBlockF p g w) v

/-- Definitional unfolding of `kellerBlockSolve`. -/
theorem kellerBlockSolve_def (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ) : kellerBlockSolve p g w v =
      blockTridiagSolve (kellerBlockD p g w) (kellerBlockE p g w)
        (kellerBlockF p g w) v := rfl

/-- Blockwise evaluation of `kellerBlockSolve` via backward and forward sweeps. -/
@[simp, grind =] theorem kellerBlockSolve_apply (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (v : (Σ _ : Fin (m + 1), Fin 5) → ℝ)
    (k : Fin (m + 1)) (i : Fin 5) : kellerBlockSolve p g w v ⟨k, i⟩ =
      kellerBlockBackward p g w (kellerBlockForward p g w (fun j r ↦ v ⟨j, r⟩)) k i :=
  blockTridiagSolve_apply _ _ _ _ _ _

private lemma kellerLFactor_mulVec_forward (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k))
    (rhs : (Σ _ : Fin (m + 1), Fin 5) → ℝ) : kellerLFactor p g w *ᵥ
      (fun ⟨k, i⟩ ↦ kellerBlockForward p g w (fun j r ↦ rhs ⟨j, r⟩) k i) = rhs := by
  let y : (Σ _ : Fin (m + 1), Fin 5) → ℝ :=
    fun ⟨k, i⟩ ↦ kellerBlockForward p g w (fun j r ↦ rhs ⟨j, r⟩) k i
  have hy0 : (fun r ↦ y ⟨0, r⟩) = (kellerAlpha p g w 0)⁻¹ *ᵥ fun r ↦ rhs ⟨0, r⟩ :=
    funext fun r ↦ kellerBlockForward_zero p g w (fun j s ↦ rhs ⟨j, s⟩) ▸ rfl
  ext ⟨k, i⟩; cases m with
  | zero =>
    obtain rfl : k = 0 := Fin.eq_zero k
    have hmv := congr_fun (blockTridiag_mulVec_zero_blocks
      (kellerAlpha p g w) (kellerBeta p g w) (fun _ ↦ 0) y) i
    rw [kellerLFactor_def, hmv, hy0, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hα 0)), Matrix.one_mulVec]
  | succ n => induction k using Fin.cases with
    | zero =>
      rw [kellerLFactor_def, blockTridiag_mulVec_zero, hy0, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hα 0)),
        Matrix.one_mulVec, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    | succ r => induction r using Fin.lastCases with
      | last =>
        have hyl : (fun s ↦ y ⟨Fin.last (n + 1), s⟩) =
            (kellerAlpha p g w (Fin.last (n + 1)))⁻¹ *ᵥ (fun s ↦ rhs ⟨Fin.last (n + 1), s⟩ -
              (kellerBeta p g w (Fin.last n) *ᵥ fun t ↦ y ⟨(Fin.last n).castSucc, t⟩) s) := by
          ext s; change kellerBlockForward p g w (fun a b ↦ rhs ⟨a, b⟩) (Fin.last n).succ s = _
          rw [kellerBlockForward_succ, Fin.succ_last]; rfl
        rw [Fin.succ_last, kellerLFactor_def, blockTridiag_mulVec_last, hyl,
          Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hα (Fin.last (n + 1)))),
          Matrix.one_mulVec]; ring
      | cast j =>
        have hyj : (fun s ↦ y ⟨j.castSucc.succ, s⟩) =
            (kellerAlpha p g w j.castSucc.succ)⁻¹ *ᵥ (fun s ↦ rhs ⟨j.castSucc.succ, s⟩ -
              (kellerBeta p g w j.castSucc *ᵥ fun t ↦ y ⟨j.castSucc.castSucc, t⟩) s) := by
          ext s; change kellerBlockForward p g w (fun a b ↦ rhs ⟨a, b⟩) j.castSucc.succ s = _
          rw [kellerBlockForward_succ]; rfl
        rw [kellerLFactor_def, blockTridiag_mulVec_castSucc_succ, hyj, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hα j.castSucc.succ)),
          Matrix.one_mulVec, Matrix.zero_mulVec, Pi.zero_apply, add_zero]; ring

private lemma kellerLFactor_eq_mul (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k)) :
    kellerLFactor p g w = blockTridiagUnitLower (kellerBlockD p g w)
      (kellerBlockE p g w) (kellerBlockF p g w) * Matrix.blockDiagonal' (kellerAlpha p g w) := by
  let M := blockTridiagUnitLower (kellerBlockD p g w) (kellerBlockE p g w)
      (kellerBlockF p g w) * Matrix.blockDiagonal' (kellerAlpha p g w)
  have hcol : ∀ j, kellerLFactor p g w *ᵥ Pi.single j (1 : ℝ) = M *ᵥ Pi.single j (1 : ℝ) := by
    intro j; have hm := (blockTridiagUnitLower_mul_blockDiagonal'_mulVec_eq_iff hα
      (y := Pi.single j (1 : ℝ)) (f := M *ᵥ Pi.single j (1 : ℝ))).mp rfl
    have hfor := kellerLFactor_mulVec_forward p g w hα (M *ᵥ Pi.single j (1 : ℝ))
    have hfun : (fun ⟨k, i⟩ ↦ kellerBlockForward p g w (fun a r ↦ (M *ᵥ Pi.single j 1) ⟨a, r⟩)
      k i) = Pi.single j (1 : ℝ) := hm.symm
    rwa [hfun] at hfor
  ext i j; have hij := congr_fun (hcol j) i; simp only [Matrix.mulVec, dotProduct] at hij
  rwa [Fintype.sum_eq_single j (fun x hx ↦ by simp [Pi.single_eq_of_ne hx]),
    Fintype.sum_eq_single j (fun x hx ↦ by simp [Pi.single_eq_of_ne hx]),
    Pi.single_eq_same, mul_one, mul_one] at hij

/-- **Block LU factorization** `[D] = [L][U]` of `kellerBlockTridiag` for invertible pivots. -/
theorem kellerBlockTridiag_eq_L_mul_U (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k)) :
    kellerBlockTridiag p g w = kellerLFactor p g w * kellerUFactor p g w := by
  rw [kellerBlockTridiag_def, blockTridiag_eq_mul_blockDiagonal'_mul hα,
    ← kellerAlpha_def, ← kellerLFactor_eq_mul p g w hα, ← kellerUFactor_def]

/-- **Determinant product formula**: `(kellerBlockTridiag p g w).det = ∏ k, (α_k).det`. -/
theorem det_kellerBlockTridiag_eq_prod_alpha (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k)) :
    (kellerBlockTridiag p g w).det = ∏ k : Fin (m + 1), (kellerAlpha p g w k).det :=
  det_blockTridiag_eq_prod_schur hα

/-- Nonsingularity of `kellerBlockTridiag` from invertibility of every Schur pivot `α_k`. -/
theorem isUnit_kellerBlockTridiag_of_isUnit_alpha (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k)) :
    IsUnit (kellerBlockTridiag p g w) := isUnit_blockTridiag_of_isUnit_schur hα

/-- **Forward sweep characterization**: `[L] y = rhs` iff `y` is given by `kellerBlockForward`. -/
theorem kellerLFactor_mulVec_eq_iff (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k))
    {y rhs : (Σ _ : Fin (m + 1), Fin 5) → ℝ} : kellerLFactor p g w *ᵥ y = rhs ↔
      y = fun ⟨k, i⟩ ↦ kellerBlockForward p g w (fun j r ↦ rhs ⟨j, r⟩) k i := by
  rw [kellerLFactor_eq_mul p g w hα, kellerAlpha_def,
    blockTridiagUnitLower_mul_blockDiagonal'_mulVec_eq_iff hα]; rfl

/-- **Backward substitution characterization**: `[U] u = y` iff `u` equals `kellerBlockBackward`. -/
theorem kellerUFactor_mulVec_eq_iff (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) {u y : (Σ _ : Fin (m + 1), Fin 5) → ℝ} :
    kellerUFactor p g w *ᵥ u = y ↔
      u = fun ⟨k, i⟩ ↦ kellerBlockBackward p g w (fun j r ↦ y ⟨j, r⟩) k i := by
  rw [kellerUFactor_def, blockTridiagUnitUpper_mulVec_eq_iff, kellerBlockBackward_def,
    kellerAlpha_def]

/-- **Existence of block-Thomas Newton increment** under invertible Schur pivots. -/
theorem kellerBlockSystem_solve_eq (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (rhs : Fin (m + 1) → Fin 5 → ℝ)
    (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k)) :
    let δ := unpackKellerDelta p (kellerBlockSolve p g w (packKellerRHS rhs))
    SatisfiesLinearizedKellerBC p δ ∧
      ∀ k : Fin (m + 1), kellerCellLinearMap p g w k δ = rhs k := by
  intro δ; have hbc : SatisfiesLinearizedKellerBC p δ :=
    satisfiesLinearizedKellerBC_unpackKellerDelta p _
  have hmv : kellerBlockTridiag p g w *ᵥ packKellerDelta δ = packKellerRHS rhs := by
    rw [packKellerDelta_unpackKellerDelta p _, kellerBlockTridiag_def, kellerBlockSolve_def]
    exact blockTridiag_mulVec_blockTridiagSolve hα (packKellerRHS rhs)
  exact ⟨hbc, (kellerCellLinearMap_eq_iff_blockTridiag p g w δ rhs hbc).mpr hmv⟩

/-- **Uniqueness of block-Thomas Newton increment** under invertible Schur pivots. -/
theorem kellerBlockSystem_unique (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w δ : KellerState (m + 1)) (rhs : Fin (m + 1) → Fin 5 → ℝ)
    (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k))
    (hδ : SatisfiesLinearizedKellerBC p δ)
    (hlin : ∀ k : Fin (m + 1), kellerCellLinearMap p g w k δ = rhs k) :
    δ = unpackKellerDelta p (kellerBlockSolve p g w (packKellerRHS rhs)) := by
  have hmv := (kellerCellLinearMap_eq_iff_blockTridiag p g w δ rhs hδ).mp hlin
  rw [← unpackKellerDelta_packKellerDelta p δ hδ, (blockTridiag_mulVec_eq_iff hα).mp hmv,
    ← kellerBlockSolve_def]

/-- **Newton step residual decay**: under invertible Schur pivots and `SatisfiesKellerBC p w`,
the block Thomas update `δ` for `-kellerCellResidual p g w` preserves BCs and leaves quadratic
residual bounded by `g.h k * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2`. -/
theorem kellerNewtonStep_residual_bound (p : ODEParams) {m : ℕ} (g : KellerGrid (m + 1))
    (w : KellerState (m + 1)) (hw : SatisfiesKellerBC p w)
    (hα : ∀ k : Fin (m + 1), IsUnit (kellerAlpha p g w k)) :
    let δ : KellerState (m + 1) := unpackKellerDelta p
      (kellerBlockSolve p g w (packKellerRHS fun j ↦ -kellerCellResidual p g w j))
    SatisfiesLinearizedKellerBC p δ ∧ SatisfiesKellerBC p (w + δ) ∧
      (∀ k : Fin (m + 1), kellerCellLinearMap p g w k δ = -kellerCellResidual p g w k) ∧
      ∀ k : Fin (m + 1),
        ‖kellerCellResidual p g (w + δ) k‖ ≤ g.h k * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2 := by
  intro δ; obtain ⟨hbc, hlin⟩ :=
    kellerBlockSystem_solve_eq p g w (fun j ↦ -kellerCellResidual p g w j) hα
  refine ⟨hbc, satisfiesKellerBC_add_of_linearBC hw hbc, hlin, fun k ↦ ?_⟩
  have hadd := kellerCellResidual_add_eq p g w δ k
  rw [hlin k, add_neg_cancel, zero_add] at hadd; rw [hadd]; exact kellerCellQuadError_bound p g δ k

/-! ### 5. Concrete Non-Degenerate `J = 2` (`m = 1`) Witness -/

/-- Strictly positive parameters `(A₁ = K = Fr = M = C_θ = S = λ = δ = 1)` for `J = 2`. -/
def concreteBlockParams : ODEParams where
  A1 := 1; K := 1; Fr := 1; M := 1; Cθ := 1; S := 1; lam := 1; del := 1

/-- Uniform `2`-cell computational grid (`h = 1`) for the concrete `J = 2` witness. -/
def concreteBlockGrid : KellerGrid 2 where h := fun _ ↦ 1; h_pos := fun _ ↦ zero_lt_one

/-- Initial discrete state on `concreteBlockGrid` satisfying `SatisfiesKellerBC`. -/
def concreteBlockState : KellerState 2 := ![![1, 1, 0, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0]]

private def concreteAlpha0Inv : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![0, -(2 / 5 : ℝ), 0, -(2 / 15 : ℝ), 0],
  ![0, (2 / 105 : ℝ), -(4 / 7 : ℝ), (2 / 315 : ℝ), -(4 / 21 : ℝ)],
  ![1, -(1 / 5 : ℝ), 0, -(1 / 15 : ℝ), 0], ![0, -(4 / 5 : ℝ), 0, (2 / 5 : ℝ), 0],
  ![0, -(2 / 35 : ℝ), -(2 / 7 : ℝ), -(2 / 105 : ℝ), (4 / 7 : ℝ)]]

private def concreteAlpha1Inv : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![0, -(15 / 38 : ℝ), 0, -(5 / 38 : ℝ), 0],
  ![0, (16 / 513 : ℝ), -(7 / 9 : ℝ), (16 / 1539 : ℝ), -(7 / 27 : ℝ)],
  ![1, -(31 / 76 : ℝ), 0, -(31 / 228 : ℝ), 0], ![0, -(1 / 2 : ℝ), 0, (1 / 2 : ℝ), 0],
  ![0, -(8 / 513 : ℝ), -(1 / 9 : ℝ), -(8 / 1539 : ℝ), (17 / 27 : ℝ)]]

private lemma concreteAlpha_isUnit : ∀ k : Fin 2,
    IsUnit (kellerAlpha concreteBlockParams concreteBlockGrid concreteBlockState k) := by
  let p := concreteBlockParams; let g := concreteBlockGrid; let w := concreteBlockState
  have hD0 : kellerBlockD p g w 0 = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 1, 0, 0], ![-(3 / 2 : ℝ), 0, 0, -(1 / 2 : ℝ), 0],
      ![0, -(3 / 2 : ℝ), 0, 0, -(1 / 2 : ℝ)], ![-3, 0, 0, 3 / 2, 0],
      ![-(1 / 4 : ℝ), -(3 / 4 : ℝ), 0, 0, 3 / 2]] := by
    rw [kellerBlockD_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [newtonD1_def,
      newtonD2_def, newtonD3_def, newtonD5_def, newtonD6_def, newtonE1_def, newtonE2_def,
      newtonE3_def, newtonE5_def, newtonE6_def, newtonE7_def, newtonE8_def, p, g, w,
      concreteBlockParams, concreteBlockGrid, concreteBlockState] <;> norm_num
  have h0mul : kellerAlpha p g w 0 * concreteAlpha0Inv = 1 := by
    rw [kellerAlpha_zero, hD0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, concreteAlpha0Inv] <;> norm_num
  have h0unit : IsUnit (kellerAlpha p g w 0) := by
    have hdet : (kellerAlpha p g w 0).det * concreteAlpha0Inv.det = 1 :=
      by rw [← Matrix.det_mul, h0mul, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)
  have hD1 : kellerBlockD p g w (0 : Fin 1).succ = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 1, 0, 0], ![-1, 0, 0, -(1 / 2 : ℝ), 0], ![0, -1, 0, 0, -(1 / 2 : ℝ)],
      ![-1, 0, 0, 3 / 2, 0], ![0, 0, 0, 0, 3 / 2]] := by
    rw [kellerBlockD_succ]; ext i j; fin_cases i <;> fin_cases j <;> simp [newtonD1_def,
      newtonD3_def, newtonD6_def, newtonD5_def, newtonE1_def, newtonE3_def, newtonE6_def,
      newtonE5_def, newtonE8_def, newtonE7_def, p, g, w, concreteBlockParams, concreteBlockGrid,
      concreteBlockState] <;> norm_num
  have hE0 : kellerBlockE p g w 0 = Matrix.of ![
      ![0, 0, -1, 0, 0], ![0, 0, 0, -(1 / 2 : ℝ), 0], ![0, 0, 0, 0, -(1 / 2 : ℝ)],
      ![0, 0, 0, -(1 / 2 : ℝ), 0], ![0, 0, 0, 0, -(1 / 2 : ℝ)]] := by
    rw [kellerBlockE_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [newtonD4_def,
      newtonD3_def, newtonD2_def, newtonD1_def, newtonE4_def, newtonE3_def, newtonE2_def,
      newtonE1_def, p, g, w, concreteBlockParams, concreteBlockGrid,
      concreteBlockState] <;> norm_num
  have hF0 : kellerBlockF p g w 0 = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![-(5 / 2 : ℝ), 0, 0, 0, 0], ![-(1 / 4 : ℝ), -(1 / 4 : ℝ), 0, 0, 0]] := by
    rw [kellerBlockF_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [newtonD5_def,
      newtonE5_def, newtonE7_def, p, g, w, concreteBlockParams, concreteBlockGrid,
      concreteBlockState] <;> norm_num
  have hG0 : kellerGamma p g w 0 = Matrix.of ![
      ![-(1 / 15 : ℝ), 0, 0, 0, 0], ![16 / 315, -(11 / 21 : ℝ), 0, 0, 0],
      ![-(8 / 15 : ℝ), 0, 0, 0, 0], ![-(9 / 5 : ℝ), 0, 0, 0, 0],
      ![-(16 / 105 : ℝ), -(3 / 7 : ℝ), 0, 0, 0]] := by
    rw [kellerGamma_def, Fin.castSucc_zero, Matrix.inv_eq_right_inv h0mul, hF0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, concreteAlpha0Inv] <;> norm_num
  have hA1 : kellerAlpha p g w (0 : Fin 1).succ = Matrix.of ![
      ![-(31 / 30 : ℝ), 0, 1, 0, 0], ![-(19 / 10 : ℝ), 0, 0, -(1 / 2 : ℝ), 0],
      ![-(8 / 105 : ℝ), -(17 / 14 : ℝ), 0, 0, -(1 / 2 : ℝ)], ![-(19 / 10 : ℝ), 0, 0, 3 / 2, 0],
      ![-(8 / 105 : ℝ), -(3 / 14 : ℝ), 0, 0, 3 / 2]] := by
    rw [kellerAlpha_succ, kellerBeta_def, hD1, hE0, hG0]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have h1mul : kellerAlpha p g w 1 * concreteAlpha1Inv = 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, hA1]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, concreteAlpha1Inv] <;> norm_num
  have h1unit : IsUnit (kellerAlpha p g w 1) := by
    have hdet : (kellerAlpha p g w 1).det * concreteAlpha1Inv.det = 1 :=
      by rw [← Matrix.det_mul, h1mul, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)
  intro k; fin_cases k <;> [exact h0unit; exact h1unit]

/-- **Concrete non-degenerate `J = 2` (`m = 1`) block-solver witness**: positive parameters, BCs,
nonzero residual, invertible Schur pivots (`α₀`, `α₁`), `[D] = [L][U]`, nonzero Newton update `δ`,
failure of `paperBlockD1`, and the quadratic Newton residual bound. -/
theorem concreteBlockWitness :
    let p := concreteBlockParams; let g := concreteBlockGrid; let w := concreteBlockState
    let δ := unpackKellerDelta p
      (kellerBlockSolve p g w (packKellerRHS fun j ↦ -kellerCellResidual p g w j))
    0 < p.A1 ∧ 0 < p.Cθ ∧ 0 < p.K ∧ 0 < p.M ∧ 0 < p.lam ∧ 0 < p.del ∧
      SatisfiesKellerBC p w ∧ kellerCellResidual p g w 0 ≠ 0 ∧
      paperBlockD1 p g w ≠ kellerBlockD p g w 0 ∧ (∀ k : Fin 2, IsUnit (kellerAlpha p g w k)) ∧
      kellerBlockTridiag p g w = kellerLFactor p g w * kellerUFactor p g w ∧
      SatisfiesLinearizedKellerBC p δ ∧ SatisfiesKellerBC p (w + δ) ∧ δ ≠ 0 ∧
      (∀ k : Fin 2, kellerCellLinearMap p g w k δ = -kellerCellResidual p g w k) ∧
      ∀ k : Fin 2, ‖kellerCellResidual p g (w + δ) k‖ ≤ g.h k * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2 := by
  intro p g w δ
  have hpos : 0 < p.A1 ∧ 0 < p.Cθ ∧ 0 < p.K ∧ 0 < p.M ∧ 0 < p.lam ∧ 0 < p.del :=
    by simp only [p, concreteBlockParams]; norm_num
  have hbc : SatisfiesKellerBC p w := by
    rw [satisfiesKellerBC_iff]; simp [p, w, concreteBlockParams, concreteBlockState,
      kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply]
  have hr0 : kellerCellResidual p g w 0 ≠ 0 := by
    intro hzero; have h1 := congr_fun hzero 1
    simp only [kellerCellResidual_apply_one, Pi.zero_apply, kM_apply, kN_apply, g, w,
      concreteBlockGrid, concreteBlockState, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; norm_num at h1
  have hpD1 : paperBlockD1 p g w ≠ kellerBlockD p g w 0 :=
    paperBlockD1_ne_kellerBlockD_zero g w (by simp [p, concreteBlockParams])
  have hLU := kellerBlockTridiag_eq_L_mul_U p g w concreteAlpha_isUnit
  obtain ⟨hδbc, hwδbc, hlin, hquad⟩ :=
    kellerNewtonStep_residual_bound p g w hbc concreteAlpha_isUnit
  have hδne : δ ≠ 0 := by
    intro h0; have hlin0 := hlin 0; change kellerCellLinearMap p g w 0 δ = _ at hlin0
    rw [h0, map_zero] at hlin0; exact hr0 (neg_eq_zero.mp hlin0.symm)
  exact ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2,
    hbc, hr0, hpD1, concreteAlpha_isUnit, hLU, hδbc, hwδbc, hδne, hlin, hquad⟩

end

end Papers.arxiv_2211_04028
