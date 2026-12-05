module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03682.SpaceTimeAndWENO
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.HierarchicalSplitting

import PaperLib.NumericalAnalysis.TimeIntegration.CarryoverStrang
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Point Reconstruction, SSP-RK3 Evolution, and 2D/4th-Order Splitting

Formalization of Sections 2.3 (Algorithm 2), 2.4, 2.5, and Appendix B of Nakao–Chen–Qiu
(`ELRKFV_paper.tex:241-410, 1654-1668`):

1. **Algorithm 2 point-value limits** (`ELRKFV_paper.tex:241-252`): left/right interface limits
   `alg2LeftLimit` (`R_j(x_{j+1/2})`) and `alg2RightLimit` (`R_j(x_{j-1/2})`) on auxiliary
   uniform averages, normalized `±1/2` evaluation, constant reproduction, and ideal-weight reduction
   to `weno5LinearFlux`.
2. **1D SSP-RK3 evolution and Remark 1** (`ELRKFV_paper.tex:254-277`, `\eqref{SSPRK3}`):
   periodic flux difference conservation, `sspRK3Stage0/1/2` and `sspRK3CellIntegralStep`,
   equivalence to `shuOsherStages` and `shuOsherRK3Tableau.stageOut`, strong stability via
   `shuOsherRK3_strong_stability`, non-autonomous and autonomous periodic mass conservation, and
   exact zero-speed reduction to `eulerianSSPRK3Step`.
3. **2D Fubini identities, Gauss–Legendre bridge, and Algorithms 3–4**
   (`ELRKFV_paper.tex:279-410`): `(2.19)` Fubini identities between `cellAvg2D`, `xIntervalAvg`,
   and `yIntervalAvg`; `\eqref{intervaltocell1}` Gauss–Legendre bridge and polynomial exactness;
   Algorithm 3 (`alg3CellToXInterval`, `alg3CellToYInterval`) with exact recovery for `2 ≤ M`/`K`;
   and Algorithm 4 (`alg4XSweep`, `alg4YSweep`, `strangELRKFVStep`) with 2D mass conservation.
4. **Appendix B fourth-order Forest–Ruth / Yoshida splitting** (`ELRKFV_paper.tex:1654-1668`):
   explicit 7-stage `yoshida7StageStep`, equivalence to `yoshidaTripleStep`, step-size properties,
   and invariant preservation.
-/

public section

namespace Papers.arxiv_2204_03682

open MeasureTheory Filter Set Polynomial
open NumericalAnalysis NumericalAnalysis.FiniteVolume Quadrature HierarchicalSplitting

/-! ### 1. Algorithm 2: Point-Value Limits from Auxiliary Uniform Averages -/

section Algorithm2PointLimits

/-- Algorithm 2 left limit `R_j(x_{j+1/2})` approximating `u(x̃_{j+1/2}^-, t)` on `ZMod N`. -/
noncomputable def alg2LeftLimit {N : ℕ} (a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (uTilde : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  reconCellEval a dx
    (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N)) (fun k : ℤ ↦ uTilde (k : ZMod N)))
    (j.val : ℤ) (gridFace a dx (j.val : ℤ))

lemma alg2LeftLimit_def {N : ℕ} (a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (uTilde : ZMod N → ℝ) (j : ZMod N) :
    alg2LeftLimit a dx εWENO lam si uTilde j =
      reconCellEval a dx
        (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N))
          (fun k : ℤ ↦ uTilde (k : ZMod N)))
        (j.val : ℤ) (gridFace a dx (j.val : ℤ)) := by rfl

/-- Algorithm 2 right limit `R_j(x_{j-1/2})` approximating `u(x̃_{j-1/2}^+, t)` on `ZMod N`. -/
noncomputable def alg2RightLimit {N : ℕ} (a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (uTilde : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  reconCellEval a dx
    (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N)) (fun k : ℤ ↦ uTilde (k : ZMod N)))
    (j.val : ℤ) (gridFace a dx ((j.val : ℤ) - 1))

lemma alg2RightLimit_def {N : ℕ} (a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (uTilde : ZMod N → ℝ) (j : ZMod N) :
    alg2RightLimit a dx εWENO lam si uTilde j =
      reconCellEval a dx
        (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N))
          (fun k : ℤ ↦ uTilde (k : ZMod N)))
        (j.val : ℤ) (gridFace a dx ((j.val : ℤ) - 1)) := by rfl

/-- When `dx ≠ 0`, `alg2LeftLimit` evaluates the normalized cell polynomial at `η = 1 / 2`. -/
theorem alg2LeftLimit_eq_eval_half {N : ℕ} (a : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (εWENO : ℝ)
    (lam : Fin 4 → ℝ) (si : ZMod N → Fin 4 → ℝ) (uTilde : ZMod N → ℝ) (j : ZMod N) :
    alg2LeftLimit a dx εWENO lam si uTilde j =
      (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N))
        (fun k : ℤ ↦ uTilde (k : ZMod N)) (j.val : ℤ)).eval (1 / 2) := by
  rw [alg2LeftLimit_def, reconCellEval_apply, gridFace_apply, gridCellCenter_eq]
  congr 1
  field_simp [hdx]
  ring

/-- When `dx ≠ 0`, `alg2RightLimit` evaluates the normalized cell polynomial at `η = -1 / 2`. -/
theorem alg2RightLimit_eq_eval_neg_half {N : ℕ} (a : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (εWENO : ℝ)
    (lam : Fin 4 → ℝ) (si : ZMod N → Fin 4 → ℝ) (uTilde : ZMod N → ℝ) (j : ZMod N) :
    alg2RightLimit a dx εWENO lam si uTilde j =
      (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N))
        (fun k : ℤ ↦ uTilde (k : ZMod N)) (j.val : ℤ)).eval (-1 / 2) := by
  rw [alg2RightLimit_def, reconCellEval_apply, gridFace_apply, gridCellCenter_eq,
    Int.cast_sub, Int.cast_one]
  congr 1
  field_simp [hdx]
  ring

/-- Exact constant reproduction of `alg2LeftLimit` and `alg2RightLimit`. -/
theorem alg2_const_reproduction {N : ℕ} (a dx : ℝ) {εWENO : ℝ} (hε : 0 < εWENO)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) {si : ZMod N → Fin 4 → ℝ} (hsi : ∀ j l, 0 ≤ si j l)
    (c : ℝ) (j : ZMod N) :
    alg2LeftLimit a dx εWENO lam si (fun _ ↦ c) j = c ∧
      alg2RightLimit a dx εWENO lam si (fun _ ↦ c) j = c := by
  have hpoly : wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si (k : ZMod N)) (fun _ ↦ c) (j.val : ℤ) =
      C c := by
    rw [wenoAOCellPoly_def]
    have hst : cellStencil5 (fun _ : ℤ ↦ c) (j.val : ℤ) = fun _ ↦ c := by
      rw [cellStencil5_def]
      ext m; fin_cases m <;> rfl
    rw [hst]
    exact wenoAO53Poly_const hlam hsum hlam0 hε (hsi _) c
  exact ⟨by rw [alg2LeftLimit_def, reconCellEval_apply, hpoly, eval_C],
    by rw [alg2RightLimit_def, reconCellEval_apply, hpoly, eval_C]⟩

/-- When smoothness indicators vanish (`wenoZTau (si j) = 0`) and `dx ≠ 0`, `alg2LeftLimit`
reduces identically to the fifth-order linear WENO interface flux `weno5LinearFlux`. -/
theorem alg2LeftLimit_of_tau_zero {N : ℕ} [NeZero N] (a : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (εWENO : ℝ) {lam : Fin 4 → ℝ} (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0)
    {si : ZMod N → Fin 4 → ℝ} (j : ZMod N) (htau : wenoZTau (si j) = 0)
    (uTilde : ZMod N → ℝ) :
    alg2LeftLimit a dx εWENO lam si uTilde j =
      weno5LinearFlux
        ![uTilde (j - 2), uTilde (j - 1), uTilde j, uTilde (j + 1), uTilde (j + 2)] := by
  have htau' : wenoZTau (si ((j.val : ℤ) : ZMod N)) = 0 := by simpa using htau
  have hst : cellStencil5 (fun k : ℤ ↦ uTilde (k : ZMod N)) (j.val : ℤ) =
      ![uTilde (j - 2), uTilde (j - 1), uTilde j, uTilde (j + 1), uTilde (j + 2)] := by
    rw [cellStencil5_def]
    ext m
    fin_cases m <;> simp
  rw [alg2LeftLimit_eq_eval_half a hdx, wenoAOCellPoly_def,
    wenoAO53Poly_of_tau_zero hsum hlam0 htau', hst, weno5CentralPoly_eval_half]

end Algorithm2PointLimits

/-! ### 2. 1D SSP-RK3 Evolution, Mass Conservation, and Remark 1 -/

section SSPRK3Evolution

/-- Periodic discrete flux difference `-(Fhat j - Fhat (j - 1))` on cell `I_j`. -/
def periodicFluxDiff {N : ℕ} (Fhat : ZMod N → ℝ) (j : ZMod N) : ℝ := -(Fhat j - Fhat (j - 1))

lemma periodicFluxDiff_def {N : ℕ} (Fhat : ZMod N → ℝ) :
    periodicFluxDiff Fhat = fun j ↦ -(Fhat j - Fhat (j - 1)) := by rfl

@[simp, grind =] lemma periodicFluxDiff_apply {N : ℕ} (Fhat : ZMod N → ℝ) (j : ZMod N) :
    periodicFluxDiff Fhat j = Fhat (j - 1) - Fhat j := by
  rw [periodicFluxDiff_def]; ring

/-- Discrete periodic mass conservation of `periodicFluxDiff`: the sum over all cells vanishes. -/
theorem sum_periodicFluxDiff_eq_zero {N : ℕ} [NeZero N] (Fhat : ZMod N → ℝ) :
    ∑ j : ZMod N, periodicFluxDiff Fhat j = 0 := by
  simp only [periodicFluxDiff_apply, Finset.sum_sub_distrib]
  have hshift : ∑ j : ZMod N, Fhat (j - 1) = ∑ j : ZMod N, Fhat j :=
    Fintype.sum_equiv (Equiv.addRight (-1)) (fun j ↦ Fhat (j - 1)) Fhat
      fun j ↦ by simp [sub_eq_add_neg]
  rw [hshift, sub_self]

/-- Stage 0 cell integrals `Δx̃_j^{(0)} ũ_j^{(0)} = U0 j` in `\eqref{SSPRK3}`. -/
def sspRK3Stage0 {N : ℕ} (U0 : ZMod N → ℝ) : ZMod N → ℝ := U0

lemma sspRK3Stage0_def {N : ℕ} (U0 : ZMod N → ℝ) : sspRK3Stage0 U0 = U0 := by rfl

@[simp, grind =] lemma sspRK3Stage0_apply {N : ℕ} (U0 : ZMod N → ℝ) (j : ZMod N) :
    sspRK3Stage0 U0 j = U0 j := by rfl

/-- Stage 1 cell integrals `Δx̃_j^{(1)} ũ_j^{(1)}` in `\eqref{SSPRK3}` at time `tn`. -/
def sspRK3Stage1 {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) : ZMod N → ℝ :=
  U0 + dt • periodicFluxDiff (Fhat tn U0)

lemma sspRK3Stage1_def {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ)
    (U0 : ZMod N → ℝ) :
    sspRK3Stage1 Fhat tn dt U0 = U0 + dt • periodicFluxDiff (Fhat tn U0) := by rfl

@[simp, grind =] lemma sspRK3Stage1_apply {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) (j : ZMod N) :
    sspRK3Stage1 Fhat tn dt U0 j = U0 j + dt * (Fhat tn U0 (j - 1) - Fhat tn U0 j) := by
  simp [sspRK3Stage1_def]

/-- Stage 2 cell integrals in `\eqref{SSPRK3}` using stage times `tn` and `tn + dt`. -/
noncomputable def sspRK3Stage2 {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) : ZMod N → ℝ :=
  let U1 := sspRK3Stage1 Fhat tn dt U0
  U0 + (dt / 4) • (periodicFluxDiff (Fhat tn U0) + periodicFluxDiff (Fhat (tn + dt) U1))

lemma sspRK3Stage2_def {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ)
    (U0 : ZMod N → ℝ) :
    sspRK3Stage2 Fhat tn dt U0 = U0 + (dt / 4) • (periodicFluxDiff (Fhat tn U0) +
      periodicFluxDiff (Fhat (tn + dt) (sspRK3Stage1 Fhat tn dt U0))) := by rfl

@[simp, grind =] lemma sspRK3Stage2_apply {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) (j : ZMod N) :
    sspRK3Stage2 Fhat tn dt U0 j =
      U0 j + dt / 4 * (Fhat tn U0 (j - 1) - Fhat tn U0 j +
        (Fhat (tn + dt) (sspRK3Stage1 Fhat tn dt U0) (j - 1) -
          Fhat (tn + dt) (sspRK3Stage1 Fhat tn dt U0) j)) := by
  rw [sspRK3Stage2_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicFluxDiff_apply]

/-- Full 3-stage SSP-RK3 cell-integral update `Δx_j ū_j^{n+1}` in `\eqref{SSPRK3}` using stage
times `tn`, `tn + dt`, and `tn + dt / 2`. -/
noncomputable def sspRK3CellIntegralStep {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) : ZMod N → ℝ :=
  let U1 := sspRK3Stage1 Fhat tn dt U0
  let U2 := sspRK3Stage2 Fhat tn dt U0
  U0 + (2 * dt / 3) • periodicFluxDiff (Fhat (tn + dt / 2) U2) +
    (dt / 6) • (periodicFluxDiff (Fhat tn U0) + periodicFluxDiff (Fhat (tn + dt) U1))

lemma sspRK3CellIntegralStep_def {N : ℕ} (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    sspRK3CellIntegralStep Fhat tn dt U0 =
      U0 + (2 * dt / 3) • periodicFluxDiff (Fhat (tn + dt / 2) (sspRK3Stage2 Fhat tn dt U0)) +
        (dt / 6) • (periodicFluxDiff (Fhat tn U0) +
          periodicFluxDiff (Fhat (tn + dt) (sspRK3Stage1 Fhat tn dt U0))) := by rfl

@[simp, grind =] lemma sspRK3CellIntegralStep_apply {N : ℕ}
    (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ) (U0 : ZMod N → ℝ) (j : ZMod N) :
    sspRK3CellIntegralStep Fhat tn dt U0 j =
      U0 j + 2 * dt / 3 * (Fhat (tn + dt / 2) (sspRK3Stage2 Fhat tn dt U0) (j - 1) -
          Fhat (tn + dt / 2) (sspRK3Stage2 Fhat tn dt U0) j) +
        dt / 6 * (Fhat tn U0 (j - 1) - Fhat tn U0 j +
          (Fhat (tn + dt) (sspRK3Stage1 Fhat tn dt U0) (j - 1) -
            Fhat (tn + dt) (sspRK3Stage1 Fhat tn dt U0) j)) := by
  rw [sspRK3CellIntegralStep_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicFluxDiff_apply]

private lemma shuOsher_rk3_stage1_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u0 : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u0 1 = u0 + dt • L u0 := by
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u0)) 1
  rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_one_zero,
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 1),
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2)] at hsol
  simpa [Fin.isValue, Fin.val_zero, shuOsherStages_zero] using hsol.symm

private lemma shuOsher_rk3_stage2_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u0 : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u0 2 =
      u0 + (dt / 4) • (L u0 + L (u0 + dt • L u0)) := by
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u0)) 2
  rw [Fin.sum_univ_three, shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3))] at hsol
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsher_rk3_stage1_eq, zero_smul, add_zero] at hsol
  rw [← hsol]
  module

private lemma shuOsher_rk3_stage3_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u0 : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u0 3 =
      u0 + (2 * dt / 3) • L (u0 + (dt / 4) • (L u0 + L (u0 + dt • L u0))) +
        (dt / 6) • (L u0 + L (u0 + dt • L u0)) := by
  rw [shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply, Fin.sum_univ_three,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsher_rk3_stage1_eq, shuOsher_rk3_stage2_eq]
  module

/-- Equivalence of all four autonomous `\eqref{SSPRK3}` stages `0, 1, 2, 3` with
`shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`. -/
theorem sspRK3Stage_eq_shuOsherStages {N : ℕ} (Fhat0 : (ZMod N → ℝ) → ZMod N → ℝ)
    (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    let L := fun U ↦ periodicFluxDiff (Fhat0 U)
    sspRK3Stage0 U0 = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U0 0 ∧
      sspRK3Stage1 (fun _ ↦ Fhat0) tn dt U0 =
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U0 1 ∧
      sspRK3Stage2 (fun _ ↦ Fhat0) tn dt U0 =
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U0 2 ∧
      sspRK3CellIntegralStep (fun _ ↦ Fhat0) tn dt U0 =
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U0 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sspRK3Stage0_def, shuOsherStages_zero]
  · rw [sspRK3Stage1_def, shuOsher_rk3_stage1_eq]
  · rw [sspRK3Stage2_def, sspRK3Stage1_def, shuOsher_rk3_stage2_eq]
  · rw [sspRK3CellIntegralStep_def, sspRK3Stage2_def, sspRK3Stage1_def, shuOsher_rk3_stage3_eq]

/-- Equivalence of autonomous `sspRK3CellIntegralStep` with `shuOsherRK3Tableau.stageOut`. -/
theorem sspRK3CellIntegralStep_eq_shuOsherRK3Tableau_stageOut {N : ℕ}
    (Fhat0 : (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    let L := fun U ↦ periodicFluxDiff (Fhat0 U)
    sspRK3CellIntegralStep (fun _ ↦ Fhat0) tn dt U0 = shuOsherRK3Tableau.stageOut L dt U0
      (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U0 i) := by
  rw [(sspRK3Stage_eq_shuOsherStages Fhat0 tn dt U0).2.2.2, shuOsherStages_three_eq_stageOut]

/-- Strong stability of autonomous `sspRK3CellIntegralStep` and all intermediate stages for any
convex functional `J` stabilized by forward Euler on `[0, τ_FE]`. -/
theorem sspRK3CellIntegralStep_strong_stability {N : ℕ} {J : (ZMod N → ℝ) → ℝ}
    {Fhat0 : (ZMod N → ℝ) → ZMod N → ℝ} {τ_FE tn dt : ℝ} (U0 : ZMod N → ℝ)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ U : ZMod N → ℝ,
      J (forwardEulerStep (fun V ↦ periodicFluxDiff (Fhat0 V)) τ U) ≤ J U)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) :
    J (sspRK3Stage0 U0) ≤ J U0 ∧
      J (sspRK3Stage1 (fun _ ↦ Fhat0) tn dt U0) ≤ J U0 ∧
      J (sspRK3Stage2 (fun _ ↦ Fhat0) tn dt U0) ≤ J U0 ∧
      J (sspRK3CellIntegralStep (fun _ ↦ Fhat0) tn dt U0) ≤ J U0 := by
  have h := (shuOsherRK3_strong_stability (L := fun V ↦ periodicFluxDiff (Fhat0 V))
    U0 hJ hFE hdt_nonneg hdt_le).1
  obtain ⟨h0, h1, h2, h3⟩ := sspRK3Stage_eq_shuOsherStages Fhat0 tn dt U0
  rw [h0, h1, h2, h3]
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 le_rfl⟩

/-- Periodic discrete mass conservation of stage 1 for any non-autonomous flux `Fhat`. -/
theorem sum_sspRK3Stage1_eq {N : ℕ} [NeZero N]
    (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    ∑ j : ZMod N, sspRK3Stage1 Fhat tn dt U0 j = ∑ j : ZMod N, U0 j := by
  simp only [sspRK3Stage1_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_periodicFluxDiff_eq_zero, mul_zero, add_zero]

/-- Periodic discrete mass conservation of stage 2 for any non-autonomous flux `Fhat`. -/
theorem sum_sspRK3Stage2_eq {N : ℕ} [NeZero N]
    (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    ∑ j : ZMod N, sspRK3Stage2 Fhat tn dt U0 j = ∑ j : ZMod N, U0 j := by
  simp only [sspRK3Stage2_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_periodicFluxDiff_eq_zero, add_zero, mul_zero]

/-- Periodic discrete mass conservation of `\eqref{SSPRK3}` for arbitrary time-dependent fluxes. -/
theorem sum_sspRK3CellIntegralStep_eq {N : ℕ} [NeZero N]
    (Fhat : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    ∑ j : ZMod N, sspRK3CellIntegralStep Fhat tn dt U0 j = ∑ j : ZMod N, U0 j := by
  simp only [sspRK3CellIntegralStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_periodicFluxDiff_eq_zero, add_zero, mul_zero]

/-- Autonomous mass conservation via `shuOsherRK3_preserves_linear`. -/
theorem sum_sspRK3CellIntegralStep_autonomous_eq {N : ℕ} [NeZero N]
    (Fhat0 : (ZMod N → ℝ) → ZMod N → ℝ) (tn dt : ℝ) (U0 : ZMod N → ℝ) :
    ∑ j : ZMod N, sspRK3CellIntegralStep (fun _ ↦ Fhat0) tn dt U0 j = ∑ j : ZMod N, U0 j := by
  let I : (ZMod N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun U ↦ ∑ j : ZMod N, U j
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  rw [(sspRK3Stage_eq_shuOsherStages Fhat0 tn dt U0).2.2.2]
  exact shuOsherRK3_preserves_linear I (fun U ↦ periodicFluxDiff (Fhat0 U))
    (fun U ↦ sum_periodicFluxDiff_eq_zero _) dt U0

/-- Standard uniform Eulerian SSP-RK3 finite-volume update on cell averages `u0 : ZMod N → ℝ`. -/
noncomputable def eulerianSSPRK3Step {N : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (uL uR : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt dx : ℝ) (u0 : ZMod N → ℝ) : ZMod N → ℝ :=
  let F := fun t u j ↦ laxFriedrichsFlux f α (uL t u j) (uR t u j)
  let u1 := u0 + (dt / dx) • periodicFluxDiff (F tn u0)
  let u2 := u0 + (dt / (4 * dx)) •
    (periodicFluxDiff (F tn u0) + periodicFluxDiff (F (tn + dt) u1))
  u0 + (2 * dt / (3 * dx)) • periodicFluxDiff (F (tn + dt / 2) u2) +
    (dt / (6 * dx)) • (periodicFluxDiff (F tn u0) + periodicFluxDiff (F (tn + dt) u1))

lemma eulerianSSPRK3Step_def {N : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (uL uR : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt dx : ℝ) (u0 : ZMod N → ℝ) :
    eulerianSSPRK3Step f α uL uR tn dt dx u0 =
      let F := fun t u j ↦ laxFriedrichsFlux f α (uL t u j) (uR t u j)
      let u1 := u0 + (dt / dx) • periodicFluxDiff (F tn u0)
      let u2 := u0 + (dt / (4 * dx)) •
        (periodicFluxDiff (F tn u0) + periodicFluxDiff (F (tn + dt) u1))
      u0 + (2 * dt / (3 * dx)) • periodicFluxDiff (F (tn + dt / 2) u2) +
        (dt / (6 * dx)) • (periodicFluxDiff (F tn u0) + periodicFluxDiff (F (tn + dt) u1)) := by
  rfl

@[simp, grind =] lemma eulerianSSPRK3Step_apply {N : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (uL uR : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (tn dt dx : ℝ) (u0 : ZMod N → ℝ) (j : ZMod N) :
    eulerianSSPRK3Step f α uL uR tn dt dx u0 j =
      let F := fun t u j ↦ laxFriedrichsFlux f α (uL t u j) (uR t u j)
      let u1 := u0 + (dt / dx) • periodicFluxDiff (F tn u0)
      let u2 := u0 + (dt / (4 * dx)) •
        (periodicFluxDiff (F tn u0) + periodicFluxDiff (F (tn + dt) u1))
      u0 j + 2 * dt / (3 * dx) * (F (tn + dt / 2) u2 (j - 1) - F (tn + dt / 2) u2 j) +
        dt / (6 * dx) * (F tn u0 (j - 1) - F tn u0 j +
          (F (tn + dt) u1 (j - 1) - F (tn + dt) u1 j)) := by
  rw [eulerianSSPRK3Step_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicFluxDiff_apply]

/-- Remark 1 (`ELRKFV_paper.tex:275-277`): when `ν ≡ 0`, traceback widths collapse to `Δx`,
`laxFriedrichsModifiedFlux f 0 α = laxFriedrichsFlux f α`, and dividing the cell-integral
`\eqref{SSPRK3}` update by `Δx ≠ 0` reduces identically to `eulerianSSPRK3Step`. -/
theorem sspRK3_zero_speed_reduction {N : ℕ} (a dx tn dt α : ℝ) (hdx : dx ≠ 0) (f : ℝ → ℝ)
    (uL uR : ℝ → (ZMod N → ℝ) → ZMod N → ℝ) (u0 : ZMod N → ℝ) (j : ZMod N) :
    let Fhat := fun t (U : ZMod N → ℝ) k ↦
      laxFriedrichsModifiedFlux f 0 α (uL t (fun m ↦ U m / dx) k) (uR t (fun m ↦ U m / dx) k)
    let dxTilde := fun k : ℤ ↦ tracebackWidth
      (tracebackFace (gridFace a dx (k - 1)) 0 dt) (tracebackFace (gridFace a dx k) 0 dt)
    (∀ k : ℤ, dxTilde k = dx) ∧
      (sspRK3CellIntegralStep Fhat tn dt (fun m ↦ dx * u0 m) j) / dx =
        eulerianSSPRK3Step f α uL uR tn dt dx u0 j := by
  refine ⟨fun k ↦ by
    dsimp only; rw [tracebackFace_zero_speed, tracebackFace_zero_speed,
      tracebackWidth_apply, gridFace_sub_pred], ?_⟩
  let F0 : ℝ → (ZMod N → ℝ) → ZMod N → ℝ :=
    fun t u k ↦ laxFriedrichsFlux f α (uL t u k) (uR t u k)
  let Fhat' : ℝ → (ZMod N → ℝ) → ZMod N → ℝ := fun t U k ↦ F0 t (fun m ↦ U m / dx) k
  have hFhat : (fun t (U : ZMod N → ℝ) k ↦ laxFriedrichsModifiedFlux f 0 α
      (uL t (fun m ↦ U m / dx) k) (uR t (fun m ↦ U m / dx) k)) = Fhat' :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ laxFriedrichsModifiedFlux_zero_speed f α _ _
  have hdiv0 : (fun m : ZMod N ↦ (dx * u0 m) / dx) = u0 := funext fun m ↦ mul_div_cancel_left₀ _ hdx
  have hdiv1 : (fun m : ZMod N ↦ sspRK3Stage1 Fhat' tn dt (fun r ↦ dx * u0 r) m / dx) =
      u0 + (dt / dx) • periodicFluxDiff (F0 tn u0) := by
    ext m; simp only [sspRK3Stage1_def, Fhat', hdiv0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdx]
  have hdiv2 : (fun m : ZMod N ↦ sspRK3Stage2 Fhat' tn dt (fun r ↦ dx * u0 r) m / dx) =
      u0 + (dt / (4 * dx)) • (periodicFluxDiff (F0 tn u0) +
        periodicFluxDiff (F0 (tn + dt) (u0 + (dt / dx) • periodicFluxDiff (F0 tn u0)))) := by
    ext m
    simp only [sspRK3Stage2_def, Fhat', hdiv0, hdiv1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdx]
  rw [hFhat, sspRK3CellIntegralStep_def, eulerianSSPRK3Step_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fhat', F0, hdiv0, hdiv1, hdiv2]
  field_simp [hdx]

end SSPRK3Evolution

/-! ### 3. 2D Fubini Interval Averages, Gauss–Legendre Bridge, and Algorithms 3–4 -/

section TwoDimensionalSplitting

/-- Uniform 2D cell average `((xR - xL) * (yR - yL))⁻¹ ∫_{I_{i,j}} u(x, y) dx dy` `(2.18)`. -/
noncomputable def cellAvg2D (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  ((xR - xL) * (yR - yL))⁻¹ * ∫ p in Set.Icc xL xR ×ˢ Set.Icc yL yR, u p.1 p.2

lemma cellAvg2D_def (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    cellAvg2D xL xR yL yR u =
      ((xR - xL) * (yR - yL))⁻¹ * ∫ p in Set.Icc xL xR ×ˢ Set.Icc yL yR, u p.1 p.2 := by rfl

@[simp, grind =] lemma cellAvg2D_apply (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    cellAvg2D xL xR yL yR u =
      ((xR - xL) * (yR - yL))⁻¹ * ∫ p in Set.Icc xL xR ×ˢ Set.Icc yL yR, u p.1 p.2 := by rfl

/-- Uniform `x`-interval average `ψ_i(y) = (xR - xL)⁻¹ ∫_{xL}^{xR} u(x, y) dx` `(2.19a)`. -/
noncomputable def xIntervalAvg (xL xR : ℝ) (u : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (xR - xL)⁻¹ * ∫ x in xL..xR, u x y

lemma xIntervalAvg_def (xL xR : ℝ) (u : ℝ → ℝ → ℝ) :
    xIntervalAvg xL xR u = fun y ↦ (xR - xL)⁻¹ * ∫ x in xL..xR, u x y := by rfl

@[simp, grind =] lemma xIntervalAvg_apply (xL xR : ℝ) (u : ℝ → ℝ → ℝ) (y : ℝ) :
    xIntervalAvg xL xR u y = (xR - xL)⁻¹ * ∫ x in xL..xR, u x y := by rfl

/-- Uniform `y`-interval average `φ_j(x) = (yR - yL)⁻¹ ∫_{yL}^{yR} u(x, y) dy` `(2.19b)`. -/
noncomputable def yIntervalAvg (yL yR : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (yR - yL)⁻¹ * ∫ y in yL..yR, u x y

lemma yIntervalAvg_def (yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    yIntervalAvg yL yR u = fun x ↦ (yR - yL)⁻¹ * ∫ y in yL..yR, u x y := by rfl

@[simp, grind =] lemma yIntervalAvg_apply (yL yR : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    yIntervalAvg yL yR u x = (yR - yL)⁻¹ * ∫ y in yL..yR, u x y := by rfl

private lemma intervalIntegral_intervalIntegral_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (g : ℝ → ℝ → ℝ) :
    ∫ s in a..b, ∫ t in c..d, g s t = ∫ s in Set.Icc a b, ∫ t in Set.Icc c d, g s t := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [intervalIntegral.integral_of_le hcd, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Fubini identity `(2.22a)`: `cellAvg2D` equals the `y`-average of `xIntervalAvg`. -/
theorem cellAvg2D_eq_yAvg_of_xIntervalAvg {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u : ℝ → ℝ → ℝ}
    (hu : IntegrableOn (Function.uncurry u) (Set.Icc xL xR ×ˢ Set.Icc yL yR) volume) :
    cellAvg2D xL xR yL yR u = (yR - yL)⁻¹ * ∫ y in yL..yR, xIntervalAvg xL xR u y := by
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hprod : ∫ p in Set.Icc xL xR ×ˢ Set.Icc yL yR, u p.1 p.2 =
      ∫ y in Set.Icc yL yR, ∫ x in Set.Icc xL xR, u x y := by
    rw [hvol, ← Measure.prod_restrict]
    exact MeasureTheory.integral_prod_symm (Function.uncurry u)
      (by rw [Measure.prod_restrict, ← hvol]; exact hu)
  have hint : ∫ y in yL..yR, xIntervalAvg xL xR u y =
      (xR - xL)⁻¹ * ∫ y in Set.Icc yL yR, ∫ x in Set.Icc xL xR, u x y := by
    simp_rw [xIntervalAvg_apply, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_intervalIntegral_Icc hy hx (fun y x ↦ u x y)]
  rw [cellAvg2D_apply, hprod, hint, ← mul_assoc, ← mul_inv_rev]

/-- Fubini identity `(2.22b)`: `cellAvg2D` equals the `x`-average of `yIntervalAvg`. -/
theorem cellAvg2D_eq_xAvg_of_yIntervalAvg {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u : ℝ → ℝ → ℝ}
    (hu : IntegrableOn (Function.uncurry u) (Set.Icc xL xR ×ˢ Set.Icc yL yR) volume) :
    cellAvg2D xL xR yL yR u = (xR - xL)⁻¹ * ∫ x in xL..xR, yIntervalAvg yL yR u x := by
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hprod : ∫ p in Set.Icc xL xR ×ˢ Set.Icc yL yR, u p.1 p.2 =
      ∫ x in Set.Icc xL xR, ∫ y in Set.Icc yL yR, u x y := by
    rw [hvol]; exact MeasureTheory.setIntegral_prod (Function.uncurry u) (hvol ▸ hu)
  have hint : ∫ x in xL..xR, yIntervalAvg yL yR u x =
      (yR - yL)⁻¹ * ∫ x in Set.Icc xL xR, ∫ y in Set.Icc yL yR, u x y := by
    simp_rw [yIntervalAvg_apply, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_intervalIntegral_Icc hx hy u]
  rw [cellAvg2D_apply, hprod, hint, ← mul_assoc, ← mul_inv_rev, mul_comm (xR - xL) (yR - yL)]

/-- Affine change from `[0, 1]` Gauss–Legendre node `τ` to `[-1, 1]` node `ξ = 2 * τ - 1`. -/
def glUnitToSymmNode (τ : ℝ) : ℝ := 2 * τ - 1

lemma glUnitToSymmNode_def (τ : ℝ) : glUnitToSymmNode τ = 2 * τ - 1 := by rfl

@[simp, grind =] lemma glUnitToSymmNode_apply (τ : ℝ) :
    glUnitToSymmNode τ = 2 * τ - 1 := by rfl

/-- Affine scaling from `[0, 1]` Gauss–Legendre weight `w` to `[-1, 1]` weight `2 * w`. -/
def glUnitToSymmWeight (w : ℝ) : ℝ := 2 * w

lemma glUnitToSymmWeight_def (w : ℝ) : glUnitToSymmWeight w = 2 * w := by rfl

@[simp, grind =] lemma glUnitToSymmWeight_apply (w : ℝ) : glUnitToSymmWeight w = 2 * w := by rfl

/-- Physical Gauss–Legendre quadrature node `y_l^{(j)} = yL + dy * τ_l` on `[yL, yL + dy]`. -/
noncomputable def glPhysicalNode (yL dy : ℝ) (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  yL + dy * gaussLegendreUnitNodes M l

lemma glPhysicalNode_def (yL dy : ℝ) (M : ℕ) (l : Fin (M + 1)) :
    glPhysicalNode yL dy M l = yL + dy * gaussLegendreUnitNodes M l := by rfl

@[simp, grind =] lemma glPhysicalNode_apply (yL dy : ℝ) (M : ℕ) (l : Fin (M + 1)) :
    glPhysicalNode yL dy M l = yL + dy * gaussLegendreUnitNodes M l := by rfl

/-- Every physical Gauss–Legendre node lies strictly inside `(yL, yL + dy)` when `0 < dy`. -/
theorem glPhysicalNode_mem_Ioo {yL dy : ℝ} (hdy : 0 < dy) (M : ℕ) (l : Fin (M + 1)) :
    glPhysicalNode yL dy M l ∈ Set.Ioo yL (yL + dy) := by
  have hmem := gaussLegendreUnitNodes_mem_Ioo M l
  rw [glPhysicalNode_apply, Set.mem_Ioo]
  exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩

/-- Direct Gauss–Legendre quadrature approximation of cell average from interval averages
`\eqref{intervaltocell1}`. -/
noncomputable def glCellFromIntervalAvg (yL dy : ℝ) (M : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l * ψ (glPhysicalNode yL dy M l)

lemma glCellFromIntervalAvg_def (yL dy : ℝ) (M : ℕ) (ψ : ℝ → ℝ) :
    glCellFromIntervalAvg yL dy M ψ =
      ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l * ψ (glPhysicalNode yL dy M l) := by
  rfl

@[simp, grind =] lemma glCellFromIntervalAvg_apply (yL dy : ℝ) (M : ℕ) (ψ : ℝ → ℝ) :
    glCellFromIntervalAvg yL dy M ψ = ∑ l : Fin (M + 1),
      (gaussLegendreUnitRule M).weights l * ψ (yL + dy * gaussLegendreUnitNodes M l) := by
  simp [glCellFromIntervalAvg_def]

/-- Midpoint-affine identity `yL + dy * τ = yL + (dy / 2) * (ξ + 1)` (`ELRKFV_paper.tex:372`). -/
theorem glPhysicalNode_eq_midpoint_form (yL dy τ : ℝ) :
    yL + dy * τ = yL + (dy / 2) * (glUnitToSymmNode τ + 1) := by
  rw [glUnitToSymmNode_apply]; ring

/-- Equivalence between `[-1, 1]` `\eqref{intervaltocell1}` and `glCellFromIntervalAvg`. -/
theorem glCellFromIntervalAvg_eq_symm (yL dy : ℝ) (M : ℕ) (ψ : ℝ → ℝ) :
    (1 / 2 : ℝ) * ∑ l : Fin (M + 1), glUnitToSymmWeight ((gaussLegendreUnitRule M).weights l) *
        ψ (yL + (dy / 2) * (glUnitToSymmNode (gaussLegendreUnitNodes M l) + 1)) =
      glCellFromIntervalAvg yL dy M ψ := by
  rw [Finset.mul_sum, glCellFromIntervalAvg_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [glUnitToSymmWeight_apply, ← glPhysicalNode_eq_midpoint_form]; ring

/-- Relation to `Quadrature.UnitRule.evalInterval` on `[yL, yL + dy]`. -/
theorem glCellFromIntervalAvg_eq_evalInterval (yL : ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (M : ℕ) (ψ : ℝ → ℝ) :
    glCellFromIntervalAvg yL dy M ψ = dy⁻¹ * (gaussLegendreUnitRule M).evalInterval yL dy ψ := by
  rw [glCellFromIntervalAvg_apply, UnitRule.evalInterval_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hdy, one_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gaussLegendreUnitRule_nodes, smul_eq_mul]

/-- Exactness of `\eqref{intervaltocell1}` on polynomials `p` of degree at most `2 * M + 1`. -/
theorem glCellFromIntervalAvg_poly (yL : ℝ) {dy : ℝ} (hdy : dy ≠ 0) (M : ℕ)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2 * M + 1) :
    glCellFromIntervalAvg yL dy M (fun y ↦ p.eval y) = dy⁻¹ * ∫ y in yL..(yL + dy), p.eval y := by
  rw [glCellFromIntervalAvg_eq_evalInterval yL hdy M,
    (isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly yL dy hp]

/-- Gauss–Legendre weighted sum directly on nodal values `Fin (M + 1) → ℝ`. -/
noncomputable def glCellFromNodeValues (M : ℕ) (vals : Fin (M + 1) → ℝ) : ℝ :=
  ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l * vals l

lemma glCellFromNodeValues_def (M : ℕ) (vals : Fin (M + 1) → ℝ) :
    glCellFromNodeValues M vals =
      ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l * vals l := by rfl

@[simp, grind =] lemma glCellFromNodeValues_apply (M : ℕ) (vals : Fin (M + 1) → ℝ) :
    glCellFromNodeValues M vals =
      ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l * vals l := by rfl

/-- Algorithm 3 (`ELRKFV_paper.tex:348-362`): per `i : ZMod Nx`, reconstruct `x`-interval
averages along `y`-cells via `wenoAOCellPoly` and evaluate at `glPhysicalNode`. -/
noncomputable def alg3CellToXInterval {Nx Ny : ℕ} (aY dy εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod Nx → ZMod Ny → Fin 4 → ℝ) (uBar : ZMod Nx → ZMod Ny → ℝ)
    (M : ℕ) (i : ZMod Nx) (j : ZMod Ny) (l : Fin (M + 1)) : ℝ :=
  let k : ℤ := (j.val : ℤ)
  reconCellEval aY dy
    (wenoAOCellPoly εWENO lam (fun m : ℤ ↦ si i (m : ZMod Ny)) (fun m : ℤ ↦ uBar i (m : ZMod Ny)))
    k (glPhysicalNode (gridFace aY dy (k - 1)) dy M l)

lemma alg3CellToXInterval_def {Nx Ny : ℕ} (aY dy εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod Nx → ZMod Ny → Fin 4 → ℝ) (uBar : ZMod Nx → ZMod Ny → ℝ)
    (M : ℕ) (i : ZMod Nx) (j : ZMod Ny) :
    alg3CellToXInterval aY dy εWENO lam si uBar M i j = fun l ↦ reconCellEval aY dy
      (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si i (k : ZMod Ny))
        (fun k : ℤ ↦ uBar i (k : ZMod Ny)))
      (j.val : ℤ) (glPhysicalNode (gridFace aY dy ((j.val : ℤ) - 1)) dy M l) := by rfl

@[simp, grind =] lemma alg3CellToXInterval_apply {Nx Ny : ℕ} (aY dy εWENO : ℝ)
    (lam : Fin 4 → ℝ) (si : ZMod Nx → ZMod Ny → Fin 4 → ℝ) (uBar : ZMod Nx → ZMod Ny → ℝ)
    (M : ℕ) (i : ZMod Nx) (j : ZMod Ny) (l : Fin (M + 1)) :
    alg3CellToXInterval aY dy εWENO lam si uBar M i j l =
      (wenoAOCellPoly εWENO lam (fun k : ℤ ↦ si i (k : ZMod Ny))
        (fun k : ℤ ↦ uBar i (k : ZMod Ny)) (j.val : ℤ)).eval
        ((aY + ((j.val : ℤ) - 1 : ℝ) * dy + dy * gaussLegendreUnitNodes M l -
          (aY + ((j.val : ℤ) - 1 : ℝ) * dy + (aY + (j.val : ℤ) * dy)) / 2) / dy) := by
  simp [alg3CellToXInterval_def]

/-- Symmetric `y`-direction analogue of Algorithm 3 along `x`-cells. -/
noncomputable def alg3CellToYInterval {Nx Ny : ℕ} (aX dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod Nx → ZMod Ny → Fin 4 → ℝ) (uBar : ZMod Nx → ZMod Ny → ℝ)
    (K : ℕ) (i : ZMod Nx) (j : ZMod Ny) (k : Fin (K + 1)) : ℝ :=
  let m : ℤ := (i.val : ℤ)
  reconCellEval aX dx
    (wenoAOCellPoly εWENO lam (fun r : ℤ ↦ si (r : ZMod Nx) j) (fun r : ℤ ↦ uBar (r : ZMod Nx) j))
    m (glPhysicalNode (gridFace aX dx (m - 1)) dx K k)

lemma alg3CellToYInterval_def {Nx Ny : ℕ} (aX dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod Nx → ZMod Ny → Fin 4 → ℝ) (uBar : ZMod Nx → ZMod Ny → ℝ)
    (K : ℕ) (i : ZMod Nx) (j : ZMod Ny) :
    alg3CellToYInterval aX dx εWENO lam si uBar K i j = fun k ↦ reconCellEval aX dx
      (wenoAOCellPoly εWENO lam (fun m : ℤ ↦ si (m : ZMod Nx) j)
        (fun m : ℤ ↦ uBar (m : ZMod Nx) j))
      (i.val : ℤ) (glPhysicalNode (gridFace aX dx ((i.val : ℤ) - 1)) dx K k) := by rfl

@[simp, grind =] lemma alg3CellToYInterval_apply {Nx Ny : ℕ} (aX dx εWENO : ℝ)
    (lam : Fin 4 → ℝ) (si : ZMod Nx → ZMod Ny → Fin 4 → ℝ) (uBar : ZMod Nx → ZMod Ny → ℝ)
    (K : ℕ) (i : ZMod Nx) (j : ZMod Ny) (k : Fin (K + 1)) :
    alg3CellToYInterval aX dx εWENO lam si uBar K i j k =
      (wenoAOCellPoly εWENO lam (fun m : ℤ ↦ si (m : ZMod Nx) j)
        (fun m : ℤ ↦ uBar (m : ZMod Nx) j) (i.val : ℤ)).eval
        ((aX + ((i.val : ℤ) - 1 : ℝ) * dx + dx * gaussLegendreUnitNodes K k -
          (aX + ((i.val : ℤ) - 1 : ℝ) * dx + (aX + (i.val : ℤ) * dx)) / 2) / dx) := by
  simp [alg3CellToYInterval_def]

private lemma natDegree_C_mul_X_pow_le (a : ℝ) (k : ℕ) : (C a * X ^ k).natDegree ≤ k :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le k)

private theorem natDegree_weno5CentralPoly_le (v : Fin 5 → ℝ) :
    (weno5CentralPoly v).natDegree ≤ 4 := by
  rw [weno5CentralPoly_def]
  repeat refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ 2).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ 3).trans (by omega)
  · exact natDegree_C_mul_X_pow_le _ 4

private theorem natDegree_weno5SubPoly_le (k : Fin 3) (v : Fin 5 → ℝ) :
    (weno5SubPoly k v).natDegree ≤ 2 := by
  have hq : ∀ a b c d : ℝ, (C a * (C b + C c * X + C d * X ^ 2)).natDegree ≤ 2 := fun a b c d ↦
    (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_add_le _ _).trans <|
      max_le ((Polynomial.natDegree_add_le _ _).trans <| max_le (by simp)
        (((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)))
        (natDegree_C_mul_X_pow_le d 2)
  fin_cases k
  · change (weno5SubPoly 0 v).natDegree ≤ 2; rw [weno5SubPoly_zero_def]; exact hq _ _ _ _
  · change (weno5SubPoly 1 v).natDegree ≤ 2; rw [weno5SubPoly_one_def]; exact hq _ _ _ _
  · change (weno5SubPoly 2 v).natDegree ≤ 2; rw [weno5SubPoly_two_def]; exact hq _ _ _ _

private theorem natDegree_wenoAO53Poly_le (ε : ℝ) (lam si : Fin 4 → ℝ) (v : Fin 5 → ℝ) :
    (wenoAO53Poly ε lam si v).natDegree ≤ 4 := by
  rw [wenoAO53Poly_def, cwenoRecon_def, wenoZBlend_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (Polynomial.natDegree_smul_le _ _).trans ?_
  cases k using Fin.cases with
  | zero =>
    rw [cwenoStencils_zero, cwenoCentral_def]
    refine (Polynomial.natDegree_smul_le _ _).trans <|
      (Polynomial.natDegree_sub_le _ _).trans <| max_le (natDegree_weno5CentralPoly_le v) ?_
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦
      (Polynomial.natDegree_smul_le _ _).trans ((natDegree_weno5SubPoly_le m v).trans (by omega))
  | succ m =>
    rw [cwenoStencils_succ]
    exact (natDegree_weno5SubPoly_le m v).trans (by omega)

private theorem glCellFromNodeValues_recon_wenoAO (a : ℝ) {dx εWENO : ℝ} (hdx : dx ≠ 0)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) (si : ℤ → Fin 4 → ℝ) (hsi : ∀ k l, 0 ≤ si k l)
    (uBar : ℤ → ℝ) {M : ℕ} (hM : 2 ≤ M) (k : ℤ) :
    glCellFromIntervalAvg (gridFace a dx (k - 1)) dx M
        (reconCellEval a dx (wenoAOCellPoly εWENO lam si uBar) k) = uBar k := by
  let P := wenoAOCellPoly εWENO lam si uBar
  let aff : Polynomial ℝ := C (-gridCellCenter a dx k / dx) + C dx⁻¹ * X
  let q : Polynomial ℝ := (P k).comp aff
  have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <|
    max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have hq_deg : q.natDegree ≤ 2 * M + 1 := by
    have hP_deg : (P k).natDegree ≤ 4 := by
      dsimp only [P]; rw [wenoAOCellPoly_def]; exact natDegree_wenoAO53Poly_le εWENO lam (si k) _
    exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans (by omega)
  have hq_eval : (fun y ↦ q.eval y) = reconCellEval a dx P k := by
    ext y
    simp only [q, aff, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, reconCellEval_apply]
    congr 1; ring
  have hface_end : gridFace a dx (k - 1) + dx = gridFace a dx k := by
    rw [gridFace_apply, gridFace_apply, Int.cast_sub, Int.cast_one]; ring
  rw [← hq_eval, glCellFromIntervalAvg_poly (gridFace a dx (k - 1)) hdx M hq_deg, hq_eval,
    hface_end, integral_reconCellEval_cell a hdx P k, ← mul_assoc, inv_mul_cancel₀ hdx, one_mul]
  dsimp only [P]; rw [wenoAOCellPoly_def]
  simpa [cellStencil5_two] using
    intervalIntegral_wenoAO53Poly_center hlam hsum hlam0 hε (hsi k) (cellStencil5 uBar k)

/-- Exact recovery (`alg3_gl_exact_recovery`): applying `glCellFromNodeValues` to
`alg3CellToXInterval` outputs for `2 ≤ M` (`4 ≤ 2 * M + 1`) recovers `uBar i j` identically. -/
theorem alg3_gl_exact_recovery {Nx Ny : ℕ} [NeZero Ny] (aY : ℝ) {dy εWENO : ℝ} (hdy : dy ≠ 0)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si : ZMod Nx → ZMod Ny → Fin 4 → ℝ}
    (hsi : ∀ i j l, 0 ≤ si i j l) (uBar : ZMod Nx → ZMod Ny → ℝ) {M : ℕ} (hM : 2 ≤ M)
    (i : ZMod Nx) (j : ZMod Ny) :
    glCellFromNodeValues M (alg3CellToXInterval aY dy εWENO lam si uBar M i j) = uBar i j := by
  have hj : ((j.val : ℤ) : ZMod Ny) = j := by exact_mod_cast ZMod.natCast_zmod_val j
  have h := glCellFromNodeValues_recon_wenoAO aY hdy hlam hsum hlam0 hε
    (fun k : ℤ ↦ si i (k : ZMod Ny)) (fun k l ↦ hsi i (k : ZMod Ny) l)
    (fun k : ℤ ↦ uBar i (k : ZMod Ny)) hM (j.val : ℤ)
  rw [hj] at h
  simpa only [glCellFromNodeValues_def, glCellFromIntervalAvg_def, alg3CellToXInterval_def] using h

/-- Symmetric `y`-direction exact recovery for `alg3CellToYInterval` when `2 ≤ K`. -/
theorem alg3_gl_y_exact_recovery {Nx Ny : ℕ} [NeZero Nx] (aX : ℝ) {dx εWENO : ℝ} (hdx : dx ≠ 0)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si : ZMod Nx → ZMod Ny → Fin 4 → ℝ}
    (hsi : ∀ i j l, 0 ≤ si i j l) (uBar : ZMod Nx → ZMod Ny → ℝ) {K : ℕ} (hK : 2 ≤ K)
    (i : ZMod Nx) (j : ZMod Ny) :
    glCellFromNodeValues K (alg3CellToYInterval aX dx εWENO lam si uBar K i j) = uBar i j := by
  have hi : ((i.val : ℤ) : ZMod Nx) = i := by exact_mod_cast ZMod.natCast_zmod_val i
  have h := glCellFromNodeValues_recon_wenoAO aX hdx hlam hsum hlam0 hε
    (fun m : ℤ ↦ si (m : ZMod Nx) j) (fun m l ↦ hsi (m : ZMod Nx) j l)
    (fun m : ℤ ↦ uBar (m : ZMod Nx) j) hK (i.val : ℤ)
  rw [hi] at h
  simpa only [glCellFromNodeValues_def, glCellFromIntervalAvg_def, alg3CellToYInterval_def] using h

/-- Algorithm 4 `x`-direction dimensional sweep: Algorithm 3, 1D `x`-evolution `step1Dx τ`, and
Gauss–Legendre recovery `\eqref{intervaltocell1}`. -/
noncomputable def alg4XSweep {Nx Ny : ℕ} (aY dy εWENO : ℝ) (lam : Fin 4 → ℝ)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ) (M : ℕ)
    (step1Dx : ℝ → (ZMod Nx → ℝ) → ZMod Nx → ℝ) (τ : ℝ)
    (u : ZMod Nx → ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) : ℝ :=
  let xInt := alg3CellToXInterval aY dy εWENO lam (siFn u) u M
  glCellFromNodeValues M (fun l ↦ step1Dx τ (fun i' ↦ xInt i' j l) i)

lemma alg4XSweep_def {Nx Ny : ℕ} (aY dy εWENO : ℝ) (lam : Fin 4 → ℝ)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ) (M : ℕ)
    (step1Dx : ℝ → (ZMod Nx → ℝ) → ZMod Nx → ℝ) (τ : ℝ) (u : ZMod Nx → ZMod Ny → ℝ) :
    alg4XSweep aY dy εWENO lam siFn M step1Dx τ u = fun i j ↦ glCellFromNodeValues M fun l ↦
      step1Dx τ (fun i' ↦ alg3CellToXInterval aY dy εWENO lam (siFn u) u M i' j l) i := by rfl

@[simp, grind =] lemma alg4XSweep_apply {Nx Ny : ℕ} (aY dy εWENO : ℝ) (lam : Fin 4 → ℝ)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ) (M : ℕ)
    (step1Dx : ℝ → (ZMod Nx → ℝ) → ZMod Nx → ℝ) (τ : ℝ)
    (u : ZMod Nx → ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    alg4XSweep aY dy εWENO lam siFn M step1Dx τ u i j =
      ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l *
        step1Dx τ (fun i' ↦ alg3CellToXInterval aY dy εWENO lam (siFn u) u M i' j l) i := by
  simp [alg4XSweep_def]

/-- Algorithm 4 `y`-direction dimensional sweep: `y`-interval reconstruction, 1D `y`-evolution
`step1Dy τ`, and Gauss–Legendre recovery. -/
noncomputable def alg4YSweep {Nx Ny : ℕ} (aX dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ) (K : ℕ)
    (step1Dy : ℝ → (ZMod Ny → ℝ) → ZMod Ny → ℝ) (τ : ℝ)
    (u : ZMod Nx → ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) : ℝ :=
  let yInt := alg3CellToYInterval aX dx εWENO lam (siFn u) u K
  glCellFromNodeValues K (fun k ↦ step1Dy τ (fun j' ↦ yInt i j' k) j)

lemma alg4YSweep_def {Nx Ny : ℕ} (aX dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ) (K : ℕ)
    (step1Dy : ℝ → (ZMod Ny → ℝ) → ZMod Ny → ℝ) (τ : ℝ) (u : ZMod Nx → ZMod Ny → ℝ) :
    alg4YSweep aX dx εWENO lam siFn K step1Dy τ u = fun i j ↦ glCellFromNodeValues K fun k ↦
      step1Dy τ (fun j' ↦ alg3CellToYInterval aX dx εWENO lam (siFn u) u K i j' k) j := by rfl

@[simp, grind =] lemma alg4YSweep_apply {Nx Ny : ℕ} (aX dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ) (K : ℕ)
    (step1Dy : ℝ → (ZMod Ny → ℝ) → ZMod Ny → ℝ) (τ : ℝ)
    (u : ZMod Nx → ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    alg4YSweep aX dx εWENO lam siFn K step1Dy τ u i j =
      ∑ k : Fin (K + 1), (gaussLegendreUnitRule K).weights k *
        step1Dy τ (fun j' ↦ alg3CellToYInterval aX dx εWENO lam (siFn u) u K i j' k) j := by
  simp [alg4YSweep_def]

/-- Total 2D mass conservation of `alg4XSweep` whenever `step1Dx τ` conserves 1D mass and
`2 ≤ M`. -/
theorem alg4XSweep_conserves_mass2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (aY : ℝ)
    {dy εWENO : ℝ} (hdy : dy ≠ 0) {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l)
    (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ)
    (hsi : ∀ u i j l, 0 ≤ siFn u i j l) {M : ℕ} (hM : 2 ≤ M)
    (step1Dx : ℝ → (ZMod Nx → ℝ) → ZMod Nx → ℝ) (τ : ℝ)
    (h1d : ∀ v : ZMod Nx → ℝ, ∑ i : ZMod Nx, step1Dx τ v i = ∑ i : ZMod Nx, v i)
    (u : ZMod Nx → ZMod Ny → ℝ) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny, alg4XSweep aY dy εWENO lam siFn M step1Dx τ u i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, u i j := by
  simp only [alg4XSweep_def, glCellFromNodeValues_apply]
  rw [Finset.sum_comm]
  have hy : ∀ j : ZMod Ny,
      ∑ i : ZMod Nx, ∑ l : Fin (M + 1), (gaussLegendreUnitRule M).weights l *
          step1Dx τ (fun i' ↦ alg3CellToXInterval aY dy εWENO lam (siFn u) u M i' j l) i =
        ∑ i : ZMod Nx, u i j := fun j ↦ by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, h1d, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [glCellFromNodeValues_def] using
        alg3_gl_exact_recovery aY hdy hlam hsum hlam0 hε (hsi u) u hM i j
  rw [Finset.sum_congr rfl fun j _ ↦ hy j, Finset.sum_comm]

/-- Total 2D mass conservation of `alg4YSweep` whenever `step1Dy τ` conserves 1D mass and
`2 ≤ K`. -/
theorem alg4YSweep_conserves_mass2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (aX : ℝ)
    {dx εWENO : ℝ} (hdx : dx ≠ 0) {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l)
    (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO)
    (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ)
    (hsi : ∀ u i j l, 0 ≤ siFn u i j l) {K : ℕ} (hK : 2 ≤ K)
    (step1Dy : ℝ → (ZMod Ny → ℝ) → ZMod Ny → ℝ) (τ : ℝ)
    (h1d : ∀ v : ZMod Ny → ℝ, ∑ j : ZMod Ny, step1Dy τ v j = ∑ j : ZMod Ny, v j)
    (u : ZMod Nx → ZMod Ny → ℝ) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny, alg4YSweep aX dx εWENO lam siFn K step1Dy τ u i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, u i j := by
  simp only [alg4YSweep_def, glCellFromNodeValues_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, h1d, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa [glCellFromNodeValues_def] using
      alg3_gl_y_exact_recovery aX hdx hlam hsum hlam0 hε (hsi u) u hK i j

/-- Algorithm 4 (`ELRKFV_paper.tex:381-409`): 2D Strang splitting step `φx(Δt/2) ∘ φy(Δt) ∘
φx(Δt/2)` wrapping `strangSplitStep`. -/
noncomputable def strangELRKFVStep {Nx Ny : ℕ}
    (φx φy : ℝ → (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → ℝ)
    (dt : ℝ) (u : ZMod Nx → ZMod Ny → ℝ) : ZMod Nx → ZMod Ny → ℝ :=
  strangSplitStep φx φy dt u

lemma strangELRKFVStep_def {Nx Ny : ℕ}
    (φx φy : ℝ → (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → ℝ) :
    strangELRKFVStep φx φy = strangSplitStep φx φy := by rfl

@[simp, grind =] lemma strangELRKFVStep_apply {Nx Ny : ℕ}
    (φx φy : ℝ → (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → ℝ)
    (dt : ℝ) (u : ZMod Nx → ZMod Ny → ℝ) :
    strangELRKFVStep φx φy dt u = φx (dt / 2) (φy dt (φx (dt / 2) u)) := by
  rw [strangELRKFVStep_def, strangSplitStep_apply]

/-- 2D discrete mass conservation of `strangELRKFVStep` via `strangSplitStep_preserves_invariant`.
-/
theorem strangELRKFVStep_conserves_mass2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (φx φy : ℝ → (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → ℝ) (dt : ℝ)
    (hx : ∀ u : ZMod Nx → ZMod Ny → ℝ,
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, φx (dt / 2) u i j = ∑ i : ZMod Nx, ∑ j : ZMod Ny, u i j)
    (hy : ∀ u : ZMod Nx → ZMod Ny → ℝ,
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, φy dt u i j = ∑ i : ZMod Nx, ∑ j : ZMod Ny, u i j)
    (u : ZMod Nx → ZMod Ny → ℝ) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny, strangELRKFVStep φx φy dt u i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, u i j :=
  strangSplitStep_preserves_invariant
    (fun v : ZMod Nx → ZMod Ny → ℝ ↦ ∑ i : ZMod Nx, ∑ j : ZMod Ny, v i j) φx φy dt hx hy u

/-- End-to-end 2D mass conservation of Algorithm 4 assembled from `alg4XSweep` and
`alg4YSweep`. -/
theorem strangELRKFVStep_alg4_conserves_mass2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (aX aY : ℝ) {dx dy εWENO : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) {lam : Fin 4 → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0)
    (hε : 0 < εWENO) (siFn : (ZMod Nx → ZMod Ny → ℝ) → ZMod Nx → ZMod Ny → Fin 4 → ℝ)
    (hsi : ∀ u i j l, 0 ≤ siFn u i j l) {M K : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K)
    (step1Dx : ℝ → (ZMod Nx → ℝ) → ZMod Nx → ℝ) (step1Dy : ℝ → (ZMod Ny → ℝ) → ZMod Ny → ℝ)
    (dt : ℝ) (hx : ∀ v : ZMod Nx → ℝ, ∑ i : ZMod Nx, step1Dx (dt / 2) v i = ∑ i : ZMod Nx, v i)
    (hy : ∀ v : ZMod Ny → ℝ, ∑ j : ZMod Ny, step1Dy dt v j = ∑ j : ZMod Ny, v j)
    (u : ZMod Nx → ZMod Ny → ℝ) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny,
        strangELRKFVStep (alg4XSweep aY dy εWENO lam siFn M step1Dx)
          (alg4YSweep aX dx εWENO lam siFn K step1Dy) dt u i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, u i j :=
  strangELRKFVStep_conserves_mass2D _ _ dt
    (alg4XSweep_conserves_mass2D aY hdy hlam hsum hlam0 hε siFn hsi hM step1Dx (dt / 2) hx)
    (alg4YSweep_conserves_mass2D aX hdx hlam hsum hlam0 hε siFn hsi hK step1Dy dt hy) u

end TwoDimensionalSplitting

/-! ### 4. Appendix B: Fourth-Order Forest–Ruth / Yoshida Splitting -/

section FourthOrderSplitting

/-- Explicit 7-stage fourth-order Forest–Ruth / Yoshida operator splitting
(Appendix B, `ELRKFV_paper.tex:1654-1667`). -/
noncomputable def yoshida7StageStep {X : Type*} (φx φy : ℝ → X → X) (dt : ℝ) (z : X) : X :=
  let γ₁ := yoshidaAlpha
  let γ₂ := yoshidaBeta
  φx (γ₁ * dt / 2) (φy (γ₁ * dt) (φx ((γ₁ + γ₂) * dt / 2)
    (φy (γ₂ * dt) (φx ((γ₁ + γ₂) * dt / 2) (φy (γ₁ * dt) (φx (γ₁ * dt / 2) z))))))

lemma yoshida7StageStep_def {X : Type*} (φx φy : ℝ → X → X) :
    yoshida7StageStep φx φy = fun dt z ↦
      φx (yoshidaAlpha * dt / 2) (φy (yoshidaAlpha * dt)
        (φx ((yoshidaAlpha + yoshidaBeta) * dt / 2) (φy (yoshidaBeta * dt)
          (φx ((yoshidaAlpha + yoshidaBeta) * dt / 2) (φy (yoshidaAlpha * dt)
            (φx (yoshidaAlpha * dt / 2) z)))))) := by rfl

@[simp, grind =] lemma yoshida7StageStep_apply {X : Type*} (φx φy : ℝ → X → X)
    (dt : ℝ) (z : X) :
    yoshida7StageStep φx φy dt z =
      φx (yoshidaAlpha * dt / 2) (φy (yoshidaAlpha * dt)
        (φx ((yoshidaAlpha + yoshidaBeta) * dt / 2) (φy (yoshidaBeta * dt)
          (φx ((yoshidaAlpha + yoshidaBeta) * dt / 2) (φy (yoshidaAlpha * dt)
            (φx (yoshidaAlpha * dt / 2) z)))))) := by rfl

/-- Triple composition of Strang splitting with Yoshida weights equals `yoshida7StageStep`
whenever `φx` satisfies flow additivity `φx a (φx b w) = φx (a + b) w`. -/
theorem yoshidaTripleStep_strang_eq_yoshida7StageStep {X : Type*} (φx φy : ℝ → X → X)
    (hadd : ∀ (a b : ℝ) (w : X), φx a (φx b w) = φx (a + b) w) (dt : ℝ) (z : X) :
    yoshidaTripleStep (strangSplitStep φx φy) dt z = yoshida7StageStep φx φy dt z := by
  rw [yoshidaTripleStep_apply, yoshida7StageStep_apply]
  simp only [strangSplitStep_apply, hadd]
  rw [show yoshidaBeta * dt / 2 + yoshidaAlpha * dt / 2 = (yoshidaAlpha + yoshidaBeta) * dt / 2
      by ring,
    show yoshidaAlpha * dt / 2 + yoshidaBeta * dt / 2 = (yoshidaAlpha + yoshidaBeta) * dt / 2
      by ring]

/-- Step-size sum, cubic order-condition cancellation, and forward/backward step signs for
`yoshida7StageStep` (`ELRKFV_paper.tex:1656-1667`). -/
theorem yoshida7Stage_step_properties (dt : ℝ) :
    (yoshidaAlpha * dt / 2 + (yoshidaAlpha + yoshidaBeta) * dt / 2 +
        (yoshidaAlpha + yoshidaBeta) * dt / 2 + yoshidaAlpha * dt / 2 = dt) ∧
      (yoshidaAlpha * dt + yoshidaBeta * dt + yoshidaAlpha * dt = dt) ∧
      (2 * yoshidaAlpha ^ 3 + yoshidaBeta ^ 3 = 0) ∧
      (0 < dt → dt < yoshidaAlpha * dt ∧
        (yoshidaAlpha + yoshidaBeta) * dt / 2 < 0 ∧ yoshidaBeta * dt < 0) := by
  have hsum := yoshida_sum_eq_one
  refine ⟨by linear_combination dt * hsum, by linear_combination dt * hsum,
    yoshida_cube_sum_eq_zero, fun hdt ↦ ?_⟩
  have hα := one_lt_yoshidaAlpha
  have hβ := yoshidaBeta_lt_neg_one
  have hαβ : yoshidaAlpha + yoshidaBeta < 0 := by linarith
  exact ⟨by nlinarith, div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hαβ hdt) two_pos,
    mul_neg_of_neg_of_pos (by linarith) hdt⟩

/-- Invariant preservation for the 7-stage Yoshida splitting step. -/
theorem yoshida7StageStep_preserves_invariant {X Y : Type*} (I : X → Y) (φx φy : ℝ → X → X)
    (dt : ℝ) (hx1 : ∀ w : X, I (φx (yoshidaAlpha * dt / 2) w) = I w)
    (hx2 : ∀ w : X, I (φx ((yoshidaAlpha + yoshidaBeta) * dt / 2) w) = I w)
    (hy1 : ∀ w : X, I (φy (yoshidaAlpha * dt) w) = I w)
    (hy2 : ∀ w : X, I (φy (yoshidaBeta * dt) w) = I w) (z : X) :
    I (yoshida7StageStep φx φy dt z) = I z := by
  rw [yoshida7StageStep_apply, hx1, hy1, hx2, hy2, hx2, hy1, hx1]

end FourthOrderSplitting

end Papers.arxiv_2204_03682
